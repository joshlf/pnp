/-
Copyright 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 or the MIT License, at your option.
-/

import PNP.BonetPitassiRazModExpProof

/-!
# Choice-Free Propositional Euclidean Division, Range Splits, Exact `NC¹` Constant Division, & `FModEq`

This module builds on `PNP.BonetPitassiRazModExpProof` to provide the choice-free
(`[propext, Quot.sound]`) propositional Frege modular arithmetic and exact `NC¹` constant
division library for the Bonet–Pitassi–Raz (2000) Diffie–Hellman non-interpolation barrier:

1. **Section 1a — Closed Constant Arithmetic & Euclidean Division Uniqueness:**
   Closed-vector evaluation for `constVec` (`+`, `*`, `<`), `frege_ltVec_asymm`,
   `frege_not_lt_zeroVec`, `frege_lt_one_eq_zero`, `frege_not_lt_addVecW_left`, and
   polynomial-size Frege uniqueness of Euclidean division (`frege_euclid_unique`).
2. **Section 1b — Disjunction Multiplexer (`selectVec`) & Linear Range Case-Splitters:**
   `orList` introduction/elimination, guarded one-hot multiplexer `selectVec` with
   `frege_selectVec_hit`, disjointness of constant guards (`frege_eqVec_const_disjoint`),
   `trailingOnes`, exact successor squeeze (`frege_not_lt_and_lt_succ`), and linear-overhead
   range case splitting (`frege_caseSplit_lt_range`, `frege_caseSplit_lt_range_vec`).
3. **Section 1c — Exact `NC¹` Constant Division (`divConst` / `remConst`) & Strict Decomposition:**
   Bit-shift decomposition (`shiftRightVec`, `lowBitsVec`, `frege_mulVecW_pow2`,
   `frege_shift_add_lowBits`), `frege_lt_of_zeroAbove`, `frege_contra_of_lt_eq_add`,
   exact reciprocal constant division/remainder (`divConstMul`, `divConst`, `remConst`),
   and strict-inequality witness decomposition (`frege_lt_decomp`).
4. **Section 1d — Propositional Modular Congruence (`FModEq`):**
   `FModEq` structure with quotient-width monotonicity (`fmodeq_mono`), `fmodeq_refl`,
   `fmodeq_symm`, `fmodeq_of_fveceq`, and uniqueness of reduced representatives
   (`fmodeq_unique_lt`).
-/

namespace PNP.BonetPitassiRazNumberTheoryCRT

open PNP.FregeTreeAndDepth
open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp
open PNP.BonetPitassiRazModExpProof

/-! ### Section 1: Constant Arithmetic, Euclidean Uniqueness, `selectVec`, & `FModEq` -/

/-- `constVec W n` contains no propositional variables. -/
theorem varsLt_constVec (W n : Nat) (j : Fin W) : varsLt 0 (constVec W n j) := by
  dsimp only [constVec]
  cases n.testBit j.val <;> trivial

/-- `zeroVec W` contains no propositional variables. -/
theorem varsLt_zeroVec (W : Nat) (j : Fin W) : varsLt 0 (zeroVec W j) := trivial

/-- `BForm.iff` preserves `varsLt 0`. -/
theorem varsLt_iff {a b : BForm} (ha : varsLt 0 a) (hb : varsLt 0 b) : varsLt 0 (a.iff b) :=
  ⟨⟨ha, hb⟩, ⟨hb, ha⟩⟩

private theorem nt_apply1_le {a b c d : Nat} (h : a + c + 25 ≤ d) :
    b + a + c + 25 ≤ b + d := by omega

private theorem nt_step3_le {a b c d e f : Nat} (ha : a ≤ e) :
    (b + 2 * a) + a + c + d + a ≤ b + (c + d + 4 * e + f) := by omega

private theorem nt_add_left_le {s1 s2 a b c d : Nat} (ha : a ≤ d) (hb : b ≤ d) :
    c + (s1 + s2 + b) + a + a ≤ s1 + s2 + (c + 3 * d) := by omega

private theorem nt_neg_intro_le {a b c d e t : Nat} (ha : a ≤ e) (hb : b + e ≤ c) (hc : d + c = t) :
    d + b + a ≤ t := by omega

private theorem nt_3_21 (P U : Nat) : 3 * P * (21 * P * U) = 63 * P ^ 2 * U := by
  calc 3 * P * (21 * P * U)
      = 3 * P * (21 * P) * U := (Nat.mul_assoc ..).symm
    _ = 3 * (P * (21 * P)) * U := by rw [Nat.mul_assoc 3 P]
    _ = 3 * (21 * (P * P)) * U := by rw [Nat.mul_left_comm P 21 P]
    _ = 3 * 21 * (P * P) * U := by rw [← Nat.mul_assoc 3 21]
    _ = 63 * P ^ 2 * U := by rw [← Nat.pow_two]

private theorem nt_p_3p (P R : Nat) : P * (3 * P * R) = 3 * P ^ 2 * R := by
  rw [Nat.pow_two, ← Nat.mul_assoc P, Nat.mul_left_comm P 3 P, ← Nat.mul_assoc 3]

private theorem nt_add_3pr (P R : Nat) : P * R + P * R + P * R = 3 * P * R := by
  rw [show 3 * P * R = (1 + 1 + 1) * (P * R) by rw [Nat.mul_assoc 3], Nat.add_mul, Nat.add_mul, Nat.one_mul]

private theorem nt_20_21 (P U : Nat) : 20 * P * U + P * U = 21 * P * U := by
  rw [Nat.mul_assoc 20, Nat.mul_assoc 21, show (21 : Nat) = 20 + 1 from rfl, Nat.add_mul, Nat.one_mul]

private theorem nt_p3_3p (P R : Nat) : P ^ 3 * (3 * P * R) = 3 * P ^ 4 * R := by
  calc P ^ 3 * (3 * P * R)
      = P ^ 3 * (3 * P) * R := (Nat.mul_assoc ..).symm
    _ = 3 * (P ^ 3 * P) * R := by rw [Nat.mul_left_comm (P ^ 3) 3 P]
    _ = 3 * P ^ 4 * R := by rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ P 3]

private theorem nt_eq_qb_le {a b c d e t : Nat} (h1 : a + b ≤ c) (h2 : c + d = t)
    (h4 : 4 * e ≤ b) : d + e + e + e + a + e ≤ t := by omega

private theorem nt_add_mid_eq (a b c : Nat) : a + (b + a) + c = b + (a + c + a) := by omega

private theorem two_ruleCost_le_addSz (W M : Nat) :
    ruleCost M + ruleCost M ≤ ruleCost (addSz W M) := by
  dsimp only [ruleCost, addSz]
  have h1 : 32 * (M + 2) ≤ 16 * (W + 2) * (M + 2) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem nt_add_assoc_3 (a b c d : Nat) : a + b + c + d = a + (b + (c + d)) := by omega

private theorem nt_p_mul_cpow (c k P X : Nat) : P * (c * P ^ k * X) = c * P ^ (k + 1) * X := by
  calc P * (c * P ^ k * X) = P * (c * P ^ k) * X := (Nat.mul_assoc ..).symm
    _ = c * (P ^ k * P) * X := by rw [Nat.mul_left_comm P c (P ^ k), Nat.mul_comm P (P ^ k)]
    _ = c * P ^ (k + 1) * X := by rw [Nat.pow_succ]

private theorem nt_p_mul_c (c P X : Nat) : P * (c * P * X) = c * P ^ 2 * X := by
  simpa [Nat.pow_one] using nt_p_mul_cpow c 1 P X

private theorem nt_mul_add_coeff (a b K X : Nat) : a * K * X + b * K * X = (a + b) * K * X := by
  rw [Nat.mul_assoc a, Nat.mul_assoc b, Nat.mul_assoc (a + b), ← Nat.add_mul a b (K * X)]

private theorem nt_add_one_coeff (a K X : Nat) : a * K * X + K * X = (a + 1) * K * X := by
  rw [Nat.mul_assoc a, Nat.mul_assoc (a + 1), Nat.add_mul a 1 (K * X), Nat.one_mul]

private theorem nt_one_add_coeff (a K X : Nat) : K * X + a * K * X = (1 + a) * K * X := by
  rw [Nat.mul_assoc a, Nat.mul_assoc (1 + a), Nat.add_mul 1 a (K * X), Nat.one_mul]

private theorem nt_coeff_le {a b K X : Nat} (h : a ≤ b) : a * K * X ≤ b * K * X :=
  Nat.mul_le_mul_right X (Nat.mul_le_mul_right K h)

private theorem nt_pow_le {c k1 k2 P X : Nat} (hP : 1 ≤ P) (hk : k1 ≤ k2) :
    c * P ^ k1 * X ≤ c * P ^ k2 * X :=
  Nat.mul_le_mul_right X (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hP hk))

private theorem nt_unit_le_pow {k P X : Nat} (hP : 1 ≤ P) : X ≤ P ^ k * X :=
  Nat.le_mul_of_pos_left X (Nat.pow_pos hP)

private theorem nt_c_le_cpow {c k P X : Nat} (hP : 1 ≤ P) : c * X ≤ c * P ^ k * X := by
  rw [Nat.mul_assoc c]
  exact Nat.mul_le_mul_left c (Nat.le_mul_of_pos_left X (Nat.pow_pos hP))

private theorem nt_sum4_le {a b c d A B C D t : Nat}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (ht : A + B + C + D ≤ t) :
    a + b + c + d ≤ t := by omega

private theorem nt_sum3_le {a b c A B C t : Nat}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (ht : A + B + C ≤ t) :
    a + b + c ≤ t := by omega

private theorem nt_sum5_le {a b c d e A B C D E t : Nat}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (he : e ≤ E)
    (ht : A + B + C + D + E ≤ t) :
    a + b + c + d + e ≤ t := by omega

private theorem nt_add_double_le {a b c d e t : Nat} (hd : d ≤ e) (ht : a + (b + c + 2 * e) ≤ t) :
    a + b + d + c + d ≤ t := by omega

private theorem nt_qbm_sum_le {a b c d e f D R t : Nat}
    (hc : c ≤ R) (hd : d ≤ D) (he : e ≤ R) (hf : f ≤ R) (ht : D + (a + b + 3 * R) ≤ t) :
    a + b + c + (d + e) + f ≤ t := by omega

private theorem nt_heqAB_cut_le {a1 a2 g1 g2 r1 X S R U : Nat}
    (ha1 : a1 ≤ X) (ha2 : a2 ≤ X) (hg1 : g1 ≤ X) (hg2 : g2 ≤ X)
    (hr1 : r1 ≤ ruleCost X) (hXR : ruleCost X ≤ R) (hSU : S ≤ U) (hRU : R ≤ U) :
    r1 + S + 10 * g1 + 8 * g2 + 8 * (a1 + a2 + 1 + (a2 + a1 + 1) + 1) + 20 ≤ 3 * U := by
  dsimp only [ruleCost] at hr1 hXR; omega

private theorem nt_iff_mpr_ni_le {a b c d e A B C D E t : Nat}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c + 80 ≤ C) (hd : d ≤ D) (he : e ≤ E)
    (ht : A + B + C + D + E ≤ t) :
    a + b + c + 80 + d + e ≤ t := by omega

private theorem nt_lift_3u {s r u : Nat} (hs : s ≤ u) (hr : r ≤ u) : s + 2 * r ≤ 3 * u := by omega

private theorem nt_add_dup_eq (a b c : Nat) : a + b + (a + b) + c = (b + b) + (a + a + c) := by omega

private theorem nt_k_step_le {s1 s2 a b c d e f g h i t : Nat} (hlin : c + d + e + f + g + h + i ≤ t) :
    s1 + s2 + a + b + c + d + e + f + g + h + i ≤ s1 + s2 + (a + b + t) := by omega

private theorem nt_br2_le {a b c d e f g h i j k B R T : Nat}
    (hb : b ≤ B) (hlin : c + d + e + f + h + i + j + k ≤ R) (ht : B + (a + R) ≤ T) :
    a + b + c + d + e + f + g + h + i + j + k ≤ g + T := by omega

private theorem nt_2000_le_2e12 : 50 * 40 ≤ 2 * 10 ^ 12 := by omega

private theorem nt_3x_of_le {x y : Nat} (h : y ≤ x) : x + x + y ≤ 3 * x := by omega

private theorem nt_2x_eq (x : Nat) : x + x = 2 * x := by omega

private theorem nt_contra_le {a b c d e f g h i j k A B R T : Nat}
    (ha : a ≤ A) (hb : b + c + d ≤ B) (hlin : e + f + g + h + i + j + k ≤ R) (ht : A + B + R ≤ T) :
    a + (b + c + d) + e + f + g + h + i + j + k ≤ T := by omega

private theorem nt_contra_inner (s r : Nat) : s + 2 * r + (s + r) + r = 2 * s + 4 * r := by omega

private theorem nt_lt_hsum {a b c d e f g P U : Nat}
    (h5 : 5 ≤ 3 * P ^ 2)
    (ha : a ≤ U) (hb : b ≤ U) (hc : c ≤ 4 * P ^ 2 * U) (hd : d ≤ U) (he : e ≤ U)
    (hf : f ≤ P ^ 2 * U) (hg : g ≤ U) :
    a + b + (c + d) + e + f + g ≤ 8 * P ^ 2 * U := by
  have h1 : a + b + d + e + g ≤ 5 * U := by omega
  have h2 : 5 * U ≤ 3 * P ^ 2 * U := Nat.mul_le_mul_right U h5
  have hcf : c + f ≤ 5 * P ^ 2 * U :=
    Nat.le_trans (Nat.add_le_add hc hf) (by rw [nt_add_one_coeff 4 (P ^ 2) U]; exact Nat.le_refl _)
  have hre : a + b + (c + d) + e + f + g = (c + f) + (a + b + d + e + g) := by omega
  rw [hre]
  exact Nat.le_trans (Nat.add_le_add hcf (Nat.le_trans h1 h2))
    (by rw [nt_mul_add_coeff 5 3 (P ^ 2) U]; exact Nat.le_refl _)

private theorem nt_fveceq_2step_le {a b c d e P U : Nat}
    (ha : a ≤ P * U) (hb : b ≤ U) (hc : c ≤ 3 * P ^ 2 * U) (hd : d ≤ U) (he : e ≤ U)
    (hP2 : P ≤ P ^ 2) (h3 : 3 ≤ P ^ 2) :
    a + b + (c + d) + e ≤ 5 * P ^ 2 * U := by
  have h1' : a ≤ P ^ 2 * U := Nat.le_trans ha (Nat.mul_le_mul_right U hP2)
  have h2' : b + d + e ≤ 3 * U := by omega
  have h3' : 3 * U ≤ P ^ 2 * U := Nat.mul_le_mul_right U h3
  have hre : a + b + (c + d) + e = a + c + (b + d + e) := by omega
  rw [hre]
  have hac : a + c ≤ 4 * P ^ 2 * U :=
    Nat.le_trans (Nat.add_le_add h1' hc) (by rw [nt_one_add_coeff 3 (P ^ 2) U]; exact Nat.le_refl _)
  exact Nat.le_trans (Nat.add_le_add hac (Nat.le_trans h2' h3'))
    (by rw [nt_add_one_coeff 4 (P ^ 2) U]; exact Nat.le_refl _)

/-- Helper: `ruleCost (mulSz W M) ≤ ringStep W M`. -/
theorem ruleCost_mulSz_le_ringStep (W M : Nat) : ruleCost (mulSz W M) ≤ ringStep W M := by
  let B0 := sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M)))))
  have h1 : mulSz W M ≤ addSz W (addSz W B0) :=
    Nat.le_trans (mulSz_mono (le_addSz W M).1)
      (Nat.le_trans (le_sumBound W W _) (Nat.le_trans (le_addSz W _).1
        (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_sumBound W W _)
          (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))))
  have h2 : mulSz W M ≤ 12 * csaCarryBound W (addSz W (addSz W B0)) :=
    Nat.le_trans (Nat.le_trans h1 (le_addSz W _).1) (addSz_le_12_csaCarryBound W (addSz W (addSz W B0)))
  have h3 : ruleCost (mulSz W M) ≤ vecStep W (addSz W (addSz W B0)) :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (Nat.le_trans (ruleCost7_mono h2) (Nat.le_mul_of_pos_left _ (by omega)))
  exact Nat.le_trans (Nat.le_trans h3 (Nat.le_add_left _ _))
    (Nat.le_mul_of_pos_left _ (by have : 1 ≤ (W + 16) ^ 8 := Nat.pow_pos (by omega); omega))

private theorem nt_qam_sum_le {a b c d e f g h k A B R U t : Nat}
    (ha : a ≤ A) (hb : b ≤ R) (hc : c ≤ R) (hd : d ≤ R)
    (he : e ≤ B) (hf : f ≤ R) (hg : g ≤ R) (hh : h ≤ R) (hk : k ≤ R)
    (ht : A + (B + 3 * U + 7 * R) ≤ t) :
    (a + b + c + d + (e + f) + g + h) + 3 * U + k ≤ t := by omega

private theorem m_add_orderBound_le_addSz (W M : Nat) :
    M + orderBound W M + 1 ≤ addSz W M := by
  dsimp only [addSz, orderBound]
  have h1 : (W + 1) * (8 * M + 18) ≤ 8 * (W + 1) * (M + 2) + 2 * (W + 1) := by
    have : 8 * M + 18 = 8 * (M + 2) + 2 := by omega
    rw [this, Nat.mul_add]
    have : (W + 1) * (8 * (M + 2)) = 8 * (W + 1) * (M + 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (W + 1) 8]
    omega
  have h2 : 16 * (W + 2) * (M + 2) = 16 * (W + 1) * (M + 2) + 16 * (M + 2) := by
    rw [show W + 2 = (W + 1) + 1 by omega, Nat.mul_add 16, Nat.mul_one, Nat.add_mul]
  have h3 : 16 * (W + 1) * (M + 2) = 8 * (W + 1) * (M + 2) + 8 * (W + 1) * (M + 2) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  have h4 : 2 * (W + 1) ≤ 8 * (W + 1) * (M + 2) := by
    have : 1 ≤ M + 2 := by omega
    have : W + 1 ≤ (W + 1) * (M + 2) := Nat.le_mul_of_pos_right _ this
    have : 8 * (W + 1) ≤ 8 * (W + 1) * (M + 2) := by
      rw [Nat.mul_assoc 8]; exact Nat.mul_le_mul_left 8 this
    omega
  omega

/-- `xor2` preserves `varsLt 0`. -/
private theorem varsLt_xor2 {a b : BForm} (ha : varsLt 0 a) (hb : varsLt 0 b) :
    varsLt 0 (xor2 a b) :=
  ⟨⟨ha, hb⟩, ⟨ha, hb⟩⟩

/-- `xor3` preserves `varsLt 0`. -/
theorem varsLt_xor3 {a b c : BForm} (ha : varsLt 0 a) (hb : varsLt 0 b) (hc : varsLt 0 c) :
    varsLt 0 (xor3 a b c) :=
  varsLt_xor2 (varsLt_xor2 ha hb) hc

/-- `carryBit` preserves `varsLt 0`. -/
theorem varsLt_carryBit {W : Nat} {A B : BVec W}
    (hA : ∀ j, varsLt 0 (A j)) (hB : ∀ j, varsLt 0 (B j)) :
    ∀ k : Nat, varsLt 0 (carryBit A B k)
  | 0 => trivial
  | k + 1 => by
      dsimp only [carryBit]
      split
      · exact ⟨⟨hA _, hB _⟩, ⟨⟨hA _, hB _⟩, varsLt_carryBit hA hB k⟩⟩
      · trivial

/-- `addVecW` preserves `varsLt 0`. -/
theorem varsLt_addVecW {W : Nat} {A B : BVec W}
    (hA : ∀ j, varsLt 0 (A j)) (hB : ∀ j, varsLt 0 (B j)) (j : Fin W) :
    varsLt 0 (addVecW A B j) :=
  varsLt_xor3 (hA j) (hB j) (varsLt_carryBit hA hB j.val)

/-- `ltVecAux` preserves `varsLt 0`. -/
theorem varsLt_ltVecAux {W : Nat} {A B : BVec W}
    (hA : ∀ j, varsLt 0 (A j)) (hB : ∀ j, varsLt 0 (B j)) :
    ∀ k : Nat, varsLt 0 (ltVecAux A B k)
  | 0 => trivial
  | k + 1 => by
      dsimp only [ltVecAux]
      split
      · exact ⟨⟨hA _, hB _⟩, ⟨varsLt_iff (hA _) (hB _), varsLt_ltVecAux hA hB k⟩⟩
      · exact varsLt_ltVecAux hA hB k

/-- `ltVec` preserves `varsLt 0`. -/
theorem varsLt_ltVec {W : Nat} {A B : BVec W}
    (hA : ∀ j, varsLt 0 (A j)) (hB : ∀ j, varsLt 0 (B j)) :
    varsLt 0 (ltVec A B) :=
  varsLt_ltVecAux hA hB W

/-- `csa32W` preserves `varsLt 0`. -/
private theorem varsLt_csa32W {W : Nat} {A B C : BVec W}
    (hA : ∀ j, varsLt 0 (A j)) (hB : ∀ j, varsLt 0 (B j)) (hC : ∀ j, varsLt 0 (C j)) :
    (∀ j, varsLt 0 ((csa32W A B C).1 j)) ∧ (∀ j, varsLt 0 ((csa32W A B C).2 j)) := by
  refine ⟨fun j => varsLt_xor3 (hA j) (hB j) (hC j), fun j => ?_⟩
  dsimp only [csa32W]
  split
  · trivial
  · exact ⟨⟨hA _, hB _⟩, ⟨hC _, ⟨hA _, hB _⟩⟩⟩

/-- `csa42W` preserves `varsLt 0`. -/
private theorem varsLt_csa42W {W : Nat} {A B C D : BVec W}
    (hA : ∀ j, varsLt 0 (A j)) (hB : ∀ j, varsLt 0 (B j))
    (hC : ∀ j, varsLt 0 (C j)) (hD : ∀ j, varsLt 0 (D j)) :
    (∀ j, varsLt 0 ((csa42W A B C D).1 j)) ∧ (∀ j, varsLt 0 ((csa42W A B C D).2 j)) := by
  have c1 := varsLt_csa32W hA hB hC
  exact varsLt_csa32W c1.1 c1.2 hD

/-- Predicate asserting every leaf of a `CSATree W` satisfies `varsLt 0`. -/
private def csaTreeVarsLt0 {W : Nat} : CSATree W → Prop
  | .leaf A => ∀ j, varsLt 0 (A j)
  | .node l r => csaTreeVarsLt0 l ∧ csaTreeVarsLt0 r

/-- `CSATree.pair` preserves `varsLt 0`. -/
private theorem varsLt_csaTree_pair {W : Nat} :
    ∀ t : CSATree W, csaTreeVarsLt0 t →
      (∀ j, varsLt 0 (t.pair.1 j)) ∧ (∀ j, varsLt 0 (t.pair.2 j))
  | .leaf _, hA => ⟨hA, varsLt_zeroVec W⟩
  | .node l r, ⟨hl, hr⟩ => by
      have p1 := varsLt_csaTree_pair l hl
      have p2 := varsLt_csaTree_pair r hr
      exact varsLt_csa42W p1.1 p1.2 p2.1 p2.2

/-- `pushCSATree` preserves `csaTreeVarsLt0` across all forest slots. -/
private theorem varsLt_pushCSATree {W : Nat} :
    ∀ (t : CSATree W) (F : CSAForest W),
      csaTreeVarsLt0 t → (∀ s ∈ F, ∀ t' : CSATree W, s = some t' → csaTreeVarsLt0 t') →
      ∀ s ∈ pushCSATree t F, ∀ t' : CSATree W, s = some t' → csaTreeVarsLt0 t'
  | t, [], ht, _, s, hs, t', ht' => by
      dsimp only [pushCSATree] at hs
      rcases List.mem_cons.mp hs with rfl | hnil
      · cases ht'; exact ht
      · cases hnil
  | t, none :: rest, ht, hF, s, hs, t', ht' => by
      dsimp only [pushCSATree] at hs
      rcases List.mem_cons.mp hs with rfl | hrest
      · cases ht'; exact ht
      · exact hF s (List.mem_cons_of_mem none hrest) t' ht'
  | t, some u :: rest, ht, hF, s, hs, t', ht' => by
      dsimp only [pushCSATree] at hs
      rcases List.mem_cons.mp hs with rfl | hrest
      · cases ht'
      · have hu := hF (some u) (List.mem_cons_self ..) u rfl
        exact varsLt_pushCSATree (.node t u) rest ⟨ht, hu⟩
          (fun s' hs' => hF s' (List.mem_cons_of_mem _ hs')) s hrest t' ht'

/-- `sumVecsW` preserves `varsLt 0`. -/
theorem varsLt_sumVecsW {W : Nat} {xs : List (BVec W)}
    (hxs : ∀ X ∈ xs, ∀ j, varsLt 0 (X j)) (j : Fin W) :
    varsLt 0 (sumVecsW xs j) := by
  have hbuild : ∀ (l : List (BVec W)), (∀ X ∈ l, ∀ i, varsLt 0 (X i)) →
      ∀ s ∈ buildCSAForest l, ∀ t' : CSATree W, s = some t' → csaTreeVarsLt0 t' := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons X rest ih =>
        intro hl
        exact varsLt_pushCSATree (.leaf X) (buildCSAForest rest)
          (hl X (List.mem_cons_self ..)) (ih (fun Y hY => hl Y (List.mem_cons_of_mem X hY)))
  have hfp : ∀ (F : CSAForest W),
      (∀ s ∈ F, ∀ t' : CSATree W, s = some t' → csaTreeVarsLt0 t') →
      (∀ i, varsLt 0 ((forestPair F).1 i)) ∧ (∀ i, varsLt 0 ((forestPair F).2 i)) := by
    intro F
    induction F with
    | nil => intro _; exact ⟨varsLt_zeroVec W, varsLt_zeroVec W⟩
    | cons s rest ih =>
        intro hF
        cases s with
        | none => exact ih (fun s' hs' => hF s' (List.mem_cons_of_mem none hs'))
        | some t =>
            have ht := varsLt_csaTree_pair t (hF (some t) (List.mem_cons_self ..) t rfl)
            have hr := ih (fun s' hs' => hF s' (List.mem_cons_of_mem (some t) hs'))
            exact varsLt_csa42W ht.1 ht.2 hr.1 hr.2
  dsimp only [sumVecsW]
  have hp := hfp (buildCSAForest xs) (hbuild xs hxs)
  exact varsLt_addVecW hp.1 hp.2 j

/-- `mulVecW` preserves `varsLt 0`. -/
theorem varsLt_mulVecW {W : Nat} {A B : BVec W}
    (hA : ∀ j, varsLt 0 (A j)) (hB : ∀ j, varsLt 0 (B j)) (j : Fin W) :
    varsLt 0 (mulVecW A B j) := by
  refine varsLt_sumVecsW (fun X hX i => ?_) j
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hX
  dsimp only [mulRowW]
  split
  · exact ⟨hA _, hB _⟩
  · trivial

/-- Constant addition in Frege:
`Γ ⊢ addVecW (constVec W a) (constVec W b) = constVec W ((a + b) % 2 ^ W)`. -/
theorem frege_addVecW_constVec {W M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (a b : Nat) :
    FVecEq Γ (addVecW (constVec W a) (constVec W b)) (constVec W ((a + b) % 2 ^ W))
      (10 ^ 12 * ((addSz W M) ^ 2 + 1)) := by
  have hM1 : M ≤ addSz W M := (le_addSz W M).1
  have h1 := frege_vec_closed (M := addSz W M) (Nat.le_trans hΓ hM1)
    (maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W a) hM) (maxSz_mono (maxSz_constVec W b) hM))
    (varsLt_addVecW (varsLt_constVec W a) (varsLt_constVec W b))
  have hval : (addVecW (constVec W a) (constVec W b)).val (fun _ => false) = (a + b) % 2 ^ W := by
    rw [val_addVecW, val_constVec, val_constVec, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [hval] at h1
  exact h1

/-- Constant multiplication in Frege:
`Γ ⊢ mulVecW (constVec W a) (constVec W b) = constVec W ((a * b) % 2 ^ W)`. -/
theorem frege_mulVecW_constVec {W M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (a b : Nat) :
    FVecEq Γ (mulVecW (constVec W a) (constVec W b)) (constVec W ((a * b) % 2 ^ W))
      (10 ^ 12 * ((mulSz W M) ^ 2 + 1)) := by
  have hM1 : M ≤ mulSz W M := (le_mulSz W M).1
  have h1 := frege_vec_closed (M := mulSz W M) (Nat.le_trans hΓ hM1)
    (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W a) hM) (maxSz_mono (maxSz_constVec W b) hM))
    (varsLt_mulVecW (varsLt_constVec W a) (varsLt_constVec W b))
  have hval : (mulVecW (constVec W a) (constVec W b)).val (fun _ => false) = (a * b) % 2 ^ W := by
    rw [val_mulVecW, val_constVec, val_constVec, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [hval] at h1
  exact h1

/-- Constant strict inequality in Frege (`a < b < 2 ^ W`):
`Γ ⊢ ltVec (constVec W a) (constVec W b)`. -/
theorem frege_ltVec_constVec_true {W M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    {a b : Nat} (hab : a < b) (hb : b < 2 ^ W) :
    FDerives Γ (ltVec (constVec W a) (constVec W b))
      (10 ^ 12 * ((orderBound W M) ^ 2 + 1)) := by
  let φ := ltVec (constVec W a) (constVec W b)
  have hφ : φ.bSize ≤ orderBound W M := by
    have h1 := bSize_ltVec_le (maxSz_mono (maxSz_constVec W a) hM) (maxSz_mono (maxSz_constVec W b) hM)
    dsimp only [φ, orderBound]
    have h2 : W * (6 * M + 9) ≤ (W + 1) * (8 * M + 18) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hev : φ.bEval (fun _ => false) = true := by
    have hiff := bEval_ltVec_iff (fun _ => false) (constVec W a) (constVec W b)
    rw [val_constVec, val_constVec, Nat.mod_eq_of_lt (Nat.lt_trans hab hb), Nat.mod_eq_of_lt hb] at hiff
    exact hiff.mpr hab
  have hcl := frege_eval_closed φ (varsLt_ltVec (varsLt_constVec W a) (varsLt_constVec W b))
  rw [hev] at hcl
  have ht : FProves (.imp (φ.iff .top) φ) (10 ^ 10 * (orderBound W M + 1)) :=
    fproves_of_small_taut 1 (orderBound W M) (fun | 0 => φ | _ => .bot)
      (.imp (BForm.iff (.var 0) .top) (.var 0)) (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hφ | _ + 1 => omega)
      (varsLt_of_bool _ (by decide))
      (fun v => by simp only [BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
  have hp := fproves_mp ht hcl
  refine (fderives_weaken Γ hp).mono ?_
  have hsq : φ.bSize ^ 2 ≤ (orderBound W M) ^ 2 := Nat.pow_le_pow_left hφ 2
  have hM_Mc : M ≤ orderBound W M := (orderBound_bounds W M).1
  have h1 : orderBound W M ≤ (orderBound W M) ^ 2 + 1 := by
    rw [Nat.pow_two]
    cases orderBound W M with
    | zero => omega
    | succ k => have := Nat.le_mul_of_pos_right (k + 1) (show 0 < k + 1 by omega); omega
  omega

/-- Constant negated strict inequality in Frege (`b ≤ a < 2 ^ W`):
`Γ ⊢ ¬ ltVec (constVec W a) (constVec W b)`. -/
theorem frege_ltVec_constVec_false {W M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ W) :
    FDerives Γ (.neg (ltVec (constVec W a) (constVec W b)))
      (10 ^ 12 * ((orderBound W M) ^ 2 + 1)) := by
  let φ := ltVec (constVec W a) (constVec W b)
  have hφ : φ.bSize ≤ orderBound W M := by
    have h1 := bSize_ltVec_le (maxSz_mono (maxSz_constVec W a) hM) (maxSz_mono (maxSz_constVec W b) hM)
    dsimp only [φ, orderBound]
    have h2 : W * (6 * M + 9) ≤ (W + 1) * (8 * M + 18) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hev : φ.bEval (fun _ => false) = false := by
    cases h : φ.bEval (fun _ => false) with
    | false => rfl
    | true =>
        have hiff := (bEval_ltVec_iff (fun _ => false) (constVec W a) (constVec W b)).mp h
        rw [val_constVec, val_constVec, Nat.mod_eq_of_lt ha,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hba ha)] at hiff
        exact False.elim (Nat.not_lt_of_ge hba hiff)
  have hcl := frege_eval_closed φ (varsLt_ltVec (varsLt_constVec W a) (varsLt_constVec W b))
  rw [hev] at hcl
  have ht : FProves (.imp (φ.iff .bot) (.neg φ)) (10 ^ 10 * (orderBound W M + 1)) :=
    fproves_of_small_taut 1 (orderBound W M) (fun | 0 => φ | _ => .bot)
      (.imp (BForm.iff (.var 0) .bot) (.neg (.var 0))) (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hφ | _ + 1 => omega)
      (varsLt_of_bool _ (by decide))
      (fun v => by simp only [BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
  have hp := fproves_mp ht hcl
  refine (fderives_weaken Γ hp).mono ?_
  have hsq : φ.bSize ^ 2 ≤ (orderBound W M) ^ 2 := Nat.pow_le_pow_left hφ 2
  have hM_Mc : M ≤ orderBound W M := (orderBound_bounds W M).1
  have h1 : orderBound W M ≤ (orderBound W M) ^ 2 + 1 := by
    rw [Nat.pow_two]
    cases orderBound W M with
    | zero => omega
    | succ k => have := Nat.le_mul_of_pos_right (k + 1) (show 0 < k + 1 by omega); omega
  have hneg : (BForm.neg φ).bSize = φ.bSize + 1 := rfl
  omega

/-- Asymmetry of `ltVec` in Frege: `Γ ⊢ ltVec A B → Γ ⊢ ¬ ltVec B A`. -/
theorem frege_ltVec_asymm {W M S : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (h : FDerives Γ (ltVec A B) S) :
    FDerives Γ (.neg (ltVec B A)) (S + (3 * W + 7) * ruleCost7 (orderBound W (addSz W M))) := by
  let M1 := addSz W M
  let Mc := orderBound W M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_Mc : M1 ≤ Mc := (orderBound_bounds W M1).1
  have hM_Mc : M ≤ Mc := Nat.le_trans hM_M1 hM1_Mc
  have hlt1 : (ltVec A B).bSize ≤ orderBound W M :=
    Nat.le_trans (bSize_ltVec_le hA hB) (by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega)
  have hlt2 : (ltVec B A).bSize ≤ orderBound W M :=
    Nat.le_trans (bSize_ltVec_le hB hA) (by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega)
  have hltA : (ltVec A A).bSize ≤ orderBound W M :=
    Nat.le_trans (bSize_ltVec_le hA hA) (by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega)
  have hoM_M1 : orderBound W M ≤ M1 := (orderBound_bounds W M).2.2
  have hΓ' : (BForm.and Γ (ltVec B A)).bSize ≤ M1 := by
    have h2 : M + orderBound W M + 1 ≤ M1 := m_add_orderBound_le_addSz W M
    dsimp only [BForm.bSize]; omega
  have hAB : FDerives (.and Γ (ltVec B A)) (ltVec A B) (S + 2 * ruleCost M1) := by
    have hl : FDerives (.and Γ (ltVec B A)) Γ (ruleCost M1) :=
      (fderives_andEL (fderives_id (.and Γ (ltVec B A)))).mono (by
        dsimp only [ruleCost, BForm.bSize] at hΓ' ⊢; omega)
    refine (fderives_syl hl h).mono ?_
    have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
    have hlt1_M1 : (ltVec A B).bSize ≤ M1 := Nat.le_trans hlt1 hoM_M1
    dsimp only [ruleCost, BForm.bSize] at hΓ' ⊢; omega
  have hBA : FDerives (.and Γ (ltVec B A)) (ltVec B A) (ruleCost M1) :=
    (fderives_andER (fderives_id (.and Γ (ltVec B A)))).mono (by
      dsimp only [ruleCost, BForm.bSize] at hΓ' ⊢; omega)
  have hAA := frege_ltVec_trans hΓ' (maxSz_mono hA hM_M1) (maxSz_mono hB hM_M1)
    (maxSz_mono hA hM_M1) hAB hBA
  have hnegAA := frege_ltVec_irrefl hΓ' (maxSz_mono hA hM_M1)
  have hni := fderives_neg_intro (M := M1) (Nat.le_trans hΓ hM_M1)
    (Nat.le_trans hlt2 hoM_M1) (Nat.le_trans hltA hoM_M1) hAA hnegAA
  refine hni.mono ?_
  have hr1 : ruleCost M1 ≤ ruleCost7 Mc :=
    Nat.le_trans (ruleCost_mono hM1_Mc) (by dsimp only [ruleCost, ruleCost7]; omega)
  have htot : (3 * W + 7) * ruleCost7 Mc =
      (W + 2) * ruleCost7 Mc + (W + 1) * ruleCost7 Mc + 4 * ruleCost7 Mc + W * ruleCost7 Mc := by
    rw [show 3 * W + 7 = (W + 2) + (W + 1) + 4 + W by omega]
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
  change _ ≤ S + (3 * W + 7) * ruleCost7 Mc
  rw [htot]
  exact nt_step3_le hr1

/-- No `W`-bit vector is strictly less than `zeroVec W` in Frege: `Γ ⊢ ¬ ltVec A (zeroVec W)`. -/
theorem frege_not_lt_zeroVec {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) :
    FDerives Γ (.neg (ltVec A (zeroVec W))) ((W + 1) * ruleCost7 (orderBound W M)) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hZ : (zeroVec W).maxSz M := maxSz_mono (maxSz_zeroVec W) hM
  have aux : ∀ k ≤ W, FDerives Γ (.neg (ltVecAux A (zeroVec W) k)) ((k + 1) * ruleCost7 Mc) := by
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
        have hltSz : (ltVecAux A (zeroVec W) r).bSize ≤ Mc :=
          Nat.le_trans (bSize_ltVecAux_le hA hZ r) (by
            dsimp only [Mc, orderBound]
            have := Nat.mul_le_mul (show r ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega)
        let σ : Nat → BForm := fun | 0 => A ⟨r, hrW⟩ | 1 => ltVecAux A (zeroVec W) r | _ => .bot
        let T : BForm := .imp (.neg (.var 1))
          (.neg (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1))))
        have ht : FProves (.imp (.neg (ltVecAux A (zeroVec W) r))
            (.neg (.or (.and (.neg (A ⟨r, hrW⟩)) .bot)
              (.and (BForm.iff (A ⟨r, hrW⟩) .bot) (ltVecAux A (zeroVec W) r))))) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 2 Mc σ T (by decide) (by decide)
            (fun i hi => by match i with | 0 => exact Nat.le_trans (hA _) hM_Mc | 1 => exact hltSz | _ + 2 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
        refine (fderives_apply1 ht hih).mono ?_
        have ha := Nat.le_trans (hA ⟨r, hrW⟩) hM_Mc
        have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize + (BForm.neg (ltVecAux A (zeroVec W) r)).bSize +
            (BForm.neg (.or (.and (.neg (A ⟨r, hrW⟩)) .bot)
              (.and (BForm.iff (A ⟨r, hrW⟩) .bot) (ltVecAux A (zeroVec W) r)))).bSize) + 25 ≤
            ruleCost7 Mc := by
          dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
        rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
        exact nt_apply1_le hrc
  exact aux W (Nat.le_refl W)

/-- Any `W`-bit vector (`1 ≤ W`) strictly less than `constVec W 1` equals `zeroVec W` in Frege. -/
theorem frege_lt_one_eq_zero {W M S : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (hW : 1 ≤ W)
    (hlt : FDerives Γ (ltVec A (constVec W 1)) S) :
    FVecEq Γ A (zeroVec W) (S + (W + 2) * ruleCost7 (orderBound W M)) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hC1 : (constVec W 1).maxSz M := maxSz_mono (maxSz_constVec W 1) hM
  have hbit0 : constVec W 1 ⟨0, hW⟩ = .top := by simp [constVec]
  have hbitPos : ∀ (j : Fin W), 0 < j.val → constVec W 1 j = .bot := fun j hj => by
    dsimp only [constVec]
    have htb : (1 : Nat).testBit j.val = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ≤ 2 ^ j.val := by
        have : 2 ^ 1 ≤ 2 ^ j.val := Nat.pow_le_pow_right (by omega) hj
        simpa [Nat.pow_one] using this
      rw [Nat.div_eq_of_lt (by omega : 1 < 2 ^ j.val)]; rfl
    simp only [htb, Bool.false_eq_true, ↓reduceIte]
  -- Backward induction on `d ≤ W - 1` (`k = W - d ≥ 1`): `ltVecAux A 1 k` and `A j ↔ ⊥` for `j ≥ k`.
  have aux : ∀ d ≤ W - 1,
      FDerives Γ (ltVecAux A (constVec W 1) (W - d)) (S + d * ruleCost7 Mc) ∧
      (∀ j : Fin W, W - d ≤ j.val → FDerives Γ (BForm.iff (A j) .bot) (S + d * ruleCost7 Mc)) := by
    intro d hd
    induction d with
    | zero =>
        rw [Nat.sub_zero]
        exact ⟨hlt.mono (by omega), fun j hj => absurd hj (Nat.not_le_of_gt j.isLt)⟩
    | succ r ih =>
        obtain ⟨hprev, hbits⟩ := ih (by omega)
        let k := W - (r + 1)
        have hkW : k < W := by dsimp only [k]; omega
        have hkPos : 0 < k := by dsimp only [k]; omega
        have hk1 : W - r = k + 1 := by dsimp only [k]; omega
        rw [hk1] at hprev hbits
        dsimp only [ltVecAux] at hprev; simp only [hkW, ↓reduceDIte] at hprev
        rw [hbitPos ⟨k, hkW⟩ hkPos] at hprev
        have hltSz : (ltVecAux A (constVec W 1) k).bSize ≤ Mc :=
          Nat.le_trans (bSize_ltVecAux_le hA hC1 k) (by
            dsimp only [Mc, orderBound]
            have := Nat.mul_le_mul (show k ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega)
        let σ : Nat → BForm := fun | 0 => A ⟨k, hkW⟩ | 1 => ltVecAux A (constVec W 1) k | _ => .bot
        let T1 : BForm := .imp (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1)))
          (.var 1)
        let T2 : BForm := .imp (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1)))
          (BForm.iff (.var 0) .bot)
        have ht1 : FProves (.imp (.or (.and (.neg (A ⟨k, hkW⟩)) .bot)
            (.and (BForm.iff (A ⟨k, hkW⟩) .bot) (ltVecAux A (constVec W 1) k)))
            (ltVecAux A (constVec W 1) k)) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 2 Mc σ T1 (by decide) (by decide)
            (fun i hi => by match i with | 0 => exact Nat.le_trans (hA _) hM_Mc | 1 => exact hltSz | _ + 2 => omega)
            (varsLt_of_bool T1 (by decide))
            (fun v => by simp only [T1, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
        have ht2 : FProves (.imp (.or (.and (.neg (A ⟨k, hkW⟩)) .bot)
            (.and (BForm.iff (A ⟨k, hkW⟩) .bot) (ltVecAux A (constVec W 1) k)))
            (BForm.iff (A ⟨k, hkW⟩) .bot)) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 2 Mc σ T2 (by decide) (by decide)
            (fun i hi => by match i with | 0 => exact Nat.le_trans (hA _) hM_Mc | 1 => exact hltSz | _ + 2 => omega)
            (varsLt_of_bool T2 (by decide))
            (fun v => by simp only [T2, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
        have ha := Nat.le_trans (hA ⟨k, hkW⟩) hM_Mc
        have hstep1 : FDerives Γ (ltVecAux A (constVec W 1) k) (S + (r + 1) * ruleCost7 Mc) := by
          refine (fderives_apply1 ht1 hprev).mono ?_
          have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
              (BForm.or (.and (.neg (A ⟨k, hkW⟩)) .bot)
                (.and (BForm.iff (A ⟨k, hkW⟩) .bot) (ltVecAux A (constVec W 1) k))).bSize +
              (ltVecAux A (constVec W 1) k).bSize) + 25 ≤ ruleCost7 Mc := by
            dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
          rw [Nat.add_mul r 1, Nat.one_mul, ← Nat.add_assoc]
          exact nt_apply1_le hrc
        have hstep2 : FDerives Γ (BForm.iff (A ⟨k, hkW⟩) .bot) (S + (r + 1) * ruleCost7 Mc) := by
          refine (fderives_apply1 ht2 hprev).mono ?_
          have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
              (BForm.or (.and (.neg (A ⟨k, hkW⟩)) .bot)
                (.and (BForm.iff (A ⟨k, hkW⟩) .bot) (ltVecAux A (constVec W 1) k))).bSize +
              (BForm.iff (A ⟨k, hkW⟩) .bot).bSize) + 25 ≤ ruleCost7 Mc := by
            dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
          rw [Nat.add_mul r 1, Nat.one_mul, ← Nat.add_assoc]
          exact nt_apply1_le hrc
        refine ⟨hstep1, fun j hj => ?_⟩
        if hjeq : j.val = k then
          have hfin : j = ⟨k, hkW⟩ := Fin.ext hjeq; rw [hfin]; exact hstep2
        else
          exact (hbits j (by omega)).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  obtain ⟨hlt1, hbits⟩ := aux (W - 1) (Nat.le_refl _)
  have hw1 : W - (W - 1) = 1 := by omega
  rw [hw1] at hlt1 hbits
  -- Bit 0: `ltVecAux A 1 1 = (¬ A 0 ∧ ⊤) ∨ ((A 0 ↔ ⊤) ∧ ⊥)` implies `A 0 ↔ ⊥`!
  have hbit0_eq : FDerives Γ (BForm.iff (A ⟨0, hW⟩) .bot) (S + (W + 2) * ruleCost7 Mc) := by
    have h0W : 0 < W := by omega
    dsimp only [ltVecAux] at hlt1; simp only [h0W, ↓reduceDIte] at hlt1
    rw [hbit0] at hlt1
    let σ : Nat → BForm := fun | 0 => A ⟨0, hW⟩ | _ => .bot
    let T : BForm := .imp (.or (.and (.neg (.var 0)) .top) (.and (BForm.iff (.var 0) .top) .bot))
      (BForm.iff (.var 0) .bot)
    have ht : FProves (.imp (.or (.and (.neg (A ⟨0, hW⟩)) .top) (.and (BForm.iff (A ⟨0, hW⟩) .top) .bot))
        (BForm.iff (A ⟨0, hW⟩) .bot)) (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 1 Mc σ T (by decide) (by decide)
        (fun i hi => by match i with | 0 => exact Nat.le_trans (hA _) hM_Mc | _ + 1 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
    refine (fderives_apply1 ht hlt1).mono ?_
    have ha := Nat.le_trans (hA ⟨0, hW⟩) hM_Mc
    have hrc : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
        (BForm.or (.and (.neg (A ⟨0, hW⟩)) .top) (.and (BForm.iff (A ⟨0, hW⟩) .top) .bot)).bSize +
        (BForm.iff (A ⟨0, hW⟩) .bot).bSize) + 25 ≤ ruleCost7 Mc := by
      dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
    have hwle : (W - 1) * ruleCost7 Mc + ruleCost7 Mc ≤ (W + 2) * ruleCost7 Mc := by
      conv => lhs; rhs; rw [← Nat.one_mul (ruleCost7 Mc)]
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans (nt_apply1_le hrc) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hwle S)
  intro j
  if hj0 : j.val = 0 then
    have hfin : j = ⟨0, hW⟩ := Fin.ext hj0; rw [hfin]; exact hbit0_eq
  else
    exact (hbits j (by omega)).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

/-- Helper: `ZeroAbove` at `K` and `K + 2 ≤ W` implies `Γ ⊢ ¬ ltVec (addVecW X Y) X`. -/
theorem frege_not_lt_addVecW_left {W M S₁ S₂ : Nat} {Γ : BForm} {X Y : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hY : Y.maxSz M) (hKW : K < W)
    (hzX : ZeroAbove Γ X K S₁) (hzY : ZeroAbove Γ Y K S₂) :
    FDerives Γ (.neg (ltVec (addVecW X Y) X))
      (S₁ + S₂ + (W + 4) * ruleCost7 (orderBound W (addSz W M))) := by
  let M1 := addSz W M
  let Mc := orderBound W M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_Mc : M1 ≤ Mc := (orderBound_bounds W M1).1
  have hM_Mc : M ≤ Mc := Nat.le_trans hM_M1 hM1_Mc
  have hcar := (frege_zeroAbove_addVecW hΓ hX hY hzX hzY).1 W hKW (Nat.le_refl W)
  have hiff := frege_ltVecAux_add_iff_carryBit hΓ hX hY W (Nat.le_refl W)
  have hltSz : (ltVec (addVecW X Y) X).bSize ≤ Mc :=
    Nat.le_trans (bSize_ltVec_le (maxSz_addVecW_simple hX hY) (maxSz_mono hX hM_M1)) (by
      change W * (6 * M1 + 9) + 1 ≤ orderBound W M1
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M1 + 9 ≤ 8 * M1 + 18 by omega); omega)
  have hcbSz : (carryBit X Y W).bSize ≤ Mc := by
    have h1 := bSize_carryBit_le hX hY W
    have h2 := (orderBound_bounds W M).2.1
    have h3 : orderBound W M ≤ Mc := orderBound_mono hM_M1
    dsimp only [carryBound] at h2; omega
  have htrans := fderives_iff_trans (M := Mc) (Nat.le_trans hΓ hM_Mc) hltSz hcbSz
    (by dsimp only [BForm.bSize]; have := (le_addSz W M).2; omega) hiff hcar
  have hneg := fderives_neg_of_iff_bot (M := Mc) (Nat.le_trans hΓ hM_Mc) hltSz htrans
  refine hneg.mono ?_
  have hr1 : ruleCost Mc ≤ ruleCost7 Mc := by dsimp only [ruleCost, ruleCost7]; omega
  have hr2 : ruleCost7 (orderBound W M) ≤ ruleCost7 Mc := ruleCost7_mono (orderBound_mono hM_M1)
  have htot : (W + 4) * ruleCost7 Mc = (W + 1) * ruleCost7 Mc + 3 * ruleCost7 Mc := by
    rw [show W + 4 = (W + 1) + 3 by omega, Nat.add_mul]
  change _ ≤ S₁ + S₂ + (W + 4) * ruleCost7 Mc
  rw [htot]
  exact nt_add_left_le hr1 hr2

/-- Uniform `Nat` helper for polynomial-degree step absorption. -/
private theorem poly_pow_le {W a b : Nat} (h : a ≤ b) : (W + 16) ^ a ≤ (W + 16) ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- Uniqueness of Euclidean division in pure Frege:
if `ZeroAbove Γ mVec K`, `ZeroAbove Γ Q₁ K`, `ZeroAbove Γ Q₂ K` (`2 * K + 4 ≤ W`),
`Γ ⊢ ltVec R₁ mVec`, `Γ ⊢ ltVec R₂ mVec`, and `Γ ⊢ Q₁ * mVec + R₁ = Q₂ * mVec + R₂`,
then `FVecEq Γ Q₁ Q₂` and `FVecEq Γ R₁ R₂` in strictly polynomial Frege size. -/
theorem frege_euclid_unique {W M S₀ S₁ S₂ : Nat} {Γ : BForm} {mVec Q₁ Q₂ R₁ R₂ : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hMvec : mVec.maxSz M) (hQ₁ : Q₁.maxSz M) (hQ₂ : Q₂.maxSz M)
    (hR₁ : R₁.maxSz M) (hR₂ : R₂.maxSz M) (hM : 1 ≤ M) (hKW : 2 * K + 4 ≤ W)
    (hzM : ZeroAbove Γ mVec K S₀) (hzQ₁ : ZeroAbove Γ Q₁ K S₀) (hzQ₂ : ZeroAbove Γ Q₂ K S₀)
    (hR₁lt : FDerives Γ (ltVec R₁ mVec) S₁) (hR₂lt : FDerives Γ (ltVec R₂ mVec) S₁)
    (heq : FVecEq Γ (addVecW (mulVecW Q₁ mVec) R₁) (addVecW (mulVecW Q₂ mVec) R₂) S₂) :
    let B := mulSz W (addSz W (addSz W (addSz W M)))
    let Cost := 100 * (W + 16) ^ 9 * (S₀ + S₁ + S₂ + ringStep W B)
    FVecEq Γ Q₁ Q₂ Cost ∧ FVecEq Γ R₁ R₂ ((W + 16) ^ 6 * Cost) := by
  intro B Cost
  have hW1 : 1 ≤ W := by omega
  let M1 := addSz W M
  let M2 := addSz W M1
  let M3 := addSz W M2
  let R := ringStep W B
  let U := S₀ + S₁ + S₂ + R
  let P := W + 16
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM_M3 : M ≤ M3 := Nat.le_trans hM_M2 hM2_M3
  have hM3_B : M3 ≤ B := (le_mulSz W M3).1
  have hM_B : M ≤ B := Nat.le_trans hM_M3 hM3_B
  have hM1_ge1 : 1 ≤ M1 := (le_addSz W M).2
  have hM2_ge1 : 1 ≤ M2 := (le_addSz W M1).2
  have hM3_ge1 : 1 ≤ M3 := (le_addSz W M2).2
  have hB1 : B ≤ addSz W B := (le_addSz W B).1
  have hB2 : addSz W B ≤ addSz W (addSz W B) := (le_addSz W (addSz W B)).1
  have hB_B0 : B ≤ sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W B))))) :=
    Nat.le_trans (le_addSz W B).1 (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_sumBound W W _)
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _)))))
  have hposR : 1 ≤ 1000 * (W + 16) ^ 8 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hrc7_le : ∀ X, X ≤ addSz W (addSz W B) → ruleCost7 (orderBound W X) ≤ R := fun X hX => by
    let B0 := sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W B)))))
    have hB_B0' : B ≤ B0 := hB_B0
    have h1 := Nat.le_trans (orderBound_bounds W X).2.2
      (Nat.le_trans (addSz_mono (Nat.le_trans hX (addSz_mono (addSz_mono hB_B0'))))
        (addSz_le_12_csaCarryBound W (addSz W (addSz W B0))))
    have h2 : ruleCost7 (orderBound W X) ≤ vecStep W (addSz W (addSz W B0)) :=
      Nat.le_trans (ruleCost7_mono h1) (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.le_trans (Nat.le_trans h2 (Nat.le_add_left _ _)) (Nat.le_mul_of_pos_left _ hposR)
  have hrc_le : ∀ X, X ≤ addSz W (addSz W B) → ruleCost X ≤ R := fun X hX =>
    Nat.le_trans (ruleCost_mono (orderBound_bounds W X).1)
      (Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega) (hrc7_le X hX))
  have hms_le : ∀ X, X ≤ B → mulStep W X ≤ R := fun X hX =>
    Nat.le_trans (mulStep_mono (Nat.le_trans hX hB_B0))
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left _ hposR))
  have hv_le : ∀ X, X ≤ addSz W (addSz W B) → vecStep W X ≤ R := fun X hX =>
    Nat.le_trans (vecStep_mono (Nat.le_trans hX (addSz_mono (addSz_mono hB_B0))))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hposR))
  have h1_P : 1 ≤ P := by dsimp only [P]; omega
  have hW4_P : W + 4 ≤ P := by dsimp only [P]; omega
  have hW12_P : W + 12 ≤ P := by dsimp only [P]; omega
  -- Core asymmetric refutation: prove `Γ ⊢ ¬ ltVec Qa Qb` in `40 * P ^ 9 * U`.
  have h_not_lt : ∀ (Qa Qb Ra Rb : BVec W) (S₂' : Nat),
      S₂' ≤ S₂ + R →
      Qa.maxSz M → Qb.maxSz M → Ra.maxSz M → Rb.maxSz M →
      ZeroAbove Γ Qa K S₀ → ZeroAbove Γ Qb K S₀ →
      FDerives Γ (ltVec Ra mVec) S₁ → FDerives Γ (ltVec Rb mVec) S₁ →
      FVecEq Γ (addVecW (mulVecW Qb mVec) Rb) (addVecW (mulVecW Qa mVec) Ra) S₂' →
      FDerives Γ (.neg (ltVec Qa Qb)) (40 * P ^ 9 * U) := by
    intro Qa Qb Ra Rb S₂' hS₂' hQa hQb hRa hRb hzQa hzQb hRalt hRblt heqAB
    let Γ' := BForm.and Γ (ltVec Qa Qb)
    have hlt_sz : ∀ {X Y : BVec W}, X.maxSz M → Y.maxSz M → (ltVec X Y).bSize ≤ orderBound W M :=
      fun hX hY => Nat.le_trans (bSize_ltVec_le hX hY) (by
        dsimp only [orderBound]
        have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega)
    have hlt_ab_sz := hlt_sz hQa hQb
    have hlt_ra_sz := hlt_sz hRa hMvec
    have hΓ' : Γ'.bSize ≤ M1 := by
      have h2 : M + orderBound W M + 1 ≤ M1 := m_add_orderBound_le_addSz W M
      dsimp only [Γ', BForm.bSize]; omega
    have hΓ'2 : Γ'.bSize ≤ M2 := Nat.le_trans hΓ' hM1_M2
    have hΓ'3 : Γ'.bSize ≤ M3 := Nat.le_trans hΓ'2 hM2_M3
    have hΓ'B : Γ'.bSize ≤ B := Nat.le_trans hΓ'3 hM3_B
    have hΓ'B2 : Γ'.bSize ≤ addSz W (addSz W B) := Nat.le_trans hΓ'B (Nat.le_trans hB1 hB2)
    have hlift : ∀ {φ : BForm} {S : Nat}, φ.bSize ≤ B → FDerives Γ φ S →
        FDerives Γ' φ (S + 2 * R) := fun {φ S} hφ hd => by
      have hl : FDerives Γ' Γ (ruleCost M1) :=
        (fderives_andEL (fderives_id Γ')).mono (by dsimp only [ruleCost, Γ', BForm.bSize] at hΓ' ⊢; omega)
      refine (fderives_syl hl hd).mono ?_
      have hr : ruleCost M1 ≤ ruleCost B := ruleCost_mono (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_B))
      have hrcB : ruleCost B ≤ R := hrc_le B (Nat.le_trans hB1 hB2)
      have hΓ_B : Γ.bSize ≤ B := Nat.le_trans hΓ hM_B
      have hcut : ruleCost M1 + 10 * Γ'.bSize + 8 * Γ.bSize + 8 * φ.bSize + 20 ≤ 2 * ruleCost B := by
        dsimp only [ruleCost] at hr ⊢; omega
      omega
    have hliftZ : ∀ {X : BVec W} {S : Nat}, X.maxSz M → ZeroAbove Γ X K S →
        ZeroAbove Γ' X K (S + 2 * R) := fun hX hz j hj =>
      hlift (by
        have ha := hX j
        have h1 : 4 * M + 5 ≤ B := by
          have : 32 * (M + 2) ≤ addSz W M := by dsimp only [addSz]; exact Nat.mul_le_mul_right _ (by omega)
          exact Nat.le_trans (by omega) (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_B))
        dsimp only [BForm.iff, BForm.bSize]; omega) (hz j hj)
    have hlt_ab : FDerives Γ' (ltVec Qa Qb) R :=
      ((fderives_andER (fderives_id Γ')).mono (by dsimp only [ruleCost, Γ', BForm.bSize] at hΓ' ⊢; omega)).mono
        (hrc_le M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2)))))
    have hneg_ba : FDerives Γ' (.neg (ltVec Qb Qa)) (4 * P * R) := by
      refine (frege_ltVec_asymm hΓ' (maxSz_mono hQa hM_M1) (maxSz_mono hQb hM_M1) hlt_ab).mono ?_
      have hr := hrc7_le (addSz W M1) (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2)))
      have h1 : (3 * W + 7) * ruleCost7 (orderBound W (addSz W M1)) ≤ (3 * W + 7) * R :=
        Nat.mul_le_mul_left _ hr
      have h2 : 1 + (3 * W + 7) ≤ 4 * P := by dsimp only [P]; omega
      have h3 := Nat.mul_le_mul_right R h2
      rw [Nat.add_mul, Nat.one_mul] at h3; omega
    -- `D := subVecW Qb Qa`: `Qa + D = Qb`, `ZeroAbove Γ' D K`, and `¬ ltVec D 1`.
    let D := subVecW Qb Qa
    have hD : D.maxSz M1 := maxSz_subVecW_simple hQb hQa
    have hQa_D_eq_Qb : FVecEq Γ' (addVecW Qa D) Qb (P * R) := by
      refine fveceq_mono (frege_subVecW_add hΓ' (maxSz_mono hQa hM_M1) (maxSz_mono hQb hM_M1)).2 ?_
      have hr := hrc7_le (addSz W M1) (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2)))
      exact Nat.mul_le_mul (by dsimp only [P]; omega) hr
    have hzQb' : ZeroAbove Γ' Qb K (3 * U) :=
      zeroAbove_mono (hliftZ hQb hzQb) (Nat.le_refl K) (by dsimp only [U]; omega)
    have hzD : ZeroAbove Γ' D K (20 * P * U) := by
      refine zeroAbove_mono
        (frege_zeroAbove_of_le hΓ' (maxSz_mono hQa hM_M1) (maxSz_mono hQb hM_M1) hzQb' hneg_ba).2 (Nat.le_refl K) ?_
      have hr := hrc7_le M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2))))
      have h1 : (3 * W + 5) * (3 * U + ruleCost7 (orderBound W M1)) ≤ (3 * P) * (4 * U) :=
        Nat.mul_le_mul (by dsimp only [P]; omega) (by dsimp only [U]; omega)
      have h2 : 3 * P * (4 * U) = 12 * P * U := by
        rw [Nat.mul_assoc 3, Nat.mul_left_comm P 4, ← Nat.mul_assoc 3 4, ← Nat.mul_assoc]
      have h3 : 2 * (4 * P * R) ≤ 8 * P * U := by
        rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2]; exact Nat.mul_le_mul_left _ (by dsimp only [U]; omega)
      have h4 : 8 * P * U + 12 * P * U = 20 * P * U := by rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    -- Prove `Γ' ⊢ ¬ ltVec D (constVec W 1)` in `10 * P ^ 3 * R`.
    have hneg_D_lt1 : FDerives Γ' (.neg (ltVec D (constVec W 1))) (10 * P ^ 3 * R) := by
      let Γ'' := BForm.and Γ' (ltVec D (constVec W 1))
      have hltD1_sz : (ltVec D (constVec W 1)).bSize ≤ orderBound W M1 :=
        Nat.le_trans (bSize_ltVec_le hD (maxSz_mono (maxSz_constVec W 1) hM1_ge1)) (by
          dsimp only [orderBound]
          have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M1 + 9 ≤ 8 * M1 + 18 by omega); omega)
      have hΓ'' : Γ''.bSize ≤ M2 := by
        have h2 : M1 + orderBound W M1 + 1 ≤ M2 := m_add_orderBound_le_addSz W M1
        dsimp only [Γ'', BForm.bSize]; omega
      have hrM2 : ruleCost M2 ≤ R := hrc_le M2 (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2)))
      have hrM3 : ruleCost M3 ≤ R := hrc_le M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2))
      have hr7M2 : ruleCost7 (orderBound W M2) ≤ R :=
        hrc7_le M2 (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2)))
      have hvM2 : vecStep W M2 ≤ R := hv_le M2 (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2)))
      have hDlt1 : FDerives Γ'' (ltVec D (constVec W 1)) R :=
        ((fderives_andER (fderives_id Γ'')).mono
          (by dsimp only [ruleCost, Γ'', BForm.bSize] at hΓ'' ⊢; omega)).mono hrM2
      have hD0 : FVecEq Γ'' D (zeroVec W) (2 * P * R) := by
        refine fveceq_mono (frege_lt_one_eq_zero hΓ'' (maxSz_mono hD hM1_M2) hM2_ge1 hW1 hDlt1) ?_
        have h1 : (W + 2) * ruleCost7 (orderBound W M2) ≤ P * R := Nat.mul_le_mul (by dsimp only [P]; omega) hr7M2
        have h2 : R ≤ P * R := Nat.le_mul_of_pos_left R h1_P
        have h3 : P * R + P * R = 2 * P * R := by
          conv => lhs; lhs; rw [← Nat.one_mul P]
          conv => lhs; rhs; rw [← Nat.one_mul P]
          rw [← Nat.add_mul, ← Nat.add_mul]
        omega
      have hQa_add0 : FVecEq Γ'' (addVecW Qa D) (addVecW Qa (zeroVec W)) (4 * P ^ 2 * R) := by
        refine fveceq_mono (frege_addVecW_cong_step hΓ'' (maxSz_mono hQa hM_M2) (maxSz_mono hQa hM_M2)
          (maxSz_mono hD hM1_M2) (maxSz_mono (maxSz_zeroVec W) hM2_ge1)
          (fveceq_refl Γ'' Qa hΓ'' (maxSz_mono hQa hM_M2)) hD0) ?_
        have h1 : (W + 12) * (ruleCost M2 + 2 * P * R) ≤ 3 * P ^ 2 * R := by
          have hRP : ruleCost M2 ≤ P * R := Nat.le_trans hrM2 (Nat.le_mul_of_pos_left R h1_P)
          have h3 : P * R + 2 * P * R = 3 * P * R := by
            rw [Nat.mul_assoc 2, Nat.mul_assoc 3, show (3 : Nat) = 1 + 2 from rfl,
                Nat.add_mul 1 2 (P * R), Nat.one_mul]
          rw [← nt_p_3p P R]
          exact Nat.mul_le_mul hW12_P (Nat.le_trans (Nat.add_le_add_right hRP _) (by rw [h3]; exact Nat.le_refl _))
        have h3 : vecStep W M2 ≤ P ^ 2 * R := Nat.le_trans hvM2 (Nat.le_mul_of_pos_left R (Nat.pow_pos h1_P))
        have h4 : 3 * P ^ 2 * R + P ^ 2 * R = 4 * P ^ 2 * R := by
          rw [Nat.mul_assoc 3, Nat.mul_assoc 4, show (4 : Nat) = 3 + 1 from rfl,
              Nat.add_mul 3 1 (P ^ 2 * R), Nat.one_mul]
        exact Nat.le_trans (Nat.add_le_add h1 h3) (by rw [h4]; exact Nat.le_refl _)
      have hQa_z : FVecEq Γ'' (addVecW Qa (zeroVec W)) Qa R :=
        fveceq_mono (frege_addVecW_zeroR_step hΓ'' (maxSz_mono hQa hM_M2) hM2_ge1) hvM2
      have hQa_D_2 : FVecEq Γ'' (addVecW Qa D) Qb (2 * P * R) := fun j => by
        have hl : FDerives Γ'' Γ' (ruleCost M2) :=
          (fderives_andEL (fderives_id Γ'')).mono (by dsimp only [ruleCost, Γ'', BForm.bSize] at hΓ'' ⊢; omega)
        refine (fderives_syl hl (hQa_D_eq_Qb j)).mono ?_
        have h1 := maxSz_addVecW_simple (maxSz_mono hQa hM_M1) hD j
        have h2 := maxSz_mono hQb hM_M2 j
        have hrc : ruleCost M2 + 10 * Γ''.bSize + 8 * Γ'.bSize +
            8 * (BForm.iff (addVecW Qa D j) (Qb j)).bSize + 20 ≤ ruleCost M3 := by
          have : 4 * M2 + 5 ≤ M3 := by
            dsimp only [M3, addSz]; have := Nat.mul_le_mul_right (M2 + 2) (show 32 ≤ 16 * (W + 2) by omega); omega
          dsimp only [ruleCost, BForm.iff, BForm.bSize] at h1 h2 ⊢; omega
        have h3 : R ≤ P * R := Nat.le_mul_of_pos_left R h1_P
        have h4 : P * R + P * R = 2 * P * R := by
          rw [Nat.mul_assoc 2, show (2 : Nat) = 1 + 1 from rfl, Nat.add_mul 1 1 (P * R), Nat.one_mul]
        exact Nat.le_trans (by
          have : ruleCost M2 + P * R + 10 * Γ''.bSize + 8 * Γ'.bSize +
              8 * (BForm.iff (addVecW Qa D j) (Qb j)).bSize + 20 =
              P * R + (ruleCost M2 + 10 * Γ''.bSize + 8 * Γ'.bSize +
                8 * (BForm.iff (addVecW Qa D j) (Qb j)).bSize + 20) := by omega
          rw [this]; exact Nat.add_le_add_left (Nat.le_trans hrc (Nat.le_trans hrM3 h3)) _)
          (by rw [h4]; exact Nat.le_refl _)
      have hQa_eq_Qb : FVecEq Γ'' Qa Qb (6 * P ^ 2 * R) := by
        refine fveceq_mono (fveceq_trans (M := M2) hΓ'' (maxSz_mono hQa hM_M2)
          (maxSz_addVecW_simple (maxSz_mono hQa hM_M1) hD) (maxSz_mono hQb hM_M2)
          (fveceq_symm hΓ'' (maxSz_addVecW_simple (maxSz_mono hQa hM_M1) hD) (maxSz_mono hQa hM_M2)
            (fveceq_trans hΓ'' (maxSz_addVecW_simple (maxSz_mono hQa hM_M1) hD)
              (maxSz_addVecW_simple (maxSz_mono hQa hM_M1) (maxSz_mono (maxSz_zeroVec W) hM1_ge1))
              (maxSz_mono hQa hM_M2) hQa_add0 hQa_z)) hQa_D_2) ?_
        have h3 : 2 * P ^ 2 * R + 4 * P ^ 2 * R = 6 * P ^ 2 * R := by
          rw [Nat.mul_assoc 2, Nat.mul_assoc 4, Nat.mul_assoc 6, show (6 : Nat) = 2 + 4 from rfl,
              Nat.add_mul 2 4 (P ^ 2 * R)]
        have h4 : 2 * P + 4 ≤ 2 * P ^ 2 := by
          rw [Nat.pow_two]; have : 16 * P ≤ P * P := Nat.mul_le_mul_right P (by dsimp only [P]; omega); omega
        have h5 : 2 * P * R + 4 * R ≤ 2 * P ^ 2 * R := by
          have := Nat.mul_le_mul_right R h4
          rw [Nat.add_mul (2 * P) 4 R] at this
          exact this
        have hstep : 4 * P ^ 2 * R + R + ruleCost M2 + ruleCost M2 + 2 * P * R + ruleCost M2 ≤
            4 * P ^ 2 * R + R + R + R + 2 * P * R + R :=
          Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hrM2 _) hrM2) _) hrM2
        exact Nat.le_trans hstep (nt_eq_qb_le h5 h3 (Nat.le_refl _))
      have hcong : FDerives Γ'' (BForm.iff (ltVec Qa Qb) (ltVec Qa Qa)) (8 * P ^ 3 * R) := by
        refine (frege_ltVec_cong hΓ'' (maxSz_mono hQa hM_M2) (maxSz_mono hQa hM_M2)
          (maxSz_mono hQb hM_M2) (maxSz_mono hQa hM_M2)
          (fveceq_refl Γ'' Qa hΓ'' (maxSz_mono hQa hM_M2))
          (fveceq_symm hΓ'' (maxSz_mono hQa hM_M2) (maxSz_mono hQb hM_M2) hQa_eq_Qb)).mono ?_
        have h1 : ruleCost M2 + (6 * P ^ 2 * R + ruleCost M2) + ruleCost7 (orderBound W M2) ≤ 8 * P ^ 2 * R := by
          have ha : 3 * R ≤ 2 * P ^ 2 * R :=
            Nat.mul_le_mul_right R (Nat.le_trans (by decide : 3 ≤ 2 * 16 ^ 2)
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by dsimp only [P]; omega) 2)))
          have hb : 6 * P ^ 2 * R + 2 * P ^ 2 * R = 8 * P ^ 2 * R := by
            rw [Nat.mul_assoc 6, Nat.mul_assoc 2, Nat.mul_assoc 8, show (8 : Nat) = 6 + 2 from rfl,
                Nat.add_mul 6 2 (P ^ 2 * R)]
          have hc : ruleCost M2 + (6 * P ^ 2 * R + ruleCost M2) + ruleCost7 (orderBound W M2) ≤
              6 * P ^ 2 * R + 3 * R := by
            have := Nat.add_le_add (Nat.add_le_add hrM2 (Nat.add_le_add_left hrM2 (6 * P ^ 2 * R))) hr7M2
            refine Nat.le_trans this ?_
            rw [nt_add_mid_eq R (6 * P ^ 2 * R) R, show R + R + R = 3 * R by omega]
            exact Nat.le_refl _
          exact Nat.le_trans hc (by rw [← hb]; exact Nat.add_le_add_left ha _)
        have h2 : (W + 1) * (8 * P ^ 2 * R) ≤ 8 * P ^ 3 * R := by
          calc (W + 1) * (8 * P ^ 2 * R) ≤ P * (8 * P ^ 2 * R) := Nat.mul_le_mul_right _ (by dsimp only [P]; omega)
            _ = 8 * (P * P ^ 2) * R := by rw [← Nat.mul_assoc, Nat.mul_left_comm P 8, Nat.mul_assoc 8]
            _ = 8 * P ^ 3 * R := by rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ P 2, Nat.mul_comm P]
        exact Nat.le_trans (Nat.mul_le_mul_left _ h1) h2
      have hlt_ab_2 : FDerives Γ'' (ltVec Qa Qb) (2 * R) := by
        have hl : FDerives Γ'' Γ' (ruleCost M2) :=
          (fderives_andEL (fderives_id Γ'')).mono (by dsimp only [ruleCost, Γ'', BForm.bSize] at hΓ'' ⊢; omega)
        refine (fderives_syl hl hlt_ab).mono ?_
        have hlt_le : (ltVec Qa Qb).bSize ≤ M2 :=
          Nat.le_trans hlt_ab_sz (Nat.le_trans (orderBound_bounds W M).2.2 hM1_M2)
        have h1 : ruleCost M2 + 10 * Γ''.bSize + 8 * Γ'.bSize + 8 * (ltVec Qa Qb).bSize + 20 ≤ R := by
          have hlin : 10 * Γ''.bSize + 8 * Γ'.bSize + 8 * (ltVec Qa Qb).bSize + 20 ≤ ruleCost M2 := by
            dsimp only [ruleCost]; omega
          have h2 : ruleCost M2 + ruleCost M2 ≤ ruleCost M3 := two_ruleCost_le_addSz W M2
          exact Nat.le_trans (Nat.le_trans (by
            rw [Nat.add_assoc (ruleCost M2), Nat.add_assoc (ruleCost M2), Nat.add_assoc (ruleCost M2)]
            exact Nat.add_le_add_left hlin (ruleCost M2)) h2) hrM3
        have h2 : ruleCost M2 + R + 10 * Γ''.bSize + 8 * Γ'.bSize + 8 * (ltVec Qa Qb).bSize + 20 =
            R + (ruleCost M2 + 10 * Γ''.bSize + 8 * Γ'.bSize + 8 * (ltVec Qa Qb).bSize + 20) := by omega
        rw [h2, show 2 * R = R + R by omega]; exact Nat.add_le_add_left h1 R
      have hlt_aa_sz : (ltVec Qa Qa).bSize ≤ M2 :=
        Nat.le_trans (hlt_sz hQa hQa) (Nat.le_trans (orderBound_bounds W M).2.2 hM1_M2)
      have hlt_ab_M2 : (ltVec Qa Qb).bSize ≤ M2 :=
        Nat.le_trans hlt_ab_sz (Nat.le_trans (orderBound_bounds W M).2.2 hM1_M2)
      have hlt_aa : FDerives Γ'' (ltVec Qa Qa) (9 * P ^ 3 * R) := by
        refine (fderives_iff_mp hcong hlt_ab_2).mono ?_
        have hlin : 40 * (Γ''.bSize + (ltVec Qa Qb).bSize + (ltVec Qa Qa).bSize) + 80 ≤ R :=
          Nat.le_trans (by dsimp only [ruleCost]; omega : _ ≤ ruleCost M2) hrM2
        have h1 : 2 * R + R ≤ P ^ 3 * R :=
          Nat.le_trans (by omega : 2 * R + R ≤ 3 * R)
            (Nat.mul_le_mul_right R (Nat.le_trans (by decide : 3 ≤ 16 ^ 3)
              (Nat.pow_le_pow_left (by dsimp only [P]; omega) 3)))
        have h2 : 8 * P ^ 3 * R + P ^ 3 * R = 9 * P ^ 3 * R := by
          rw [Nat.mul_assoc 8, Nat.mul_assoc 9, show (9 : Nat) = 8 + 1 from rfl,
              Nat.add_mul 8 1 (P ^ 3 * R), Nat.one_mul]
        rw [nt_add_assoc_3 (8 * P ^ 3 * R) (2 * R), ← h2]
        exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left hlin _) h1) _
      have hneg_aa : FDerives Γ'' (.neg (ltVec Qa Qa)) (P * R) :=
        (frege_ltVec_irrefl hΓ'' (maxSz_mono hQa hM_M2)).mono (Nat.mul_le_mul (by dsimp only [P]; omega) hr7M2)
      refine (fderives_neg_intro (M := M2) (Nat.le_trans hΓ' hM1_M2)
        (Nat.le_trans hltD1_sz (orderBound_bounds W M1).2.2) hlt_aa_sz hlt_aa hneg_aa).mono ?_
      have h1 : P * R + R ≤ P ^ 3 * R := by
        have ha : P + 1 ≤ P ^ 3 := by
          rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.pow_two]
          have hpp : 16 * 16 ≤ P * P := Nat.mul_le_mul (by dsimp only [P]; omega) (by dsimp only [P]; omega)
          have : 16 * 16 * P ≤ P * P * P := Nat.mul_le_mul_right P hpp
          omega
        have hb := Nat.mul_le_mul_right R ha
        rw [Nat.add_mul, Nat.one_mul] at hb; exact hb
      have h2 : 9 * P ^ 3 * R + P ^ 3 * R = 10 * P ^ 3 * R := by
        rw [Nat.mul_assoc 9, Nat.mul_assoc 10, show (10 : Nat) = 9 + 1 from rfl, Nat.add_mul, Nat.one_mul]
      exact nt_neg_intro_le hrM2 h1 h2
    -- `D' := subVecW D (constVec W 1)` satisfies `1 + D' = D` and `ZeroAbove Γ' D' K`.
    let D' := subVecW D (constVec W 1)
    have hD' : D'.maxSz M2 := maxSz_subVecW_simple hD (maxSz_mono (maxSz_constVec W 1) hM1_ge1)
    have h1_D'_eq_D : FVecEq Γ' (addVecW (constVec W 1) D') D (P * R) := by
      refine fveceq_mono (frege_subVecW_add hΓ' (maxSz_mono (maxSz_constVec W 1) hM1_ge1) hD).2 ?_
      exact Nat.mul_le_mul (by dsimp only [P]; omega)
        (hrc7_le (addSz W M1) (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2))))
    have hzD' : ZeroAbove Γ' D' K (100 * P ^ 3 * U) := by
      refine zeroAbove_mono
        (frege_zeroAbove_of_le hΓ' (maxSz_mono (maxSz_constVec W 1) hM1_ge1) hD hzD hneg_D_lt1).2 (Nat.le_refl K) ?_
      have hr := hrc7_le M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2))))
      have h1 : 20 * P * U + ruleCost7 (orderBound W M1) ≤ 21 * P * U := by
        have ha : R ≤ P * U := Nat.le_trans (by dsimp only [U]; omega) (Nat.le_mul_of_pos_left U h1_P)
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hr ha) _) (by rw [nt_20_21 P U]; exact Nat.le_refl _)
      have h2 : (3 * W + 5) * (20 * P * U + ruleCost7 (orderBound W M1)) ≤ 63 * P ^ 3 * U := by
        have ha : (3 * W + 5) * (21 * P * U) ≤ (3 * P) * (21 * P * U) :=
          Nat.mul_le_mul_right _ (by dsimp only [P]; omega)
        have hc : 63 * P ^ 2 * U ≤ 63 * P ^ 3 * U :=
          Nat.mul_le_mul_right U (Nat.mul_le_mul_left 63 (poly_pow_le (by omega : 2 ≤ 3)))
        exact Nat.le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_trans ha (by rw [nt_3_21 P U]; exact hc))
      have h3 : 2 * (10 * P ^ 3 * R) ≤ 20 * P ^ 3 * U := by
        have : 2 * (10 * P ^ 3 * R) = 20 * P ^ 3 * R := by rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
        rw [this]; exact Nat.mul_le_mul_left _ (by dsimp only [U]; omega)
      have h4 : 20 * P ^ 3 * U + 63 * P ^ 3 * U ≤ 100 * P ^ 3 * U := by
        rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_trans (Nat.add_le_add h3 h2) h4
    -- Step A + B + C: derive `Y2 = addVecW mVec (addVecW (mulVecW D' mVec) Rb) = Ra` in `14 * P ^ 7 * U`.
    have hQaD_M2 : (addVecW Qa D).maxSz M2 := maxSz_addVecW_simple (maxSz_mono hQa hM_M1) hD
    have h1D'_M3 : (addVecW (constVec W 1) D').maxSz M3 :=
      maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W 1) hM2_ge1) hD'
    have hQbm_B : (mulVecW Qb mVec).maxSz B := maxSz_mono (maxSz_mulVecW_simple hQb hMvec) (mulSz_mono hM_M3)
    have hQam_B : (mulVecW Qa mVec).maxSz B := maxSz_mono (maxSz_mulVecW_simple hQa hMvec) (mulSz_mono hM_M3)
    have hDm_B : (mulVecW D mVec).maxSz B :=
      maxSz_mono (maxSz_mulVecW_simple hD (maxSz_mono hMvec hM_M1)) (mulSz_mono (Nat.le_trans hM1_M2 hM2_M3))
    have hD'm_B : (mulVecW D' mVec).maxSz B :=
      maxSz_mono (maxSz_mulVecW_simple hD' (maxSz_mono hMvec hM_M2)) (mulSz_mono hM2_M3)
    have h1m_B : (mulVecW (constVec W 1) mVec).maxSz B :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W 1) hM) hMvec) (mulSz_mono hM_M3)
    have hQaDm_B : (mulVecW (addVecW Qa D) mVec).maxSz B :=
      maxSz_mono (maxSz_mulVecW_simple hQaD_M2 (maxSz_mono hMvec hM_M2)) (mulSz_mono hM2_M3)
    have h1D'm_B : (mulVecW (addVecW (constVec W 1) D') mVec).maxSz B :=
      maxSz_mulVecW_simple h1D'_M3 (maxSz_mono hMvec hM_M3)
    have hmul_cong_bound : ∀ (X : Nat), X ≤ M3 →
        (W + 4) * (W + 12) ^ 2 * ((P * R + ruleCost X) + ruleCost X) + mulStep W X ≤ 4 * P ^ 4 * R := by
      intro X hX
      have hrX : ruleCost X ≤ R := hrc_le X (Nat.le_trans hX (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2)))
      have hmX : mulStep W X ≤ R := hms_le X (Nat.le_trans hX hM3_B)
      have ha : (P * R + ruleCost X) + ruleCost X ≤ 3 * P * R := by
        have hRP : R ≤ P * R := Nat.le_mul_of_pos_left R h1_P
        exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans hrX hRP) _) (Nat.le_trans hrX hRP))
          (by rw [nt_add_3pr P R]; exact Nat.le_refl _)
      have hb : (W + 4) * (W + 12) ^ 2 ≤ P ^ 3 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ P 2, Nat.mul_comm (P ^ 2) P]
        exact Nat.mul_le_mul hW4_P (Nat.pow_le_pow_left hW12_P 2)
      have hc : (W + 4) * (W + 12) ^ 2 * ((P * R + ruleCost X) + ruleCost X) ≤ 3 * P ^ 4 * R :=
        Nat.le_trans (Nat.mul_le_mul hb ha) (by rw [nt_p3_3p P R]; exact Nat.le_refl _)
      have hd : mulStep W X ≤ P ^ 4 * R := Nat.le_trans hmX (Nat.le_mul_of_pos_left R (Nat.pow_pos h1_P))
      have he : 3 * P ^ 4 * R + P ^ 4 * R = 4 * P ^ 4 * R := by
        rw [Nat.mul_assoc 3, Nat.mul_assoc 4, show (4 : Nat) = 3 + 1 from rfl, Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans (Nat.add_le_add hc hd) (by rw [he]; exact Nat.le_refl _)
    have hsA1 : FVecEq Γ' (mulVecW Qb mVec) (mulVecW (addVecW Qa D) mVec) (4 * P ^ 4 * R) :=
      fveceq_mono (frege_mulVecW_cong (M := M2) hΓ'2 (maxSz_mono hQb hM_M2) hQaD_M2
        (maxSz_mono hMvec hM_M2) (maxSz_mono hMvec hM_M2) hM2_ge1
        (fveceq_symm hΓ'2 hQaD_M2 (maxSz_mono hQb hM_M2) hQa_D_eq_Qb)
        (fveceq_refl Γ' mVec hΓ'2 (maxSz_mono hMvec hM_M2))) (hmul_cong_bound M2 hM2_M3)
    have hsA2 : FVecEq Γ' (mulVecW (addVecW Qa D) mVec) (addVecW (mulVecW Qa mVec) (mulVecW D mVec)) (4 * P * R) :=
      fveceq_mono (frege_mulVecW_distribL hΓ' (maxSz_mono hQa hM_M1) hD (maxSz_mono hMvec hM_M1) hM1_ge1)
        (Nat.le_trans (hms_le M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_B)))
          (Nat.le_mul_of_pos_left R (by omega)))
    have hsB1 : FVecEq Γ' (mulVecW D mVec) (mulVecW (addVecW (constVec W 1) D') mVec) (4 * P ^ 4 * R) :=
      fveceq_mono (frege_mulVecW_cong (M := M3) hΓ'3 (maxSz_mono hD (Nat.le_trans hM1_M2 hM2_M3)) h1D'_M3
        (maxSz_mono hMvec hM_M3) (maxSz_mono hMvec hM_M3) hM3_ge1
        (fveceq_symm hΓ'3 h1D'_M3 (maxSz_mono hD (Nat.le_trans hM1_M2 hM2_M3)) h1_D'_eq_D)
        (fveceq_refl Γ' mVec hΓ'3 (maxSz_mono hMvec hM_M3))) (hmul_cong_bound M3 (Nat.le_refl M3))
    have hsB2 : FVecEq Γ' (mulVecW (addVecW (constVec W 1) D') mVec)
        (addVecW (mulVecW (constVec W 1) mVec) (mulVecW D' mVec)) (4 * P * R) :=
      fveceq_mono (frege_mulVecW_distribL hΓ'2 (maxSz_mono (maxSz_constVec W 1) hM2_ge1) hD'
        (maxSz_mono hMvec hM_M2) hM2_ge1)
        (Nat.le_trans (hms_le M2 (Nat.le_trans hM2_M3 hM3_B)) (Nat.le_mul_of_pos_left R (by omega)))
    have hsB3 : FVecEq Γ' (mulVecW (constVec W 1) mVec) mVec (4 * P * R) :=
      fveceq_mono (frege_mulVecW_oneL hΓ'2 (maxSz_mono hMvec hM_M2) hM2_ge1)
        (Nat.mul_le_mul (show 2 ≤ 4 * P by dsimp only [P]; omega)
          (ringStep_mono (Nat.le_trans hM2_M3 hM3_B)))
    have hsB4 : FVecEq Γ' (addVecW (mulVecW (constVec W 1) mVec) (mulVecW D' mVec))
        (addVecW mVec (mulVecW D' mVec)) (6 * P ^ 2 * R) := by
      refine fveceq_mono (frege_addVecW_cong_step hΓ'B h1m_B (maxSz_mono hMvec hM_B) hD'm_B hD'm_B
        hsB3 (fveceq_refl Γ' _ hΓ'B hD'm_B)) ?_
      have hrB : ruleCost B ≤ R := hrc_le B (Nat.le_trans hB1 hB2)
      have hvB : vecStep W B ≤ R := hv_le B (Nat.le_trans hB1 hB2)
      have h1 : 4 * P * R + ruleCost B ≤ 5 * P * R :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hrB (Nat.le_mul_of_pos_left R h1_P)) _)
          (by rw [nt_add_one_coeff 4 P R]; exact Nat.le_refl _)
      have ha : (W + 12) * (4 * P * R + ruleCost B) ≤ 5 * P ^ 2 * R :=
        Nat.le_trans (Nat.mul_le_mul hW12_P h1) (by rw [nt_p_mul_c 5 P R]; exact Nat.le_refl _)
      have hb : vecStep W B ≤ P ^ 2 * R := Nat.le_trans hvB (nt_unit_le_pow h1_P)
      exact Nat.le_trans (Nat.add_le_add ha hb) (by rw [nt_add_one_coeff 5 (P ^ 2) R]; exact Nat.le_refl _)
    have hDm_eq : FVecEq Γ' (mulVecW D mVec) (addVecW mVec (mulVecW D' mVec)) (6 * P ^ 4 * R) := by
      refine fveceq_mono (fveceq_trans (M := addSz W B) (Nat.le_trans hΓ'B hB1) (maxSz_mono hDm_B hB1)
        (maxSz_addVecW_simple h1m_B hD'm_B) (maxSz_addVecW_simple (maxSz_mono hMvec hM_B) hD'm_B)
        (fveceq_trans (M := addSz W B) (Nat.le_trans hΓ'B hB1) (maxSz_mono hDm_B hB1)
          (maxSz_mono h1D'm_B hB1) (maxSz_addVecW_simple h1m_B hD'm_B) hsB1 hsB2) hsB4) ?_
      have hr : ruleCost (addSz W B) ≤ R := hrc_le (addSz W B) hB2
      have h1 : 4 * P * R + 6 * P ^ 2 * R + 2 * R ≤ 2 * P ^ 4 * R := by
        have hP4 : 4 * P + 6 * P ^ 2 + 2 ≤ 2 * P ^ 4 := by
          have hp12 : P ≤ P ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right P h1_P
          have hp24 : 12 * P ^ 2 ≤ 2 * P ^ 4 := by
            rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
            have h6 : 12 ≤ 2 * P ^ 2 := by
              have : 16 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by dsimp only [P]; omega) 2; omega
            have := Nat.mul_le_mul_right (P ^ 2) h6
            rw [Nat.mul_assoc 2 (P ^ 2) (P ^ 2)] at this; exact this
          have h12 : 1 ≤ P ^ 2 := Nat.pow_pos h1_P
          omega
        have := Nat.mul_le_mul_right R hP4
        rw [Nat.add_mul (4 * P + 6 * P ^ 2) 2 R, Nat.add_mul (4 * P) (6 * P ^ 2) R] at this; exact this
      have htot : 4 * P ^ 4 * R + (4 * P * R + 6 * P ^ 2 * R + 2 * R) ≤ 6 * P ^ 4 * R :=
        Nat.le_trans (Nat.add_le_add_left h1 _) (by rw [nt_mul_add_coeff 4 2 (P ^ 4) R]; exact Nat.le_refl _)
      exact nt_add_double_le hr htot
    have hQbm_eq : FVecEq Γ' (mulVecW Qb mVec)
        (addVecW (mulVecW Qa mVec) (addVecW mVec (mulVecW D' mVec))) (8 * P ^ 5 * R) := by
      refine fveceq_mono (fveceq_trans (M := addSz W (addSz W B)) hΓ'B2 (maxSz_mono hQbm_B (Nat.le_trans hB1 hB2))
        (maxSz_mono (maxSz_addVecW_simple hQam_B hDm_B) hB2)
        (maxSz_addVecW_simple (maxSz_mono hQam_B hB1) (maxSz_addVecW_simple (maxSz_mono hMvec hM_B) hD'm_B))
        (fveceq_trans (M := addSz W B) (Nat.le_trans hΓ'B hB1) (maxSz_mono hQbm_B hB1)
          (maxSz_mono hQaDm_B hB1) (maxSz_addVecW_simple hQam_B hDm_B) hsA1 hsA2)
        (frege_addVecW_cong_step (M := addSz W B) (Nat.le_trans hΓ'B hB1)
          (maxSz_mono hQam_B hB1) (maxSz_mono hQam_B hB1) (maxSz_mono hDm_B hB1)
          (maxSz_addVecW_simple (maxSz_mono hMvec hM_B) hD'm_B)
          (fveceq_refl Γ' _ (Nat.le_trans hΓ'B hB1) (maxSz_mono hQam_B hB1)) hDm_eq)) ?_
      have hr1 : ruleCost (addSz W B) ≤ R := hrc_le (addSz W B) hB2
      have hr2 : ruleCost (addSz W (addSz W B)) ≤ R := hrc_le _ (Nat.le_refl _)
      have hv1 : vecStep W (addSz W B) ≤ R := hv_le (addSz W B) hB2
      have h1 : (W + 12) * (ruleCost (addSz W B) + 6 * P ^ 4 * R) ≤ 7 * P ^ 5 * R := by
        have ha : ruleCost (addSz W B) + 6 * P ^ 4 * R ≤ 7 * P ^ 4 * R :=
          Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hr1 (nt_unit_le_pow h1_P)) _)
            (by rw [nt_one_add_coeff 6 (P ^ 4) R]; exact Nat.le_refl _)
        exact Nat.le_trans (Nat.mul_le_mul hW12_P ha) (by rw [nt_p_mul_cpow 7 4 P R]; exact Nat.le_refl _)
      have h2 : 4 * P ^ 4 * R + 4 * P * R + 3 * R ≤ P ^ 5 * R := by
        have ha : 4 * P ^ 4 + 4 * P + 3 ≤ P ^ 5 := by
          have h14 : P ≤ P ^ 4 := by
            have := poly_pow_le (W := W) (show 1 ≤ 4 by omega); simp only [Nat.pow_one] at this; exact this
          have h45 : 9 * P ^ 4 ≤ P ^ 5 := by
            rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ P 4, Nat.mul_comm (P ^ 4) P]
            exact Nat.mul_le_mul_right _ (by dsimp only [P]; omega)
          have : 1 ≤ P ^ 4 := Nat.pow_pos h1_P
          omega
        have hb := Nat.mul_le_mul_right R ha
        rw [Nat.add_mul (4 * P ^ 4 + 4 * P) 3 R, Nat.add_mul (4 * P ^ 4) (4 * P) R] at hb; exact hb
      have h3 : 7 * P ^ 5 * R + P ^ 5 * R = 8 * P ^ 5 * R := nt_add_one_coeff 7 (P ^ 5) R
      exact nt_qbm_sum_le hr1 h1 hv1 hr2 (by rw [← h3]; exact Nat.add_le_add_left h2 _)
    have heqAB'_B : FVecEq Γ' (addVecW (mulVecW Qb mVec) Rb) (addVecW (mulVecW Qa mVec) Ra) (3 * U) := fun j => by
      have hl : FDerives Γ' Γ (ruleCost M1) :=
        (fderives_andEL (fderives_id Γ')).mono (by dsimp only [ruleCost, Γ', BForm.bSize] at hΓ' ⊢; omega)
      refine (fderives_syl hl (heqAB j)).mono ?_
      have h1 : (addVecW (mulVecW Qb mVec) Rb j).bSize ≤ addSz W (addSz W B) :=
        Nat.le_trans (maxSz_addVecW_simple hQbm_B (maxSz_mono hRb hM_B) j) hB2
      have h2 : (addVecW (mulVecW Qa mVec) Ra j).bSize ≤ addSz W (addSz W B) :=
        Nat.le_trans (maxSz_addVecW_simple hQam_B (maxSz_mono hRa hM_B) j) hB2
      have hΓB2 : Γ.bSize ≤ addSz W (addSz W B) := Nat.le_trans hΓ (Nat.le_trans hM_B (Nat.le_trans hB1 hB2))
      have hr : ruleCost M1 ≤ ruleCost (addSz W (addSz W B)) :=
        ruleCost_mono (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2))))
      have hrc2 : ruleCost (addSz W (addSz W B)) ≤ R := hrc_le _ (Nat.le_refl _)
      have hSU : S₂' ≤ U := Nat.le_trans hS₂' (Nat.add_le_add_right (Nat.le_add_left S₂ _) R)
      have hRU : R ≤ U := Nat.le_add_left R _
      exact nt_heqAB_cut_le h1 h2 hΓ'B2 hΓB2 hr hrc2 hSU hRU
    let X1 := addVecW (mulVecW Qa mVec) (addVecW mVec (mulVecW D' mVec))
    let Y1 := addVecW (addVecW mVec (mulVecW D' mVec)) Rb
    let Y2 := addVecW mVec (addVecW (mulVecW D' mVec) Rb)
    let B3 := addSz W (addSz W (addSz W B))
    have hB2_B3 : addSz W (addSz W B) ≤ B3 := (le_addSz W _).1
    have hΓ'B3 : Γ'.bSize ≤ B3 := Nat.le_trans hΓ'B2 hB2_B3
    have hX1_B2 : X1.maxSz (addSz W (addSz W B)) :=
      maxSz_addVecW_simple (maxSz_mono hQam_B hB1) (maxSz_addVecW_simple (maxSz_mono hMvec hM_B) hD'm_B)
    have hY1_B2 : Y1.maxSz (addSz W (addSz W B)) :=
      maxSz_addVecW_simple (maxSz_addVecW_simple (maxSz_mono hMvec hM_B) hD'm_B)
        (maxSz_mono hRb (Nat.le_trans hM_B hB1))
    have hY2_B2 : Y2.maxSz (addSz W (addSz W B)) :=
      maxSz_addVecW_simple (maxSz_mono hMvec (Nat.le_trans hM_B hB1))
        (maxSz_addVecW_simple hD'm_B (maxSz_mono hRb hM_B))
    have hstep1 := frege_addVecW_cong_step (M := addSz W (addSz W B)) hΓ'B2
      (maxSz_mono hQbm_B (Nat.le_trans hB1 hB2)) hX1_B2
      (maxSz_mono hRb (Nat.le_trans hM_B (Nat.le_trans hB1 hB2)))
      (maxSz_mono hRb (Nat.le_trans hM_B (Nat.le_trans hB1 hB2)))
      hQbm_eq (fveceq_refl Γ' Rb hΓ'B2 (maxSz_mono hRb (Nat.le_trans hM_B (Nat.le_trans hB1 hB2))))
    have hstep2 := frege_addVecW_assoc_step (M := addSz W B) (Nat.le_trans hΓ'B hB1)
      (maxSz_mono hQam_B hB1) (maxSz_addVecW_simple (maxSz_mono hMvec hM_B) hD'm_B)
      (maxSz_mono hRb (Nat.le_trans hM_B hB1))
    have hstep3 := frege_addVecW_cong_step (M := addSz W (addSz W B)) hΓ'B2
      (maxSz_mono hQam_B (Nat.le_trans hB1 hB2)) (maxSz_mono hQam_B (Nat.le_trans hB1 hB2))
      hY1_B2 hY2_B2 (fveceq_refl Γ' _ hΓ'B2 (maxSz_mono hQam_B (Nat.le_trans hB1 hB2)))
      (frege_addVecW_assoc_step (M := B) hΓ'B (maxSz_mono hMvec hM_B) hD'm_B (maxSz_mono hRb hM_B))
    have hRU : R ≤ U := Nat.le_add_left R _
    have hS0U : S₀ ≤ U :=
      Nat.le_trans (Nat.le_add_right S₀ S₁) (Nat.le_trans (Nat.le_add_right _ S₂) (Nat.le_add_right _ R))
    have hS1U : S₁ ≤ U :=
      Nat.le_trans (Nat.le_add_left S₁ S₀) (Nat.le_trans (Nat.le_add_right _ S₂) (Nat.le_add_right _ R))
    have hQam_eq : FVecEq Γ' (addVecW (mulVecW Qa mVec) Y2) (addVecW (mulVecW Qa mVec) Ra) (12 * P ^ 6 * U) := by
      refine fveceq_mono (fveceq_trans (M := B3) hΓ'B3
        (maxSz_addVecW_simple (maxSz_mono hQam_B (Nat.le_trans hB1 hB2)) hY2_B2)
        (maxSz_mono (maxSz_addVecW_simple hQbm_B (maxSz_mono hRb hM_B)) (Nat.le_trans hB2 hB2_B3))
        (maxSz_mono (maxSz_addVecW_simple hQam_B (maxSz_mono hRa hM_B)) (Nat.le_trans hB2 hB2_B3))
        (fveceq_symm hΓ'B3
          (maxSz_mono (maxSz_addVecW_simple hQbm_B (maxSz_mono hRb hM_B)) (Nat.le_trans hB2 hB2_B3))
          (maxSz_addVecW_simple (maxSz_mono hQam_B (Nat.le_trans hB1 hB2)) hY2_B2)
          (fveceq_trans (M := B3) hΓ'B3
            (maxSz_mono (maxSz_addVecW_simple hQbm_B (maxSz_mono hRb hM_B)) (Nat.le_trans hB2 hB2_B3))
            (maxSz_addVecW_simple (maxSz_mono hQam_B (Nat.le_trans hB1 hB2)) hY1_B2)
            (maxSz_addVecW_simple (maxSz_mono hQam_B (Nat.le_trans hB1 hB2)) hY2_B2)
            (fveceq_trans (M := B3) hΓ'B3
              (maxSz_mono (maxSz_addVecW_simple hQbm_B (maxSz_mono hRb hM_B)) (Nat.le_trans hB2 hB2_B3))
              (maxSz_addVecW_simple hX1_B2 (maxSz_mono hRb (Nat.le_trans hM_B (Nat.le_trans hB1 hB2))))
              (maxSz_addVecW_simple (maxSz_mono hQam_B (Nat.le_trans hB1 hB2)) hY1_B2)
              hstep1 hstep2)
            hstep3))
        heqAB'_B) ?_
      have hr2 : ruleCost (addSz W (addSz W B)) ≤ R := hrc_le _ (Nat.le_refl _)
      have hrc_B3 : ruleCost B3 ≤ R := by
        let B0 := sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W B)))))
        have h1 := Nat.le_trans (addSz_mono (addSz_mono (addSz_mono hB_B0)))
          (addSz_le_12_csaCarryBound W (addSz W (addSz W B0)))
        have hrc_r7 : ruleCost B3 ≤ ruleCost7 B3 := by dsimp only [ruleCost, ruleCost7]; omega
        have h2 : ruleCost B3 ≤ vecStep W (addSz W (addSz W B0)) :=
          Nat.le_trans hrc_r7
            (Nat.le_trans (ruleCost7_mono h1) (Nat.le_mul_of_pos_left _ (by omega)))
        exact Nat.le_trans (Nat.le_trans h2 (Nat.le_add_left _ _)) (Nat.le_mul_of_pos_left _ hposR)
      have hv0 : vecStep W B ≤ R := hv_le B (Nat.le_trans hB1 hB2)
      have hv1 : vecStep W (addSz W B) ≤ R := hv_le (addSz W B) hB2
      have hv2 : vecStep W (addSz W (addSz W B)) ≤ R := hv_le _ (Nat.le_refl _)
      have h1 : (W + 12) * (8 * P ^ 5 * R + ruleCost (addSz W (addSz W B))) ≤ 9 * P ^ 6 * U := by
        have ha : 8 * P ^ 5 * R + ruleCost (addSz W (addSz W B)) ≤ 9 * P ^ 5 * U :=
          Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hRU)
              (Nat.le_trans hr2 (Nat.le_trans hRU (nt_unit_le_pow h1_P))))
            (by rw [nt_add_one_coeff 8 (P ^ 5) U]; exact Nat.le_refl _)
        exact Nat.le_trans (Nat.mul_le_mul hW12_P ha) (by rw [nt_p_mul_cpow 9 5 P U]; exact Nat.le_refl _)
      have h2 : (W + 12) * (ruleCost (addSz W (addSz W B)) + vecStep W B) ≤ 2 * P * U := by
        have ha : ruleCost (addSz W (addSz W B)) + vecStep W B ≤ 2 * U :=
          Nat.le_trans (Nat.add_le_add (Nat.le_trans hr2 hRU) (Nat.le_trans hv0 hRU))
            (Nat.le_of_eq (Nat.two_mul U).symm)
        calc _ ≤ P * (2 * U) := Nat.mul_le_mul hW12_P ha
          _ = 2 * P * U := by rw [← Nat.mul_assoc, Nat.mul_comm P 2]
      have h3 : 2 * P * U + 3 * U + 7 * R ≤ 3 * P ^ 6 * U := by
        have hP6 : 2 * P + 10 ≤ 3 * P ^ 6 := by
          have h16 : P ≤ P ^ 6 := by
            have := poly_pow_le (W := W) (show 1 ≤ 6 by omega); simp only [Nat.pow_one] at this; exact this
          have h10 : 10 ≤ P ^ 6 := Nat.le_trans (show 10 ≤ P by dsimp only [P]; omega) h16
          have h3eq : 2 * P ^ 6 + P ^ 6 = 3 * P ^ 6 := by
            rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul 2 1 (P ^ 6), Nat.one_mul]
          rw [← h3eq]; exact Nat.add_le_add (Nat.mul_le_mul_left 2 h16) h10
        have hmul := Nat.mul_le_mul_right U hP6
        rw [Nat.add_mul (2 * P) 10 U] at hmul
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hRU) _)
          (by rw [Nat.add_assoc (2 * P * U), show 3 * U + 7 * U = 10 * U by rw [← Nat.add_mul]]; exact hmul)
      have h4 : 9 * P ^ 6 * U + 3 * P ^ 6 * U = 12 * P ^ 6 * U := nt_mul_add_coeff 9 3 (P ^ 6) U
      exact nt_qam_sum_le h1 hv2 hv1 hrc_B3 h2 hv2 hrc_B3 hrc_B3 hrc_B3 (by
        rw [← h4]; exact Nat.add_le_add_left h3 _)
    have hY2_eq_Ra : FVecEq Γ' Y2 Ra (14 * P ^ 7 * U) := by
      refine fveceq_mono (frege_addVecW_cancelL (M := addSz W (addSz W B)) hΓ'B2
        hY2_B2 (maxSz_mono hRa (Nat.le_trans hM_B (Nat.le_trans hB1 hB2)))
        (maxSz_mono hQam_B (Nat.le_trans hB1 hB2)) hQam_eq) ?_
      have hv2 : vecStep W (addSz W (addSz W B)) ≤ R := hv_le _ (Nat.le_refl _)
      have h1 : (W + 2) * (12 * P ^ 6 * U) ≤ 12 * P ^ 7 * U :=
        Nat.le_trans (Nat.mul_le_mul_right _ (show W + 2 ≤ P by dsimp only [P]; omega))
          (by rw [nt_p_mul_cpow 12 6 P U]; exact Nat.le_refl _)
      have h2 : (W + 4) * vecStep W (addSz W (addSz W B)) ≤ 2 * P ^ 7 * U := by
        have ha : (W + 4) * vecStep W (addSz W (addSz W B)) ≤ P * U :=
          Nat.mul_le_mul hW4_P (Nat.le_trans hv2 hRU)
        have hb : P * U ≤ 2 * P ^ 7 * U := by
          have hp : P ≤ P ^ 7 := by
            have := poly_pow_le (W := W) (show 1 ≤ 7 by omega); simp only [Nat.pow_one] at this; exact this
          exact Nat.mul_le_mul_right U (Nat.le_trans hp (Nat.le_mul_of_pos_left _ (by omega)))
        exact Nat.le_trans ha hb
      have h3 : 12 * P ^ 7 * U + 2 * P ^ 7 * U = 14 * P ^ 7 * U := nt_mul_add_coeff 12 2 (P ^ 7) U
      rw [← h3]; exact Nat.add_le_add h1 h2
    -- No-overflow check on `Y2 = mVec + (D' * mVec + Rb)`: derive `Γ' ⊢ ¬ ltVec Y2 mVec` in `400 * P ^ 7 * U`.
    have hzM' : ZeroAbove Γ' mVec K (3 * U) := zeroAbove_mono (hliftZ hMvec hzM) (Nat.le_refl K) (nt_lift_3u hS0U hRU)
    have hRblt' : FDerives Γ' (ltVec Rb mVec) (3 * U) :=
      (hlift (Nat.le_trans (hlt_sz hRb hMvec) (Nat.le_trans (orderBound_bounds W M).2.2
        (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_B)))) hRblt).mono (nt_lift_3u hS1U hRU)
    have hneg_m_Rb : FDerives Γ' (.neg (ltVec mVec Rb)) (8 * P * U) := by
      refine (frege_ltVec_asymm hΓ' (maxSz_mono hRb hM_M1) (maxSz_mono hMvec hM_M1) hRblt').mono ?_
      have hr := hrc7_le (addSz W M1) (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2)))
      have h1 : (3 * W + 7) * ruleCost7 (orderBound W (addSz W M1)) ≤ 4 * P * U :=
        Nat.mul_le_mul (by dsimp only [P]; omega) (Nat.le_trans hr hRU)
      have h2 : 3 * U ≤ 4 * P * U := Nat.mul_le_mul_right U (by dsimp only [P]; omega)
      exact Nat.le_trans (Nat.add_le_add h2 h1) (by rw [nt_mul_add_coeff 4 4 P U]; exact Nat.le_refl _)
    have hzRb' : ZeroAbove Γ' Rb K (14 * P * U) := by
      refine zeroAbove_mono
        (frege_zeroAbove_of_le hΓ' (maxSz_mono hRb hM_M1) (maxSz_mono hMvec hM_M1) hzM' hneg_m_Rb).1 (Nat.le_refl K) ?_
      have hr := hrc7_le M1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 (Nat.le_trans hM3_B (Nat.le_trans hB1 hB2))))
      have h1 : (W + 1) * (3 * U + ruleCost7 (orderBound W M1)) ≤ 4 * P * U := by
        have ha : 3 * U + ruleCost7 (orderBound W M1) ≤ 4 * U :=
          Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hr hRU) _)
            (by rw [show 4 * U = 3 * U + U by rw [show (4 : Nat) = 3 + 1 from rfl, Nat.add_mul, Nat.one_mul]]
                exact Nat.le_refl _)
        calc _ ≤ P * (4 * U) := Nat.mul_le_mul (by dsimp only [P]; omega) ha
          _ = 4 * P * U := by rw [← Nat.mul_assoc, Nat.mul_comm P 4]
      exact Nat.le_trans (Nat.add_le_add_left h1 _)
        (by rw [nt_mul_add_coeff 8 4 P U]; exact nt_coeff_le (by omega))
    have hzD'm : ZeroAbove Γ' (mulVecW D' mVec) (K + K) (160 * P ^ 7 * U) := by
      refine zeroAbove_mono
        (frege_zeroAbove_mulVecW hΓ'2 hD' (maxSz_mono hMvec hM_M2) hM2_ge1 hzD' hzM') (Nat.le_refl _) ?_
      have h1 : 100 * P ^ 3 * U + 3 * U ≤ 103 * P ^ 3 * U :=
        Nat.le_trans (Nat.add_le_add_left (nt_c_le_cpow h1_P) _)
          (by rw [nt_mul_add_coeff 100 3 (P ^ 3) U]; exact Nat.le_refl _)
      have h2 : (W + 4) * P ^ 3 * (100 * P ^ 3 * U + 3 * U) ≤ 103 * P ^ 7 * U := by
        have hp4 : P * P ^ 3 = P ^ 4 := by rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ P 3, Nat.mul_comm P]
        calc _ ≤ (P * P ^ 3) * (103 * P ^ 3 * U) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hW4_P) h1
          _ = 103 * (P ^ 4 * P ^ 3) * U := by
              rw [hp4, ← Nat.mul_assoc (P ^ 4), Nat.mul_left_comm (P ^ 4) 103, ← Nat.mul_assoc 103]
          _ = 103 * P ^ 7 * U := by rw [← Nat.pow_add]
      have h3 : (W + 4) * (32 * P ^ 4 * ringStep W (mulSz W (addSz W M2))) ≤ 32 * P ^ 7 * U :=
        Nat.le_trans (Nat.mul_le_mul hW4_P (Nat.mul_le_mul_left _ hRU))
          (by rw [nt_p_mul_cpow 32 4 P U]; exact nt_pow_le h1_P (by omega))
      exact Nat.le_trans (Nat.add_le_add h2 h3)
        (by rw [nt_mul_add_coeff 103 32 (P ^ 7) U]; exact nt_coeff_le (by omega))
    have hzD'mRb : ZeroAbove Γ' (addVecW (mulVecW D' mVec) Rb) (K + K + 1) (360 * P ^ 7 * U) := by
      refine zeroAbove_mono
        (frege_zeroAbove_addVecW hΓ'B hD'm_B (maxSz_mono hRb hM_B) hzD'm
          (zeroAbove_mono hzRb' (by omega : K ≤ K + K) (Nat.le_refl _))).2 (Nat.le_refl _) ?_
      have hr := hrc7_le B (Nat.le_trans hB1 hB2)
      have h1 : 14 * P * U ≤ 14 * P ^ 7 * U := by
        simpa [Nat.pow_one] using (nt_pow_le (c := 14) (X := U) h1_P (show 1 ≤ 7 by omega))
      have h2 : 2 * ruleCost7 (orderBound W B) ≤ 2 * P ^ 7 * U :=
        Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans hr hRU)) (nt_c_le_cpow h1_P)
      have h3 : 2 * (160 * P ^ 7 * U + 14 * P ^ 7 * U) ≤ 348 * P ^ 7 * U := by
        rw [nt_mul_add_coeff 160 14 (P ^ 7) U, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
        exact nt_coeff_le (by omega)
      exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left h1 _)) h3) h2)
        (by rw [nt_mul_add_coeff 348 2 (P ^ 7) U]; exact nt_coeff_le (by omega))
    have hneg_Y2_lt_m : FDerives Γ' (.neg (ltVec Y2 mVec)) (400 * P ^ 7 * U) := by
      refine (frege_not_lt_addVecW_left (M := addSz W B) (Nat.le_trans hΓ'B hB1)
        (maxSz_mono hMvec (Nat.le_trans hM_B hB1)) (maxSz_addVecW_simple hD'm_B (maxSz_mono hRb hM_B))
        (by omega : K + K + 1 < W)
        (zeroAbove_mono hzM' (by omega : K ≤ K + K + 1) (Nat.le_refl _)) hzD'mRb).mono ?_
      have hr := hrc7_le (addSz W (addSz W B)) (Nat.le_refl _)
      have h1 : (W + 4) * ruleCost7 (orderBound W (addSz W (addSz W B))) ≤ P ^ 7 * U :=
        Nat.le_trans (Nat.mul_le_mul hW4_P (Nat.le_trans hr hRU))
          (Nat.mul_le_mul_right U (by
            have := poly_pow_le (W := W) (show 1 ≤ 7 by omega); simp only [Nat.pow_one] at this; exact this))
      have h2 : 3 * U ≤ 3 * P ^ 7 * U := nt_c_le_cpow h1_P
      exact nt_sum3_le h2 (Nat.le_refl _) h1 (by
        rw [nt_mul_add_coeff 3 360 (P ^ 7) U, nt_add_one_coeff 363 (P ^ 7) U]
        exact nt_coeff_le (by omega))
    -- Transfer `hRalt'` across `Y2 = Ra` to get `Γ' ⊢ ltVec Y2 mVec`, then `fderives_neg_intro`!
    have hlt_cong : FDerives Γ' (BForm.iff (ltVec Y2 mVec) (ltVec Ra mVec)) (16 * P ^ 8 * U) := by
      refine (frege_ltVec_cong (M := addSz W (addSz W B)) hΓ'B2
        hY2_B2 (maxSz_mono hRa (Nat.le_trans hM_B (Nat.le_trans hB1 hB2)))
        (maxSz_mono hMvec (Nat.le_trans hM_B (Nat.le_trans hB1 hB2)))
        (maxSz_mono hMvec (Nat.le_trans hM_B (Nat.le_trans hB1 hB2)))
        hY2_eq_Ra (fveceq_refl Γ' mVec hΓ'B2 (maxSz_mono hMvec (Nat.le_trans hM_B (Nat.le_trans hB1 hB2))))).mono ?_
      have hr1 := hrc_le (addSz W (addSz W B)) (Nat.le_refl _)
      have hr7 := hrc7_le (addSz W (addSz W B)) (Nat.le_refl _)
      have h1 : 14 * P ^ 7 * U + ruleCost (addSz W (addSz W B)) +
          ruleCost7 (orderBound W (addSz W (addSz W B))) ≤ 16 * P ^ 7 * U := by
        have hRUP : R ≤ P ^ 7 * U := Nat.le_trans hRU (nt_unit_le_pow h1_P)
        exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans hr1 hRUP) _) (Nat.le_trans hr7 hRUP))
          (by rw [nt_add_one_coeff 14 (P ^ 7) U, nt_add_one_coeff 15 (P ^ 7) U]; exact Nat.le_refl _)
      exact Nat.le_trans (Nat.mul_le_mul (show W + 1 ≤ P by dsimp only [P]; omega) h1)
        (by rw [nt_p_mul_cpow 16 7 P U]; exact Nat.le_refl _)
    have hRalt' : FDerives Γ' (ltVec Ra mVec) (3 * U) :=
      (hlift (Nat.le_trans hlt_ra_sz (Nat.le_trans (orderBound_bounds W M).2.2
        (Nat.le_trans hM1_M2 (Nat.le_trans hM2_M3 hM3_B)))) hRalt).mono (nt_lift_3u hS1U hRU)
    have hY2_m_sz : (ltVec Y2 mVec).bSize ≤ orderBound W (addSz W (addSz W B)) :=
      Nat.le_trans (bSize_ltVec_le hY2_B2 (maxSz_mono hMvec (Nat.le_trans hM_B (Nat.le_trans hB1 hB2)))) (by
        dsimp only [orderBound]
        have := Nat.mul_le_mul (show W ≤ W + 1 by omega)
          (show 6 * addSz W (addSz W B) + 9 ≤ 8 * addSz W (addSz W B) + 18 by omega); omega)
    have hY2_lt_m := fderives_iff_mpr hlt_cong hRalt'
    have hni := fderives_neg_intro (M := orderBound W (addSz W (addSz W B)))
      (Nat.le_trans hΓ (Nat.le_trans hM_B (Nat.le_trans hB1 (Nat.le_trans hB2 (orderBound_bounds W _).1))))
      (Nat.le_trans hlt_ab_sz (orderBound_mono (Nat.le_trans hM_B (Nat.le_trans hB1 hB2))))
      hY2_m_sz hY2_lt_m hneg_Y2_lt_m
    refine hni.mono ?_
    have hr := Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega :
      ruleCost (orderBound W (addSz W (addSz W B))) ≤ ruleCost7 (orderBound W (addSz W (addSz W B))))
      (hrc7_le (addSz W (addSz W B)) (Nat.le_refl _))
    have hΓ'o : Γ'.bSize ≤ orderBound W (addSz W (addSz W B)) :=
      Nat.le_trans hΓ'B2 (orderBound_bounds W _).1
    have hRao : (ltVec Ra mVec).bSize ≤ orderBound W (addSz W (addSz W B)) :=
      Nat.le_trans hlt_ra_sz (orderBound_mono (Nat.le_trans hM_B (Nat.le_trans hB1 hB2)))
    have hlin40 : 40 * (Γ'.bSize + (ltVec Y2 mVec).bSize + (ltVec Ra mVec).bSize) + 80 ≤ R :=
      Nat.le_trans (by dsimp only [ruleCost]; omega : _ ≤ ruleCost (orderBound W (addSz W (addSz W B)))) hr
    have h1 : 16 * P ^ 8 * U ≤ 16 * P ^ 9 * U := nt_pow_le h1_P (by omega)
    have h2 : 400 * P ^ 7 * U ≤ 2 * P ^ 9 * U := by
      have ha : 400 ≤ 2 * P ^ 2 := by
        have : 16 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by dsimp only [P]; omega) 2; omega
      calc 400 * P ^ 7 * U ≤ 2 * P ^ 2 * P ^ 7 * U := Nat.mul_le_mul_right U (Nat.mul_le_mul_right _ ha)
        _ = 2 * (P ^ 2 * P ^ 7) * U := by rw [Nat.mul_assoc 2]
        _ = 2 * P ^ 9 * U := by rw [← Nat.pow_add]
    have h3 : 3 * U ≤ 3 * P ^ 9 * U := nt_c_le_cpow h1_P
    have h4 : R ≤ P ^ 9 * U := Nat.le_trans hRU (nt_unit_le_pow h1_P)
    exact nt_iff_mpr_ni_le h1 h3 (Nat.le_trans hlin40 h4) h2 (Nat.le_trans hr h4) (by
      rw [nt_mul_add_coeff 16 3 (P ^ 9) U, nt_add_one_coeff 19 (P ^ 9) U,
          nt_mul_add_coeff 20 2 (P ^ 9) U, nt_add_one_coeff 22 (P ^ 9) U]
      exact nt_coeff_le (by omega))
  have hRU : R ≤ U := Nat.le_add_left R _
  have hS2U : S₂ ≤ U := Nat.le_trans (Nat.le_add_left S₂ _) (Nat.le_add_right _ R)
  have hnot_lt_21 := h_not_lt Q₂ Q₁ R₂ R₁ S₂ (Nat.le_add_right S₂ R) hQ₂ hQ₁ hR₂ hR₁ hzQ₂ hzQ₁ hR₂lt hR₁lt heq
  have hnot_lt_12 := h_not_lt Q₁ Q₂ R₁ R₂ (S₂ + ruleCost (addSz W (mulSz W M)))
    (Nat.add_le_add_left (hrc_le (addSz W (mulSz W M)) (Nat.le_trans (addSz_mono (mulSz_mono hM_M3)) hB2)) S₂)
    hQ₁ hQ₂ hR₁ hR₂ hzQ₁ hzQ₂ hR₁lt hR₂lt
    (fveceq_symm (M := addSz W (mulSz W M))
      (Nat.le_trans hΓ (Nat.le_trans (le_mulSz W M).1 (le_addSz W _).1))
      (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ₁ hMvec) (maxSz_mono hR₁ (le_mulSz W M).1))
      (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ₂ hMvec) (maxSz_mono hR₂ (le_mulSz W M).1)) heq)
  have hQeq_raw := frege_not_lt_not_gt_eq hΓ hQ₁ hQ₂ hnot_lt_12 hnot_lt_21
  have hQeq : FVecEq Γ Q₁ Q₂ Cost := by
    refine fveceq_mono hQeq_raw ?_
    have hr := hrc7_le M (Nat.le_trans hM_B (Nat.le_trans hB1 hB2))
    have h1 : (W + 1) * ruleCost7 (orderBound W M) ≤ P ^ 9 * U :=
      Nat.le_trans (Nat.mul_le_mul (show W + 1 ≤ P by dsimp only [P]; omega) (Nat.le_trans hr hRU))
        (Nat.mul_le_mul_right U (by
          have := poly_pow_le (W := W) (show 1 ≤ 9 by omega); simp only [Nat.pow_one] at this; exact this))
    exact nt_sum3_le (Nat.le_refl _) (Nat.le_refl _) h1 (by
      rw [nt_mul_add_coeff 40 40 (P ^ 9) U, nt_add_one_coeff 80 (P ^ 9) U]
      exact nt_coeff_le (by omega))
  -- Deduce `R₁ = R₂` from `Q₁ = Q₂` via `mulVecW_cong` + `addVecW_cong` + `addVecW_cancelL`!
  have hQmul := frege_mulVecW_cong hΓ hQ₁ hQ₂ hMvec hMvec hM hQeq (fveceq_refl Γ mVec hΓ hMvec)
  have hQmul_add := frege_addVecW_cong_step (M := mulSz W M) (Nat.le_trans hΓ (le_mulSz W M).1)
    (maxSz_mulVecW_simple hQ₁ hMvec) (maxSz_mulVecW_simple hQ₂ hMvec)
    (maxSz_mono hR₁ (le_mulSz W M).1) (maxSz_mono hR₁ (le_mulSz W M).1)
    hQmul (fveceq_refl Γ R₁ (Nat.le_trans hΓ (le_mulSz W M).1) (maxSz_mono hR₁ (le_mulSz W M).1))
  have hQ2m_R := fveceq_trans (M := addSz W (mulSz W M))
    (Nat.le_trans hΓ (Nat.le_trans (le_mulSz W M).1 (le_addSz W _).1))
    (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ₂ hMvec) (maxSz_mono hR₁ (le_mulSz W M).1))
    (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ₁ hMvec) (maxSz_mono hR₁ (le_mulSz W M).1))
    (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ₂ hMvec) (maxSz_mono hR₂ (le_mulSz W M).1))
    (fveceq_symm (Nat.le_trans hΓ (Nat.le_trans (le_mulSz W M).1 (le_addSz W _).1))
      (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ₁ hMvec) (maxSz_mono hR₁ (le_mulSz W M).1))
      (maxSz_addVecW_simple (maxSz_mulVecW_simple hQ₂ hMvec) (maxSz_mono hR₁ (le_mulSz W M).1)) hQmul_add)
    heq
  have hReq_raw := frege_addVecW_cancelL (M := mulSz W M) (Nat.le_trans hΓ (le_mulSz W M).1)
    (maxSz_mono hR₁ (le_mulSz W M).1) (maxSz_mono hR₂ (le_mulSz W M).1) (maxSz_mulVecW_simple hQ₂ hMvec) hQ2m_R
  refine ⟨hQeq, fveceq_mono hReq_raw ?_⟩
  have hR_Cost : R ≤ Cost :=
    Nat.le_trans hRU (Nat.le_mul_of_pos_left U (Nat.mul_pos (by omega) (Nat.pow_pos h1_P)))
  have hS2_Cost : S₂ ≤ Cost :=
    Nat.le_trans hS2U (Nat.le_mul_of_pos_left U (Nat.mul_pos (by omega) (Nat.pow_pos h1_P)))
  have hrM : ruleCost M ≤ Cost := Nat.le_trans (hrc_le M (Nat.le_trans hM_B (Nat.le_trans hB1 hB2))) hR_Cost
  have hmM : mulStep W M ≤ Cost := Nat.le_trans (hms_le M hM_B) hR_Cost
  have hrM1 : ruleCost (mulSz W M) ≤ Cost :=
    Nat.le_trans (hrc_le (mulSz W M) (Nat.le_trans (mulSz_mono hM_M3) (Nat.le_trans hB1 hB2))) hR_Cost
  have hrA1 : ruleCost (addSz W (mulSz W M)) ≤ Cost :=
    Nat.le_trans (hrc_le (addSz W (mulSz W M)) (Nat.le_trans (addSz_mono (mulSz_mono hM_M3)) hB2)) hR_Cost
  have hvM1 : vecStep W (mulSz W M) ≤ Cost :=
    Nat.le_trans (hv_le (mulSz W M) (Nat.le_trans (mulSz_mono hM_M3) (Nat.le_trans hB1 hB2))) hR_Cost
  have hstep_mul : (W + 4) * (W + 12) ^ 2 * (Cost + ruleCost M) + mulStep W M ≤ 3 * P ^ 3 * Cost := by
    have hb : (W + 4) * (W + 12) ^ 2 ≤ P ^ 3 := by
      rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ P 2, Nat.mul_comm (P ^ 2) P]
      exact Nat.mul_le_mul hW4_P (Nat.pow_le_pow_left hW12_P 2)
    have h1 : (W + 4) * (W + 12) ^ 2 * (Cost + ruleCost M) ≤ 2 * P ^ 3 * Cost :=
      Nat.le_trans (Nat.mul_le_mul hb (Nat.le_trans (Nat.add_le_add_left hrM Cost)
          (Nat.le_of_eq (Nat.two_mul Cost).symm)))
        (by rw [← Nat.mul_assoc, Nat.mul_comm (P ^ 3) 2]; exact Nat.le_refl _)
    exact Nat.le_trans (Nat.add_le_add h1 (Nat.le_trans hmM (nt_unit_le_pow h1_P)))
      (by rw [nt_add_one_coeff 2 (P ^ 3) Cost]; exact Nat.le_refl _)
  have hstep_add : (W + 12) * (((W + 4) * (W + 12) ^ 2 * (Cost + ruleCost M) + mulStep W M) +
      ruleCost (mulSz W M)) + vecStep W (mulSz W M) ≤ 5 * P ^ 4 * Cost := by
    have h1 : ((W + 4) * (W + 12) ^ 2 * (Cost + ruleCost M) + mulStep W M) + ruleCost (mulSz W M) ≤
        4 * P ^ 3 * Cost :=
      Nat.le_trans (Nat.add_le_add hstep_mul (Nat.le_trans hrM1 (nt_unit_le_pow h1_P)))
        (by rw [nt_add_one_coeff 3 (P ^ 3) Cost]; exact Nat.le_refl _)
    have h2 : (W + 12) * (4 * P ^ 3 * Cost) ≤ 4 * P ^ 4 * Cost :=
      Nat.le_trans (Nat.mul_le_mul_right _ hW12_P) (by rw [nt_p_mul_cpow 4 3 P Cost]; exact Nat.le_refl _)
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ h1) h2)
        (Nat.le_trans hvM1 (nt_unit_le_pow h1_P)))
      (by rw [nt_add_one_coeff 4 (P ^ 4) Cost]; exact Nat.le_refl _)
  have hfin : (W + 2) * ((W + 12) * (((W + 4) * (W + 12) ^ 2 * (Cost + ruleCost M) + mulStep W M) +
      ruleCost (mulSz W M)) + vecStep W (mulSz W M) + ruleCost (addSz W (mulSz W M)) + S₂ +
      ruleCost (addSz W (mulSz W M))) + (W + 4) * vecStep W (mulSz W M) ≤
      9 * P ^ 5 * Cost := by
    have hC4 : Cost ≤ P ^ 4 * Cost := nt_unit_le_pow h1_P
    have ha : (W + 12) * (((W + 4) * (W + 12) ^ 2 * (Cost + ruleCost M) + mulStep W M) +
        ruleCost (mulSz W M)) + vecStep W (mulSz W M) + ruleCost (addSz W (mulSz W M)) + S₂ +
        ruleCost (addSz W (mulSz W M)) ≤ 8 * P ^ 4 * Cost :=
      nt_sum4_le hstep_add (Nat.le_trans hrA1 hC4) (Nat.le_trans hS2_Cost hC4)
        (Nat.le_trans hrA1 hC4) (by
          rw [nt_add_one_coeff 5 (P ^ 4) Cost, nt_add_one_coeff 6 (P ^ 4) Cost,
              nt_add_one_coeff 7 (P ^ 4) Cost]
          exact Nat.le_refl _)
    have hb : (W + 2) * (8 * P ^ 4 * Cost) ≤ 8 * P ^ 5 * Cost :=
      Nat.le_trans (Nat.mul_le_mul_right _ (show W + 2 ≤ P by dsimp only [P]; omega))
        (by rw [nt_p_mul_cpow 8 4 P Cost]; exact Nat.le_refl _)
    have hc : (W + 4) * vecStep W (mulSz W M) ≤ P ^ 5 * Cost := by
      have hp5 : P * (P ^ 4 * Cost) = P ^ 5 * Cost := by
        rw [← Nat.mul_assoc, show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ P 4, Nat.mul_comm (P ^ 4) P]
      exact Nat.le_trans (Nat.mul_le_mul hW4_P (Nat.le_trans hvM1 hC4)) (Nat.le_of_eq hp5)
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ ha) hb) hc)
      (by rw [nt_add_one_coeff 8 (P ^ 5) Cost]; exact Nat.le_refl _)
  have h9 : 9 * P ^ 5 * Cost ≤ P ^ 6 * Cost := by
    rw [show (6 : Nat) = 5 + 1 from rfl, Nat.pow_succ P 5, Nat.mul_comm (P ^ 5) P]
    exact Nat.mul_le_mul_right Cost (Nat.mul_le_mul_right _ (by dsimp only [P]; omega))
  exact Nat.le_trans hfin (by dsimp only [P] at h9; exact h9)

/-! ### Section 1b: Disjunction Multiplexer (`selectVec`), Range Splits, Constant Division (`divConst`), & `FModEq` -/

/-- Left disjunction introduction under context `Γ`: from `Γ ⊢ φ`, derive `Γ ⊢ φ ∨ ψ`. -/
theorem fderives_orIL_pub {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ φ S) :
    FDerives Γ (.or φ ψ) (S + 20 * Γ.bSize + 20 * φ.bSize + 12 * ψ.bSize + 30) :=
  (fderives_mp (fderives_weaken Γ (fproves_ax (.axOrIL φ ψ))) h).mono
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Right disjunction introduction under context `Γ`: from `Γ ⊢ ψ`, derive `Γ ⊢ φ ∨ ψ`. -/
theorem fderives_orIR_pub {Γ φ ψ : BForm} {S : Nat} (h : FDerives Γ ψ S) :
    FDerives Γ (.or φ ψ) (S + 20 * Γ.bSize + 12 * φ.bSize + 20 * ψ.bSize + 30) :=
  (fderives_mp (fderives_weaken Γ (fproves_ax (.axOrIR φ ψ))) h).mono
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Implication introduction into `orList`: if `φ ∈ L`, then `Γ ⊢ φ → orList L`. -/
theorem frege_orList_imp_intro {M : Nat} {Γ : BForm} :
    ∀ (L : List BForm), Γ.bSize ≤ M → (∀ ψ ∈ L, ψ.bSize ≤ M) →
      ∀ {φ : BForm}, φ ∈ L →
        FDerives Γ (.imp φ (orList L)) ((L.length + 1) * ruleCost ((L.length + 1) * (M + 1)))
  | [], _, _, _, h => nomatch h
  | [x], hΓ, hL, φ, hmem => by
      have hEq : φ = x := List.mem_singleton.mp hmem
      subst hEq
      have hφ : φ.bSize ≤ M := hL φ (List.mem_cons_self ..)
      refine (fderives_weaken Γ (fderives_id φ)).mono ?_
      dsimp only [orList, List.length, ruleCost, BForm.bSize] at *; omega
  | x :: y :: rest, hΓ, hL, φ, hmem => by
      have hx : x.bSize ≤ M := hL x (List.mem_cons_self ..)
      have hrest : ∀ ψ ∈ (y :: rest), ψ.bSize ≤ M := fun ψ hψ => hL ψ (List.mem_cons_of_mem x hψ)
      have hszR : (orList (y :: rest)).bSize ≤ (y :: rest).length * (M + 1) + 1 :=
        bSize_orList_le (y :: rest) M hrest
      have hB : ((y :: rest).length + 1) * (M + 1) ≤ ((y :: rest).length + 2) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rcases List.mem_cons.mp hmem with rfl | htail
      · refine (fderives_weaken Γ (fproves_ax (.axOrIL φ (orList (y :: rest))))).mono ?_
        have hle : M ≤ ((y :: rest).length + 2) * (M + 1) :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (M + 1) (by omega))
        have hle2 : (y :: rest).length * (M + 1) + 1 ≤ ((y :: rest).length + 2) * (M + 1) := by
          rw [Nat.add_mul (y :: rest).length 2 (M + 1)]; omega
        have hle3 : ruleCost (((y :: rest).length + 2) * (M + 1)) ≤
            ((y :: rest).length + 2) * ruleCost (((y :: rest).length + 2) * (M + 1)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        change _ ≤ ((y :: rest).length + 2) * ruleCost (((y :: rest).length + 2) * (M + 1))
        dsimp only [orList, FregeAxiom.formula, ruleCost, BForm.bSize] at hle3 ⊢; omega
      · have ih := frege_orList_imp_intro (y :: rest) hΓ hrest htail
        have hφ : φ.bSize ≤ M := hrest φ htail
        have hR := fderives_weaken Γ (fproves_ax (.axOrIR x (orList (y :: rest))))
        have hcomp : FDerives Γ (.imp φ (.or x (orList (y :: rest))))
            (((y :: rest).length + 1) * ruleCost (((y :: rest).length + 1) * (M + 1)) +
              ruleCost (((y :: rest).length + 2) * (M + 1))) := by
          have hax := fderives_weaken Γ (fproves_ax (.axS φ (orList (y :: rest)) (.or x (orList (y :: rest)))))
          have hk := fderives_mp (fderives_weaken Γ
            (fproves_ax (.axK (.imp (orList (y :: rest)) (.or x (orList (y :: rest)))) φ))) hR
          have h1 := fderives_mp hax hk
          refine (fderives_mp h1 ih).mono ?_
          have hle1 : M ≤ ((y :: rest).length + 2) * (M + 1) :=
            Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (M + 1) (by omega))
          have hle2 : (y :: rest).length * (M + 1) + 1 ≤ ((y :: rest).length + 2) * (M + 1) := by
            rw [Nat.add_mul (y :: rest).length 2 (M + 1)]; omega
          dsimp only [FregeAxiom.formula, ruleCost, BForm.bSize] at *; omega
        refine hcomp.mono ?_
        have hmul := Nat.mul_le_mul_left ((y :: rest).length + 1) (ruleCost_mono hB)
        have hstep : ((y :: rest).length + 1) * ruleCost (((y :: rest).length + 2) * (M + 1)) +
            ruleCost (((y :: rest).length + 2) * (M + 1)) =
            ((y :: rest).length + 2) * ruleCost (((y :: rest).length + 2) * (M + 1)) :=
          (Nat.succ_mul ((y :: rest).length + 1) _).symm
        have hlen : (x :: y :: rest).length + 1 = (y :: rest).length + 2 := rfl
        rw [hlen, ← hstep]; exact Nat.add_le_add_right hmul _

/-- Disjunction elimination for `orList`: if `Γ ⊢ φ → ψ` for all `φ ∈ L`, then `Γ ⊢ orList L → ψ`. -/
theorem frege_orList_elim {M S : Nat} {Γ ψ : BForm} :
    ∀ (L : List BForm), Γ.bSize ≤ M → ψ.bSize ≤ M → (∀ φ ∈ L, φ.bSize ≤ M) →
      (∀ φ ∈ L, FDerives Γ (.imp φ ψ) S) →
        FDerives Γ (.imp (orList L) ψ)
          ((L.length + 1) * (S + ruleCost ((L.length + 1) * (M + 1))))
  | [], hΓ, hψ, _, _ => by
      refine (fderives_weaken Γ (fproves_ax (.axBotE ψ))).mono ?_
      dsimp only [orList, FregeAxiom.formula, List.length, ruleCost, BForm.bSize]; omega
  | [x], _, _, _, himp => by
      refine (himp x (List.mem_cons_self ..)).mono ?_
      dsimp only [orList, List.length]
      have h1 : S ≤ 2 * (S + ruleCost (2 * (M + 1))) := by omega
      exact h1
  | x :: y :: rest, hΓ, hψ, hL, himp => by
      have hx : x.bSize ≤ M := hL x (List.mem_cons_self ..)
      have hrest : ∀ φ ∈ (y :: rest), φ.bSize ≤ M := fun φ hφ => hL φ (List.mem_cons_of_mem x hφ)
      have ih := frege_orList_elim (y :: rest) hΓ hψ hrest (fun φ hφ => himp φ (List.mem_cons_of_mem x hφ))
      have hhead := himp x (List.mem_cons_self ..)
      refine (fderives_orE hhead ih).mono ?_
      have hszR := bSize_orList_le (y :: rest) M hrest
      have hB : ((y :: rest).length + 1) * (M + 1) ≤ ((y :: rest).length + 2) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hle1 : M ≤ ((y :: rest).length + 2) * (M + 1) :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (M + 1) (by omega))
      have hle2 : (y :: rest).length * (M + 1) + 1 ≤ ((y :: rest).length + 2) * (M + 1) := by
        rw [Nat.add_mul (y :: rest).length 2 (M + 1)]; omega
      have hlin : 30 * Γ.bSize + 30 * x.bSize + 30 * (orList (y :: rest)).bSize + 40 * ψ.bSize + 80 ≤
          ruleCost (((y :: rest).length + 2) * (M + 1)) := by
        dsimp only [ruleCost]; omega
      have hih : ((y :: rest).length + 1) * (S + ruleCost (((y :: rest).length + 1) * (M + 1))) ≤
          ((y :: rest).length + 1) * (S + ruleCost (((y :: rest).length + 2) * (M + 1))) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (ruleCost_mono hB) S)
      have hstep : ((y :: rest).length + 1) * (S + ruleCost (((y :: rest).length + 2) * (M + 1))) +
          (S + ruleCost (((y :: rest).length + 2) * (M + 1))) =
          ((y :: rest).length + 2) * (S + ruleCost (((y :: rest).length + 2) * (M + 1))) :=
        (Nat.succ_mul ((y :: rest).length + 1) _).symm
      have hlen : (x :: y :: rest).length + 1 = (y :: rest).length + 2 := rfl
      rw [hlen, ← hstep]
      have hlin' : S + ((y :: rest).length + 1) * (S + ruleCost (((y :: rest).length + 1) * (M + 1))) +
          30 * Γ.bSize + 30 * x.bSize + 30 * (orList (y :: rest)).bSize + 40 * ψ.bSize + 80 ≤
          ((y :: rest).length + 1) * (S + ruleCost (((y :: rest).length + 2) * (M + 1))) +
          (S + ruleCost (((y :: rest).length + 2) * (M + 1))) := by
        have ha : S + ((y :: rest).length + 1) * (S + ruleCost (((y :: rest).length + 1) * (M + 1))) +
            30 * Γ.bSize + 30 * x.bSize + 30 * (orList (y :: rest)).bSize + 40 * ψ.bSize + 80 =
            ((y :: rest).length + 1) * (S + ruleCost (((y :: rest).length + 1) * (M + 1))) +
            (S + (30 * Γ.bSize + 30 * x.bSize + 30 * (orList (y :: rest)).bSize + 40 * ψ.bSize + 80)) := by omega
        rw [ha]; exact Nat.add_le_add hih (Nat.add_le_add_left hlin S)
      exact hlin'

/-- Disjunction case split under `Γ`: from `Γ ⊢ orList L` and `Γ ∧ φ ⊢ ψ` for all `φ ∈ L`,
derive `Γ ⊢ ψ` with linear proof-size overhead in `L.length`. -/
theorem frege_orList_caseSplit {M S₀ S₁ : Nat} {Γ ψ : BForm} (L : List BForm)
    (hΓ : Γ.bSize ≤ M) (hψ : ψ.bSize ≤ M) (hL : ∀ φ ∈ L, φ.bSize ≤ M)
    (hor : FDerives Γ (orList L) S₀) (hbr : ∀ φ ∈ L, FDerives (.and Γ φ) ψ S₁) :
    FDerives Γ ψ (S₀ + (L.length + 2) * (S₁ + 2 * ruleCost ((L.length + 1) * (M + 1)))) := by
  have himp : ∀ φ ∈ L, FDerives Γ (.imp φ ψ) (S₁ + ruleCost M) := fun φ hφ => by
    have hc := fderives_curry (hbr φ hφ)
    have hφM := hL φ hφ
    refine hc.mono ?_; dsimp only [ruleCost]; omega
  have hel := frege_orList_elim L hΓ hψ hL himp
  refine (fderives_mp hel hor).mono ?_
  have hszL := bSize_orList_le L M hL
  have hMle : M ≤ (L.length + 1) * (M + 1) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (M + 1) (by omega))
  have hrcM : ruleCost M ≤ ruleCost ((L.length + 1) * (M + 1)) := ruleCost_mono hMle
  have hlin : 6 * Γ.bSize + 4 * (orList L).bSize + 4 * ψ.bSize + 10 ≤
      ruleCost ((L.length + 1) * (M + 1)) := by
    have : L.length * (M + 1) + 1 ≤ (L.length + 1) * (M + 1) := by
      rw [Nat.add_mul L.length 1 (M + 1), Nat.one_mul]; omega
    dsimp only [ruleCost]; omega
  have h1 : (L.length + 1) * (S₁ + ruleCost M + ruleCost ((L.length + 1) * (M + 1))) ≤
      (L.length + 1) * (S₁ + 2 * ruleCost ((L.length + 1) * (M + 1))) := by
    refine Nat.mul_le_mul_left _ ?_
    have ha := Nat.add_le_add_left (Nat.add_le_add_right hrcM (ruleCost ((L.length + 1) * (M + 1)))) S₁
    rw [← Nat.add_assoc S₁, ← Nat.two_mul] at ha; exact ha
  have hstep : (L.length + 1) * (S₁ + 2 * ruleCost ((L.length + 1) * (M + 1))) +
      (S₁ + 2 * ruleCost ((L.length + 1) * (M + 1))) =
      (L.length + 2) * (S₁ + 2 * ruleCost ((L.length + 1) * (M + 1))) :=
    (Nat.succ_mul (L.length + 1) _).symm
  have hlin2 : 6 * Γ.bSize + 4 * (orList L).bSize + 4 * ψ.bSize + 10 ≤
      S₁ + 2 * ruleCost ((L.length + 1) * (M + 1)) :=
    Nat.le_trans hlin (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_left _ S₁))
  have hrearr : (L.length + 1) * (S₁ + ruleCost M + ruleCost ((L.length + 1) * (M + 1))) + S₀ +
      6 * Γ.bSize + 4 * (orList L).bSize + 4 * ψ.bSize + 10 =
      S₀ + ((L.length + 1) * (S₁ + ruleCost M + ruleCost ((L.length + 1) * (M + 1))) +
        (6 * Γ.bSize + 4 * (orList L).bSize + 4 * ψ.bSize + 10)) := by omega
  rw [hrearr, ← hstep]; exact Nat.add_le_add_left (Nat.add_le_add h1 hlin2) S₀

/-- Vector-equality disjunction case split under `Γ`. -/
theorem frege_orList_caseSplit_vec {W M S₀ S₁ : Nat} {Γ : BForm} {A B : BVec W} (L : List BForm)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hL : ∀ φ ∈ L, φ.bSize ≤ M)
    (hor : FDerives Γ (orList L) S₀) (hbr : ∀ φ ∈ L, FVecEq (.and Γ φ) A B S₁) :
    FVecEq Γ A B (S₀ + (L.length + 2) * (S₁ + 2 * ruleCost ((L.length + 1) * (4 * M + 4)))) := fun j =>
  frege_orList_caseSplit (M := 4 * M + 3) L (by omega)
    (by rw [BForm.bSize_iff]; have := hA j; have := hB j; omega)
    (fun φ hφ => Nat.le_trans (hL φ hφ) (by omega)) hor (fun φ hφ => hbr φ hφ j)

/-- Guarded one-hot vector multiplexer `selectVec cases`: bit `j` is `⋁_{(g, V) ∈ cases} (g ∧ V j)`. -/
def selectVec {W : Nat} (cases : List (BForm × BVec W)) : BVec W :=
  fun j => orList (cases.map fun c => BForm.and c.1 (c.2 j))

/-- Formula size bound for `selectVec`. -/
theorem maxSz_selectVec {W M : Nat} (cases : List (BForm × BVec W))
    (hc : ∀ c ∈ cases, c.1.bSize ≤ M ∧ c.2.maxSz M) :
    (selectVec cases).maxSz ((cases.length + 1) * (2 * M + 2)) := fun j => by
  have h1 := bSize_orList_le (cases.map fun c => BForm.and c.1 (c.2 j)) (2 * M + 1) (by
    intro φ hφ; obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hφ
    have ⟨h1', h2'⟩ := hc c hcm; have := h2' j; dsimp only [BForm.bSize]; omega)
  rw [List.length_map] at h1
  have h2 : cases.length * (2 * M + 2) + 1 ≤ (cases.length + 1) * (2 * M + 2) := by
    rw [Nat.add_mul cases.length 1 (2 * M + 2), Nat.one_mul]; omega
  exact Nat.le_trans h1 h2

/-- Semantic evaluation of `selectVec` when a unique guard holds (or all active branches agree). -/
theorem bEval_selectVec_hit {W : Nat} (ρ : Nat → Bool) (cases : List (BForm × BVec W))
    {g : BForm} {U V : BVec W} (hmem : (g, U) ∈ cases) (hg : g.bEval ρ = true)
    (hUV : U.val ρ = V.val ρ) (hagree : ∀ c ∈ cases, c.1.bEval ρ = true → c.2.val ρ = V.val ρ) :
    (selectVec cases).val ρ = V.val ρ := by
  have hbits : ∀ j : Fin W, (selectVec cases j).bEval ρ = (V j).bEval ρ := fun j => by
    have hUVj : (U j).bEval ρ = (V j).bEval ρ := by
      have := (bEval_eqVec_iff ρ U V).mpr hUV
      dsimp only [eqVec] at this
      rw [bEval_conjList, List.all_map, List.all_eq_true] at this
      have h1 := this j (List.mem_finRange j)
      dsimp only [Function.comp_apply] at h1; rw [BForm.bEval_iff] at h1
      exact beq_iff_eq.mp h1
    dsimp only [selectVec]; rw [bEval_orList]
    cases hv : (V j).bEval ρ
    · rw [List.any_eq_false]
      intro φ hφ
      obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hφ
      dsimp only [BForm.bEval]
      cases hcg : c.1.bEval ρ
      · simp
      · have hcv := hagree c hcm hcg
        have hcj : (c.2 j).bEval ρ = (V j).bEval ρ := by
          have := (bEval_eqVec_iff ρ c.2 V).mpr hcv
          dsimp only [eqVec] at this; rw [bEval_conjList, List.all_map, List.all_eq_true] at this
          have h1 := this j (List.mem_finRange j)
          dsimp only [Function.comp_apply] at h1; rw [BForm.bEval_iff] at h1; exact beq_iff_eq.mp h1
        rw [hcj, hv]; simp
    · rw [List.any_eq_true]
      refine ⟨BForm.and g (U j), List.mem_map.mpr ⟨(g, U), hmem, rfl⟩, ?_⟩
      dsimp only [BForm.bEval]; rw [hg, hUVj, hv]; rfl
  exact (bEval_eqVec_iff ρ (selectVec cases) V).mp (by
    dsimp only [eqVec]; rw [bEval_conjList, List.all_map, List.all_eq_true]
    intro j _; dsimp only [Function.comp_apply]; rw [BForm.bEval_iff, hbits j]; simp)

/-- Frege hit rule for `selectVec`: if `(g, U) ∈ cases` has `Γ ⊢ g`, `FVecEq Γ U V`, and every
branch `(c.1, c.2) ∈ cases` satisfies `Γ ⊢ c.1 → (c.2 j ↔ V j)`, then `FVecEq Γ (selectVec cases) V`. -/
theorem frege_selectVec_hit {W M S : Nat} {Γ : BForm} (cases : List (BForm × BVec W))
    {g : BForm} {U V : BVec W}
    (hΓ : Γ.bSize ≤ M) (hV : V.maxSz M) (hcases : ∀ c ∈ cases, c.1.bSize ≤ M ∧ c.2.maxSz M)
    (hmem : (g, U) ∈ cases) (hg : FDerives Γ g S) (hUV : FVecEq Γ U V S)
    (hagree : ∀ c ∈ cases, ∀ j : Fin W, FDerives Γ (.imp c.1 ((c.2 j).iff (V j))) S) :
    FVecEq Γ (selectVec cases) V
      ((cases.length + 3) * (S + 4 * ruleCost7 ((cases.length + 2) * (2 * M + 3)))) := fun j => by
  let L := cases.map fun c => BForm.and c.1 (c.2 j)
  let M1 := 2 * M + 2
  let M2 := (cases.length + 2) * (2 * M + 3)
  have hM1_M2 : M1 ≤ M2 := by
    dsimp only [M1, M2]
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (2 * M + 3) (by omega))
  have hL_M1 : ∀ φ ∈ L, φ.bSize ≤ M1 := by
    intro φ hφ; obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hφ
    have ⟨h1, h2⟩ := hcases c hcm; have := h2 j; dsimp only [M1, BForm.bSize]; omega
  have hszOr : (orList L).bSize ≤ M2 := by
    have h1 := bSize_orList_le L M1 hL_M1
    rw [List.length_map] at h1
    have h2 : cases.length * (2 * M + 3) + 1 ≤ (cases.length + 2) * (2 * M + 3) := by
      rw [Nat.add_mul cases.length 2 (2 * M + 3)]; omega
    have hEq : M1 + 1 = 2 * M + 3 := rfl
    rw [hEq] at h1; dsimp only [M2]; omega
  have hLlen : L.length = cases.length := List.length_map ..
  -- Direction `(→)`: `Γ ⊢ orList L → V j` via `frege_orList_elim`.
  have hbranch : ∀ φ ∈ L, FDerives Γ (.imp φ (V j)) (S + ruleCost7 M1) := by
    intro φ hφ; obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hφ
    have ⟨hc1, hc2⟩ := hcases c hcm
    let σ : Nat → BForm := fun | 0 => c.1 | 1 => c.2 j | 2 => V j | _ => .bot
    let T : BForm := .imp (.imp (.var 0) (BForm.iff (.var 1) (.var 2))) (.imp (.and (.var 0) (.var 1)) (.var 2))
    have ht : FProves (.imp (.imp c.1 ((c.2 j).iff (V j))) (.imp (.and c.1 (c.2 j)) (V j)))
        (10 ^ 12 * (M1 + 1)) :=
      fproves_of_taut7 3 M1 σ T (by decide) (by decide)
        (fun i hi => by
          match i with
          | 0 => exact Nat.le_trans hc1 (by dsimp only [M1]; omega)
          | 1 => exact Nat.le_trans (hc2 j) (by dsimp only [M1]; omega)
          | 2 => exact Nat.le_trans (hV j) (by dsimp only [M1]; omega)
          | _ + 3 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
    refine (fderives_apply1 ht (hagree c hcm j)).mono ?_
    have := hc2 j; have := hV j
    dsimp only [ruleCost7, M1, BForm.iff, BForm.bSize]; omega
  have hfwd := frege_orList_elim (M := M1) L (Nat.le_trans hΓ (by dsimp only [M1]; omega))
    (Nat.le_trans (hV j) (by dsimp only [M1]; omega)) hL_M1 hbranch
  -- Direction `(←)`: `Γ ⊢ V j → orList L` via `Γ ⊢ V j → (g ∧ U j)` + `frege_orList_imp_intro`.
  have ⟨hgSz, hUSz⟩ := hcases (g, U) hmem
  dsimp only at hgSz hUSz
  have hgu : FDerives Γ (.imp (V j) (.and g (U j))) (S + S + ruleCost7 M1) := by
    let σ : Nat → BForm := fun | 0 => g | 1 => U j | 2 => V j | _ => .bot
    let T : BForm := .imp (.and (.var 0) (BForm.iff (.var 1) (.var 2))) (.imp (.var 2) (.and (.var 0) (.var 1)))
    have ht : FProves (.imp (.and g ((U j).iff (V j))) (.imp (V j) (.and g (U j)))) (10 ^ 12 * (M1 + 1)) :=
      fproves_of_taut7 3 M1 σ T (by decide) (by decide)
        (fun i hi => by
          match i with
          | 0 => exact Nat.le_trans hgSz (by dsimp only [M1]; omega)
          | 1 => exact Nat.le_trans (hUSz j) (by dsimp only [M1]; omega)
          | 2 => exact Nat.le_trans (hV j) (by dsimp only [M1]; omega)
          | _ + 3 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
    have hand := fderives_andI hg (hUV j)
    refine (fderives_apply1 ht hand).mono ?_
    have := hUSz j; have := hV j
    dsimp only [ruleCost7, M1, BForm.iff, BForm.bSize]; omega
  have hint := frege_orList_imp_intro (M := M1) L (Nat.le_trans hΓ (by dsimp only [M1]; omega)) hL_M1
    (List.mem_map.mpr ⟨(g, U), hmem, rfl⟩)
  have hbwd : FDerives Γ (.imp (V j) (orList L))
      (S + S + ruleCost7 M1 + (cases.length + 1) * ruleCost ((cases.length + 1) * (M1 + 1)) + ruleCost7 M2) := by
    let σ : Nat → BForm := fun | 0 => V j | 1 => BForm.and g (U j) | 2 => orList L | _ => .bot
    let T : BForm := .imp (.and (.imp (.var 0) (.var 1)) (.imp (.var 1) (.var 2))) (.imp (.var 0) (.var 2))
    have hguSz : (BForm.and g (U j)).bSize ≤ M1 := by have := hUSz j; dsimp only [M1, BForm.bSize]; omega
    have hV2 : (V j).bSize ≤ M2 := Nat.le_trans (hV j) (Nat.le_trans (by dsimp only [M1]; omega) hM1_M2)
    have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans (by dsimp only [M1]; omega) hM1_M2)
    have hgu2 : (BForm.and g (U j)).bSize ≤ M2 := Nat.le_trans hguSz hM1_M2
    have ht : FProves (.imp (.and (.imp (V j) (.and g (U j))) (.imp (.and g (U j)) (orList L)))
        (.imp (V j) (orList L))) (10 ^ 12 * (M2 + 1)) :=
      fproves_of_taut7 3 M2 σ T (by decide) (by decide)
        (fun i hi => by
          match i with
          | 0 => exact hV2
          | 1 => exact hgu2
          | 2 => exact hszOr
          | _ + 3 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
    have hand := fderives_andI hgu hint
    refine (fderives_apply1 ht hand).mono ?_
    rw [hLlen]
    have hlin : 20 * Γ.bSize + 24 * (BForm.imp (V j) (.and g (U j))).bSize +
        24 * (BForm.imp (.and g (U j)) (orList L)).bSize + 50 +
        10 ^ 12 * (M2 + 1) +
        12 * (Γ.bSize + (BForm.and (.imp (V j) (.and g (U j))) (.imp (.and g (U j)) (orList L))).bSize +
          (BForm.imp (V j) (orList L)).bSize) + 25 ≤ ruleCost7 M2 := by
      dsimp only [ruleCost7, BForm.bSize] at hgu2 hV2 hΓ2 hszOr ⊢; omega
    have hrearr : S + S + ruleCost7 M1 + (cases.length + 1) * ruleCost ((cases.length + 1) * (M1 + 1)) +
        20 * Γ.bSize + 24 * (BForm.imp (V j) (.and g (U j))).bSize +
        24 * (BForm.imp (.and g (U j)) (orList L)).bSize + 50 +
        10 ^ 12 * (M2 + 1) +
        12 * (Γ.bSize + (BForm.and (.imp (V j) (.and g (U j))) (.imp (.and g (U j)) (orList L))).bSize +
          (BForm.imp (V j) (orList L)).bSize) + 25 =
        (S + S + ruleCost7 M1 + (cases.length + 1) * ruleCost ((cases.length + 1) * (M1 + 1))) +
        (20 * Γ.bSize + 24 * (BForm.imp (V j) (.and g (U j))).bSize +
          24 * (BForm.imp (.and g (U j)) (orList L)).bSize + 50 + 10 ^ 12 * (M2 + 1) +
          12 * (Γ.bSize + (BForm.and (.imp (V j) (.and g (U j))) (.imp (.and g (U j)) (orList L))).bSize +
            (BForm.imp (V j) (orList L)).bSize) + 25) := by omega
    rw [hrearr]; exact Nat.add_le_add_left hlin _
  refine (fderives_andI hfwd hbwd).mono ?_
  rw [hLlen]
  have hrc1 : ruleCost ((cases.length + 1) * (M1 + 1)) ≤ ruleCost7 M2 := by
    have hle : (cases.length + 1) * (M1 + 1) ≤ M2 := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega) (ruleCost7_mono hle)
  have hrM1 : ruleCost7 M1 ≤ ruleCost7 M2 := ruleCost7_mono hM1_M2
  have hlin : 20 * Γ.bSize + 24 * (BForm.imp (orList L) (V j)).bSize +
      24 * (BForm.imp (V j) (orList L)).bSize + 50 ≤ ruleCost7 M2 := by
    have hV2 : (V j).bSize ≤ M2 := Nat.le_trans (hV j) (Nat.le_trans (by dsimp only [M1]; omega) hM1_M2)
    have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans (by dsimp only [M1]; omega) hM1_M2)
    dsimp only [ruleCost7, BForm.bSize]; omega
  have hstep1 : (cases.length + 1) * (S + ruleCost7 M1 + ruleCost ((cases.length + 1) * (M1 + 1))) ≤
      (cases.length + 1) * (S + 2 * ruleCost7 M2) := by
    refine Nat.mul_le_mul_left _ ?_
    have ha := Nat.add_le_add_left (Nat.add_le_add hrM1 hrc1) S
    rw [← Nat.add_assoc S, ← Nat.two_mul] at ha; exact ha
  have hstep2 : (cases.length + 1) * ruleCost ((cases.length + 1) * (M1 + 1)) ≤
      (cases.length + 1) * ruleCost7 M2 := Nat.mul_le_mul_left _ hrc1
  have hstepB : S + S + ruleCost7 M1 + (cases.length + 1) * ruleCost ((cases.length + 1) * (M1 + 1)) +
      ruleCost7 M2 ≤ S + S + ruleCost7 M2 + (cases.length + 1) * ruleCost7 M2 + ruleCost7 M2 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hrM1 _) hstep2) _
  have htot : (cases.length + 1) * (S + 2 * ruleCost7 M2) +
      (S + S + ruleCost7 M2 + (cases.length + 1) * ruleCost7 M2 + ruleCost7 M2) + ruleCost7 M2 ≤
      (cases.length + 3) * (S + 4 * ruleCost7 M2) := by
    let R := ruleCost7 M2
    have h1 : (cases.length + 1) * (S + 2 * R) + (cases.length + 1) * R =
        (cases.length + 1) * (S + 3 * R) := by
      rw [← Nat.mul_add, Nat.add_assoc S, show 2 * R + R = 3 * R by rw [Nat.succ_mul 2 R]]
    have h2 : (cases.length + 1) * (S + 3 * R) ≤ (cases.length + 1) * (S + 4 * R) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right R (by omega)) S)
    have h3 : (cases.length + 3) * (S + 4 * R) =
        (cases.length + 1) * (S + 4 * R) + 2 * (S + 4 * R) := by
      rw [show cases.length + 3 = (cases.length + 1) + 2 from rfl, Nat.add_mul (cases.length + 1) 2]
    have h4 : S + S + R + R + R ≤ 2 * (S + 4 * R) := by
      rw [Nat.mul_add 2, Nat.two_mul S, ← Nat.mul_assoc 2 4 R]
      have h3R : R + R + R ≤ 8 * R := by
        rw [← Nat.two_mul R, ← Nat.succ_mul 2 R]; exact Nat.mul_le_mul_right R (by omega)
      have hre : S + S + R + R + R = (S + S) + (R + R + R) := by omega
      rw [hre]; exact Nat.add_le_add_left h3R _
    have hre2 : (cases.length + 1) * (S + 2 * R) + (S + S + R + (cases.length + 1) * R + R) + R =
        ((cases.length + 1) * (S + 2 * R) + (cases.length + 1) * R) + (S + S + R + R + R) := by omega
    change ((cases.length + 1) * (S + 2 * R) + (S + S + R + (cases.length + 1) * R + R) + R) ≤
      (cases.length + 3) * (S + 4 * R)
    rw [hre2, h1, h3]; exact Nat.add_le_add h2 h4
  have hre3 : (cases.length + 1) * (S + ruleCost7 M1 + ruleCost ((cases.length + 1) * (M1 + 1))) +
      (S + S + ruleCost7 M1 + (cases.length + 1) * ruleCost ((cases.length + 1) * (M1 + 1)) + ruleCost7 M2) +
      20 * Γ.bSize + 24 * (BForm.imp (orList L) (V j)).bSize +
      24 * (BForm.imp (V j) (orList L)).bSize + 50 =
      (cases.length + 1) * (S + ruleCost7 M1 + ruleCost ((cases.length + 1) * (M1 + 1))) +
      (S + S + ruleCost7 M1 + (cases.length + 1) * ruleCost ((cases.length + 1) * (M1 + 1)) + ruleCost7 M2) +
      (20 * Γ.bSize + 24 * (BForm.imp (orList L) (V j)).bSize +
        24 * (BForm.imp (V j) (orList L)).bSize + 50) := by omega
  rw [hre3]; exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hstep1 hstepB) hlin) htot

/-- Find a differing bit position below `W` for two distinct natural numbers `< 2 ^ W`. -/
def findDiffBit : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | w + 1, a, b => if a.testBit w != b.testBit w then w else findDiffBit w a b

/-- `findDiffBit` finds a valid bit `< W` where `a` and `b` disagree whenever `a ≠ b` and `a, b < 2 ^ W`. -/
theorem findDiffBit_spec : ∀ (W a b : Nat), a < 2 ^ W → b < 2 ^ W → a ≠ b →
    findDiffBit W a b < W ∧ a.testBit (findDiffBit W a b) ≠ b.testBit (findDiffBit W a b)
  | 0, a, b, ha, hb, hne => False.elim (by simp at ha hb; omega)
  | w + 1, a, b, ha, hb, hne => by
      dsimp only [findDiffBit]
      cases hbit : (a.testBit w != b.testBit w)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heqBit : a.testBit w = b.testBit w := by
          cases h1 : a.testBit w <;> cases h2 : b.testBit w <;> simp_all
        have ha' : a % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
        have hb' : b % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
        have hda : a / 2 ^ w = if a.testBit w then 1 else 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hlt2 : a / 2 ^ w < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), Nat.mul_comm 2 (2 ^ w), ← Nat.pow_succ]; exact ha
          cases hq : a / 2 ^ w with
          | zero => simp
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; simp
        have hdb : b / 2 ^ w = if b.testBit w then 1 else 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hlt2 : b / 2 ^ w < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), Nat.mul_comm 2 (2 ^ w), ← Nat.pow_succ]; exact hb
          cases hq : b / 2 ^ w with
          | zero => simp
          | succ m =>
              have hm0 : m = 0 := by omega
              subst hm0; simp
        have hneMod : a % 2 ^ w ≠ b % 2 ^ w := by
          intro hmod
          apply hne
          have h1 := (Nat.div_add_mod a (2 ^ w)).symm
          have h2 := (Nat.div_add_mod b (2 ^ w)).symm
          rw [h1, h2, hda, hdb, heqBit, hmod]
        have hfind_eq : findDiffBit w (a % 2 ^ w) (b % 2 ^ w) = findDiffBit w a b := by
          have hmodBit : ∀ k, k ≤ w →
              findDiffBit k (a % 2 ^ w) (b % 2 ^ w) = findDiffBit k a b := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ r ih =>
                intro hr
                dsimp only [findDiffBit]
                have h1 : (a % 2 ^ w).testBit r = a.testBit r := by
                  rw [Nat.testBit_mod_two_pow]; simp [show r < w by omega]
                have h2 : (b % 2 ^ w).testBit r = b.testBit r := by
                  rw [Nat.testBit_mod_two_pow]; simp [show r < w by omega]
                rw [h1, h2]; split
                · rfl
                · exact ih (by omega)
          exact hmodBit w (Nat.le_refl w)
        obtain ⟨h1, h2⟩ := findDiffBit_spec w (a % 2 ^ w) (b % 2 ^ w) ha' hb' hneMod
        rw [hfind_eq] at h1 h2
        have hb1 : (a % 2 ^ w).testBit (findDiffBit w a b) = a.testBit (findDiffBit w a b) := by
          rw [Nat.testBit_mod_two_pow]; simp [h1]
        have hb2 : (b % 2 ^ w).testBit (findDiffBit w a b) = b.testBit (findDiffBit w a b) := by
          rw [Nat.testBit_mod_two_pow]; simp [h1]
        rw [hb1, hb2] at h2
        exact ⟨by omega, h2⟩
      · simp only [↓reduceIte]
        exact ⟨Nat.lt_succ_self w, by cases h1 : a.testBit w <;> cases h2 : b.testBit w <;> simp_all⟩

/-- Disjointness of distinct constant-equality guards:
if `a ≠ b` and `a, b < 2 ^ W`, then `Γ ∧ eqVec X (constVec W a) ⊢ ¬ eqVec X (constVec W b)`. -/
theorem frege_eqVec_const_disjoint {W M : Nat} {Γ : BForm} {X : BVec W} {a b : Nat}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M) (ha : a < 2 ^ W) (hb : b < 2 ^ W) (hne : a ≠ b) :
    FDerives (.and Γ (eqVec X (constVec W a))) (.neg (eqVec X (constVec W b)))
      ((W + 2) ^ 2 * ruleCost7 (orderBound W M)) := by
  let Γa := BForm.and Γ (eqVec X (constVec W a))
  let Γab := BForm.and Γa (eqVec X (constVec W b))
  let Mc := orderBound W M
  have hCa : (constVec W a).maxSz M := maxSz_mono (maxSz_constVec W a) hM
  have hCb : (constVec W b).maxSz M := maxSz_mono (maxSz_constVec W b) hM
  have heqA_sz : (eqVec X (constVec W a)).bSize ≤ W * (4 * M + 4) + 1 := bSize_eqVec_le hX hCa
  have heqB_sz : (eqVec X (constVec W b)).bSize ≤ W * (4 * M + 4) + 1 := bSize_eqVec_le hX hCb
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hΓa_sz : Γa.bSize ≤ Mc := by
    have h1 : W * (4 * M + 4) + M ≤ (W + 1) * (8 * M + 18) := by
      rw [Nat.add_mul W 1 (8 * M + 18), Nat.one_mul]
      have := Nat.mul_le_mul_left W (show 4 * M + 4 ≤ 8 * M + 18 by omega); omega
    dsimp only [Γa, Mc, orderBound, BForm.bSize]; omega
  have hΓab_sz : Γab.bSize ≤ 2 * Mc := by
    have h1 : (eqVec X (constVec W b)).bSize + 1 ≤ Mc := by
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 4 * M + 4 ≤ 8 * M + 18 by omega)
      dsimp only [Mc, orderBound]; omega
    dsimp only [Γab, BForm.bSize]; omega
  obtain ⟨hbitLt, hbitNe⟩ := findDiffBit_spec W a b ha hb hne
  let j : Fin W := ⟨findDiffBit W a b, hbitLt⟩
  have hA : FDerives Γab ((X j).iff (constVec W a j))
      (ruleCost (2 * Mc) + 100 * (W + 1) * (W * (4 * (2 * Mc) + 4) + 4 * (2 * Mc) + 6)) := by
    have h1 := fderives_andER (fderives_andEL (fderives_id Γab))
    have h2 : FDerives Γab (eqVec X (constVec W a)) (ruleCost (2 * Mc)) :=
      h1.mono (by dsimp only [Γab, Γa, ruleCost, BForm.bSize] at hΓab_sz hΓa_sz ⊢; omega)
    exact fveceq_of_eqVec (M := 2 * Mc) hΓab_sz (maxSz_mono hX (by omega))
      (maxSz_mono hCa (by omega)) h2 j
  have hB : FDerives Γab ((X j).iff (constVec W b j))
      (ruleCost (2 * Mc) + 100 * (W + 1) * (W * (4 * (2 * Mc) + 4) + 4 * (2 * Mc) + 6)) := by
    have h1 := fderives_andER (fderives_id Γab)
    have h2 : FDerives Γab (eqVec X (constVec W b)) (ruleCost (2 * Mc)) :=
      h1.mono (by dsimp only [Γab, ruleCost, BForm.bSize] at hΓab_sz ⊢; omega)
    exact fveceq_of_eqVec (M := 2 * Mc) hΓab_sz (maxSz_mono hX (by omega))
      (maxSz_mono hCb (by omega)) h2 j
  have hcontra : FDerives Γab (X j) (ruleCost7 Mc + 100 * (W + 1) * (W * (8 * Mc + 4) + 8 * Mc + 6)) ∧
      FDerives Γab (.neg (X j)) (ruleCost7 Mc + 100 * (W + 1) * (W * (8 * Mc + 4) + 8 * Mc + 6)) := by
    have htop_imp : ∀ {S : Nat}, FDerives Γab ((X j).iff .top) S →
        FDerives Γab (X j) (S + 10 ^ 12 * (Mc + 1) + 120 * Mc + 80) := fun h => by
      let σ : Nat → BForm := fun | 0 => X j | _ => .bot
      let T : BForm := .imp (BForm.iff (.var 0) .top) (.var 0)
      have ht : FProves (.imp ((X j).iff .top) (X j)) (10 ^ 12 * (Mc + 1)) :=
        fproves_of_taut7 1 Mc σ T (by decide) (by decide)
          (fun i hi => by match i with | 0 => exact Nat.le_trans (hX j) hM_Mc | _ + 1 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
      refine (fderives_apply1 ht h).mono ?_
      have := Nat.le_trans (hX j) hM_Mc; dsimp only [BForm.iff, BForm.bSize]; omega
    have hbot_imp : ∀ {S : Nat}, FDerives Γab ((X j).iff .bot) S →
        FDerives Γab (.neg (X j)) (S + 10 ^ 12 * (Mc + 1) + 120 * Mc + 80) := fun h => by
      let σ : Nat → BForm := fun | 0 => X j | _ => .bot
      let T : BForm := .imp (BForm.iff (.var 0) .bot) (.neg (.var 0))
      have ht : FProves (.imp ((X j).iff .bot) (.neg (X j))) (10 ^ 12 * (Mc + 1)) :=
        fproves_of_taut7 1 Mc σ T (by decide) (by decide)
          (fun i hi => by match i with | 0 => exact Nat.le_trans (hX j) hM_Mc | _ + 1 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
      refine (fderives_apply1 ht h).mono ?_
      have := Nat.le_trans (hX j) hM_Mc; dsimp only [BForm.iff, BForm.bSize]; omega
    have hrc_add : ruleCost (2 * Mc) + 10 ^ 12 * (Mc + 1) + 120 * Mc + 80 ≤ ruleCost7 Mc := by
      dsimp only [ruleCost, ruleCost7]; omega
    have h42 : 4 * (2 * Mc) = 8 * Mc := by omega
    have hstep_b : ruleCost (2 * Mc) + 100 * (W + 1) * (W * (4 * (2 * Mc) + 4) + 4 * (2 * Mc) + 6) +
        10 ^ 12 * (Mc + 1) + 120 * Mc + 80 ≤
        ruleCost7 Mc + 100 * (W + 1) * (W * (8 * Mc + 4) + 8 * Mc + 6) := by
      rw [h42]
      have hre : ruleCost (2 * Mc) + 100 * (W + 1) * (W * (8 * Mc + 4) + 8 * Mc + 6) +
          10 ^ 12 * (Mc + 1) + 120 * Mc + 80 =
          (ruleCost (2 * Mc) + 10 ^ 12 * (Mc + 1) + 120 * Mc + 80) +
          100 * (W + 1) * (W * (8 * Mc + 4) + 8 * Mc + 6) := by omega
      rw [hre]; exact Nat.add_le_add_right hrc_add _
    dsimp only [constVec] at hA hB
    cases haB : a.testBit j.val <;> cases hbB : b.testBit j.val
    · exact False.elim (hbitNe (haB.trans hbB.symm))
    · simp only [haB, hbB, Bool.false_eq_true, ↓reduceIte] at hA hB
      exact ⟨(htop_imp hB).mono hstep_b, (hbot_imp hA).mono hstep_b⟩
    · simp only [haB, hbB, Bool.false_eq_true, ↓reduceIte] at hA hB
      exact ⟨(htop_imp hA).mono hstep_b, (hbot_imp hB).mono hstep_b⟩
    · exact False.elim (hbitNe (haB.trans hbB.symm))
  have hni := fderives_neg_intro (M := Mc) hΓa_sz (by
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 4 * M + 4 ≤ 8 * M + 18 by omega)
      dsimp only [Mc, orderBound]; omega)
    (Nat.le_trans (hX j) hM_Mc) hcontra.1 hcontra.2
  refine hni.mono ?_
  have hrc1 : ruleCost Mc ≤ ruleCost7 Mc := by dsimp only [ruleCost, ruleCost7]; omega
  have h2 : 200 * (W + 1) * (W * (8 * Mc + 4) + 8 * Mc + 6) ≤ (W + 1) * ((W + 1) * ruleCost7 Mc) := by
    have hinner : 200 * (W * (8 * Mc + 4) + 8 * Mc + 6) ≤ (W + 1) * ruleCost7 Mc := by
      have ha : W * (8 * Mc + 4) + 8 * Mc + 6 ≤ (W + 1) * (8 * Mc + 6) := by
        rw [Nat.add_mul W 1 (8 * Mc + 6), Nat.one_mul]
        have := Nat.mul_le_mul_left W (show 8 * Mc + 4 ≤ 8 * Mc + 6 by omega); omega
      have hb : 200 * (8 * Mc + 6) ≤ ruleCost7 Mc := by dsimp only [ruleCost7]; omega
      calc 200 * (W * (8 * Mc + 4) + 8 * Mc + 6)
          ≤ 200 * ((W + 1) * (8 * Mc + 6)) := Nat.mul_le_mul_left 200 ha
        _ = (W + 1) * (200 * (8 * Mc + 6)) := Nat.mul_left_comm 200 (W + 1) _
        _ ≤ (W + 1) * ruleCost7 Mc := Nat.mul_le_mul_left (W + 1) hb
    rw [Nat.mul_assoc 200, Nat.mul_left_comm 200 (W + 1)]
    exact Nat.mul_le_mul_left (W + 1) hinner
  have h3 : (W + 1) * ((W + 1) * ruleCost7 Mc) + 3 * ruleCost7 Mc ≤ (W + 2) ^ 2 * ruleCost7 Mc := by
    rw [← Nat.mul_assoc, ← Nat.pow_two, show (W + 1) ^ 2 * ruleCost7 Mc + 3 * ruleCost7 Mc =
      ((W + 1) ^ 2 + 3) * ruleCost7 Mc by rw [Nat.add_mul]]
    exact Nat.mul_le_mul_right _ (by
      have hsq : (W + 2) ^ 2 = (W + 1) ^ 2 + 2 * (W + 1) + 1 := by
        rw [Nat.pow_two, Nat.pow_two, show W + 2 = (W + 1) + 1 from rfl,
            Nat.add_mul (W + 1) 1, Nat.mul_add (W + 1) (W + 1) 1, Nat.one_mul, Nat.mul_one]
        omega
      omega)
  let T := 100 * (W + 1) * (W * (8 * Mc + 4) + 8 * Mc + 6)
  have h2T : T + T = 200 * (W + 1) * (W * (8 * Mc + 4) + 8 * Mc + 6) := by
    dsimp only [T]; rw [← Nat.add_mul, ← Nat.add_mul]
  have h3r : ruleCost7 Mc + ruleCost7 Mc + ruleCost Mc ≤ 3 * ruleCost7 Mc := nt_3x_of_le hrc1
  change ruleCost7 Mc + T + (ruleCost7 Mc + T) + ruleCost Mc ≤ (W + 2) ^ 2 * ruleCost7 Mc
  rw [nt_add_dup_eq (ruleCost7 Mc) T (ruleCost Mc), h2T]
  exact Nat.le_trans (Nat.add_le_add h2 h3r) h3

/-- Number of trailing `1`-bits of `n` (i.e. least bit index `k` with `n.testBit k = false`). -/
def trailingOnes (n : Nat) : Nat :=
  if n % 2 = 1 then trailingOnes (n / 2) + 1 else 0

/-- Specification of `trailingOnes n` on all bit positions of `n` and `n + 1`. -/
theorem trailingOnes_spec (n : Nat) :
    (∀ j < trailingOnes n, n.testBit j = true ∧ (n + 1).testBit j = false) ∧
    (n.testBit (trailingOnes n) = false ∧ (n + 1).testBit (trailingOnes n) = true) ∧
    (∀ j, trailingOnes n < j → (n + 1).testBit j = n.testBit j) := by
  refine Nat.strongRecOn (motive := fun n =>
    (∀ j < trailingOnes n, n.testBit j = true ∧ (n + 1).testBit j = false) ∧
    (n.testBit (trailingOnes n) = false ∧ (n + 1).testBit (trailingOnes n) = true) ∧
    (∀ j, trailingOnes n < j → (n + 1).testBit j = n.testBit j)) n fun n ih => ?_
  unfold trailingOnes
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hlt : n / 2 < n := by omega
    obtain ⟨h1, h2, h3⟩ := ih (n / 2) hlt
    have hn1 : (n + 1) / 2 = n / 2 + 1 := by omega
    refine ⟨fun j hj => ?_, ?_, fun j hj => ?_⟩
    · cases j with
      | zero =>
          rw [Nat.testBit_zero, Nat.testBit_zero]
          have hn1m : (n + 1) % 2 = 0 := by omega
          simp [hodd, hn1m]
      | succ j' =>
          rw [Nat.testBit_succ, Nat.testBit_succ, hn1]
          exact h1 j' (by omega)
    · rw [Nat.testBit_succ, Nat.testBit_succ, hn1]; exact h2
    · cases j with
      | zero => omega
      | succ j' =>
          rw [Nat.testBit_succ, Nat.testBit_succ, hn1]
          exact h3 j' (by omega)
  · simp only [hodd, ↓reduceIte]
    have heven : n % 2 = 0 := by omega
    have hn1 : (n + 1) / 2 = n / 2 := by omega
    refine ⟨fun j hj => False.elim (Nat.not_lt_zero _ hj), ?_, fun j hj => ?_⟩
    · rw [Nat.testBit_zero, Nat.testBit_zero]
      have hn1m : (n + 1) % 2 = 1 := by omega
      simp [heven, hn1m]
    · cases j with
      | zero => omega
      | succ j' => rw [Nat.testBit_succ, Nat.testBit_succ, hn1]

/-- If `n + 1 < 2 ^ W`, then `trailingOnes n < W`. -/
theorem trailingOnes_lt_of_succ_lt {W n : Nat} (hn : n + 1 < 2 ^ W) : trailingOnes n < W := by
  have hbit := (trailingOnes_spec n).2.1.2
  refine Nat.lt_of_not_ge fun hle => ?_
  have hpow : 2 ^ W ≤ 2 ^ trailingOnes n := Nat.pow_le_pow_right (by omega) hle
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn hpow)] at hbit
  simp at hbit

/-- Exact successor squeeze in Frege: if `n + 1 < 2 ^ W`, `Γ ⊢ ¬ ltVec A (constVec W n)`,
and `Γ ⊢ ltVec A (constVec W (n + 1))`, then `FVecEq Γ A (constVec W n)`. -/
theorem frege_not_lt_and_lt_succ {W M S₁ S₂ : Nat} {Γ : BForm} {A : BVec W} {n : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (hn : n + 1 < 2 ^ W)
    (hge : FDerives Γ (.neg (ltVec A (constVec W n))) S₁)
    (hlt : FDerives Γ (ltVec A (constVec W (n + 1))) S₂) :
    FVecEq Γ A (constVec W n) (S₁ + S₂ + (2 * W + 6) * ruleCost7 (orderBound W M)) := by
  let Mc := orderBound W M
  let k := trailingOnes n
  have hkW : k < W := trailingOnes_lt_of_succ_lt hn
  obtain ⟨hlow, ⟨hnk, hn1k⟩, hhigh⟩ := trailingOnes_spec n
  have hCn : (constVec W n).maxSz M := maxSz_mono (maxSz_constVec W n) hM
  have hCn1 : (constVec W (n + 1)).maxSz M := maxSz_mono (maxSz_constVec W (n + 1)) hM
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hltSz : ∀ (B : BVec W) (_ : B.maxSz M) (r : Nat), r ≤ W → (ltVecAux A B r).bSize ≤ Mc := by
    intro B hB r hr
    refine Nat.le_trans (bSize_ltVecAux_le hA hB r) ?_
    dsimp only [Mc, orderBound]
    have := Nat.mul_le_mul (show r ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega
  -- Step 1: Below `k`, `constVec W (n + 1)` is `.bot`, so `Γ ⊢ ¬ ltVecAux A (n + 1) k` in `(k + 1) * ruleCost7 Mc`.
  have hneg_lt1_k : FDerives Γ (.neg (ltVecAux A (constVec W (n + 1)) k)) ((k + 1) * ruleCost7 Mc) := by
    have aux : ∀ r, r ≤ k → FDerives Γ (.neg (ltVecAux A (constVec W (n + 1)) r)) ((r + 1) * ruleCost7 Mc) := by
      intro r hr
      induction r with
      | zero =>
          dsimp only [ltVecAux]
          have ht : FProves (.neg .bot) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 0 Mc (fun _ => .bot) (.neg .bot) (by decide) (by decide)
              (fun _ h => absurd h (Nat.not_lt_zero _)) trivial (fun _ => rfl)
          refine (fderives_weaken Γ ht).mono ?_
          dsimp only [ruleCost7, BForm.bSize]; omega
      | succ r ih =>
          have hih := ih (by omega)
          have hrW : r < W := by omega
          have hbit : constVec W (n + 1) ⟨r, hrW⟩ = .bot := by
            dsimp only [constVec]; simp [(hlow r (by omega)).2]
          dsimp only [ltVecAux]; simp only [hrW, ↓reduceDIte, hbit]
          let σ : Nat → BForm := fun | 0 => A ⟨r, hrW⟩ | 1 => ltVecAux A (constVec W (n + 1)) r | _ => .bot
          let T : BForm := .imp (.neg (.var 1))
            (.neg (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1))))
          have ht : FProves (.imp (.neg (ltVecAux A (constVec W (n + 1)) r))
              (.neg (.or (.and (.neg (A ⟨r, hrW⟩)) .bot)
                (.and (BForm.iff (A ⟨r, hrW⟩) .bot) (ltVecAux A (constVec W (n + 1)) r)))))
              (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 2 Mc σ T (by decide) (by decide)
              (fun i hi => by
                match i with
                | 0 => exact Nat.le_trans (hA _) hM_Mc
                | 1 => exact hltSz _ hCn1 r (by omega)
                | _ + 2 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
          refine (fderives_apply1 ht hih).mono ?_
          have ha := Nat.le_trans (hA ⟨r, hrW⟩) hM_Mc
          have hl := hltSz _ hCn1 r (by omega)
          rw [Nat.add_mul (r + 1) 1, Nat.one_mul]
          exact nt_apply1_le (by dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega)
    exact aux k (Nat.le_refl k)
  -- Step 2: Top-down induction from `W` down to `k + 1`, carrying the single conjunction
  -- `¬ ltVecAux A n (W - d) ∧ ltVecAux A (n + 1) (W - d)` additively (zero doubling).
  have htop : ∀ d, d ≤ W - (k + 1) →
      FDerives Γ (.and (.neg (ltVecAux A (constVec W n) (W - d)))
          (ltVecAux A (constVec W (n + 1)) (W - d)))
        (S₁ + S₂ + (d + 1) * ruleCost7 Mc) ∧
      (∀ j : Fin W, W - d ≤ j.val →
        FDerives Γ ((A j).iff (constVec W n j)) (S₁ + S₂ + (d + 1) * ruleCost7 Mc)) := by
    intro d hd
    induction d with
    | zero =>
        rw [Nat.sub_zero, Nat.zero_add, Nat.one_mul]
        refine ⟨(fderives_andI hge hlt).mono ?_, fun j hj => absurd hj (Nat.not_le_of_gt j.isLt)⟩
        have h1 := hltSz _ hCn W (Nat.le_refl W)
        have h2 := hltSz _ hCn1 W (Nat.le_refl W)
        dsimp only [ltVec, ruleCost7, BForm.bSize] at h1 h2 ⊢; omega
    | succ r ih =>
        obtain ⟨hconj, hbits⟩ := ih (by omega)
        let m := W - (r + 1)
        have hmW : m < W := by dsimp only [m]; omega
        have hmk : k < m := by dsimp only [m]; omega
        have hm1 : W - r = m + 1 := by dsimp only [m]; omega
        rw [hm1] at hconj hbits
        have hcEq : constVec W (n + 1) ⟨m, hmW⟩ = constVec W n ⟨m, hmW⟩ := by
          dsimp only [constVec]; rw [hhigh m hmk]
        dsimp only [ltVecAux] at hconj
        simp only [hmW, ↓reduceDIte] at hconj
        rw [hcEq] at hconj
        let c := constVec W n ⟨m, hmW⟩
        let x0 := ltVecAux A (constVec W n) m
        let x1 := ltVecAux A (constVec W (n + 1)) m
        let σ : Nat → BForm := fun | 0 => A ⟨m, hmW⟩ | 1 => c | 2 => x0 | 3 => x1 | _ => .bot
        let P0 : BForm := .neg (.or (.and (.neg (.var 0)) (.var 1)) (.and (BForm.iff (.var 0) (.var 1)) (.var 2)))
        let P1 : BForm := .or (.and (.neg (.var 0)) (.var 1)) (.and (BForm.iff (.var 0) (.var 1)) (.var 3))
        have hσ : ∀ i < 4, (σ i).bSize ≤ Mc := fun i hi => by
          match i with
          | 0 => exact Nat.le_trans (hA _) hM_Mc
          | 1 => exact Nat.le_trans (hCn _) hM_Mc
          | 2 => exact hltSz _ hCn m (by omega)
          | 3 => exact hltSz _ hCn1 m (by omega)
          | _ + 4 => omega
        have hstepNext : FDerives Γ (.and (.neg x0) x1) (S₁ + S₂ + (r + 2) * ruleCost7 Mc) := by
          let T : BForm := .imp (.and P0 P1) (.and (.neg (.var 2)) (.var 3))
          have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 4 Mc σ T (by decide) (by decide) hσ (varsLt_of_bool T (by decide))
              (fun v => by
                simp only [T, P0, P1, BForm.bEval, BForm.bEval_iff]
                cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
          refine (fderives_apply1 ht hconj).mono ?_
          have h0 := Nat.le_trans (hA ⟨m, hmW⟩) hM_Mc
          have h1 := Nat.le_trans (hCn ⟨m, hmW⟩) hM_Mc
          have h2 := hltSz _ hCn m (by omega)
          have h3 := hltSz _ hCn1 m (by omega)
          rw [Nat.add_mul (r + 1) 1, Nat.one_mul, ← Nat.add_assoc (S₁ + S₂)]
          exact nt_apply1_le (by simp only [substBForm, σ, c, x0, x1, P0, P1, ruleCost7, BForm.iff, BForm.bSize]; omega)
        have hstepBit : FDerives Γ ((A ⟨m, hmW⟩).iff c) (S₁ + S₂ + (r + 2) * ruleCost7 Mc) := by
          let T : BForm := .imp (.and P0 P1) (BForm.iff (.var 0) (.var 1))
          have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 4 Mc σ T (by decide) (by decide) hσ (varsLt_of_bool T (by decide))
              (fun v => by
                simp only [T, P0, P1, BForm.bEval, BForm.bEval_iff]
                cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
          refine (fderives_apply1 ht hconj).mono ?_
          have h0 := Nat.le_trans (hA ⟨m, hmW⟩) hM_Mc
          have h1 := Nat.le_trans (hCn ⟨m, hmW⟩) hM_Mc
          have h2 := hltSz _ hCn m (by omega)
          have h3 := hltSz _ hCn1 m (by omega)
          rw [Nat.add_mul (r + 1) 1, Nat.one_mul, ← Nat.add_assoc (S₁ + S₂)]
          exact nt_apply1_le (by simp only [substBForm, σ, c, x0, x1, P0, P1, ruleCost7, BForm.iff, BForm.bSize]; omega)
        refine ⟨hstepNext, fun j hj => ?_⟩
        if hjm : j.val = m then
          have hjEq : j = ⟨m, hmW⟩ := Fin.ext hjm
          subst hjEq; exact hstepBit
        else
          exact (hbits j (by omega)).mono
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  -- Step 3: At `m = k`: combine `htop (W - (k + 1))` with `hneg_lt1_k` to get `A k ↔ .bot` and `¬ ltVecAux A n k`.
  obtain ⟨hconjK1, hbitsHi⟩ := htop (W - (k + 1)) (Nat.le_refl _)
  have hWk1 : W - (W - (k + 1)) = k + 1 := by omega
  rw [hWk1] at hconjK1 hbitsHi
  have hbitK0 : constVec W n ⟨k, hkW⟩ = .bot := by dsimp only [constVec]; rw [hnk]; rfl
  have hbitK1 : constVec W (n + 1) ⟨k, hkW⟩ = .top := by dsimp only [constVec]; rw [hn1k]; rfl
  dsimp only [ltVecAux] at hconjK1
  simp only [hkW, ↓reduceDIte, hbitK0, hbitK1] at hconjK1
  have handK := fderives_andI hconjK1 hneg_lt1_k
  let x0k := ltVecAux A (constVec W n) k
  let x1k := ltVecAux A (constVec W (n + 1)) k
  let σk : Nat → BForm := fun | 0 => A ⟨k, hkW⟩ | 1 => x0k | 2 => x1k | _ => .bot
  let PK : BForm := .and (.and (.neg (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1))))
      (.or (.and (.neg (.var 0)) .top) (.and (BForm.iff (.var 0) .top) (.var 2)))) (.neg (.var 2))
  have hσk : ∀ i < 3, (σk i).bSize ≤ Mc := fun i hi => by
    match i with
    | 0 => exact Nat.le_trans (hA _) hM_Mc
    | 1 => exact hltSz _ hCn k (by omega)
    | 2 => exact hltSz _ hCn1 k (by omega)
    | _ + 3 => omega
  have hbitK : FDerives Γ ((A ⟨k, hkW⟩).iff (constVec W n ⟨k, hkW⟩))
      (S₁ + S₂ + (W + 3) * ruleCost7 Mc) := by
    rw [hbitK0]
    let T : BForm := .imp PK (BForm.iff (.var 0) .bot)
    have ht : FProves (substBForm σk T) (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 3 Mc σk T (by decide) (by decide) hσk (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, PK, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
    refine (fderives_apply1 ht handK).mono ?_
    have h0 := Nat.le_trans (hA ⟨k, hkW⟩) hM_Mc
    have h1 := hltSz _ hCn k (by omega)
    have h2 := hltSz _ hCn1 k (by omega)
    have hsum : (W - (k + 1) + 1) * ruleCost7 Mc + (k + 1) * ruleCost7 Mc + 2 * ruleCost7 Mc =
        (W + 3) * ruleCost7 Mc := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    have hlin : 20 * Γ.bSize + 24 * (BForm.and (.neg (.or (.and (.neg (A ⟨k, hkW⟩)) .bot)
        (.and ((A ⟨k, hkW⟩).iff .bot) x0k))) (.or (.and (.neg (A ⟨k, hkW⟩)) .top)
        (.and ((A ⟨k, hkW⟩).iff .top) x1k))).bSize + 24 * (BForm.neg x1k).bSize + 50 +
        10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize + (substBForm σk PK).bSize + ((A ⟨k, hkW⟩).iff .bot).bSize) + 25 ≤
        2 * ruleCost7 Mc := by
      simp only [substBForm, σk, x0k, x1k, PK, ruleCost7, BForm.iff, BForm.bSize]; omega
    rw [← hsum]
    dsimp only [x0k, x1k] at hlin
    exact nt_k_step_le hlin
  have hneg0K : FDerives Γ (.neg x0k) (S₁ + S₂ + (W + 3) * ruleCost7 Mc) := by
    let T : BForm := .imp PK (.neg (.var 1))
    have ht : FProves (substBForm σk T) (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 3 Mc σk T (by decide) (by decide) hσk (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, PK, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
    refine (fderives_apply1 ht handK).mono ?_
    have h0 := Nat.le_trans (hA ⟨k, hkW⟩) hM_Mc
    have h1 := hltSz _ hCn k (by omega)
    have h2 := hltSz _ hCn1 k (by omega)
    have hsum : (W - (k + 1) + 1) * ruleCost7 Mc + (k + 1) * ruleCost7 Mc + 2 * ruleCost7 Mc =
        (W + 3) * ruleCost7 Mc := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    have hlin : 20 * Γ.bSize + 24 * (BForm.and (.neg (.or (.and (.neg (A ⟨k, hkW⟩)) .bot)
        (.and ((A ⟨k, hkW⟩).iff .bot) x0k))) (.or (.and (.neg (A ⟨k, hkW⟩)) .top)
        (.and ((A ⟨k, hkW⟩).iff .top) x1k))).bSize + 24 * (BForm.neg x1k).bSize + 50 +
        10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize + (substBForm σk PK).bSize + (BForm.neg x0k).bSize) + 25 ≤
        2 * ruleCost7 Mc := by
      simp only [substBForm, σk, x0k, x1k, PK, ruleCost7, BForm.iff, BForm.bSize]; omega
    rw [← hsum]
    dsimp only [x0k, x1k] at hlin
    exact nt_k_step_le hlin
  -- Step 4: Downward induction from `k` to `0` (`d ≤ k`): below `k`, `constVec W n` is `.top`.
  have hbot : ∀ d, d ≤ k →
      FDerives Γ (.neg (ltVecAux A (constVec W n) (k - d))) (S₁ + S₂ + (W + 3 + d) * ruleCost7 Mc) ∧
      (∀ j : Fin W, k - d ≤ j.val → j.val < k →
        FDerives Γ ((A j).iff (constVec W n j)) (S₁ + S₂ + (W + 3 + d) * ruleCost7 Mc)) := by
    intro d hd
    induction d with
    | zero =>
        rw [Nat.sub_zero, Nat.add_zero]
        exact ⟨hneg0K, fun j hj1 hj2 => False.elim (by omega)⟩
    | succ r ih =>
        obtain ⟨hprev, hbits⟩ := ih (by omega)
        let m := k - (r + 1)
        have hmW : m < W := by dsimp only [m]; omega
        have hmk : m < k := by dsimp only [m]; omega
        have hm1 : k - r = m + 1 := by dsimp only [m]; omega
        rw [hm1] at hprev hbits
        have hbitT : constVec W n ⟨m, hmW⟩ = .top := by
          dsimp only [constVec]; simp [(hlow m hmk).1]
        dsimp only [ltVecAux] at hprev
        simp only [hmW, ↓reduceDIte, hbitT] at hprev
        let σ : Nat → BForm := fun | 0 => A ⟨m, hmW⟩ | 1 => ltVecAux A (constVec W n) m | _ => .bot
        let Pm : BForm := .neg (.or (.and (.neg (.var 0)) .top) (.and (BForm.iff (.var 0) .top) (.var 1)))
        have hσm : ∀ i < 2, (σ i).bSize ≤ Mc := fun i hi => by
          match i with
          | 0 => exact Nat.le_trans (hA _) hM_Mc
          | 1 => exact hltSz _ hCn m (by omega)
          | _ + 2 => omega
        have hnext : FDerives Γ (.neg (ltVecAux A (constVec W n) m))
            (S₁ + S₂ + (W + 3 + (r + 1)) * ruleCost7 Mc) := by
          let T : BForm := .imp Pm (.neg (.var 1))
          have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 2 Mc σ T (by decide) (by decide) hσm (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, Pm, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
          refine (fderives_apply1 ht hprev).mono ?_
          have h0 := Nat.le_trans (hA ⟨m, hmW⟩) hM_Mc
          have h1 := hltSz _ hCn m (by omega)
          rw [show W + 3 + (r + 1) = (W + 3 + r) + 1 by omega, Nat.add_mul (W + 3 + r) 1,
              Nat.one_mul, ← Nat.add_assoc (S₁ + S₂)]
          exact nt_apply1_le (by simp only [substBForm, σ, Pm, ruleCost7, BForm.iff, BForm.bSize]; omega)
        have hbitm : FDerives Γ ((A ⟨m, hmW⟩).iff (constVec W n ⟨m, hmW⟩))
            (S₁ + S₂ + (W + 3 + (r + 1)) * ruleCost7 Mc) := by
          rw [hbitT]
          let T : BForm := .imp Pm (BForm.iff (.var 0) .top)
          have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 2 Mc σ T (by decide) (by decide) hσm (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, Pm, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
          refine (fderives_apply1 ht hprev).mono ?_
          have h0 := Nat.le_trans (hA ⟨m, hmW⟩) hM_Mc
          have h1 := hltSz _ hCn m (by omega)
          rw [show W + 3 + (r + 1) = (W + 3 + r) + 1 by omega, Nat.add_mul (W + 3 + r) 1,
              Nat.one_mul, ← Nat.add_assoc (S₁ + S₂)]
          exact nt_apply1_le (by simp only [substBForm, σ, Pm, ruleCost7, BForm.iff, BForm.bSize]; omega)
        refine ⟨hnext, fun j hj1 hj2 => ?_⟩
        if hjm : j.val = m then
          have hjEq : j = ⟨m, hmW⟩ := Fin.ext hjm
          subst hjEq; exact hbitm
        else
          exact (hbits j (by omega) hj2).mono
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hbitsLo := (hbot k (Nat.le_refl k)).2
  rw [Nat.sub_self] at hbitsLo
  intro j
  if hjLt : j.val < k then
    exact (hbitsLo j (Nat.zero_le _) hjLt).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  else if hjEq : j.val = k then
    have hfin : j = ⟨k, hkW⟩ := Fin.ext hjEq
    subst hfin
    exact hbitK.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  else
    exact (hbitsHi j (by omega)).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)

/-- Linear-overhead range case split in Frege: if `N < 2 ^ W` and every branch
`Γ ∧ eqVec A (constVec W a) ⊢ ψ` (`a < N`) holds in size `S₁`, then
`Γ ⊢ ltVec A (constVec W N) → ψ` in size strictly linear in `N`. -/
theorem frege_caseSplit_lt_range_imp {W M S₁ : Nat} {Γ ψ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hψ : ψ.bSize ≤ M) (hM : 1 ≤ M) :
    ∀ (N : Nat), N < 2 ^ W →
      (∀ a < N, FDerives (.and Γ (eqVec A (constVec W a))) ψ S₁) →
      FDerives Γ (.imp (ltVec A (constVec W N)) ψ)
        ((N + 1) * (S₁ + 200 * (W + 4) ^ 3 * ruleCost7 (orderBound W M)))
  | 0, _, _ => by
      have h0eq : constVec W 0 = zeroVec W := funext fun j => by simp [constVec, zeroVec]
      rw [h0eq]
      let Mc := orderBound W M
      have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
      have hneg := frege_not_lt_zeroVec hΓ hA hM
      have hltMc : (ltVec A (zeroVec W)).bSize ≤ Mc := by
        refine Nat.le_trans (bSize_ltVec_le hA (maxSz_mono (maxSz_zeroVec W) hM)) ?_
        dsimp only [Mc, orderBound]
        have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega
      let σ : Nat → BForm := fun | 0 => ltVec A (zeroVec W) | 1 => ψ | _ => .bot
      let T : BForm := .imp (.neg (.var 0)) (.imp (.var 0) (.var 1))
      have ht : FProves (.imp (.neg (ltVec A (zeroVec W))) (.imp (ltVec A (zeroVec W)) ψ))
          (10 ^ 12 * (Mc + 1)) :=
        fproves_of_taut7 2 Mc σ T (by decide) (by decide)
          (fun i hi => by
            match i with
            | 0 => exact hltMc
            | 1 => exact Nat.le_trans hψ hM_Mc
            | _ + 2 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
      refine (fderives_apply1 ht hneg).mono ?_
      have hlin : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize + (BForm.neg (ltVec A (zeroVec W))).bSize +
          (BForm.imp (ltVec A (zeroVec W)) ψ).bSize) + 25 ≤ ruleCost7 Mc := by
        dsimp only [ruleCost7, BForm.bSize]; omega
      have hsum : (W + 1) * ruleCost7 Mc + ruleCost7 Mc = (W + 2) * ruleCost7 Mc :=
        (Nat.succ_mul (W + 1) _).symm
      have hW3 : W + 2 ≤ 200 * (W + 4) ^ 3 :=
        Nat.le_trans (by omega : W + 2 ≤ W + 4)
          (Nat.le_trans (Nat.le_self_pow (by omega : 3 ≠ 0) (W + 4)) (Nat.le_mul_of_pos_left _ (by omega)))
      rw [Nat.zero_add, Nat.one_mul]
      exact Nat.le_trans (nt_apply1_le hlin)
        (Nat.le_trans (by rw [hsum]; exact Nat.mul_le_mul_right _ hW3) (Nat.le_add_left _ S₁))
  | n + 1, hn, hbr => by
      let Mc := orderBound W M
      let Step := S₁ + 200 * (W + 4) ^ 3 * ruleCost7 Mc
      let Γ1 := BForm.and Γ (ltVec A (constVec W (n + 1)))
      let Γb1 := BForm.and Γ1 (ltVec A (constVec W n))
      let Γb2 := BForm.and Γ1 (.neg (ltVec A (constVec W n)))
      have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
      have hCn : (constVec W n).maxSz M := maxSz_mono (maxSz_constVec W n) hM
      have hCn1 : (constVec W (n + 1)).maxSz M := maxSz_mono (maxSz_constVec W (n + 1)) hM
      have hlt_n_sz : (ltVec A (constVec W n)).bSize ≤ Mc := by
        refine Nat.le_trans (bSize_ltVec_le hA hCn) ?_
        dsimp only [Mc, orderBound]
        have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega
      have hlt_s_sz : (ltVec A (constVec W (n + 1))).bSize ≤ Mc := by
        refine Nat.le_trans (bSize_ltVec_le hA hCn1) ?_
        dsimp only [Mc, orderBound]
        have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega
      have heq_n_sz : (eqVec A (constVec W n)).bSize ≤ Mc := by
        refine Nat.le_trans (bSize_eqVec_le hA hCn) ?_
        dsimp only [Mc, orderBound]
        have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 4 * M + 4 ≤ 8 * M + 18 by omega); omega
      have hΓ1_sz : Γ1.bSize ≤ 2 * Mc + 1 := by dsimp only [Γ1, BForm.bSize]; omega
      have hΓb1_sz : Γb1.bSize ≤ 3 * Mc + 2 := by dsimp only [Γb1, Γ1, BForm.bSize]; omega
      have hΓb2_sz : Γb2.bSize ≤ 3 * Mc + 3 := by dsimp only [Γb2, Γ1, BForm.bSize]; omega
      have hih := frege_caseSplit_lt_range_imp hΓ hA hψ hM n (by omega) (fun a ha => hbr a (by omega))
      have hΓ_b1 : FDerives Γb1 Γ (ruleCost (3 * Mc + 2)) :=
        (fderives_andEL (fderives_andEL (fderives_id Γb1))).mono
          (by dsimp only [Γb1, Γ1, ruleCost, BForm.bSize] at hΓ1_sz hΓb1_sz ⊢; omega)
      have hlt_b1 : FDerives Γb1 (ltVec A (constVec W n)) (ruleCost (3 * Mc + 2)) :=
        (fderives_andER (fderives_id Γb1)).mono
          (by dsimp only [Γb1, ruleCost, BForm.bSize] at hΓb1_sz ⊢; omega)
      have hbr1 : FDerives Γb1 ψ ((n + 1) * Step + ruleCost7 Mc) := by
        refine (fderives_mp (fderives_syl hΓ_b1 hih) hlt_b1).mono ?_
        have hlin : ruleCost (3 * Mc + 2) + 10 * Γb1.bSize + 8 * Γ.bSize +
            8 * (BForm.imp (ltVec A (constVec W n)) ψ).bSize + 20 + ruleCost (3 * Mc + 2) +
            6 * Γb1.bSize + 4 * (ltVec A (constVec W n)).bSize + 4 * ψ.bSize + 10 ≤ ruleCost7 Mc := by
          dsimp only [ruleCost, ruleCost7, BForm.bSize]; omega
        have hre : ∀ a b c d e f g h i j k : Nat,
            a + b + c + d + e + f + g + h + i + j + k = b + (a + c + d + e + f + g + h + i + j + k) :=
          fun _ _ _ _ _ _ _ _ _ _ _ => by omega
        change ruleCost (3 * Mc + 2) + (n + 1) * Step + 10 * Γb1.bSize + 8 * Γ.bSize +
            8 * (BForm.imp (ltVec A (constVec W n)) ψ).bSize + 20 + ruleCost (3 * Mc + 2) +
            6 * Γb1.bSize + 4 * (ltVec A (constVec W n)).bSize + 4 * ψ.bSize + 10 ≤
            (n + 1) * Step + ruleCost7 Mc
        rw [hre]; exact Nat.add_le_add_left hlin _
      have hΓ_b2 : FDerives Γb2 Γ (ruleCost (3 * Mc + 3)) :=
        (fderives_andEL (fderives_andEL (fderives_id Γb2))).mono
          (by dsimp only [Γb2, Γ1, ruleCost, BForm.bSize] at hΓ1_sz hΓb2_sz ⊢; omega)
      have hlt1_b2 : FDerives Γb2 (ltVec A (constVec W (n + 1))) (ruleCost (3 * Mc + 3)) :=
        (fderives_andER (fderives_andEL (fderives_id Γb2))).mono
          (by dsimp only [Γb2, Γ1, ruleCost, BForm.bSize] at hΓ1_sz hΓb2_sz ⊢; omega)
      have hge_b2 : FDerives Γb2 (.neg (ltVec A (constVec W n))) (ruleCost (3 * Mc + 3)) :=
        (fderives_andER (fderives_id Γb2)).mono
          (by dsimp only [Γb2, ruleCost, BForm.bSize] at hΓb2_sz ⊢; omega)
      have hveq_b2 := frege_not_lt_and_lt_succ (M := 3 * Mc + 3) hΓb2_sz
        (maxSz_mono hA (by omega)) (by omega) hn hge_b2 hlt1_b2
      have heq_b2 := eqVec_of_fveceq (M := 3 * Mc + 3) hΓb2_sz
        (maxSz_mono hA (by omega)) (maxSz_mono hCn (by omega)) hveq_b2
      have hpair_b2 := fderives_andI hΓ_b2 heq_b2
      have hbr2 : FDerives Γb2 ψ (S₁ + 180 * (W + 4) ^ 3 * ruleCost7 Mc) := by
        refine (fderives_syl hpair_b2 (hbr n (Nat.lt_succ_self n))).mono ?_
        have hrc3 : ruleCost (3 * Mc + 3) ≤ ruleCost7 Mc := by dsimp only [ruleCost, ruleCost7]; omega
        have hob : orderBound W (3 * Mc + 3) + 1 ≤ 50 * (W + 4) * (Mc + 1) := by
          dsimp only [orderBound]
          have h1 : (W + 1) * (8 * (3 * Mc + 3) + 18) ≤ (W + 4) * (42 * (Mc + 1)) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h3 : 20 + 1 ≤ (W + 4) * (6 * (Mc + 1)) :=
            Nat.le_trans (by omega : 21 ≤ 4 * 6) (Nat.mul_le_mul (by omega) (by omega))
          have h4 : (W + 4) * (42 * (Mc + 1)) + (W + 4) * (6 * (Mc + 1)) ≤
              (W + 4) * (50 * (Mc + 1)) := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (W + 4) (by omega)
          have h5 : (W + 4) * (50 * (Mc + 1)) = 50 * (W + 4) * (Mc + 1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (W + 4) 50]
          rw [Nat.add_assoc ((W + 1) * _)]
          exact Nat.le_trans (Nat.add_le_add h1 h3) (Nat.le_trans h4 (Nat.le_of_eq h5))
        have hrcOb : ruleCost7 (orderBound W (3 * Mc + 3)) ≤ 50 * (W + 4) * ruleCost7 Mc := by
          dsimp only [ruleCost7]
          calc 2 * 10 ^ 12 * (orderBound W (3 * Mc + 3) + 1)
              ≤ 2 * 10 ^ 12 * (50 * (W + 4) * (Mc + 1)) := Nat.mul_le_mul_left _ hob
            _ = 50 * (W + 4) * (2 * 10 ^ 12 * (Mc + 1)) := by
                rw [Nat.mul_left_comm (2 * 10 ^ 12) (50 * (W + 4))]
        have hveq_b : ruleCost (3 * Mc + 3) + ruleCost (3 * Mc + 3) +
            (2 * W + 6) * ruleCost7 (orderBound W (3 * Mc + 3)) ≤ 110 * (W + 4) ^ 2 * ruleCost7 Mc := by
          have ha : (2 * W + 6) * ruleCost7 (orderBound W (3 * Mc + 3)) ≤ 100 * (W + 4) ^ 2 * ruleCost7 Mc := by
            have h100 : 2 * (W + 4) * (50 * (W + 4) * ruleCost7 Mc) = 100 * (W + 4) ^ 2 * ruleCost7 Mc := by
              rw [Nat.pow_two]
              calc 2 * (W + 4) * (50 * (W + 4) * ruleCost7 Mc)
                  = 2 * (W + 4) * (50 * (W + 4)) * ruleCost7 Mc := (Nat.mul_assoc ..).symm
                _ = 2 * ((W + 4) * (50 * (W + 4))) * ruleCost7 Mc := by rw [Nat.mul_assoc 2]
                _ = 2 * (50 * ((W + 4) * (W + 4))) * ruleCost7 Mc := by rw [Nat.mul_left_comm (W + 4) 50]
                _ = 100 * ((W + 4) * (W + 4)) * ruleCost7 Mc := by rw [← Nat.mul_assoc 2 50]
            exact Nat.le_trans (Nat.mul_le_mul (by omega) hrcOb) (Nat.le_of_eq h100)
          have hb : ruleCost (3 * Mc + 3) + ruleCost (3 * Mc + 3) ≤ 10 * (W + 4) ^ 2 * ruleCost7 Mc :=
            Nat.le_trans (Nat.add_le_add hrc3 hrc3) (by
              rw [← Nat.two_mul (ruleCost7 Mc)]
              exact Nat.mul_le_mul_right _ (by have : 1 ≤ (W + 4) ^ 2 := Nat.pow_pos (by omega); omega))
          have hsum : 10 * (W + 4) ^ 2 * ruleCost7 Mc + 100 * (W + 4) ^ 2 * ruleCost7 Mc =
              110 * (W + 4) ^ 2 * ruleCost7 Mc := nt_mul_add_coeff 10 100 ((W + 4) ^ 2) _
          rw [← hsum]; exact Nat.add_le_add hb ha
        have htail_b : 50 * (3 * Mc + 3 + W * (4 * (3 * Mc + 3) + 4) + 4 * (3 * Mc + 3) + 5) ≤
            (W + 4) * ruleCost7 Mc := by
          have h1 : W * (12 * Mc + 16) ≤ (W + 4) * (20 * (Mc + 1)) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 15 * Mc + 20 ≤ (W + 4) * (20 * (Mc + 1)) :=
            Nat.le_trans (by omega) (Nat.le_mul_of_pos_left (20 * (Mc + 1)) (by omega))
          have h3 : 50 * (3 * Mc + 3 + W * (4 * (3 * Mc + 3) + 4) + 4 * (3 * Mc + 3) + 5) ≤
              50 * ((W + 4) * (40 * (Mc + 1))) := by
            refine Nat.mul_le_mul_left 50 ?_
            have h40 : (W + 4) * (20 * (Mc + 1)) + (W + 4) * (20 * (Mc + 1)) = (W + 4) * (40 * (Mc + 1)) := by
              rw [← Nat.mul_add, ← Nat.add_mul]
            rw [show 4 * (3 * Mc + 3) + 4 = 12 * Mc + 16 by omega]
            have hadd : 3 * Mc + 3 + W * (12 * Mc + 16) + 4 * (3 * Mc + 3) + 5 =
                W * (12 * Mc + 16) + (15 * Mc + 20) := by omega
            rw [hadd, ← h40]; exact Nat.add_le_add h1 h2
          have h4 : 50 * ((W + 4) * (40 * (Mc + 1))) ≤ (W + 4) * ruleCost7 Mc := by
            rw [Nat.mul_left_comm 50 (W + 4)]
            refine Nat.mul_le_mul_left (W + 4) ?_
            rw [← Nat.mul_assoc 50 40]; dsimp only [ruleCost7]
            exact Nat.mul_le_mul_right (Mc + 1) nt_2000_le_2e12
          exact Nat.le_trans h3 h4
        have heq_b : (W + 1) * (ruleCost (3 * Mc + 3) + ruleCost (3 * Mc + 3) +
            (2 * W + 6) * ruleCost7 (orderBound W (3 * Mc + 3)) +
            50 * (3 * Mc + 3 + W * (4 * (3 * Mc + 3) + 4) + 4 * (3 * Mc + 3) + 5)) ≤
            120 * (W + 4) ^ 3 * ruleCost7 Mc := by
          have h1 : (W + 4) * ruleCost7 Mc ≤ 10 * (W + 4) ^ 2 * ruleCost7 Mc := by
            have hp : W + 4 ≤ 10 * (W + 4) ^ 2 := by
              rw [Nat.pow_two]; exact Nat.le_trans (Nat.le_mul_of_pos_right (W + 4) (by omega))
                (Nat.le_mul_of_pos_left _ (by omega))
            exact Nat.mul_le_mul_right _ hp
          have h2 : 110 * (W + 4) ^ 2 * ruleCost7 Mc + 10 * (W + 4) ^ 2 * ruleCost7 Mc =
              120 * (W + 4) ^ 2 * ruleCost7 Mc := nt_mul_add_coeff 110 10 ((W + 4) ^ 2) _
          have h3 : (W + 1) * (120 * (W + 4) ^ 2 * ruleCost7 Mc) ≤ 120 * (W + 4) ^ 3 * ruleCost7 Mc := by
            have := Nat.mul_le_mul_right (120 * (W + 4) ^ 2 * ruleCost7 Mc) (show W + 1 ≤ W + 4 by omega)
            rw [nt_p_mul_cpow 120 2 (W + 4) (ruleCost7 Mc)] at this; exact this
          exact Nat.le_trans (Nat.mul_le_mul_left (W + 1)
            (by rw [← h2]; exact Nat.add_le_add hveq_b (Nat.le_trans htail_b h1))) h3
        have hlin : 20 * Γb2.bSize + 24 * Γ.bSize + 24 * (eqVec A (constVec W n)).bSize + 50 +
            10 * Γb2.bSize + 8 * (BForm.and Γ (eqVec A (constVec W n))).bSize + 8 * ψ.bSize + 20 ≤
            ruleCost7 Mc := by
          dsimp only [ruleCost7, BForm.bSize]; omega
        have hrem : ruleCost (3 * Mc + 3) + ruleCost7 Mc ≤ 60 * (W + 4) ^ 3 * ruleCost7 Mc :=
          Nat.le_trans (Nat.add_le_add_right hrc3 _) (by
            rw [nt_2x_eq (ruleCost7 Mc)]
            exact Nat.mul_le_mul_right _ (by have : 1 ≤ (W + 4) ^ 3 := Nat.pow_pos (by omega); omega))
        have h180 : 120 * (W + 4) ^ 3 * ruleCost7 Mc + 60 * (W + 4) ^ 3 * ruleCost7 Mc =
            180 * (W + 4) ^ 3 * ruleCost7 Mc := nt_mul_add_coeff 120 60 ((W + 4) ^ 3) _
        exact nt_br2_le heq_b hlin (by rw [← h180]; exact Nat.add_le_add_left hrem _)
      have hcs := fderives_caseSplit hbr1 hbr2
      refine (fderives_curry hcs).mono ?_
      have hlin : 60000 * (Γ1.bSize + (ltVec A (constVec W n)).bSize + ψ.bSize) + 120000 +
          3600 * (Γ.bSize + (ltVec A (constVec W (n + 1))).bSize + ψ.bSize) + 7100 ≤ ruleCost7 Mc := by
        dsimp only [ruleCost7]; omega
      have hW3 : 2 ≤ 20 * (W + 4) ^ 3 := by
        have : 1 ≤ (W + 4) ^ 3 := Nat.pow_pos (by omega); omega
      have h20 : 180 * (W + 4) ^ 3 * ruleCost7 Mc + 20 * (W + 4) ^ 3 * ruleCost7 Mc =
          200 * (W + 4) ^ 3 * ruleCost7 Mc := nt_mul_add_coeff 180 20 ((W + 4) ^ 3) _
      have h2r : 2 * ruleCost7 Mc ≤ 20 * (W + 4) ^ 3 * ruleCost7 Mc := Nat.mul_le_mul_right _ hW3
      have hstep : (n + 1 + 1) * Step = (n + 1) * Step + Step := Nat.succ_mul (n + 1) Step
      change _ ≤ (n + 1 + 1) * Step
      rw [hstep]
      have hre : ∀ a b c d e f g h : Nat,
          a + b + (c + d) + e + f + g + h = a + (c + (d + (b + (e + f + g + h)))) :=
        fun _ _ _ _ _ _ _ _ => by omega
      rw [hre]; refine Nat.add_le_add_left ?_ _
      dsimp only [Step]; rw [← h20]
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left hlin _) (by
        rw [nt_2x_eq (ruleCost7 Mc)]; exact h2r)) _) S₁

/-- Linear-overhead range case split under `Γ`: if `N < 2 ^ W`, `Γ ⊢ ltVec A (constVec W N)`,
and every branch `Γ ∧ eqVec A (constVec W a) ⊢ ψ` (`a < N`) holds in size `S₁`, then `Γ ⊢ ψ`. -/
theorem frege_caseSplit_lt_range {W M S₀ S₁ : Nat} {Γ ψ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hψ : ψ.bSize ≤ M) (hM : 1 ≤ M)
    {N : Nat} (hN : N < 2 ^ W) (hlt : FDerives Γ (ltVec A (constVec W N)) S₀)
    (hbr : ∀ a < N, FDerives (.and Γ (eqVec A (constVec W a))) ψ S₁) :
    FDerives Γ ψ (S₀ + (N + 2) * (S₁ + 200 * (W + 4) ^ 3 * ruleCost7 (orderBound W M))) := by
  let Mc := orderBound W M
  have himp := frege_caseSplit_lt_range_imp hΓ hA hψ hM N hN hbr
  refine (fderives_mp himp hlt).mono ?_
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hltSz : (ltVec A (constVec W N)).bSize ≤ Mc := by
    refine Nat.le_trans (bSize_ltVec_le hA (maxSz_mono (maxSz_constVec W N) hM)) ?_
    dsimp only [Mc, orderBound]
    have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega
  have hlin : 6 * Γ.bSize + 4 * (ltVec A (constVec W N)).bSize + 4 * ψ.bSize + 10 ≤ ruleCost7 Mc := by
    dsimp only [ruleCost7]; omega
  have h1 : ruleCost7 Mc ≤ S₁ + 200 * (W + 4) ^ 3 * ruleCost7 Mc :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))) (Nat.le_add_left _ S₁)
  have hstep : (N + 2) * (S₁ + 200 * (W + 4) ^ 3 * ruleCost7 Mc) =
      (N + 1) * (S₁ + 200 * (W + 4) ^ 3 * ruleCost7 Mc) + (S₁ + 200 * (W + 4) ^ 3 * ruleCost7 Mc) :=
    Nat.succ_mul (N + 1) _
  change (N + 1) * (S₁ + 200 * (W + 4) ^ 3 * ruleCost7 Mc) + S₀ +
      6 * Γ.bSize + 4 * (ltVec A (constVec W N)).bSize + 4 * ψ.bSize + 10 ≤
      S₀ + (N + 2) * (S₁ + 200 * (W + 4) ^ 3 * ruleCost7 Mc)
  rw [hstep]
  have hre : ∀ a b c d e f : Nat, a + b + c + d + e + f = b + (a + (c + d + e + f)) :=
    fun _ _ _ _ _ _ => by omega
  rw [hre]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans hlin h1) _) S₀

/-- Vector-equality range case split under `Γ`. -/
theorem frege_caseSplit_lt_range_vec {W M S₀ S₁ : Nat} {Γ : BForm} {A X Y : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hX : X.maxSz M) (hY : Y.maxSz M) (hM : 1 ≤ M)
    {N : Nat} (hN : N < 2 ^ W) (hlt : FDerives Γ (ltVec A (constVec W N)) S₀)
    (hbr : ∀ a < N, FVecEq (.and Γ (eqVec A (constVec W a))) X Y S₁) :
    FVecEq Γ X Y (S₀ + (N + 2) * (S₁ + 200 * (W + 4) ^ 3 * ruleCost7 (orderBound W (4 * M + 3)))) := fun j =>
  frege_caseSplit_lt_range (M := 4 * M + 3) (by omega) (maxSz_mono hA (by omega))
    (by rw [BForm.bSize_iff]; have := hX j; have := hY j; omega) (by omega) hN hlt
    (fun a ha => hbr a ha j)

/-! ### Section 1c: Exact `NC¹` Constant Division (`divConst` / `remConst`) & Modular Congruence (`FModEq`) -/

/-- Logical right shift of a `W`-bit vector by `s` bit positions (zero-filling high bits). -/
def shiftRightVec {W : Nat} (A : BVec W) (s : Nat) : BVec W :=
  fun j => if h : j.val + s < W then A ⟨j.val + s, h⟩ else .bot

/-- Low `s` bits of a `W`-bit vector (zero-filling bits `≥ s`). -/
def lowBitsVec {W : Nat} (A : BVec W) (s : Nat) : BVec W :=
  fun j => if j.val < s then A j else .bot

/-- Size bound for `shiftRightVec`. -/
theorem maxSz_shiftRightVec {W M : Nat} {A : BVec W} (hA : A.maxSz M) (hM : 1 ≤ M) (s : Nat) :
    (shiftRightVec A s).maxSz M := fun j => by
  dsimp only [shiftRightVec]; split
  · exact hA _
  · dsimp only [BForm.bSize]; omega

/-- Size bound for `lowBitsVec`. -/
theorem maxSz_lowBitsVec {W M : Nat} {A : BVec W} (hA : A.maxSz M) (hM : 1 ≤ M) (s : Nat) :
    (lowBitsVec A s).maxSz M := fun j => by
  dsimp only [lowBitsVec]; split
  · exact hA _
  · dsimp only [BForm.bSize]; omega

/-- `shiftRightVec` shifts `ZeroAbove` down by `s`. -/
theorem zeroAbove_shiftRightVec {W M S : Nat} {Γ : BForm} {A : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hz : ZeroAbove Γ A K S) (s : Nat) :
    ZeroAbove Γ (shiftRightVec A s) (K - s) (S + ruleCost M) := fun j hj => by
  dsimp only [shiftRightVec]; split
  · next h => exact (hz ⟨j.val + s, h⟩ (by change K ≤ j.val + s; omega)).mono (by omega)
  · exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)

/-- `lowBitsVec A s` is identically `.bot` at all bits `≥ s`. -/
theorem zeroAbove_lowBitsVec {W M : Nat} {Γ : BForm} (A : BVec W) (hΓ : Γ.bSize ≤ M) (s : Nat) :
    ZeroAbove Γ (lowBitsVec A s) s (ruleCost M) := fun j hj => by
  dsimp only [lowBitsVec]
  have hnot : ¬ (j.val < s) := by omega
  simp only [hnot, ↓reduceIte]
  exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost, BForm.bSize]; omega)

/-- `constVec W (2 ^ s)` equals `shiftLVec (oneVec W) s` bit-for-bit. -/
theorem constVec_pow2_eq_shiftLVec (W s : Nat) : constVec W (2 ^ s) = shiftLVec (oneVec W) s := by
  funext j
  dsimp only [constVec, shiftLVec, oneVec]
  if hs : s ≤ j.val then
    simp only [hs, ↓reduceDIte]
    have h1 : (2 ^ s).testBit j.val = decide (s = j.val) := Nat.testBit_two_pow
    have h2 : (1 : Nat).testBit (j.val - s) = decide (0 = j.val - s) := by
      simpa [Nat.pow_zero] using (Nat.testBit_two_pow (n := 0) (m := j.val - s))
    have h3 : decide (s = j.val) = decide (0 = j.val - s) := by
      if he : s = j.val then simp [he]
      else simp [he, show ¬ (0 = j.val - s) by omega]
    rw [h1, h2, h3]
  else
    simp only [hs, ↓reduceDIte]
    have h1 : (2 ^ s).testBit j.val = false := by
      rw [Nat.testBit_two_pow]; simp [show ¬ (s = j.val) by omega]
    simp [h1]

/-- Multiplication by `constVec W (2 ^ s)` equals `shiftLVec A s` in Frege. -/
theorem frege_mulVecW_pow2 {W M : Nat} {Γ : BForm} {A : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) (s : Nat) :
    FVecEq Γ (mulVecW A (constVec W (2 ^ s))) (shiftLVec A s) (7 * ringStep W M) := by
  rw [constVec_pow2_eq_shiftLVec W s]
  have hO : (oneVec W).maxSz M := maxSz_mono (maxSz_constVec W 1) hM
  have h1 := frege_mulVecW_comm hΓ hA (maxSz_shiftLVec hO hM s) hM
  have h2 := frege_mulVecW_shiftL hΓ hO hA hM s
  have h3 := frege_shiftLVec_cong hΓ (frege_mulVecW_oneL hΓ hA hM) s
  have hM1 : M ≤ mulSz W M := (le_mulSz W M).1
  have hΓ1 : Γ.bSize ≤ mulSz W M := Nat.le_trans hΓ hM1
  have htr1 := fveceq_trans (M := mulSz W M) hΓ1
    (maxSz_mulVecW_simple hA (maxSz_shiftLVec hO hM s))
    (maxSz_mulVecW_simple (maxSz_shiftLVec hO hM s) hA)
    (maxSz_shiftLVec (maxSz_mulVecW_simple hO hA) (le_mulSz W M).2.2 s) h1 h2
  have htr2 := fveceq_trans (M := mulSz W M) hΓ1
    (maxSz_mulVecW_simple hA (maxSz_shiftLVec hO hM s))
    (maxSz_shiftLVec (maxSz_mulVecW_simple hO hA) (le_mulSz W M).2.2 s)
    (maxSz_mono (maxSz_shiftLVec hA hM s) hM1) htr1 h3
  refine fveceq_mono htr2 ?_
  have hrc : ruleCost (mulSz W M) ≤ ringStep W M := ruleCost_mulSz_le_ringStep W M
  have hrm : ruleCost M ≤ ringStep W M := Nat.le_trans (ruleCost_mono (le_mulSz W M).1) hrc
  exact (fun (a b c : Nat) (hb : b ≤ a) (hc : c ≤ a) => by omega :
    ∀ a b c, b ≤ a → c ≤ a → a + a + b + (2 * a + c) + b ≤ 7 * a)
    (ringStep W M) (ruleCost (mulSz W M)) (ruleCost M) hrc hrm

/-- Exact bit-splitting decomposition in Frege:
`Γ ⊢ addVecW (shiftLVec (shiftRightVec Z s) s) (lowBitsVec Z s) = Z`. -/
theorem frege_shift_add_lowBits {W M : Nat} {Γ : BForm} {Z : BVec W}
    (hΓ : Γ.bSize ≤ M) (hZ : Z.maxSz M) (hM : 1 ≤ M) (s : Nat) :
    FVecEq Γ (addVecW (shiftLVec (shiftRightVec Z s) s) (lowBitsVec Z s)) Z
      ((W + 2) * ruleCost7 (carryBound W M)) := by
  let A := shiftLVec (shiftRightVec Z s) s
  let B := lowBitsVec Z s
  let Mc := carryBound W M
  have hA : A.maxSz M := maxSz_shiftLVec (maxSz_shiftRightVec hZ hM s) hM s
  have hB : B.maxSz M := maxSz_lowBitsVec hZ hM s
  have hM_Mc : M ≤ Mc := by dsimp only [Mc, carryBound]; omega
  have hcbSz : ∀ j ≤ W, (carryBit A B j).bSize ≤ Mc := fun j hj => by
    have h1 := bSize_carryBit_le hA hB j
    have h2 : j * (4 * M + 5) ≤ W * (4 * M + 5) := Nat.mul_le_mul_right _ hj
    dsimp only [Mc, carryBound]; omega
  -- Prove `carryBit A B j ↔ .bot` for all `j ≤ W` (at every bit, one of `A j, B j` is `.bot`).
  have hcar : ∀ j ≤ W, FDerives Γ ((carryBit A B j).iff .bot) ((j + 1) * ruleCost7 Mc) := by
    intro j hj
    induction j with
    | zero =>
        dsimp only [carryBit]
        exact (fderives_iff_refl Γ .bot).mono (by dsimp only [ruleCost7, BForm.bSize]; omega)
    | succ r ih =>
        have hih := ih (by omega)
        have hrW : r < W := by omega
        have hcsz := hcbSz r (by omega)
        dsimp only [carryBit]; simp only [hrW, ↓reduceDIte]
        by_cases hrs : r < s
        · have hAr : A ⟨r, hrW⟩ = .bot := by
            dsimp only [A, shiftLVec]; simp [show ¬ (s ≤ r) by omega]
          rw [hAr]
          let σ : Nat → BForm := fun | 0 => B ⟨r, hrW⟩ | 1 => carryBit A B r | _ => .bot
          let T : BForm := .imp (BForm.iff (.var 1) .bot)
            (BForm.iff (.or (.and .bot (.var 0)) (.and (.or .bot (.var 0)) (.var 1))) .bot)
          have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 2 Mc σ T (by decide) (by decide)
              (fun i hi => by
                match i with
                | 0 => exact Nat.le_trans (hB _) hM_Mc
                | 1 => exact hcsz
                | _ + 2 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
          refine (fderives_apply1 ht hih).mono ?_
          have := Nat.le_trans (hB ⟨r, hrW⟩) hM_Mc
          rw [Nat.succ_mul (r + 1)]
          exact nt_apply1_le (by simp only [substBForm, σ, ruleCost7, BForm.iff, BForm.bSize]; omega)
        · have hBr : B ⟨r, hrW⟩ = .bot := by dsimp only [B, lowBitsVec]; simp [hrs]
          rw [hBr]
          let σ : Nat → BForm := fun | 0 => A ⟨r, hrW⟩ | 1 => carryBit A B r | _ => .bot
          let T : BForm := .imp (BForm.iff (.var 1) .bot)
            (BForm.iff (.or (.and (.var 0) .bot) (.and (.or (.var 0) .bot) (.var 1))) .bot)
          have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
            fproves_of_taut7 2 Mc σ T (by decide) (by decide)
              (fun i hi => by
                match i with
                | 0 => exact Nat.le_trans (hA _) hM_Mc
                | 1 => exact hcsz
                | _ + 2 => omega)
              (varsLt_of_bool T (by decide))
              (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
          refine (fderives_apply1 ht hih).mono ?_
          have := Nat.le_trans (hA ⟨r, hrW⟩) hM_Mc
          rw [Nat.succ_mul (r + 1)]
          exact nt_apply1_le (by simp only [substBForm, σ, ruleCost7, BForm.iff, BForm.bSize]; omega)
  intro j
  have hcj := hcar j.val (Nat.le_of_lt j.isLt)
  have hcsz := hcbSz j.val (Nat.le_of_lt j.isLt)
  change FDerives Γ ((xor3 (A j) (B j) (carryBit A B j.val)).iff (Z j)) ((W + 2) * ruleCost7 Mc)
  by_cases hjs : j.val < s
  · have hAj : A j = .bot := by dsimp only [A, shiftLVec]; simp [show ¬ (s ≤ j.val) by omega]
    have hBj : B j = Z j := by dsimp only [B, lowBitsVec]; simp [hjs]
    rw [hAj, hBj]
    let σ : Nat → BForm := fun | 0 => Z j | 1 => carryBit A B j.val | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff (xor3 .bot (.var 0) (.var 1)) (.var 0))
    have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 2 Mc σ T (by decide) (by decide)
        (fun i hi => by match i with | 0 => exact Nat.le_trans (hZ j) hM_Mc | 1 => exact hcsz | _ + 2 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, xor3, xor2, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
    refine (fderives_apply1 ht hcj).mono ?_
    have := Nat.le_trans (hZ j) hM_Mc
    have hle : (j.val + 1) * ruleCost7 Mc + ruleCost7 Mc ≤ (W + 2) * ruleCost7 Mc := by
      rw [← Nat.succ_mul (j.val + 1)]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans
      (nt_apply1_le (by simp only [substBForm, σ, xor3, xor2, ruleCost7, BForm.iff, BForm.bSize]; omega)) hle
  · have hAj : A j = Z j := by
      dsimp only [A, shiftLVec, shiftRightVec]
      have hsj : s ≤ j.val := by omega
      have hjW := j.isLt
      have hsub : j.val - s + s < W := by omega
      simp only [hsj, hsub, ↓reduceDIte]
      congr 1; exact Fin.ext (by change j.val - s + s = j.val; omega)
    have hBj : B j = .bot := by dsimp only [B, lowBitsVec]; simp [hjs]
    rw [hAj, hBj]
    let σ : Nat → BForm := fun | 0 => Z j | 1 => carryBit A B j.val | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 1) .bot) (BForm.iff (xor3 (.var 0) .bot (.var 1)) (.var 0))
    have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 2 Mc σ T (by decide) (by decide)
        (fun i hi => by match i with | 0 => exact Nat.le_trans (hZ j) hM_Mc | 1 => exact hcsz | _ + 2 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, xor3, xor2, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
    refine (fderives_apply1 ht hcj).mono ?_
    have := Nat.le_trans (hZ j) hM_Mc
    have hle : (j.val + 1) * ruleCost7 Mc + ruleCost7 Mc ≤ (W + 2) * ruleCost7 Mc := by
      rw [← Nat.succ_mul (j.val + 1)]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans
      (nt_apply1_le (by simp only [substBForm, σ, xor3, xor2, ruleCost7, BForm.iff, BForm.bSize]; omega)) hle

/-- If `ZeroAbove Γ X K S` and `K < W`, then `Γ ⊢ ltVec X (constVec W (2 ^ K))`. -/
theorem frege_lt_of_zeroAbove {W M S : Nat} {Γ : BForm} {X : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M) (hKW : K < W)
    (hz : ZeroAbove Γ X K S) :
    FDerives Γ (ltVec X (constVec W (2 ^ K))) ((W + 1) * (S + ruleCost7 (orderBound W M))) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hC : (constVec W (2 ^ K)).maxSz M := maxSz_mono (maxSz_constVec W (2 ^ K)) hM
  have hltSz : ∀ r ≤ W, (ltVecAux X (constVec W (2 ^ K)) r).bSize ≤ Mc := fun r hr => by
    refine Nat.le_trans (bSize_ltVecAux_le hX hC r) ?_
    dsimp only [Mc, orderBound]
    have := Nat.mul_le_mul (show r ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega
  have hbase : FDerives Γ (ltVecAux X (constVec W (2 ^ K)) (K + 1)) (S + ruleCost7 Mc) := by
    dsimp only [ltVecAux]; simp only [hKW, ↓reduceDIte]
    have hbitK : constVec W (2 ^ K) ⟨K, hKW⟩ = .top := by
      dsimp only [constVec]; simp
    rw [hbitK]
    let σ : Nat → BForm := fun | 0 => X ⟨K, hKW⟩ | 1 => ltVecAux X (constVec W (2 ^ K)) K | _ => .bot
    let T : BForm := .imp (BForm.iff (.var 0) .bot)
      (.or (.and (.neg (.var 0)) .top) (.and (BForm.iff (.var 0) .top) (.var 1)))
    have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
      fproves_of_taut7 2 Mc σ T (by decide) (by decide)
        (fun i hi => by
          match i with
          | 0 => exact Nat.le_trans (hX _) hM_Mc
          | 1 => exact hltSz K (by omega)
          | _ + 2 => omega)
        (varsLt_of_bool T (by decide))
        (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
    refine (fderives_apply1 ht (hz ⟨K, hKW⟩ (Nat.le_refl K))).mono ?_
    have := Nat.le_trans (hX ⟨K, hKW⟩) hM_Mc; have := hltSz K (by omega)
    exact nt_apply1_le (by simp only [substBForm, σ, ruleCost7, BForm.iff, BForm.bSize]; omega)
  have aux : ∀ d, K + 1 + d ≤ W →
      FDerives Γ (ltVecAux X (constVec W (2 ^ K)) (K + 1 + d)) ((d + 1) * (S + ruleCost7 Mc)) := by
    intro d hd
    induction d with
    | zero => rw [Nat.add_zero, Nat.zero_add, Nat.one_mul]; exact hbase
    | succ r ih =>
        have hih := ih (by omega)
        let m := K + 1 + r
        have hmW : m < W := by dsimp only [m]; omega
        have hbitm : constVec W (2 ^ K) ⟨m, hmW⟩ = .bot := by
          dsimp only [constVec]; rw [Nat.testBit_two_pow]; simp [show ¬ (K = m) by dsimp only [m]; omega]
        rw [show K + 1 + (r + 1) = m + 1 by dsimp only [m]; omega]
        dsimp only [ltVecAux]; simp only [hmW, ↓reduceDIte, hbitm]
        have hzm := hz ⟨m, hmW⟩ (by dsimp only [m]; omega)
        have hand := fderives_andI hih hzm
        let σ : Nat → BForm := fun | 0 => X ⟨m, hmW⟩ | 1 => ltVecAux X (constVec W (2 ^ K)) m | _ => .bot
        let T : BForm := .imp (.and (.var 1) (BForm.iff (.var 0) .bot))
          (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1)))
        have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 2 Mc σ T (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hX _) hM_Mc
              | 1 => exact hltSz m (by omega)
              | _ + 2 => omega)
            (varsLt_of_bool T (by decide))
            (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
        refine (fderives_apply1 ht hand).mono ?_
        have := Nat.le_trans (hX ⟨m, hmW⟩) hM_Mc; have := hltSz m (by omega)
        have hlin : 20 * Γ.bSize + 24 * (ltVecAux X (constVec W (2 ^ K)) m).bSize +
            24 * ((X ⟨m, hmW⟩).iff .bot).bSize + 50 + 10 ^ 12 * (Mc + 1) +
            12 * (Γ.bSize + (BForm.and (ltVecAux X (constVec W (2 ^ K)) m) ((X ⟨m, hmW⟩).iff .bot)).bSize +
              (BForm.or (.and (.neg (X ⟨m, hmW⟩)) .bot)
                (.and ((X ⟨m, hmW⟩).iff .bot) (ltVecAux X (constVec W (2 ^ K)) m))).bSize) + 25 ≤
            ruleCost7 Mc := by
          simp only [ruleCost7, BForm.iff, BForm.bSize]; omega
        rw [Nat.succ_mul (r + 1)]
        have hre : ∀ a b c d e f g h i : Nat,
            a + b + c + d + e + f + g + h + i = a + (b + (c + d + e + f + g + h + i)) :=
          fun _ _ _ _ _ _ _ _ _ => by omega
        rw [hre]; exact Nat.add_le_add_left (Nat.add_le_add_left hlin S) _
  have hfin := aux (W - (K + 1)) (by omega)
  rw [show K + 1 + (W - (K + 1)) = W by omega] at hfin
  exact hfin.mono (Nat.mul_le_mul_right _ (by omega))

/-- Contradiction helper: if `ZeroAbove Γ B K S`, `ZeroAbove Γ C K S` (`K < W`),
`Γ ⊢ ltVec A B`, and `FVecEq Γ A (addVecW B C) S`, then `Γ ⊢ ltVec A B` and `Γ ⊢ ¬ ltVec A B`. -/
theorem frege_contra_of_lt_eq_add {W M S : Nat} {Γ : BForm} {A B C : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hKW : K < W) (hzB : ZeroAbove Γ B K S) (hzC : ZeroAbove Γ C K S)
    (hlt : FDerives Γ (ltVec A B) S) (heq : FVecEq Γ A (addVecW B C) S) :
    FDerives Γ (ltVec A B) S ∧
    FDerives Γ (.neg (ltVec A B)) ((W + 4) * (2 * S + 4 * ruleCost7 (orderBound W (addSz W M)))) := by
  let M1 := addSz W M
  let Mc := orderBound W M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_Mc : M1 ≤ Mc := (orderBound_bounds W M1).1
  have hnotlt := frege_not_lt_addVecW_left hΓ hB hC hKW hzB hzC
  have hcong := frege_ltVec_cong (M := M1) (Nat.le_trans hΓ hM_M1)
    (maxSz_mono hA hM_M1) (maxSz_addVecW_simple hB hC) (maxSz_mono hB hM_M1) (maxSz_mono hB hM_M1)
    heq (fveceq_refl Γ B (Nat.le_trans hΓ hM_M1) (maxSz_mono hB hM_M1))
  have hsz1 : (ltVec A B).bSize ≤ Mc :=
    Nat.le_trans (bSize_ltVec_le (maxSz_mono hA hM_M1) (maxSz_mono hB hM_M1)) (by
      dsimp only [Mc, orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M1 + 9 ≤ 8 * M1 + 18 by omega); omega)
  have hsz2 : (ltVec (addVecW B C) B).bSize ≤ Mc :=
    Nat.le_trans (bSize_ltVec_le (maxSz_addVecW_simple hB hC) (maxSz_mono hB hM_M1)) (by
      change W * (6 * M1 + 9) + 1 ≤ orderBound W M1
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M1 + 9 ≤ 8 * M1 + 18 by omega)
      dsimp only [orderBound]; omega)
  let σ : Nat → BForm := fun | 0 => ltVec A B | 1 => ltVec (addVecW B C) B | _ => .bot
  let T : BForm := .imp (.and (BForm.iff (.var 0) (.var 1)) (.neg (.var 1))) (.neg (.var 0))
  have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
    fproves_of_taut7 2 Mc σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hsz1 | 1 => exact hsz2 | _ + 2 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
  refine ⟨hlt, (fderives_apply1 ht (fderives_andI hcong hnotlt)).mono ?_⟩
  have hrc1 : ruleCost M1 ≤ ruleCost7 Mc :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega) (ruleCost7_mono hM1_Mc)
  have hlin : 20 * Γ.bSize + 24 * ((ltVec A B).iff (ltVec (addVecW B C) B)).bSize +
      24 * (BForm.neg (ltVec (addVecW B C) B)).bSize + 50 + 10 ^ 12 * (Mc + 1) +
      12 * (Γ.bSize + (BForm.and ((ltVec A B).iff (ltVec (addVecW B C) B))
        (.neg (ltVec (addVecW B C) B))).bSize + (BForm.neg (ltVec A B)).bSize) + 25 ≤ ruleCost7 Mc := by
    have hΓc : Γ.bSize ≤ Mc := Nat.le_trans hΓ (Nat.le_trans hM_M1 hM1_Mc)
    simp only [ruleCost7, BForm.iff, BForm.bSize]; omega
  have h1 : (W + 1) * (S + ruleCost M1 + ruleCost7 Mc) ≤ (W + 1) * (S + 2 * ruleCost7 Mc) :=
    Nat.mul_le_mul_left _ (by
      have := Nat.add_le_add_left (Nat.add_le_add_right hrc1 (ruleCost7 Mc)) S
      rw [← Nat.add_assoc S, nt_2x_eq] at this; exact this)
  have h2 : S + S + (W + 4) * ruleCost7 Mc ≤ (W + 4) * (S + ruleCost7 Mc) := by
    rw [Nat.mul_add (W + 4) S]
    exact Nat.add_le_add_right (by rw [nt_2x_eq S]; exact Nat.mul_le_mul_right S (by omega)) _
  have h3 : (W + 1) * (S + 2 * ruleCost7 Mc) + (W + 4) * (S + ruleCost7 Mc) + ruleCost7 Mc ≤
      (W + 4) * (2 * S + 4 * ruleCost7 Mc) := by
    have ha : (W + 1) * (S + 2 * ruleCost7 Mc) ≤ (W + 4) * (S + 2 * ruleCost7 Mc) :=
      Nat.mul_le_mul_right _ (by omega)
    have hb : ruleCost7 Mc ≤ (W + 4) * ruleCost7 Mc := Nat.le_mul_of_pos_left _ (by omega)
    have hsum : (W + 4) * (S + 2 * ruleCost7 Mc) + (W + 4) * (S + ruleCost7 Mc) + (W + 4) * ruleCost7 Mc =
        (W + 4) * (2 * S + 4 * ruleCost7 Mc) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; exact congrArg ((W + 4) * ·) (nt_contra_inner S (ruleCost7 Mc))
    rw [← hsum]; exact Nat.add_le_add (Nat.add_le_add ha (Nat.le_refl _)) hb
  exact nt_contra_le h1 h2 hlin h3

/-- Precomputed reciprocal multiplier `⌈2 ^ (2 * K + 1) / P⌉` for exact `NC¹` constant division. -/
def divConstMul (K P : Nat) : Nat := (2 ^ (2 * K + 1) + P - 1) / P

/-- Exact remainder bound for `divConstMul`: `C * P = 2 ^ (2 * K + 1) + δ` with `0 ≤ δ < P`. -/
theorem divConstMul_spec {K P : Nat} (hP : 1 ≤ P) :
    2 ^ (2 * K + 1) ≤ divConstMul K P * P ∧
    divConstMul K P * P < 2 ^ (2 * K + 1) + P ∧
    divConstMul K P ≤ 2 ^ (2 * K + 1) := by
  dsimp only [divConstMul]
  have hdm := Nat.div_add_mod (2 ^ (2 * K + 1) + P - 1) P
  have hml := Nat.mod_lt (2 ^ (2 * K + 1) + P - 1) (by omega : 0 < P)
  have h1 : P * ((2 ^ (2 * K + 1) + P - 1) / P) = (2 ^ (2 * K + 1) + P - 1) / P * P := Nat.mul_comm ..
  have hpos : 1 ≤ 2 ^ (2 * K + 1) := Nat.two_pow_pos _
  have h3 : (2 ^ (2 * K + 1) + P - 1) / P ≤ 2 ^ (2 * K + 1) := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hmul : 2 ^ (2 * K + 1) ≤ P * 2 ^ (2 * K + 1) := Nat.le_mul_of_pos_left _ hP
    omega
  exact ⟨by omega, by omega, h3⟩

/-- Exact `NC¹` division by constant `P` (`1 ≤ P < 2 ^ K`) for `K`-bit vectors `D`. -/
def divConst (W K P : Nat) (D : BVec W) : BVec W :=
  shiftRightVec (mulVecW D (constVec W (divConstMul K P))) (2 * K + 1)

/-- Exact `NC¹` remainder modulo constant `P` (`1 ≤ P < 2 ^ K`) for `K`-bit vectors `D`. -/
def remConst (W K P : Nat) (D : BVec W) : BVec W :=
  subVecW D (mulVecW (divConst W K P D) (constVec W P))

/-- Size bound for `divConst`. -/
theorem maxSz_divConst {W M : Nat} {D : BVec W} (hD : D.maxSz M) (hM : 1 ≤ M) (K P : Nat) :
    (divConst W K P D).maxSz (mulSz W M) :=
  maxSz_shiftRightVec (maxSz_mulVecW_simple hD (maxSz_mono (maxSz_constVec W _) hM)) (le_mulSz W M).2.2 _

/-- Size bound for `remConst`. -/
theorem maxSz_remConst {W M : Nat} {D : BVec W} (hD : D.maxSz M) (hM : 1 ≤ M) (K P : Nat) :
    (remConst W K P D).maxSz (addSz W (mulSz W (mulSz W M))) :=
  maxSz_mono (maxSz_subVecW (maxSz_mono hD (Nat.le_trans (le_mulSz W M).1 (le_mulSz W _).1))
    (maxSz_mulVecW_simple (maxSz_divConst hD hM K P) (maxSz_mono (maxSz_constVec W P) (le_mulSz W M).2.2)))
    (by
      let X := mulSz W (mulSz W M)
      change W * (8 * X + 14) + 8 * X + 18 ≤ 16 * (W + 2) * (X + 2)
      have h1 : W * (8 * X + 14) ≤ W * (16 * (X + 2)) := Nat.mul_le_mul_left W (by omega)
      have h2 : 8 * X + 18 ≤ 2 * (16 * (X + 2)) := by omega
      have h3 : (W + 2) * (16 * (X + 2)) = 16 * (W + 2) * (X + 2) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (W + 2) 16]
      rw [← h3, Nat.add_mul W 2]; omega)

/-- Double-negation elimination under context `Γ`. -/
theorem fderives_dne {Γ φ : BForm} {S : Nat} (h : FDerives Γ (.neg (.neg φ)) S) :
    FDerives Γ φ (S + 20 * Γ.bSize + 20 * φ.bSize + 40) :=
  (fderives_mp (fderives_weaken Γ (fproves_ax (.axDNE φ))) h).mono
    (by dsimp only [FregeAxiom.formula, BForm.bSize]; omega)

/-- Helper: `vecStep W X ≤ ringStep W M` whenever `X ≤ addSz W M`. -/
theorem vecStep_le_ringStep {W M X : Nat} (hX : X ≤ addSz W M) :
    vecStep W X ≤ ringStep W M := by
  let B0 := sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M)))))
  have hM_B0 : M ≤ B0 := Nat.le_trans (le_addSz W M).1 (Nat.le_trans (le_mulSz W _).1
    (Nat.le_trans (le_sumBound W W _) (Nat.le_trans (le_addSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (le_sumBound W W _)))))
  have hX0 : X ≤ addSz W (addSz W B0) := Nat.le_trans hX (Nat.le_trans (addSz_mono hM_B0) (le_addSz W _).1)
  exact Nat.le_trans (Nat.le_trans (vecStep_mono hX0) (Nat.le_add_left _ _))
    (Nat.le_mul_of_pos_left _ (by have : 1 ≤ (W + 16) ^ 8 := Nat.pow_pos (by omega); omega))

/-- Helper: `ruleCost7 (orderBound W X) ≤ ringStep W M` whenever `X ≤ addSz W M`. -/
theorem ruleCost7_orderBound_le_ringStep {W M X : Nat} (hX : X ≤ addSz W M) :
    ruleCost7 (orderBound W X) ≤ ringStep W M := by
  have h1 : ruleCost7 (orderBound W X) ≤ vecStep W X :=
    Nat.le_trans (ruleCost7_mono (Nat.le_trans (orderBound_bounds W X).2.2
      (addSz_le_12_csaCarryBound W X))) (Nat.le_mul_of_pos_left _ (by omega))
  exact Nat.le_trans h1 (vecStep_le_ringStep hX)

/-- Helper: `ruleCost (addSz W (addSz W M)) ≤ ringStep W M`. -/
theorem ruleCost_addSz2_le_ringStep (W M : Nat) :
    ruleCost (addSz W (addSz W M)) ≤ ringStep W M := by
  let B0 := sumBound W W (mulSz W (addSz W (sumBound W W (mulSz W (addSz W M)))))
  have h1 : addSz W (addSz W M) ≤ 12 * csaCarryBound W (addSz W (addSz W B0)) :=
    Nat.le_trans (addSz_mono (addSz_mono (Nat.le_trans (le_addSz W M).1
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_sumBound W W _)
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1
          (Nat.le_trans (le_sumBound W W _) (le_addSz W _).1))))))))
      (addSz_le_12_csaCarryBound W _)
  have h2 : ruleCost (addSz W (addSz W M)) ≤ vecStep W (addSz W (addSz W B0)) :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (Nat.le_trans (ruleCost7_mono h1) (Nat.le_mul_of_pos_left _ (by omega)))
  exact Nat.le_trans (Nat.le_trans h2 (Nat.le_add_left _ _))
    (Nat.le_mul_of_pos_left _ (by have : 1 ≤ (W + 16) ^ 8 := Nat.pow_pos (by omega); omega))

private theorem frege_lt_decomp_not_lt_one {W M S₁ R U : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M) (hW : 1 ≤ W)
    (hlt : FDerives Γ (ltVec A B) S₁)
    (hR : R = ringStep W (addSz W (addSz W M))) (hRU : R ≤ U) (hS1U : S₁ ≤ U) :
    FDerives Γ (.neg (ltVec (subVecW B A) (constVec W 1))) (30 * (W + 16) ^ 3 * U) := by
  let D := subVecW B A
  let M1 := addSz W M
  let M2 := addSz W M1
  let P := W + 16
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_a2 : M2 ≤ addSz W M2 := (le_addSz W M2).1
  have h1_P : 1 ≤ P := by dsimp only [P]; omega
  have hD_M1 : D.maxSz M1 := maxSz_mono (maxSz_subVecW hB hA) (by
    change W * (8 * M + 14) + 8 * M + 18 ≤ 16 * (W + 2) * (M + 2)
    have h1 : W * (8 * M + 14) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have h2 : (W + 2) * (16 * (M + 2)) = 16 * (W + 2) * (M + 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (W + 2) 16]
    rw [← h2, Nat.add_mul W 2]; omega)
  have hC1 : (constVec W 1).maxSz M1 := maxSz_mono (maxSz_constVec W 1) (Nat.le_trans hM hM_M1)
  have hrc7_le : ∀ X, X ≤ addSz W M2 → ruleCost7 (orderBound W X) ≤ U := fun X hX =>
    Nat.le_trans (hR ▸ ruleCost7_orderBound_le_ringStep (M := M2) hX) hRU
  have hv_le : ∀ X, X ≤ addSz W M2 → vecStep W X ≤ U := fun X hX =>
    Nat.le_trans (hR ▸ vecStep_le_ringStep (M := M2) hX) hRU
  have hrc_le : ∀ X, X ≤ addSz W M2 → ruleCost X ≤ U := fun X hX =>
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (Nat.le_trans (ruleCost7_mono (orderBound_bounds W X).1) (hrc7_le X hX))
  let Γ' := BForm.and Γ (ltVec D (constVec W 1))
  have hltD1_sz : (ltVec D (constVec W 1)).bSize ≤ orderBound W M1 :=
    Nat.le_trans (bSize_ltVec_le hD_M1 hC1) (by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M1 + 9 ≤ 8 * M1 + 18 by omega); omega)
  have hΓ'M2 : Γ'.bSize ≤ M2 := by
    dsimp only [Γ', M2, BForm.bSize]
    have h1 := m_add_orderBound_le_addSz W M1
    have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
    omega
  have hD1' : FDerives Γ' (ltVec D (constVec W 1)) (ruleCost M2) :=
    (fderives_andER (fderives_id Γ')).mono (by dsimp only [Γ', ruleCost, BForm.bSize] at hΓ'M2 ⊢; omega)
  have hD0' := frege_lt_one_eq_zero (M := M2) hΓ'M2 (maxSz_mono hD_M1 hM1_M2) (Nat.le_trans hM hM_M2) hW hD1'
  have hBA_add := (frege_subVecW_add (M := M2) hΓ'M2 (maxSz_mono hA hM_M2) (maxSz_mono hB hM_M2)).2
  have hA0 := frege_addVecW_cong_step (M := M2) hΓ'M2 (maxSz_mono hA hM_M2) (maxSz_mono hA hM_M2)
    (maxSz_mono hD_M1 hM1_M2) (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hM hM_M2))
    (fveceq_refl Γ' A hΓ'M2 (maxSz_mono hA hM_M2)) hD0'
  have hAZ := frege_addVecW_zeroR_step hΓ'M2 (maxSz_mono hA hM_M2) (Nat.le_trans hM hM_M2)
  have hEqAB : FVecEq Γ' A B (8 * P ^ 2 * U) := by
    have hAZ_m := maxSz_addVecW_simple (maxSz_mono hA hM_M2)
      (maxSz_mono (maxSz_zeroVec W) (Nat.le_trans hM hM_M2))
    have hAD_m := maxSz_addVecW_simple (maxSz_mono hA hM_M2) (maxSz_mono hD_M1 hM1_M2)
    have hA_a2 := maxSz_mono hA (Nat.le_trans hM_M2 hM2_a2)
    have ht1 := fveceq_trans (M := addSz W M2) (Nat.le_trans hΓ'M2 hM2_a2) hA_a2 hAZ_m hAD_m
      (fveceq_symm (Nat.le_trans hΓ'M2 hM2_a2) hAZ_m hA_a2 hAZ)
      (fveceq_symm (Nat.le_trans hΓ'M2 hM2_a2) hAD_m hAZ_m hA0)
    have ht2 := fveceq_trans (M := addSz W M2) (Nat.le_trans hΓ'M2 hM2_a2)
      hA_a2 hAD_m (maxSz_mono hB (Nat.le_trans hM_M2 hM2_a2)) ht1 hBA_add
    refine fveceq_mono ht2 ?_
    have hr2 := hrc_le M2 hM2_a2
    have hv2 := hv_le M2 hM2_a2
    have hr7_2 := hrc7_le M2 hM2_a2
    have hr_a2 := hrc_le _ (Nat.le_refl _)
    have hrc7_a2 := hrc7_le _ (Nat.le_refl _)
    have hD0_b : ruleCost M2 + (W + 2) * ruleCost7 (orderBound W M2) ≤ 2 * P * U := by
      have h1 : (W + 2) * ruleCost7 (orderBound W M2) ≤ P * U :=
        Nat.mul_le_mul (show W + 2 ≤ P by dsimp only [P]; omega) hr7_2
      exact Nat.le_trans (Nat.add_le_add (Nat.le_trans hr2 (Nat.le_mul_of_pos_left U h1_P)) h1)
        (by rw [nt_2x_eq (P * U), ← Nat.mul_assoc]; exact Nat.le_refl _)
    have hA0_b : (W + 12) * (ruleCost M2 + (ruleCost M2 + (W + 2) * ruleCost7 (orderBound W M2))) +
        vecStep W M2 ≤ 4 * P ^ 2 * U := by
      have h1 : ruleCost M2 + (ruleCost M2 + (W + 2) * ruleCost7 (orderBound W M2)) ≤ 3 * P * U :=
        Nat.le_trans (Nat.add_le_add (Nat.le_trans hr2 (Nat.le_mul_of_pos_left U h1_P)) hD0_b)
          (by rw [nt_one_add_coeff 2 P U]; exact Nat.le_refl _)
      have h2 : (W + 12) * (3 * P * U) ≤ 3 * P ^ 2 * U :=
        Nat.le_trans (Nat.mul_le_mul_right _ (show W + 12 ≤ P by dsimp only [P]; omega))
          (by rw [nt_p_mul_c 3 P U]; exact Nat.le_refl _)
      exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ h1) h2)
          (Nat.le_trans hv2 (nt_unit_le_pow h1_P)))
        (by rw [nt_add_one_coeff 3 (P ^ 2) U]; exact Nat.le_refl _)
    have hBA_b : (W + 2) * ruleCost7 (orderBound W (addSz W M2)) ≤ P ^ 2 * U :=
      Nat.le_trans (Nat.mul_le_mul (show W + 2 ≤ P by dsimp only [P]; omega) hrc7_a2)
        (by rw [Nat.pow_two, Nat.mul_assoc]; exact Nat.mul_le_mul_left P (Nat.le_mul_of_pos_left U h1_P))
    have h5 : 5 ≤ 3 * P ^ 2 := by
      have : 16 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by dsimp only [P]; omega) 2; omega
    exact nt_lt_hsum h5 hv2 hr_a2 hA0_b hr_a2 hr_a2 hBA_b hr_a2
  have hlt' : FDerives Γ' (ltVec A B) (3 * U) := by
    have hl : FDerives Γ' Γ (ruleCost M2) :=
      (fderives_andEL (fderives_id Γ')).mono (by dsimp only [Γ', ruleCost, BForm.bSize] at hΓ'M2 ⊢; omega)
    refine (fderives_syl hl hlt).mono ?_
    have hltSz : (ltVec A B).bSize ≤ orderBound W M :=
      Nat.le_trans (bSize_ltVec_le hA hB) (by
        dsimp only [orderBound]
        have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega)
    have hlin : 10 * Γ'.bSize + 8 * Γ.bSize + 8 * (ltVec A B).bSize + 20 ≤ U := by
      have h1 : 10 * Γ'.bSize + 8 * Γ.bSize + 8 * (ltVec A B).bSize + 20 ≤ ruleCost M2 := by
        have h2 : (ltVec A B).bSize ≤ M1 := Nat.le_trans hltSz (orderBound_bounds W M).2.2
        dsimp only [ruleCost]; omega
      exact Nat.le_trans h1 (hrc_le M2 hM2_a2)
    have hr2 := hrc_le M2 hM2_a2
    have hre : ∀ a b c d e f : Nat, a ≤ U → b ≤ U → c + d + e + f ≤ U → a + b + c + d + e + f ≤ 3 * U :=
      fun _ _ _ _ _ _ _ _ _ => by omega
    exact hre _ _ _ _ _ _ hr2 hS1U hlin
  have hcong := frege_ltVec_cong (M := M2) hΓ'M2 (maxSz_mono hA hM_M2) (maxSz_mono hA hM_M2)
    (maxSz_mono hA hM_M2) (maxSz_mono hB hM_M2) (fveceq_refl Γ' A hΓ'M2 (maxSz_mono hA hM_M2)) hEqAB
  have hAA := fderives_iff_mpr hcong hlt'
  have hnotAA := frege_ltVec_irrefl (M := M2) hΓ'M2 (maxSz_mono hA hM_M2)
  have hltAA_sz : (ltVec A A).bSize ≤ orderBound W M2 :=
    Nat.le_trans (bSize_ltVec_le (maxSz_mono hA hM_M2) (maxSz_mono hA hM_M2)) (by
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M2 + 9 ≤ 8 * M2 + 18 by omega); omega)
  have hni := fderives_neg_intro (M := orderBound W M2)
    (Nat.le_trans hΓ (Nat.le_trans hM_M2 (orderBound_bounds W M2).1))
    (Nat.le_trans hltD1_sz (orderBound_mono hM1_M2)) hltAA_sz hAA hnotAA
  refine hni.mono ?_
  have hr2 := hrc_le M2 hM2_a2
  have hr7_2 := hrc7_le M2 hM2_a2
  have hrc_o2 : ruleCost (orderBound W M2) ≤ U :=
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega) hr7_2
  have hlin40 : 40 * (Γ'.bSize + (ltVec A A).bSize + (ltVec A B).bSize) + 80 ≤ U := by
    have hltAB_o2 : (ltVec A B).bSize ≤ orderBound W M2 :=
      Nat.le_trans (bSize_ltVec_le hA hB) (Nat.le_trans (by
        dsimp only [orderBound]
        have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega); omega)
        (orderBound_mono hM_M2))
    have hΓ'o2 : Γ'.bSize ≤ orderBound W M2 := Nat.le_trans hΓ'M2 (orderBound_bounds W M2).1
    exact Nat.le_trans (by dsimp only [ruleCost]; omega : _ ≤ ruleCost (orderBound W M2)) hrc_o2
  have hU2 : U ≤ P ^ 2 * U := nt_unit_le_pow h1_P
  have hU3 : U ≤ P ^ 3 * U := nt_unit_le_pow h1_P
  have h1 : (W + 1) * (ruleCost M2 + 8 * P ^ 2 * U + ruleCost7 (orderBound W M2)) ≤ 10 * P ^ 3 * U := by
    have ha : ruleCost M2 + 8 * P ^ 2 * U + ruleCost7 (orderBound W M2) ≤ 10 * P ^ 2 * U :=
      Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.le_trans hr2 hU2) (Nat.le_refl _))
          (Nat.le_trans hr7_2 hU2))
        (by rw [nt_one_add_coeff 8 (P ^ 2) U, nt_add_one_coeff 9 (P ^ 2) U]; exact Nat.le_refl _)
    exact Nat.le_trans (Nat.mul_le_mul (show W + 1 ≤ P by dsimp only [P]; omega) ha)
      (by rw [nt_p_mul_cpow 10 2 P U]; exact Nat.le_refl _)
  have hnotAA_b : (W + 1) * ruleCost7 (orderBound W M2) ≤ P ^ 3 * U :=
    Nat.le_trans (Nat.mul_le_mul (show W + 1 ≤ P by dsimp only [P]; omega) hr7_2)
      (Nat.mul_le_mul_right U (by
        have := poly_pow_le (W := W) (show 1 ≤ 3 by omega); simp only [Nat.pow_one] at this; exact this))
  exact nt_iff_mpr_ni_le h1 (nt_c_le_cpow h1_P) (Nat.le_trans hlin40 hU3) hnotAA_b (Nat.le_trans hrc_o2 hU3) (by
    rw [nt_mul_add_coeff 10 3 (P ^ 3) U, nt_add_one_coeff 13 (P ^ 3) U,
        nt_add_one_coeff 14 (P ^ 3) U, nt_add_one_coeff 15 (P ^ 3) U]
    exact nt_coeff_le (by omega))

/-- Exact strict-inequality witness decomposition in Frege: if `Γ ⊢ ltVec A B` and
`ZeroAbove Γ B K S₀` (`1 ≤ W`), then for `E := subVecW (subVecW B A) (constVec W 1)` we have
`ZeroAbove Γ E K` and `FVecEq Γ B (addVecW A (addVecW (constVec W 1) E))`. -/
theorem frege_lt_decomp {W M S₀ S₁ : Nat} {Γ : BForm} {A B : BVec W} {K : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M) (hW : 1 ≤ W)
    (hzB : ZeroAbove Γ B K S₀) (hlt : FDerives Γ (ltVec A B) S₁) :
    let E := subVecW (subVecW B A) (constVec W 1)
    let M1 := addSz W M
    let U := S₀ + S₁ + ringStep W (addSz W M1)
    ZeroAbove Γ E K (100 * (W + 16) ^ 3 * U) ∧
    FVecEq Γ B (addVecW A (addVecW (constVec W 1) E)) (100 * (W + 16) ^ 3 * U) := by
  intro E M1 U
  let D := subVecW B A
  let M2 := addSz W M1
  let R := ringStep W M2
  let P := W + 16
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have h1_P : 1 ≤ P := by dsimp only [P]; omega
  have hRU : R ≤ U := Nat.le_add_left R _
  have hS0U : S₀ ≤ U := Nat.le_trans (Nat.le_add_right S₀ S₁) (Nat.le_add_right _ R)
  have hS1U : S₁ ≤ U := Nat.le_trans (Nat.le_add_left S₁ S₀) (Nat.le_add_right _ R)
  have hD_M1 : D.maxSz M1 := maxSz_mono (maxSz_subVecW hB hA) (by
    change W * (8 * M + 14) + 8 * M + 18 ≤ 16 * (W + 2) * (M + 2)
    have h1 : W * (8 * M + 14) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have h2 : (W + 2) * (16 * (M + 2)) = 16 * (W + 2) * (M + 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (W + 2) 16]
    rw [← h2, Nat.add_mul W 2]; omega)
  have hC1 : (constVec W 1).maxSz M1 := maxSz_mono (maxSz_constVec W 1) (Nat.le_trans hM hM_M1)
  have hE_M2 : E.maxSz M2 := maxSz_mono (maxSz_subVecW hD_M1 hC1) (by
    change W * (8 * M1 + 14) + 8 * M1 + 18 ≤ 16 * (W + 2) * (M1 + 2)
    have h1 : W * (8 * M1 + 14) ≤ W * (16 * (M1 + 2)) := Nat.mul_le_mul_left W (by omega)
    have h2 : (W + 2) * (16 * (M1 + 2)) = 16 * (W + 2) * (M1 + 2) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (W + 2) 16]
    rw [← h2, Nat.add_mul W 2]; omega)
  have hM2_a2 : M2 ≤ addSz W M2 := (le_addSz W M2).1
  have hrc7_le : ∀ X, X ≤ addSz W M2 → ruleCost7 (orderBound W X) ≤ U := fun X hX =>
    Nat.le_trans (ruleCost7_orderBound_le_ringStep (M := M2) hX) hRU
  have hv_le : ∀ X, X ≤ addSz W M2 → vecStep W X ≤ U := fun X hX =>
    Nat.le_trans (vecStep_le_ringStep (M := M2) hX) hRU
  have hrc_le : ∀ X, X ≤ addSz W M2 → ruleCost X ≤ U := fun X hX =>
    Nat.le_trans (by dsimp only [ruleCost, ruleCost7]; omega)
      (Nat.le_trans (ruleCost7_mono (orderBound_bounds W X).1) (hrc7_le X hX))
  have hnotBA : FDerives Γ (.neg (ltVec B A)) (5 * P * U) := by
    refine (frege_ltVec_asymm hΓ hA hB hlt).mono ?_
    have hr := hrc7_le M1 (Nat.le_trans hM1_M2 hM2_a2)
    have h1 : (3 * W + 7) * ruleCost7 (orderBound W M1) ≤ 4 * P * U :=
      Nat.mul_le_mul (show 3 * W + 7 ≤ 4 * P by dsimp only [P]; omega) hr
    have h2 : S₁ ≤ P * U := Nat.le_trans hS1U (Nat.le_mul_of_pos_left U h1_P)
    exact Nat.le_trans (Nat.add_le_add h2 h1) (by rw [nt_one_add_coeff 4 P U]; exact Nat.le_refl _)
  have hzD : ZeroAbove Γ D K (20 * P * U) := by
    refine zeroAbove_mono (frege_zeroAbove_of_le hΓ hA hB hzB hnotBA).2 (Nat.le_refl K) ?_
    have hr := hrc7_le M (Nat.le_trans hM_M2 hM2_a2)
    have h1 : S₀ + ruleCost7 (orderBound W M) ≤ 2 * U :=
      Nat.le_trans (Nat.add_le_add hS0U hr) (Nat.le_of_eq (nt_2x_eq U))
    have h2 : (3 * W + 5) * (S₀ + ruleCost7 (orderBound W M)) ≤ 8 * P * U :=
      Nat.le_trans (Nat.mul_le_mul (show 3 * W + 5 ≤ 4 * P by dsimp only [P]; omega) h1)
        (by rw [← Nat.mul_assoc, Nat.mul_right_comm 4 P 2]; exact Nat.le_refl _)
    have h3 : 2 * (5 * P * U) = 10 * P * U := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_eq h3) h2)
      (by rw [nt_mul_add_coeff 10 8 P U]; exact nt_coeff_le (by omega))
  have hnotD1 : FDerives Γ (.neg (ltVec D (constVec W 1))) (30 * P ^ 3 * U) :=
    frege_lt_decomp_not_lt_one hΓ hA hB hM hW hlt rfl hRU hS1U
  have hzE_raw := (frege_zeroAbove_of_le (M := M1) (Nat.le_trans hΓ hM_M1) hC1 hD_M1 hzD hnotD1).2
  have hD_eq := (frege_subVecW_add (M := M1) (Nat.le_trans hΓ hM_M1) hC1 hD_M1).2
  have hB_eq := (frege_subVecW_add hΓ hA hB).2
  let M3 := addSz W M2
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hcong := frege_addVecW_cong_step (M := M3) (Nat.le_trans hΓ (Nat.le_trans hM_M2 hM2_M3))
    (maxSz_mono hA (Nat.le_trans hM_M2 hM2_M3)) (maxSz_mono hA (Nat.le_trans hM_M2 hM2_M3))
    (maxSz_addVecW_simple (maxSz_mono hC1 hM1_M2) hE_M2) (maxSz_mono hD_M1 (Nat.le_trans hM1_M2 hM2_M3))
    (fveceq_refl Γ A (Nat.le_trans hΓ (Nat.le_trans hM_M2 hM2_M3)) (maxSz_mono hA (Nat.le_trans hM_M2 hM2_M3))) hD_eq
  have hM3_a3 : M3 ≤ addSz W M3 := (le_addSz W M3).1
  have hΓ_a3 : Γ.bSize ≤ addSz W M3 := Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_M3 hM3_a3))
  have hB_a3 := maxSz_mono hB (Nat.le_trans hM_M2 (Nat.le_trans hM2_M3 hM3_a3))
  have hAD_a3 := maxSz_addVecW_simple (maxSz_mono hA (Nat.le_trans hM_M2 hM2_M3))
    (maxSz_mono hD_M1 (Nat.le_trans hM1_M2 hM2_M3))
  have hAE_a3 := maxSz_addVecW_simple (maxSz_mono hA (Nat.le_trans hM_M2 hM2_M3))
    (maxSz_addVecW_simple (maxSz_mono hC1 hM1_M2) hE_M2)
  have hBeq_fin := fveceq_trans (M := addSz W M3) hΓ_a3 hB_a3 hAD_a3 hAE_a3
    (fveceq_symm hΓ_a3 hAD_a3 hB_a3 hB_eq) (fveceq_symm hΓ_a3 hAE_a3 hAD_a3 hcong)
  have hr1 := hrc7_le M1 (Nat.le_trans hM1_M2 hM2_a2)
  have hr2 := hrc7_le M2 hM2_a2
  have hv3 := hv_le M3 (Nat.le_refl M3)
  have hrc3 := hrc_le M3 (Nat.le_refl M3)
  have hr_a3 : ruleCost (addSz W M3) ≤ U := Nat.le_trans (ruleCost_addSz2_le_ringStep W M2) hRU
  refine ⟨zeroAbove_mono hzE_raw (Nat.le_refl K) ?_, fveceq_mono hBeq_fin ?_⟩
  · have h1 : 20 * P * U + ruleCost7 (orderBound W M1) ≤ 21 * P * U :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hr1 (Nat.le_mul_of_pos_left U h1_P)) _)
        (by rw [nt_add_one_coeff 20 P U]; exact Nat.le_refl _)
    have h2 : (3 * W + 5) * (20 * P * U + ruleCost7 (orderBound W M1)) ≤ 40 * P ^ 3 * U := by
      have ha : (3 * W + 5) * (21 * P * U) ≤ 84 * P ^ 2 * U := by
        have h84 : 4 * P * (21 * P * U) = 84 * P ^ 2 * U := by
          rw [Nat.pow_two]; calc 4 * P * (21 * P * U) = 4 * P * (21 * P) * U := (Nat.mul_assoc ..).symm
            _ = 4 * (P * (21 * P)) * U := by rw [Nat.mul_assoc 4]
            _ = 4 * (21 * (P * P)) * U := by rw [Nat.mul_left_comm P 21 P]
            _ = 84 * (P * P) * U := by rw [← Nat.mul_assoc 4 21]
        exact Nat.le_trans (Nat.mul_le_mul (show 3 * W + 5 ≤ 4 * P by dsimp only [P]; omega) (Nat.le_refl _))
          (Nat.le_of_eq h84)
      have hb : 84 * P ^ 2 * U ≤ 40 * P ^ 3 * U := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ P 2, ← Nat.mul_assoc 40 (P ^ 2) P,
            Nat.mul_right_comm 40 (P ^ 2) P]
        exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right (P ^ 2) (by dsimp only [P]; omega))
      exact Nat.le_trans (Nat.mul_le_mul_left _ h1) (Nat.le_trans ha hb)
    have h3 : 2 * (30 * P ^ 3 * U) = 60 * P ^ 3 * U := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_eq h3) h2)
      (by rw [nt_mul_add_coeff 60 40 (P ^ 3) U]; exact Nat.le_refl _)
  · have hB_b : (W + 2) * ruleCost7 (orderBound W M1) ≤ P * U :=
      Nat.mul_le_mul (show W + 2 ≤ P by dsimp only [P]; omega) hr1
    have hD_b : (W + 2) * ruleCost7 (orderBound W M2) ≤ P * U :=
      Nat.mul_le_mul (show W + 2 ≤ P by dsimp only [P]; omega) hr2
    have hcg_b : (W + 12) * (ruleCost M3 + (W + 2) * ruleCost7 (orderBound W M2)) + vecStep W M3 ≤ 3 * P ^ 2 * U := by
      have ha : ruleCost M3 + (W + 2) * ruleCost7 (orderBound W M2) ≤ 2 * P * U :=
        Nat.le_trans (Nat.add_le_add (Nat.le_trans hrc3 (Nat.le_mul_of_pos_left U h1_P)) hD_b)
          (by rw [nt_2x_eq (P * U), ← Nat.mul_assoc]; exact Nat.le_refl _)
      have hb : (W + 12) * (2 * P * U) ≤ 2 * P ^ 2 * U :=
        Nat.le_trans (Nat.mul_le_mul_right _ (show W + 12 ≤ P by dsimp only [P]; omega))
          (by rw [nt_p_mul_c 2 P U]; exact Nat.le_refl _)
      exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ ha) hb)
          (Nat.le_trans hv3 (nt_unit_le_pow h1_P)))
        (by rw [nt_add_one_coeff 2 (P ^ 2) U]; exact Nat.le_refl _)
    have hP2 : P ≤ P ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right P h1_P
    have h3 : 3 ≤ P ^ 2 := Nat.le_trans (show 3 ≤ P by dsimp only [P]; omega) hP2
    have hfin := nt_fveceq_2step_le hB_b hr_a3 hcg_b hr_a3 hr_a3 hP2 h3
    exact Nat.le_trans hfin (Nat.le_trans (nt_pow_le h1_P (show 2 ≤ 3 by omega)) (nt_coeff_le (by omega)))

/-! ### Section 1d: Propositional Modular Congruence (`FModEq`) -/

/-- Propositional modular congruence `A ≡ B (mod m)` under `Γ`, witnessed by `K`-bit quotient
vectors `Q₁, Q₂` of formula size `≤ M_Q` such that `Γ ⊢ A + Q₁ * m = B + Q₂ * m` in size `S`. -/
structure FModEq {W : Nat} (Γ : BForm) (m K M_Q : Nat) (A B : BVec W) (S : Nat) where
  -- Left quotient vector `Q₁`.
  Q₁ : BVec W
  -- Right quotient vector `Q₂`.
  Q₂ : BVec W
  -- Formula size bound on `Q₁`.
  hQ₁ : Q₁.maxSz M_Q
  -- Formula size bound on `Q₂`.
  hQ₂ : Q₂.maxSz M_Q
  -- High-bit zero bound on `Q₁` at cutoff `K`.
  hzQ₁ : ZeroAbove Γ Q₁ K S
  -- High-bit zero bound on `Q₂` at cutoff `K`.
  hzQ₂ : ZeroAbove Γ Q₂ K S
  -- Frege proof of `A + Q₁ * m = B + Q₂ * m`.
  heq : FVecEq Γ (addVecW A (mulVecW Q₁ (constVec W m))) (addVecW B (mulVecW Q₂ (constVec W m))) S

/-- Monotonicity of `FModEq` in cutoff `K`, quotient formula size `M_Q`, and proof size `S`. -/
def fmodeq_mono {W m K₁ K₂ M₁ M₂ S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W}
    (h : FModEq Γ m K₁ M₁ A B S₁) (hK : K₁ ≤ K₂) (hM : M₁ ≤ M₂) (hS : S₁ ≤ S₂) :
    FModEq Γ m K₂ M₂ A B S₂ :=
  ⟨h.Q₁, h.Q₂, maxSz_mono h.hQ₁ hM, maxSz_mono h.hQ₂ hM,
   zeroAbove_mono h.hzQ₁ hK hS, zeroAbove_mono h.hzQ₂ hK hS, fveceq_mono h.heq hS⟩

/-- Reflexivity of `FModEq`. -/
def fmodeq_refl {W M : Nat} {Γ : BForm} {A : BVec W} (m : Nat)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hM : 1 ≤ M) :
    FModEq Γ m 0 1 A A (ruleCost (addSz W (mulSz W M))) :=
  ⟨zeroVec W, zeroVec W, maxSz_zeroVec W, maxSz_zeroVec W,
   zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.le_refl 0)
     (ruleCost_mono (Nat.le_trans (le_mulSz W M).1 (le_addSz W _).1)),
   zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.le_refl 0)
     (ruleCost_mono (Nat.le_trans (le_mulSz W M).1 (le_addSz W _).1)),
   fveceq_refl Γ _ (Nat.le_trans hΓ (Nat.le_trans (le_mulSz W M).1 (le_addSz W _).1))
     (maxSz_addVecW_simple (maxSz_mono hA (le_mulSz W M).1)
       (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM) (maxSz_mono (maxSz_constVec W m) hM)))⟩

/-- Symmetry of `FModEq`. -/
def fmodeq_symm {W M M_Q K S : Nat} {Γ : BForm} {A B : BVec W} {m : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M) (hMQ : M ≤ M_Q)
    (h : FModEq Γ m K M_Q A B S) :
    FModEq Γ m K M_Q B A (S + ruleCost (addSz W (mulSz W M_Q))) :=
  ⟨h.Q₂, h.Q₁, h.hQ₂, h.hQ₁,
   zeroAbove_mono h.hzQ₂ (Nat.le_refl K) (Nat.le_add_right S _),
   zeroAbove_mono h.hzQ₁ (Nat.le_refl K) (Nat.le_add_right S _),
   fveceq_symm (M := addSz W (mulSz W M_Q))
     (Nat.le_trans hΓ (Nat.le_trans hMQ (Nat.le_trans (le_mulSz W M_Q).1 (le_addSz W _).1)))
     (maxSz_addVecW_simple (maxSz_mono hA (Nat.le_trans hMQ (le_mulSz W M_Q).1))
       (maxSz_mulVecW_simple h.hQ₁ (maxSz_mono (maxSz_constVec W m) (Nat.le_trans hM hMQ))))
     (maxSz_addVecW_simple (maxSz_mono hB (Nat.le_trans hMQ (le_mulSz W M_Q).1))
       (maxSz_mulVecW_simple h.hQ₂ (maxSz_mono (maxSz_constVec W m) (Nat.le_trans hM hMQ))))
     h.heq⟩

/-- Lift `FVecEq Γ A B S` to `FModEq Γ m 0 1 A B`. -/
def fmodeq_of_fveceq {W M S : Nat} {Γ : BForm} {A B : BVec W} (m : Nat)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M) (heq : FVecEq Γ A B S) :
    FModEq Γ m 0 1 A B ((W + 12) * (S + ruleCost (mulSz W M)) + vecStep W (mulSz W M)) :=
  ⟨zeroVec W, zeroVec W, maxSz_zeroVec W, maxSz_zeroVec W,
   zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.le_refl 0) (by
     have h1 : ruleCost M ≤ ruleCost (mulSz W M) := ruleCost_mono (le_mulSz W M).1
     have h2 : ruleCost (mulSz W M) ≤ (W + 12) * (S + ruleCost (mulSz W M)) :=
       Nat.le_trans (Nat.le_add_left _ S) (Nat.le_mul_of_pos_left _ (by omega))
     omega),
   zeroAbove_mono (zeroAbove_zeroVec hΓ) (Nat.le_refl 0) (by
     have h1 : ruleCost M ≤ ruleCost (mulSz W M) := ruleCost_mono (le_mulSz W M).1
     have h2 : ruleCost (mulSz W M) ≤ (W + 12) * (S + ruleCost (mulSz W M)) :=
       Nat.le_trans (Nat.le_add_left _ S) (Nat.le_mul_of_pos_left _ (by omega))
     omega),
   frege_addVecW_cong_step (M := mulSz W M) (Nat.le_trans hΓ (le_mulSz W M).1)
     (maxSz_mono hA (le_mulSz W M).1) (maxSz_mono hB (le_mulSz W M).1)
     (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM) (maxSz_mono (maxSz_constVec W m) hM))
     (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM) (maxSz_mono (maxSz_constVec W m) hM))
     heq (fveceq_refl Γ _ (Nat.le_trans hΓ (le_mulSz W M).1)
       (maxSz_mulVecW_simple (maxSz_mono (maxSz_zeroVec W) hM) (maxSz_mono (maxSz_constVec W m) hM)))⟩

/-- Uniqueness of reduced representatives: if `FModEq Γ m K M_Q A B S`, `A < m`, `B < m`,
and `m < 2 ^ K` (`2 * K + 4 ≤ W`), then `FVecEq Γ A B` via `frege_euclid_unique`. -/
theorem fmodeq_unique_lt {W M K S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W} {m : Nat}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hmK : m < 2 ^ K) (hKW : 2 * K + 4 ≤ W)
    (hAlt : FDerives Γ (ltVec A (constVec W m)) S₁)
    (hBlt : FDerives Γ (ltVec B (constVec W m)) S₁)
    (hmod : FModEq Γ m K M A B S₂) :
    let B0 := mulSz W (addSz W (addSz W (addSz W M)))
    let Cost := 100 * (W + 16) ^ 9 * ((S₂ + ruleCost M) + S₁ + (S₂ + 2 * vecStep W (mulSz W M) +
      2 * ruleCost (addSz W (mulSz W M))) + ringStep W B0)
    FVecEq Γ A B ((W + 16) ^ 6 * Cost) := by
  intro B0 Cost
  have hCm : (constVec W m).maxSz M := maxSz_mono (maxSz_constVec W m) hM
  have hzM : ZeroAbove Γ (constVec W m) K (S₂ + ruleCost M) :=
    zeroAbove_mono (zeroAbove_constVec hΓ m K hmK) (Nat.le_refl K) (Nat.le_add_left _ S₂)
  have hzQ1 : ZeroAbove Γ hmod.Q₁ K (S₂ + ruleCost M) :=
    zeroAbove_mono hmod.hzQ₁ (Nat.le_refl K) (Nat.le_add_right S₂ _)
  have hzQ2 : ZeroAbove Γ hmod.Q₂ K (S₂ + ruleCost M) :=
    zeroAbove_mono hmod.hzQ₂ (Nat.le_refl K) (Nat.le_add_right S₂ _)
  -- Swap `A + Q₁ * m = B + Q₂ * m` to `Q₁ * m + A = Q₂ * m + B` via `frege_addVecW_comm_step`.
  have hQ1m := maxSz_mulVecW_simple hmod.hQ₁ hCm
  have hQ2m := maxSz_mulVecW_simple hmod.hQ₂ hCm
  have hM1 : M ≤ mulSz W M := (le_mulSz W M).1
  have hΓ1 : Γ.bSize ≤ mulSz W M := Nat.le_trans hΓ hM1
  have hc1 := frege_addVecW_comm_step hΓ1 hQ1m (maxSz_mono hA hM1)
  have hc2 := frege_addVecW_comm_step hΓ1 (maxSz_mono hB hM1) hQ2m
  have hsw1 := fveceq_trans (M := addSz W (mulSz W M)) (Nat.le_trans hΓ1 (le_addSz W _).1)
    (maxSz_addVecW_simple hQ1m (maxSz_mono hA hM1)) (maxSz_addVecW_simple (maxSz_mono hA hM1) hQ1m)
    (maxSz_addVecW_simple (maxSz_mono hB hM1) hQ2m) hc1 hmod.heq
  have hsw2 := fveceq_trans (M := addSz W (mulSz W M)) (Nat.le_trans hΓ1 (le_addSz W _).1)
    (maxSz_addVecW_simple hQ1m (maxSz_mono hA hM1)) (maxSz_addVecW_simple (maxSz_mono hB hM1) hQ2m)
    (maxSz_addVecW_simple hQ2m (maxSz_mono hB hM1)) hsw1 hc2
  have hsw : FVecEq Γ (addVecW (mulVecW hmod.Q₁ (constVec W m)) A)
      (addVecW (mulVecW hmod.Q₂ (constVec W m)) B)
      (S₂ + 2 * vecStep W (mulSz W M) + 2 * ruleCost (addSz W (mulSz W M))) :=
    fveceq_mono hsw2 (by
      have hre : ∀ a b c : Nat, a + b + c + a + c = b + 2 * a + 2 * c := fun _ _ _ => by omega
      exact Nat.le_of_eq (hre (vecStep W (mulSz W M)) S₂ (ruleCost (addSz W (mulSz W M)))))
  exact (frege_euclid_unique hΓ hCm hmod.hQ₁ hmod.hQ₂ hA hB hM hKW hzM hzQ1 hzQ2 hAlt hBlt hsw).2

end PNP.BonetPitassiRazNumberTheoryCRT
