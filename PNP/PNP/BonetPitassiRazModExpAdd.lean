/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/

import PNP.BonetPitassiRazModExpLaws

/-!
# Propositional Binary Modular Exponentiation Laws and Polynomial Proof-Size Ceilings

This module completes the choice-free (`[propext, Quot.sound]`) propositional binary modular
exponentiation library `modExpConst k m g e` (`g^e mod m` for `2 * k`-bit exponents `e` and moduli
`2 ≤ m ≤ 2 ^ k`) atop `modProdConst` from `BonetPitassiRazModExpLaws`.

## Main Results

1. `frege_modProdConst_cong`: pointwise congruence for `modProdConst` in polynomial Frege size.
2. `frege_modExpConst_lt`: Law 1 — range bound `< m` and `ZeroAbove ... k`.
3. `frege_modExpConst_zero`: Law 2 — zero-exponent identity `g^0 = 1`.
4. `frege_modExpConst_one`: Law 3 — unit-exponent identity `g^1 = g` (for `g < m`).
5. `frege_modExpConst_congr`: Law 4 — exponent congruence `e₁ = e₂ → g^{e₁} = g^{e₂}`.
6. `frege_modExpConst_add`: Law 5 — binary-addition homomorphism
   `g^{e₁} · g^{e₂} ≡ g^{e₁ + e₂} (mod m)` for `2 * k`-bit exponents without `2 * k`-bit overflow.
7. `frege_modExp_carry_step` and `frege_carryBit_bot_of_zeroAbove`: full-adder carry-propagation
   congruence and `ZeroAbove` overflow elimination underlying Law 5.
-/

namespace PNP.BonetPitassiRazModExpAdd

open FregeTreeAndDepth
open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp
open PNP.BonetPitassiRazModExpProof
open PNP.BonetPitassiRazNumberTheoryCRT
open PNP.BonetPitassiRazModExpCRT
open PNP.BonetPitassiRazSmallPrimes
open PNP.BonetPitassiRazCRTPow
open PNP.BonetPitassiRazCRTRecon
open PNP.BonetPitassiRazModExpLaws

/-! ## Section 1: Pointwise Congruence for `modProdConst` and Choice-Free Helpers -/

private theorem dite_pos_cf {α : Sort _} {P : Prop} [d : Decidable P] (h : P)
    (t : P → α) (e : ¬ P → α) : dite P t e = t h := by
  cases d with
  | isFalse hn => exact False.elim (hn h)
  | isTrue _ => rfl

private theorem dite_neg_cf {α : Sort _} {P : Prop} [d : Decidable P] (hn : ¬ P)
    (t : P → α) (e : ¬ P → α) : dite P t e = e hn := by
  cases d with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim (hn hp)

private theorem ite_pos_cf {α : Sort _} {P : Prop} [d : Decidable P] (h : P) (a b : α) :
    ite P a b = a := by
  cases d with
  | isFalse hn => exact False.elim (hn h)
  | isTrue _ => rfl

private theorem ite_neg_cf {α : Sort _} {P : Prop} [d : Decidable P] (hn : ¬ P) (a b : α) :
    ite P a b = b := by
  cases d with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim (hn hp)

private theorem chain_lin_le_ruleCost {m mi b : Nat} (h1 : m ≤ b) (h2 : mi ≤ b) :
    3610 * (m + 2 * mi) + 7120 ≤ ruleCost b := by
  dsimp only [ruleCost]; omega

private theorem rc_add_rc7_le_ob (W X : Nat) :
    ruleCost X + ruleCost7 X ≤ ruleCost7 (orderBound W X) := by
  have hm : 8 * X + 18 ≤ (W + 1) * (8 * X + 18) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  dsimp only [ruleCost, ruleCost7, orderBound]; omega

private theorem ruleCost_le_ruleCost7 (X : Nat) : ruleCost X ≤ ruleCost7 X := by
  dsimp only [ruleCost, ruleCost7]; omega

private theorem iff_refl_le_ruleCost {M : Nat} {Γ : BForm} (hΓ : Γ.bSize ≤ M) (φ : BForm)
    (hφ : φ.bSize ≤ 1) : FDerives Γ (φ.iff φ) (ruleCost M) := by
  have hle : ∀ g p m : Nat, g ≤ m → p ≤ 1 → 100 * (g + p) + 100 ≤ 2 * 10 ^ 10 * (m + 1) :=
    fun _ _ _ _ _ => by omega
  exact (fderives_iff_refl Γ φ).mono (hle Γ.bSize φ.bSize M hΓ hφ)

private theorem c_le_bar_pow1 (W : Nat) {c : Nat} (hc : c ≤ 16) : c ≤ (W + 16) ^ 1 := by
  rw [Nat.pow_one]; exact Nat.le_trans hc (Nat.le_add_left 16 W)

/-- Width guard `2 * (3 * bprB k + 4 * k + 12) + 8 ≤ bprW k` for modular exponentiation chains. -/
theorem bpr_modExpAdd_cut_width (k : Nat) : 2 * (3 * bprB k + 4 * k + 12) + 8 ≤ bprW k := by
  unfold bprW bprKM bprKP bprKp bprB; omega

/-- Strict width guard `m < 2 ^ bprW k` whenever `m ≤ 2 ^ k`. -/
theorem m_lt_two_pow_bprW {k m : Nat} (hmk : m ≤ 2 ^ k) : m < 2 ^ bprW k :=
  Nat.lt_of_lt_of_le (le_two_pow_lt_bprB hmk) (two_pow_le_two_pow (by unfold bprW bprKM bprKP bprKp bprB; omega))

/-- Overflow guard `a + b < 2 ^ bprW k` whenever `a, b < 2 ^ (3 * k + 4)`. -/
theorem exp34_add_lt_bprW {k a b : Nat} (ha : a < 2 ^ (3 * k + 4)) (hb : b < 2 ^ (3 * k + 4)) :
    a + b < 2 ^ bprW k := by
  have h1 : a + b < 2 ^ (3 * k + 5) := by rw [Nat.pow_succ, Nat.mul_two]; omega
  exact Nat.lt_of_lt_of_le h1 (two_pow_le_two_pow (by unfold bprW bprKe bprKp bprB; omega))

/-- Proof-irrelevant `Prop` monotonicity for `Nonempty (FModEq ...)` preventing kernel term duplication. -/
theorem fmodeq_ne_mono {W m K₁ K₂ M₁ M₂ S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W}
    (h : Nonempty (FModEq Γ m K₁ M₁ A B S₁)) (hK : K₁ ≤ K₂) (hM : M₁ ≤ M₂) (hS : S₁ ≤ S₂) :
    Nonempty (FModEq Γ m K₂ M₂ A B S₂) :=
  let ⟨h₀⟩ := h; ⟨fmodeq_mono h₀ hK hM hS⟩

/-- Proof-irrelevant `Prop` pullback for `Nonempty (FModEq ...)`. -/
theorem fmodeq_ne_pullback {W M M_Q K S₁ S₂ m : Nat} {Γ' Γ : BForm} {A B : BVec W}
    (hΓ' : Γ'.bSize ≤ M) (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hMQ : M_Q ≤ M) (hM : 1 ≤ M)
    (h1 : FDerives Γ' Γ S₁) (h2 : Nonempty (FModEq Γ m K M_Q A B S₂)) :
    Nonempty (FModEq Γ' m K M_Q A B (S₁ + S₂ + ruleCost (4 * addSz W (mulSz W M) + 5))) :=
  let ⟨h2₀⟩ := h2; ⟨fmodeq_pullback hΓ' hΓ hA hB hMQ hM h1 h2₀⟩

/-- Proof-irrelevant `Prop` `FVecEq → Nonempty (FModEq ...)` lift. -/
theorem fmodeq_ne_of_fveceq_u {W M K a U m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hrc : ruleCost (mulSz W M) ≤ U) (hvs : vecStep W (mulSz W M) ≤ U)
    (h : FVecEq Γ A B ((W + 16) ^ a * U)) :
    Nonempty (FModEq Γ m K M A B ((W + 16) ^ (a + 2) * U)) :=
  ⟨fmodeq_of_fveceq_u hΓ hA hB hM hrc hvs h⟩

/-- Proof-irrelevant `Prop` symmetry for `Nonempty (FModEq ...)`. -/
theorem fmodeq_ne_symm_u {W M K a U m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hrc : ruleCost (addSz W (mulSz W M)) ≤ U)
    (h : Nonempty (FModEq Γ m K M A B ((W + 16) ^ a * U))) :
    Nonempty (FModEq Γ m K M B A ((W + 16) ^ (a + 1) * U)) :=
  let ⟨h₀⟩ := h; ⟨fmodeq_symm_u hΓ hA hB hM hrc h₀⟩

/-- Proof-irrelevant `Prop` transitivity for `Nonempty (FModEq ...)`. -/
theorem fmodeq_ne_trans_u {W M K a b U m : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hbar : barStep W (mulSz W (addSz W M)) ≤ U)
    (h1 : Nonempty (FModEq Γ m K M A B ((W + 16) ^ a * U)))
    (h2 : Nonempty (FModEq Γ m K M B C ((W + 16) ^ b * U))) :
    Nonempty (FModEq Γ m (K + 1) (addSz W M) A C ((W + 16) ^ (max a b + 9) * U)) :=
  let ⟨h1₀⟩ := h1; let ⟨h2₀⟩ := h2; ⟨fmodeq_trans_u hΓ hA hB hC hM hbar h1₀ h2₀⟩

/-- Proof-irrelevant `Prop` multiplication congruence for `Nonempty (FModEq ...)`. -/
theorem fmodeq_ne_mul_u {W M K K_B K_C a b c U m : Nat} {Γ : BForm} {A B C D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hD : D.maxSz M)
    (hM : 1 ≤ M) (hbar : barStep W (barSz W M) ≤ U)
    (hzB : ZeroAbove Γ B K_B ((W + 16) ^ c * U))
    (hzC : ZeroAbove Γ C K_C ((W + 16) ^ c * U))
    (h1 : Nonempty (FModEq Γ m K M A B ((W + 16) ^ a * U)))
    (h2 : Nonempty (FModEq Γ m K M C D ((W + 16) ^ b * U))) :
    Nonempty (FModEq Γ m (K + K_B + K_C + 1) (addSz W (mulSz W M)) (mulVecW A C) (mulVecW B D)
      ((W + 16) ^ (max (max a b) c + 19) * U)) :=
  let ⟨h1₀⟩ := h1; let ⟨h2₀⟩ := h2; ⟨fmodeq_mul_u hΓ hA hB hC hD hM hbar hzB hzC h1₀ h2₀⟩

/-- Proof-irrelevant `Prop` uniqueness below `m` from `Nonempty (FModEq ...)`. -/
theorem fmodeq_ne_unique_lt_u {W M K S₁ S₂ U m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hmK : m < 2 ^ K) (hKW : 2 * K + 4 ≤ W)
    (hAlt : FDerives Γ (ltVec A (constVec W m)) S₁)
    (hBlt : FDerives Γ (ltVec B (constVec W m)) S₁)
    (hmod : Nonempty (FModEq Γ m K M A B S₂))
    (hS1 : S₁ ≤ U) (hS2 : S₂ ≤ U) (hBar : barStep W (barSzN W 1 M) ≤ U) :
    FVecEq Γ A B (bprScale W * U) :=
  let ⟨h₀⟩ := hmod; fmodeq_unique_lt_u hΓ hA hB hM hmK hKW hAlt hBlt h₀ hS1 hS2 hBar

/-- Proof-irrelevant `Prop` packing of `Nonempty (FModEq ...)` into `modEqForm`. -/
theorem fmodeq_ne_pack_rem {W M M' K K' S₀ S m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hMM' : mulSz W M ≤ M') (hm : 1 ≤ m) (hmK : m < 2 ^ K)
    (hKK' : K + 1 ≤ K') (hKW : 4 * K + 8 ≤ W) (hK'W : 2 * K' + 8 ≤ W)
    (hzA : ZeroAbove Γ A K S₀) (hzB : ZeroAbove Γ B K S₀)
    (hEq : Nonempty (FModEq Γ m K' M' A B S)) :
    FDerives Γ (modEqForm W K m A B) ((W + 16) ^ 82 * (S + divConstUnit W M' S₀)) :=
  let ⟨h₀⟩ := hEq; fmodeq_pack_rem hΓ hA hB hM hMM' hm hmK hKK' hKW hK'W hzA hzB h₀

/-- Proof-irrelevant `Prop` unpacking of `modEqForm` into `Nonempty (FModEq ...)`. -/
theorem fmodeq_ne_unpack_rem {W M K S₀ S m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hm : 1 ≤ m) (hmK : m < 2 ^ K) (hKW : 4 * K + 8 ≤ W)
    (hzA : ZeroAbove Γ A K S₀) (hzB : ZeroAbove Γ B K S₀)
    (hF : FDerives Γ (modEqForm W K m A B) S) :
    Nonempty (FModEq Γ m (K + 1) (mulSz W M) A B ((W + 16) ^ 40 * (S + divConstUnit W M S₀))) :=
  ⟨fmodeq_unpack_rem hΓ hA hB hM hm hmK hKW hzA hzB hF⟩

/-- Proof-irrelevant `Prop` constant congruence `Nonempty (FModEq ...)`. -/
theorem fmodeq_ne_const_eq {W M K m a b : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    (haK : a < 2 ^ K) (hbK : b < 2 ^ K) (habW : a + b < 2 ^ W)
    (hmod : a % m = b % m) :
    Nonempty (FModEq Γ m K 1 (constVec W a) (constVec W b) ((W + 16) ^ 3 * barStep W M)) :=
  ⟨fmodeq_const_eq hΓ hM haK hbK habW hmod⟩

private theorem m_lt_3bprB_add {k m d : Nat} (hmk : m ≤ 2 ^ k) :
    m < 2 ^ (3 * bprB k + d) :=
  Nat.lt_of_lt_of_le (le_two_pow_lt_bprB hmk)
    (two_pow_le_two_pow (by
      have hg : ∀ b d : Nat, b ≤ 3 * b + d := fun _ _ => by omega
      exact hg (bprB k) d))

private theorem modProd_width_sub {k d : Nat} (hd : d ≤ 6) :
    2 * (3 * bprB k + d) + 4 ≤ bprW k := by
  have hg : ∀ b d w : Nat, d ≤ 6 → 2 * (3 * b + 8) + 8 ≤ w → 2 * (3 * b + d) + 4 ≤ w :=
    fun _ _ _ _ _ => by omega
  exact hg (bprB k) d (bprW k) hd (bpr_modProd_width k)

private theorem scale_sq_mul_6_le_8 (s u : Nat) : s * (s * (s ^ 6 * u)) ≤ s ^ 8 * u := by
  rw [show (8 : Nat) = 1 + (1 + 6) from rfl, Nat.pow_add s 1 (1 + 6), Nat.pow_add s 1 6, Nat.pow_one s]
  exact Nat.le_of_eq (by rw [Nat.mul_assoc s (s * s ^ 6) u, Nat.mul_assoc s (s ^ 6) u])

/-- Kernel-opaque `Prop` bounds (`< m` and `ZeroAbove ... k`) for `modProdConst k m L`. -/
theorem frege_modProdConst_bounds {k M S₀ m : Nat} {Γ : BForm} (L : List (BVec (bprW k)))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M) (hlen : L.length ≤ 2 * k)
    (hzL : ∀ A ∈ L, ZeroAbove Γ A k S₀) :
    FDerives Γ (ltVec (modProdConst k m L) (constVec (bprW k) m)) (bprScale (bprW k) * modProdUnit k M S₀) ∧
    ZeroAbove Γ (modProdConst k m L) k (bprScale (bprW k) * modProdUnit k M S₀) := by
  have h := frege_modProdConst_spec L hk hm2 hmk hΓ hL hM hlen hzL
  exact ⟨h.1.1, h.1.2⟩

/-- Kernel-opaque `Prop` (`Nonempty (FModEq ...)`) cons recurrence for `modProdConst`. -/
theorem frege_modProdConst_cons_ne {k M S₀ m : Nat} {Γ : BForm}
    (A : BVec (bprW k)) (L : List (BVec (bprW k)))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hlen : L.length + 1 ≤ 2 * k) (hzA : ZeroAbove Γ A k S₀) (hzL : ∀ X ∈ L, ZeroAbove Γ X k S₀) :
    Nonempty (FModEq Γ m (3 * bprB k + 2) (barSzN (bprW k) 3 (intProdSz k M))
      (modProdConst k m (A :: L)) (mulVecW A (modProdConst k m L))
      (bprScale (bprW k) ^ 6 * modProdUnit k M S₀)) :=
  ⟨frege_modProdConst_cons A L hk hm2 hmk hΓ hA hL hM hlen hzA hzL⟩

/-- Pointwise congruence for `modProdConst` (`L₁.length = L₂.length ≤ 2 * k`), derived linearly via
`fderives_chain_add_lt` and `fmodeq_unique_lt_u`. -/
theorem frege_modProdConst_cong {k M S₀ S_eq m : Nat} {Γ : BForm}
    (L₁ L₂ : List (BVec (bprW k)))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (hL₁ : ∀ X ∈ L₁, X.maxSz M) (hL₂ : ∀ X ∈ L₂, X.maxSz M) (hM : 1 ≤ M)
    (heq_len : L₁.length = L₂.length) (hlen : L₁.length ≤ 2 * k)
    (hzL₁ : ∀ X ∈ L₁, ZeroAbove Γ X k S₀) (hzL₂ : ∀ X ∈ L₂, ZeroAbove Γ X k S₀)
    (heqL : ∀ i (hi₁ : i < L₁.length) (hi₂ : i < L₂.length), FVecEq Γ L₁[i] L₂[i] S_eq) :
    FVecEq Γ (modProdConst k m L₁) (modProdConst k m L₂)
      (bprScale (bprW k) ^ 11 * (modProdUnit k M S₀ + S_eq)) := by
  let U := modProdUnit k M S₀ + S_eq
  let M_ip := intProdSz k M
  have hM_ip : M ≤ M_ip := le_intProdSz k M hM
  have hMip_1 : 1 ≤ M_ip := Nat.le_trans hM hM_ip
  have hmp_U : modProdUnit k M S₀ ≤ U := Nat.le_add_right _ S_eq
  have hSeq_U : S_eq ≤ U := Nat.le_add_left S_eq _
  have hbar12 : barStep (bprW k) (barSzN (bprW k) 12 M_ip) ≤ U := Nat.le_trans (Nat.le_add_left _ _) hmp_U
  have hbarN : ∀ n ≤ 12, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (W := bprW k) (by
      have h := barSzN_le_add (bprW k) M_ip n (12 - n)
      rw [show n + (12 - n) = 12 by omega] at h; exact h)) hbar12
  let M_mp := modProdSz k M
  let M_inv := addSz (bprW k) M_mp
  have hM_mp : M ≤ M_mp := le_modProdSz k M hM
  have hM_inv : M ≤ M_inv := Nat.le_trans hM_mp (le_addSz (bprW k) M_mp).1
  have hMinv_b2 : M_inv ≤ barSzN (bprW k) 2 M_ip :=
    Nat.le_trans (addSz_mono (W := bprW k) (modProdSz_le_bar1 k M))
      (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) _))
  let inv : Nat → BForm := fun t =>
    vecEqForm (modProdConst k m (L₁.drop (L₁.length - t))) (modProdConst k m (L₂.drop (L₁.length - t)))
  have hd1_sz : ∀ t, (modProdConst k m (L₁.drop (L₁.length - t))).maxSz M_mp := fun t =>
    maxSz_modProdConst (fun X hX => hL₁ X (List.mem_of_mem_drop hX)) hM (by rw [List.length_drop]; omega)
  have hd2_sz : ∀ t, (modProdConst k m (L₂.drop (L₁.length - t))).maxSz M_mp := fun t =>
    maxSz_modProdConst (fun X hX => hL₂ X (List.mem_of_mem_drop hX)) hM (by rw [List.length_drop]; omega)
  have hinv_sz : ∀ t ≤ L₁.length, (inv t).bSize ≤ M_inv := fun t _ => bSize_vecEqForm_le (hd1_sz t) (hd2_sz t)
  have hnil_mp_sz : (modProdConst k m []).maxSz M_mp :=
    maxSz_modProdConst (fun _ h => False.elim (List.not_mem_nil h)) hM (Nat.zero_le _)
  have hbase : FDerives Γ (inv 0) (bprScale (bprW k) ^ 3 * U) := by
    dsimp only [inv]
    rw [Nat.sub_zero, List.drop_length, show L₂.drop L₁.length = [] by rw [heq_len, List.drop_length]]
    have hn1 := fveceq_mono (frege_modProdConst_nil (S₀ := S₀) hk hm2 hmk hΓ hM) (Nat.mul_le_mul_left _ hmp_U)
    have hn2 := fveceq_symm (Nat.le_trans hΓ hM_mp) hnil_mp_sz
      (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM hM_mp)) hn1
    have h12 := fveceq_trans (Nat.le_trans hΓ hM_mp) hnil_mp_sz
      (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM hM_mp)) hnil_mp_sz hn1 hn2
    have hrc_mp : ruleCost M_mp ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (modProdSz_le_bar1 k M)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))) (hbarN 1 (by decide))
    have h12_4 : FVecEq Γ (modProdConst k m []) (modProdConst k m []) (4 * (bprScale (bprW k) * U)) :=
      fveceq_mono h12 (by
        have hU1 : U ≤ bprScale (bprW k) * U := Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))
        have hg : ∀ a u : Nat, a ≤ u → u + (u + a) + a ≤ 4 * u := fun _ _ _ => by omega
        exact hg _ _ (Nat.le_trans hrc_mp hU1))
    have hpk := fveceq_pack_u (M := M_mp) (U := 4 * (bprScale (bprW k) * U))
      (Nat.le_trans hΓ hM_mp) hnil_mp_sz hnil_mp_sz (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hMinv_b2
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
        (Nat.le_trans (hbarN 2 (by decide))
          (Nat.le_trans (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))) (Nat.le_mul_of_pos_left _ (by decide)))))
      h12_4
    refine hpk.mono ?_
    have h4 : 4 ≤ bprScale (bprW k) :=
      Nat.le_trans (Nat.le_mul_of_pos_left 4 (Nat.succ_pos (bprW k))) (mul_W_succ_le_bprScale (by decide))
    have hr : ∀ s u : Nat, s * (4 * (s * u)) = 4 * (s ^ 2 * u) :=
      fun s u => by rw [Nat.pow_two]; ac_rfl
    rw [hr]
    calc 4 * (bprScale (bprW k) ^ 2 * U)
        ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 2 * U) := Nat.mul_le_mul_right _ h4
      _ = bprScale (bprW k) ^ 3 * U := by
          rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
  have hstep : ∀ t < L₁.length, FDerives (Γ.and (inv t)) (inv (t + 1)) (bprScale (bprW k) ^ 9 * U) := by
    intro t ht
    let Γ' := Γ.and (inv t)
    let idx := L₁.length - (t + 1)
    have hidx1 : idx < L₁.length := by dsimp only [idx]; omega
    have hidx2 : idx < L₂.length := by rw [← heq_len]; exact hidx1
    let A₁ := L₁[idx]'hidx1
    let A₂ := L₂[idx]'hidx2
    let tail₁ := L₁.drop (L₁.length - t)
    let tail₂ := L₂.drop (L₁.length - t)
    have hdrop1 : L₁.drop idx = A₁ :: tail₁ := by
      have h1 := List.drop_eq_getElem_cons hidx1
      rw [show idx + 1 = L₁.length - t by dsimp only [idx]; omega] at h1; exact h1
    have hdrop2 : L₂.drop idx = A₂ :: tail₂ := by
      have h1 := List.drop_eq_getElem_cons hidx2
      rw [show idx + 1 = L₁.length - t by dsimp only [idx]; omega] at h1; exact h1
    let M3 := barSzN (bprW k) 3 M_ip
    let M4 := barSzN (bprW k) 4 M_ip
    have hΓ'_b2 : Γ'.bSize ≤ barSzN (bprW k) 2 M_ip :=
      Nat.le_trans (bSize_and_le_addSz (Nat.le_trans hΓ hM_inv) (hinv_sz t (Nat.le_of_lt ht)))
        (Nat.le_trans (addSz_mono (W := bprW k) (addSz_mono (W := bprW k) (modProdSz_le_bar1 k M)))
          (addSz2_le_barSz (bprW k) _))
    have hΓ'_3 : Γ'.bSize ≤ M3 := Nat.le_trans hΓ'_b2 (barSzN_le_add (bprW k) M_ip 2 1)
    have hΓ'_4 : Γ'.bSize ≤ M4 := Nat.le_trans hΓ'_3 (barSzN_le_add (bprW k) M_ip 3 1)
    have hrc_b3 : ruleCost M3 ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M3).1 (le_addSz (bprW k) _).1))
        (hbarN 3 (by decide))
    have hΓ'_Γ : FDerives Γ' Γ U := (andEL_cost_le hΓ'_3).mono hrc_b3
    have hΓ'_inv : FDerives Γ' (inv t) U := (andER_cost_le hΓ'_3).mono hrc_b3
    have heq_tail : FVecEq Γ' (modProdConst k m tail₁) (modProdConst k m tail₂) (2 * U) := by
      have hun := fveceq_unpack_u (M := barSzN (bprW k) 2 M_ip) (U := U) hΓ'_b2
        (maxSz_mono (hd1_sz t) (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 1)))
        (maxSz_mono (hd2_sz t) (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 1)))
        (hbarN 2 (by decide)) hΓ'_inv
      exact fveceq_mono hun (Nat.le_of_eq (Nat.two_mul U).symm)
    have heq_A : FVecEq Γ' A₁ A₂ (3 * U) :=
      fveceq_mono (fveceq_pullback (M := M3) hΓ'_3
        (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 3)))
        (maxSz_mono (hL₁ A₁ (List.getElem_mem hidx1)) (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 3)))
        (maxSz_mono (hL₂ A₂ (List.getElem_mem hidx2)) (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 3)))
        hΓ'_Γ (heqL idx hidx1 hidx2)) (by
          have hr4 : ruleCost (4 * M3 + 5) ≤ U :=
            Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (four_add_five_le_addSz (bprW k) M3)
              (Nat.le_trans (le_addSz (bprW k) _).1 (Nat.le_trans (addSz2_le_barSz (bprW k) M3)
                (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))))) (hbarN 4 (by decide))
          have hg : ∀ a b u : Nat, a ≤ u → b ≤ u → u + a + b ≤ 3 * u := fun _ _ _ _ _ => by omega
          exact hg _ _ U hSeq_U hr4)
    have hM3_1 : 1 ≤ M3 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 3)
    have hA1_3 : A₁.maxSz M3 :=
      maxSz_mono (hL₁ A₁ (List.getElem_mem hidx1)) (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 3))
    have hA2_3 : A₂.maxSz M3 :=
      maxSz_mono (hL₂ A₂ (List.getElem_mem hidx2)) (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 3))
    have hP1_3 : (modProdConst k m tail₁).maxSz M3 :=
      maxSz_mono (hd1_sz t) (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 2))
    have hP2_3 : (modProdConst k m tail₂).maxSz M3 :=
      maxSz_mono (hd2_sz t) (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 2))
    have hmul_eq : FVecEq Γ' (mulVecW A₁ (modProdConst k m tail₁))
        (mulVecW A₂ (modProdConst k m tail₂)) (bprScale (bprW k) * U) := by
      have hm := frege_mulVecW_cong_u (M := M3) (V := U) (c₁ := 3) (c₂ := 2)
        hΓ'_3 hA1_3 hA2_3 hP1_3 hP2_3 hM3_1
        (Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M3).1) (hbarN 3 (by decide)))
        heq_A heq_tail
      refine fveceq_mono hm (Nat.mul_le_mul_right U ?_)
      have hq : ∀ w q : Nat, q = w + 16 → 1 ≤ q ^ 4 → 16 * q ^ 4 ≤ q ^ 5 →
          (w + 4) * (w + 12) ^ 2 * (3 + 2) + 1 ≤ q ^ 5 := fun w q _ _ _ => by
        have ha : w + 4 ≤ q := by omega
        have hb : w + 12 ≤ q := by omega
        have hc : (w + 4) * (w + 12) ^ 2 ≤ q ^ 3 := by
          rw [Nat.pow_two, show (3 : Nat) = 1 + 2 from rfl, Nat.pow_add, Nat.pow_one, Nat.pow_two]
          exact Nat.mul_le_mul ha (Nat.mul_le_mul hb hb)
        have hd : (w + 4) * (w + 12) ^ 2 * 5 ≤ 5 * q ^ 4 := by
          have hq34 : q ^ 3 ≤ q ^ 4 := by
            rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ]
            exact Nat.le_mul_of_pos_right _ (by omega)
          rw [Nat.mul_comm _ 5]; exact Nat.mul_le_mul_left 5 (Nat.le_trans hc hq34)
        omega
      exact Nat.le_trans
        (hq (bprW k) ((bprW k) + 16) rfl (bar_pow_pos (bprW k) 4) (bar_16_mul_pow (bprW k) 4))
        (bar_pow_le_bprScale (by decide))
    let V := bprScale (bprW k) ^ 6 * U
    have hU_V : U ≤ V := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 6)
    have htail1_len : tail₁.length + 1 ≤ 2 * k := by dsimp only [tail₁]; rw [List.length_drop]; omega
    have htail2_len : tail₂.length + 1 ≤ 2 * k := by
      dsimp only [tail₂]; rw [List.length_drop, ← heq_len]; omega
    have hc1_raw := frege_modProdConst_cons_ne A₁ tail₁ hk hm2 hmk hΓ
      (hL₁ A₁ (List.getElem_mem hidx1)) (fun X hX => hL₁ X (List.mem_of_mem_drop hX)) hM htail1_len
      (hzL₁ A₁ (List.getElem_mem hidx1)) (fun X hX => hzL₁ X (List.mem_of_mem_drop hX))
    have hc2_raw := frege_modProdConst_cons_ne A₂ tail₂ hk hm2 hmk hΓ
      (hL₂ A₂ (List.getElem_mem hidx2)) (fun X hX => hL₂ X (List.mem_of_mem_drop hX)) hM htail2_len
      (hzL₂ A₂ (List.getElem_mem hidx2)) (fun X hX => hzL₂ X (List.mem_of_mem_drop hX))
    have hMP1_3 : (modProdConst k m (A₁ :: tail₁)).maxSz M3 :=
      maxSz_mono (maxSz_modProdConst (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | h
        · exact hL₁ A₁ (List.getElem_mem hidx1)
        · exact hL₁ X (List.mem_of_mem_drop h)) hM htail1_len)
        (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 2))
    have hMP2_3 : (modProdConst k m (A₂ :: tail₂)).maxSz M3 :=
      maxSz_mono (maxSz_modProdConst (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | h
        · exact hL₂ A₂ (List.getElem_mem hidx2)
        · exact hL₂ X (List.mem_of_mem_drop h)) hM htail2_len)
        (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 2))
    have hMul1_4 : (mulVecW A₁ (modProdConst k m tail₁)).maxSz M4 :=
      maxSz_mono (maxSz_mulVecW_simple hA1_3 hP1_3) (mulSz_le_barSz (bprW k) M3)
    have hMul2_4 : (mulVecW A₂ (modProdConst k m tail₂)).maxSz M4 :=
      maxSz_mono (maxSz_mulVecW_simple hA2_3 hP2_3) (mulSz_le_barSz (bprW k) M3)
    have hrc_pb4 : ruleCost (4 * addSz (bprW k) (mulSz (bprW k) M4) + 5) ≤ V :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (four_add_five_le_addSz (bprW k) _)
        (Nat.le_trans (addSz2_mulSz_le_barSz (bprW k) M4)
          (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))))
        (Nat.le_trans (hbarN 5 (by decide)) hU_V)
    have h3V : ∀ a b c : Nat, a ≤ V → b ≤ V → c ≤ V → a + b + c ≤ 3 * V :=
      fun _ _ _ _ _ _ => by omega
    have h3V_pow : 3 * V ≤ ((bprW k) + 16) ^ 1 * V := Nat.mul_le_mul_right V (c_le_bar_pow1 (bprW k) (by decide))
    have hc1 : Nonempty (FModEq Γ' m (3 * bprB k + 2) M4 (modProdConst k m (A₁ :: tail₁))
        (mulVecW A₁ (modProdConst k m tail₁)) (((bprW k) + 16) ^ 1 * V)) :=
      fmodeq_ne_mono (fmodeq_ne_pullback (M := M4) hΓ'_4
        (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 4)))
        (maxSz_mono hMP1_3 (barSzN_le_add (bprW k) M_ip 3 1)) hMul1_4
        (barSzN_le_add (bprW k) M_ip 3 1) (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
        hΓ'_Γ (fmodeq_ne_mono hc1_raw (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_left _ hmp_U)))
        (Nat.le_refl _) (barSzN_le_add (bprW k) M_ip 3 1)
        (Nat.le_trans (h3V _ _ _ hU_V (Nat.le_refl V) hrc_pb4) h3V_pow)
    have hc2_pb := fmodeq_ne_pullback (M := M4) hΓ'_4
      (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 4)))
      (maxSz_mono hMP2_3 (barSzN_le_add (bprW k) M_ip 3 1)) hMul2_4
      (barSzN_le_add (bprW k) M_ip 3 1) (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
      hΓ'_Γ (fmodeq_ne_mono hc2_raw (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_left _ hmp_U))
    have hc2 : Nonempty (FModEq Γ' m (3 * bprB k + 2) M4 (mulVecW A₂ (modProdConst k m tail₂))
        (modProdConst k m (A₂ :: tail₂)) (((bprW k) + 16) ^ 2 * V)) :=
      fmodeq_ne_symm_u (W := bprW k) (M := M4) (a := 1) (U := V)
        hΓ'_4 (maxSz_mono hMP2_3 (barSzN_le_add (bprW k) M_ip 3 1)) hMul2_4
        (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
        (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mulSz_le_barSz (bprW k) M4)
          (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
          (Nat.le_trans (hbarN 5 (by decide)) hU_V))
        (fmodeq_ne_mono hc2_pb (Nat.le_refl _) (barSzN_le_add (bprW k) M_ip 3 1)
          (Nat.le_trans (h3V _ _ _ hU_V (Nat.le_refl V) hrc_pb4) h3V_pow))
    have hmid : Nonempty (FModEq Γ' m (3 * bprB k + 2) M4
        (mulVecW A₁ (modProdConst k m tail₁)) (mulVecW A₂ (modProdConst k m tail₂))
        (((bprW k) + 16) ^ 2 * V)) :=
      fmodeq_ne_mono (fmodeq_ne_of_fveceq_u (W := bprW k) (M := M4) (m := m) (K := 0) (a := 0) (U := V)
        hΓ'_4 hMul1_4 hMul2_4 (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
        (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M4)
          (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
          (Nat.le_trans (hbarN 5 (by decide)) hU_V))
        (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M4)
          (le_addSz (bprW k) _).1)) (Nat.le_trans (hbarN 4 (by decide)) hU_V))
        (fveceq_mono hmul_eq (by
          rw [Nat.pow_zero, Nat.one_mul]
          exact Nat.mul_le_mul_right U
            (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 6 by decide)))))
        (Nat.zero_le _) (Nat.le_refl M4) (Nat.le_refl _)
    have htr1 := fmodeq_ne_trans_u (W := bprW k) (M := M4) (a := 1) (b := 2) (U := V)
      hΓ'_4 (maxSz_mono hMP1_3 (barSzN_le_add (bprW k) M_ip 3 1)) hMul1_4 hMul2_4
      (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
      (Nat.le_trans (barStep_mono (W := bprW k)
        (Nat.le_trans (mulSz_mono (W := bprW k) (le_addSz (bprW k) (addSz (bprW k) M4)).1)
          (mulSz_addSz2_le_barSz (bprW k) M4))) (Nat.le_trans (hbarN 5 (by decide)) hU_V))
      hc1 hmid
    have htr2 := fmodeq_ne_trans_u (W := bprW k) (M := addSz (bprW k) M4) (a := 11) (b := 2) (U := V)
      (Nat.le_trans hΓ'_4 (le_addSz (bprW k) M4).1)
      (maxSz_mono hMP1_3 (Nat.le_trans (barSzN_le_add (bprW k) M_ip 3 1) (le_addSz (bprW k) M4).1))
      (maxSz_mono hMul2_4 (le_addSz (bprW k) M4).1)
      (maxSz_mono hMP2_3 (Nat.le_trans (barSzN_le_add (bprW k) M_ip 3 1) (le_addSz (bprW k) M4).1))
      (Nat.le_trans (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1)) (le_addSz (bprW k) M4).1)
      (Nat.le_trans (barStep_mono (W := bprW k) (mulSz_addSz2_le_barSz (bprW k) M4))
        (Nat.le_trans (hbarN 5 (by decide)) hU_V))
      htr1 (fmodeq_ne_mono hc2 (Nat.le_succ _) (le_addSz (bprW k) M4).1 (Nat.le_refl _))
    let M5 := barSzN (bprW k) 5 M_ip
    have hmod_12 : Nonempty (FModEq Γ' m (3 * bprB k + 4) M5
        (modProdConst k m (A₁ :: tail₁)) (modProdConst k m (A₂ :: tail₂))
        (bprScale (bprW k) * V)) :=
      fmodeq_ne_mono htr2 (Nat.le_refl _) (addSz2_le_barSz (bprW k) M4)
        (Nat.mul_le_mul_right V (bar_pow_le_bprScale (by decide)))
    have hlt1_raw := (frege_modProdConst_bounds (A₁ :: tail₁) hk hm2 hmk hΓ
      (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | h
        · exact hL₁ A₁ (List.getElem_mem hidx1)
        · exact hL₁ X (List.mem_of_mem_drop h))
      hM htail1_len
      (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | h
        · exact hzL₁ A₁ (List.getElem_mem hidx1)
        · exact hzL₁ X (List.mem_of_mem_drop h))).1
    have hlt2_raw := (frege_modProdConst_bounds (A₂ :: tail₂) hk hm2 hmk hΓ
      (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | h
        · exact hL₂ A₂ (List.getElem_mem hidx2)
        · exact hL₂ X (List.mem_of_mem_drop h))
      hM htail2_len
      (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | h
        · exact hzL₂ A₂ (List.getElem_mem hidx2)
        · exact hzL₂ X (List.mem_of_mem_drop h))).1
    have hsc1_V : bprScale (bprW k) * U ≤ V :=
      Nat.mul_le_mul_right U
        (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 6 by decide))
    have hrc_M5 : ruleCost M5 ≤ V :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M5).1
        (le_addSz (bprW k) _).1)) (Nat.le_trans (hbarN 5 (by decide)) hU_V)
    have hlt1 : FDerives Γ' (ltVec (modProdConst k m (A₁ :: tail₁)) (constVec (bprW k) m))
        (bprScale (bprW k) * V) :=
      (fderives_pullback (M := M5) (Nat.le_trans hΓ'_4 (barSzN_le_add (bprW k) M_ip 4 1))
        (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 5)))
        (Nat.le_trans (bSize_ltVec_addSz hMP1_3 (maxSz_mono (maxSz_constVec (bprW k) m) hM3_1))
          (Nat.le_trans (le_addSz (bprW k) _).1 (Nat.le_trans (addSz2_le_barSz (bprW k) M3)
            (barSzN_le_add (bprW k) M_ip 4 1))))
        hΓ'_Γ (hlt1_raw.mono (Nat.mul_le_mul_left _ hmp_U))).mono
        (Nat.le_trans (h3V _ _ _ hU_V hsc1_V hrc_M5)
          (Nat.mul_le_mul_right V (Nat.le_trans (Nat.le_mul_of_pos_left 3 (Nat.succ_pos (bprW k)))
            (mul_W_succ_le_bprScale (by decide)))))
    have hlt2 : FDerives Γ' (ltVec (modProdConst k m (A₂ :: tail₂)) (constVec (bprW k) m))
        (bprScale (bprW k) * V) :=
      (fderives_pullback (M := M5) (Nat.le_trans hΓ'_4 (barSzN_le_add (bprW k) M_ip 4 1))
        (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 5)))
        (Nat.le_trans (bSize_ltVec_addSz hMP2_3 (maxSz_mono (maxSz_constVec (bprW k) m) hM3_1))
          (Nat.le_trans (le_addSz (bprW k) _).1 (Nat.le_trans (addSz2_le_barSz (bprW k) M3)
            (barSzN_le_add (bprW k) M_ip 4 1))))
        hΓ'_Γ (hlt2_raw.mono (Nat.mul_le_mul_left _ hmp_U))).mono
        (Nat.le_trans (h3V _ _ _ hU_V hsc1_V hrc_M5)
          (Nat.mul_le_mul_right V (Nat.le_trans (Nat.le_mul_of_pos_left 3 (Nat.succ_pos (bprW k)))
            (mul_W_succ_le_bprScale (by decide)))))
    have heq_next : FVecEq Γ' (modProdConst k m (L₁.drop idx)) (modProdConst k m (L₂.drop idx))
        (bprScale (bprW k) ^ 8 * U) := by
      rw [hdrop1, hdrop2]
      have hbar_M5 : barStep (bprW k) (barSzN (bprW k) 1 M5) ≤ U := by
        dsimp only [M5]; rw [barSzN_add]; exact hbarN 6 (by decide)
      have huq := fmodeq_ne_unique_lt_u (W := bprW k) (M := M5) (K := 3 * bprB k + 4)
        (U := bprScale (bprW k) * V)
        (Nat.le_trans hΓ'_4 (barSzN_le_add (bprW k) M_ip 4 1))
        (maxSz_mono hMP1_3 (barSzN_le_add (bprW k) M_ip 3 2))
        (maxSz_mono hMP2_3 (barSzN_le_add (bprW k) M_ip 3 2))
        (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 2))
        (m_lt_3bprB_add hmk) (modProd_width_sub (by decide))
        hlt1 hlt2 hmod_12 (Nat.le_refl _) (Nat.le_refl _)
        (Nat.le_trans hbar_M5 (Nat.le_trans hU_V (Nat.le_mul_of_pos_left V (bprScale_pos (bprW k)))))
      exact fveceq_mono huq (scale_sq_mul_6_le_8 (bprScale (bprW k)) U)
    dsimp only [inv, idx] at heq_next ⊢
    have hpk := fveceq_pack_u (M := barSzN (bprW k) 2 M_ip) (U := bprScale (bprW k) ^ 8 * U)
      hΓ'_b2
      (maxSz_mono (hd1_sz (t + 1)) (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 1)))
      (maxSz_mono (hd2_sz (t + 1)) (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 1)))
      (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_addSz (bprW k) _).1
        (Nat.le_trans (addSz2_le_barSz (bprW k) _) (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))))
        (Nat.le_trans (hbarN 3 (by decide)) (Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 8))))
      heq_next
    exact hpk.mono (by
      rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]; exact Nat.le_refl _)
  have hchain := fderives_chain_add_lt inv hΓ hinv_sz hbase hstep L₁.length (Nat.le_refl _)
  dsimp only [inv] at hchain
  rw [Nat.sub_self, List.drop_zero, List.drop_zero] at hchain
  have hun := fveceq_unpack_u (M := M_mp) (U := U) (Nat.le_trans hΓ hM_mp)
    (maxSz_modProdConst hL₁ hM hlen) (maxSz_modProdConst hL₂ hM (by rw [← heq_len]; exact hlen))
    (Nat.le_trans (barStep_mono (W := bprW k) (modProdSz_le_bar1 k M)) (hbarN 1 (by decide))) hchain
  refine fveceq_mono hun ?_
  have hU9 : U ≤ bprScale (bprW k) ^ 9 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 9)
  have h39 : bprScale (bprW k) ^ 3 * U ≤ bprScale (bprW k) ^ 9 * U :=
    Nat.mul_le_mul_right U (bprScale_pow_le (by decide))
  have hlin : 3610 * (M + 2 * M_inv) + 7120 ≤ bprScale (bprW k) ^ 9 * U :=
    Nat.le_trans (Nat.le_trans (chain_lin_le_ruleCost (Nat.le_trans hM_inv hMinv_b2) hMinv_b2)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))
        (hbarN 2 (by decide)))) hU9
  have hstep2 : bprScale (bprW k) ^ 9 * U + 3610 * (M + 2 * M_inv) + 7120 ≤
      2 * (bprScale (bprW k) ^ 9 * U) := by
    have hg : ∀ x y z : Nat, y + z ≤ x → x + y + z ≤ 2 * x := fun _ _ _ _ => by omega
    exact hg _ _ _ hlin
  have hL_W : L₁.length ≤ bprW k := Nat.le_trans hlen (two_mul_k_le_bprW k)
  have hm1 : L₁.length * (bprScale (bprW k) ^ 9 * U + 3610 * (M + 2 * M_inv) + 7120) ≤
      (2 * (bprW k)) * (bprScale (bprW k) ^ 9 * U) := by
    calc L₁.length * _ ≤ (bprW k) * (2 * (bprScale (bprW k) ^ 9 * U)) := Nat.mul_le_mul hL_W hstep2
      _ = (2 * (bprW k)) * (bprScale (bprW k) ^ 9 * U) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (bprW k) 2]
  have hsum : bprScale (bprW k) ^ 3 * U +
      L₁.length * (bprScale (bprW k) ^ 9 * U + 3610 * (M + 2 * M_inv) + 7120) + U ≤
      (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 9 * U) := by
    have hg : ∀ n a b c x : Nat, a ≤ x → b ≤ (2 * n) * x → c ≤ x →
        a + b + c ≤ (3 * n + 4) * x := fun n _ _ _ x ha hb hc => by
      have hre : (3 * n + 4) * x = x + (2 * n) * x + x + (n + 2) * x := by
        rw [show 3 * n + 4 = 1 + 2 * n + 1 + (n + 2) by omega]
        simp only [Nat.add_mul, Nat.one_mul]
      rw [hre]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) (Nat.le_add_right _ _)
    exact hg (bprW k) _ _ _ _ h39 hm1 hU9
  calc _ ≤ (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 9 * U) := hsum
    _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 9 * U) :=
        Nat.mul_le_mul_right _ (three_W_add_four_le_bprScale (bprW k))
    _ = bprScale (bprW k) ^ 10 * U := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
    _ ≤ bprScale (bprW k) ^ 11 * U := Nat.mul_le_mul_right U (bprScale_pow_le (by decide))

/-! ## Section 2: Binary Modular Exponentiation (`modExpConst`) and Core Exponent Laws 1–4 -/

/-- `O(t)` repeated squaring `g^{2^t} mod m`. -/
def sqPowMod (g m : Nat) : Nat → Nat
  | 0 => g % m
  | t + 1 => (sqPowMod g m t * sqPowMod g m t) % m

/-- `sqPowMod g m t < m` whenever `0 < m`. -/
theorem sqPowMod_lt {g m : Nat} (hm : 0 < m) : ∀ t, sqPowMod g m t < m
  | 0 => Nat.mod_lt g hm
  | _ + 1 => Nat.mod_lt _ hm

/-- `sqPowMod g m t = g ^ (2 ^ t) % m`. -/
theorem sqPowMod_eq_pow_mod (g m : Nat) : ∀ t, sqPowMod g m t = g ^ (2 ^ t) % m
  | 0 => by simp [sqPowMod]
  | t + 1 => by
      dsimp only [sqPowMod]
      rw [sqPowMod_eq_pow_mod g m t, ← Nat.mul_mod, ← Nat.pow_add, Nat.pow_succ 2 t, Nat.mul_two]

/-- `sqPowMod g m t = powMod g (2 ^ t) m`. -/
theorem sqPowMod_eq_powMod (g m t : Nat) : sqPowMod g m t = powMod g (2 ^ t) m := by
  rw [sqPowMod_eq_pow_mod, powMod_eq_pow_mod]

/-- Single binary-expansion factor `(g^{2^t} mod m)^{e_t}` at bit position `t`. -/
def modExpFactor (k m g : Nat) (e : BVec (bprW k)) (t : Nat) : BVec (bprW k) :=
  if ht : t < bprW k then
    iteVec (e ⟨t, ht⟩) (constVec (bprW k) (sqPowMod g m t)) (oneVec (bprW k))
  else
    oneVec (bprW k)

/-- Prefix list `[F_{r-1}, ..., F_0]` of binary-expansion factors for `e` on bits `0 .. r - 1`. -/
def modExpPrefix (k m g : Nat) (e : BVec (bprW k)) : Nat → List (BVec (bprW k))
  | 0 => []
  | r + 1 => modExpFactor k m g e r :: modExpPrefix k m g e r

/-- Choice-free `NC¹` propositional binary modular exponentiation `g^e mod m` on `2 * k` bits. -/
def modExpConst (k m g : Nat) (e : BVec (bprW k)) : BVec (bprW k) :=
  modProdConst k m (modExpPrefix k m g e (2 * k))

/-- Formula size bound on `modExpConst k m g e`. -/
def modExpSz (k M : Nat) : Nat := modProdSz k (addSz (bprW k) M)

/-- Uniform proof-cost unit for `modExpConst k m g e`. -/
def modExpUnit (k M : Nat) : Nat :=
  modProdUnit k (addSz (bprW k) M) (ruleCost7 (addSz (bprW k) M))

/-- `M ≤ modExpSz k M`. -/
theorem le_modExpSz (k M : Nat) (hM : 1 ≤ M) : M ≤ modExpSz k M :=
  Nat.le_trans (le_addSz (bprW k) M).1 (le_modProdSz k (addSz (bprW k) M) (Nat.le_trans hM (le_addSz (bprW k) M).1))

/-- `modExpSz k M ≤ barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) M))`. -/
theorem modExpSz_le_bar1 (k M : Nat) :
    modExpSz k M ≤ barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) M)) :=
  modProdSz_le_bar1 k (addSz (bprW k) M)

/-- Exact length `(modExpPrefix k m g e r).length = r`. -/
theorem length_modExpPrefix (k m g : Nat) (e : BVec (bprW k)) :
    ∀ r, (modExpPrefix k m g e r).length = r
  | 0 => rfl
  | r + 1 => by simp [modExpPrefix, length_modExpPrefix k m g e r]

/-- Formula size bound `(modExpFactor k m g e t).maxSz (addSz (bprW k) M)`. -/
theorem maxSz_modExpFactor {k M m g : Nat} {e : BVec (bprW k)}
    (he : e.maxSz M) (hM : 1 ≤ M) (t : Nat) :
    (modExpFactor k m g e t).maxSz (addSz (bprW k) M) := by
  dsimp only [modExpFactor]
  rcases Nat.lt_or_ge t (bprW k) with ht | hge
  · rw [dite_pos_cf ht]
    exact maxSz_mono (maxSz_iteVec (he ⟨t, ht⟩)
      (maxSz_mono (maxSz_constVec (bprW k) _) hM) (maxSz_mono (maxSz_constVec (bprW k) 1) hM))
      (Nat.le_trans (Nat.le_succ (4 * M + 4)) (four_add_five_le_addSz (bprW k) M))
  · rw [dite_neg_cf (Nat.not_lt.mpr hge)]
    exact maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM (le_addSz (bprW k) M).1)

/-- Every element of `modExpPrefix k m g e r` has `maxSz (addSz (bprW k) M)`. -/
theorem maxSz_modExpPrefix {k M m g : Nat} {e : BVec (bprW k)} (he : e.maxSz M) (hM : 1 ≤ M) :
    ∀ {r : Nat} {X : BVec (bprW k)}, X ∈ modExpPrefix k m g e r → X.maxSz (addSz (bprW k) M) := by
  intro r
  induction r with
  | zero => intro _ h; exact False.elim (List.not_mem_nil h)
  | succ r ih =>
      intro X h
      rcases List.mem_cons.mp h with rfl | hm
      · exact maxSz_modExpFactor he hM r
      · exact ih hm

/-- Formula size bound `(modExpConst k m g e).maxSz (modExpSz k M)`. -/
theorem maxSz_modExpConst {k M m g : Nat} {e : BVec (bprW k)} (he : e.maxSz M) (hM : 1 ≤ M) :
    (modExpConst k m g e).maxSz (modExpSz k M) :=
  maxSz_modProdConst (fun _ h => maxSz_modExpPrefix he hM h)
    (Nat.le_trans hM (le_addSz (bprW k) M).1) (by rw [length_modExpPrefix]; exact Nat.le_refl _)

attribute [irreducible] modExpSz

/-- Multiplexer simplification `iteVec c A B = A` when `Γ ⊢ c ↔ ⊤`. -/
theorem frege_iteVec_true {W M S : Nat} {Γ c : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hc : c.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (ht : FDerives Γ (c.iff .top) S) :
    FVecEq Γ (iteVec c A B) A (S + ruleCost7 M) := fun j => by
  let σ : Nat → BForm := fun | 0 => c | 1 => A j | 2 => B j | _ => .bot
  let T : BForm := .imp (BForm.iff (.var 0) .top) (BForm.iff (iteForm (.var 0) (.var 1) (.var 2)) (.var 1))
  have hp : FProves (.imp (c.iff .top) ((iteForm c (A j) (B j)).iff (A j))) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 3 M σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact hc | 1 => exact hA j | 2 => exact hB j
        | _ + 3 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, iteForm, BForm.bEval, BForm.bEval_iff]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  refine (fderives_apply1 hp ht).mono ?_
  have ha := hA j; have hb := hB j; have hi := bSize_iteForm c (A j) (B j)
  have hrc : 10 ^ 10 * (M + 1) + 12 * (Γ.bSize + (c.iff .top).bSize +
      ((iteForm c (A j) (B j)).iff (A j)).bSize) + 25 ≤ ruleCost7 M := by
    dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hi ⊢; omega
  have hg : ∀ s x y z r : Nat, x + y + z ≤ r → s + x + y + z ≤ s + r := fun _ _ _ _ _ _ => by omega
  exact hg S _ _ _ _ hrc

/-- Multiplexer simplification `iteVec c A B = B` when `Γ ⊢ c ↔ ⊥`. -/
theorem frege_iteVec_false {W M S : Nat} {Γ c : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hc : c.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (hf : FDerives Γ (c.iff .bot) S) :
    FVecEq Γ (iteVec c A B) B (S + ruleCost7 M) := fun j => by
  let σ : Nat → BForm := fun | 0 => c | 1 => A j | 2 => B j | _ => .bot
  let T : BForm := .imp (BForm.iff (.var 0) .bot) (BForm.iff (iteForm (.var 0) (.var 1) (.var 2)) (.var 2))
  have hp : FProves (.imp (c.iff .bot) ((iteForm c (A j) (B j)).iff (B j))) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 3 M σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact hc | 1 => exact hA j | 2 => exact hB j
        | _ + 3 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, iteForm, BForm.bEval, BForm.bEval_iff]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  refine (fderives_apply1 hp hf).mono ?_
  have ha := hA j; have hb := hB j; have hi := bSize_iteForm c (A j) (B j)
  have hrc : 10 ^ 10 * (M + 1) + 12 * (Γ.bSize + (c.iff .bot).bSize +
      ((iteForm c (A j) (B j)).iff (B j)).bSize) + 25 ≤ ruleCost7 M := by
    dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hi ⊢; omega
  have hg : ∀ s x y z r : Nat, x + y + z ≤ r → s + x + y + z ≤ s + r := fun _ _ _ _ _ _ => by omega
  exact hg S _ _ _ _ hrc

/-- Every `iteVec c (constVec (bprW k) a) (oneVec (bprW k))` with `a < 2 ^ k` satisfies `ZeroAbove ... k`. -/
theorem zeroAbove_iteVec_const {k M a : Nat} {Γ c : BForm}
    (hk : 1 ≤ k) (hak : a < 2 ^ k) (hΓ : Γ.bSize ≤ M) (hc : c.bSize ≤ M) :
    ZeroAbove Γ (iteVec c (constVec (bprW k) a) (oneVec (bprW k))) k (ruleCost7 M) := by
  have h1k : 1 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (two_pow_le_two_pow hk)
  intro j hkj
  dsimp only [iteVec, constVec, oneVec]
  have ha_lt : a < 2 ^ j.1 := Nat.lt_of_lt_of_le hak (two_pow_le_two_pow hkj)
  have h1_lt : 1 < 2 ^ j.1 := Nat.lt_of_lt_of_le h1k (two_pow_le_two_pow hkj)
  have htb1 : a.testBit j.1 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ha_lt]; decide
  have htb2 : (1 : Nat).testBit j.1 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h1_lt]; decide
  rw [htb1, htb2, ite_neg_cf (by decide : ¬ (false = true))]
  let σ : Nat → BForm := fun | 0 => c | _ => .bot
  let T : BForm := (iteForm (.var 0) .bot .bot).iff .bot
  have htaut : FProves ((iteForm c .bot .bot).iff .bot) (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 1 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hc | _ + 1 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, iteForm, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
  refine (fderives_weaken Γ htaut).mono ?_
  have hite := bSize_iteForm c .bot .bot
  dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hite ⊢; omega

/-- Every `modExpFactor k m g e t` satisfies `ZeroAbove Γ ... k` unconditionally (`m ≤ 2 ^ k`). -/
theorem zeroAbove_modExpFactor {k M m g : Nat} {Γ : BForm} {e : BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he : e.maxSz M) (_hM : 1 ≤ M) (t : Nat) :
    ZeroAbove Γ (modExpFactor k m g e t) k (ruleCost7 (addSz (bprW k) M)) := by
  let M1 := addSz (bprW k) M
  have hM_M1 : M ≤ M1 := (le_addSz (bprW k) M).1
  have h1k : 1 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (two_pow_le_two_pow hk)
  dsimp only [modExpFactor]
  rcases Nat.lt_or_ge t (bprW k) with ht | hge
  · rw [dite_pos_cf ht]
    exact zeroAbove_iteVec_const hk (Nat.lt_of_lt_of_le (sqPowMod_lt (by omega) t) hmk)
      (Nat.le_trans hΓ hM_M1) (Nat.le_trans (he ⟨t, ht⟩) hM_M1)
  · rw [dite_neg_cf (Nat.not_lt.mpr hge)]
    intro j hkj
    refine (zeroAbove_constVec (Nat.le_trans hΓ hM_M1) 1 k h1k j hkj).mono ?_
    exact ruleCost_le_ruleCost7 M1

/-- Every element of `modExpPrefix k m g e r` satisfies `ZeroAbove Γ ... k`. -/
theorem zeroAbove_modExpPrefix {k M m g : Nat} {Γ : BForm} {e : BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he : e.maxSz M) (hM : 1 ≤ M) :
    ∀ {r : Nat} {X : BVec (bprW k)}, X ∈ modExpPrefix k m g e r →
      ZeroAbove Γ X k (ruleCost7 (addSz (bprW k) M)) := by
  intro r
  induction r with
  | zero => intro _ h; exact False.elim (List.not_mem_nil h)
  | succ r ih =>
      intro X h
      rcases List.mem_cons.mp h with rfl | hm
      · exact zeroAbove_modExpFactor hk hm2 hmk hΓ he hM r
      · exact ih hm

/-- **Core Exponent Law 1 (`frege_modExpConst_lt`):** `modExpConst k m g e < m` and `ZeroAbove ... k`. -/
theorem frege_modExpConst_lt {k M m g : Nat} {Γ : BForm} (e : BVec (bprW k))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he : e.maxSz M) (hM : 1 ≤ M) :
    FDerives Γ (ltVec (modExpConst k m g e) (constVec (bprW k) m)) (bprScale (bprW k) * modExpUnit k M) ∧
    ZeroAbove Γ (modExpConst k m g e) k (bprScale (bprW k) * modExpUnit k M) := by
  exact frege_modProdConst_bounds (M := addSz (bprW k) M) (S₀ := ruleCost7 (addSz (bprW k) M))
    (modExpPrefix k m g e (2 * k)) hk hm2 hmk
    (Nat.le_trans hΓ (le_addSz (bprW k) M).1) (fun _ h => maxSz_modExpPrefix he hM h)
    (Nat.le_trans hM (le_addSz (bprW k) M).1) (by rw [length_modExpPrefix]; exact Nat.le_refl _)
    (fun _ h => zeroAbove_modExpPrefix hk hm2 hmk hΓ he hM h)

/-- **Core Exponent Law 4 (`frege_modExpConst_congr`):** exponent congruence
`FVecEq Γ e₁ e₂ S → FVecEq Γ (modExpConst k m g e₁) (modExpConst k m g e₂)`. -/
theorem frege_modExpConst_congr {k M S m g : Nat} {Γ : BForm} (e₁ e₂ : BVec (bprW k))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he₁ : e₁.maxSz M) (he₂ : e₂.maxSz M) (hM : 1 ≤ M)
    (heq : FVecEq Γ e₁ e₂ S) :
    FVecEq Γ (modExpConst k m g e₁) (modExpConst k m g e₂)
      (bprScale (bprW k) ^ 11 * (modExpUnit k M + (S + ruleCost7 (addSz (bprW k) M)))) := by
  let M1 := addSz (bprW k) M
  have hM_M1 : M ≤ M1 := (le_addSz (bprW k) M).1
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hfac_cong : ∀ r, FVecEq Γ (modExpFactor k m g e₁ r) (modExpFactor k m g e₂ r)
      (S + ruleCost7 M1) := fun r j => by
    dsimp only [modExpFactor]
    rcases Nat.lt_or_ge r (bprW k) with hr | hge
    · rw [dite_pos_cf hr, dite_pos_cf hr]
      dsimp only [iteVec]
      let A := constVec (bprW k) (sqPowMod g m r) j
      let B := oneVec (bprW k) j
      let σ : Nat → BForm := fun | 0 => e₁ ⟨r, hr⟩ | 1 => e₂ ⟨r, hr⟩ | 2 => A | 3 => B | _ => .bot
      let T : BForm := .imp (BForm.iff (.var 0) (.var 1))
        (BForm.iff (iteForm (.var 0) (.var 2) (.var 3)) (iteForm (.var 1) (.var 2) (.var 3)))
      have ht : FProves (.imp ((e₁ ⟨r, hr⟩).iff (e₂ ⟨r, hr⟩))
          ((iteForm (e₁ ⟨r, hr⟩) A B).iff (iteForm (e₂ ⟨r, hr⟩) A B))) (10 ^ 10 * (M1 + 1)) :=
        fproves_of_small_taut 4 M1 σ T (by decide) (by decide)
          (fun i hi => by
            match i with
            | 0 => exact Nat.le_trans (he₁ _) hM_M1 | 1 => exact Nat.le_trans (he₂ _) hM_M1
            | 2 => exact Nat.le_trans (maxSz_constVec (bprW k) _ j) hM1_1
            | 3 => exact Nat.le_trans (maxSz_constVec (bprW k) 1 j) hM1_1
            | _ + 4 => exact False.elim (by omega))
          (varsLt_of_bool T (by decide))
          (fun v => by
            simp only [T, iteForm, BForm.bEval, BForm.bEval_iff]
            cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl)
      refine (fderives_apply1 ht (heq ⟨r, hr⟩)).mono ?_
      have h1 := Nat.le_trans (he₁ ⟨r, hr⟩) hM_M1
      have h2 := Nat.le_trans (he₂ ⟨r, hr⟩) hM_M1
      have hA : A.bSize ≤ 1 := maxSz_constVec (bprW k) _ j
      have hB : B.bSize ≤ 1 := maxSz_constVec (bprW k) 1 j
      have hΓ1 := Nat.le_trans hΓ hM_M1
      have hi1 := bSize_iteForm (e₁ ⟨r, hr⟩) A B
      have hi2 := bSize_iteForm (e₂ ⟨r, hr⟩) A B
      have hrc : 10 ^ 10 * (M1 + 1) + 12 * (Γ.bSize + ((e₁ ⟨r, hr⟩).iff (e₂ ⟨r, hr⟩)).bSize +
          ((iteForm (e₁ ⟨r, hr⟩) A B).iff (iteForm (e₂ ⟨r, hr⟩) A B)).bSize) + 25 ≤ ruleCost7 M1 := by
        dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hi1 hi2 ⊢; omega
      have hg : ∀ s a b c rc : Nat, a + b + c ≤ rc → s + a + b + c ≤ s + rc :=
        fun _ _ _ _ _ _ => by omega
      exact hg S _ _ _ _ hrc
    · rw [dite_neg_cf (Nat.not_lt.mpr hge), dite_neg_cf (Nat.not_lt.mpr hge)]
      refine (fveceq_refl Γ (oneVec (bprW k)) (Nat.le_trans hΓ hM_M1)
        (maxSz_mono (maxSz_constVec (bprW k) 1) hM1_1) j).mono ?_
      exact Nat.le_trans (ruleCost_le_ruleCost7 M1) (Nat.le_add_left _ S)
  have hget_eq : ∀ n i (hi₁ : i < (modExpPrefix k m g e₁ n).length)
      (hi₂ : i < (modExpPrefix k m g e₂ n).length),
      FVecEq Γ (modExpPrefix k m g e₁ n)[i] (modExpPrefix k m g e₂ n)[i] (S + ruleCost7 M1) := by
    intro n
    induction n with
    | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
    | succ r ih =>
        intro i hi₁ hi₂
        cases i with
        | zero => exact hfac_cong r
        | succ i' =>
            exact ih i' (by simp [modExpPrefix] at hi₁; exact hi₁) (by simp [modExpPrefix] at hi₂; exact hi₂)
  exact frege_modProdConst_cong (M := M1) (S₀ := ruleCost7 M1) (S_eq := S + ruleCost7 M1)
    (modExpPrefix k m g e₁ (2 * k)) (modExpPrefix k m g e₂ (2 * k))
    hk hm2 hmk (Nat.le_trans hΓ hM_M1)
    (fun _ h => maxSz_modExpPrefix he₁ hM h) (fun _ h => maxSz_modExpPrefix he₂ hM h) hM1_1
    (by rw [length_modExpPrefix, length_modExpPrefix]) (by rw [length_modExpPrefix]; exact Nat.le_refl _)
    (fun _ h => zeroAbove_modExpPrefix hk hm2 hmk hΓ he₁ hM h)
    (fun _ h => zeroAbove_modExpPrefix hk hm2 hmk hΓ he₂ hM h)
    (hget_eq (2 * k))

/-- Helper: `modProdConst k m (oneVec :: L) = constVec (bprW k) c` whenever `modProdConst k m L = constVec c`
and `c < m`. -/
private theorem modProdConst_cons_unit_step {k M S₀ m c U : Nat} {Γ Γ' : BForm}
    {F : BVec (bprW k)} {L : List (BVec (bprW k))}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hcm : c < m)
    (hΓ : Γ.bSize ≤ M) (hF : F.maxSz M) (hL : ∀ X ∈ L, X.maxSz M) (hM : 1 ≤ M)
    (hlen : L.length + 1 ≤ 2 * k)
    (hzF : ZeroAbove Γ F k S₀) (hzL : ∀ X ∈ L, ZeroAbove Γ X k S₀)
    (hΓ'_b2 : Γ'.bSize ≤ barSzN (bprW k) 2 (intProdSz k M))
    (hpb : FDerives Γ' Γ U)
    (hmp_U : modProdUnit k M S₀ ≤ U)
    (hF_one : FVecEq Γ' F (oneVec (bprW k)) U)
    (hL_c : FVecEq Γ' (modProdConst k m L) (constVec (bprW k) c) (2 * U)) :
    FVecEq Γ' (modProdConst k m (F :: L)) (constVec (bprW k) c) (bprScale (bprW k) ^ 8 * U) := by
  let M_ip := intProdSz k M
  have hM_ip : M ≤ M_ip := le_intProdSz k M hM
  have hMip_1 : 1 ≤ M_ip := Nat.le_trans hM hM_ip
  have hbar12 : barStep (bprW k) (barSzN (bprW k) 12 M_ip) ≤ U := Nat.le_trans (Nat.le_add_left _ _) hmp_U
  have hbarN : ∀ n ≤ 12, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (W := bprW k) (by
      have h := barSzN_le_add (bprW k) M_ip n (12 - n)
      rw [show n + (12 - n) = 12 by omega] at h; exact h)) hbar12
  let M3 := barSzN (bprW k) 3 M_ip
  let M4 := barSzN (bprW k) 4 M_ip
  have hΓ'_3 : Γ'.bSize ≤ M3 := Nat.le_trans hΓ'_b2 (barSzN_le_add (bprW k) M_ip 2 1)
  have hΓ'_4 : Γ'.bSize ≤ M4 := Nat.le_trans hΓ'_3 (barSzN_le_add (bprW k) M_ip 3 1)
  have hM3_1 : 1 ≤ M3 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 3)
  have hF_3 : F.maxSz M3 := maxSz_mono hF (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 3))
  have h1_3 : (oneVec (bprW k)).maxSz M3 := maxSz_mono (maxSz_constVec (bprW k) 1) hM3_1
  have hc_3 : (constVec (bprW k) c).maxSz M3 := maxSz_mono (maxSz_constVec (bprW k) c) hM3_1
  have hPL_3 : (modProdConst k m L).maxSz M3 :=
    maxSz_mono (maxSz_modProdConst hL hM (Nat.le_of_succ_le hlen))
      (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 2))
  have hmul_1 : FVecEq Γ' (mulVecW F (modProdConst k m L))
      (mulVecW (oneVec (bprW k)) (constVec (bprW k) c)) (((bprW k) + 16) ^ 5 * U) :=
    frege_mulVecW_cong_pow (M := M3) (a := 0) (b := 1) (U := U)
      hΓ'_3 hF_3 h1_3 hPL_3 hc_3 hM3_1
      (Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M3).1) (hbarN 3 (by decide)))
      (fveceq_mono hF_one (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl U))
      (fveceq_mono hL_c (Nat.mul_le_mul_right U (c_le_bar_pow1 (bprW k) (by decide))))
  have hmul_2 : FVecEq Γ' (mulVecW (oneVec (bprW k)) (constVec (bprW k) c))
      (constVec (bprW k) c) (2 * U) :=
    fveceq_mono (frege_mulVecW_oneL hΓ'_3 hc_3 hM3_1)
      (Nat.mul_le_mul_left 2 (Nat.le_trans (ringStep_le_barStep (le_barSz (bprW k) M3).1) (hbarN 3 (by decide))))
  have hmul_eq : FVecEq Γ' (mulVecW F (modProdConst k m L)) (constVec (bprW k) c)
      (bprScale (bprW k) * U) := by
    have htr := fveceq_trans (M := M4) hΓ'_4
      (maxSz_mono (maxSz_mulVecW_simple hF_3 hPL_3) (mulSz_le_barSz (bprW k) M3))
      (maxSz_mono (maxSz_mulVecW_simple h1_3 hc_3) (mulSz_le_barSz (bprW k) M3))
      (maxSz_mono hc_3 (barSzN_le_add (bprW k) M_ip 3 1))
      hmul_1 hmul_2
    refine fveceq_mono htr ?_
    have hrc4 : ruleCost M4 ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M4).1
        (le_addSz (bprW k) _).1)) (hbarN 4 (by decide))
    have hU5 : U ≤ ((bprW k) + 16) ^ 5 * U := Nat.le_mul_of_pos_left U (bar_pow_pos (bprW k) 5)
    have hsum : ((bprW k) + 16) ^ 5 * U + 2 * U + ruleCost M4 ≤ 4 * ((bprW k) + 16) ^ 5 * U := by
      have hg : ∀ x a b : Nat, a ≤ x → b ≤ x → x + 2 * a + b ≤ 4 * x := fun _ _ _ _ _ => by omega
      have hs := hg _ U _ hU5 (Nat.le_trans hrc4 hU5)
      rw [← Nat.mul_assoc 4] at hs; exact hs
    exact Nat.le_trans hsum (Nat.le_trans (small_mul_pow_le (a := 5) (c := 4) (by decide))
      (Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide))))
  let V := bprScale (bprW k) ^ 6 * U
  have hU_V : U ≤ V := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 6)
  have hc_raw := frege_modProdConst_cons_ne F L hk hm2 hmk hΓ hF hL hM hlen hzF hzL
  have hMP_3 : (modProdConst k m (F :: L)).maxSz M3 :=
    maxSz_mono (maxSz_modProdConst (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | h; exact hF; exact hL X h) hM hlen)
      (Nat.le_trans (modProdSz_le_bar1 k M) (barSzN_le_add (bprW k) M_ip 1 2))
  have hMul_4 : (mulVecW F (modProdConst k m L)).maxSz M4 :=
    maxSz_mono (maxSz_mulVecW_simple hF_3 hPL_3) (mulSz_le_barSz (bprW k) M3)
  have hrc_pb4 : ruleCost (4 * addSz (bprW k) (mulSz (bprW k) M4) + 5) ≤ V :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (four_add_five_le_addSz (bprW k) _)
      (Nat.le_trans (addSz2_mulSz_le_barSz (bprW k) M4)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))))
      (Nat.le_trans (hbarN 5 (by decide)) hU_V)
  have h3V : ∀ a b d : Nat, a ≤ V → b ≤ V → d ≤ V → a + b + d ≤ 3 * V :=
    fun _ _ _ _ _ _ => by omega
  have hmod1 : Nonempty (FModEq Γ' m (3 * bprB k + 2) M4 (modProdConst k m (F :: L))
      (mulVecW F (modProdConst k m L)) (((bprW k) + 16) ^ 1 * V)) :=
    fmodeq_ne_mono (fmodeq_ne_pullback (M := M4) hΓ'_4
      (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 4)))
      (maxSz_mono hMP_3 (barSzN_le_add (bprW k) M_ip 3 1)) hMul_4
      (barSzN_le_add (bprW k) M_ip 3 1) (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
      hpb (fmodeq_ne_mono hc_raw (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_left _ hmp_U)))
      (Nat.le_refl _) (barSzN_le_add (bprW k) M_ip 3 1)
      (Nat.le_trans (h3V _ _ _ hU_V (Nat.le_refl V) hrc_pb4)
        (Nat.mul_le_mul_right V (c_le_bar_pow1 (bprW k) (by decide))))
  have hmod2 : Nonempty (FModEq Γ' m (3 * bprB k + 2) M4 (mulVecW F (modProdConst k m L))
      (constVec (bprW k) c) (((bprW k) + 16) ^ 2 * V)) :=
    fmodeq_ne_mono (fmodeq_ne_of_fveceq_u (W := bprW k) (M := M4) (m := m) (K := 0) (a := 0) (U := V)
      hΓ'_4 hMul_4 (maxSz_mono hc_3 (barSzN_le_add (bprW k) M_ip 3 1))
      (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M4)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
        (Nat.le_trans (hbarN 5 (by decide)) hU_V))
      (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M4)
        (le_addSz (bprW k) _).1)) (Nat.le_trans (hbarN 4 (by decide)) hU_V))
      (fveceq_mono hmul_eq (by
        rw [Nat.pow_zero, Nat.one_mul]
        exact Nat.mul_le_mul_right U
          (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 6 by decide)))))
      (Nat.zero_le _) (Nat.le_refl M4) (Nat.le_refl _)
  have htr_mod := fmodeq_ne_trans_u (W := bprW k) (M := M4) (a := 1) (b := 2) (U := V)
    hΓ'_4 (maxSz_mono hMP_3 (barSzN_le_add (bprW k) M_ip 3 1)) hMul_4
    (maxSz_mono hc_3 (barSzN_le_add (bprW k) M_ip 3 1))
    (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
    (Nat.le_trans (barStep_mono (W := bprW k)
      (Nat.le_trans (mulSz_mono (W := bprW k) (le_addSz (bprW k) (addSz (bprW k) M4)).1)
        (mulSz_addSz2_le_barSz (bprW k) M4))) (Nat.le_trans (hbarN 5 (by decide)) hU_V))
    hmod1 hmod2
  let M5 := barSzN (bprW k) 5 M_ip
  have hmod_5 : Nonempty (FModEq Γ' m (3 * bprB k + 3) M5 (modProdConst k m (F :: L))
      (constVec (bprW k) c) (bprScale (bprW k) * V)) :=
    fmodeq_ne_mono htr_mod (Nat.le_refl _)
      (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M4))
      (Nat.mul_le_mul_right V (bar_pow_le_bprScale (by decide)))
  have hlt1_raw := (frege_modProdConst_bounds (F :: L) hk hm2 hmk hΓ
    (fun X hX => by rcases List.mem_cons.mp hX with rfl | h; exact hF; exact hL X h) hM hlen
    (fun X hX => by rcases List.mem_cons.mp hX with rfl | h; exact hzF; exact hzL X h)).1
  have hsc1_V : bprScale (bprW k) * U ≤ V :=
    Nat.mul_le_mul_right U
      (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 6 by decide))
  have hrc_M5 : ruleCost M5 ≤ V :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M5).1
      (le_addSz (bprW k) _).1)) (Nat.le_trans (hbarN 5 (by decide)) hU_V)
  have hlt1 : FDerives Γ' (ltVec (modProdConst k m (F :: L)) (constVec (bprW k) m))
      (bprScale (bprW k) * V) :=
    (fderives_pullback (M := M5) (Nat.le_trans hΓ'_4 (barSzN_le_add (bprW k) M_ip 4 1))
      (Nat.le_trans hΓ (Nat.le_trans hM_ip (barSzN_le_add (bprW k) M_ip 0 5)))
      (Nat.le_trans (bSize_ltVec_addSz hMP_3 (maxSz_mono (maxSz_constVec (bprW k) m) hM3_1))
        (Nat.le_trans (le_addSz (bprW k) _).1 (Nat.le_trans (addSz2_le_barSz (bprW k) M3)
          (barSzN_le_add (bprW k) M_ip 4 1))))
      hpb (hlt1_raw.mono (Nat.mul_le_mul_left _ hmp_U))).mono
      (Nat.le_trans (h3V _ _ _ hU_V hsc1_V hrc_M5)
        (Nat.mul_le_mul_right V (Nat.le_trans (Nat.le_mul_of_pos_left 3 (Nat.succ_pos (bprW k)))
          (mul_W_succ_le_bprScale (by decide)))))
  have hlt2 : FDerives Γ' (ltVec (constVec (bprW k) c) (constVec (bprW k) m))
      (bprScale (bprW k) * V) := by
    have hraw := frege_ltVec_constVec_true hΓ'_3 hM3_1 hcm (m_lt_two_pow_bprW hmk)
    exact hraw.mono (Nat.le_trans (constCost_le_barStep
      (Nat.le_trans (PNP.BonetPitassiRazModExpLaws.orderBound_le_addSz (bprW k) M3)
        (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M3))))
      (Nat.le_trans (hbarN 3 (by decide)) (Nat.le_trans hU_V (Nat.le_mul_of_pos_left V (bprScale_pos (bprW k))))))
  have hbar_M5 : barStep (bprW k) (barSzN (bprW k) 1 M5) ≤ U := by
    dsimp only [M5]; rw [barSzN_add]; exact hbarN 6 (by decide)
  have huq := fmodeq_ne_unique_lt_u (W := bprW k) (M := M5) (K := 3 * bprB k + 3)
    (U := bprScale (bprW k) * V)
    (Nat.le_trans hΓ'_4 (barSzN_le_add (bprW k) M_ip 4 1))
    (maxSz_mono hMP_3 (barSzN_le_add (bprW k) M_ip 3 2))
    (maxSz_mono hc_3 (barSzN_le_add (bprW k) M_ip 3 2))
    (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 2))
    (m_lt_3bprB_add hmk) (modProd_width_sub (by decide))
    hlt1 hlt2 hmod_5 (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_trans hbar_M5 (Nat.le_trans hU_V (Nat.le_mul_of_pos_left V (bprScale_pos (bprW k)))))
  exact fveceq_mono huq (scale_sq_mul_6_le_8 (bprScale (bprW k)) U)

/-- Zero-exponent evaluation on `zeroVec (bprW k)`: `modExpConst k m g (zeroVec (bprW k)) = 1`. -/
theorem frege_modExpConst_zeroVec {k M m g : Nat} {Γ : BForm}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) :
    FVecEq Γ (modExpConst k m g (zeroVec (bprW k))) (oneVec (bprW k))
      (bprScale (bprW k) ^ 11 * modExpUnit k M) := by
  let U := modExpUnit k M
  let M1 := addSz (bprW k) M
  let M_ip := intProdSz k M1
  let M_mp := modProdSz k M1
  let M_inv := addSz (bprW k) M_mp
  have hM_M1 : M ≤ M1 := (le_addSz (bprW k) M).1
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hM1_ip : M1 ≤ M_ip := le_intProdSz k M1 hM1_1
  have hM1_mp : M1 ≤ M_mp := le_modProdSz k M1 hM1_1
  have hM_mp : M ≤ M_mp := Nat.le_trans hM_M1 hM1_mp
  have hM_inv : M ≤ M_inv := Nat.le_trans hM_mp (le_addSz (bprW k) M_mp).1
  have hMinv_b2 : M_inv ≤ barSzN (bprW k) 2 M_ip :=
    Nat.le_trans (addSz_mono (W := bprW k) (modProdSz_le_bar1 k M1))
      (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) _))
  have hbar12 : barStep (bprW k) (barSzN (bprW k) 12 M_ip) ≤ U := Nat.le_add_left _ _
  have hbarN : ∀ n ≤ 12, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (W := bprW k) (by
      have h := barSzN_le_add (bprW k) M_ip n (12 - n)
      rw [show n + (12 - n) = 12 by omega] at h; exact h)) hbar12
  have hz_sz : (zeroVec (bprW k)).maxSz M := maxSz_mono (maxSz_zeroVec (bprW k)) hM
  let inv : Nat → BForm := fun r =>
    vecEqForm (modProdConst k m (modExpPrefix k m g (zeroVec (bprW k)) r)) (oneVec (bprW k))
  have hp_sz : ∀ r ≤ 2 * k,
      (modProdConst k m (modExpPrefix k m g (zeroVec (bprW k)) r)).maxSz M_mp := fun r hr =>
    maxSz_modProdConst (fun _ h => maxSz_modExpPrefix hz_sz hM h) hM1_1 (by rw [length_modExpPrefix]; exact hr)
  have hinv_sz : ∀ r ≤ 2 * k, (inv r).bSize ≤ M_inv := fun r hr =>
    bSize_vecEqForm_le (hp_sz r hr) (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM hM_mp))
  have hbase : FDerives Γ (inv 0) (bprScale (bprW k) ^ 3 * U) := by
    have hpk := fveceq_pack_u (M := M_mp) (U := bprScale (bprW k) * U) (Nat.le_trans hΓ hM_mp)
      (hp_sz 0 (Nat.zero_le _)) (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM hM_mp))
      (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hMinv_b2
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
        (Nat.le_trans (hbarN 2 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
      (frege_modProdConst_nil (M := M1) (S₀ := ruleCost7 M1) hk hm2 hmk (Nat.le_trans hΓ hM_M1) hM1_1)
    refine hpk.mono ?_
    rw [← Nat.mul_assoc, ← Nat.pow_two (bprScale (bprW k))]
    exact Nat.mul_le_mul_right U (bprScale_pow_le (by decide))
  have hstep : ∀ r < 2 * k, FDerives (Γ.and (inv r)) (inv (r + 1)) (bprScale (bprW k) ^ 9 * U) := by
    intro r hr
    let Γ' := Γ.and (inv r)
    let M3 := barSzN (bprW k) 3 M_ip
    have hΓ'_b2 : Γ'.bSize ≤ barSzN (bprW k) 2 M_ip :=
      Nat.le_trans (bSize_and_le_addSz (Nat.le_trans hΓ hM_inv) (hinv_sz r (Nat.le_of_lt hr)))
        (Nat.le_trans (addSz_mono (W := bprW k) (addSz_mono (W := bprW k) (modProdSz_le_bar1 k M1)))
          (addSz2_le_barSz (bprW k) _))
    have hΓ'_3 : Γ'.bSize ≤ M3 := Nat.le_trans hΓ'_b2 (barSzN_le_add (bprW k) M_ip 2 1)
    have hM3_1 : 1 ≤ M3 := Nat.le_trans hM1_1 (Nat.le_trans hM1_ip (barSzN_le_add (bprW k) M_ip 0 3))
    have hrc_b3 : ruleCost M3 ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M3).1 (le_addSz (bprW k) _).1))
        (hbarN 3 (by decide))
    have hΓ'_Γ : FDerives Γ' Γ U := (andEL_cost_le hΓ'_3).mono hrc_b3
    have hΓ'_inv : FDerives Γ' (inv r) U := (andER_cost_le hΓ'_3).mono hrc_b3
    have hL_1 : FVecEq Γ' (modProdConst k m (modExpPrefix k m g (zeroVec (bprW k)) r))
        (oneVec (bprW k)) (2 * U) := by
      have hun := fveceq_unpack_u (M := barSzN (bprW k) 2 M_ip) (U := U) hΓ'_b2
        (maxSz_mono (hp_sz r (Nat.le_of_lt hr))
          (Nat.le_trans (modProdSz_le_bar1 k M1) (barSzN_le_add (bprW k) M_ip 1 1)))
        (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM1_1
          (Nat.le_trans hM1_ip (barSzN_le_add (bprW k) M_ip 0 2))))
        (hbarN 2 (by decide)) hΓ'_inv
      exact fveceq_mono hun (Nat.le_of_eq (Nat.two_mul U).symm)
    have hrW : r < bprW k := Nat.lt_trans hr (two_mul_k_lt_bprW k)
    have hF_one : FVecEq Γ' (modExpFactor k m g (zeroVec (bprW k)) r) (oneVec (bprW k)) U := by
      dsimp only [modExpFactor]
      rw [dite_pos_cf hrW]
      have hbot : FDerives Γ' (((zeroVec (bprW k)) ⟨r, hrW⟩).iff .bot) (ruleCost M3) :=
        zeroAbove_zeroVec hΓ'_3 ⟨r, hrW⟩ (Nat.zero_le _)
      have hite := frege_iteVec_false (M := M3) hΓ'_3 (by dsimp only [zeroVec, BForm.bSize]; exact hM3_1)
        (maxSz_mono (maxSz_constVec (bprW k) (sqPowMod g m r)) hM3_1)
        (maxSz_mono (maxSz_constVec (bprW k) 1) hM3_1) hbot
      refine fveceq_mono hite ?_
      have hrc7_3 : ruleCost7 (orderBound (bprW k) M3) ≤ U :=
        Nat.le_trans (ruleCost7_orderBound_le_barStep
          (Nat.le_trans (le_barSz (bprW k) M3).1 (le_addSz (bprW k) _).1)) (hbarN 3 (by decide))
      exact Nat.le_trans (rc_add_rc7_le_ob (bprW k) M3) hrc7_3
    have hnext := modProdConst_cons_unit_step (M := M1) (S₀ := ruleCost7 M1) (c := 1) (U := U)
      hk hm2 hmk hm2 (Nat.le_trans hΓ hM_M1)
      (maxSz_modExpFactor hz_sz hM r) (fun _ h => maxSz_modExpPrefix hz_sz hM h) hM1_1
      (by rw [length_modExpPrefix]; exact hr)
      (zeroAbove_modExpFactor hk hm2 hmk hΓ hz_sz hM r)
      (fun _ h => zeroAbove_modExpPrefix hk hm2 hmk hΓ hz_sz hM h)
      hΓ'_b2 hΓ'_Γ (Nat.le_refl U) hF_one hL_1
    have hpk := fveceq_pack_u (M := barSzN (bprW k) 2 M_ip) (U := bprScale (bprW k) ^ 8 * U)
      hΓ'_b2
      (maxSz_mono (hp_sz (r + 1) hr) (Nat.le_trans (modProdSz_le_bar1 k M1) (barSzN_le_add (bprW k) M_ip 1 1)))
      (maxSz_mono (maxSz_constVec (bprW k) 1)
        (Nat.le_trans hM1_1 (Nat.le_trans hM1_ip (barSzN_le_add (bprW k) M_ip 0 2))))
      (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_addSz (bprW k) _).1
        (Nat.le_trans (addSz2_le_barSz (bprW k) _) (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))))
        (Nat.le_trans (hbarN 3 (by decide)) (Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 8))))
      hnext
    exact hpk.mono (by
      rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]; exact Nat.le_refl _)
  have hchain := fderives_chain_add_lt inv hΓ hinv_sz hbase hstep (2 * k) (Nat.le_refl _)
  have hun := fveceq_unpack_u (M := M_mp) (U := U) (Nat.le_trans hΓ hM_mp)
    (hp_sz (2 * k) (Nat.le_refl _)) (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM hM_mp))
    (Nat.le_trans (barStep_mono (W := bprW k) (modProdSz_le_bar1 k M1)) (hbarN 1 (by decide))) hchain
  refine fveceq_mono hun ?_
  have hU9 : U ≤ bprScale (bprW k) ^ 9 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 9)
  have h39 : bprScale (bprW k) ^ 3 * U ≤ bprScale (bprW k) ^ 9 * U :=
    Nat.mul_le_mul_right U (bprScale_pow_le (by decide))
  have hlin : 3610 * (M + 2 * M_inv) + 7120 ≤ bprScale (bprW k) ^ 9 * U :=
    Nat.le_trans (Nat.le_trans (chain_lin_le_ruleCost (Nat.le_trans hM_inv hMinv_b2) hMinv_b2)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))
        (hbarN 2 (by decide)))) hU9
  have hstep2 : bprScale (bprW k) ^ 9 * U + 3610 * (M + 2 * M_inv) + 7120 ≤
      2 * (bprScale (bprW k) ^ 9 * U) := by
    have hg : ∀ x y z : Nat, y + z ≤ x → x + y + z ≤ 2 * x := fun _ _ _ _ => by omega
    exact hg _ _ _ hlin
  have hm1 : (2 * k) * (bprScale (bprW k) ^ 9 * U + 3610 * (M + 2 * M_inv) + 7120) ≤
      (2 * (bprW k)) * (bprScale (bprW k) ^ 9 * U) := by
    calc (2 * k) * _ ≤ (bprW k) * (2 * (bprScale (bprW k) ^ 9 * U)) :=
          Nat.mul_le_mul (two_mul_k_le_bprW k) hstep2
      _ = (2 * (bprW k)) * (bprScale (bprW k) ^ 9 * U) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (bprW k) 2]
  have hsum : bprScale (bprW k) ^ 3 * U +
      (2 * k) * (bprScale (bprW k) ^ 9 * U + 3610 * (M + 2 * M_inv) + 7120) + U ≤
      (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 9 * U) := by
    have hg : ∀ n a b c x : Nat, a ≤ x → b ≤ (2 * n) * x → c ≤ x →
        a + b + c ≤ (3 * n + 4) * x := fun n _ _ _ x ha hb hc => by
      have hre : (3 * n + 4) * x = x + (2 * n) * x + x + (n + 2) * x := by
        rw [show 3 * n + 4 = 1 + 2 * n + 1 + (n + 2) by omega]
        simp only [Nat.add_mul, Nat.one_mul]
      rw [hre]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) (Nat.le_add_right _ _)
    exact hg (bprW k) _ _ _ _ h39 hm1 hU9
  calc _ ≤ (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 9 * U) := hsum
    _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 9 * U) :=
        Nat.mul_le_mul_right _ (three_W_add_four_le_bprScale (bprW k))
    _ = bprScale (bprW k) ^ 10 * U := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
    _ ≤ bprScale (bprW k) ^ 11 * U := Nat.mul_le_mul_right U (bprScale_pow_le (by decide))

/-- **Core Exponent Law 2 (`frege_modExpConst_zero`):** `ZeroAbove Γ e 0 S` implies
`FVecEq Γ (modExpConst k m g e) (oneVec (bprW k))`. -/
theorem frege_modExpConst_zero {k M S m g : Nat} {Γ : BForm} (e : BVec (bprW k))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he : e.maxSz M) (hM : 1 ≤ M) (hz : ZeroAbove Γ e 0 S) :
    FVecEq Γ (modExpConst k m g e) (oneVec (bprW k))
      (bprScale (bprW k) ^ 12 * (modExpUnit k M + S)) := by
  let U := modExpUnit k M + S
  let M_e := modExpSz k M
  have hM_e : M ≤ M_e := le_modExpSz k M hM
  have heq0 : FVecEq Γ e (zeroVec (bprW k)) S := fun j => hz j (Nat.zero_le _)
  have hc := frege_modExpConst_congr (m := m) (g := g) e (zeroVec (bprW k))
    hk hm2 hmk hΓ he (maxSz_mono (maxSz_zeroVec (bprW k)) hM) hM heq0
  have hv := frege_modExpConst_zeroVec (M := M) (m := m) (g := g) (Γ := Γ) hk hm2 hmk hΓ hM
  have htr := fveceq_trans (Nat.le_trans hΓ hM_e) (maxSz_modExpConst he hM)
    (maxSz_modExpConst (maxSz_mono (maxSz_zeroVec (bprW k)) hM) hM)
    (maxSz_mono (maxSz_constVec (bprW k) 1) (Nat.le_trans hM hM_e)) hc hv
  refine fveceq_mono htr ?_
  have hrc7_U : ruleCost7 (addSz (bprW k) M) ≤ modExpUnit k M :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (one_le_bprScale_pow (bprW k) 8)) (Nat.le_add_right _ _))
  have hc_le : modExpUnit k M + (S + ruleCost7 (addSz (bprW k) M)) ≤ 2 * U := by
    have hg : ∀ a s r : Nat, r ≤ a → a + (s + r) ≤ 2 * (a + s) := fun _ _ _ _ => by omega
    exact hg (modExpUnit k M) S _ hrc7_U
  have hrc_Me : ruleCost M_e ≤ U := by
    have hb1 : barStep (bprW k) (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) M))) ≤ modExpUnit k M :=
      Nat.le_trans (barStep_mono (W := bprW k) (barSzN_le_add (bprW k) _ 1 11)) (Nat.le_add_left _ _)
    exact Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
      (Nat.le_trans (modExpSz_le_bar1 k M)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))) hb1) (Nat.le_add_right _ S)
  have hU11 : U ≤ bprScale (bprW k) ^ 11 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 11)
  have h1 : bprScale (bprW k) ^ 11 * (modExpUnit k M + (S + ruleCost7 (addSz (bprW k) M))) ≤
      2 * (bprScale (bprW k) ^ 11 * U) := by
    calc _ ≤ bprScale (bprW k) ^ 11 * (2 * U) := Nat.mul_le_mul_left _ hc_le
      _ = 2 * (bprScale (bprW k) ^ 11 * U) := by rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
  have h2 : bprScale (bprW k) ^ 11 * modExpUnit k M ≤ bprScale (bprW k) ^ 11 * U :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ S)
  have h4 : 4 ≤ bprScale (bprW k) :=
    Nat.le_trans (Nat.le_mul_of_pos_left 4 (Nat.succ_pos (bprW k))) (mul_W_succ_le_bprScale (by decide))
  have hsum : 2 * (bprScale (bprW k) ^ 11 * U) + bprScale (bprW k) ^ 11 * U + ruleCost M_e ≤
      4 * (bprScale (bprW k) ^ 11 * U) := by
    have hg : ∀ x r : Nat, r ≤ x → 2 * x + x + r ≤ 4 * x := fun _ _ _ => by omega
    exact hg _ _ (Nat.le_trans hrc_Me hU11)
  calc _ ≤ 2 * (bprScale (bprW k) ^ 11 * U) + bprScale (bprW k) ^ 11 * U + ruleCost M_e :=
        Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.le_refl _)
    _ ≤ 4 * (bprScale (bprW k) ^ 11 * U) := hsum
    _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 11 * U) := Nat.mul_le_mul_right _ h4
    _ = bprScale (bprW k) ^ 12 * U := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]

/-- Unit-exponent evaluation on `oneVec (bprW k)` (`g < m`):
`modExpConst k m g (oneVec (bprW k)) = constVec (bprW k) g`. -/
theorem frege_modExpConst_oneVec {k M m g : Nat} {Γ : BForm}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m)
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) :
    FVecEq Γ (modExpConst k m g (oneVec (bprW k))) (constVec (bprW k) g)
      (bprScale (bprW k) ^ 11 * modExpUnit k M) := by
  let U := modExpUnit k M
  let M1 := addSz (bprW k) M
  let M_ip := intProdSz k M1
  let M_mp := modProdSz k M1
  let M_inv := addSz (bprW k) M_mp
  have hM_M1 : M ≤ M1 := (le_addSz (bprW k) M).1
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hM1_ip : M1 ≤ M_ip := le_intProdSz k M1 hM1_1
  have hM1_mp : M1 ≤ M_mp := le_modProdSz k M1 hM1_1
  have hM_mp : M ≤ M_mp := Nat.le_trans hM_M1 hM1_mp
  have hM_inv : M ≤ M_inv := Nat.le_trans hM_mp (le_addSz (bprW k) M_mp).1
  have hMinv_b2 : M_inv ≤ barSzN (bprW k) 2 M_ip :=
    Nat.le_trans (addSz_mono (W := bprW k) (modProdSz_le_bar1 k M1))
      (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) _))
  have hbar12 : barStep (bprW k) (barSzN (bprW k) 12 M_ip) ≤ U := Nat.le_add_left _ _
  have hbarN : ∀ n ≤ 12, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (W := bprW k) (by
      have h := barSzN_le_add (bprW k) M_ip n (12 - n)
      rw [show n + (12 - n) = 12 by omega] at h; exact h)) hbar12
  have ho_sz : (oneVec (bprW k)).maxSz M := maxSz_mono (maxSz_constVec (bprW k) 1) hM
  let inv : Nat → BForm := fun t =>
    vecEqForm (modProdConst k m (modExpPrefix k m g (oneVec (bprW k)) (1 + t))) (constVec (bprW k) g)
  have hp_sz : ∀ t ≤ 2 * k - 1,
      (modProdConst k m (modExpPrefix k m g (oneVec (bprW k)) (1 + t))).maxSz M_mp := fun t ht =>
    maxSz_modProdConst (fun _ h => maxSz_modExpPrefix ho_sz hM h) hM1_1 (by rw [length_modExpPrefix]; omega)
  have hinv_sz : ∀ t ≤ 2 * k - 1, (inv t).bSize ≤ M_inv := fun t ht =>
    bSize_vecEqForm_le (hp_sz t ht) (maxSz_mono (maxSz_constVec (bprW k) g) (Nat.le_trans hM hM_mp))
  have hbase : FDerives Γ (inv 0) (bprScale (bprW k) ^ 9 * U) := by
    dsimp only [inv, Nat.add_zero, modExpPrefix]
    let F0 := modExpFactor k m g (oneVec (bprW k)) 0
    have h0W : 0 < bprW k := Nat.lt_of_le_of_lt (Nat.zero_le _) (two_mul_k_lt_bprW k)
    have hΓ_b2 : Γ.bSize ≤ barSzN (bprW k) 2 M_ip := Nat.le_trans hΓ (Nat.le_trans hM_inv hMinv_b2)
    let M3 := barSzN (bprW k) 3 M_ip
    let M4 := barSzN (bprW k) 4 M_ip
    have hΓ_3 : Γ.bSize ≤ M3 := Nat.le_trans hΓ_b2 (barSzN_le_add (bprW k) M_ip 2 1)
    have hΓ_4 : Γ.bSize ≤ M4 := Nat.le_trans hΓ_3 (barSzN_le_add (bprW k) M_ip 3 1)
    have hM3_1 : 1 ≤ M3 := Nat.le_trans hM1_1 (Nat.le_trans hM1_ip (barSzN_le_add (bprW k) M_ip 0 3))
    have hF0_g : FVecEq Γ F0 (constVec (bprW k) g) U := by
      dsimp only [F0, modExpFactor, sqPowMod]
      rw [dite_pos_cf h0W, Nat.mod_eq_of_lt hgm]
      have h1_0 : (oneVec (bprW k)) ⟨0, h0W⟩ = .top := by
        dsimp only [oneVec, constVec]; exact ite_pos_cf (by decide : (1 : Nat).testBit 0 = true) BForm.top BForm.bot
      have htop : FDerives Γ (((oneVec (bprW k)) ⟨0, h0W⟩).iff .top) (ruleCost M3) := by
        rw [h1_0]; exact iff_refl_le_ruleCost hΓ_3 .top (Nat.le_refl 1)
      have hite := frege_iteVec_true (M := M3) hΓ_3
        (Nat.le_trans (maxSz_constVec (bprW k) 1 ⟨0, h0W⟩) hM3_1)
        (maxSz_mono (maxSz_constVec (bprW k) g) hM3_1)
        (maxSz_mono (maxSz_constVec (bprW k) 1) hM3_1) htop
      refine fveceq_mono hite ?_
      have hrc7_3 : ruleCost7 (orderBound (bprW k) M3) ≤ U :=
        Nat.le_trans (ruleCost7_orderBound_le_barStep
          (Nat.le_trans (le_barSz (bprW k) M3).1 (le_addSz (bprW k) _).1)) (hbarN 3 (by decide))
      exact Nat.le_trans (rc_add_rc7_le_ob (bprW k) M3) hrc7_3
    have hnil_1 := frege_modProdConst_nil (M := M1) (S₀ := ruleCost7 M1) hk hm2 hmk (Nat.le_trans hΓ hM_M1) hM1_1
    have hF0_3 : F0.maxSz M3 :=
      maxSz_mono (maxSz_modExpFactor ho_sz hM 0) (Nat.le_trans hM1_ip (barSzN_le_add (bprW k) M_ip 0 3))
    have hg_3 : (constVec (bprW k) g).maxSz M3 := maxSz_mono (maxSz_constVec (bprW k) g) hM3_1
    have h1_3 : (oneVec (bprW k)).maxSz M3 := maxSz_mono (maxSz_constVec (bprW k) 1) hM3_1
    have hnil_3 : (modProdConst k m []).maxSz M3 :=
      maxSz_mono (maxSz_modProdConst (fun _ h => False.elim (List.not_mem_nil h)) hM1_1 (Nat.zero_le _))
        (Nat.le_trans (modProdSz_le_bar1 k M1) (barSzN_le_add (bprW k) M_ip 1 2))
    have hmul_1 := frege_mulVecW_cong_pow (M := M3) (a := 0) (b := 0) (U := bprScale (bprW k) * U)
      hΓ_3 hF0_3 hg_3 hnil_3 h1_3 hM3_1
      (Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M3).1)
        (Nat.le_trans (hbarN 3 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
      (fveceq_mono hF0_g (by
        rw [Nat.pow_zero, Nat.one_mul]
        exact Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
      (fveceq_mono hnil_1 (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _))
    have hmul_2 : FVecEq Γ (mulVecW (constVec (bprW k) g) (oneVec (bprW k))) (constVec (bprW k) g) U :=
      fveceq_mono (frege_mulVecW_oneR hΓ_3 hg_3 hM3_1)
        (Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M3).1) (hbarN 3 (by decide)))
    have hmul_eq : FVecEq Γ (mulVecW F0 (modProdConst k m [])) (constVec (bprW k) g)
        (bprScale (bprW k) ^ 2 * U) := by
      have htr := fveceq_trans (M := M4) hΓ_4
        (maxSz_mono (maxSz_mulVecW_simple hF0_3 hnil_3) (mulSz_le_barSz (bprW k) M3))
        (maxSz_mono (maxSz_mulVecW_simple hg_3 h1_3) (mulSz_le_barSz (bprW k) M3))
        (maxSz_mono hg_3 (barSzN_le_add (bprW k) M_ip 3 1))
        hmul_1 hmul_2
      refine fveceq_mono htr ?_
      have hrc4 : ruleCost M4 ≤ U :=
        Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M4).1
          (le_addSz (bprW k) _).1)) (hbarN 4 (by decide))
      have hU_sc : U ≤ ((bprW k) + 16) ^ 4 * (bprScale (bprW k) * U) :=
        Nat.le_trans (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))
          (Nat.le_mul_of_pos_left _ (bar_pow_pos (bprW k) 4))
      have hsum : ((bprW k) + 16) ^ 4 * (bprScale (bprW k) * U) + U + ruleCost M4 ≤
          3 * (((bprW k) + 16) ^ 4 * (bprScale (bprW k) * U)) := by
        have hg : ∀ x a b : Nat, a ≤ x → b ≤ x → x + a + b ≤ 3 * x := fun _ _ _ _ _ => by omega
        exact hg _ U _ hU_sc (Nat.le_trans hrc4 hU_sc)
      have h5 : 3 * (((bprW k) + 16) ^ 4 * (bprScale (bprW k) * U)) ≤
          ((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U) := by
        rw [← Nat.mul_assoc 3]
        exact small_mul_pow_le (a := 4) (c := 3) (by decide)
      refine Nat.le_trans hsum (Nat.le_trans h5 ?_)
      calc ((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)
          ≤ bprScale (bprW k) * (bprScale (bprW k) * U) := Nat.mul_le_mul_right _ (bar_pow_le_bprScale (by decide))
        _ = bprScale (bprW k) ^ 2 * U := by
            rw [← Nat.mul_assoc, ← Nat.pow_two (bprScale (bprW k))]
    let V := bprScale (bprW k) ^ 6 * U
    have hU_V : U ≤ V := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 6)
    have hc_raw := frege_modProdConst_cons_ne (M := M1) (S₀ := ruleCost7 M1) (m := m) F0 []
      hk hm2 hmk (Nat.le_trans hΓ hM_M1) (maxSz_modExpFactor ho_sz hM 0)
      (fun _ h => False.elim (List.not_mem_nil h)) hM1_1 (by dsimp only [List.length]; omega)
      (zeroAbove_modExpFactor hk hm2 hmk hΓ ho_sz hM 0) (fun _ h => False.elim (List.not_mem_nil h))
    have hMP_3 : (modProdConst k m [F0]).maxSz M3 :=
      maxSz_mono (maxSz_modProdConst (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | h
        · exact maxSz_modExpFactor ho_sz hM 0
        · exact False.elim (List.not_mem_nil h)) hM1_1 (by dsimp only [List.length]; omega))
        (Nat.le_trans (modProdSz_le_bar1 k M1) (barSzN_le_add (bprW k) M_ip 1 2))
    have hMul_4 : (mulVecW F0 (modProdConst k m [])).maxSz M4 :=
      maxSz_mono (maxSz_mulVecW_simple hF0_3 hnil_3) (mulSz_le_barSz (bprW k) M3)
    have hmod1 : Nonempty (FModEq Γ m (3 * bprB k + 2) M4 (modProdConst k m [F0])
        (mulVecW F0 (modProdConst k m [])) (((bprW k) + 16) ^ 0 * V)) :=
      fmodeq_ne_mono hc_raw (Nat.le_refl _) (barSzN_le_add (bprW k) M_ip 3 1)
        (by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl V)
    have hmod2 : Nonempty (FModEq Γ m (3 * bprB k + 2) M4 (mulVecW F0 (modProdConst k m []))
        (constVec (bprW k) g) (((bprW k) + 16) ^ 2 * V)) :=
      fmodeq_ne_mono (fmodeq_ne_of_fveceq_u (W := bprW k) (M := M4) (m := m) (K := 0) (a := 0) (U := V)
        hΓ_4 hMul_4 (maxSz_mono hg_3 (barSzN_le_add (bprW k) M_ip 3 1))
        (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
        (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M4)
          (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
          (Nat.le_trans (hbarN 5 (by decide)) hU_V))
        (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M4)
          (le_addSz (bprW k) _).1)) (Nat.le_trans (hbarN 4 (by decide)) hU_V))
        (fveceq_mono hmul_eq (by
          rw [Nat.pow_zero, Nat.one_mul]
          exact Nat.mul_le_mul_right U (bprScale_pow_le (show 2 ≤ 6 by decide)))))
        (Nat.zero_le _) (Nat.le_refl M4) (Nat.le_refl _)
    have htr_mod := fmodeq_ne_trans_u (W := bprW k) (M := M4) (a := 0) (b := 2) (U := V)
      hΓ_4 (maxSz_mono hMP_3 (barSzN_le_add (bprW k) M_ip 3 1)) hMul_4
      (maxSz_mono hg_3 (barSzN_le_add (bprW k) M_ip 3 1))
      (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 1))
      (Nat.le_trans (barStep_mono (W := bprW k)
        (Nat.le_trans (mulSz_mono (W := bprW k) (le_addSz (bprW k) (addSz (bprW k) M4)).1)
          (mulSz_addSz2_le_barSz (bprW k) M4))) (Nat.le_trans (hbarN 5 (by decide)) hU_V))
      hmod1 hmod2
    let M5 := barSzN (bprW k) 5 M_ip
    have hmod_5 : Nonempty (FModEq Γ m (3 * bprB k + 3) M5 (modProdConst k m [F0])
        (constVec (bprW k) g) (bprScale (bprW k) * V)) :=
      fmodeq_ne_mono htr_mod (Nat.le_refl _)
        (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M4))
        (Nat.mul_le_mul_right V (bar_pow_le_bprScale (by decide)))
    have hlt1 : FDerives Γ (ltVec (modProdConst k m [F0]) (constVec (bprW k) m))
        (bprScale (bprW k) * V) :=
      ((frege_modProdConst_bounds (M := M1) (S₀ := ruleCost7 M1) [F0] hk hm2 hmk
        (Nat.le_trans hΓ hM_M1)
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | h
          · exact maxSz_modExpFactor ho_sz hM 0
          · exact False.elim (List.not_mem_nil h))
        hM1_1 (by dsimp only [List.length]; omega)
        (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | h
          · exact zeroAbove_modExpFactor hk hm2 hmk hΓ ho_sz hM 0
          · exact False.elim (List.not_mem_nil h))).1).mono
        (Nat.mul_le_mul_left _ hU_V)
    have hlt2 : FDerives Γ (ltVec (constVec (bprW k) g) (constVec (bprW k) m))
        (bprScale (bprW k) * V) :=
      (frege_ltVec_constVec_true hΓ_3 hM3_1 hgm (m_lt_two_pow_bprW hmk)).mono
        (Nat.le_trans (constCost_le_barStep
          (Nat.le_trans (PNP.BonetPitassiRazModExpLaws.orderBound_le_addSz (bprW k) M3)
            (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M3))))
          (Nat.le_trans (hbarN 3 (by decide)) (Nat.le_trans hU_V (Nat.le_mul_of_pos_left V (bprScale_pos (bprW k))))))
    have hbar_M5 : barStep (bprW k) (barSzN (bprW k) 1 M5) ≤ U := by
      dsimp only [M5]; rw [barSzN_add]; exact hbarN 6 (by decide)
    have huq := fmodeq_ne_unique_lt_u (W := bprW k) (M := M5) (K := 3 * bprB k + 3)
      (U := bprScale (bprW k) * V)
      (Nat.le_trans hΓ_4 (barSzN_le_add (bprW k) M_ip 4 1))
      (maxSz_mono hMP_3 (barSzN_le_add (bprW k) M_ip 3 2))
      (maxSz_mono hg_3 (barSzN_le_add (bprW k) M_ip 3 2))
      (Nat.le_trans hM3_1 (barSzN_le_add (bprW k) M_ip 3 2))
      (m_lt_3bprB_add hmk) (modProd_width_sub (by decide))
      hlt1 hlt2 hmod_5 (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_trans hbar_M5 (Nat.le_trans hU_V (Nat.le_mul_of_pos_left V (bprScale_pos (bprW k)))))
    have heq_0 : FVecEq Γ (modProdConst k m [F0]) (constVec (bprW k) g)
        (bprScale (bprW k) ^ 8 * U) :=
      fveceq_mono huq (scale_sq_mul_6_le_8 (bprScale (bprW k)) U)
    have hpk := fveceq_pack_u (M := M_mp) (U := bprScale (bprW k) ^ 8 * U)
      (Nat.le_trans hΓ hM_mp) (hp_sz 0 (Nat.zero_le _))
      (maxSz_mono (maxSz_constVec (bprW k) g) (Nat.le_trans hM hM_mp))
      (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hMinv_b2
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
        (Nat.le_trans (hbarN 2 (by decide)) (Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 8))))
      heq_0
    exact hpk.mono (by
      rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]; exact Nat.le_refl _)
  have hstep : ∀ t < 2 * k - 1,
      FDerives (Γ.and (inv t)) (inv (t + 1)) (bprScale (bprW k) ^ 9 * U) := by
    intro t ht
    let Γ' := Γ.and (inv t)
    let r := 1 + t
    have hr_eq : 1 + (t + 1) = r + 1 := by omega
    let M3 := barSzN (bprW k) 3 M_ip
    have hΓ'_b2 : Γ'.bSize ≤ barSzN (bprW k) 2 M_ip :=
      Nat.le_trans (bSize_and_le_addSz (Nat.le_trans hΓ hM_inv) (hinv_sz t (Nat.le_of_lt ht)))
        (Nat.le_trans (addSz_mono (W := bprW k) (addSz_mono (W := bprW k) (modProdSz_le_bar1 k M1)))
          (addSz2_le_barSz (bprW k) _))
    have hΓ'_3 : Γ'.bSize ≤ M3 := Nat.le_trans hΓ'_b2 (barSzN_le_add (bprW k) M_ip 2 1)
    have hM3_1 : 1 ≤ M3 := Nat.le_trans hM1_1 (Nat.le_trans hM1_ip (barSzN_le_add (bprW k) M_ip 0 3))
    have hrc_b3 : ruleCost M3 ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M3).1 (le_addSz (bprW k) _).1))
        (hbarN 3 (by decide))
    have hΓ'_Γ : FDerives Γ' Γ U := (andEL_cost_le hΓ'_3).mono hrc_b3
    have hΓ'_inv : FDerives Γ' (inv t) U := (andER_cost_le hΓ'_3).mono hrc_b3
    have hL_g : FVecEq Γ' (modProdConst k m (modExpPrefix k m g (oneVec (bprW k)) r))
        (constVec (bprW k) g) (2 * U) := by
      have hun := fveceq_unpack_u (M := barSzN (bprW k) 2 M_ip) (U := U) hΓ'_b2
        (maxSz_mono (hp_sz t (Nat.le_of_lt ht))
          (Nat.le_trans (modProdSz_le_bar1 k M1) (barSzN_le_add (bprW k) M_ip 1 1)))
        (maxSz_mono (maxSz_constVec (bprW k) g)
          (Nat.le_trans hM1_1 (Nat.le_trans hM1_ip (barSzN_le_add (bprW k) M_ip 0 2))))
        (hbarN 2 (by decide)) hΓ'_inv
      exact fveceq_mono hun (Nat.le_of_eq (Nat.two_mul U).symm)
    have hr2k : r < 2 * k := by dsimp only [r]; omega
    have hrW : r < bprW k := Nat.lt_trans hr2k (two_mul_k_lt_bprW k)
    have hF_one : FVecEq Γ' (modExpFactor k m g (oneVec (bprW k)) r) (oneVec (bprW k)) U := by
      dsimp only [modExpFactor]
      rw [dite_pos_cf hrW]
      have h1_lt : 1 < 2 ^ r :=
        Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (two_pow_le_two_pow (by dsimp only [r]; omega))
      have hbot : FDerives Γ' (((oneVec (bprW k)) ⟨r, hrW⟩).iff .bot) (ruleCost M3) :=
        zeroAbove_constVec hΓ'_3 1 r h1_lt ⟨r, hrW⟩ (Nat.le_refl r)
      have hite := frege_iteVec_false (M := M3) hΓ'_3
        (Nat.le_trans (maxSz_constVec (bprW k) 1 ⟨r, hrW⟩) hM3_1)
        (maxSz_mono (maxSz_constVec (bprW k) (sqPowMod g m r)) hM3_1)
        (maxSz_mono (maxSz_constVec (bprW k) 1) hM3_1) hbot
      refine fveceq_mono hite ?_
      have hrc7_3 : ruleCost7 (orderBound (bprW k) M3) ≤ U :=
        Nat.le_trans (ruleCost7_orderBound_le_barStep
          (Nat.le_trans (le_barSz (bprW k) M3).1 (le_addSz (bprW k) _).1)) (hbarN 3 (by decide))
      exact Nat.le_trans (rc_add_rc7_le_ob (bprW k) M3) hrc7_3
    have hnext := modProdConst_cons_unit_step (M := M1) (S₀ := ruleCost7 M1) (c := g) (U := U)
      hk hm2 hmk hgm (Nat.le_trans hΓ hM_M1)
      (maxSz_modExpFactor ho_sz hM r) (fun _ h => maxSz_modExpPrefix ho_sz hM h) hM1_1
      (by rw [length_modExpPrefix]; exact hr2k)
      (zeroAbove_modExpFactor hk hm2 hmk hΓ ho_sz hM r)
      (fun _ h => zeroAbove_modExpPrefix hk hm2 hmk hΓ ho_sz hM h)
      hΓ'_b2 hΓ'_Γ (Nat.le_refl U) hF_one hL_g
    dsimp only [inv]
    rw [hr_eq]
    have hpk := fveceq_pack_u (M := barSzN (bprW k) 2 M_ip) (U := bprScale (bprW k) ^ 8 * U)
      hΓ'_b2
      (maxSz_mono (by have h := hp_sz (t + 1) ht; rw [hr_eq] at h; exact h)
        (Nat.le_trans (modProdSz_le_bar1 k M1) (barSzN_le_add (bprW k) M_ip 1 1)))
      (maxSz_mono (maxSz_constVec (bprW k) g)
        (Nat.le_trans hM1_1 (Nat.le_trans hM1_ip (barSzN_le_add (bprW k) M_ip 0 2))))
      (Nat.le_refl _)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_addSz (bprW k) _).1
        (Nat.le_trans (addSz2_le_barSz (bprW k) _) (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))))
        (Nat.le_trans (hbarN 3 (by decide)) (Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 8))))
      hnext
    exact hpk.mono (by
      rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]; exact Nat.le_refl _)
  have hchain := fderives_chain_add_lt inv hΓ hinv_sz hbase hstep (2 * k - 1) (Nat.le_refl _)
  dsimp only [inv] at hchain
  rw [show 1 + (2 * k - 1) = 2 * k by omega] at hchain
  have hun := fveceq_unpack_u (M := M_mp) (U := U) (Nat.le_trans hΓ hM_mp)
    (maxSz_modProdConst (fun _ h => maxSz_modExpPrefix ho_sz hM h) hM1_1
      (by rw [length_modExpPrefix]; exact Nat.le_refl _))
    (maxSz_mono (maxSz_constVec (bprW k) g) (Nat.le_trans hM hM_mp))
    (Nat.le_trans (barStep_mono (W := bprW k) (modProdSz_le_bar1 k M1)) (hbarN 1 (by decide))) hchain
  refine fveceq_mono hun ?_
  have hU9 : U ≤ bprScale (bprW k) ^ 9 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 9)
  have hlin : 3610 * (M + 2 * M_inv) + 7120 ≤ bprScale (bprW k) ^ 9 * U :=
    Nat.le_trans (Nat.le_trans (chain_lin_le_ruleCost (Nat.le_trans hM_inv hMinv_b2) hMinv_b2)
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))
        (hbarN 2 (by decide)))) hU9
  have hstep2 : bprScale (bprW k) ^ 9 * U + 3610 * (M + 2 * M_inv) + 7120 ≤
      2 * (bprScale (bprW k) ^ 9 * U) := by
    have hg : ∀ x y z : Nat, y + z ≤ x → x + y + z ≤ 2 * x := fun _ _ _ _ => by omega
    exact hg _ _ _ hlin
  have hlen_W : 2 * k - 1 ≤ bprW k := Nat.le_trans (Nat.sub_le _ _) (two_mul_k_le_bprW k)
  have hm1 : (2 * k - 1) * (bprScale (bprW k) ^ 9 * U + 3610 * (M + 2 * M_inv) + 7120) ≤
      (2 * (bprW k)) * (bprScale (bprW k) ^ 9 * U) := by
    calc (2 * k - 1) * _ ≤ (bprW k) * (2 * (bprScale (bprW k) ^ 9 * U)) :=
          Nat.mul_le_mul hlen_W hstep2
      _ = (2 * (bprW k)) * (bprScale (bprW k) ^ 9 * U) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (bprW k) 2]
  have hsum : bprScale (bprW k) ^ 9 * U +
      (2 * k - 1) * (bprScale (bprW k) ^ 9 * U + 3610 * (M + 2 * M_inv) + 7120) + U ≤
      (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 9 * U) := by
    have hg : ∀ n a b c x : Nat, a ≤ x → b ≤ (2 * n) * x → c ≤ x →
        a + b + c ≤ (3 * n + 4) * x := fun n _ _ _ x ha hb hc => by
      have hre : (3 * n + 4) * x = x + (2 * n) * x + x + (n + 2) * x := by
        rw [show 3 * n + 4 = 1 + 2 * n + 1 + (n + 2) by omega]
        simp only [Nat.add_mul, Nat.one_mul]
      rw [hre]
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add ha hb) hc) (Nat.le_add_right _ _)
    exact hg (bprW k) _ _ _ _ (Nat.le_refl _) hm1 hU9
  calc _ ≤ (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 9 * U) := hsum
    _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 9 * U) :=
        Nat.mul_le_mul_right _ (three_W_add_four_le_bprScale (bprW k))
    _ = bprScale (bprW k) ^ 10 * U := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
    _ ≤ bprScale (bprW k) ^ 11 * U := Nat.mul_le_mul_right U (bprScale_pow_le (by decide))

/-- **Core Exponent Law 3 (`frege_modExpConst_one`):** `FVecEq Γ e (oneVec (bprW k)) S` and `g < m` imply
`FVecEq Γ (modExpConst k m g e) (constVec (bprW k) g)`. -/
theorem frege_modExpConst_one {k M S m g : Nat} {Γ : BForm} (e : BVec (bprW k))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hgm : g < m)
    (hΓ : Γ.bSize ≤ M) (he : e.maxSz M) (hM : 1 ≤ M) (heq : FVecEq Γ e (oneVec (bprW k)) S) :
    FVecEq Γ (modExpConst k m g e) (constVec (bprW k) g)
      (bprScale (bprW k) ^ 12 * (modExpUnit k M + S)) := by
  let U := modExpUnit k M + S
  let M_e := modExpSz k M
  have hM_e : M ≤ M_e := le_modExpSz k M hM
  have hc := frege_modExpConst_congr (m := m) (g := g) e (oneVec (bprW k))
    hk hm2 hmk hΓ he (maxSz_mono (maxSz_constVec (bprW k) 1) hM) hM heq
  have hv := frege_modExpConst_oneVec (M := M) (m := m) (g := g) (Γ := Γ) hk hm2 hmk hgm hΓ hM
  have htr := fveceq_trans (Nat.le_trans hΓ hM_e) (maxSz_modExpConst he hM)
    (maxSz_modExpConst (maxSz_mono (maxSz_constVec (bprW k) 1) hM) hM)
    (maxSz_mono (maxSz_constVec (bprW k) g) (Nat.le_trans hM hM_e)) hc hv
  refine fveceq_mono htr ?_
  have hrc7_U : ruleCost7 (addSz (bprW k) M) ≤ modExpUnit k M :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (one_le_bprScale_pow (bprW k) 8)) (Nat.le_add_right _ _))
  have hc_le : modExpUnit k M + (S + ruleCost7 (addSz (bprW k) M)) ≤ 2 * U := by
    have hg : ∀ a s r : Nat, r ≤ a → a + (s + r) ≤ 2 * (a + s) := fun _ _ _ _ => by omega
    exact hg (modExpUnit k M) S _ hrc7_U
  have hrc_Me : ruleCost M_e ≤ U := by
    have hb1 : barStep (bprW k) (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) M))) ≤ modExpUnit k M :=
      Nat.le_trans (barStep_mono (W := bprW k) (barSzN_le_add (bprW k) _ 1 11)) (Nat.le_add_left _ _)
    exact Nat.le_trans (Nat.le_trans (ruleCost_le_barStep
      (Nat.le_trans (modExpSz_le_bar1 k M)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))) hb1) (Nat.le_add_right _ S)
  have hU11 : U ≤ bprScale (bprW k) ^ 11 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 11)
  have h1 : bprScale (bprW k) ^ 11 * (modExpUnit k M + (S + ruleCost7 (addSz (bprW k) M))) ≤
      2 * (bprScale (bprW k) ^ 11 * U) := by
    calc _ ≤ bprScale (bprW k) ^ 11 * (2 * U) := Nat.mul_le_mul_left _ hc_le
      _ = 2 * (bprScale (bprW k) ^ 11 * U) := by rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
  have h2 : bprScale (bprW k) ^ 11 * modExpUnit k M ≤ bprScale (bprW k) ^ 11 * U :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ S)
  have h4 : 4 ≤ bprScale (bprW k) :=
    Nat.le_trans (Nat.le_mul_of_pos_left 4 (Nat.succ_pos (bprW k))) (mul_W_succ_le_bprScale (by decide))
  have hsum : 2 * (bprScale (bprW k) ^ 11 * U) + bprScale (bprW k) ^ 11 * U + ruleCost M_e ≤
      4 * (bprScale (bprW k) ^ 11 * U) := by
    have hg : ∀ x r : Nat, r ≤ x → 2 * x + x + r ≤ 4 * x := fun _ _ _ => by omega
    exact hg _ _ (Nat.le_trans hrc_Me hU11)
  calc _ ≤ 2 * (bprScale (bprW k) ^ 11 * U) + bprScale (bprW k) ^ 11 * U + ruleCost M_e :=
        Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.le_refl _)
    _ ≤ 4 * (bprScale (bprW k) ^ 11 * U) := hsum
    _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 11 * U) := Nat.mul_le_mul_right _ h4
    _ = bprScale (bprW k) ^ 12 * U := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]


/-! ## Section 3: Propositional Ring Rearrangements and Exponent Addition Law (`frege_modExpConst_add`) -/

/-- Right-inner swap `(A * (B * C)) = ((A * C) * B)` in polynomial Frege size. -/
theorem frege_mulVecW_three_commR {W M U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hbar : barStep W (barSz W M) ≤ U) :
    FVecEq Γ (mulVecW A (mulVecW B C)) (mulVecW (mulVecW A C) B) ((W + 16) ^ 8 * U) := by
  let M1 := mulSz W M
  let Mb := barSz W M
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hM1_Mb : M1 ≤ Mb := mulSz_le_barSz W M
  have hM_Mb : M ≤ Mb := Nat.le_trans hM_M1 hM1_Mb
  have hbar0 : barStep W M ≤ U := Nat.le_trans (barStep_mono (W := W) (le_barSz W M).1) hbar
  have hcomm : FVecEq Γ (mulVecW B C) (mulVecW C B) ((W + 16) ^ 0 * U) :=
    fveceq_mono (frege_mulVecW_comm hΓ hB hC hM) (by
      rw [Nat.pow_zero, Nat.one_mul]
      exact Nat.le_trans (ringStep_le_barStep (le_barSz W M).1) hbar0)
  have hreflA : FVecEq Γ A A ((W + 16) ^ 0 * U) :=
    fveceq_mono (fveceq_refl Γ A hΓ hA) (by
      rw [Nat.pow_zero, Nat.one_mul]
      exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hbar0)
  have s1 : FVecEq Γ (mulVecW A (mulVecW B C)) (mulVecW A (mulVecW C B)) ((W + 16) ^ 4 * U) :=
    frege_mulVecW_cong_pow (M := M1) (a := 0) (b := 0) (U := U)
      (Nat.le_trans hΓ hM_M1) (maxSz_mono hA hM_M1) (maxSz_mono hA hM_M1)
      (maxSz_mulVecW_simple hB hC) (maxSz_mulVecW_simple hC hB) hM1_1
      (Nat.le_trans (mulStep_le_barStep hM1_Mb) hbar0) hreflA hcomm
  have hassoc_raw : FVecEq Γ (mulVecW (mulVecW A C) B) (mulVecW A (mulVecW C B))
      ((W + 16) ^ 7 * U) := by
    have ha := frege_mulVecW_assoc hΓ hA hC hB hM
    have hr : ringStep W (mulSz W (addSz W M)) ≤ U :=
      Nat.le_trans (ringStep_le_barStep
        (Nat.le_trans (mulSz_mono (W := W) (le_addSz W (addSz W M)).1) (mulSz_addSz2_le_barSz W M))) hbar0
    refine fveceq_mono ha ?_
    exact Nat.le_trans (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_right U (bar_16_mul_pow W 6))
  have hrc_Mb : ruleCost Mb ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mb).1 (le_addSz W _).1)) hbar
  have hABC_Mb : (mulVecW A (mulVecW B C)).maxSz Mb :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hA hM_M1) (maxSz_mulVecW_simple hB hC)) (mulSz2_le_barSz W M)
  have hACB_Mb : (mulVecW A (mulVecW C B)).maxSz Mb :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hA hM_M1) (maxSz_mulVecW_simple hC hB)) (mulSz2_le_barSz W M)
  have hAC_B_Mb : (mulVecW (mulVecW A C) B).maxSz Mb :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hA hC) (maxSz_mono hB hM_M1)) (mulSz2_le_barSz W M)
  have s2 := fveceq_symm (Nat.le_trans hΓ hM_Mb) hAC_B_Mb hACB_Mb hassoc_raw
  have htr := fveceq_trans (Nat.le_trans hΓ hM_Mb) hABC_Mb hACB_Mb hAC_B_Mb s1 s2
  refine fveceq_mono htr ?_
  have hU7 : U ≤ (W + 16) ^ 7 * U := Nat.le_mul_of_pos_left U (bar_pow_pos W 7)
  have h47 : (W + 16) ^ 4 * U ≤ (W + 16) ^ 7 * U := Nat.mul_le_mul_right U (bar_pow_le (by decide))
  have hsum : (W + 16) ^ 4 * U + ((W + 16) ^ 7 * U + ruleCost Mb) + ruleCost Mb ≤
      4 * ((W + 16) ^ 7 * U) := by
    have hg : ∀ a x r : Nat, a ≤ x → r ≤ x → a + (x + r) + r ≤ 4 * x :=
      fun _ _ _ _ _ => by omega
    exact hg _ _ _ h47 (Nat.le_trans hrc_Mb hU7)
  rw [← Nat.mul_assoc 4] at hsum
  exact Nat.le_trans hsum (small_mul_pow_le (a := 7) (c := 4) (by decide))

/-- Right-factor swap `((A * B) * C) = ((A * C) * B)` in polynomial Frege size. -/
theorem frege_mulVecW_three_swapR {W M U : Nat} {Γ : BForm} {A B C : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hM : 1 ≤ M)
    (hbar : barStep W (barSz W M) ≤ U) :
    FVecEq Γ (mulVecW (mulVecW A B) C) (mulVecW (mulVecW A C) B) ((W + 16) ^ 9 * U) := by
  let M1 := mulSz W M
  let Mb := barSz W M
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM_Mb : M ≤ Mb := (le_barSz W M).1
  have hbar0 : barStep W M ≤ U := Nat.le_trans (barStep_mono (W := W) hM_Mb) hbar
  have s1 : FVecEq Γ (mulVecW (mulVecW A B) C) (mulVecW A (mulVecW B C)) ((W + 16) ^ 7 * U) := by
    have ha := frege_mulVecW_assoc hΓ hA hB hC hM
    have hr : ringStep W (mulSz W (addSz W M)) ≤ U :=
      Nat.le_trans (ringStep_le_barStep
        (Nat.le_trans (mulSz_mono (W := W) (le_addSz W (addSz W M)).1) (mulSz_addSz2_le_barSz W M))) hbar0
    exact fveceq_mono ha (Nat.le_trans (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_right U (bar_16_mul_pow W 6)))
  have s2 := frege_mulVecW_three_commR hΓ hA hB hC hM hbar
  have hrc_Mb : ruleCost Mb ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mb).1 (le_addSz W _).1)) hbar
  have h1_Mb : (mulVecW (mulVecW A B) C).maxSz Mb :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hA hB) (maxSz_mono hC hM_M1)) (mulSz2_le_barSz W M)
  have h2_Mb : (mulVecW A (mulVecW B C)).maxSz Mb :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hA hM_M1) (maxSz_mulVecW_simple hB hC)) (mulSz2_le_barSz W M)
  have h3_Mb : (mulVecW (mulVecW A C) B).maxSz Mb :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hA hC) (maxSz_mono hB hM_M1)) (mulSz2_le_barSz W M)
  have htr := fveceq_trans (Nat.le_trans hΓ hM_Mb) h1_Mb h2_Mb h3_Mb s1 s2
  refine fveceq_mono htr ?_
  have hU8 : U ≤ (W + 16) ^ 8 * U := Nat.le_mul_of_pos_left U (bar_pow_pos W 8)
  have h78 : (W + 16) ^ 7 * U ≤ (W + 16) ^ 8 * U := Nat.mul_le_mul_right U (bar_pow_le (by decide))
  have hsum : (W + 16) ^ 7 * U + (W + 16) ^ 8 * U + ruleCost Mb ≤ 3 * ((W + 16) ^ 8 * U) := by
    have hg : ∀ a x r : Nat, a ≤ x → r ≤ x → a + x + r ≤ 3 * x :=
      fun _ _ _ _ _ => by omega
    exact hg _ _ _ h78 (Nat.le_trans hrc_Mb hU8)
  rw [← Nat.mul_assoc 3] at hsum
  exact Nat.le_trans hsum (small_mul_pow_le (a := 8) (c := 3) (by decide))

/-- Four-factor middle swap `((A * B) * (C * D)) = ((A * C) * (B * D))` in polynomial Frege size. -/
theorem frege_mulVecW_four_swap {W M U : Nat} {Γ : BForm} {A B C D : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hC : C.maxSz M) (hD : D.maxSz M)
    (hM : 1 ≤ M) (hbar : barStep W (barSzN W 2 M) ≤ U) :
    FVecEq Γ (mulVecW (mulVecW A B) (mulVecW C D)) (mulVecW (mulVecW A C) (mulVecW B D))
      ((W + 16) ^ 14 * U) := by
  let M1 := mulSz W M
  let Mb1 := barSzN W 1 M
  let Mb2 := barSzN W 2 M
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hM1_Mb1 : M1 ≤ Mb1 := mulSz_le_barSz W M
  have hM_Mb1 : M ≤ Mb1 := (le_barSz W M).1
  have hMb1_Mb2 : Mb1 ≤ Mb2 := (le_barSz W Mb1).1
  have hbar1 : barStep W Mb1 ≤ U := Nat.le_trans (barStep_mono (W := W) hMb1_Mb2) hbar
  have hbar0 : barStep W M ≤ U := Nat.le_trans (barStep_mono (W := W) hM_Mb1) hbar1
  -- Step 1: (A * B) * (C * D) = A * (B * (C * D))
  have s1 : FVecEq Γ (mulVecW (mulVecW A B) (mulVecW C D))
      (mulVecW A (mulVecW B (mulVecW C D))) ((W + 16) ^ 7 * U) := by
    have ha := frege_mulVecW_assoc (Nat.le_trans hΓ hM_M1)
      (maxSz_mono hA hM_M1) (maxSz_mono hB hM_M1) (maxSz_mulVecW_simple hC hD) hM1_1
    have hr : ringStep W (mulSz W (addSz W M1)) ≤ U :=
      Nat.le_trans (ringStep_le_barStep
        (Nat.le_trans (mulSz_mono (W := W) (addSz_mono (W := W) hM1_Mb1))
          (Nat.le_trans (mulSz_mono (W := W) (le_addSz W (addSz W Mb1)).1) (mulSz_addSz2_le_barSz W Mb1)))) hbar1
    exact fveceq_mono ha (Nat.le_trans (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_right U (bar_16_mul_pow W 6)))
  -- Step 2: B * (C * D) = C * (B * D) via comm(B, C*D) -> (C*D)*B -> swapR(C, D, B) -> (C*B)*D?
  -- Even simpler: three_commR(B, C, D) gives B * (C * D) = (B * D) * C, then comm gives C * (B * D)!
  have s2_a := frege_mulVecW_three_commR hΓ hB hC hD hM hbar1
  have s2_b : FVecEq Γ (mulVecW (mulVecW B D) C) (mulVecW C (mulVecW B D)) ((W + 16) ^ 0 * U) :=
    fveceq_mono (frege_mulVecW_comm (Nat.le_trans hΓ hM_M1)
      (maxSz_mulVecW_simple hB hD) (maxSz_mono hC hM_M1) hM1_1) (by
        rw [Nat.pow_zero, Nat.one_mul]
        exact Nat.le_trans (ringStep_le_barStep hM1_Mb1) hbar0)
  have hrc_Mb1 : ruleCost Mb1 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mb1).1 (le_addSz W _).1)) hbar1
  have s2_inner : FVecEq Γ (mulVecW B (mulVecW C D)) (mulVecW C (mulVecW B D)) ((W + 16) ^ 9 * U) := by
    have htr := fveceq_trans (Nat.le_trans hΓ hM_Mb1)
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hB hM_M1) (maxSz_mulVecW_simple hC hD)) (mulSz2_le_barSz W M))
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hB hD) (maxSz_mono hC hM_M1)) (mulSz2_le_barSz W M))
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hC hM_M1) (maxSz_mulVecW_simple hB hD)) (mulSz2_le_barSz W M))
      s2_a s2_b
    refine fveceq_mono htr ?_
    have hU8 : U ≤ (W + 16) ^ 8 * U := Nat.le_mul_of_pos_left U (bar_pow_pos W 8)
    have h08 : (W + 16) ^ 0 * U ≤ (W + 16) ^ 8 * U := Nat.mul_le_mul_right U (bar_pow_le (by decide))
    have hsum : (W + 16) ^ 8 * U + (W + 16) ^ 0 * U + ruleCost Mb1 ≤ 3 * ((W + 16) ^ 8 * U) := by
      have hg : ∀ x a r : Nat, a ≤ x → r ≤ x → x + a + r ≤ 3 * x :=
        fun _ _ _ _ _ => by omega
      exact hg _ _ _ h08 (Nat.le_trans hrc_Mb1 hU8)
    rw [← Nat.mul_assoc 3] at hsum
    exact Nat.le_trans hsum (small_mul_pow_le (a := 8) (c := 3) (by decide))
  have hreflA : FVecEq Γ A A ((W + 16) ^ 0 * U) :=
    fveceq_mono (fveceq_refl Γ A hΓ hA) (by
      rw [Nat.pow_zero, Nat.one_mul]
      exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hbar0)
  have s2 : FVecEq Γ (mulVecW A (mulVecW B (mulVecW C D)))
      (mulVecW A (mulVecW C (mulVecW B D))) ((W + 16) ^ 13 * U) :=
    frege_mulVecW_cong_pow (M := Mb1) (a := 0) (b := 9) (U := U)
      (Nat.le_trans hΓ hM_Mb1) (maxSz_mono hA hM_Mb1) (maxSz_mono hA hM_Mb1)
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hB hM_M1) (maxSz_mulVecW_simple hC hD)) (mulSz2_le_barSz W M))
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hC hM_M1) (maxSz_mulVecW_simple hB hD)) (mulSz2_le_barSz W M))
      (Nat.le_trans hM hM_Mb1)
      (Nat.le_trans (mulStep_le_barStep hMb1_Mb2) hbar1) hreflA s2_inner
  -- Step 3: A * (C * (B * D)) = (A * C) * (B * D)
  have s3_raw : FVecEq Γ (mulVecW (mulVecW A C) (mulVecW B D))
      (mulVecW A (mulVecW C (mulVecW B D))) ((W + 16) ^ 7 * U) := by
    have ha := frege_mulVecW_assoc (Nat.le_trans hΓ hM_M1)
      (maxSz_mono hA hM_M1) (maxSz_mono hC hM_M1) (maxSz_mulVecW_simple hB hD) hM1_1
    have hr : ringStep W (mulSz W (addSz W M1)) ≤ U :=
      Nat.le_trans (ringStep_le_barStep
        (Nat.le_trans (mulSz_mono (W := W) (addSz_mono (W := W) hM1_Mb1))
          (Nat.le_trans (mulSz_mono (W := W) (le_addSz W (addSz W Mb1)).1) (mulSz_addSz2_le_barSz W Mb1)))) hbar1
    exact fveceq_mono ha (Nat.le_trans (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_right U (bar_16_mul_pow W 6)))
  have h1_Mb2 : (mulVecW (mulVecW A B) (mulVecW C D)).maxSz Mb2 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hA hB) (maxSz_mulVecW_simple hC hD))
      (Nat.le_trans (mulSz2_le_barSz W M) hMb1_Mb2)
  have h2_Mb2 : (mulVecW A (mulVecW B (mulVecW C D))).maxSz Mb2 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hA hM_Mb1)
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hB hM_M1) (maxSz_mulVecW_simple hC hD)) (mulSz2_le_barSz W M)))
      (mulSz_le_barSz W Mb1)
  have h3_Mb2 : (mulVecW A (mulVecW C (mulVecW B D))).maxSz Mb2 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hA hM_Mb1)
      (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hC hM_M1) (maxSz_mulVecW_simple hB hD)) (mulSz2_le_barSz W M)))
      (mulSz_le_barSz W Mb1)
  have h4_Mb2 : (mulVecW (mulVecW A C) (mulVecW B D)).maxSz Mb2 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hA hC) (maxSz_mulVecW_simple hB hD))
      (Nat.le_trans (mulSz2_le_barSz W M) hMb1_Mb2)
  have hΓ_Mb2 : Γ.bSize ≤ Mb2 := Nat.le_trans hΓ (Nat.le_trans hM_Mb1 hMb1_Mb2)
  have s3 := fveceq_symm hΓ_Mb2 h4_Mb2 h3_Mb2 s3_raw
  have t12 := fveceq_trans hΓ_Mb2 h1_Mb2 h2_Mb2 h3_Mb2 s1 s2
  have t123 := fveceq_trans hΓ_Mb2 h1_Mb2 h3_Mb2 h4_Mb2 t12 s3
  refine fveceq_mono t123 ?_
  have hrc_Mb2 : ruleCost Mb2 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W Mb2).1 (le_addSz W _).1)) hbar
  have hU13 : U ≤ (W + 16) ^ 13 * U := Nat.le_mul_of_pos_left U (bar_pow_pos W 13)
  have h7_13 : (W + 16) ^ 7 * U ≤ (W + 16) ^ 13 * U := Nat.mul_le_mul_right U (bar_pow_le (by decide))
  have hsum : ((W + 16) ^ 7 * U + (W + 16) ^ 13 * U + ruleCost Mb2) +
      ((W + 16) ^ 7 * U + ruleCost Mb2) + ruleCost Mb2 ≤ 6 * ((W + 16) ^ 13 * U) := by
    have hg : ∀ a x r : Nat, a ≤ x → r ≤ x → (a + x + r) + (a + r) + r ≤ 6 * x :=
      fun _ _ _ _ _ => by omega
    exact hg _ _ _ h7_13 (Nat.le_trans hrc_Mb2 hU13)
  rw [← Nat.mul_assoc 6] at hsum
  exact Nat.le_trans hsum (small_mul_pow_le (a := 13) (c := 6) (by decide))


/-- Carry-propagation factor `(g^{2^r} mod m)^{carryBit e₁ e₂ r}` at bit position `r`. -/
def carryFactor (k m g : Nat) (e₁ e₂ : BVec (bprW k)) (r : Nat) : BVec (bprW k) :=
  iteVec (carryBit e₁ e₂ r) (constVec (bprW k) (sqPowMod g m r)) (oneVec (bprW k))

/-- Formula size `(carryBit e₁ e₂ r).bSize ≤ addSz (bprW k) M` for `r ≤ bprW k`. -/
theorem bSize_carryBit_addSz {k M : Nat} {e₁ e₂ : BVec (bprW k)}
    (he₁ : e₁.maxSz M) (he₂ : e₂.maxSz M) {r : Nat} (hr : r ≤ bprW k) :
    (carryBit e₁ e₂ r).bSize ≤ addSz (bprW k) M := by
  have h1 := bSize_carryBit_le he₁ he₂ r
  have h2 : r * (4 * M + 5) ≤ (bprW k) * (16 * (M + 2)) :=
    Nat.le_trans (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul_left _ (by omega))
  have h3 : 16 * ((bprW k) + 2) * (M + 2) = (bprW k) * (16 * (M + 2)) + 32 * (M + 2) := by
    rw [Nat.mul_comm 16 ((bprW k) + 2), Nat.mul_assoc, Nat.add_mul (bprW k) 2, Nat.mul_assoc 2 16]
  have hg : ∀ cb a b m : Nat, cb ≤ a + 1 → a ≤ b → cb ≤ b + 32 * (m + 2) :=
    fun _ _ _ _ _ _ => by omega
  exact Nat.le_trans (hg _ _ _ M h1 h2) (Nat.le_of_eq h3.symm)

/-- Formula size bound `(carryFactor k m g e₁ e₂ r).maxSz (addSz (bprW k) (addSz (bprW k) M))`. -/
theorem maxSz_carryFactor {k M m g : Nat} {e₁ e₂ : BVec (bprW k)}
    (he₁ : e₁.maxSz M) (he₂ : e₂.maxSz M) (hM : 1 ≤ M) {r : Nat} (hr : r ≤ bprW k) :
    (carryFactor k m g e₁ e₂ r).maxSz (addSz (bprW k) (addSz (bprW k) M)) := by
  have hM1 : 1 ≤ addSz (bprW k) M := Nat.le_trans hM (le_addSz (bprW k) M).1
  exact maxSz_mono (maxSz_iteVec (bSize_carryBit_addSz he₁ he₂ hr)
    (maxSz_mono (maxSz_constVec (bprW k) _) hM1) (maxSz_mono (maxSz_constVec (bprW k) 1) hM1))
    (Nat.le_trans (Nat.le_succ _) (four_add_five_le_addSz (bprW k) _))

/-- `ZeroAbove` bound on `carryFactor k m g e₁ e₂ r` at cutoff `k`. -/
theorem zeroAbove_carryFactor {k M m g : Nat} {Γ : BForm} {e₁ e₂ : BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he₁ : e₁.maxSz M) (he₂ : e₂.maxSz M) {r : Nat} (hr : r ≤ bprW k) :
    ZeroAbove Γ (carryFactor k m g e₁ e₂ r) k
      (ruleCost7 (addSz (bprW k) (addSz (bprW k) M))) := by
  have hM_2 : M ≤ addSz (bprW k) (addSz (bprW k) M) := Nat.le_trans (le_addSz (bprW k) M).1 (le_addSz (bprW k) _).1
  exact zeroAbove_iteVec_const hk (Nat.lt_of_lt_of_le (sqPowMod_lt (by omega) r) hmk)
    (Nat.le_trans hΓ hM_2)
    (Nat.le_trans (bSize_carryBit_addSz he₁ he₂ hr) (le_addSz (bprW k) _).1)

private def litForm (φ : BForm) : Bool → BForm
  | true => φ
  | false => .neg φ

private def boolForm : Bool → BForm
  | true => .top
  | false => .bot

private theorem bSize_litForm {M : Nat} {φ : BForm} (hφ : φ.bSize ≤ M) (b : Bool) :
    (litForm φ b).bSize ≤ M + 1 := by
  cases b <;> (dsimp only [litForm, BForm.bSize]; omega)

private theorem carry_branch_mod_eq (x m : Nat) (b₁ b₂ b_c : Bool) :
    let v₁ := if b₁ then x else 1
    let v₂ := if b₂ then x else 1
    let v_c := if b_c then x else 1
    let s := xor b₁ (xor b₂ b_c)
    let c' := (b₁ && b₂) || ((b₁ || b₂) && b_c)
    let v_s := if s then x else 1
    let v_c' := if c' then (x * x) % m else 1
    ((v₁ * v₂) * v_c) % m = (v_s * v_c') % m := by
  intro v₁ v₂ v_c s c' v_s v_c'
  cases b₁ <;> cases b₂ <;> cases b_c
  · rfl
  · simp [v₁, v₂, v_c, s, c', v_s, v_c']
  · simp [v₁, v₂, v_c, s, c', v_s, v_c']
  · simp [v₁, v₂, v_c, s, c', v_s, v_c']
  · simp [v₁, v₂, v_c, s, c', v_s, v_c']
  · simp [v₁, v₂, v_c, s, c', v_s, v_c']
  · simp [v₁, v₂, v_c, s, c', v_s, v_c']
  · have hs : s = true := by decide
    have hc : c' = true := by decide
    dsimp only [v₁, v₂, v_c, v_s, v_c']
    rw [hs, hc]
    simp only [↓reduceIte]
    calc (x * x * x) % m = (x * (x * x)) % m := by rw [Nat.mul_assoc]
      _ = ((x % m) * ((x * x) % m)) % m := Nat.mul_mod x (x * x) m
      _ = ((x % m) * (((x * x) % m) % m)) % m := by rw [Nat.mod_mod]
      _ = (x * ((x * x) % m)) % m := (Nat.mul_mod x ((x * x) % m) m).symm

private theorem frege_iteVec_bool {W M S : Nat} {Γ c : BForm} {a b : Nat} (v : Bool)
    (hΓ : Γ.bSize ≤ M) (hc : c.bSize ≤ M) (hM : 1 ≤ M)
    (hv : FDerives Γ (c.iff (boolForm v)) S) :
    FVecEq Γ (iteVec c (constVec W a) (constVec W b)) (constVec W (if v then a else b))
      (S + ruleCost7 M) := by
  cases v with
  | true =>
      exact frege_iteVec_true hΓ hc (maxSz_mono (maxSz_constVec W a) hM) (maxSz_mono (maxSz_constVec W b) hM) hv
  | false =>
      exact frege_iteVec_false hΓ hc (maxSz_mono (maxSz_constVec W a) hM) (maxSz_mono (maxSz_constVec W b) hM) hv

private theorem caseSplit_cost_le {W M a U : Nat} {Γ φ ψ : BForm}
    (hΓ : Γ.bSize ≤ M) (hφ : φ.bSize ≤ M) (hψ : ψ.bSize ≤ M)
    (hrc : ruleCost M ≤ U)
    (hT : FDerives (Γ.and φ) ψ ((W + 16) ^ a * U))
    (hF : FDerives (Γ.and (.neg φ)) ψ ((W + 16) ^ a * U)) :
    FDerives Γ ψ ((W + 16) ^ (a + 1) * U) := by
  refine (fderives_caseSplit hT hF).mono ?_
  have hlin : 60000 * (Γ.bSize + φ.bSize + ψ.bSize) + 120000 ≤ U := by
    have hg : ∀ g p q m u : Nat, g ≤ m → p ≤ m → q ≤ m → 2 * 10 ^ 10 * (m + 1) ≤ u →
        60000 * (g + p + q) + 120000 ≤ u := fun _ _ _ _ _ _ _ _ _ => by omega
    exact hg _ _ _ M U hΓ hφ hψ hrc
  have hUa : U ≤ (W + 16) ^ a * U := Nat.le_mul_of_pos_left U (bar_pow_pos W a)
  have hsum : (W + 16) ^ a * U + (W + 16) ^ a * U +
      60000 * (Γ.bSize + φ.bSize + ψ.bSize) + 120000 ≤ 3 * ((W + 16) ^ a * U) := by
    have hg : ∀ x l c : Nat, l + c ≤ x → x + x + l + c ≤ 3 * x := fun _ _ _ _ => by omega
    exact hg _ _ _ (Nat.le_trans hlin hUa)
  rw [← Nat.mul_assoc 3] at hsum
  exact Nat.le_trans hsum (small_mul_pow_le (a := a) (c := 3) (by decide))

private theorem branch3_derivs {M : Nat} {Γ φ₁ φ₂ φ_c : BForm} (b₁ b₂ b_c : Bool)
    (hΓ : Γ.bSize ≤ M) (h1 : φ₁.bSize ≤ M) (h2 : φ₂.bSize ≤ M) (hc : φ_c.bSize ≤ M) :
    let Γ_b := ((Γ.and (litForm φ₁ b₁)).and (litForm φ₂ b₂)).and (litForm φ_c b_c)
    let s := xor b₁ (xor b₂ b_c)
    let c' := (b₁ && b₂) || ((b₁ || b₂) && b_c)
    let C := ruleCost7 (addSz 0 (addSz 0 M))
    FDerives Γ_b Γ C ∧
    FDerives Γ_b (φ₁.iff (boolForm b₁)) C ∧
    FDerives Γ_b (φ₂.iff (boolForm b₂)) C ∧
    FDerives Γ_b (φ_c.iff (boolForm b_c)) C ∧
    FDerives Γ_b ((xor3 φ₁ φ₂ φ_c).iff (boolForm s)) C ∧
    FDerives Γ_b ((BForm.or (.and φ₁ φ₂) (.and (.or φ₁ φ₂) φ_c)).iff (boolForm c')) C := by
  intro Γ_b s c' C
  let M_a := addSz 0 (addSz 0 M)
  have hM_Ma : M ≤ M_a := Nat.le_trans (le_addSz 0 M).1 (le_addSz 0 _).1
  let σ : Nat → BForm := fun | 0 => Γ | 1 => φ₁ | 2 => φ₂ | 3 => φ_c | _ => .bot
  have hσ : ∀ i < 4, (σ i).bSize ≤ M_a := fun i hi => by
    match i with
    | 0 => exact Nat.le_trans hΓ hM_Ma | 1 => exact Nat.le_trans h1 hM_Ma
    | 2 => exact Nat.le_trans h2 hM_Ma | 3 => exact Nat.le_trans hc hM_Ma
    | _ + 4 => exact False.elim (by omega)
  let G_t : BForm := (((BForm.var 0).and (litForm (.var 1) b₁)).and (litForm (.var 2) b₂)).and (litForm (.var 3) b_c)
  have hG_sz : G_t.bSize ≤ 30 := by
    cases b₁ <;> cases b₂ <;> cases b_c <;> decide
  have mk_der : ∀ (Q_t Q_s : BForm), Q_t.bSize ≤ 200 → varsLt 4 Q_t → substBForm σ Q_t = Q_s →
      (∀ v : Nat → Bool, (BForm.imp G_t Q_t).bEval v = true) →
      FDerives Γ_b Q_s C := fun Q_t Q_s hQsz hQv hQsub htaut => by
    have hT_sz : (BForm.imp G_t Q_t).bSize ≤ 300 := by dsimp only [BForm.bSize]; omega
    have hT_v : varsLt 4 (BForm.imp G_t Q_t) := by
      have hGv : varsLt 4 G_t := by
        cases b₁ <;> cases b₂ <;> cases b_c <;> exact varsLt_of_bool _ (by decide)
      exact ⟨hGv, hQv⟩
    have hp := fproves_of_taut7 4 M_a σ (BForm.imp G_t Q_t) (by decide) (Nat.le_trans hT_sz (by decide)) hσ hT_v htaut
    have hGsub : substBForm σ G_t = Γ_b := by
      cases b₁ <;> cases b₂ <;> cases b_c <;> rfl
    dsimp only [substBForm] at hp
    rw [hGsub, hQsub] at hp
    exact hp.mono (by dsimp only [C, ruleCost7]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mk_der (.var 0) Γ (by decide) (varsLt_of_bool _ (by decide)) rfl (fun v => by
      cases b₁ <;> cases b₂ <;> cases b_c <;>
        (simp only [G_t, litForm, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl))
  · exact mk_der ((BForm.var 1).iff (boolForm b₁)) (φ₁.iff (boolForm b₁))
      (by cases b₁ <;> decide) (by cases b₁ <;> exact varsLt_of_bool _ (by decide))
      (by cases b₁ <;> rfl) (fun v => by
        cases b₁ <;> cases b₂ <;> cases b_c <;>
          (simp only [G_t, litForm, boolForm, BForm.bEval, BForm.bEval_iff];
           cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl))
  · exact mk_der ((BForm.var 2).iff (boolForm b₂)) (φ₂.iff (boolForm b₂))
      (by cases b₂ <;> decide) (by cases b₂ <;> exact varsLt_of_bool _ (by decide))
      (by cases b₂ <;> rfl) (fun v => by
        cases b₁ <;> cases b₂ <;> cases b_c <;>
          (simp only [G_t, litForm, boolForm, BForm.bEval, BForm.bEval_iff];
           cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl))
  · exact mk_der ((BForm.var 3).iff (boolForm b_c)) (φ_c.iff (boolForm b_c))
      (by cases b_c <;> decide) (by cases b_c <;> exact varsLt_of_bool _ (by decide))
      (by cases b_c <;> rfl) (fun v => by
        cases b₁ <;> cases b₂ <;> cases b_c <;>
          (simp only [G_t, litForm, boolForm, BForm.bEval, BForm.bEval_iff];
           cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl))
  · exact mk_der ((xor3 (.var 1) (.var 2) (.var 3)).iff (boolForm s))
      ((xor3 φ₁ φ₂ φ_c).iff (boolForm s))
      (by cases b₁ <;> cases b₂ <;> cases b_c <;> decide)
      (by cases b₁ <;> cases b₂ <;> cases b_c <;> exact varsLt_of_bool _ (by decide))
      (by cases b₁ <;> cases b₂ <;> cases b_c <;> rfl)
      (fun v => by
        cases b₁ <;> cases b₂ <;> cases b_c <;>
          (simp only [G_t, s, litForm, boolForm, BForm.bEval, BForm.bEval_iff, bEval_xor3];
           cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl))
  · exact mk_der
      ((BForm.or (.and (.var 1) (.var 2)) (.and (.or (.var 1) (.var 2)) (.var 3))).iff (boolForm c'))
      ((BForm.or (.and φ₁ φ₂) (.and (.or φ₁ φ₂) φ_c)).iff (boolForm c'))
      (by cases b₁ <;> cases b₂ <;> cases b_c <;> decide)
      (by cases b₁ <;> cases b₂ <;> cases b_c <;> exact varsLt_of_bool _ (by decide))
      (by cases b₁ <;> cases b₂ <;> cases b_c <;> rfl)
      (fun v => by
        cases b₁ <;> cases b₂ <;> cases b_c <;>
          (simp only [G_t, c', litForm, boolForm, BForm.bEval, BForm.bEval_iff];
           cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> rfl))

private theorem mul_lt_mul_of_lt {a b c d : Nat} (h1 : a < c) (h2 : b < d) : a * b < c * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt h1))
    (Nat.mul_lt_mul_of_pos_left h2 (Nat.lt_of_le_of_lt (Nat.zero_le a) h1))


private theorem addSz_mono_W {W₁ W₂ M₁ M₂ : Nat} (hW : W₁ ≤ W₂) (hM : M₁ ≤ M₂) :
    addSz W₁ M₁ ≤ addSz W₂ M₂ := by
  dsimp only [addSz]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hW 2)) (Nat.add_le_add_right hM 2)

private theorem succ_le_four_add_five (m : Nat) : m + 1 ≤ 4 * m + 5 := by omega

private theorem divConstUnit_le_bar2 {W M' S₀ c U : Nat}
    (hS : S₀ ≤ (W + 16) ^ c * U) (hb : barStep W (barSzN W 2 M') ≤ U) :
    divConstUnit W M' S₀ ≤ 2 * ((W + 16) ^ c * U) := by
  dsimp only [divConstUnit]
  have h1 : barStep W (barSz W (mulSz W (mulSz W M'))) ≤ U :=
    Nat.le_trans (barStep_mono (W := W) (barSz_mono (W := W) (mulSz2_le_barSz W M'))) hb
  have hU : U ≤ (W + 16) ^ c * U := Nat.le_mul_of_pos_left U (bar_pow_pos W c)
  have hg : ∀ s b x : Nat, s ≤ x → b ≤ x → s + b ≤ 2 * x := fun _ _ _ _ _ => by omega
  exact hg _ _ _ hS (Nat.le_trans h1 hU)

/-- Helper: multiply two constant vectors `< 2 ^ K` when `a * b < 2 ^ W`. -/
private theorem frege_mulVecW_constVec_lt {W M U a b : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (hab : a * b < 2 ^ W)
    (hbar : barStep W M ≤ U) :
    FVecEq Γ (mulVecW (constVec W a) (constVec W b)) (constVec W (a * b)) U := by
  have h := frege_mulVecW_constVec (W := W) hΓ hM a b
  rw [Nat.mod_eq_of_lt hab] at h
  exact fveceq_mono h (Nat.le_trans (constCost_le_barStep (mulSz_le_barSz W M)) hbar)

/-- Single-bit full-adder modular-exponentiation step: unconditionally under `Γ`, for `r < 2 * k`,
`((F₁ * F₂) * C_r) ≡ (F_s * C_{r+1}) (mod m)` in polynomial Frege size. -/
theorem frege_modExp_carry_step {k M m g r : Nat} {Γ : BForm} {e₁ e₂ : BVec (bprW k)}
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he₁ : e₁.maxSz M) (he₂ : e₂.maxSz M) (hM : 1 ≤ M) (hr2k : r < 2 * k) :
    let M2 := addSz (bprW k) (addSz (bprW k) M)
    let F₁ := modExpFactor k m g e₁ r
    let F₂ := modExpFactor k m g e₂ r
    let Cr := carryFactor k m g e₁ e₂ r
    let Fs := modExpFactor k m g (addVecW e₁ e₂) r
    let Cr1 := carryFactor k m g e₁ e₂ (r + 1)
    Nonempty (FModEq Γ m (3 * k + 3) (barSzN (bprW k) 2 M2)
      (mulVecW (mulVecW F₁ F₂) Cr) (mulVecW Fs Cr1)
      (bprScale (bprW k) * barStep (bprW k) (barSzN (bprW k) 7 M2))) := by
  intro M2 F₁ F₂ Cr Fs Cr1
  let M1 := addSz (bprW k) M
  let U := barStep (bprW k) (barSzN (bprW k) 7 M2)
  have hM_M1 : M ≤ M1 := (le_addSz (bprW k) M).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz (bprW k) M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM hM_M2
  have hbarN : ∀ n ≤ 7, barStep (bprW k) (barSzN (bprW k) n M2) ≤ U := fun n hn =>
    barStep_mono (W := bprW k) (by
      have h := barSzN_le_add (bprW k) M2 n (7 - n)
      rw [show n + (7 - n) = 7 by omega] at h; exact h)
  have hrW : r < bprW k := Nat.lt_trans hr2k (two_mul_k_lt_bprW k)
  have hr1W : r + 1 ≤ bprW k := hrW
  let φ₁ := e₁ ⟨r, hrW⟩
  let φ₂ := e₂ ⟨r, hrW⟩
  let φ_c := carryBit e₁ e₂ r
  have hφ1 : φ₁.bSize ≤ M1 := Nat.le_trans (he₁ ⟨r, hrW⟩) hM_M1
  have hφ2 : φ₂.bSize ≤ M1 := Nat.le_trans (he₂ ⟨r, hrW⟩) hM_M1
  have hφc : φ_c.bSize ≤ M1 := bSize_carryBit_addSz he₁ he₂ (Nat.le_of_lt hrW)
  have hF1_sz : F₁.maxSz M2 := maxSz_mono (maxSz_modExpFactor he₁ hM r) hM1_M2
  have hF2_sz : F₂.maxSz M2 := maxSz_mono (maxSz_modExpFactor he₂ hM r) hM1_M2
  have hCr_sz : Cr.maxSz M2 := maxSz_carryFactor he₁ he₂ hM (Nat.le_of_lt hrW)
  have hFs_sz : Fs.maxSz M2 := maxSz_modExpFactor (maxSz_addVecW_simple he₁ he₂) (Nat.le_trans hM hM_M1) r
  have hCr1_sz : Cr1.maxSz M2 := maxSz_carryFactor he₁ he₂ hM hr1W
  let M_b1 := barSzN (bprW k) 1 M2
  let M_b2 := barSzN (bprW k) 2 M2
  let M_b3 := barSzN (bprW k) 3 M2
  have hM2_b1 : M2 ≤ M_b1 := (le_barSz (bprW k) M2).1
  have hMb1_1 : 1 ≤ M_b1 := Nat.le_trans hM2_1 hM2_b1
  have hMb1_b2 : M_b1 ≤ M_b2 := (le_barSz (bprW k) M_b1).1
  have hMb2_1 : 1 ≤ M_b2 := Nat.le_trans hMb1_1 hMb1_b2
  have hMb2_b3 : M_b2 ≤ M_b3 := (le_barSz (bprW k) M_b2).1
  have hMb3_1 : 1 ≤ M_b3 := Nat.le_trans hMb2_1 hMb2_b3
  let LHS := mulVecW (mulVecW F₁ F₂) Cr
  let RHS := mulVecW Fs Cr1
  have hLHS_sz : LHS.maxSz M_b1 :=
    maxSz_mono (maxSz_mulVecW_simple (maxSz_mulVecW_simple hF1_sz hF2_sz)
      (maxSz_mono hCr_sz (le_mulSz (bprW k) M2).1)) (mulSz2_le_barSz (bprW k) M2)
  have hRHS_sz : RHS.maxSz M_b1 := maxSz_mono (maxSz_mulVecW_simple hFs_sz hCr1_sz) (mulSz_le_barSz (bprW k) M2)
  have hrc7_M2_U : ruleCost7 M2 ≤ U :=
    Nat.le_trans (ruleCost7_mono (orderBound_bounds (bprW k) M2).1)
      (Nat.le_trans (ruleCost7_orderBound_le_barStep
        (Nat.le_trans (le_barSz (bprW k) M2).1 (le_addSz (bprW k) _).1)) (hbarN 0 (by decide)))
  have hzF1 : ZeroAbove Γ F₁ k U := zeroAbove_mono (zeroAbove_modExpFactor hk hm2 hmk hΓ he₁ hM r)
    (Nat.le_refl k) (Nat.le_trans (ruleCost7_mono hM1_M2) hrc7_M2_U)
  have hzF2 : ZeroAbove Γ F₂ k U := zeroAbove_mono (zeroAbove_modExpFactor hk hm2 hmk hΓ he₂ hM r)
    (Nat.le_refl k) (Nat.le_trans (ruleCost7_mono hM1_M2) hrc7_M2_U)
  have hzCr : ZeroAbove Γ Cr k U :=
    zeroAbove_mono (zeroAbove_carryFactor hk hm2 hmk hΓ he₁ he₂ (Nat.le_of_lt hrW)) (Nat.le_refl k) hrc7_M2_U
  have hzFs : ZeroAbove Γ Fs k U :=
    zeroAbove_mono (zeroAbove_modExpFactor hk hm2 hmk (Nat.le_trans hΓ hM_M1)
      (maxSz_addVecW_simple he₁ he₂) (Nat.le_trans hM hM_M1) r) (Nat.le_refl k) hrc7_M2_U
  have hzCr1 : ZeroAbove Γ Cr1 k U :=
    zeroAbove_mono (zeroAbove_carryFactor hk hm2 hmk hΓ he₁ he₂ hr1W) (Nat.le_refl k) hrc7_M2_U
  have hq2_le5 : ((bprW k) + 16) ^ 4 * (1 + 1) + 1 ≤ ((bprW k) + 16) ^ 5 := by
    have hg : ∀ a b : Nat, 1 ≤ a → 16 * a ≤ b → a * (1 + 1) + 1 ≤ b := fun _ _ _ _ => by omega
    exact hg _ _ (bar_pow_pos (bprW k) 4) (bar_16_mul_pow (bprW k) 4)
  have hzF12 : ZeroAbove Γ (mulVecW F₁ F₂) (2 * k) (((bprW k) + 16) ^ 5 * U) := by
    have hz := zeroAbove_mulVecW_u (M := M2) (c₁ := 1) (c₂ := 1) (U := U)
      (Nat.le_trans hΓ hM_M2) hF1_sz hF2_sz hM2_1 (hbarN 0 (by decide))
      (by rw [Nat.one_mul]; exact hzF1) (by rw [Nat.one_mul]; exact hzF2)
    exact zeroAbove_mono hz (Nat.le_of_eq (Nat.two_mul k).symm) (Nat.mul_le_mul_right U hq2_le5)
  have hzLHS : ZeroAbove Γ LHS (3 * k + 2) (((bprW k) + 16) ^ 10 * U) := by
    have hz := zeroAbove_mulVecW_u (M := M_b1) (c₁ := 1) (c₂ := 1)
      (U := ((bprW k) + 16) ^ 5 * U)
      (Nat.le_trans hΓ (Nat.le_trans hM_M2 hM2_b1))
      (maxSz_mono (maxSz_mulVecW_simple hF1_sz hF2_sz) (mulSz_le_barSz (bprW k) M2))
      (maxSz_mono hCr_sz hM2_b1) hMb1_1
      (Nat.le_trans (hbarN 1 (by decide)) (Nat.le_mul_of_pos_left U (bar_pow_pos (bprW k) 5)))
      (by rw [Nat.one_mul]; exact hzF12)
      (zeroAbove_mono hzCr (Nat.le_refl k)
        (by rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left U (bar_pow_pos (bprW k) 5)))
    refine zeroAbove_mono hz (by omega) ?_
    calc _ ≤ ((bprW k) + 16) ^ 5 * (((bprW k) + 16) ^ 5 * U) := Nat.mul_le_mul_right _ hq2_le5
      _ = ((bprW k) + 16) ^ 10 * U := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  have hzRHS : ZeroAbove Γ RHS (3 * k + 2) (((bprW k) + 16) ^ 10 * U) := by
    have hz := zeroAbove_mulVecW_u (M := M2) (c₁ := 1) (c₂ := 1) (U := U)
      (Nat.le_trans hΓ hM_M2) hFs_sz hCr1_sz hM2_1 (hbarN 0 (by decide))
      (by rw [Nat.one_mul]; exact hzFs) (by rw [Nat.one_mul]; exact hzCr1)
    exact zeroAbove_mono hz (by omega) (Nat.mul_le_mul_right U (Nat.le_trans hq2_le5 (bar_pow_le (by decide))))
  let ψ := modEqForm (bprW k) (3 * k + 2) m LHS RHS
  have hψ_sz : ψ.bSize ≤ M_b3 :=
    Nat.le_trans (bSize_modEqForm_le hLHS_sz hRHS_sz hMb1_1 (3 * k + 2) m)
      (Nat.le_trans (addSz_mono (W := bprW k) (addSz_mulSz2_le_barSz (bprW k) M_b1))
        (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M_b2)))
  have hm_3k2 : m < 2 ^ (3 * k + 2) :=
    Nat.lt_of_le_of_lt hmk (Nat.lt_of_lt_of_le
      (by rw [Nat.pow_succ 2 k]; have hp : 0 < 2 ^ k := Nat.pow_pos (by decide); omega : 2 ^ k < 2 ^ (k + 1))
      (two_pow_le_two_pow (by omega)))
  -- Prove each of the 8 Boolean branches `(b₁, b₂, b_c)` derives `ψ`.
  have hbranch : ∀ b₁ b₂ b_c : Bool,
      FDerives ((((Γ.and (litForm φ₁ b₁)).and (litForm φ₂ b₂)).and (litForm φ_c b_c))) ψ
        (((bprW k) + 16) ^ 116 * U) := by
    intro b₁ b₂ b_c
    let Γ_b := ((Γ.and (litForm φ₁ b₁)).and (litForm φ₂ b₂)).and (litForm φ_c b_c)
    have hΓb_sz : Γ_b.bSize ≤ M_b2 := by
      have h0 : (Γ.and (litForm φ₁ b₁)).bSize ≤ addSz (bprW k) M2 :=
        bSize_and_le_addSz (Nat.le_trans hΓ hM_M2)
          (Nat.le_trans (bSize_litForm hφ1 b₁)
            (Nat.le_trans (succ_le_four_add_five M1) (four_add_five_le_addSz (bprW k) M1)))
      have h01 : ((Γ.and (litForm φ₁ b₁)).and (litForm φ₂ b₂)).bSize ≤ M_b1 :=
        Nat.le_trans (bSize_and_le_addSz h0
          (Nat.le_trans (bSize_litForm hφ2 b₂)
            (Nat.le_trans (succ_le_four_add_five M1)
              (Nat.le_trans (four_add_five_le_addSz (bprW k) M1) (le_addSz (bprW k) M2).1))))
          (addSz2_le_barSz (bprW k) M2)
      exact Nat.le_trans (bSize_and_le_addSz h01
        (Nat.le_trans (bSize_litForm hφc b_c)
          (Nat.le_trans (succ_le_four_add_five M1) (Nat.le_trans (four_add_five_le_addSz (bprW k) M1) hM2_b1))))
        (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M_b1))
    have hbr := branch3_derivs b₁ b₂ b_c (Nat.le_trans hΓ hM_M1) hφ1 hφ2 hφc
    have hC_U : ruleCost7 (addSz 0 (addSz 0 M1)) ≤ U :=
      Nat.le_trans (ruleCost7_mono (Nat.le_trans
        (addSz_mono_W (Nat.zero_le (bprW k)) (addSz_mono_W (Nat.zero_le (bprW k)) (Nat.le_refl M1)))
        (Nat.le_trans (addSz2_le_barSz (bprW k) M1)
          (Nat.le_trans (barSz_mono (W := bprW k) hM1_M2) (orderBound_bounds (bprW k) M_b1).1))))
        (Nat.le_trans (ruleCost7_orderBound_le_barStep
          (Nat.le_trans (le_barSz (bprW k) M_b1).1 (le_addSz (bprW k) _).1)) (hbarN 1 (by decide)))
    let x := sqPowMod g m r
    let s := xor b₁ (xor b₂ b_c)
    let c' := (b₁ && b₂) || ((b₁ || b₂) && b_c)
    let v₁ := if b₁ then x else 1
    let v₂ := if b₂ then x else 1
    let v_c := if b_c then x else 1
    let v_s := if s then x else 1
    let v_c' := if c' then (x * x) % m else 1
    have hx_k : x < 2 ^ k := Nat.lt_of_lt_of_le (sqPowMod_lt (by omega) r) hmk
    have hx2_k : (x * x) % m < 2 ^ k := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmk
    have h1_k : 1 < 2 ^ k := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (two_pow_le_two_pow hk)
    have hv1_k : v₁ < 2 ^ k := by dsimp only [v₁]; cases b₁ with | false => exact h1_k | true => exact hx_k
    have hv2_k : v₂ < 2 ^ k := by dsimp only [v₂]; cases b₂ with | false => exact h1_k | true => exact hx_k
    have hvc_k : v_c < 2 ^ k := by dsimp only [v_c]; cases b_c with | false => exact h1_k | true => exact hx_k
    have hvs_k : v_s < 2 ^ k := by dsimp only [v_s]; cases s with | false => exact h1_k | true => exact hx_k
    have hvc1_k : v_c' < 2 ^ k := by dsimp only [v_c']; cases c' with | false => exact h1_k | true => exact hx2_k
    have hrc7_b2_U : ruleCost7 M_b2 ≤ U :=
      Nat.le_trans (ruleCost7_mono (orderBound_bounds (bprW k) M_b2).1)
        (Nat.le_trans (ruleCost7_orderBound_le_barStep
          (Nat.le_trans (le_barSz (bprW k) M_b2).1 (le_addSz (bprW k) _).1)) (hbarN 2 (by decide)))
    have h2U_pow1 : U + ruleCost7 M_b2 ≤ ((bprW k) + 16) ^ 1 * U := by
      have hg : ∀ r u : Nat, r ≤ u → u + r ≤ 2 * u := fun _ _ _ => by omega
      exact Nat.le_trans (hg _ U hrc7_b2_U) (Nat.mul_le_mul_right U (c_le_bar_pow1 (bprW k) (by decide)))
    have hF1_v : FVecEq Γ_b F₁ (constVec (bprW k) v₁) (((bprW k) + 16) ^ 1 * U) := by
      dsimp only [F₁, modExpFactor]; rw [dite_pos_cf hrW]
      exact fveceq_mono (frege_iteVec_bool b₁ hΓb_sz
        (Nat.le_trans hφ1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_b1 hMb1_b2))) hMb2_1
        (hbr.2.1.mono hC_U)) h2U_pow1
    have hF2_v : FVecEq Γ_b F₂ (constVec (bprW k) v₂) (((bprW k) + 16) ^ 1 * U) := by
      dsimp only [F₂, modExpFactor]; rw [dite_pos_cf hrW]
      exact fveceq_mono (frege_iteVec_bool b₂ hΓb_sz
        (Nat.le_trans hφ2 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_b1 hMb1_b2))) hMb2_1
        (hbr.2.2.1.mono hC_U)) h2U_pow1
    have hCr_v : FVecEq Γ_b Cr (constVec (bprW k) v_c) (((bprW k) + 16) ^ 1 * U) :=
      fveceq_mono (frege_iteVec_bool b_c hΓb_sz
        (Nat.le_trans hφc (Nat.le_trans hM1_M2 (Nat.le_trans hM2_b1 hMb1_b2))) hMb2_1
        (hbr.2.2.2.1.mono hC_U)) h2U_pow1
    have hFs_v : FVecEq Γ_b Fs (constVec (bprW k) v_s) (((bprW k) + 16) ^ 1 * U) := by
      dsimp only [Fs, modExpFactor]; rw [dite_pos_cf hrW]
      have hxs : (addVecW e₁ e₂ ⟨r, hrW⟩).bSize ≤ M_b2 :=
        Nat.le_trans (maxSz_addVecW_simple he₁ he₂ ⟨r, hrW⟩) (Nat.le_trans hM1_M2 (Nat.le_trans hM2_b1 hMb1_b2))
      exact fveceq_mono (frege_iteVec_bool s hΓb_sz hxs hMb2_1 (hbr.2.2.2.2.1.mono hC_U)) h2U_pow1
    have hCr1_v : FVecEq Γ_b Cr1 (constVec (bprW k) v_c') (((bprW k) + 16) ^ 1 * U) := by
      dsimp only [Cr1, carryFactor, sqPowMod]
      have hcb1_eq : carryBit e₁ e₂ (r + 1) =
          BForm.or (.and φ₁ φ₂) (.and (.or φ₁ φ₂) φ_c) := by
        dsimp only [carryBit]; exact dite_pos_cf hrW _ _
      rw [hcb1_eq]
      have hcb1_sz : (BForm.or (.and φ₁ φ₂) (.and (.or φ₁ φ₂) φ_c)).bSize ≤ M_b2 := by
        rw [← hcb1_eq]
        exact Nat.le_trans (bSize_carryBit_addSz he₁ he₂ hr1W) (Nat.le_trans hM1_M2 (Nat.le_trans hM2_b1 hMb1_b2))
      exact fveceq_mono (frege_iteVec_bool c' hΓb_sz hcb1_sz hMb2_1 (hbr.2.2.2.2.2.mono hC_U)) h2U_pow1
    -- Bounds on products of constants:
    have hv12_lt : v₁ * v₂ < 2 ^ (2 * k) := by
      rw [Nat.two_mul, Nat.pow_add]; exact mul_lt_mul_of_lt hv1_k hv2_k
    have hv12c_lt : (v₁ * v₂) * v_c < 2 ^ (3 * k) := by
      rw [show 3 * k = 2 * k + k by omega, Nat.pow_add]; exact mul_lt_mul_of_lt hv12_lt hvc_k
    have hvsc1_lt : v_s * v_c' < 2 ^ (2 * k) := by
      rw [Nat.two_mul, Nat.pow_add]; exact mul_lt_mul_of_lt hvs_k hvc1_k
    have hv12_W : v₁ * v₂ < 2 ^ (bprW k) := Nat.lt_of_lt_of_le hv12_lt (two_pow_le_two_pow (two_mul_k_le_bprW k))
    have hv12c_W : (v₁ * v₂) * v_c < 2 ^ (bprW k) := by
      have h32 : (v₁ * v₂) * v_c < 2 ^ (3 * k + 2) := Nat.lt_of_lt_of_le hv12c_lt (two_pow_le_two_pow (by omega))
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 0) (exp3_add_lt_bprW h32 (Nat.pow_pos (by decide)))
    have hvsc1_W : v_s * v_c' < 2 ^ (bprW k) := Nat.lt_of_lt_of_le hvsc1_lt (two_pow_le_two_pow (two_mul_k_le_bprW k))
    -- Evaluate LHS = constVec ((v₁ * v₂) * v_c) and RHS = constVec (v_s * v_c') under Γ_b:
    have hrc_b3 : ruleCost M_b3 ≤ U :=
      Nat.le_trans (ruleCost_le_barStep
        (Nat.le_trans (le_barSz (bprW k) M_b3).1 (le_addSz (bprW k) _).1)) (hbarN 3 (by decide))
    have hm12_a := frege_mulVecW_cong_pow (M := M_b2) (a := 1) (b := 1) (U := U)
      hΓb_sz (maxSz_mono hF1_sz (Nat.le_trans hM2_b1 hMb1_b2))
      (maxSz_mono (maxSz_constVec (bprW k) v₁) hMb2_1)
      (maxSz_mono hF2_sz (Nat.le_trans hM2_b1 hMb1_b2))
      (maxSz_mono (maxSz_constVec (bprW k) v₂) hMb2_1) hMb2_1
      (Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M_b2).1) (hbarN 2 (by decide)))
      hF1_v hF2_v
    have hm12_b := frege_mulVecW_constVec_lt hΓb_sz hMb2_1 hv12_W (hbarN 2 (by decide))
    have hm12 : FVecEq Γ_b (mulVecW F₁ F₂) (constVec (bprW k) (v₁ * v₂)) (((bprW k) + 16) ^ 6 * U) := by
      have htr := fveceq_trans (Nat.le_trans hΓb_sz hMb2_b3)
        (maxSz_mono (maxSz_mulVecW_simple hF1_sz hF2_sz)
          (Nat.le_trans (mulSz_le_barSz (bprW k) M2) (Nat.le_trans hMb1_b2 hMb2_b3)))
        (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec (bprW k) v₁) hMb2_1)
          (maxSz_mono (maxSz_constVec (bprW k) v₂) hMb2_1)) (mulSz_le_barSz (bprW k) M_b2))
        (maxSz_mono (maxSz_constVec (bprW k) _) hMb3_1) hm12_a hm12_b
      refine fveceq_mono htr ?_
      have hU5 : U ≤ ((bprW k) + 16) ^ 5 * U := Nat.le_mul_of_pos_left U (bar_pow_pos (bprW k) 5)
      have hs : ((bprW k) + 16) ^ 5 * U + U + ruleCost M_b3 ≤ 3 * (((bprW k) + 16) ^ 5 * U) := by
        have hg : ∀ x u r : Nat, u ≤ x → r ≤ x → x + u + r ≤ 3 * x := fun _ _ _ _ _ => by omega
        exact hg _ U _ hU5 (Nat.le_trans hrc_b3 hU5)
      rw [← Nat.mul_assoc 3] at hs
      exact Nat.le_trans hs (small_mul_pow_le (a := 5) (c := 3) (by decide))
    have hLHS_a := frege_mulVecW_cong_pow (M := M_b2) (a := 6) (b := 1) (U := U)
      hΓb_sz
      (maxSz_mono (maxSz_mulVecW_simple hF1_sz hF2_sz) (Nat.le_trans (mulSz_le_barSz (bprW k) M2) hMb1_b2))
      (maxSz_mono (maxSz_constVec (bprW k) _) hMb2_1)
      (maxSz_mono hCr_sz (Nat.le_trans hM2_b1 hMb1_b2))
      (maxSz_mono (maxSz_constVec (bprW k) v_c) hMb2_1) hMb2_1
      (Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M_b2).1) (hbarN 2 (by decide)))
      hm12 hCr_v
    have hLHS_b := frege_mulVecW_constVec_lt hΓb_sz hMb2_1 hv12c_W (hbarN 2 (by decide))
    have hLHS_eq : FVecEq Γ_b LHS (constVec (bprW k) ((v₁ * v₂) * v_c))
        (((bprW k) + 16) ^ 11 * U) := by
      have htr := fveceq_trans (Nat.le_trans hΓb_sz hMb2_b3)
        (maxSz_mono hLHS_sz (Nat.le_trans hMb1_b2 hMb2_b3))
        (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec (bprW k) _) hMb2_1)
          (maxSz_mono (maxSz_constVec (bprW k) v_c) hMb2_1)) (mulSz_le_barSz (bprW k) M_b2))
        (maxSz_mono (maxSz_constVec (bprW k) _) hMb3_1) hLHS_a hLHS_b
      refine fveceq_mono htr ?_
      have hU10 : U ≤ ((bprW k) + 16) ^ 10 * U := Nat.le_mul_of_pos_left U (bar_pow_pos (bprW k) 10)
      have hs : ((bprW k) + 16) ^ 10 * U + U + ruleCost M_b3 ≤ 3 * (((bprW k) + 16) ^ 10 * U) := by
        have hg : ∀ x u r : Nat, u ≤ x → r ≤ x → x + u + r ≤ 3 * x := fun _ _ _ _ _ => by omega
        exact hg _ U _ hU10 (Nat.le_trans hrc_b3 hU10)
      rw [← Nat.mul_assoc 3] at hs
      exact Nat.le_trans hs (small_mul_pow_le (a := 10) (c := 3) (by decide))
    have hRHS_a := frege_mulVecW_cong_pow (M := M_b2) (a := 1) (b := 1) (U := U)
      hΓb_sz (maxSz_mono hFs_sz (Nat.le_trans hM2_b1 hMb1_b2))
      (maxSz_mono (maxSz_constVec (bprW k) v_s) hMb2_1)
      (maxSz_mono hCr1_sz (Nat.le_trans hM2_b1 hMb1_b2))
      (maxSz_mono (maxSz_constVec (bprW k) v_c') hMb2_1) hMb2_1
      (Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M_b2).1) (hbarN 2 (by decide)))
      hFs_v hCr1_v
    have hRHS_b := frege_mulVecW_constVec_lt hΓb_sz hMb2_1 hvsc1_W (hbarN 2 (by decide))
    have hRHS_eq : FVecEq Γ_b RHS (constVec (bprW k) (v_s * v_c')) (((bprW k) + 16) ^ 6 * U) := by
      have htr := fveceq_trans (Nat.le_trans hΓb_sz hMb2_b3)
        (maxSz_mono hRHS_sz (Nat.le_trans hMb1_b2 hMb2_b3))
        (maxSz_mono (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec (bprW k) v_s) hMb2_1)
          (maxSz_mono (maxSz_constVec (bprW k) v_c') hMb2_1)) (mulSz_le_barSz (bprW k) M_b2))
        (maxSz_mono (maxSz_constVec (bprW k) _) hMb3_1) hRHS_a hRHS_b
      refine fveceq_mono htr ?_
      have hU5 : U ≤ ((bprW k) + 16) ^ 5 * U := Nat.le_mul_of_pos_left U (bar_pow_pos (bprW k) 5)
      have hs : ((bprW k) + 16) ^ 5 * U + U + ruleCost M_b3 ≤ 3 * (((bprW k) + 16) ^ 5 * U) := by
        have hg : ∀ x u r : Nat, u ≤ x → r ≤ x → x + u + r ≤ 3 * x := fun _ _ _ _ _ => by omega
        exact hg _ U _ hU5 (Nat.le_trans hrc_b3 hU5)
      rw [← Nat.mul_assoc 3] at hs
      exact Nat.le_trans hs (small_mul_pow_le (a := 5) (c := 3) (by decide))
    -- Combine via fmodeq_ne_const_eq + fmodeq_ne_trans_u at M_b2:
    have hv12c_3k2 : (v₁ * v₂) * v_c < 2 ^ (3 * k + 2) := Nat.lt_of_lt_of_le hv12c_lt (two_pow_le_two_pow (by omega))
    have hvsc1_3k2 : v_s * v_c' < 2 ^ (3 * k + 2) := Nat.lt_of_lt_of_le hvsc1_lt (two_pow_le_two_pow (by omega))
    have hm_mid : Nonempty (FModEq Γ_b m (3 * k + 2) M_b2
        (constVec (bprW k) ((v₁ * v₂) * v_c)) (constVec (bprW k) (v_s * v_c'))
        (((bprW k) + 16) ^ 3 * U)) :=
      fmodeq_ne_mono (fmodeq_ne_const_eq hΓb_sz hMb2_1 hv12c_3k2 hvsc1_3k2
        (exp3_add_lt_bprW hv12c_3k2 hvsc1_3k2) (carry_branch_mod_eq x m b₁ b₂ b_c))
        (Nat.le_refl _) hMb2_1 (Nat.mul_le_mul_left _ (hbarN 2 (by decide)))
    have hrc_mul_b2 : ruleCost (mulSz (bprW k) M_b2) ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_b2)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))) (hbarN 3 (by decide))
    have hvs_mul_b2 : vecStep (bprW k) (mulSz (bprW k) M_b2) ≤ U :=
      Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_b2)
        (le_addSz (bprW k) _).1)) (hbarN 2 (by decide))
    have hm_L : Nonempty (FModEq Γ_b m (3 * k + 2) M_b2
        LHS (constVec (bprW k) ((v₁ * v₂) * v_c)) (((bprW k) + 16) ^ 13 * U)) :=
      fmodeq_ne_of_fveceq_u (m := m) (K := 3 * k + 2) (a := 11)
        hΓb_sz (maxSz_mono hLHS_sz hMb1_b2) (maxSz_mono (maxSz_constVec (bprW k) _) hMb2_1)
        hMb2_1 hrc_mul_b2 hvs_mul_b2 hLHS_eq
    have hm_R0 : Nonempty (FModEq Γ_b m (3 * k + 2) M_b2
        RHS (constVec (bprW k) (v_s * v_c')) (((bprW k) + 16) ^ 8 * U)) :=
      fmodeq_ne_of_fveceq_u (m := m) (K := 3 * k + 2) (a := 6)
        hΓb_sz (maxSz_mono hRHS_sz hMb1_b2) (maxSz_mono (maxSz_constVec (bprW k) _) hMb2_1)
        hMb2_1 hrc_mul_b2 hvs_mul_b2 hRHS_eq
    have hm_R : Nonempty (FModEq Γ_b m (3 * k + 2) M_b2
        (constVec (bprW k) (v_s * v_c')) RHS (((bprW k) + 16) ^ 9 * U)) :=
      fmodeq_ne_symm_u hΓb_sz (maxSz_mono hRHS_sz hMb1_b2)
        (maxSz_mono (maxSz_constVec (bprW k) _) hMb2_1) hMb2_1
        (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mulSz_le_barSz (bprW k) M_b2)
          (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))) (hbarN 3 (by decide)))
        hm_R0
    have htr1 := fmodeq_ne_trans_u (M := M_b2) (a := 13) (b := 3) (U := U)
      hΓb_sz (maxSz_mono hLHS_sz hMb1_b2) (maxSz_mono (maxSz_constVec (bprW k) _) hMb2_1)
      (maxSz_mono (maxSz_constVec (bprW k) _) hMb2_1) hMb2_1
      (Nat.le_trans (barStep_mono (W := bprW k)
        (Nat.le_trans (mulSz_mono (W := bprW k) (le_addSz (bprW k) (addSz (bprW k) M_b2)).1)
          (mulSz_addSz2_le_barSz (bprW k) M_b2))) (hbarN 3 (by decide)))
      hm_L hm_mid
    have htr2 := fmodeq_ne_trans_u (M := addSz (bprW k) M_b2) (a := 22) (b := 9) (U := U)
      (Nat.le_trans hΓb_sz (le_addSz (bprW k) M_b2).1)
      (maxSz_mono hLHS_sz (Nat.le_trans hMb1_b2 (le_addSz (bprW k) M_b2).1))
      (maxSz_mono (maxSz_constVec (bprW k) _) (Nat.le_trans hMb2_1 (le_addSz (bprW k) M_b2).1))
      (maxSz_mono hRHS_sz (Nat.le_trans hMb1_b2 (le_addSz (bprW k) M_b2).1))
      (Nat.le_trans hMb2_1 (le_addSz (bprW k) M_b2).1)
      (Nat.le_trans (barStep_mono (W := bprW k) (mulSz_addSz2_le_barSz (bprW k) M_b2)) (hbarN 3 (by decide)))
      htr1 (fmodeq_ne_mono hm_R (Nat.le_succ _) (le_addSz (bprW k) M_b2).1 (Nat.le_refl _))
    have hm_b3 : Nonempty (FModEq Γ_b m (3 * k + 4) M_b3 LHS RHS (((bprW k) + 16) ^ 31 * U)) :=
      fmodeq_ne_mono htr2 (Nat.le_refl _) (addSz2_le_barSz (bprW k) M_b2) (Nat.le_refl _)
    -- Pull back hzLHS and hzRHS to Γ_b and pack into ψ:
    have hrc_4b2 : ruleCost (4 * M_b2 + 5) ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (four_add_five_le_addSz (bprW k) M_b2)
        (Nat.le_trans (le_addSz (bprW k) _).1
          (Nat.le_trans (addSz2_le_barSz (bprW k) M_b2)
            (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))))) (hbarN 3 (by decide))
    have hz_pb_cost : U + ((bprW k) + 16) ^ 10 * U + ruleCost (4 * M_b2 + 5) ≤
        ((bprW k) + 16) ^ 11 * U := by
      have hU10 : U ≤ ((bprW k) + 16) ^ 10 * U := Nat.le_mul_of_pos_left U (bar_pow_pos (bprW k) 10)
      have hs : U + ((bprW k) + 16) ^ 10 * U + ruleCost (4 * M_b2 + 5) ≤
          3 * (((bprW k) + 16) ^ 10 * U) := by
        have hg : ∀ u x r : Nat, u ≤ x → r ≤ x → u + x + r ≤ 3 * x := fun _ _ _ _ _ => by omega
        exact hg U _ _ hU10 (Nat.le_trans hrc_4b2 hU10)
      rw [← Nat.mul_assoc 3] at hs
      exact Nat.le_trans hs (small_mul_pow_le (a := 10) (c := 3) (by decide))
    have hzLHS_b : ZeroAbove Γ_b LHS (3 * k + 2) (((bprW k) + 16) ^ 11 * U) :=
      zeroAbove_mono (zeroAbove_pullback (M := M_b2) hΓb_sz
        (Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_b1 hMb1_b2)))
        (maxSz_mono hLHS_sz hMb1_b2) (hbr.1.mono hC_U) hzLHS) (Nat.le_refl _) hz_pb_cost
    have hzRHS_b : ZeroAbove Γ_b RHS (3 * k + 2) (((bprW k) + 16) ^ 11 * U) :=
      zeroAbove_mono (zeroAbove_pullback (M := M_b2) hΓb_sz
        (Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_b1 hMb1_b2)))
        (maxSz_mono hRHS_sz hMb1_b2) (hbr.1.mono hC_U) hzRHS) (Nat.le_refl _) hz_pb_cost
    have hkw_mod : 2 * (3 * k + 4) + 8 ≤ bprW k := by
      have hg : ∀ kk w : Nat, 2 * (12 * kk + 24) + 8 ≤ w → 2 * (3 * kk + 4) + 8 ≤ w :=
        fun _ _ _ => by omega
      exact hg k (bprW k) (bpr_exp_mod_width k)
    have hpk := fmodeq_ne_pack_rem (M := M_b2) (M' := M_b3) (K := 3 * k + 2) (K' := 3 * k + 4)
      hΓb_sz (maxSz_mono hLHS_sz hMb1_b2) (maxSz_mono hRHS_sz hMb1_b2) hMb2_1
      (mulSz_le_barSz (bprW k) M_b2) (Nat.le_of_lt hm2) hm_3k2 (by omega)
      (bpr_exp3_width k) hkw_mod hzLHS_b hzRHS_b hm_b3
    refine hpk.mono ?_
    have hbar_b3 : barStep (bprW k) (barSzN (bprW k) 2 M_b3) ≤ U := by
      dsimp only [M_b3]; rw [barSzN_add]; exact hbarN 5 (by decide)
    have hdc := divConstUnit_le_bar2 (S₀ := ((bprW k) + 16) ^ 11 * U) (c := 31)
      (Nat.mul_le_mul_right U (bar_pow_le (show 11 ≤ 31 by decide))) hbar_b3
    have hsum : ((bprW k) + 16) ^ 31 * U +
        divConstUnit (bprW k) M_b3 (((bprW k) + 16) ^ 11 * U) ≤ ((bprW k) + 16) ^ 32 * U := by
      have hs : ((bprW k) + 16) ^ 31 * U +
          divConstUnit (bprW k) M_b3 (((bprW k) + 16) ^ 11 * U) ≤
          3 * (((bprW k) + 16) ^ 31 * U) := by
        have hg : ∀ x d : Nat, d ≤ 2 * x → x + d ≤ 3 * x := fun _ _ _ => by omega
        exact hg _ _ hdc
      rw [← Nat.mul_assoc 3] at hs
      exact Nat.le_trans hs (small_mul_pow_le (a := 31) (c := 3) (by decide))
    calc _ ≤ ((bprW k) + 16) ^ 82 * (((bprW k) + 16) ^ 32 * U) := Nat.mul_le_mul_left _ hsum
      _ = ((bprW k) + 16) ^ 114 * U := by rw [← Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ ((bprW k) + 16) ^ 116 * U := Nat.mul_le_mul_right U (bar_pow_le (by decide))
  -- Eliminate φ_c, then φ₂, then φ₁ via 3 case splits:
  have hrc_b3 : ruleCost M_b3 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep
      (Nat.le_trans (le_barSz (bprW k) M_b3).1 (le_addSz (bprW k) _).1)) (hbarN 3 (by decide))
  have hφ1_b3 : φ₁.bSize ≤ M_b3 :=
    Nat.le_trans hφ1 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_b1 (Nat.le_trans hMb1_b2 hMb2_b3)))
  have hφ2_b3 : φ₂.bSize ≤ M_b3 :=
    Nat.le_trans hφ2 (Nat.le_trans hM1_M2 (Nat.le_trans hM2_b1 (Nat.le_trans hMb1_b2 hMb2_b3)))
  have hφc_b3 : φ_c.bSize ≤ M_b3 :=
    Nat.le_trans hφc (Nat.le_trans hM1_M2 (Nat.le_trans hM2_b1 (Nat.le_trans hMb1_b2 hMb2_b3)))
  have hcs2 : ∀ b₁ b₂ : Bool,
      FDerives ((Γ.and (litForm φ₁ b₁)).and (litForm φ₂ b₂)) ψ (((bprW k) + 16) ^ 117 * U) :=
    fun b₁ b₂ => by
      have h0 : (Γ.and (litForm φ₁ b₁)).bSize ≤ addSz (bprW k) M2 :=
        bSize_and_le_addSz (Nat.le_trans hΓ hM_M2)
          (Nat.le_trans (bSize_litForm hφ1 b₁)
            (Nat.le_trans (succ_le_four_add_five M1) (four_add_five_le_addSz (bprW k) M1)))
      have h01 : ((Γ.and (litForm φ₁ b₁)).and (litForm φ₂ b₂)).bSize ≤ M_b3 :=
        Nat.le_trans (bSize_and_le_addSz h0
          (Nat.le_trans (bSize_litForm hφ2 b₂)
            (Nat.le_trans (succ_le_four_add_five M1)
              (Nat.le_trans (four_add_five_le_addSz (bprW k) M1) (le_addSz (bprW k) M2).1))))
          (Nat.le_trans (addSz2_le_barSz (bprW k) M2) (Nat.le_trans hMb1_b2 hMb2_b3))
      exact caseSplit_cost_le h01 hφc_b3 hψ_sz hrc_b3 (hbranch b₁ b₂ true) (hbranch b₁ b₂ false)
  have hcs1 : ∀ b₁ : Bool,
      FDerives (Γ.and (litForm φ₁ b₁)) ψ (((bprW k) + 16) ^ 118 * U) := fun b₁ => by
    have h0 : (Γ.and (litForm φ₁ b₁)).bSize ≤ M_b3 :=
      Nat.le_trans (bSize_and_le_addSz (Nat.le_trans hΓ hM_M2)
        (Nat.le_trans (bSize_litForm hφ1 b₁)
          (Nat.le_trans (succ_le_four_add_five M1) (four_add_five_le_addSz (bprW k) M1))))
        (Nat.le_trans (le_addSz (bprW k) _).1
          (Nat.le_trans (addSz2_le_barSz (bprW k) M2) (Nat.le_trans hMb1_b2 hMb2_b3)))
    exact caseSplit_cost_le h0 hφ2_b3 hψ_sz hrc_b3 (hcs2 b₁ true) (hcs2 b₁ false)
  have hψ : FDerives Γ ψ (((bprW k) + 16) ^ 119 * U) :=
    caseSplit_cost_le (Nat.le_trans hΓ (Nat.le_trans hM_M2
      (Nat.le_trans hM2_b1 (Nat.le_trans hMb1_b2 hMb2_b3))))
      hφ1_b3 hψ_sz hrc_b3 (hcs1 true) (hcs1 false)
  -- Unpack ψ back into Nonempty (FModEq ...):
  have hun := fmodeq_ne_unpack_rem (M := M_b1) (K := 3 * k + 2)
    (Nat.le_trans hΓ (Nat.le_trans hM_M2 hM2_b1)) hLHS_sz hRHS_sz hMb1_1
    (Nat.le_of_lt hm2) hm_3k2 (bpr_exp3_width k) hzLHS hzRHS hψ
  refine fmodeq_ne_mono hun (Nat.le_refl _) (mulSz_le_barSz (bprW k) M_b1) ?_
  have hbar_b1 : barStep (bprW k) (barSzN (bprW k) 2 M_b1) ≤ U := by
    dsimp only [M_b1]; rw [barSzN_add]; exact hbarN 3 (by decide)
  have hdc := divConstUnit_le_bar2 (S₀ := ((bprW k) + 16) ^ 10 * U) (c := 119)
    (Nat.mul_le_mul_right U (bar_pow_le (show 10 ≤ 119 by decide))) hbar_b1
  have hsum : ((bprW k) + 16) ^ 119 * U +
      divConstUnit (bprW k) M_b1 (((bprW k) + 16) ^ 10 * U) ≤ ((bprW k) + 16) ^ 120 * U := by
    have hs : ((bprW k) + 16) ^ 119 * U +
        divConstUnit (bprW k) M_b1 (((bprW k) + 16) ^ 10 * U) ≤
        3 * (((bprW k) + 16) ^ 119 * U) := by
      have hg : ∀ x d : Nat, d ≤ 2 * x → x + d ≤ 3 * x := fun _ _ _ => by omega
      exact hg _ _ hdc
    rw [← Nat.mul_assoc 3] at hs
    exact Nat.le_trans hs (small_mul_pow_le (a := 119) (c := 3) (by decide))
  calc _ ≤ ((bprW k) + 16) ^ 40 * (((bprW k) + 16) ^ 120 * U) := Nat.mul_le_mul_left _ hsum
    _ = ((bprW k) + 16) ^ 160 * U := by rw [← Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ bprScale (bprW k) * U := Nat.mul_le_mul_right U (bar_pow_le_bprScale (by decide))

private theorem fmodeq_ne_trans7_u {W M K a U m : Nat} {Γ : BForm}
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : BVec W}
    (hΓ : Γ.bSize ≤ M)
    (h0 : X₀.maxSz M) (h1 : X₁.maxSz M) (h2 : X₂.maxSz M) (h3 : X₃.maxSz M)
    (h4 : X₄.maxSz M) (h5 : X₅.maxSz M) (h6 : X₆.maxSz M) (h7 : X₇.maxSz M)
    (hM : 1 ≤ M) (hbar : barStep W (barSzN W 2 M) ≤ U)
    (e1 : Nonempty (FModEq Γ m K M X₀ X₁ ((W + 16) ^ a * U)))
    (e2 : Nonempty (FModEq Γ m K M X₁ X₂ ((W + 16) ^ a * U)))
    (e3 : Nonempty (FModEq Γ m K M X₂ X₃ ((W + 16) ^ a * U)))
    (e4 : Nonempty (FModEq Γ m K M X₃ X₄ ((W + 16) ^ a * U)))
    (e5 : Nonempty (FModEq Γ m K M X₄ X₅ ((W + 16) ^ a * U)))
    (e6 : Nonempty (FModEq Γ m K M X₅ X₆ ((W + 16) ^ a * U)))
    (e7 : Nonempty (FModEq Γ m K M X₆ X₇ ((W + 16) ^ a * U))) :
    Nonempty (FModEq Γ m (K + 3) (barSzN W 2 M) X₀ X₇ ((W + 16) ^ (a + 27) * U)) := by
  let M_a1 := addSz W M
  let M_b1 := barSzN W 1 M
  let M_b2 := barSzN W 2 M
  have hM_a1 : M ≤ M_a1 := (le_addSz W M).1
  have hM_b1 : M ≤ M_b1 := (le_barSz W M).1
  have hb1_b2 : M_b1 ≤ M_b2 := (le_barSz W M_b1).1
  have hbar1 : barStep W M_b1 ≤ U := Nat.le_trans (barStep_mono (W := W) hb1_b2) hbar
  have hb_d1 : barStep W (mulSz W (addSz W M)) ≤ U :=
    Nat.le_trans (barStep_mono (W := W)
      (Nat.le_trans (mulSz_mono (W := W) (le_addSz W (addSz W M)).1) (mulSz_addSz2_le_barSz W M))) hbar1
  have t12 : Nonempty (FModEq Γ m (K + 1) M_a1 X₀ X₂ ((W + 16) ^ (a + 9) * U)) :=
    fmodeq_ne_mono (fmodeq_ne_trans_u hΓ h0 h1 h2 hM hb_d1 e1 e2)
      (Nat.le_refl _) (Nat.le_refl _) (by rw [Nat.max_self]; exact Nat.le_refl _)
  have t34 : Nonempty (FModEq Γ m (K + 1) M_a1 X₂ X₄ ((W + 16) ^ (a + 9) * U)) :=
    fmodeq_ne_mono (fmodeq_ne_trans_u hΓ h2 h3 h4 hM hb_d1 e3 e4)
      (Nat.le_refl _) (Nat.le_refl _) (by rw [Nat.max_self]; exact Nat.le_refl _)
  have t56 : Nonempty (FModEq Γ m (K + 1) M_a1 X₄ X₆ ((W + 16) ^ (a + 9) * U)) :=
    fmodeq_ne_mono (fmodeq_ne_trans_u hΓ h4 h5 h6 hM hb_d1 e5 e6)
      (Nat.le_refl _) (Nat.le_refl _) (by rw [Nat.max_self]; exact Nat.le_refl _)
  have t7' : Nonempty (FModEq Γ m (K + 1) M_a1 X₆ X₇ ((W + 16) ^ (a + 9) * U)) :=
    fmodeq_ne_mono e7 (Nat.le_succ K) hM_a1
      (Nat.mul_le_mul_right U (bar_pow_le (Nat.le_add_right a 9)))
  have hb_d2 : barStep W (mulSz W (addSz W M_a1)) ≤ U :=
    Nat.le_trans (barStep_mono (W := W) (mulSz_addSz2_le_barSz W M)) hbar1
  have t14 : Nonempty (FModEq Γ m (K + 2) M_b1 X₀ X₄ ((W + 16) ^ (a + 18) * U)) :=
    fmodeq_ne_mono (fmodeq_ne_trans_u (Nat.le_trans hΓ hM_a1)
      (maxSz_mono h0 hM_a1) (maxSz_mono h2 hM_a1) (maxSz_mono h4 hM_a1)
      (Nat.le_trans hM hM_a1) hb_d2 t12 t34)
      (Nat.le_refl _) (addSz2_le_barSz W M)
      (by rw [Nat.max_self, Nat.add_assoc a 9 9]; exact Nat.le_refl _)
  have t57 : Nonempty (FModEq Γ m (K + 2) M_b1 X₄ X₇ ((W + 16) ^ (a + 18) * U)) :=
    fmodeq_ne_mono (fmodeq_ne_trans_u (Nat.le_trans hΓ hM_a1)
      (maxSz_mono h4 hM_a1) (maxSz_mono h6 hM_a1) (maxSz_mono h7 hM_a1)
      (Nat.le_trans hM hM_a1) hb_d2 t56 t7')
      (Nat.le_refl _) (addSz2_le_barSz W M)
      (by rw [Nat.max_self, Nat.add_assoc a 9 9]; exact Nat.le_refl _)
  have hb_d3 : barStep W (mulSz W (addSz W M_b1)) ≤ U :=
    Nat.le_trans (barStep_mono (W := W)
      (Nat.le_trans (mulSz_mono (W := W) (le_addSz W (addSz W M_b1)).1)
        (mulSz_addSz2_le_barSz W M_b1))) hbar
  exact fmodeq_ne_mono (fmodeq_ne_trans_u (Nat.le_trans hΓ hM_b1)
    (maxSz_mono h0 hM_b1) (maxSz_mono h4 hM_b1) (maxSz_mono h7 hM_b1)
    (Nat.le_trans hM hM_b1) hb_d3 t14 t57)
    (Nat.le_refl _)
    (Nat.le_trans (le_addSz W _).1 (addSz2_le_barSz W M_b1))
    (by rw [Nat.max_self, Nat.add_assoc a 18 9]; exact Nat.le_refl _)

/-- Uniform `FModEq` witness-formula size ceiling for `frege_modExpConst_add`. -/
def modExpAddModSz (k M : Nat) : Nat :=
  barSzN (bprW k) 8 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))

/-- Uniform proof-cost unit for `frege_modExpConst_add`. -/
def modExpAddUnit (k M S₀ : Nat) : Nat :=
  let M2 := addSz (bprW k) (addSz (bprW k) M)
  barStep (bprW k) (barSzN (bprW k) 14 (intProdSz k M2)) +
    modProdUnit k M2 (ruleCost7 M2) + S₀

/-- `M ≤ modExpAddModSz k M`. -/
theorem le_modExpAddModSz (k M : Nat) (hM : 1 ≤ M) : M ≤ modExpAddModSz k M := by
  let M2 := addSz (bprW k) (addSz (bprW k) M)
  have h1 : M ≤ M2 := Nat.le_trans (le_addSz (bprW k) M).1 (le_addSz (bprW k) _).1
  exact Nat.le_trans h1 (Nat.le_trans (le_intProdSz k M2 (Nat.le_trans hM h1))
    (barSzN_le_add (bprW k) (intProdSz k M2) 0 8))

/-- `barSzN (bprW k) n (intProdSz k (addSz (bprW k) (addSz (bprW k) M))) ≤ modExpAddModSz k M`
whenever `n ≤ 8`. -/
theorem barSzN_le_modExpAddModSz (k M : Nat) {n : Nat} (hn : n ≤ 8) :
    barSzN (bprW k) n (intProdSz k (addSz (bprW k) (addSz (bprW k) M))) ≤ modExpAddModSz k M := by
  dsimp only [modExpAddModSz]
  have h := barSzN_le_add (bprW k) (intProdSz k (addSz (bprW k) (addSz (bprW k) M))) n (8 - n)
  rw [show n + (8 - n) = 8 by omega] at h
  exact h

attribute [irreducible] modExpAddModSz

private def modExpAddLHS (k m g : Nat) (e₁ e₂ : BVec (bprW k)) (r : Nat) : BVec (bprW k) :=
  mulVecW (modProdConst k m (modExpPrefix k m g e₁ r))
    (modProdConst k m (modExpPrefix k m g e₂ r))

private def modExpAddRHS (k m g : Nat) (e₁ e₂ : BVec (bprW k)) (r : Nat) : BVec (bprW k) :=
  mulVecW (modProdConst k m (modExpPrefix k m g (addVecW e₁ e₂) r))
    (carryFactor k m g e₁ e₂ r)

private def modExpAddInv (k m g : Nat) (e₁ e₂ : BVec (bprW k)) (r : Nat) : BForm :=
  modEqForm (bprW k) (2 * k + 2) m (modExpAddLHS k m g e₁ e₂ r) (modExpAddRHS k m g e₁ e₂ r)

private theorem modExpConst_add_step_aux {k M U m g r : Nat} {Γ : BForm}
    (e₁ e₂ : BVec (bprW k))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he₁ : e₁.maxSz M) (he₂ : e₂.maxSz M) (hM : 1 ≤ M) (hr : r < 2 * k)
    (hbarN : ∀ n ≤ 14,
      barStep (bprW k) (barSzN (bprW k) n (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))) ≤ U)
    (hmp_U : modProdUnit k (addSz (bprW k) (addSz (bprW k) M))
      (ruleCost7 (addSz (bprW k) (addSz (bprW k) M))) ≤ U)
    (hP1_b1 : ∀ t ≤ 2 * k,
      (modProdConst k m (modExpPrefix k m g e₁ t)).maxSz
        (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hP2_b1 : ∀ t ≤ 2 * k,
      (modProdConst k m (modExpPrefix k m g e₂ t)).maxSz
        (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hPs_b1 : ∀ t ≤ 2 * k,
      (modProdConst k m (modExpPrefix k m g (addVecW e₁ e₂) t)).maxSz
        (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hCr_b1 : ∀ t ≤ 2 * k,
      (carryFactor k m g e₁ e₂ t).maxSz
        (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hLHS_b2 : ∀ t ≤ 2 * k,
      (modExpAddLHS k m g e₁ e₂ t).maxSz
        (barSzN (bprW k) 2 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hRHS_b2 : ∀ t ≤ 2 * k,
      (modExpAddRHS k m g e₁ e₂ t).maxSz
        (barSzN (bprW k) 2 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hinv_sz : ∀ t ≤ 2 * k,
      (modExpAddInv k m g e₁ e₂ t).bSize ≤
        barSzN (bprW k) 4 (intProdSz k (addSz (bprW k) (addSz (bprW k) M))))
    (hzP1 : ∀ t ≤ 2 * k, ZeroAbove Γ (modProdConst k m (modExpPrefix k m g e₁ t)) k (bprScale (bprW k) * U))
    (hzP2 : ∀ t ≤ 2 * k, ZeroAbove Γ (modProdConst k m (modExpPrefix k m g e₂ t)) k (bprScale (bprW k) * U))
    (hzPs : ∀ t ≤ 2 * k,
      ZeroAbove Γ (modProdConst k m (modExpPrefix k m g (addVecW e₁ e₂) t)) k (bprScale (bprW k) * U))
    (hzCr : ∀ t ≤ 2 * k, ZeroAbove Γ (carryFactor k m g e₁ e₂ t) k (bprScale (bprW k) * U))
    (hzLHS : ∀ t ≤ 2 * k,
      ZeroAbove Γ (modExpAddLHS k m g e₁ e₂ t) (2 * k + 2) (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)))
    (hzRHS : ∀ t ≤ 2 * k,
      ZeroAbove Γ (modExpAddRHS k m g e₁ e₂ t) (2 * k + 2) (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U))) :
    FDerives (Γ.and (modExpAddInv k m g e₁ e₂ r)) (modExpAddInv k m g e₁ e₂ (r + 1))
      (bprScale (bprW k) ^ 8 * U) := by
  let M1 := addSz (bprW k) M
  let M2 := addSz (bprW k) M1
  let M_ip := intProdSz k M2
  have hM_M1 : M ≤ M1 := (le_addSz (bprW k) M).1
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hM1_M2 : M1 ≤ M2 := (le_addSz (bprW k) M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM1_1 hM1_M2
  have hM2_ip : M2 ≤ M_ip := le_intProdSz k M2 hM2_1
  have hMip_1 : 1 ≤ M_ip := Nat.le_trans hM2_1 hM2_ip
  let M_b1 := barSzN (bprW k) 1 M_ip
  let M_b2 := barSzN (bprW k) 2 M_ip
  let M_b3 := barSzN (bprW k) 3 M_ip
  let M_b4 := barSzN (bprW k) 4 M_ip
  let M_b5 := barSzN (bprW k) 5 M_ip
  let M_b6 := barSzN (bprW k) 6 M_ip
  let M_b7 := barSzN (bprW k) 7 M_ip
  let M_b9 := barSzN (bprW k) 9 M_ip
  have hMb1_1 : 1 ≤ M_b1 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 1)
  have hMb5_1 : 1 ≤ M_b5 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 5)
  have hMb6_1 : 1 ≤ M_b6 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 6)
  have hMb7_1 : 1 ≤ M_b7 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 7)
  have he_s : (addVecW e₁ e₂).maxSz M1 := maxSz_addVecW_simple he₁ he₂
  let P₁ := fun t => modProdConst k m (modExpPrefix k m g e₁ t)
  let P₂ := fun t => modProdConst k m (modExpPrefix k m g e₂ t)
  let Ps := fun t => modProdConst k m (modExpPrefix k m g (addVecW e₁ e₂) t)
  let Cr := fun t => carryFactor k m g e₁ e₂ t
  let LHS := modExpAddLHS k m g e₁ e₂
  let RHS := modExpAddRHS k m g e₁ e₂
  let inv := modExpAddInv k m g e₁ e₂
  have hpref1_sz : ∀ {t : Nat} {X : BVec (bprW k)}, X ∈ modExpPrefix k m g e₁ t → X.maxSz M2 :=
    fun h => maxSz_mono (maxSz_modExpPrefix he₁ hM h) hM1_M2
  have hpref2_sz : ∀ {t : Nat} {X : BVec (bprW k)}, X ∈ modExpPrefix k m g e₂ t → X.maxSz M2 :=
    fun h => maxSz_mono (maxSz_modExpPrefix he₂ hM h) hM1_M2
  have hprefs_sz : ∀ {t : Nat} {X : BVec (bprW k)},
      X ∈ modExpPrefix k m g (addVecW e₁ e₂) t → X.maxSz M2 :=
    fun h => maxSz_modExpPrefix he_s hM1_1 h
  have hpref1_z : ∀ {t : Nat} {X : BVec (bprW k)},
      X ∈ modExpPrefix k m g e₁ t → ZeroAbove Γ X k (ruleCost7 M2) :=
    fun h => zeroAbove_mono (zeroAbove_modExpPrefix hk hm2 hmk hΓ he₁ hM h)
      (Nat.le_refl k) (ruleCost7_mono hM1_M2)
  have hpref2_z : ∀ {t : Nat} {X : BVec (bprW k)},
      X ∈ modExpPrefix k m g e₂ t → ZeroAbove Γ X k (ruleCost7 M2) :=
    fun h => zeroAbove_mono (zeroAbove_modExpPrefix hk hm2 hmk hΓ he₂ hM h)
      (Nat.le_refl k) (ruleCost7_mono hM1_M2)
  have hprefs_z : ∀ {t : Nat} {X : BVec (bprW k)},
      X ∈ modExpPrefix k m g (addVecW e₁ e₂) t → ZeroAbove Γ X k (ruleCost7 M2) :=
    fun h => zeroAbove_modExpPrefix hk hm2 hmk (Nat.le_trans hΓ hM_M1) he_s hM1_1 h
  have hrc7_M2_U : ruleCost7 M2 ≤ U :=
    Nat.le_trans (ruleCost7_mono (Nat.le_trans hM2_ip (orderBound_bounds (bprW k) M_ip).1))
      (Nat.le_trans (ruleCost7_orderBound_le_barStep
        (Nat.le_trans (le_barSz (bprW k) M_ip).1 (le_addSz (bprW k) _).1)) (hbarN 0 (by decide)))
  have hq2_le5 : ((bprW k) + 16) ^ 4 * (1 + 1) + 1 ≤ ((bprW k) + 16) ^ 5 := by
    have hg : ∀ a b : Nat, 1 ≤ a → 16 * a ≤ b → a * (1 + 1) + 1 ≤ b := fun _ _ _ _ => by omega
    exact hg _ _ (bar_pow_pos (bprW k) 4) (bar_16_mul_pow (bprW k) 4)
  have hm_2k2 : m < 2 ^ (2 * k + 2) :=
    Nat.lt_of_le_of_lt hmk (Nat.lt_of_lt_of_le
      (by rw [Nat.pow_succ 2 k]; have hp : 0 < 2 ^ k := Nat.pow_pos (by decide); omega : 2 ^ k < 2 ^ (k + 1))
      (two_pow_le_two_pow (by omega)))
  let Γ' := Γ.and (inv r)
  let V := bprScale (bprW k) ^ 6 * U
  have hU_V : U ≤ V := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 6)
  have hsc1_V : bprScale (bprW k) * U ≤ V :=
    Nat.mul_le_mul_right U (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 6 by decide))
  have hΓ_b4 : Γ.bSize ≤ M_b4 :=
    Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 4)))
  have hΓ'_b5 : Γ'.bSize ≤ M_b5 :=
    Nat.le_trans (bSize_and_le_addSz hΓ_b4 (hinv_sz r (Nat.le_of_lt hr)))
      (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M_b4))
  have hΓ'_b6 : Γ'.bSize ≤ M_b6 := Nat.le_trans hΓ'_b5 (barSzN_le_add (bprW k) M_ip 5 1)
  have hΓ'_b7 : Γ'.bSize ≤ M_b7 := Nat.le_trans hΓ'_b6 (barSzN_le_add (bprW k) M_ip 6 1)
  have hrc_b5 : ruleCost M_b5 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M_b5).1 (le_addSz (bprW k) _).1))
      (hbarN 5 (by decide))
  have hΓ'_Γ : FDerives Γ' Γ U := (andEL_cost_le hΓ'_b5).mono hrc_b5
  have hΓ'_inv : FDerives Γ' (inv r) U := (andER_cost_le hΓ'_b5).mono hrc_b5
  have hrc_pb5 : ruleCost (4 * addSz (bprW k) (mulSz (bprW k) M_b5) + 5) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (four_add_five_le_addSz (bprW k) _)
      (Nat.le_trans (addSz_mono (W := bprW k) (addSz_mulSz_le_barSz (bprW k) M_b5))
        (Nat.le_trans (le_addSz (bprW k) _).1
          (Nat.le_trans (addSz2_le_barSz (bprW k) M_b6) (le_addSz (bprW k) _).1)))))
      (hbarN 6 (by decide))
  have hrc_4b5 : ruleCost (4 * M_b5 + 5) ≤ U :=
    Nat.le_trans (ruleCost_mono (Nat.le_trans (four_add_five_le_addSz (bprW k) M_b5)
      (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M_b5))))
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M_b6).1 (le_addSz (bprW k) _).1))
        (hbarN 6 (by decide)))
  have hpb_z : ∀ {X : BVec (bprW k)} {K : Nat}, X.maxSz M_b5 →
      ZeroAbove Γ X K (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) →
      ZeroAbove Γ' X K (((bprW k) + 16) ^ 0 * V) := fun hX hz => by
    have hp := zeroAbove_pullback (M := M_b5) hΓ'_b5
      (Nat.le_trans hΓ_b4 (barSzN_le_add (bprW k) M_ip 4 1)) hX hΓ'_Γ hz
    refine zeroAbove_mono hp (Nat.le_refl _) ?_
    rw [Nat.pow_zero, Nat.one_mul]
    have h5_sc2 : ((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U) ≤ bprScale (bprW k) ^ 2 * U := by
      calc _ ≤ bprScale (bprW k) * (bprScale (bprW k) * U) :=
            Nat.mul_le_mul_right _ (bar_pow_le_bprScale (by decide))
        _ = bprScale (bprW k) ^ 2 * U := by rw [← Nat.mul_assoc, ← Nat.pow_two]
    have hU2 : U ≤ bprScale (bprW k) ^ 2 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 2)
    have hs : U + ((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U) + ruleCost (4 * M_b5 + 5) ≤
        3 * (bprScale (bprW k) ^ 2 * U) := by
      have hg : ∀ u a c x : Nat, u ≤ x → a ≤ x → c ≤ x → u + a + c ≤ 3 * x :=
        fun _ _ _ _ _ _ _ => by omega
      exact hg U _ _ _ hU2 h5_sc2 (Nat.le_trans hrc_4b5 hU2)
    have h3 : 3 ≤ bprScale (bprW k) :=
      Nat.le_trans (Nat.le_mul_of_pos_left 3 (Nat.succ_pos (bprW k))) (mul_W_succ_le_bprScale (by decide))
    calc _ ≤ 3 * (bprScale (bprW k) ^ 2 * U) := hs
      _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 2 * U) := Nat.mul_le_mul_right _ h3
      _ = bprScale (bprW k) ^ 3 * U := by
          rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
      _ ≤ V := Nat.mul_le_mul_right U (bprScale_pow_le (show 3 ≤ 6 by decide))
  let F₁ := modExpFactor k m g e₁ r
  let F₂ := modExpFactor k m g e₂ r
  let Fs := modExpFactor k m g (addVecW e₁ e₂) r
  have hF1_M2 : F₁.maxSz M2 := maxSz_mono (maxSz_modExpFactor he₁ hM r) hM1_M2
  have hF2_M2 : F₂.maxSz M2 := maxSz_mono (maxSz_modExpFactor he₂ hM r) hM1_M2
  have hFs_M2 : Fs.maxSz M2 := maxSz_modExpFactor he_s hM1_1 r
  have hF1_b1 : F₁.maxSz M_b1 := maxSz_mono hF1_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1))
  have hF2_b1 : F₂.maxSz M_b1 := maxSz_mono hF2_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1))
  have hFs_b1 : Fs.maxSz M_b1 := maxSz_mono hFs_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1))
  have h15 : M_b1 ≤ M_b5 := barSzN_le_add (bprW k) M_ip 1 4
  have h25 : M_b2 ≤ M_b5 := barSzN_le_add (bprW k) M_ip 2 3
  have h35 : M_b3 ≤ M_b5 := barSzN_le_add (bprW k) M_ip 3 2
  have h26 : M_b2 ≤ M_b6 := barSzN_le_add (bprW k) M_ip 2 4
  have h36 : M_b3 ≤ M_b6 := barSzN_le_add (bprW k) M_ip 3 3
  have h56 : M_b5 ≤ M_b6 := barSzN_le_add (bprW k) M_ip 5 1
  have h67 : M_b6 ≤ M_b7 := barSzN_le_add (bprW k) M_ip 6 1
  have hP1r_5 : (P₁ r).maxSz M_b5 := maxSz_mono (hP1_b1 r (Nat.le_of_lt hr)) h15
  have hP2r_5 : (P₂ r).maxSz M_b5 := maxSz_mono (hP2_b1 r (Nat.le_of_lt hr)) h15
  have hPsr_5 : (Ps r).maxSz M_b5 := maxSz_mono (hPs_b1 r (Nat.le_of_lt hr)) h15
  have hCrr_5 : (Cr r).maxSz M_b5 := maxSz_mono (hCr_b1 r (Nat.le_of_lt hr)) h15
  have hP1s_5 : (P₁ (r + 1)).maxSz M_b5 := maxSz_mono (hP1_b1 (r + 1) hr) h15
  have hP2s_5 : (P₂ (r + 1)).maxSz M_b5 := maxSz_mono (hP2_b1 (r + 1) hr) h15
  have hPss_5 : (Ps (r + 1)).maxSz M_b5 := maxSz_mono (hPs_b1 (r + 1) hr) h15
  have hCrs_5 : (Cr (r + 1)).maxSz M_b5 := maxSz_mono (hCr_b1 (r + 1) hr) h15
  have hFP1_b2 : (mulVecW F₁ (P₁ r)).maxSz M_b2 :=
    maxSz_mono (maxSz_mulVecW_simple hF1_b1 (hP1_b1 r (Nat.le_of_lt hr))) (mulSz_le_barSz (bprW k) M_b1)
  have hFP2_b2 : (mulVecW F₂ (P₂ r)).maxSz M_b2 :=
    maxSz_mono (maxSz_mulVecW_simple hF2_b1 (hP2_b1 r (Nat.le_of_lt hr))) (mulSz_le_barSz (bprW k) M_b1)
  have hF12_b2 : (mulVecW F₁ F₂).maxSz M_b2 :=
    maxSz_mono (maxSz_mulVecW_simple hF1_b1 hF2_b1) (mulSz_le_barSz (bprW k) M_b1)
  have hFsCr_b2 : (mulVecW Fs (Cr (r + 1))).maxSz M_b2 :=
    maxSz_mono (maxSz_mulVecW_simple hFs_b1 (hCr_b1 (r + 1) hr)) (mulSz_le_barSz (bprW k) M_b1)
  have hFsPs_b2 : (mulVecW Fs (Ps r)).maxSz M_b2 :=
    maxSz_mono (maxSz_mulVecW_simple hFs_b1 (hPs_b1 r (Nat.le_of_lt hr))) (mulSz_le_barSz (bprW k) M_b1)
  have hF12Cr_b3 : (mulVecW (mulVecW F₁ F₂) (Cr r)).maxSz M_b3 :=
    maxSz_mono (maxSz_mulVecW_simple hF12_b2 (maxSz_mono (hCr_b1 r (Nat.le_of_lt hr))
      (barSzN_le_add (bprW k) M_ip 1 1))) (mulSz_le_barSz (bprW k) M_b2)
  let X₀ := LHS (r + 1)
  let X₁ := mulVecW (mulVecW F₁ (P₁ r)) (mulVecW F₂ (P₂ r))
  let X₂ := mulVecW (mulVecW F₁ F₂) (LHS r)
  let X₃ := mulVecW (mulVecW F₁ F₂) (RHS r)
  let X₄ := mulVecW (mulVecW (mulVecW F₁ F₂) (Cr r)) (Ps r)
  let X₅ := mulVecW (mulVecW Fs (Cr (r + 1))) (Ps r)
  let X₆ := mulVecW (mulVecW Fs (Ps r)) (Cr (r + 1))
  let X₇ := RHS (r + 1)
  have hX0_6 : X₀.maxSz M_b6 := maxSz_mono (hLHS_b2 (r + 1) hr) h26
  have hX1_6 : X₁.maxSz M_b6 :=
    maxSz_mono (maxSz_mulVecW_simple hFP1_b2 hFP2_b2)
      (Nat.le_trans (mulSz_le_barSz (bprW k) M_b2) h36)
  have hX2_6 : X₂.maxSz M_b6 :=
    maxSz_mono (maxSz_mulVecW_simple hF12_b2 (hLHS_b2 r (Nat.le_of_lt hr)))
      (Nat.le_trans (mulSz_le_barSz (bprW k) M_b2) h36)
  have hX3_6 : X₃.maxSz M_b6 :=
    maxSz_mono (maxSz_mulVecW_simple hF12_b2 (hRHS_b2 r (Nat.le_of_lt hr)))
      (Nat.le_trans (mulSz_le_barSz (bprW k) M_b2) h36)
  have hX4_6 : X₄.maxSz M_b6 :=
    maxSz_mono (maxSz_mulVecW_simple hF12Cr_b3
      (maxSz_mono (hPs_b1 r (Nat.le_of_lt hr)) (barSzN_le_add (bprW k) M_ip 1 2)))
      (Nat.le_trans (mulSz_le_barSz (bprW k) M_b3) (barSzN_le_add (bprW k) M_ip 4 2))
  have hX5_6 : X₅.maxSz M_b6 :=
    maxSz_mono (maxSz_mulVecW_simple hFsCr_b2
      (maxSz_mono (hPs_b1 r (Nat.le_of_lt hr)) (barSzN_le_add (bprW k) M_ip 1 1)))
      (Nat.le_trans (mulSz_le_barSz (bprW k) M_b2) h36)
  have hX6_6 : X₆.maxSz M_b6 :=
    maxSz_mono (maxSz_mulVecW_simple hFsPs_b2
      (maxSz_mono (hCr_b1 (r + 1) hr) (barSzN_le_add (bprW k) M_ip 1 1)))
      (Nat.le_trans (mulSz_le_barSz (bprW k) M_b2) h36)
  have hX7_6 : X₇.maxSz M_b6 := maxSz_mono (hRHS_b2 (r + 1) hr) h26
  have hbar_5 : barStep (bprW k) (barSz (bprW k) M_b5) ≤ V := Nat.le_trans (hbarN 6 (by decide)) hU_V
  have hbar_6 : barStep (bprW k) (barSz (bprW k) M_b6) ≤ V := Nat.le_trans (hbarN 7 (by decide)) hU_V
  have hbar2_5 : barStep (bprW k) (barSzN (bprW k) 2 M_b5) ≤ V := by
    dsimp only [M_b5]; rw [barSzN_add]; exact Nat.le_trans (hbarN 7 (by decide)) hU_V
  have hrc_b6 : ruleCost M_b6 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M_b6).1 (le_addSz (bprW k) _).1))
      (hbarN 6 (by decide))
  have hrc_m6 : ruleCost (mulSz (bprW k) M_b6) ≤ V :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_b6)
      (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
      (Nat.le_trans (hbarN 7 (by decide)) hU_V)
  have hvs_m6 : vecStep (bprW k) (mulSz (bprW k) M_b6) ≤ V :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_b6)
      (le_addSz (bprW k) _).1)) (Nat.le_trans (hbarN 6 (by decide)) hU_V)
  have hrefl_6 : ∀ {A : BVec (bprW k)} {K : Nat}, A.maxSz M_b6 →
      Nonempty (FModEq Γ' m K M_b6 A A (((bprW k) + 16) ^ 2 * V)) := fun hA =>
    fmodeq_ne_of_fveceq_u (M := M_b6) (a := 0) (U := V) hΓ'_b6 hA hA hMb6_1 hrc_m6 hvs_m6
      (fveceq_mono (fveceq_refl Γ' _ hΓ'_b6 hA) (by
        rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_trans hrc_b6 hU_V))
  let K₀ := 3 * bprB k + 3 * k + 5
  have hpb_mod : ∀ {A B : BVec (bprW k)} {K : Nat}, A.maxSz M_b5 → B.maxSz M_b5 →
      Nonempty (FModEq Γ m K M_b3 A B V) →
      Nonempty (FModEq Γ' m K M_b6 A B (((bprW k) + 16) ^ 1 * V)) :=
    fun hA hB hc => by
      have hp := fmodeq_ne_pullback (M := M_b5) hΓ'_b5
        (Nat.le_trans hΓ_b4 (barSzN_le_add (bprW k) M_ip 4 1))
        hA hB h35 hMb5_1 hΓ'_Γ hc
      refine fmodeq_ne_mono hp (Nat.le_refl _) h36 ?_
      have hs : U + V + ruleCost (4 * addSz (bprW k) (mulSz (bprW k) M_b5) + 5) ≤ 3 * V := by
        have hg : ∀ u v r : Nat, u ≤ v → r ≤ v → u + v + r ≤ 3 * v := fun _ _ _ _ _ => by omega
        exact hg U V _ hU_V (Nat.le_trans hrc_pb5 hU_V)
      exact Nat.le_trans hs (Nat.mul_le_mul_right V (c_le_bar_pow1 (bprW k) (by decide)))
  -- e1: X₀ ≡ X₁
  have hc1_raw : Nonempty (FModEq Γ m (3 * bprB k + 2) M_b3 (P₁ (r + 1)) (mulVecW F₁ (P₁ r)) V) :=
    fmodeq_ne_mono (frege_modProdConst_cons_ne (M := M2) (S₀ := ruleCost7 M2) (m := m)
      F₁ (modExpPrefix k m g e₁ r) hk hm2 hmk (Nat.le_trans hΓ hM_M2) hF1_M2
      (fun _ h => hpref1_sz h) hM2_1 (by rw [length_modExpPrefix]; exact hr)
      (zeroAbove_mono (zeroAbove_modExpFactor hk hm2 hmk hΓ he₁ hM r) (Nat.le_refl k)
        (ruleCost7_mono hM1_M2))
      (fun _ h => hpref1_z h))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_left _ hmp_U)
  have hc2_raw : Nonempty (FModEq Γ m (3 * bprB k + 2) M_b3 (P₂ (r + 1)) (mulVecW F₂ (P₂ r)) V) :=
    fmodeq_ne_mono (frege_modProdConst_cons_ne (M := M2) (S₀ := ruleCost7 M2) (m := m)
      F₂ (modExpPrefix k m g e₂ r) hk hm2 hmk (Nat.le_trans hΓ hM_M2) hF2_M2
      (fun _ h => hpref2_sz h) hM2_1 (by rw [length_modExpPrefix]; exact hr)
      (zeroAbove_mono (zeroAbove_modExpFactor hk hm2 hmk hΓ he₂ hM r) (Nat.le_refl k)
        (ruleCost7_mono hM1_M2))
      (fun _ h => hpref2_z h))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_left _ hmp_U)
  have hzFP1_Γ : ZeroAbove Γ (mulVecW F₁ (P₁ r)) (2 * k + 2)
      (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) := by
    have hz := zeroAbove_mulVecW_u (M := M_b1) (c₁ := 1) (c₂ := 1) (U := bprScale (bprW k) * U)
      (Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1))))
      hF1_b1 (hP1_b1 r (Nat.le_of_lt hr)) hMb1_1
      (Nat.le_trans (hbarN 1 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
      (zeroAbove_mono (zeroAbove_modExpFactor hk hm2 hmk hΓ he₁ hM r) (Nat.le_refl k)
        (Nat.le_trans (ruleCost7_mono hM1_M2) (Nat.le_trans hrc7_M2_U
          (by rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))))
      (by rw [Nat.one_mul]; exact hzP1 r (Nat.le_of_lt hr))
    exact zeroAbove_mono hz (by omega) (Nat.mul_le_mul_right _ hq2_le5)
  have hzP2s_Γ : ZeroAbove Γ (P₂ (r + 1)) k (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) :=
    zeroAbove_mono (hzP2 (r + 1) hr) (Nat.le_refl k)
      (Nat.le_mul_of_pos_left _ (bar_pow_pos (bprW k) 5))
  have e1 : Nonempty (FModEq Γ' m K₀ M_b7 X₀ X₁ (((bprW k) + 16) ^ 60 * V)) :=
    fmodeq_ne_mono (fmodeq_ne_mul_u (M := M_b6) (K := 3 * bprB k + 2) (K_B := 2 * k + 2) (K_C := k)
      (a := 1) (b := 1) (c := 0) (U := V) hΓ'_b6
      (maxSz_mono hP1s_5 h56) (maxSz_mono hFP1_b2 h26)
      (maxSz_mono hP2s_5 h56) (maxSz_mono hFP2_b2 h26) hMb6_1 hbar_6
      (hpb_z (maxSz_mono hFP1_b2 h25) hzFP1_Γ) (hpb_z hP2s_5 hzP2s_Γ)
      (hpb_mod hP1s_5 (maxSz_mono hFP1_b2 h25) hc1_raw)
      (hpb_mod hP2s_5 (maxSz_mono hFP2_b2 h25) hc2_raw))
      (by dsimp only [K₀]; omega) (addSz_mulSz_le_barSz (bprW k) M_b6)
      (Nat.mul_le_mul_right V (bar_pow_le (by decide)))
  -- e2: X₁ ≡ X₂ via frege_mulVecW_four_swap
  have hsw4 := frege_mulVecW_four_swap (M := M_b5) (U := V) hΓ'_b5
    (maxSz_mono hF1_b1 h15) hP1r_5 (maxSz_mono hF2_b1 h15) hP2r_5 hMb5_1 hbar2_5
  have e2 : Nonempty (FModEq Γ' m K₀ M_b7 X₁ X₂ (((bprW k) + 16) ^ 60 * V)) :=
    fmodeq_ne_mono (fmodeq_ne_of_fveceq_u (M := M_b6) (m := m) (K := K₀) (a := 14) (U := V)
      hΓ'_b6 hX1_6 hX2_6 hMb6_1 hrc_m6 hvs_m6 hsw4)
      (Nat.le_refl _) h67 (Nat.mul_le_mul_right V (bar_pow_le (by decide)))
  -- e3: X₂ ≡ X₃ from unpacked `inv r`
  have hzLr' := hpb_z (maxSz_mono (hLHS_b2 r (Nat.le_of_lt hr)) h25) (hzLHS r (Nat.le_of_lt hr))
  have hzRr' := hpb_z (maxSz_mono (hRHS_b2 r (Nat.le_of_lt hr)) h25) (hzRHS r (Nat.le_of_lt hr))
  have hun_raw := fmodeq_ne_unpack_rem (M := M_b5) (K := 2 * k + 2)
    hΓ'_b5 (maxSz_mono (hLHS_b2 r (Nat.le_of_lt hr)) h25)
    (maxSz_mono (hRHS_b2 r (Nat.le_of_lt hr)) h25) hMb5_1
    (Nat.le_of_lt hm2) hm_2k2 (bpr_exp2_width k) hzLr' hzRr' hΓ'_inv
  have hun_6 : Nonempty (FModEq Γ' m (2 * k + 3) M_b6 (LHS r) (RHS r) (((bprW k) + 16) ^ 41 * V)) := by
    refine fmodeq_ne_mono hun_raw (Nat.le_refl _) (mulSz_le_barSz (bprW k) M_b5) ?_
    have hdc : divConstUnit (bprW k) M_b5 (((bprW k) + 16) ^ 0 * V) ≤ 2 * V := by
      have h0 := divConstUnit_le_bar2 (S₀ := ((bprW k) + 16) ^ 0 * V) (c := 0) (Nat.le_refl _) hbar2_5
      have heq : 2 * (((bprW k) + 16) ^ 0 * V) = 2 * V := by rw [Nat.pow_zero, Nat.one_mul]
      rw [heq] at h0; exact h0
    have hs : U + divConstUnit (bprW k) M_b5 (((bprW k) + 16) ^ 0 * V) ≤ 3 * V := by
      have hg : ∀ u d v : Nat, u ≤ v → d ≤ 2 * v → u + d ≤ 3 * v := fun _ _ _ _ _ => by omega
      exact hg U _ V hU_V hdc
    calc _ ≤ ((bprW k) + 16) ^ 40 * (3 * V) := Nat.mul_le_mul_left _ hs
      _ = 3 * ((bprW k) + 16) ^ 40 * V := by
          rw [← Nat.mul_assoc, Nat.mul_comm _ 3]
      _ ≤ ((bprW k) + 16) ^ 41 * V := small_mul_pow_le (a := 40) (c := 3) (by decide)
  have hzF12_Γ : ZeroAbove Γ (mulVecW F₁ F₂) (2 * k + 2)
      (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) := by
    have hz := zeroAbove_mulVecW_u (M := M_b1) (c₁ := 1) (c₂ := 1) (U := bprScale (bprW k) * U)
      (Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1))))
      hF1_b1 hF2_b1 hMb1_1
      (Nat.le_trans (hbarN 1 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
      (zeroAbove_mono (zeroAbove_modExpFactor hk hm2 hmk hΓ he₁ hM r) (Nat.le_refl k)
        (Nat.le_trans (ruleCost7_mono hM1_M2) (Nat.le_trans hrc7_M2_U
          (by rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))))
      (zeroAbove_mono (zeroAbove_modExpFactor hk hm2 hmk hΓ he₂ hM r) (Nat.le_refl k)
        (Nat.le_trans (ruleCost7_mono hM1_M2) (Nat.le_trans hrc7_M2_U
          (by rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))))
    exact zeroAbove_mono hz (by omega) (Nat.mul_le_mul_right _ hq2_le5)
  have e3 : Nonempty (FModEq Γ' m K₀ M_b7 X₂ X₃ (((bprW k) + 16) ^ 60 * V)) :=
    fmodeq_ne_mono (fmodeq_ne_mul_u (M := M_b6) (K := 2 * k + 3) (K_B := 2 * k + 2) (K_C := 2 * k + 2)
      (a := 2) (b := 41) (c := 0) (U := V) hΓ'_b6
      (maxSz_mono hF12_b2 h26) (maxSz_mono hF12_b2 h26)
      (maxSz_mono (hLHS_b2 r (Nat.le_of_lt hr)) h26)
      (maxSz_mono (hRHS_b2 r (Nat.le_of_lt hr)) h26) hMb6_1 hbar_6
      (hpb_z (maxSz_mono hF12_b2 h25) hzF12_Γ) hzLr'
      (hrefl_6 (maxSz_mono hF12_b2 h26)) hun_6)
      (by dsimp only [K₀]; unfold bprB; omega) (addSz_mulSz_le_barSz (bprW k) M_b6)
      (Nat.mul_le_mul_right V (bar_pow_le (by decide)))
  -- e4: X₃ ≡ X₄ via frege_mulVecW_three_commR
  have hsw3c := frege_mulVecW_three_commR (M := M_b5) (U := V) hΓ'_b5
    (maxSz_mono hF12_b2 h25) hPsr_5 hCrr_5 hMb5_1 hbar_5
  have e4 : Nonempty (FModEq Γ' m K₀ M_b7 X₃ X₄ (((bprW k) + 16) ^ 60 * V)) :=
    fmodeq_ne_mono (fmodeq_ne_of_fveceq_u (M := M_b6) (m := m) (K := K₀) (a := 8) (U := V)
      hΓ'_b6 hX3_6 hX4_6 hMb6_1 hrc_m6 hvs_m6 hsw3c)
      (Nat.le_refl _) h67 (Nat.mul_le_mul_right V (bar_pow_le (by decide)))
  -- e5: X₄ ≡ X₅ via frege_modExp_carry_step
  have hcs_raw : Nonempty (FModEq Γ m (3 * bprB k + 2) M_b3
      (mulVecW (mulVecW F₁ F₂) (Cr r)) (mulVecW Fs (Cr (r + 1))) V) := by
    have hc0 := frege_modExp_carry_step (m := m) (g := g) (r := r)
      hk hm2 hmk hΓ he₁ he₂ hM hr
    have hM2_b2 : barSzN (bprW k) 2 M2 ≤ M_b3 :=
      Nat.le_trans (barSz_mono (W := bprW k) (barSz_mono (W := bprW k) hM2_ip))
        (barSzN_le_add (bprW k) M_ip 2 1)
    have hb7 : barStep (bprW k) (barSzN (bprW k) 7 M2) ≤ U :=
      Nat.le_trans (barStep_mono (W := bprW k) (by
        have h : ∀ n, barSzN (bprW k) n M2 ≤ barSzN (bprW k) n M_ip := fun n => by
          induction n with
          | zero => exact hM2_ip
          | succ n ih => exact barSz_mono (W := bprW k) ih
        exact h 7)) (hbarN 7 (by decide))
    exact fmodeq_ne_mono hc0 (by unfold bprB; omega) hM2_b2
      (Nat.le_trans (Nat.mul_le_mul_left _ hb7) hsc1_V)
  have hzFsCr_Γ : ZeroAbove Γ (mulVecW Fs (Cr (r + 1))) (2 * k + 2)
      (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) := by
    have hz := zeroAbove_mulVecW_u (M := M_b1) (c₁ := 1) (c₂ := 1) (U := bprScale (bprW k) * U)
      (Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1))))
      hFs_b1 (hCr_b1 (r + 1) hr) hMb1_1
      (Nat.le_trans (hbarN 1 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
      (zeroAbove_mono (zeroAbove_modExpFactor hk hm2 hmk (Nat.le_trans hΓ hM_M1) he_s hM1_1 r)
        (Nat.le_refl k) (Nat.le_trans hrc7_M2_U
          (by rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left U (bprScale_pos (bprW k)))))
      (by rw [Nat.one_mul]; exact hzCr (r + 1) hr)
    exact zeroAbove_mono hz (by omega) (Nat.mul_le_mul_right _ hq2_le5)
  have hzPsr_Γ : ZeroAbove Γ (Ps r) k (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) :=
    zeroAbove_mono (hzPs r (Nat.le_of_lt hr)) (Nat.le_refl k)
      (Nat.le_mul_of_pos_left _ (bar_pow_pos (bprW k) 5))
  have e5 : Nonempty (FModEq Γ' m K₀ M_b7 X₄ X₅ (((bprW k) + 16) ^ 60 * V)) :=
    fmodeq_ne_mono (fmodeq_ne_mul_u (M := M_b6) (K := 3 * bprB k + 2) (K_B := 2 * k + 2) (K_C := k)
      (a := 1) (b := 2) (c := 0) (U := V) hΓ'_b6
      (maxSz_mono hF12Cr_b3 h36) (maxSz_mono hFsCr_b2 h26)
      (maxSz_mono hPsr_5 h56) (maxSz_mono hPsr_5 h56) hMb6_1 hbar_6
      (hpb_z (maxSz_mono hFsCr_b2 h25) hzFsCr_Γ) (hpb_z hPsr_5 hzPsr_Γ)
      (hpb_mod (maxSz_mono hF12Cr_b3 h35) (maxSz_mono hFsCr_b2 h25) hcs_raw)
      (hrefl_6 (maxSz_mono hPsr_5 h56)))
      (by dsimp only [K₀]; omega) (addSz_mulSz_le_barSz (bprW k) M_b6)
      (Nat.mul_le_mul_right V (bar_pow_le (by decide)))
  -- e6: X₅ ≡ X₆ via frege_mulVecW_three_swapR
  have hsw3s := frege_mulVecW_three_swapR (M := M_b5) (U := V) hΓ'_b5
    (maxSz_mono hFs_b1 h15) hCrs_5 hPsr_5 hMb5_1 hbar_5
  have e6 : Nonempty (FModEq Γ' m K₀ M_b7 X₅ X₆ (((bprW k) + 16) ^ 60 * V)) :=
    fmodeq_ne_mono (fmodeq_ne_of_fveceq_u (M := M_b6) (m := m) (K := K₀) (a := 9) (U := V)
      hΓ'_b6 hX5_6 hX6_6 hMb6_1 hrc_m6 hvs_m6 hsw3s)
      (Nat.le_refl _) h67 (Nat.mul_le_mul_right V (bar_pow_le (by decide)))
  -- e7: X₆ ≡ X₇ via symmetric cons_ne on `Ps`
  have hcs_s_raw : Nonempty (FModEq Γ m (3 * bprB k + 2) M_b3 (Ps (r + 1)) (mulVecW Fs (Ps r)) V) :=
    fmodeq_ne_mono (frege_modProdConst_cons_ne (M := M2) (S₀ := ruleCost7 M2) (m := m)
      Fs (modExpPrefix k m g (addVecW e₁ e₂) r) hk hm2 hmk (Nat.le_trans hΓ hM_M2) hFs_M2
      (fun _ h => hprefs_sz h) hM2_1 (by rw [length_modExpPrefix]; exact hr)
      (zeroAbove_modExpFactor hk hm2 hmk (Nat.le_trans hΓ hM_M1) he_s hM1_1 r)
      (fun _ h => hprefs_z h))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.mul_le_mul_left _ hmp_U)
  have hcs_sym : Nonempty (FModEq Γ' m (3 * bprB k + 2) M_b6
      (mulVecW Fs (Ps r)) (Ps (r + 1)) (((bprW k) + 16) ^ 2 * V)) :=
    fmodeq_ne_symm_u hΓ'_b6 (maxSz_mono hPss_5 h56) (maxSz_mono hFsPs_b2 h26) hMb6_1
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mulSz_le_barSz (bprW k) M_b6)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
        (Nat.le_trans (hbarN 7 (by decide)) hU_V))
      (hpb_mod hPss_5 (maxSz_mono hFsPs_b2 h25) hcs_s_raw)
  have hzPss_Γ : ZeroAbove Γ (Ps (r + 1)) k (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) :=
    zeroAbove_mono (hzPs (r + 1) hr) (Nat.le_refl k)
      (Nat.le_mul_of_pos_left _ (bar_pow_pos (bprW k) 5))
  have hzCrs_Γ : ZeroAbove Γ (Cr (r + 1)) k (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) :=
    zeroAbove_mono (hzCr (r + 1) hr) (Nat.le_refl k)
      (Nat.le_mul_of_pos_left _ (bar_pow_pos (bprW k) 5))
  have e7 : Nonempty (FModEq Γ' m K₀ M_b7 X₆ X₇ (((bprW k) + 16) ^ 60 * V)) :=
    fmodeq_ne_mono (fmodeq_ne_mul_u (M := M_b6) (K := 3 * bprB k + 2) (K_B := k) (K_C := k)
      (a := 2) (b := 2) (c := 0) (U := V) hΓ'_b6
      (maxSz_mono hFsPs_b2 h26) (maxSz_mono hPss_5 h56)
      (maxSz_mono hCrs_5 h56) (maxSz_mono hCrs_5 h56) hMb6_1 hbar_6
      (hpb_z hPss_5 hzPss_Γ) (hpb_z hCrs_5 hzCrs_Γ)
      hcs_sym (hrefl_6 (maxSz_mono hCrs_5 h56)))
      (by dsimp only [K₀]; omega) (addSz_mulSz_le_barSz (bprW k) M_b6)
      (Nat.mul_le_mul_right V (bar_pow_le (by decide)))
  -- Combine e1 .. e7 via fmodeq_ne_trans7_u at M_b7:
  have hbar2_7 : barStep (bprW k) (barSzN (bprW k) 2 M_b7) ≤ V := by
    dsimp only [M_b7]; rw [barSzN_add]; exact Nat.le_trans (hbarN 9 (by decide)) hU_V
  have hall7 := fmodeq_ne_trans7_u (M := M_b7) (K := K₀) (a := 60) (U := V) hΓ'_b7
    (maxSz_mono hX0_6 h67) (maxSz_mono hX1_6 h67) (maxSz_mono hX2_6 h67) (maxSz_mono hX3_6 h67)
    (maxSz_mono hX4_6 h67) (maxSz_mono hX5_6 h67) (maxSz_mono hX6_6 h67) (maxSz_mono hX7_6 h67)
    hMb7_1 hbar2_7 e1 e2 e3 e4 e5 e6 e7
  have hall_9 : Nonempty (FModEq Γ' m (K₀ + 3) M_b9 X₀ X₇ (((bprW k) + 16) ^ 87 * V)) :=
    fmodeq_ne_mono hall7 (Nat.le_refl _) (by dsimp only [M_b7, M_b9]; rw [barSzN_add]; exact Nat.le_refl _)
      (Nat.le_refl _)
  have hkw_add : 2 * (K₀ + 3) + 8 ≤ bprW k := by
    have hg : ∀ b kk w : Nat, 2 * (3 * b + 4 * kk + 12) + 8 ≤ w →
        2 * (3 * b + 3 * kk + 5 + 3) + 8 ≤ w := fun _ _ _ _ => by omega
    exact hg (bprB k) k (bprW k) (bpr_modExpAdd_cut_width k)
  have hpk := fmodeq_ne_pack_rem (M := M_b5) (M' := M_b9) (K := 2 * k + 2) (K' := K₀ + 3)
    hΓ'_b5 (maxSz_mono (hLHS_b2 (r + 1) hr) h25) (maxSz_mono (hRHS_b2 (r + 1) hr) h25) hMb5_1
    (Nat.le_trans (mulSz_le_barSz (bprW k) M_b5) (barSzN_le_add (bprW k) M_ip 6 3))
    (Nat.le_of_lt hm2) hm_2k2 (by dsimp only [K₀]; omega) (bpr_exp2_width k) hkw_add
    (hpb_z (maxSz_mono (hLHS_b2 (r + 1) hr) h25) (hzLHS (r + 1) hr))
    (hpb_z (maxSz_mono (hRHS_b2 (r + 1) hr) h25) (hzRHS (r + 1) hr)) hall_9
  refine hpk.mono ?_
  have hbar2_9 : barStep (bprW k) (barSzN (bprW k) 2 M_b9) ≤ V := by
    dsimp only [M_b9]; rw [barSzN_add]; exact Nat.le_trans (hbarN 11 (by decide)) hU_V
  have hdc := divConstUnit_le_bar2 (S₀ := ((bprW k) + 16) ^ 0 * V) (c := 87)
    (Nat.mul_le_mul_right V (bar_pow_le (show 0 ≤ 87 by decide))) hbar2_9
  have hsum : ((bprW k) + 16) ^ 87 * V + divConstUnit (bprW k) M_b9 (((bprW k) + 16) ^ 0 * V) ≤
      ((bprW k) + 16) ^ 88 * V := by
    have hs : ((bprW k) + 16) ^ 87 * V + divConstUnit (bprW k) M_b9 (((bprW k) + 16) ^ 0 * V) ≤
        3 * (((bprW k) + 16) ^ 87 * V) := by
      have hg : ∀ x d : Nat, d ≤ 2 * x → x + d ≤ 3 * x := fun _ _ _ => by omega
      exact hg _ _ hdc
    rw [← Nat.mul_assoc 3] at hs
    exact Nat.le_trans hs (small_mul_pow_le (a := 87) (c := 3) (by decide))
  calc _ ≤ ((bprW k) + 16) ^ 82 * (((bprW k) + 16) ^ 88 * V) := Nat.mul_le_mul_left _ hsum
    _ = ((bprW k) + 16) ^ 170 * V := by rw [← Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ bprScale (bprW k) * V := Nat.mul_le_mul_right V (bar_pow_le_bprScale (by decide))
    _ = bprScale (bprW k) ^ 7 * U := by
        dsimp only [V]; rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
    _ ≤ bprScale (bprW k) ^ 8 * U := Nat.mul_le_mul_right U (bprScale_pow_le (by decide))

private theorem modExpConst_add_base_aux {k M U m g : Nat} {Γ : BForm} (e₁ e₂ : BVec (bprW k))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k) (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (hm_2k2 : m < 2 ^ (2 * k + 2))
    (hbarN : ∀ n ≤ 14,
      barStep (bprW k) (barSzN (bprW k) n (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))) ≤ U)
    (hmp_U : modProdUnit k (addSz (bprW k) (addSz (bprW k) M))
      (ruleCost7 (addSz (bprW k) (addSz (bprW k) M))) ≤ U)
    (hP1_0 : (modProdConst k m (modExpPrefix k m g e₁ 0)).maxSz
      (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hP2_0 : (modProdConst k m (modExpPrefix k m g e₂ 0)).maxSz
      (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hPs_0 : (modProdConst k m (modExpPrefix k m g (addVecW e₁ e₂) 0)).maxSz
      (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hCr_0 : (carryFactor k m g e₁ e₂ 0).maxSz
      (barSzN (bprW k) 1 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hLHS_0 : (modExpAddLHS k m g e₁ e₂ 0).maxSz
      (barSzN (bprW k) 2 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hRHS_0 : (modExpAddRHS k m g e₁ e₂ 0).maxSz
      (barSzN (bprW k) 2 (intProdSz k (addSz (bprW k) (addSz (bprW k) M)))))
    (hzLHS_0 : ZeroAbove Γ (modExpAddLHS k m g e₁ e₂ 0) (2 * k + 2) (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)))
    (hzRHS_0 : ZeroAbove Γ (modExpAddRHS k m g e₁ e₂ 0) (2 * k + 2) (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U))) :
    FDerives Γ (modExpAddInv k m g e₁ e₂ 0) (bprScale (bprW k) ^ 8 * U) := by
  let M2 := addSz (bprW k) (addSz (bprW k) M)
  let M_ip := intProdSz k M2
  have hM_M2 : M ≤ M2 := Nat.le_trans (le_addSz (bprW k) M).1 (le_addSz (bprW k) _).1
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM hM_M2
  have hM2_ip : M2 ≤ M_ip := le_intProdSz k M2 hM2_1
  let M_b1 := barSzN (bprW k) 1 M_ip
  let M_b2 := barSzN (bprW k) 2 M_ip
  let M_b3 := barSzN (bprW k) 3 M_ip
  have hMb1_1 : 1 ≤ M_b1 := Nat.le_trans (Nat.le_trans hM2_1 hM2_ip) (barSzN_le_add (bprW k) M_ip 0 1)
  have hMb2_1 : 1 ≤ M_b2 := Nat.le_trans (Nat.le_trans hM2_1 hM2_ip) (barSzN_le_add (bprW k) M_ip 0 2)
  let Cr := carryFactor k m g e₁ e₂
  let LHS := modExpAddLHS k m g e₁ e₂
  let RHS := modExpAddRHS k m g e₁ e₂
  let U3 := bprScale (bprW k) ^ 3 * U
  have hU_U3 : U ≤ U3 := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 3)
  have hnil : FVecEq Γ (modProdConst k m []) (oneVec (bprW k)) U3 :=
    fveceq_mono (frege_modProdConst_nil (M := M2) (S₀ := ruleCost7 M2)
      hk hm2 hmk (Nat.le_trans hΓ hM_M2) hM2_1)
      (Nat.le_trans (Nat.mul_le_mul_left _ hmp_U)
        (Nat.mul_le_mul_right U
          (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 3 by decide))))
  have hCr0 : FVecEq Γ (Cr 0) (oneVec (bprW k)) U3 := by
    dsimp only [Cr, carryFactor, carryBit]
    have hbot : FDerives Γ ((BForm.bot).iff .bot) (ruleCost M2) :=
      iff_refl_le_ruleCost (Nat.le_trans hΓ hM_M2) .bot (Nat.le_refl 1)
    have hite := frege_iteVec_false (M := M2) (Nat.le_trans hΓ hM_M2) (Nat.le_trans (Nat.le_refl 1) hM2_1)
      (maxSz_mono (maxSz_constVec (bprW k) (sqPowMod g m 0)) hM2_1)
      (maxSz_mono (maxSz_constVec (bprW k) 1) hM2_1) hbot
    refine fveceq_mono hite (Nat.le_trans ?_ hU_U3)
    have hrc7_ob : ruleCost7 (orderBound (bprW k) M2) ≤ U :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep
        (Nat.le_trans hM2_ip (Nat.le_trans (le_barSz (bprW k) M_ip).1 (le_addSz (bprW k) _).1)))
        (hbarN 0 (by decide))
    exact Nat.le_trans (rc_add_rc7_le_ob (bprW k) M2) hrc7_ob
  have hΓ_b1 : Γ.bSize ≤ M_b1 :=
    Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1)))
  have hΓ_b2 : Γ.bSize ≤ M_b2 := Nat.le_trans hΓ_b1 (barSzN_le_add (bprW k) M_ip 1 1)
  have h1_b1 : (oneVec (bprW k)).maxSz M_b1 := maxSz_mono (maxSz_constVec (bprW k) 1) hMb1_1
  have hms_b1 : mulStep (bprW k) M_b1 ≤ U3 :=
    Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M_b1).1) (Nat.le_trans (hbarN 1 (by decide)) hU_U3)
  have hL0 : FVecEq Γ (LHS 0) (mulVecW (oneVec (bprW k)) (oneVec (bprW k))) (((bprW k) + 16) ^ 4 * U3) :=
    frege_mulVecW_cong_pow (M := M_b1) (a := 0) (b := 0) (U := U3)
      hΓ_b1 hP1_0 h1_b1 hP2_0 h1_b1 hMb1_1 hms_b1
      (by rw [Nat.pow_zero, Nat.one_mul]; exact hnil)
      (by rw [Nat.pow_zero, Nat.one_mul]; exact hnil)
  have hR0 : FVecEq Γ (RHS 0) (mulVecW (oneVec (bprW k)) (oneVec (bprW k))) (((bprW k) + 16) ^ 4 * U3) :=
    frege_mulVecW_cong_pow (M := M_b1) (a := 0) (b := 0) (U := U3)
      hΓ_b1 hPs_0 h1_b1 hCr_0 h1_b1 hMb1_1 hms_b1
      (by rw [Nat.pow_zero, Nat.one_mul]; exact hnil)
      (by rw [Nat.pow_zero, Nat.one_mul]; exact hCr0)
  have h11_b2 : (mulVecW (oneVec (bprW k)) (oneVec (bprW k))).maxSz M_b2 :=
    maxSz_mono (maxSz_mulVecW_simple h1_b1 h1_b1) (mulSz_le_barSz (bprW k) M_b1)
  have hLR0 : FVecEq Γ (LHS 0) (RHS 0) (((bprW k) + 16) ^ 5 * U3) := by
    have htr := fveceq_trans hΓ_b2 hLHS_0 h11_b2 hRHS_0
      hL0 (fveceq_symm hΓ_b2 hRHS_0 h11_b2 hR0)
    refine fveceq_mono htr ?_
    have hrc : ruleCost M_b2 ≤ ((bprW k) + 16) ^ 4 * U3 :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M_b2).1 (le_addSz (bprW k) _).1))
        (Nat.le_trans (hbarN 2 (by decide)) (Nat.le_trans hU_U3
          (Nat.le_mul_of_pos_left U3 (bar_pow_pos (bprW k) 4))))
    have hs : ((bprW k) + 16) ^ 4 * U3 + (((bprW k) + 16) ^ 4 * U3 + ruleCost M_b2) + ruleCost M_b2 ≤
        4 * (((bprW k) + 16) ^ 4 * U3) := by
      have hg : ∀ x r : Nat, r ≤ x → x + (x + r) + r ≤ 4 * x := fun _ _ _ => by omega
      exact hg _ _ hrc
    rw [← Nat.mul_assoc 4] at hs
    exact Nat.le_trans hs (small_mul_pow_le (a := 4) (c := 4) (by decide))
  have hm0 : Nonempty (FModEq Γ m (2 * k + 3) M_b3 (LHS 0) (RHS 0) (((bprW k) + 16) ^ 7 * U3)) :=
    fmodeq_ne_mono (fmodeq_ne_of_fveceq_u (M := M_b2) (m := m) (K := 2 * k + 3) (a := 5) (U := U3)
      hΓ_b2 hLHS_0 hRHS_0 hMb2_1
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_b2)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
        (Nat.le_trans (hbarN 3 (by decide)) hU_U3))
      (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_b2)
        (le_addSz (bprW k) _).1)) (Nat.le_trans (hbarN 2 (by decide)) hU_U3)) hLR0)
      (Nat.le_refl _) (barSzN_le_add (bprW k) M_ip 2 1) (Nat.le_refl _)
  have hkw_0 : 2 * (2 * k + 3) + 8 ≤ bprW k := by
    have hg : ∀ kk w : Nat, 2 * (12 * kk + 24) + 8 ≤ w → 2 * (2 * kk + 3) + 8 ≤ w :=
      fun _ _ _ => by omega
    exact hg k (bprW k) (bpr_exp_mod_width k)
  have hzL0 : ZeroAbove Γ (LHS 0) (2 * k + 2) (((bprW k) + 16) ^ 5 * U3) :=
    zeroAbove_mono hzLHS_0 (Nat.le_refl _)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right U
        (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 3 by decide))))
  have hzR0 : ZeroAbove Γ (RHS 0) (2 * k + 2) (((bprW k) + 16) ^ 5 * U3) :=
    zeroAbove_mono hzRHS_0 (Nat.le_refl _)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right U
        (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 3 by decide))))
  have hpk := fmodeq_ne_pack_rem (M := M_b2) (M' := M_b3) (K := 2 * k + 2) (K' := 2 * k + 3)
    hΓ_b2 hLHS_0 hRHS_0 hMb2_1
    (mulSz_le_barSz (bprW k) M_b2) (Nat.le_of_lt hm2) hm_2k2 (Nat.le_refl _)
    (bpr_exp2_width k) hkw_0 hzL0 hzR0 hm0
  refine hpk.mono ?_
  have hbar_b3 : barStep (bprW k) (barSzN (bprW k) 2 M_b3) ≤ U3 := by
    dsimp only [M_b3]; rw [barSzN_add]; exact Nat.le_trans (hbarN 5 (by decide)) hU_U3
  have hdc := divConstUnit_le_bar2 (S₀ := ((bprW k) + 16) ^ 5 * U3) (c := 7)
    (Nat.mul_le_mul_right U3 (bar_pow_le (show 5 ≤ 7 by decide))) hbar_b3
  have hsum : ((bprW k) + 16) ^ 7 * U3 + divConstUnit (bprW k) M_b3 (((bprW k) + 16) ^ 5 * U3) ≤
      ((bprW k) + 16) ^ 8 * U3 := by
    have hs : ((bprW k) + 16) ^ 7 * U3 + divConstUnit (bprW k) M_b3 (((bprW k) + 16) ^ 5 * U3) ≤
        3 * (((bprW k) + 16) ^ 7 * U3) := by
      have hg : ∀ x d : Nat, d ≤ 2 * x → x + d ≤ 3 * x := fun _ _ _ => by omega
      exact hg _ _ hdc
    rw [← Nat.mul_assoc 3] at hs
    exact Nat.le_trans hs (small_mul_pow_le (a := 7) (c := 3) (by decide))
  calc _ ≤ ((bprW k) + 16) ^ 82 * (((bprW k) + 16) ^ 8 * U3) := Nat.mul_le_mul_left _ hsum
    _ = ((bprW k) + 16) ^ 90 * U3 := by rw [← Nat.mul_assoc, ← Nat.pow_add]
    _ ≤ bprScale (bprW k) * U3 := Nat.mul_le_mul_right U3 (bar_pow_le_bprScale (by decide))
    _ = bprScale (bprW k) ^ 4 * U := by
        dsimp only [U3]; rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
    _ ≤ bprScale (bprW k) ^ 8 * U := Nat.mul_le_mul_right U (bprScale_pow_le (by decide))

/-- Core no-overflow binary-addition homomorphism for `modExpConst`: assuming `carryBit e₁ e₂ (2 * k)`
is provably `⊥` under `Γ`, `g^{e₁} · g^{e₂} ≡ g^{e₁ + e₂} (mod m)` in polynomial Frege size. -/
theorem frege_modExpConst_add_nc {k M S₀ m g : Nat} {Γ : BForm} (e₁ e₂ : BVec (bprW k))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he₁ : e₁.maxSz M) (he₂ : e₂.maxSz M) (hM : 1 ≤ M)
    (hnc : FDerives Γ ((carryBit e₁ e₂ (2 * k)).iff .bot) S₀) :
    Nonempty (FModEq Γ m (2 * k + 4) (modExpAddModSz k M)
      (mulVecW (modExpConst k m g e₁) (modExpConst k m g e₂))
      (modExpConst k m g (addVecW e₁ e₂))
      (bprScale (bprW k) ^ 12 * modExpAddUnit k M S₀)) := by
  let M1 := addSz (bprW k) M
  let M2 := addSz (bprW k) M1
  let M_ip := intProdSz k M2
  let U := modExpAddUnit k M S₀
  have hM_M1 : M ≤ M1 := (le_addSz (bprW k) M).1
  have hM1_1 : 1 ≤ M1 := Nat.le_trans hM hM_M1
  have hM1_M2 : M1 ≤ M2 := (le_addSz (bprW k) M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM1_1 hM1_M2
  have hM2_ip : M2 ≤ M_ip := le_intProdSz k M2 hM2_1
  have hMip_1 : 1 ≤ M_ip := Nat.le_trans hM2_1 hM2_ip
  have hbar14 : barStep (bprW k) (barSzN (bprW k) 14 M_ip) ≤ U :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ S₀)
  have hmp_U : modProdUnit k M2 (ruleCost7 M2) ≤ U := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ S₀)
  have hS0_U : S₀ ≤ U := Nat.le_add_left S₀ _
  have hbarN : ∀ n ≤ 14, barStep (bprW k) (barSzN (bprW k) n M_ip) ≤ U := fun n hn =>
    Nat.le_trans (barStep_mono (W := bprW k) (by
      have h := barSzN_le_add (bprW k) M_ip n (14 - n)
      rw [show n + (14 - n) = 14 by omega] at h; exact h)) hbar14
  let M_b1 := barSzN (bprW k) 1 M_ip
  let M_b2 := barSzN (bprW k) 2 M_ip
  let M_b3 := barSzN (bprW k) 3 M_ip
  let M_b4 := barSzN (bprW k) 4 M_ip
  have hMb1_1 : 1 ≤ M_b1 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 1)
  have hMb2_1 : 1 ≤ M_b2 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 2)
  have hMb3_1 : 1 ≤ M_b3 := Nat.le_trans hMip_1 (barSzN_le_add (bprW k) M_ip 0 3)
  have he_s : (addVecW e₁ e₂).maxSz M1 := maxSz_addVecW_simple he₁ he₂
  let P₁ := fun r => modProdConst k m (modExpPrefix k m g e₁ r)
  let P₂ := fun r => modProdConst k m (modExpPrefix k m g e₂ r)
  let Ps := fun r => modProdConst k m (modExpPrefix k m g (addVecW e₁ e₂) r)
  let Cr := fun r => carryFactor k m g e₁ e₂ r
  let LHS := modExpAddLHS k m g e₁ e₂
  let RHS := modExpAddRHS k m g e₁ e₂
  let inv := modExpAddInv k m g e₁ e₂
  have hpref1_sz : ∀ {r : Nat} {X : BVec (bprW k)}, X ∈ modExpPrefix k m g e₁ r → X.maxSz M2 :=
    fun h => maxSz_mono (maxSz_modExpPrefix he₁ hM h) hM1_M2
  have hpref2_sz : ∀ {r : Nat} {X : BVec (bprW k)}, X ∈ modExpPrefix k m g e₂ r → X.maxSz M2 :=
    fun h => maxSz_mono (maxSz_modExpPrefix he₂ hM h) hM1_M2
  have hprefs_sz : ∀ {r : Nat} {X : BVec (bprW k)},
      X ∈ modExpPrefix k m g (addVecW e₁ e₂) r → X.maxSz M2 :=
    fun h => maxSz_modExpPrefix he_s hM1_1 h
  have hpref1_z : ∀ {r : Nat} {X : BVec (bprW k)},
      X ∈ modExpPrefix k m g e₁ r → ZeroAbove Γ X k (ruleCost7 M2) :=
    fun h => zeroAbove_mono (zeroAbove_modExpPrefix hk hm2 hmk hΓ he₁ hM h)
      (Nat.le_refl k) (ruleCost7_mono hM1_M2)
  have hpref2_z : ∀ {r : Nat} {X : BVec (bprW k)},
      X ∈ modExpPrefix k m g e₂ r → ZeroAbove Γ X k (ruleCost7 M2) :=
    fun h => zeroAbove_mono (zeroAbove_modExpPrefix hk hm2 hmk hΓ he₂ hM h)
      (Nat.le_refl k) (ruleCost7_mono hM1_M2)
  have hprefs_z : ∀ {r : Nat} {X : BVec (bprW k)},
      X ∈ modExpPrefix k m g (addVecW e₁ e₂) r → ZeroAbove Γ X k (ruleCost7 M2) :=
    fun h => zeroAbove_modExpPrefix hk hm2 hmk (Nat.le_trans hΓ hM_M1) he_s hM1_1 h
  have hP1_b1 : ∀ r ≤ 2 * k, (P₁ r).maxSz M_b1 := fun r hr =>
    maxSz_mono (maxSz_modProdConst (fun _ h => hpref1_sz h) hM2_1
      (by rw [length_modExpPrefix]; exact hr)) (modProdSz_le_bar1 k M2)
  have hP2_b1 : ∀ r ≤ 2 * k, (P₂ r).maxSz M_b1 := fun r hr =>
    maxSz_mono (maxSz_modProdConst (fun _ h => hpref2_sz h) hM2_1
      (by rw [length_modExpPrefix]; exact hr)) (modProdSz_le_bar1 k M2)
  have hPs_b1 : ∀ r ≤ 2 * k, (Ps r).maxSz M_b1 := fun r hr =>
    maxSz_mono (maxSz_modProdConst (fun _ h => hprefs_sz h) hM2_1
      (by rw [length_modExpPrefix]; exact hr)) (modProdSz_le_bar1 k M2)
  have hCr_b1 : ∀ r ≤ 2 * k, (Cr r).maxSz M_b1 := fun r hr =>
    maxSz_mono (maxSz_carryFactor he₁ he₂ hM (Nat.le_trans hr (two_mul_k_le_bprW k)))
      (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1))
  have hLHS_b2 : ∀ r ≤ 2 * k, (LHS r).maxSz M_b2 := fun r hr =>
    maxSz_mono (maxSz_mulVecW_simple (hP1_b1 r hr) (hP2_b1 r hr)) (mulSz_le_barSz (bprW k) M_b1)
  have hRHS_b2 : ∀ r ≤ 2 * k, (RHS r).maxSz M_b2 := fun r hr =>
    maxSz_mono (maxSz_mulVecW_simple (hPs_b1 r hr) (hCr_b1 r hr)) (mulSz_le_barSz (bprW k) M_b1)
  have hinv_sz : ∀ r ≤ 2 * k, (inv r).bSize ≤ M_b4 := fun r hr =>
    Nat.le_trans (bSize_modEqForm_le (hLHS_b2 r hr) (hRHS_b2 r hr) hMb2_1 (2 * k + 2) m)
      (Nat.le_trans (addSz_mono (W := bprW k) (addSz_mulSz2_le_barSz (bprW k) M_b2))
        (Nat.le_trans (le_addSz (bprW k) _).1 (addSz2_le_barSz (bprW k) M_b3)))
  have hrc7_M2_U : ruleCost7 M2 ≤ U :=
    Nat.le_trans (ruleCost7_mono (Nat.le_trans hM2_ip (orderBound_bounds (bprW k) M_ip).1))
      (Nat.le_trans (ruleCost7_orderBound_le_barStep
        (Nat.le_trans (le_barSz (bprW k) M_ip).1 (le_addSz (bprW k) _).1)) (hbarN 0 (by decide)))
  have hzP1 : ∀ r ≤ 2 * k, ZeroAbove Γ (P₁ r) k (bprScale (bprW k) * U) := fun r hr =>
    zeroAbove_mono ((frege_modProdConst_bounds (M := M2) (S₀ := ruleCost7 M2)
      (modExpPrefix k m g e₁ r) hk hm2 hmk (Nat.le_trans hΓ hM_M2)
      (fun _ h => hpref1_sz h) hM2_1 (by rw [length_modExpPrefix]; exact hr)
      (fun _ h => hpref1_z h)).2) (Nat.le_refl k) (Nat.mul_le_mul_left _ hmp_U)
  have hzP2 : ∀ r ≤ 2 * k, ZeroAbove Γ (P₂ r) k (bprScale (bprW k) * U) := fun r hr =>
    zeroAbove_mono ((frege_modProdConst_bounds (M := M2) (S₀ := ruleCost7 M2)
      (modExpPrefix k m g e₂ r) hk hm2 hmk (Nat.le_trans hΓ hM_M2)
      (fun _ h => hpref2_sz h) hM2_1 (by rw [length_modExpPrefix]; exact hr)
      (fun _ h => hpref2_z h)).2) (Nat.le_refl k) (Nat.mul_le_mul_left _ hmp_U)
  have hzPs : ∀ r ≤ 2 * k, ZeroAbove Γ (Ps r) k (bprScale (bprW k) * U) := fun r hr =>
    zeroAbove_mono ((frege_modProdConst_bounds (M := M2) (S₀ := ruleCost7 M2)
      (modExpPrefix k m g (addVecW e₁ e₂) r) hk hm2 hmk (Nat.le_trans hΓ hM_M2)
      (fun _ h => hprefs_sz h) hM2_1 (by rw [length_modExpPrefix]; exact hr)
      (fun _ h => hprefs_z h)).2) (Nat.le_refl k) (Nat.mul_le_mul_left _ hmp_U)
  have hzCr : ∀ r ≤ 2 * k, ZeroAbove Γ (Cr r) k (bprScale (bprW k) * U) := fun r hr =>
    zeroAbove_mono (zeroAbove_carryFactor hk hm2 hmk hΓ he₁ he₂
      (Nat.le_trans hr (two_mul_k_le_bprW k))) (Nat.le_refl k)
      (Nat.le_trans hrc7_M2_U (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
  have hq2_le5 : ((bprW k) + 16) ^ 4 * (1 + 1) + 1 ≤ ((bprW k) + 16) ^ 5 := by
    have hg : ∀ a b : Nat, 1 ≤ a → 16 * a ≤ b → a * (1 + 1) + 1 ≤ b := fun _ _ _ _ => by omega
    exact hg _ _ (bar_pow_pos (bprW k) 4) (bar_16_mul_pow (bprW k) 4)
  have hzLHS : ∀ r ≤ 2 * k, ZeroAbove Γ (LHS r) (2 * k + 2)
      (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) := fun r hr => by
    have hz := zeroAbove_mulVecW_u (M := M_b1) (c₁ := 1) (c₂ := 1) (U := bprScale (bprW k) * U)
      (Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1))))
      (hP1_b1 r hr) (hP2_b1 r hr) hMb1_1
      (Nat.le_trans (hbarN 1 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
      (by rw [Nat.one_mul]; exact hzP1 r hr) (by rw [Nat.one_mul]; exact hzP2 r hr)
    exact zeroAbove_mono hz (by omega) (Nat.mul_le_mul_right _ hq2_le5)
  have hzRHS : ∀ r ≤ 2 * k, ZeroAbove Γ (RHS r) (2 * k + 2)
      (((bprW k) + 16) ^ 5 * (bprScale (bprW k) * U)) := fun r hr => by
    have hz := zeroAbove_mulVecW_u (M := M_b1) (c₁ := 1) (c₂ := 1) (U := bprScale (bprW k) * U)
      (Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1))))
      (hPs_b1 r hr) (hCr_b1 r hr) hMb1_1
      (Nat.le_trans (hbarN 1 (by decide)) (Nat.le_mul_of_pos_left U (bprScale_pos (bprW k))))
      (by rw [Nat.one_mul]; exact hzPs r hr) (by rw [Nat.one_mul]; exact hzCr r hr)
    exact zeroAbove_mono hz (by omega) (Nat.mul_le_mul_right _ hq2_le5)
  have hm_2k2 : m < 2 ^ (2 * k + 2) :=
    Nat.lt_of_le_of_lt hmk (Nat.lt_of_lt_of_le
      (by rw [Nat.pow_succ 2 k]; have hp : 0 < 2 ^ k := Nat.pow_pos (by decide); omega : 2 ^ k < 2 ^ (k + 1))
      (two_pow_le_two_pow (by omega)))
  have hbase : FDerives Γ (inv 0) (bprScale (bprW k) ^ 8 * U) :=
    modExpConst_add_base_aux e₁ e₂ hk hm2 hmk hΓ hM hm_2k2 hbarN hmp_U
      (hP1_b1 0 (Nat.zero_le _)) (hP2_b1 0 (Nat.zero_le _))
      (hPs_b1 0 (Nat.zero_le _)) (hCr_b1 0 (Nat.zero_le _))
      (hLHS_b2 0 (Nat.zero_le _)) (hRHS_b2 0 (Nat.zero_le _))
      (hzLHS 0 (Nat.zero_le _)) (hzRHS 0 (Nat.zero_le _))
  have hstep : ∀ r < 2 * k, FDerives (Γ.and (inv r)) (inv (r + 1)) (bprScale (bprW k) ^ 8 * U) :=
    fun r hr => modExpConst_add_step_aux e₁ e₂ hk hm2 hmk hΓ he₁ he₂ hM hr
      hbarN hmp_U hP1_b1 hP2_b1 hPs_b1 hCr_b1 hLHS_b2 hRHS_b2 hinv_sz
      hzP1 hzP2 hzPs hzCr hzLHS hzRHS
  -- Chain from `r = 0` to `r = 2 * k`:
  have hchain_raw := fderives_chain_add_lt inv hΓ hinv_sz hbase hstep (2 * k) (Nat.le_refl _)
  have hchain : FDerives Γ (inv (2 * k)) (bprScale (bprW k) ^ 9 * U) := by
    refine hchain_raw.mono ?_
    have hM_b4 : M ≤ M_b4 := Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 4))
    have hU8 : U ≤ bprScale (bprW k) ^ 8 * U := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 8)
    have hlin : 3610 * (M + 2 * M_b4) + 7120 ≤ bprScale (bprW k) ^ 8 * U :=
      Nat.le_trans (Nat.le_trans (chain_lin_le_ruleCost hM_b4 (Nat.le_refl M_b4))
        (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M_b4).1 (le_addSz (bprW k) _).1))
          (hbarN 4 (by decide)))) hU8
    have hstep2 : bprScale (bprW k) ^ 8 * U + 3610 * (M + 2 * M_b4) + 7120 ≤
        2 * (bprScale (bprW k) ^ 8 * U) := by
      have hg : ∀ x y z : Nat, y + z ≤ x → x + y + z ≤ 2 * x := fun _ _ _ _ => by omega
      exact hg _ _ _ hlin
    have hm1 : (2 * k) * (bprScale (bprW k) ^ 8 * U + 3610 * (M + 2 * M_b4) + 7120) ≤
        (2 * (bprW k)) * (bprScale (bprW k) ^ 8 * U) := by
      calc (2 * k) * _ ≤ (bprW k) * (2 * (bprScale (bprW k) ^ 8 * U)) :=
            Nat.mul_le_mul (two_mul_k_le_bprW k) hstep2
        _ = (2 * (bprW k)) * (bprScale (bprW k) ^ 8 * U) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (bprW k) 2]
    have hsum : bprScale (bprW k) ^ 8 * U +
        (2 * k) * (bprScale (bprW k) ^ 8 * U + 3610 * (M + 2 * M_b4) + 7120) ≤
        (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 8 * U) := by
      have hg : ∀ n b x : Nat, b ≤ (2 * n) * x → x + b ≤ (3 * n + 4) * x := fun n _ x hb => by
        have hre : (3 * n + 4) * x = x + (2 * n) * x + (n + 3) * x := by
          rw [show 3 * n + 4 = 1 + 2 * n + (n + 3) by omega]
          simp only [Nat.add_mul, Nat.one_mul]
        rw [hre]; exact Nat.le_trans (Nat.add_le_add_left hb x) (Nat.le_add_right _ _)
      exact hg (bprW k) _ _ hm1
    calc _ ≤ (3 * (bprW k) + 4) * (bprScale (bprW k) ^ 8 * U) := hsum
      _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 8 * U) :=
          Nat.mul_le_mul_right _ (three_W_add_four_le_bprScale (bprW k))
      _ = bprScale (bprW k) ^ 9 * U := by
          rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
  -- Unpack `inv (2 * k)` and eliminate `Cr (2 * k)` using `hnc`:
  let U9 := bprScale (bprW k) ^ 9 * U
  have hU_U9 : U ≤ U9 := Nat.le_mul_of_pos_left U (one_le_bprScale_pow (bprW k) 9)
  have hΓ_b2 : Γ.bSize ≤ M_b2 :=
    Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 2)))
  have hΓ_b3 : Γ.bSize ≤ M_b3 := Nat.le_trans hΓ_b2 (barSzN_le_add (bprW k) M_ip 2 1)
  have hun_end := fmodeq_ne_unpack_rem (M := M_b2) (K := 2 * k + 2)
    hΓ_b2 (hLHS_b2 (2 * k) (Nat.le_refl _)) (hRHS_b2 (2 * k) (Nat.le_refl _)) hMb2_1
    (Nat.le_of_lt hm2) hm_2k2 (bpr_exp2_width k)
    (zeroAbove_mono (hzLHS (2 * k) (Nat.le_refl _)) (Nat.le_refl _)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right U
        (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 9 by decide)))))
    (zeroAbove_mono (hzRHS (2 * k) (Nat.le_refl _)) (Nat.le_refl _)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right U
        (by simpa [Nat.pow_one] using bprScale_pow_le (W := bprW k) (show 1 ≤ 9 by decide)))))
    hchain
  have hm_end1 : Nonempty (FModEq Γ m (2 * k + 3) M_b3 (LHS (2 * k)) (RHS (2 * k))
      (((bprW k) + 16) ^ 46 * U9)) := by
    refine fmodeq_ne_mono hun_end (Nat.le_refl _) (mulSz_le_barSz (bprW k) M_b2) ?_
    have hbar2_2 : barStep (bprW k) (barSzN (bprW k) 2 M_b2) ≤ U9 := by
      dsimp only [M_b2]; rw [barSzN_add]; exact Nat.le_trans (hbarN 4 (by decide)) hU_U9
    have hdc := divConstUnit_le_bar2 (S₀ := ((bprW k) + 16) ^ 5 * U9) (c := 5) (Nat.le_refl _) hbar2_2
    have hU9_5 : U9 ≤ ((bprW k) + 16) ^ 5 * U9 := Nat.le_mul_of_pos_left U9 (bar_pow_pos (bprW k) 5)
    have hs : U9 + divConstUnit (bprW k) M_b2 (((bprW k) + 16) ^ 5 * U9) ≤
        ((bprW k) + 16) ^ 6 * U9 := by
      have h3 : U9 + divConstUnit (bprW k) M_b2 (((bprW k) + 16) ^ 5 * U9) ≤
          3 * (((bprW k) + 16) ^ 5 * U9) := by
        have hg : ∀ u d x : Nat, u ≤ x → d ≤ 2 * x → u + d ≤ 3 * x := fun _ _ _ _ _ => by omega
        exact hg U9 _ _ hU9_5 hdc
      rw [← Nat.mul_assoc 3] at h3
      exact Nat.le_trans h3 (small_mul_pow_le (a := 5) (c := 3) (by decide))
    calc _ ≤ ((bprW k) + 16) ^ 40 * (((bprW k) + 16) ^ 6 * U9) := Nat.mul_le_mul_left _ hs
      _ = ((bprW k) + 16) ^ 46 * U9 := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  have hCr2k : FVecEq Γ (Cr (2 * k)) (oneVec (bprW k)) (((bprW k) + 16) ^ 1 * U9) := by
    have hite := frege_iteVec_false (M := M2) (Nat.le_trans hΓ hM_M2)
      (Nat.le_trans (bSize_carryBit_addSz he₁ he₂ (two_mul_k_le_bprW k)) hM1_M2)
      (maxSz_mono (maxSz_constVec (bprW k) (sqPowMod g m (2 * k))) hM2_1)
      (maxSz_mono (maxSz_constVec (bprW k) 1) hM2_1) hnc
    refine fveceq_mono hite ?_
    have hs : S₀ + ruleCost7 M2 ≤ 2 * U9 := by
      have hg : ∀ s r u : Nat, s ≤ u → r ≤ u → s + r ≤ 2 * u := fun _ _ _ _ _ => by omega
      exact hg S₀ _ U9 (Nat.le_trans hS0_U hU_U9) (Nat.le_trans hrc7_M2_U hU_U9)
    exact Nat.le_trans hs (Nat.mul_le_mul_right U9 (c_le_bar_pow1 (bprW k) (by decide)))
  have hΓ_b1 : Γ.bSize ≤ M_b1 :=
    Nat.le_trans hΓ (Nat.le_trans hM_M2 (Nat.le_trans hM2_ip (barSzN_le_add (bprW k) M_ip 0 1)))
  have h1_b1 : (oneVec (bprW k)).maxSz M_b1 := maxSz_mono (maxSz_constVec (bprW k) 1) hMb1_1
  have hR_step1 : FVecEq Γ (RHS (2 * k)) (mulVecW (Ps (2 * k)) (oneVec (bprW k)))
      (((bprW k) + 16) ^ 5 * U9) :=
    frege_mulVecW_cong_pow (M := M_b1) (a := 0) (b := 1) (U := U9)
      hΓ_b1 (hPs_b1 (2 * k) (Nat.le_refl _)) (hPs_b1 (2 * k) (Nat.le_refl _))
      (hCr_b1 (2 * k) (Nat.le_refl _)) h1_b1 hMb1_1
      (Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M_b1).1)
        (Nat.le_trans (hbarN 1 (by decide)) hU_U9))
      (fveceq_mono (fveceq_refl Γ _ hΓ_b1 (hPs_b1 (2 * k) (Nat.le_refl _))) (by
        rw [Nat.pow_zero, Nat.one_mul]
        exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M_b1).1
          (le_addSz (bprW k) _).1)) (Nat.le_trans (hbarN 1 (by decide)) hU_U9)))
      hCr2k
  have hR_step2 : FVecEq Γ (mulVecW (Ps (2 * k)) (oneVec (bprW k))) (Ps (2 * k)) U9 :=
    fveceq_mono (frege_mulVecW_oneR hΓ_b1 (hPs_b1 (2 * k) (Nat.le_refl _)) hMb1_1)
      (Nat.le_trans (mulStep_le_barStep (le_barSz (bprW k) M_b1).1)
        (Nat.le_trans (hbarN 1 (by decide)) hU_U9))
  have hR_eq : FVecEq Γ (RHS (2 * k)) (Ps (2 * k)) (((bprW k) + 16) ^ 6 * U9) := by
    have htr := fveceq_trans hΓ_b2 (hRHS_b2 (2 * k) (Nat.le_refl _))
      (maxSz_mono (maxSz_mulVecW_simple (hPs_b1 (2 * k) (Nat.le_refl _)) h1_b1)
        (mulSz_le_barSz (bprW k) M_b1))
      (maxSz_mono (hPs_b1 (2 * k) (Nat.le_refl _)) (barSzN_le_add (bprW k) M_ip 1 1))
      hR_step1 hR_step2
    refine fveceq_mono htr ?_
    have hU9_5 : U9 ≤ ((bprW k) + 16) ^ 5 * U9 := Nat.le_mul_of_pos_left U9 (bar_pow_pos (bprW k) 5)
    have hrc2 : ruleCost M_b2 ≤ U9 :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz (bprW k) M_b2).1 (le_addSz (bprW k) _).1))
        (Nat.le_trans (hbarN 2 (by decide)) hU_U9)
    have hs : ((bprW k) + 16) ^ 5 * U9 + U9 + ruleCost M_b2 ≤ 3 * (((bprW k) + 16) ^ 5 * U9) := by
      have hg : ∀ x u r : Nat, u ≤ x → r ≤ x → x + u + r ≤ 3 * x := fun _ _ _ _ _ => by omega
      exact hg _ U9 _ hU9_5 (Nat.le_trans hrc2 hU9_5)
    rw [← Nat.mul_assoc 3] at hs
    exact Nat.le_trans hs (small_mul_pow_le (a := 5) (c := 3) (by decide))
  have hm_end2 : Nonempty (FModEq Γ m (2 * k + 3) M_b3 (RHS (2 * k)) (Ps (2 * k))
      (((bprW k) + 16) ^ 8 * U9)) :=
    fmodeq_ne_of_fveceq_u (M := M_b3) (m := m) (K := 2 * k + 3) (a := 6) (U := U9)
      hΓ_b3 (maxSz_mono (hRHS_b2 (2 * k) (Nat.le_refl _)) (barSzN_le_add (bprW k) M_ip 2 1))
      (maxSz_mono (hPs_b1 (2 * k) (Nat.le_refl _)) (barSzN_le_add (bprW k) M_ip 1 2)) hMb3_1
      (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_b3)
        (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1)))
        (Nat.le_trans (hbarN 4 (by decide)) hU_U9))
      (Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_le_barSz (bprW k) M_b3)
        (le_addSz (bprW k) _).1)) (Nat.le_trans (hbarN 3 (by decide)) hU_U9))
      hR_eq
  have hm_tot := fmodeq_ne_trans_u (M := M_b3) (a := 46) (b := 8) (U := U9)
    hΓ_b3 (maxSz_mono (hLHS_b2 (2 * k) (Nat.le_refl _)) (barSzN_le_add (bprW k) M_ip 2 1))
    (maxSz_mono (hRHS_b2 (2 * k) (Nat.le_refl _)) (barSzN_le_add (bprW k) M_ip 2 1))
    (maxSz_mono (hPs_b1 (2 * k) (Nat.le_refl _)) (barSzN_le_add (bprW k) M_ip 1 2)) hMb3_1
    (Nat.le_trans (barStep_mono (W := bprW k)
      (Nat.le_trans (mulSz_mono (W := bprW k) (le_addSz (bprW k) (addSz (bprW k) M_b3)).1)
        (mulSz_addSz2_le_barSz (bprW k) M_b3))) (Nat.le_trans (hbarN 4 (by decide)) hU_U9))
    hm_end1 hm_end2
  have hA_eq : LHS (2 * k) = mulVecW (modExpConst k m g e₁) (modExpConst k m g e₂) := rfl
  have hB_eq : Ps (2 * k) = modExpConst k m g (addVecW e₁ e₂) := rfl
  have hM_le : addSz (bprW k) M_b3 ≤ modExpAddModSz k M :=
    Nat.le_trans (Nat.le_trans (le_addSz (bprW k) (addSz (bprW k) M_b3)).1 (addSz2_le_barSz (bprW k) M_b3))
      (barSzN_le_modExpAddModSz k M (n := 4) (by decide))
  have hS_le : ((bprW k) + 16) ^ (max 46 8 + 9) * U9 ≤ bprScale (bprW k) ^ 12 * U := by
    have h1 := Nat.mul_le_mul_right U9 (bar_pow_le_bprScale (W := bprW k) (a := max 46 8 + 9) (by decide))
    have h2 : bprScale (bprW k) * U9 = bprScale (bprW k) ^ 10 * U := by
      dsimp only [U9]; rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]
    rw [h2] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right U (bprScale_pow_le (show 10 ≤ 12 by decide)))
  have hm_fin := fmodeq_ne_mono hm_tot (Nat.le_refl _) hM_le hS_le
  rw [hA_eq, hB_eq] at hm_fin
  exact hm_fin

/-- Extracting `carryBit e₁ e₂ (2 * k) ↔ ⊥` from `ZeroAbove` at bit `2 * k` on `e₁`, `e₂`, and `addVecW e₁ e₂`. -/
theorem frege_carryBit_bot_of_zeroAbove {k M S₀ : Nat} {Γ : BForm} {e₁ e₂ : BVec (bprW k)}
    (hΓ : Γ.bSize ≤ M) (he₁ : e₁.maxSz M) (he₂ : e₂.maxSz M)
    (hz₁ : ZeroAbove Γ e₁ (2 * k) S₀) (hz₂ : ZeroAbove Γ e₂ (2 * k) S₀)
    (hzs : ZeroAbove Γ (addVecW e₁ e₂) (2 * k) S₀) :
    FDerives Γ ((carryBit e₁ e₂ (2 * k)).iff .bot)
      (3 * S₀ + ruleCost7 (addSz (bprW k) (addSz (bprW k) M))) := by
  let idx : Fin (bprW k) := ⟨2 * k, two_mul_k_lt_bprW k⟩
  let M1 := addSz (bprW k) M
  let M2 := addSz (bprW k) M1
  have hM_M1 : M ≤ M1 := (le_addSz (bprW k) M).1
  have hcb_sz : (carryBit e₁ e₂ (2 * k)).bSize ≤ M1 := bSize_carryBit_addSz he₁ he₂ (two_mul_k_le_bprW k)
  let σ : Nat → BForm := fun
    | 0 => e₁ idx | 1 => e₂ idx | 2 => carryBit e₁ e₂ (2 * k) | _ => .bot
  let T : BForm := .imp (BForm.iff (.var 0) .bot)
    (.imp (BForm.iff (.var 1) .bot)
      (.imp (BForm.iff (xor3 (.var 0) (.var 1) (.var 2)) .bot) (BForm.iff (.var 2) .bot)))
  have hp : FProves (.imp ((e₁ idx).iff .bot)
      (.imp ((e₂ idx).iff .bot)
        (.imp (((addVecW e₁ e₂) idx).iff .bot)
          ((carryBit e₁ e₂ (2 * k)).iff .bot)))) (10 ^ 10 * (M1 + 1)) :=
    fproves_of_small_taut 3 M1 σ T (by decide) (by decide)
      (fun i hi => by
        match i with
        | 0 => exact Nat.le_trans (he₁ idx) hM_M1
        | 1 => exact Nat.le_trans (he₂ idx) hM_M1
        | 2 => exact hcb_sz
        | _ + 3 => exact False.elim (by omega))
      (varsLt_of_bool T (by decide))
      (fun v => by
        simp only [T, BForm.bEval, BForm.bEval_iff, bEval_xor3]
        cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)
  refine (fderives_apply3 hp (hz₁ idx (Nat.le_refl _)) (hz₂ idx (Nat.le_refl _))
    (hzs idx (Nat.le_refl _))).mono ?_
  have he1_sz : (e₁ idx).bSize ≤ M1 := Nat.le_trans (he₁ idx) hM_M1
  have he2_sz : (e₂ idx).bSize ≤ M1 := Nat.le_trans (he₂ idx) hM_M1
  have hΓ_M1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
  have hx := bSize_xor3 (e₁ idx) (e₂ idx) (carryBit e₁ e₂ (2 * k))
  have h32 : 32 * (M1 + 2) ≤ M2 := by
    dsimp only [M2, addSz]
    exact Nat.mul_le_mul_right (M1 + 2) (by omega)
  have hidx_eq : (addVecW e₁ e₂) idx = xor3 (e₁ idx) (e₂ idx) (carryBit e₁ e₂ (2 * k)) := rfl
  have hrc : 10 ^ 10 * (M1 + 1) + 30 * (Γ.bSize + ((e₁ idx).iff .bot).bSize +
      ((e₂ idx).iff .bot).bSize + (((addVecW e₁ e₂) idx).iff .bot).bSize +
      ((carryBit e₁ e₂ (2 * k)).iff .bot).bSize) + 80 ≤ ruleCost7 M2 := by
    rw [hidx_eq]
    dsimp only [ruleCost7, BForm.iff, BForm.bSize] at hx ⊢
    omega
  have hg : ∀ s x y z r : Nat, x + y + z ≤ r → s + s + s + x + y + z ≤ 3 * s + r :=
    fun _ _ _ _ _ _ => by omega
  exact hg S₀ _ _ _ _ hrc

/-- **Core Exponent Law 5 (`frege_modExpConst_add`):** Binary-addition homomorphism
`g^{e₁} · g^{e₂} ≡ g^{e₁ + e₂} (mod m)` for `2 * k`-bit exponents `e₁, e₂` whose sum `addVecW e₁ e₂`
also fits in `2 * k` bits (`ZeroAbove Γ _ (2 * k)`). -/
theorem frege_modExpConst_add {k M S₀ m g : Nat} {Γ : BForm} (e₁ e₂ : BVec (bprW k))
    (hk : 1 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ 2 ^ k)
    (hΓ : Γ.bSize ≤ M) (he₁ : e₁.maxSz M) (he₂ : e₂.maxSz M) (hM : 1 ≤ M)
    (hz₁ : ZeroAbove Γ e₁ (2 * k) S₀) (hz₂ : ZeroAbove Γ e₂ (2 * k) S₀)
    (hzs : ZeroAbove Γ (addVecW e₁ e₂) (2 * k) S₀) :
    Nonempty (FModEq Γ m (2 * k + 4) (modExpAddModSz k M)
      (mulVecW (modExpConst k m g e₁) (modExpConst k m g e₂))
      (modExpConst k m g (addVecW e₁ e₂))
      (bprScale (bprW k) ^ 13 * modExpAddUnit k M S₀)) := by
  have hnc := frege_carryBit_bot_of_zeroAbove hΓ he₁ he₂ hz₁ hz₂ hzs
  have hraw := frege_modExpConst_add_nc (m := m) (g := g) e₁ e₂ hk hm2 hmk hΓ he₁ he₂ hM hnc
  refine fmodeq_ne_mono hraw (Nat.le_refl _) (Nat.le_refl _) ?_
  let M2 := addSz (bprW k) (addSz (bprW k) M)
  have hrc7_le : ruleCost7 M2 ≤ modExpAddUnit k M S₀ := by
    have hM2_ip : M2 ≤ intProdSz k M2 :=
      le_intProdSz k M2 (Nat.le_trans hM (Nat.le_trans (le_addSz (bprW k) M).1 (le_addSz (bprW k) _).1))
    have hb : ruleCost7 M2 ≤ barStep (bprW k) (barSzN (bprW k) 14 (intProdSz k M2)) :=
      Nat.le_trans (ruleCost7_mono (Nat.le_trans hM2_ip (orderBound_bounds (bprW k) _).1))
        (Nat.le_trans (ruleCost7_orderBound_le_barStep
          (Nat.le_trans (le_barSz (bprW k) _).1 (le_addSz (bprW k) _).1))
          (barStep_mono (W := bprW k) (barSzN_le_add (bprW k) _ 0 14)))
    exact Nat.le_trans hb (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ S₀))
  have hu_le : modExpAddUnit k M (3 * S₀ + ruleCost7 M2) ≤ 4 * modExpAddUnit k M S₀ := by
    dsimp only [modExpAddUnit]
    have hg : ∀ a b s r : Nat, r ≤ a + b + s →
        a + b + (3 * s + r) ≤ 4 * (a + b + s) := fun _ _ _ _ _ => by omega
    exact hg _ _ S₀ _ hrc7_le
  have h4 : 4 ≤ bprScale (bprW k) :=
    Nat.le_trans (Nat.le_mul_of_pos_left 4 (Nat.succ_pos (bprW k))) (mul_W_succ_le_bprScale (by decide))
  calc _ ≤ bprScale (bprW k) ^ 12 * (4 * modExpAddUnit k M S₀) := Nat.mul_le_mul_left _ hu_le
    _ = 4 * (bprScale (bprW k) ^ 12 * modExpAddUnit k M S₀) := by
        rw [← Nat.mul_assoc, Nat.mul_comm _ 4, Nat.mul_assoc]
    _ ≤ bprScale (bprW k) * (bprScale (bprW k) ^ 12 * modExpAddUnit k M S₀) :=
        Nat.mul_le_mul_right _ h4
    _ = bprScale (bprW k) ^ 13 * modExpAddUnit k M S₀ := by
        rw [← Nat.mul_assoc, Nat.mul_comm (bprScale (bprW k)), ← Nat.pow_succ]

end PNP.BonetPitassiRazModExpAdd
