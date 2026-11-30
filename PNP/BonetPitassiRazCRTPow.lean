/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/

import PNP.BonetPitassiRazSmallPrimes

/-!
# Polynomial-Size Frege CRT Iterated Multiplication & Modular Exponentiation (`modExpConst`)

This module builds the polynomial-size `NC¹` Chinese Remainder Theorem (CRT) iterated product
and modular exponentiation calculus in propositional Frege (`[propext, Quot.sound]`, choice-free):

1. **Additive-Chain Proof Combinators & Packing (`fderives_chain_add`, `modEqForm`,
   `zeroAbove_sumVecsW`, `zeroAbove_of_lt_constVec_le`, `zeroAbove_selectVec_const`):**
   Packs `ZeroAbove` and modular congruence `modEqForm W K m A B` as fixed-size `BForm`
   formulas so `O(k)` and `O(k^2)` inductive chains compose with strictly additive (`O(N · C)`)
   rather than multiplicative proof-size overhead via `fderives_cut_and`.
2. **Iterated Modular Product Modulo a Small Prime (`prodModPrime`):**
   Using the primitive-root discrete logarithm `dlog p` and `sumVecsW` (carry-save addition),
   defines a polynomial-size `NC¹` formula `prodModPrime W K K_e p L` computing `∏ A_i mod p`,
   and proves `frege_prodModPrime_lt`, `frege_prodModPrime_nil`, and `frege_prodModPrime_cons`.
3. **CRT Reconstruction & Propositional Uniqueness (`crtReconstruct`, `frege_crt_unique`):**
   Defines Lagrange CRT reconstruction modulo `M = prodList ps` for pairwise-distinct small primes,
   proves `frege_crtReconstruct_spec`, and proves `frege_crt_unique` by induction over `ps`
   using `frege_coprime_cancel_mod` and `frege_div_of_fmodeq_zero`.
4. **Iterated Integer/Modular Product & Modular Exponentiation (`intProdConst`, `modProdConst`,
   `modExpConst`):**
   Assembles `intProdConst` over `smallPrimes (bprB k)`, reduces modulo `m` to obtain
   `modProdConst` and `modExpConst k m g e`, and proves all propositional exponentiation laws
   (`frege_modExpConst_lt`, `frege_modExpConst_zero`, `frege_modExpConst_one`,
   `frege_modExpConst_congr`, `frege_modExpConst_add`) plus explicit polynomial cost ceilings
   (`barStep_poly_bound`).
-/

namespace PNP.BonetPitassiRazCRTPow

open FregeTreeAndDepth
open PNP.BonetPitassiRazModExpCore
open PNP.BonetPitassiRazCRTModExp
open PNP.BonetPitassiRazModExpProof
open PNP.BonetPitassiRazNumberTheoryCRT
open PNP.BonetPitassiRazModExpCRT
open PNP.BonetPitassiRazSmallPrimes

/-! ## Section 1: Additive-Chain Combinators, `modEqForm`, and `ZeroAbove` Helpers -/

/-- Additive-overhead sequential proof chaining: if `Γ ⊢ inv 0` in size `S₀` and every local
step `Γ ∧ inv t ⊢ inv (t + 1)` has size `≤ C` with formula size `≤ M`, then `Γ ⊢ inv n`
has strictly linear size `S₀ + n * (C + 3610 * (M_Γ + 2 * M) + 7120)`. -/
theorem fderives_chain_add {Γ : BForm} (inv : Nat → BForm) {M_Γ M S₀ C : Nat}
    (hΓ : Γ.bSize ≤ M_Γ) (hinv : ∀ t, (inv t).bSize ≤ M)
    (hbase : FDerives Γ (inv 0) S₀)
    (hstep : ∀ t, FDerives (.and Γ (inv t)) (inv (t + 1)) C) :
    ∀ n, FDerives Γ (inv n) (S₀ + n * (C + 3610 * (M_Γ + 2 * M) + 7120))
  | 0 => by
      rw [Nat.zero_mul, Nat.add_zero]
      exact hbase
  | n + 1 => by
      have ih := fderives_chain_add inv hΓ hinv hbase hstep n
      have hcut := fderives_cut_and ih (hstep n)
      have hsz1 := hinv n
      have hsz2 := hinv (n + 1)
      refine hcut.mono ?_
      have h1 : S₀ + n * (C + 3610 * (M_Γ + 2 * M) + 7120) + C +
          3610 * (Γ.bSize + (inv n).bSize + (inv (n + 1)).bSize) + 7120 ≤
          S₀ + (n * (C + 3610 * (M_Γ + 2 * M) + 7120) + (C + 3610 * (M_Γ + 2 * M) + 7120)) := by
        omega
      rw [← Nat.succ_mul n] at h1
      exact h1

/-- Bounded-length variant of `fderives_chain_add` where the step proof holds for `t < N`. -/
theorem fderives_chain_add_lt {Γ : BForm} (inv : Nat → BForm) {N M_Γ M S₀ C : Nat}
    (hΓ : Γ.bSize ≤ M_Γ) (hinv : ∀ t ≤ N, (inv t).bSize ≤ M)
    (hbase : FDerives Γ (inv 0) S₀)
    (hstep : ∀ t < N, FDerives (.and Γ (inv t)) (inv (t + 1)) C) :
    ∀ n ≤ N, FDerives Γ (inv n) (S₀ + n * (C + 3610 * (M_Γ + 2 * M) + 7120))
  | 0, _ => by
      rw [Nat.zero_mul, Nat.add_zero]
      exact hbase
  | n + 1, hn => by
      have ih := fderives_chain_add_lt inv hΓ hinv hbase hstep n (by omega)
      have hcut := fderives_cut_and ih (hstep n (by omega))
      have hsz1 := hinv n (by omega)
      have hsz2 := hinv (n + 1) hn
      refine hcut.mono ?_
      have h1 : S₀ + n * (C + 3610 * (M_Γ + 2 * M) + 7120) + C +
          3610 * (Γ.bSize + (inv n).bSize + (inv (n + 1)).bSize) + 7120 ≤
          S₀ + (n * (C + 3610 * (M_Γ + 2 * M) + 7120) + (C + 3610 * (M_Γ + 2 * M) + 7120)) := by
        omega
      rw [← Nat.succ_mul n] at h1
      exact h1

/-- Choice-free monotonicity of powers of `2`: `a ≤ b → 2 ^ a ≤ 2 ^ b`. -/
theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- Helper: `50 * (5 * m + 9) ≤ ruleCost m`. -/
theorem ruleCost_ge_50 (m : Nat) : 50 * (5 * m + 9) ≤ ruleCost m := by
  dsimp only [ruleCost]; omega

/-- Helper: `3610 * (m + m + m) + 7120 ≤ ruleCost m`. -/
theorem ruleCost_ge_3610 (m : Nat) : 3610 * (m + m + m) + 7120 ≤ ruleCost m := by
  dsimp only [ruleCost]; omega

/-- Opaque arithmetic helper for `fmodeq_unique_lt` final ceiling folding:
`(W + 16) ^ 6 * (100 * (W + 16) ^ 9 * (10 * (W + 16) ^ a * U)) ≤ (W + 16) ^ (a + 19) * U`. -/
theorem mul_p6_100p9_10 (W a U : Nat) :
    (W + 16) ^ 6 * (100 * (W + 16) ^ 9 * (10 * (W + 16) ^ a * U)) ≤ (W + 16) ^ (a + 19) * U := by
  let p := W + 16
  have hre : p ^ 6 * (100 * p ^ 9 * (10 * p ^ a * U)) = 1000 * p ^ (a + 15) * U := by
    rw [← Nat.mul_assoc (100 * p ^ 9), Nat.mul_assoc 100 (p ^ 9),
        Nat.mul_left_comm (p ^ 9) 10, ← Nat.mul_assoc 100 10, show 100 * 10 = 1000 from rfl,
        ← Nat.mul_assoc (p ^ 6), Nat.mul_left_comm (p ^ 6) 1000,
        Nat.mul_assoc 1000, Nat.mul_assoc 1000, ← Nat.pow_add, ← Nat.pow_add,
        show 6 + (9 + a) = a + 15 by omega, ← Nat.mul_assoc 1000]
  rw [hre]
  have h1000 : 1000 ≤ 16 * (16 * 16) := by omega
  have ha : 16 * p ^ (a + 15) ≤ p ^ (a + 16) := bar_16_mul_pow W (a + 15)
  have hb : 16 * p ^ (a + 16) ≤ p ^ (a + 17) := bar_16_mul_pow W (a + 16)
  have hc : 16 * p ^ (a + 17) ≤ p ^ (a + 18) := bar_16_mul_pow W (a + 17)
  have h3 : 16 * (16 * 16) * p ^ (a + 15) ≤ p ^ (a + 18) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 16 ha))
      (Nat.le_trans (Nat.mul_le_mul_left 16 hb) hc)
  exact Nat.mul_le_mul_right U (Nat.le_trans (Nat.mul_le_mul_right _ h1000)
    (Nat.le_trans h3 (bar_pow_le (by omega))))

/-- Opaque arithmetic helper for `frege_dlogVec_hit` / `frege_powPrimVec_hit` ceiling folding. -/
theorem selectHit_bound_core {W M_top M_top2 p B0 : Nat}
    (hrc7_top : ruleCost7 (orderBound W M_top) ≤ B0)
    (hrc_top2 : ruleCost M_top2 ≤ B0)
    (hrc7_top2 : ruleCost7 (orderBound W M_top2) ≤ B0) :
    (p + 2) * (((W + 2) ^ 2 * ruleCost7 (orderBound W M_top) + 2 * ruleCost M_top2) +
      4 * ruleCost7 ((p + 1) * (2 * M_top2 + 3))) ≤ 6 * (W + 16) ^ 2 * (p + 2) ^ 2 * B0 := by
  have hrc7_hit : ruleCost7 ((p + 1) * (2 * M_top2 + 3)) ≤ (p + 2) * B0 := by
    have h8 : 2 * M_top2 + 3 ≤ orderBound W M_top2 := by
      dsimp only [orderBound]
      have := Nat.mul_le_mul_right (8 * M_top2 + 18) (show 1 ≤ W + 1 by omega)
      omega
    have h1 : (p + 1) * (2 * M_top2 + 3) + 1 ≤ (p + 2) * (orderBound W M_top2 + 1) := by
      rw [Nat.add_mul (p + 1) 1, Nat.one_mul]
      have := Nat.mul_le_mul_left (p + 1) (show 2 * M_top2 + 3 ≤ orderBound W M_top2 + 1 by omega)
      omega
    dsimp only [ruleCost7] at hrc7_top2 ⊢
    calc 2 * 10 ^ 12 * ((p + 1) * (2 * M_top2 + 3) + 1)
        ≤ 2 * 10 ^ 12 * ((p + 2) * (orderBound W M_top2 + 1)) := Nat.mul_le_mul_left _ h1
      _ = (p + 2) * (2 * 10 ^ 12 * (orderBound W M_top2 + 1)) := by rw [Nat.mul_left_comm]
      _ ≤ (p + 2) * B0 := Nat.mul_le_mul_left (p + 2) hrc7_top2
  have h1p : (W + 16) ^ 2 * B0 ≤ (W + 16) ^ 2 * (p + 2) * B0 :=
    Nat.mul_le_mul_right B0 (Nat.le_mul_of_pos_right _ (by omega))
  have h1 : (W + 2) ^ 2 * ruleCost7 (orderBound W M_top) ≤ (W + 16) ^ 2 * (p + 2) * B0 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hrc7_top) h1p
  have h2 : 2 * ruleCost M_top2 ≤ (W + 16) ^ 2 * (p + 2) * B0 := by
    have hsq : 2 ≤ (W + 16) ^ 2 := by
      rw [Nat.pow_two]
      have := Nat.mul_le_mul (show 16 ≤ W + 16 by omega) (show 16 ≤ W + 16 by omega)
      omega
    exact Nat.le_trans (Nat.mul_le_mul hsq hrc_top2) h1p
  have h3 : 4 * ruleCost7 ((p + 1) * (2 * M_top2 + 3)) ≤ 4 * (W + 16) ^ 2 * (p + 2) * B0 := by
    have ha : 4 * ruleCost7 ((p + 1) * (2 * M_top2 + 3)) ≤ 4 * ((p + 2) * B0) :=
      Nat.mul_le_mul_left 4 hrc7_hit
    have hc : 4 ≤ 4 * (W + 16) ^ 2 := Nat.le_mul_of_pos_right 4 (Nat.pow_pos (by omega))
    exact Nat.le_trans ha (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right B0 (Nat.mul_le_mul_right (p + 2) hc))
  have hsum : (W + 2) ^ 2 * ruleCost7 (orderBound W M_top) + 2 * ruleCost M_top2 +
      4 * ruleCost7 ((p + 1) * (2 * M_top2 + 3)) ≤ 6 * (W + 16) ^ 2 * (p + 2) * B0 := by
    have h6eq : ∀ x : Nat, x + x + 4 * x = 6 * x := fun _ => by omega
    have hle := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rw [Nat.mul_assoc 4 ((W + 16) ^ 2), Nat.mul_assoc 4] at hle
    exact Nat.le_trans hle (by rw [Nat.mul_assoc 6, Nat.mul_assoc 6]; exact Nat.le_of_eq (h6eq _))
  refine Nat.le_trans (Nat.mul_le_mul_left (p + 2) hsum) ?_
  rw [Nat.pow_two (p + 2), ← Nat.mul_assoc (p + 2), Nat.mul_left_comm (p + 2) (6 * (W + 16) ^ 2), Nat.mul_assoc]
  exact Nat.le_refl _

/-- Uniform-unit right projection `Γ ∧ χ ⊢ χ` in `1 * U` whenever `barStep W M ≤ U`. -/
theorem fderives_andER_u {W M U : Nat} {Γ χ : BForm}
    (hΓ : Γ.bSize ≤ M) (hχ : χ.bSize ≤ M) (hU : barStep W M ≤ U) :
    FDerives (.and Γ χ) χ U := by
  refine (fderives_andER (fderives_id (.and Γ χ))).mono ?_
  have hrc : ruleCost (barSz W M) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (le_addSz W _).1) hU
  have hMB : M ≤ barSz W M := (le_barSz W M).1
  dsimp only [ruleCost, BForm.bSize] at hrc hΓ hχ ⊢
  omega

/-- Uniform-unit weakening of `FModEq` under `Γ ∧ χ`. -/
def fmodeq_weaken_andL {W M K M_Q S U m : Nat} {Γ χ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hχ : χ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hM_MQ : M ≤ M_Q)
    (hU : barStep W (addSz W (addSz W (mulSz W M_Q))) ≤ U)
    (h : FModEq Γ m K M_Q A B S) :
    FModEq (.and Γ χ) m K M_Q A B (S + U) := by
  let M1 := addSz W (mulSz W M_Q)
  have hMQ_M1 : M_Q ≤ M1 := Nat.le_trans (le_mulSz W M_Q).1 (le_addSz W _).1
  have hM_M1 : M ≤ M1 := Nat.le_trans hM_MQ hMQ_M1
  have hΓ1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
  have hχ1 : χ.bSize ≤ M1 := Nat.le_trans hχ hM_M1
  have hCm : (constVec W m).maxSz M_Q := maxSz_mono (maxSz_constVec W m) (Nat.le_trans hM hM_MQ)
  have hL : (addVecW A (mulVecW h.Q₁ (constVec W m))).maxSz M1 :=
    maxSz_addVecW_simple (maxSz_mono hA (Nat.le_trans hM_MQ (le_mulSz W M_Q).1))
      (maxSz_mulVecW_simple h.hQ₁ hCm)
  have hR : (addVecW B (mulVecW h.Q₂ (constVec W m))).maxSz M1 :=
    maxSz_addVecW_simple (maxSz_mono hB (Nat.le_trans hM_MQ (le_mulSz W M_Q).1))
      (maxSz_mulVecW_simple h.hQ₂ hCm)
  exact ⟨h.Q₁, h.Q₂, h.hQ₁, h.hQ₂,
    zeroAbove_weaken_andL hΓ1 hχ1 (maxSz_mono h.hQ₁ hMQ_M1) hU h.hzQ₁,
    zeroAbove_weaken_andL hΓ1 hχ1 (maxSz_mono h.hQ₂ hMQ_M1) hU h.hzQ₂,
    fveceq_weaken_andL hΓ1 hχ1 hL hR hU h.heq⟩

/-- Strict-inequality `ZeroAbove` extraction: if `Γ ⊢ ltVec X (constVec W N)` and `N < 2 ^ K`
(`K ≤ W`), then every bit `j ≥ K` of `X` is provably `⊥` under `Γ`. -/
theorem zeroAbove_of_lt_constVec_strict {W M S N K : Nat} {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M)
    (hNK : N < 2 ^ K) (hKW : K ≤ W)
    (hlt : FDerives Γ (ltVec X (constVec W N)) S) :
    ZeroAbove Γ X K (S + (W + 1) * ruleCost7 (orderBound W M)) := by
  let Mc := orderBound W M
  have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
  have hC : (constVec W N).maxSz M := maxSz_mono (maxSz_constVec W N) hM
  have hltSz : ∀ r ≤ W, (ltVecAux X (constVec W N) r).bSize ≤ Mc := fun r hr => by
    refine Nat.le_trans (bSize_ltVecAux_le hX hC r) ?_
    dsimp only [Mc, orderBound]
    have := Nat.mul_le_mul (show r ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega)
    omega
  have aux : ∀ d, d ≤ W - K →
      FDerives Γ (ltVecAux X (constVec W N) (W - d)) (S + d * ruleCost7 Mc) ∧
      (∀ j : Fin W, W - d ≤ j.1 → FDerives Γ ((X j).iff .bot) (S + d * ruleCost7 Mc)) := by
    intro d hd
    induction d with
    | zero =>
        rw [Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
        exact ⟨hlt, fun j hj => absurd hj (Nat.not_le_of_gt j.isLt)⟩
    | succ d ih =>
        have ⟨hprev, hbits⟩ := ih (by omega)
        let idx := W - (d + 1)
        have hidxW : idx < W := by dsimp only [idx]; omega
        have hidxK : K ≤ idx := by dsimp only [idx]; omega
        have hstep_eq : W - d = idx + 1 := by dsimp only [idx]; omega
        rw [hstep_eq] at hprev
        dsimp only [ltVecAux] at hprev
        simp only [hidxW, ↓reduceDIte] at hprev
        have hNbit : constVec W N ⟨idx, hidxW⟩ = .bot := by
          dsimp only [constVec]
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hNK (two_pow_le_two_pow hidxK))]
          rfl
        rw [hNbit] at hprev
        let σ : Nat → BForm :=
          fun | 0 => X ⟨idx, hidxW⟩ | 1 => ltVecAux X (constVec W N) idx | _ => .bot
        let T1 : BForm :=
          .imp (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1))) (.var 1)
        let T2 : BForm :=
          .imp (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1)))
            (BForm.iff (.var 0) .bot)
        have ht1 : FProves (substBForm σ T1) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 2 Mc σ T1 (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hX _) hM_Mc
              | 1 => exact hltSz idx (by omega)
              | _ + 2 => omega)
            (varsLt_of_bool T1 (by decide))
            (fun v => by simp only [T1, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
        have ht2 : FProves (substBForm σ T2) (10 ^ 12 * (Mc + 1)) :=
          fproves_of_taut7 2 Mc σ T2 (by decide) (by decide)
            (fun i hi => by
              match i with
              | 0 => exact Nat.le_trans (hX _) hM_Mc
              | 1 => exact hltSz idx (by omega)
              | _ + 2 => omega)
            (varsLt_of_bool T2 (by decide))
            (fun v => by simp only [T2, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
        have hnext : FDerives Γ (ltVecAux X (constVec W N) idx) (S + (d + 1) * ruleCost7 Mc) := by
          refine (fderives_apply1 ht1 hprev).mono ?_
          have hΓc : Γ.bSize ≤ Mc := Nat.le_trans hΓ hM_Mc
          have hXc : (X ⟨idx, hidxW⟩).bSize ≤ Mc := Nat.le_trans (hX _) hM_Mc
          have hlc : (ltVecAux X (constVec W N) idx).bSize ≤ Mc := hltSz idx (by omega)
          have hlin : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
              (BForm.or (.and (.neg (X ⟨idx, hidxW⟩)) .bot)
                (.and ((X ⟨idx, hidxW⟩).iff .bot) (ltVecAux X (constVec W N) idx))).bSize +
              (ltVecAux X (constVec W N) idx).bSize) + 25 ≤ ruleCost7 Mc := by
            dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
          rw [Nat.succ_mul d, ← Nat.add_assoc, Nat.add_assoc (S + d * ruleCost7 Mc),
              Nat.add_assoc (S + d * ruleCost7 Mc)]
          exact Nat.add_le_add_left hlin _
        have hbit_idx : FDerives Γ ((X ⟨idx, hidxW⟩).iff .bot) (S + (d + 1) * ruleCost7 Mc) := by
          refine (fderives_apply1 ht2 hprev).mono ?_
          have hΓc : Γ.bSize ≤ Mc := Nat.le_trans hΓ hM_Mc
          have hXc : (X ⟨idx, hidxW⟩).bSize ≤ Mc := Nat.le_trans (hX _) hM_Mc
          have hlc : (ltVecAux X (constVec W N) idx).bSize ≤ Mc := hltSz idx (by omega)
          have hlin : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
              (BForm.or (.and (.neg (X ⟨idx, hidxW⟩)) .bot)
                (.and ((X ⟨idx, hidxW⟩).iff .bot) (ltVecAux X (constVec W N) idx))).bSize +
              ((X ⟨idx, hidxW⟩).iff .bot).bSize) + 25 ≤ ruleCost7 Mc := by
            dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
          rw [Nat.succ_mul d, ← Nat.add_assoc, Nat.add_assoc (S + d * ruleCost7 Mc),
              Nat.add_assoc (S + d * ruleCost7 Mc)]
          exact Nat.add_le_add_left hlin _
        refine ⟨hnext, fun j hj => ?_⟩
        if hjEq : j.1 = idx then
          rw [show j = ⟨idx, hidxW⟩ from Fin.ext hjEq]; exact hbit_idx
        else
          refine (hbits j (by dsimp only [idx] at hj hjEq; omega)).mono ?_
          rw [Nat.succ_mul d, ← Nat.add_assoc]; exact Nat.le_add_right _ _
  have hfin := aux (W - K) (Nat.le_refl _)
  intro j hj
  refine (hfin.2 j (by omega)).mono ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) S

/-- General `ZeroAbove` extraction for `N ≤ 2 ^ K` (`K ≤ W`), covering `N = 2 ^ K` as well. -/
theorem zeroAbove_of_lt_constVec_le {W M S N K : Nat} {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M)
    (hNK : N ≤ 2 ^ K) (hKW : K ≤ W)
    (hlt : FDerives Γ (ltVec X (constVec W N)) S) :
    ZeroAbove Γ X K (S + (W + 1) * ruleCost7 (orderBound W M)) := by
  if hltN : N < 2 ^ K then
    exact zeroAbove_of_lt_constVec_strict hΓ hX hM hltN hKW hlt
  else
    have hNeq : N = 2 ^ K := by omega
    subst hNeq
    let Mc := orderBound W M
    have hM_Mc : M ≤ Mc := (orderBound_bounds W M).1
    have hC : (constVec W (2 ^ K)).maxSz M := maxSz_mono (maxSz_constVec W (2 ^ K)) hM
    have hltSz : ∀ r ≤ W, (ltVecAux X (constVec W (2 ^ K)) r).bSize ≤ Mc := fun r hr => by
      refine Nat.le_trans (bSize_ltVecAux_le hX hC r) ?_
      dsimp only [Mc, orderBound]
      have := Nat.mul_le_mul (show r ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega)
      omega
    if hKW' : K < W then
      have hbot_lt : ∀ r ≤ K, FDerives Γ (.neg (ltVecAux X (constVec W (2 ^ K)) r))
          ((r + 1) * ruleCost7 Mc) := by
        intro r hr
        induction r with
        | zero =>
            dsimp only [ltVecAux]
            let σ : Nat → BForm := fun _ => .bot
            let T : BForm := .neg .bot
            have ht : FProves (.neg .bot) (10 ^ 12 * (Mc + 1)) :=
              fproves_of_taut7 0 Mc σ T (by decide) (by decide)
                (fun _ hi => absurd hi (Nat.not_lt_zero _)) (varsLt_of_bool T (by decide))
                (fun _ => rfl)
            refine (fderives_weaken Γ ht).mono ?_
            have hΓc : Γ.bSize ≤ Mc := Nat.le_trans hΓ hM_Mc
            dsimp only [ruleCost7, BForm.bSize]; omega
        | succ r ihr =>
            have hprev := ihr (by omega)
            have hrW : r < W := by omega
            dsimp only [ltVecAux]; simp only [hrW, ↓reduceDIte]
            have hbit : constVec W (2 ^ K) ⟨r, hrW⟩ = .bot := by
              dsimp only [constVec]; rw [Nat.testBit_two_pow]
              simp [show ¬ (K = r) by omega]
            rw [hbit]
            let σ : Nat → BForm :=
              fun | 0 => X ⟨r, hrW⟩ | 1 => ltVecAux X (constVec W (2 ^ K)) r | _ => .bot
            let T : BForm := .imp (.neg (.var 1))
              (.neg (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1))))
            have ht : FProves (substBForm σ T) (10 ^ 12 * (Mc + 1)) :=
              fproves_of_taut7 2 Mc σ T (by decide) (by decide)
                (fun i hi => by
                  match i with
                  | 0 => exact Nat.le_trans (hX _) hM_Mc
                  | 1 => exact hltSz r (by omega)
                  | _ + 2 => omega)
                (varsLt_of_bool T (by decide))
                (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
            refine (fderives_apply1 ht hprev).mono ?_
            have hΓc : Γ.bSize ≤ Mc := Nat.le_trans hΓ hM_Mc
            have hXc : (X ⟨r, hrW⟩).bSize ≤ Mc := Nat.le_trans (hX _) hM_Mc
            have hlc : (ltVecAux X (constVec W (2 ^ K)) r).bSize ≤ Mc := hltSz r (by omega)
            have hlin : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
                (BForm.neg (ltVecAux X (constVec W (2 ^ K)) r)).bSize +
                (BForm.neg (.or (.and (.neg (X ⟨r, hrW⟩)) .bot)
                  (.and ((X ⟨r, hrW⟩).iff .bot) (ltVecAux X (constVec W (2 ^ K)) r)))).bSize) + 25 ≤
                ruleCost7 Mc := by
              dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
            rw [Nat.succ_mul (r + 1), Nat.add_assoc ((r + 1) * ruleCost7 Mc),
                Nat.add_assoc ((r + 1) * ruleCost7 Mc)]
            exact Nat.add_le_add_left hlin _
      have aux : ∀ d, d ≤ W - (K + 1) →
          FDerives Γ (ltVecAux X (constVec W (2 ^ K)) (W - d)) (S + d * ruleCost7 Mc) ∧
          (∀ j : Fin W, W - d ≤ j.1 → FDerives Γ ((X j).iff .bot) (S + d * ruleCost7 Mc)) := by
        intro d hd
        induction d with
        | zero =>
            rw [Nat.sub_zero, Nat.zero_mul, Nat.add_zero]
            exact ⟨hlt, fun j hj => absurd hj (Nat.not_le_of_gt j.isLt)⟩
        | succ d ih =>
            have ⟨hprev, hbits⟩ := ih (by omega)
            let idx := W - (d + 1)
            have hidxW : idx < W := by dsimp only [idx]; omega
            have hstep_eq : W - d = idx + 1 := by dsimp only [idx]; omega
            rw [hstep_eq] at hprev
            dsimp only [ltVecAux] at hprev; simp only [hidxW, ↓reduceDIte] at hprev
            have hNbit : constVec W (2 ^ K) ⟨idx, hidxW⟩ = .bot := by
              dsimp only [constVec]; rw [Nat.testBit_two_pow]
              simp [show ¬ (K = idx) by dsimp only [idx]; omega]
            rw [hNbit] at hprev
            let σ : Nat → BForm :=
              fun | 0 => X ⟨idx, hidxW⟩ | 1 => ltVecAux X (constVec W (2 ^ K)) idx | _ => .bot
            let T1 : BForm :=
              .imp (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1))) (.var 1)
            let T2 : BForm :=
              .imp (.or (.and (.neg (.var 0)) .bot) (.and (BForm.iff (.var 0) .bot) (.var 1)))
                (BForm.iff (.var 0) .bot)
            have ht1 : FProves (substBForm σ T1) (10 ^ 12 * (Mc + 1)) :=
              fproves_of_taut7 2 Mc σ T1 (by decide) (by decide)
                (fun i hi => by
                  match i with
                  | 0 => exact Nat.le_trans (hX _) hM_Mc
                  | 1 => exact hltSz idx (by omega)
                  | _ + 2 => omega)
                (varsLt_of_bool T1 (by decide))
                (fun v => by simp only [T1, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
            have ht2 : FProves (substBForm σ T2) (10 ^ 12 * (Mc + 1)) :=
              fproves_of_taut7 2 Mc σ T2 (by decide) (by decide)
                (fun i hi => by
                  match i with
                  | 0 => exact Nat.le_trans (hX _) hM_Mc
                  | 1 => exact hltSz idx (by omega)
                  | _ + 2 => omega)
                (varsLt_of_bool T2 (by decide))
                (fun v => by simp only [T2, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
            have hnext : FDerives Γ (ltVecAux X (constVec W (2 ^ K)) idx) (S + (d + 1) * ruleCost7 Mc) := by
              refine (fderives_apply1 ht1 hprev).mono ?_
              have hΓc : Γ.bSize ≤ Mc := Nat.le_trans hΓ hM_Mc
              have hXc : (X ⟨idx, hidxW⟩).bSize ≤ Mc := Nat.le_trans (hX _) hM_Mc
              have hlc : (ltVecAux X (constVec W (2 ^ K)) idx).bSize ≤ Mc := hltSz idx (by omega)
              have hlin : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
                  (BForm.or (.and (.neg (X ⟨idx, hidxW⟩)) .bot)
                    (.and ((X ⟨idx, hidxW⟩).iff .bot) (ltVecAux X (constVec W (2 ^ K)) idx))).bSize +
                  (ltVecAux X (constVec W (2 ^ K)) idx).bSize) + 25 ≤ ruleCost7 Mc := by
                dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
              rw [Nat.succ_mul d, ← Nat.add_assoc, Nat.add_assoc (S + d * ruleCost7 Mc),
                  Nat.add_assoc (S + d * ruleCost7 Mc)]
              exact Nat.add_le_add_left hlin _
            have hbit_idx : FDerives Γ ((X ⟨idx, hidxW⟩).iff .bot) (S + (d + 1) * ruleCost7 Mc) := by
              refine (fderives_apply1 ht2 hprev).mono ?_
              have hΓc : Γ.bSize ≤ Mc := Nat.le_trans hΓ hM_Mc
              have hXc : (X ⟨idx, hidxW⟩).bSize ≤ Mc := Nat.le_trans (hX _) hM_Mc
              have hlc : (ltVecAux X (constVec W (2 ^ K)) idx).bSize ≤ Mc := hltSz idx (by omega)
              have hlin : 10 ^ 12 * (Mc + 1) + 12 * (Γ.bSize +
                  (BForm.or (.and (.neg (X ⟨idx, hidxW⟩)) .bot)
                    (.and ((X ⟨idx, hidxW⟩).iff .bot) (ltVecAux X (constVec W (2 ^ K)) idx))).bSize +
                  ((X ⟨idx, hidxW⟩).iff .bot).bSize) + 25 ≤ ruleCost7 Mc := by
                dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
              rw [Nat.succ_mul d, ← Nat.add_assoc, Nat.add_assoc (S + d * ruleCost7 Mc),
                  Nat.add_assoc (S + d * ruleCost7 Mc)]
              exact Nat.add_le_add_left hlin _
            refine ⟨hnext, fun j hj => ?_⟩
            if hjEq : j.1 = idx then
              rw [show j = ⟨idx, hidxW⟩ from Fin.ext hjEq]; exact hbit_idx
            else
              refine (hbits j (by dsimp only [idx] at hj hjEq; omega)).mono ?_
              rw [Nat.succ_mul d, ← Nat.add_assoc]; exact Nat.le_add_right _ _
      have hfin := aux (W - (K + 1)) (Nat.le_refl _)
      have hltK1 : FDerives Γ (ltVecAux X (constVec W (2 ^ K)) (K + 1))
          (S + (W - (K + 1)) * ruleCost7 Mc) := by
        simpa [show W - (W - (K + 1)) = K + 1 by omega] using hfin.1
      dsimp only [ltVecAux] at hltK1; simp only [hKW', ↓reduceDIte] at hltK1
      have hbitK : constVec W (2 ^ K) ⟨K, hKW'⟩ = .top := by
        dsimp only [constVec]; simp
      rw [hbitK] at hltK1
      have hnotK := hbot_lt K (Nat.le_refl K)
      let σ : Nat → BForm :=
        fun | 0 => X ⟨K, hKW'⟩ | 1 => ltVecAux X (constVec W (2 ^ K)) K | _ => .bot
      let T : BForm :=
        .imp (.or (.and (.neg (.var 0)) .top) (.and (BForm.iff (.var 0) .top) (.var 1)))
          (.imp (.neg (.var 1)) (BForm.iff (.var 0) .bot))
      have ht : FProves
          (.imp (.or (.and (.neg (X ⟨K, hKW'⟩)) .top)
              (.and ((X ⟨K, hKW'⟩).iff .top) (ltVecAux X (constVec W (2 ^ K)) K)))
            (.imp (.neg (ltVecAux X (constVec W (2 ^ K)) K)) ((X ⟨K, hKW'⟩).iff .bot)))
          (10 ^ 12 * (Mc + 1)) :=
        fproves_of_taut7 2 Mc σ T (by decide) (by decide)
          (fun i hi => by
            match i with
            | 0 => exact Nat.le_trans (hX _) hM_Mc
            | 1 => exact hltSz K (by omega)
            | _ + 2 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
      have hXK : FDerives Γ ((X ⟨K, hKW'⟩).iff .bot) (S + (W + 1) * ruleCost7 Mc) := by
        refine (fderives_apply2 ht hltK1 hnotK).mono ?_
        have hΓc : Γ.bSize ≤ Mc := Nat.le_trans hΓ hM_Mc
        have hXc : (X ⟨K, hKW'⟩).bSize ≤ Mc := Nat.le_trans (hX _) hM_Mc
        have hlc : (ltVecAux X (constVec W (2 ^ K)) K).bSize ≤ Mc := hltSz K (by omega)
        have hlin : 10 ^ 12 * (Mc + 1) + 20 * (Γ.bSize +
            (BForm.or (.and (.neg (X ⟨K, hKW'⟩)) .top)
              (.and ((X ⟨K, hKW'⟩).iff .top) (ltVecAux X (constVec W (2 ^ K)) K))).bSize +
            (BForm.neg (ltVecAux X (constVec W (2 ^ K)) K)).bSize +
            ((X ⟨K, hKW'⟩).iff .bot).bSize) + 50 ≤ ruleCost7 Mc := by
          dsimp only [ruleCost7, BForm.iff, BForm.bSize]; omega
        have hsum : (W - (K + 1)) * ruleCost7 Mc + (K + 1) * ruleCost7 Mc + ruleCost7 Mc =
            (W + 1) * ruleCost7 Mc := by
          rw [← Nat.add_mul, show W - (K + 1) + (K + 1) = W by omega, Nat.succ_mul W]
        have hfin_sz : S + (W - (K + 1)) * ruleCost7 Mc + (K + 1) * ruleCost7 Mc + ruleCost7 Mc =
            S + (W + 1) * ruleCost7 Mc := by
          rw [Nat.add_assoc S, Nat.add_assoc S, hsum]
        rw [← hfin_sz, Nat.add_assoc (S + (W - (K + 1)) * ruleCost7 Mc + (K + 1) * ruleCost7 Mc),
            Nat.add_assoc (S + (W - (K + 1)) * ruleCost7 Mc + (K + 1) * ruleCost7 Mc)]
        exact Nat.add_le_add_left hlin _
      intro j hj
      if hjK : j.1 = K then
        rw [show j = ⟨K, hKW'⟩ from Fin.ext hjK]; exact hXK
      else
        refine (hfin.2 j (by omega)).mono ?_
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) S
    else
      intro j hj; exact False.elim (by omega)

/-- Helper: `ZeroAbove` is preserved under `FVecEq`. -/
theorem zeroAbove_of_fveceq {W M K S₁ S₂ : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M)
    (heq : FVecEq Γ A B S₁) (hzA : ZeroAbove Γ A K S₂) :
    ZeroAbove Γ B K (S₁ + S₂ + ruleCost M) := fun j hj => by
  let σ : Nat → BForm := fun | 0 => A j | 1 => B j | _ => .bot
  let T : BForm :=
    .imp (BForm.iff (.var 0) (.var 1)) (.imp (BForm.iff (.var 0) .bot) (BForm.iff (.var 1) .bot))
  have ht : FProves (.imp ((A j).iff (B j)) (.imp ((A j).iff .bot) ((B j).iff .bot)))
      (10 ^ 10 * (M + 1)) :=
    fproves_of_small_taut 2 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hA j | 1 => exact hB j | _ + 2 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
  refine (fderives_apply2 ht (heq j) (hzA j hj)).mono ?_
  have := hA j; have := hB j
  dsimp only [ruleCost, BForm.iff, BForm.bSize]
  omega

/-- Unconditional `ZeroAbove` for `selectVec` whenever every branch vector has bit `⊥` above `K`. -/
theorem zeroAbove_selectVec_const {W M K : Nat} {Γ : BForm} (cases : List (BForm × BVec W))
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    (hc : ∀ c ∈ cases, c.1.bSize ≤ M ∧ ∀ j : Fin W, K ≤ j.1 → c.2 j = .bot) :
    ZeroAbove Γ (selectVec cases) K
      ((cases.length + 1) * ruleCost ((cases.length + 1) * (2 * M + 4))) := by
  have aux : ∀ (L : List (BForm × BVec W)) (j : Fin W), K ≤ j.1 →
      (∀ c ∈ L, c.1.bSize ≤ M ∧ c.2 j = .bot) →
      FDerives Γ ((orList (L.map fun c => BForm.and c.1 (c.2 j))).iff .bot)
        ((L.length + 1) * ruleCost ((L.length + 1) * (2 * M + 4))) := by
    intro L j hj
    induction L with
    | nil =>
        intro _
        dsimp only [List.map, orList, List.length]
        refine (fderives_iff_refl Γ .bot).mono ?_
        dsimp only [ruleCost, BForm.bSize]; omega
    | cons c cs ih =>
        intro hL
        have ⟨hc1, hc2⟩ := hL c (List.mem_cons_self ..)
        cases cs with
        | nil =>
            dsimp only [List.map, orList]
            rw [hc2]
            let Mc := (0 + 2) * (2 * M + 4)
            have hc1c : c.1.bSize ≤ Mc := by dsimp only [Mc]; omega
            have hΓc : Γ.bSize ≤ Mc := by dsimp only [Mc]; omega
            let σ : Nat → BForm := fun | 0 => c.1 | _ => .bot
            let T : BForm := BForm.iff (.and (.var 0) .bot) .bot
            have ht : FProves ((BForm.and c.1 .bot).iff .bot) (10 ^ 10 * (Mc + 1)) :=
              fproves_of_small_taut 1 Mc σ T (by decide) (by decide)
                (fun i hi => by match i with | 0 => exact hc1c | _ + 1 => omega)
                (varsLt_of_bool T (by decide))
                (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> rfl)
            refine (fderives_weaken Γ ht).mono ?_
            dsimp only [List.length_cons, List.length_nil, ruleCost, BForm.iff, BForm.bSize, Mc]
            omega
        | cons c2 cs2 =>
            have hcs := ih fun x hx => hL x (List.mem_cons_of_mem c hx)
            dsimp only [List.map, orList]
            rw [hc2]
            let R := orList (List.map (fun x => BForm.and x.1 (x.2 j)) (c2 :: cs2))
            have hRsz : R.bSize ≤ ((c2 :: cs2).length + 1) * (2 * M + 4) := by
              have h1 := bSize_orList_le ((c2 :: cs2).map fun x => BForm.and x.1 (x.2 j)) (2 * M + 2) (by
                intro φ hφ
                rcases List.mem_map.mp hφ with ⟨x, hxm, rfl⟩
                have ⟨hx1, hx2⟩ := hL x (List.mem_cons_of_mem c hxm)
                rw [hx2]; dsimp only [BForm.bSize]; omega)
              have hlen : ((c2 :: cs2).map fun x => BForm.and x.1 (x.2 j)).length = (c2 :: cs2).length :=
                List.length_map ..
              rw [hlen] at h1
              have hmul : (c2 :: cs2).length * (2 * M + 2 + 1) ≤ (c2 :: cs2).length * (2 * M + 4) :=
                Nat.mul_le_mul_left _ (by omega)
              dsimp only [R]
              rw [Nat.succ_mul (c2 :: cs2).length]
              omega
            let Mc := ((c2 :: cs2).length + 2) * (2 * M + 4)
            have hMc_le : ((c2 :: cs2).length + 1) * (2 * M + 4) ≤ Mc := Nat.mul_le_mul_right _ (by omega)
            have hΓc : Γ.bSize ≤ Mc := by
              have : 1 * (2 * M + 4) ≤ Mc := Nat.mul_le_mul_right _ (by omega)
              omega
            have hc1c : c.1.bSize ≤ Mc := by
              have : 1 * (2 * M + 4) ≤ Mc := Nat.mul_le_mul_right _ (by omega)
              omega
            have hRc : R.bSize ≤ Mc := Nat.le_trans hRsz hMc_le
            let σ : Nat → BForm := fun | 0 => c.1 | 1 => R | _ => .bot
            let T : BForm :=
              .imp (BForm.iff (.var 1) .bot) (BForm.iff (.or (.and (.var 0) .bot) (.var 1)) .bot)
            have ht : FProves (.imp (R.iff .bot) ((BForm.or (.and c.1 .bot) R).iff .bot))
                (10 ^ 10 * (Mc + 1)) :=
              fproves_of_small_taut 2 Mc σ T (by decide) (by decide)
                (fun i hi => by match i with | 0 => exact hc1c | 1 => exact hRc | _ + 2 => omega)
                (varsLt_of_bool T (by decide))
                (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
            have hstep : FDerives Γ ((BForm.or (.and c.1 .bot) R).iff .bot)
                (((c :: c2 :: cs2).length + 1) * ruleCost (((c :: c2 :: cs2).length + 1) * (2 * M + 4))) := by
              refine (fderives_apply1 ht hcs).mono ?_
              have hlin : 10 ^ 10 * (Mc + 1) + 12 * (Γ.bSize + (R.iff .bot).bSize +
                  ((BForm.or (.and c.1 .bot) R).iff .bot).bSize) + 25 ≤ ruleCost Mc := by
                dsimp only [ruleCost, BForm.iff, BForm.bSize]; omega
              have hmono : ((c2 :: cs2).length + 1) * ruleCost (((c2 :: cs2).length + 1) * (2 * M + 4)) ≤
                  ((c2 :: cs2).length + 1) * ruleCost Mc := Nat.mul_le_mul_left _ (ruleCost_mono hMc_le)
              have hlen_eq : (c :: c2 :: cs2).length + 1 = ((c2 :: cs2).length + 1) + 1 := rfl
              rw [hlen_eq, Nat.succ_mul ((c2 :: cs2).length + 1),
                  Nat.add_assoc (((c2 :: cs2).length + 1) * _),
                  Nat.add_assoc (((c2 :: cs2).length + 1) * _)]
              exact Nat.add_le_add hmono hlin
            exact hstep
  intro j hj
  exact aux cases j hj fun c hm => ⟨(hc c hm).1, (hc c hm).2 j hj⟩

/-- Opaque-unit core of `zeroAbove_sumVecsW`. -/
private theorem zeroAbove_sumVecsW_core {W M Mb K S₀ U : Nat} {Γ : BForm} (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    (hL : ∀ X ∈ L, X.maxSz M) (hzL : ∀ X ∈ L, ZeroAbove Γ X K S₀)
    (hM_Mb : M ≤ Mb)
    (hsuf_sz : ∀ t ≤ L.length, (sumVecsW (L.drop (L.length - t))).maxSz Mb)
    (hU_bar : barStep W (addSz W (addSz W Mb)) ≤ U)
    (hU_sum : sumStep W L.length M ≤ U) (hU_S0 : S₀ ≤ U) :
    ZeroAbove Γ (sumVecsW L) (K + L.length) ((W + 16) ^ 3 * (L.length + 1) * U) := by
  let M1 := addSz W Mb
  let M2 := addSz W M1
  have hMb1 : 1 ≤ Mb := Nat.le_trans hM hM_Mb
  have hMb_M1 : Mb ≤ M1 := (le_addSz W Mb).1
  have hM1_M2 : M1 ≤ M2 := (le_addSz W M1).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_Mb (Nat.le_trans hMb_M1 hM1_M2)
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM hM_M2
  have hU_rc2 : ruleCost M2 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M2).1 (le_addSz W _).1)) hU_bar
  have hU_vsM : vecStep W M ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans hM_M2
      (Nat.le_trans (le_barSz W M2).1 (le_addSz W _).1))) hU_bar
  have hU_bar1 : barStep W M1 ≤ U := Nat.le_trans (barStep_mono hM1_M2) hU_bar
  have hU_barMb : barStep W Mb ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans hMb_M1 hM1_M2)) hU_bar
  -- Overhead bound for `zeroAbove_pack` and `zeroAbove_unpack` at `M2`:
  have hpack_lin : 50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) +
      10 * M2 + 8 * addSz W M2 + 8 * (4 * M2 + 5) + 20 ≤ U := by
    have hM2_add : (W + 1) * (4 * M2 + 6) ≤ addSz W M2 := by
      dsimp only [addSz]
      have h1 : (W + 1) * (4 * M2 + 6) ≤ (W + 2) * (16 * (M2 + 2)) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [← Nat.mul_assoc, Nat.mul_comm (W + 2) 16] at h1
      exact h1
    have hW1 : 50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤
        200 * (W + 1) * addSz W M2 := by
      have hinner : W * (4 * M2 + 6) + (4 * M2 + 5) + 2 ≤ 4 * addSz W M2 := by
        have : W * (4 * M2 + 6) ≤ (W + 1) * (4 * M2 + 6) := Nat.mul_le_mul_right _ (by omega)
        have hM2_le : M2 ≤ addSz W M2 := (le_addSz W M2).1
        have h16 : 16 * (M2 + 2) ≤ addSz W M2 := by
          dsimp only [addSz]
          have : 16 * 1 * (M2 + 2) ≤ 16 * (W + 2) * (M2 + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (by omega))
          omega
        omega
      have hmul := Nat.mul_le_mul_left (50 * (W + 1)) hinner
      have hre : 50 * (W + 1) * (4 * addSz W M2) = 200 * (W + 1) * addSz W M2 := by
        rw [Nat.mul_left_comm (50 * (W + 1)) 4, ← Nat.mul_assoc 4 (50 * (W + 1)), ← Nat.mul_assoc 4 50]
      rw [hre] at hmul; exact hmul
    have hW_bar : (W + 1) * addSz W M2 ≤ (W + 16) * addSz W (barSz W M2) :=
      Nat.mul_le_mul (by omega) (addSz_mono (le_barSz W M2).1)
    have hrc_big : 200 * (W + 16) * addSz W (barSz W M2) + 50 * addSz W (barSz W M2) ≤
        (W + 16) ^ 12 * (10 ^ 12 * ((barSz W M2) ^ 2 + 1)) := by
      have hA_le : addSz W (barSz W M2) ≤ 16 * (W + 16) * (barSz W M2 + 2) := by
        dsimp only [addSz]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (by omega))
      have hB1 : 1 ≤ barSz W M2 := (le_barSz W M2).2
      have hsq : barSz W M2 + 2 ≤ 3 * ((barSz W M2) ^ 2 + 1) := by
        rw [Nat.pow_two]; have : barSz W M2 ≤ barSz W M2 * barSz W M2 := Nat.le_mul_of_pos_right _ hB1
        omega
      have hA2 : addSz W (barSz W M2) ≤ 48 * (W + 16) * ((barSz W M2) ^ 2 + 1) := by
        refine Nat.le_trans hA_le (Nat.le_trans (Nat.mul_le_mul_left _ hsq) ?_)
        have hre : 16 * (W + 16) * (3 * ((barSz W M2) ^ 2 + 1)) =
            48 * (W + 16) * ((barSz W M2) ^ 2 + 1) := by
          rw [Nat.mul_left_comm (16 * (W + 16)) 3, ← Nat.mul_assoc 3 (16 * (W + 16)), ← Nat.mul_assoc 3 16]
        rw [hre]; exact Nat.le_refl _
      have h16p : 1 ≤ W + 16 := by omega
      have hpow2 : (W + 16) ^ 2 ≤ (W + 16) ^ 12 := bar_pow_le (by omega)
      have hLHS : 200 * (W + 16) * addSz W (barSz W M2) + 50 * addSz W (barSz W M2) ≤
          250 * (W + 16) * addSz W (barSz W M2) := by
        have h50 : 50 * addSz W (barSz W M2) ≤ 50 * (W + 16) * addSz W (barSz W M2) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 50 h16p)
        have hre : 200 * (W + 16) * addSz W (barSz W M2) + 50 * (W + 16) * addSz W (barSz W M2) =
            250 * (W + 16) * addSz W (barSz W M2) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
        exact Nat.le_trans (Nat.add_le_add_left h50 _) (Nat.le_of_eq hre)
      refine Nat.le_trans hLHS (Nat.le_trans (Nat.mul_le_mul_left (250 * (W + 16)) hA2) ?_)
      have hre : 250 * (W + 16) * (48 * (W + 16) * ((barSz W M2) ^ 2 + 1)) =
          12000 * (W + 16) ^ 2 * ((barSz W M2) ^ 2 + 1) := by
        rw [Nat.pow_two (W + 16), ← Nat.mul_assoc (250 * (W + 16)), Nat.mul_assoc 250 (W + 16),
            Nat.mul_left_comm (W + 16) 48, ← Nat.mul_assoc 250 48, show 250 * 48 = 12000 from rfl,
            Nat.mul_assoc 12000]
      rw [hre]
      have hcoeff : 12000 * (W + 16) ^ 2 * ((barSz W M2) ^ 2 + 1) ≤
          (W + 16) ^ 12 * (10 ^ 12 * ((barSz W M2) ^ 2 + 1)) := by
        rw [Nat.mul_left_comm ((W + 16) ^ 12) (10 ^ 12), ← Nat.mul_assoc (10 ^ 12)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hpow2)
      exact hcoeff
    have hbar_part : (W + 16) ^ 12 * (10 ^ 12 * ((barSz W M2) ^ 2 + 1)) ≤ U :=
      Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hU_bar
    have hM2_A : M2 ≤ addSz W (barSz W M2) := Nat.le_trans (le_barSz W M2).1 (le_addSz W _).1
    have hAM2_A : addSz W M2 ≤ addSz W (barSz W M2) := addSz_mono (le_barSz W M2).1
    have htail : 10 * M2 + 8 * addSz W M2 + 8 * (4 * M2 + 5) + 20 ≤ 50 * addSz W (barSz W M2) := by
      have h16_A : 16 * (M2 + 2) ≤ addSz W (barSz W M2) := by
        have : 16 * (M2 + 2) ≤ addSz W M2 := by
          dsimp only [addSz]
          exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 16 (by omega))
        exact Nat.le_trans this hAM2_A
      omega
    have h200 : 200 * (W + 1) * addSz W M2 ≤ 200 * (W + 16) * addSz W (barSz W M2) := by
      rw [Nat.mul_assoc 200, Nat.mul_assoc 200]
      exact Nat.mul_le_mul_left 200 hW_bar
    rw [Nat.add_assoc (50 * (W + 1) * _), Nat.add_assoc (50 * (W + 1) * _), Nat.add_assoc (50 * (W + 1) * _)]
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans hW1 h200) htail) (Nat.le_trans hrc_big hbar_part)
  -- Suffix invariant `inv t := zeroAboveForm (sumVecsW (L.drop (L.length - t))) (K + t)`.
  let suf : Nat → List (BVec W) := fun t => L.drop (L.length - t)
  let inv : Nat → BForm := fun t => BonetPitassiRazModExpCRT.zeroAboveForm (sumVecsW (suf t)) (K + t)
  have hsuf_sub : ∀ t, ∀ X ∈ suf t, X ∈ L := fun t X hX => List.mem_of_mem_drop hX
  have hsuf_len : ∀ t ≤ L.length, (suf t).length = t := fun t ht => by
    dsimp only [suf]; rw [List.length_drop]; omega
  have hinv_sz : ∀ t ≤ L.length, (inv t).bSize ≤ M1 := fun t ht =>
    BonetPitassiRazModExpCRT.bSize_zeroAboveForm_le (hsuf_sz t ht) (K + t)
  have hbase : FDerives Γ (inv 0) ((W + 16) * (6 * U)) := by
    have hnil_eq : suf 0 = [] := by
      dsimp only [suf]; rw [Nat.sub_zero]; exact List.drop_length
    have h0 : ZeroAbove Γ (sumVecsW (suf 0)) (K + 0) (4 * U) := by
      have h1 : FVecEq Γ (sumVecsW (suf 0)) (zeroVec W) (vecStep W M) := by
        rw [hnil_eq]; exact frege_sumVecsW_nil (W := W) hM hΓ
      have h1s := fveceq_symm (M := M2) (Nat.le_trans hΓ hM_M2)
        (maxSz_mono (hsuf_sz 0 (Nat.zero_le _)) (Nat.le_trans hMb_M1 hM1_M2))
        (maxSz_mono (maxSz_zeroVec W) hM2_1) h1
      have h2 : ZeroAbove Γ (zeroVec W) (K + 0) (ruleCost M2) := by
        rw [← constVec_zero_eq_zeroVec]
        exact zeroAbove_constVec (Nat.le_trans hΓ hM_M2) 0 (K + 0) (Nat.pow_pos (by omega))
      have h3 := zeroAbove_of_fveceq (Nat.le_trans hΓ hM_M2) (maxSz_mono (maxSz_zeroVec W) hM2_1)
        (maxSz_mono (hsuf_sz 0 (Nat.zero_le _)) (Nat.le_trans hMb_M1 hM1_M2)) h1s h2
      refine zeroAbove_mono h3 (Nat.le_refl _) ?_
      have hle := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hU_vsM hU_rc2) hU_rc2) hU_rc2
      exact Nat.le_trans hle (by
        rw [show (4 : Nat) = 1 + 1 + 1 + 1 from rfl]; repeat rw [Nat.add_mul]
        repeat rw [Nat.one_mul]
        exact Nat.le_refl _)
    have hpk := BonetPitassiRazModExpCRT.zeroAbove_pack (M := M2) (Nat.le_trans hΓ hM_M2)
      (maxSz_mono (hsuf_sz 0 (Nat.zero_le _)) (Nat.le_trans hMb_M1 hM1_M2)) h0
    refine hpk.mono ?_
    have hinner : (4 * U + 4 * M2 + 12) + 50 * (M2 + W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤ 6 * U := by
      have h1 : 50 * (M2 + W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤
          50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) + 50 * M2 := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have h50 : 50 * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤
            50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 50 (by omega))
        have h50' : 50 * (W * (4 * M2 + 6)) + 50 * ((4 * M2 + 5) + 2) ≤
            50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) := by
          rw [Nat.add_assoc (W * (4 * M2 + 6)), Nat.mul_add] at h50
          exact h50
        have hsplit : ∀ a b c d : Nat, 50 * a + 50 * b + 50 * c + 50 * d = (50 * b + 50 * (c + d)) + 50 * a :=
          fun _ _ _ _ => by omega
        rw [hsplit]
        exact Nat.add_le_add_right h50' _
      have h2 : 4 * M2 + 12 + 50 * M2 ≤ U := by
        have : 4 * M2 + 12 + 50 * M2 ≤ ruleCost M2 := by dsimp only [ruleCost]; omega
        exact Nat.le_trans this hU_rc2
      have h3 : 50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤ U :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hpack_lin
      have htot := Nat.add_le_add (Nat.add_le_add_left h2 (4 * U)) h3
      have hre : ∀ u a b c d : Nat, (4 * u + a + b) + (c + 50 * d) = 4 * u + (a + b + 50 * d) + c :=
        fun _ _ _ _ _ => by omega
      have h6 : ∀ u : Nat, 4 * u + u + u = 6 * u := fun _ => by omega
      exact Nat.le_trans (Nat.add_le_add_left h1 _) (by rw [hre, ← h6 U]; exact htot)
    exact Nat.mul_le_mul (by omega) hinner
  -- Step `t → t + 1` (`t < L.length`): `suf (t + 1) = L[L.length - (t + 1)] :: suf t`.
  have hstep : ∀ t < L.length, FDerives (.and Γ (inv t)) (inv (t + 1)) ((W + 16) * (20 * U)) := by
    intro t ht
    let idx := L.length - (t + 1)
    have hidx : idx < L.length := by dsimp only [idx]; omega
    let A := L[idx]'hidx
    have hA_mem : A ∈ L := List.getElem_mem hidx
    have hsuf_cons : suf (t + 1) = A :: suf t := by
      dsimp only [suf, A, idx]
      rw [show L.length - t = (L.length - (t + 1)) + 1 by omega]
      exact List.drop_eq_getElem_cons hidx
    have hΓt_sz : (BForm.and Γ (inv t)).bSize ≤ M2 := by
      have h1 : (BForm.and Γ (inv t)).bSize ≤ M1 + M1 + 1 := by
        have := Nat.le_trans hΓ (Nat.le_trans hM_Mb hMb_M1)
        have := hinv_sz t (by omega)
        dsimp only [BForm.bSize]; omega
      have h2 : 16 * 2 * (M1 + 2) ≤ M2 := by
        dsimp only [M2, addSz]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (by omega))
      omega
    have hΓt_inv : FDerives (.and Γ (inv t)) (inv t) U :=
      fderives_andER_u (Nat.le_trans hΓ (Nat.le_trans hM_Mb hMb_M1)) (hinv_sz t (by omega)) hU_bar1
    have hz_prev : ZeroAbove (.and Γ (inv t)) (sumVecsW (suf t)) (K + t) (2 * U) :=
      zeroAbove_mono (BonetPitassiRazModExpCRT.zeroAbove_unpack hΓt_sz
        (maxSz_mono (hsuf_sz t (by omega)) (Nat.le_trans hMb_M1 hM1_M2)) hΓt_inv)
        (Nat.le_refl _) (by omega)
    have hz_A : ZeroAbove (.and Γ (inv t)) A (K + t) (2 * U) :=
      zeroAbove_mono
        (zeroAbove_weaken_andL (Nat.le_trans hΓ (Nat.le_trans hM_Mb hMb_M1)) (hinv_sz t (by omega))
          (maxSz_mono (hL A hA_mem) (Nat.le_trans hM_Mb hMb_M1)) hU_bar (hzL A hA_mem))
        (by omega) (by omega)
    have hz_add := zeroAbove_addVecW_u (M := M2) (c₁ := 2) (c₂ := 2) hΓt_sz
      (maxSz_mono (hL A hA_mem) hM_M2)
      (maxSz_mono (hsuf_sz t (by omega)) (Nat.le_trans hMb_M1 hM1_M2))
      hU_bar hz_A hz_prev
    have hcons_eq : FVecEq (.and Γ (inv t)) (sumVecsW (suf (t + 1))) (addVecW A (sumVecsW (suf t)))
        (sumStep W t M + U) := by
      have h0 : FVecEq Γ (sumVecsW (suf (t + 1))) (addVecW A (sumVecsW (suf t))) (sumStep W t M) := by
        rw [hsuf_cons]
        have h1 := frege_sumVecsW_cons hM hΓ A (suf t) (hL A hA_mem)
          (fun X hX => hL X (hsuf_sub t X hX))
        rw [hsuf_len t (by omega)] at h1; exact h1
      have hL1 : (sumVecsW (suf (t + 1))).maxSz M1 :=
        maxSz_mono (hsuf_sz (t + 1) (by omega)) hMb_M1
      have hR1 : (addVecW A (sumVecsW (suf t))).maxSz M1 :=
        maxSz_addVecW_simple (maxSz_mono (hL A hA_mem) hM_Mb) (hsuf_sz t (by omega))
      exact fveceq_weaken_andL (Nat.le_trans hΓ (Nat.le_trans hM_Mb hMb_M1)) (hinv_sz t (by omega))
        hL1 hR1 hU_bar h0
    have hcons_symm := fveceq_symm (M := M2) hΓt_sz
      (maxSz_mono (hsuf_sz (t + 1) (by omega)) (Nat.le_trans hMb_M1 hM1_M2))
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (hL A hA_mem) hM_Mb) (hsuf_sz t (by omega))) hM1_M2)
      hcons_eq
    have hz_next_raw := zeroAbove_of_fveceq (M := M2) hΓt_sz
      (maxSz_mono (maxSz_addVecW_simple (maxSz_mono (hL A hA_mem) hM_Mb) (hsuf_sz t (by omega))) hM1_M2)
      (maxSz_mono (hsuf_sz (t + 1) (by omega)) (Nat.le_trans hMb_M1 hM1_M2))
      hcons_symm hz_add
    have hsum_t : sumStep W t M ≤ U := Nat.le_trans (sumStep_mono (by omega) (Nat.le_refl M)) hU_sum
    have hz_next : ZeroAbove (.and Γ (inv t)) (sumVecsW (suf (t + 1))) (K + (t + 1)) (15 * U) :=
      zeroAbove_mono hz_next_raw (by omega) (by
        have hle := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsum_t (Nat.le_refl U)) hU_rc2)
          (Nat.le_refl (2 * (2 + 2 + 1) * U))) hU_rc2
        exact Nat.le_trans hle (by omega))
    have hpk := BonetPitassiRazModExpCRT.zeroAbove_pack (M := M2) hΓt_sz
      (maxSz_mono (hsuf_sz (t + 1) (by omega)) (Nat.le_trans hMb_M1 hM1_M2)) hz_next
    refine hpk.mono ?_
    have hinner : (15 * U + 4 * M2 + 12) + 50 * (M2 + W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤ 20 * U := by
      have h1 : 50 * (M2 + W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤
          50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) + 50 * M2 := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have h50 : 50 * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤
            50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right 50 (by omega))
        have h50' : 50 * (W * (4 * M2 + 6)) + 50 * ((4 * M2 + 5) + 2) ≤
            50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) := by
          rw [Nat.add_assoc (W * (4 * M2 + 6)), Nat.mul_add] at h50
          exact h50
        have hsplit : ∀ a b c d : Nat, 50 * a + 50 * b + 50 * c + 50 * d = (50 * b + 50 * (c + d)) + 50 * a :=
          fun _ _ _ _ => by omega
        rw [hsplit]
        exact Nat.add_le_add_right h50' _
      have h2 : 4 * M2 + 12 + 50 * M2 ≤ U := by
        have : 4 * M2 + 12 + 50 * M2 ≤ ruleCost M2 := by dsimp only [ruleCost]; omega
        exact Nat.le_trans this hU_rc2
      have h3 : 50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤ U :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hpack_lin
      have htot := Nat.add_le_add (Nat.add_le_add_left h2 (15 * U)) h3
      have hre : ∀ u a b c d : Nat, (15 * u + a + b) + (c + 50 * d) = 15 * u + (a + b + 50 * d) + c :=
        fun _ _ _ _ _ => by omega
      have h20 : ∀ u : Nat, 15 * u + u + u ≤ 20 * u := fun _ => by omega
      exact Nat.le_trans (Nat.add_le_add_left h1 _) (by rw [hre]; exact Nat.le_trans htot (h20 U))
    exact Nat.mul_le_mul (by omega) hinner
  have hchain := fderives_chain_add_lt inv (N := L.length) (M_Γ := M1) (M := M1)
    (Nat.le_trans hΓ (Nat.le_trans hM_Mb hMb_M1)) hinv_sz hbase hstep L.length (Nat.le_refl _)
  have hsuf_full : suf L.length = L := by dsimp only [suf]; rw [Nat.sub_self]; rfl
  have hinv_full : FDerives Γ (BonetPitassiRazModExpCRT.zeroAboveForm (sumVecsW L) (K + L.length))
      ((W + 16) * (6 * U) + L.length * ((W + 16) * (20 * U) + 3610 * (M1 + 2 * M1) + 7120)) := by
    simpa [inv, hsuf_full] using hchain
  have hL_Mb : (sumVecsW L).maxSz Mb := by
    have h0 := hsuf_sz L.length (Nat.le_refl _)
    dsimp only [suf] at hsuf_full; rw [hsuf_full] at h0; exact h0
  have hunp := BonetPitassiRazModExpCRT.zeroAbove_unpack (M := M2) (Nat.le_trans hΓ hM_M2)
    (maxSz_mono hL_Mb (Nat.le_trans hMb_M1 hM1_M2)) hinv_full
  refine zeroAbove_mono hunp (Nat.le_refl _) ?_
  have hcut_U : 3610 * (M1 + 2 * M1) + 7120 ≤ U := by
    have : 3610 * (M1 + 2 * M1) + 7120 ≤ ruleCost M2 := by
      dsimp only [ruleCost]; omega
    exact Nat.le_trans this hU_rc2
  have hstep_le : (W + 16) * (20 * U) + (3610 * (M1 + 2 * M1) + 7120) ≤ 21 * (W + 16) * U := by
    have h1 : (W + 16) * (20 * U) = 20 * (W + 16) * U := by
      rw [Nat.mul_left_comm (W + 16) 20, Nat.mul_assoc]
    have h2 : U ≤ (W + 16) * U := Nat.le_mul_of_pos_left U (by omega)
    have h3 : 20 * (W + 16) * U + (W + 16) * U = 21 * (W + 16) * U := by
      rw [← Nat.add_mul (20 * (W + 16)), show 20 * (W + 16) + (W + 16) = 21 * (W + 16) by omega]
    rw [h1, ← h3]; exact Nat.add_le_add_left (Nat.le_trans hcut_U h2) _
  have hbase_le : (W + 16) * (6 * U) + U ≤ 21 * (W + 16) * U := by
    have h1 : (W + 16) * (6 * U) = 6 * (W + 16) * U := by
      rw [Nat.mul_left_comm (W + 16) 6, Nat.mul_assoc]
    have h2 : U ≤ (W + 16) * U := Nat.le_mul_of_pos_left U (by omega)
    have h3 : 6 * (W + 16) * U + (W + 16) * U ≤ 21 * (W + 16) * U := by
      have : 6 * (W + 16) + (W + 16) ≤ 21 * (W + 16) := by omega
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right U this
    rw [h1]; exact Nat.le_trans (Nat.add_le_add_left h2 _) h3
  have h21 : 21 * (W + 16) ≤ (W + 16) ^ 3 := by
    have h1 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by simpa [Nat.pow_one] using bar_16_mul_pow W 1
    have h2 : 16 * (W + 16) ^ 2 ≤ (W + 16) ^ 3 := bar_16_mul_pow W 2
    have h3 : 21 * (W + 16) ≤ 16 * (16 * (W + 16)) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans h3 (Nat.le_trans (Nat.mul_le_mul_left 16 h1) h2)
  have htot : (W + 16) * (6 * U) + L.length * ((W + 16) * (20 * U) + 3610 * (M1 + 2 * M1) + 7120) + U ≤
      (21 * (W + 16)) * (L.length + 1) * U := by
    have hL1 : L.length * ((W + 16) * (20 * U) + 3610 * (M1 + 2 * M1) + 7120) ≤
        L.length * (21 * (W + 16) * U) := Nat.mul_le_mul_left _ (by rw [Nat.add_assoc]; exact hstep_le)
    have hre : 21 * (W + 16) * (L.length + 1) * U =
        L.length * (21 * (W + 16) * U) + 21 * (W + 16) * U := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_comm (21 * (W + 16)) L.length, Nat.mul_assoc]
    have hswap : ∀ a b c : Nat, a + b + c = b + (a + c) := fun _ _ _ => by omega
    rw [hswap, hre]; exact Nat.add_le_add hL1 hbase_le
  have hpack_unp : (W + 16) * (6 * U) + L.length * ((W + 16) * (20 * U) + 3610 * (M1 + 2 * M1) + 7120) +
      (50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) +
        10 * M2 + 8 * addSz W M2 + 8 * (4 * M2 + 5) + 20) ≤
      (W + 16) * (6 * U) + L.length * ((W + 16) * (20 * U) + 3610 * (M1 + 2 * M1) + 7120) + U :=
    Nat.add_le_add_left hpack_lin _
  have hre_goal : ∀ x a b c d e : Nat, x + a + b + c + d + e = x + (a + b + c + d + e) :=
    fun _ _ _ _ _ _ => by omega
  rw [hre_goal]
  exact Nat.le_trans hpack_unp
    (Nat.le_trans htot (Nat.mul_le_mul_right U (Nat.mul_le_mul_right (L.length + 1) h21)))

/-- Linear-overhead `ZeroAbove` for `sumVecsW L` via `fderives_chain_add_lt`:
if every element `X ∈ L` has `ZeroAbove Γ X K S₀`, then `ZeroAbove Γ (sumVecsW L) (K + L.length)`
in proof size strictly linear in `L.length`. -/
theorem zeroAbove_sumVecsW {W M K S₀ : Nat} {Γ : BForm} (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    (hL : ∀ X ∈ L, X.maxSz M) (hzL : ∀ X ∈ L, ZeroAbove Γ X K S₀) :
    let Mb := sumBound W L.length M
    let U := S₀ + sumStep W L.length M + barStep W (addSz W (addSz W Mb))
    ZeroAbove Γ (sumVecsW L) (K + L.length) ((W + 16) ^ 3 * (L.length + 1) * U) :=
  zeroAbove_sumVecsW_core L hΓ hM hL hzL (le_sumBound W L.length M)
    (fun t ht => maxSz_sumVecsW_le_sumBound hM (by rw [List.length_drop]; omega)
      (fun X hX => hL X (List.mem_of_mem_drop hX)))
    (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_right _ _))
    (Nat.le_trans (Nat.le_add_right S₀ _) (Nat.le_add_right _ _))

/-- Opaque-unit core of `fmodeq_of_dvd`. -/
private def fmodeq_of_dvd_core {W M Mtop K K_d S U m q : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hdvd : q ∣ m) (hdK : m / q < 2 ^ K_d) (hmW : m < 2 ^ W)
    (hM_top : M ≤ Mtop) (hM1_top : mulSz W M ≤ Mtop)
    (hM2_top : mulSz W (mulSz W M) ≤ Mtop) (hMa1_top : addSz W (mulSz W (mulSz W M)) ≤ Mtop)
    (hU_top : barStep W Mtop ≤ U) (hSU : S ≤ U)
    (h : FModEq Γ m K M A B S) :
    FModEq Γ q (K + K_d) (mulSz W M) A B ((W + 16) ^ 8 * U) := by
  let d := m / q
  have hqd : q * d = m := Nat.mul_div_cancel' hdvd
  let M1 := mulSz W M
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hbarM : barStep W M ≤ U := Nat.le_trans (barStep_mono hM_top) hU_top
  have hrcM : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hM_top (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1))) hU_top
  have hMt1 : 1 ≤ Mtop := Nat.le_trans hM hM_top
  have hΓt : Γ.bSize ≤ Mtop := Nat.le_trans hΓ hM_top
  have hAt : A.maxSz Mtop := maxSz_mono hA hM_top
  have hBt : B.maxSz Mtop := maxSz_mono hB hM_top
  have hdt : (constVec W d).maxSz Mtop := maxSz_mono (maxSz_constVec W d) hMt1
  have hqt : (constVec W q).maxSz Mtop := maxSz_mono (maxSz_constVec W q) hMt1
  have hmt : (constVec W m).maxSz Mtop := maxSz_mono (maxSz_constVec W m) hMt1
  have hzQ1d := zeroAbove_mulVecW_u hΓ h.hQ₁ (maxSz_mono (maxSz_constVec W d) hM) hM hbarM
    (zeroAbove_mono h.hzQ₁ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono (zeroAbove_constVec hΓ d K_d hdK) (Nat.le_refl K_d) (by rw [Nat.one_mul]; exact hrcM))
  have hzQ2d := zeroAbove_mulVecW_u hΓ h.hQ₂ (maxSz_mono (maxSz_constVec W d) hM) hM hbarM
    (zeroAbove_mono h.hzQ₂ (Nat.le_refl K) (by rw [Nat.one_mul]; exact hSU))
    (zeroAbove_mono (zeroAbove_constVec hΓ d K_d hdK) (Nat.le_refl K_d) (by rw [Nat.one_mul]; exact hrcM))
  -- Prove `constVec d * constVec q = constVec m` in `1 * U`:
  have hdm : FVecEq Γ (mulVecW (constVec W d) (constVec W q)) (constVec W m) (1 * U) := by
    have h0 := @frege_mulVecW_constVec W M Γ hΓ hM d q
    rw [Nat.mul_comm d q, hqd, Nat.mod_eq_of_lt hmW] at h0
    rw [Nat.one_mul]
    exact fveceq_mono h0 (Nat.le_trans (constCost_le_barStep
      (Nat.le_trans hM1_top (le_barSz W Mtop).1)) hU_top)
  -- Helper: `(Q * d) * q = Q * m` in `(W + 16) ^ 4 * U`.
  have hswap : ∀ (Q : BVec W), Q.maxSz M →
      FVecEq Γ (mulVecW (mulVecW Q (constVec W d)) (constVec W q)) (mulVecW Q (constVec W m))
        ((W + 16) ^ 4 * U) := by
    intro Q hQ
    have hQt : Q.maxSz Mtop := maxSz_mono hQ hM_top
    have hQd : (mulVecW Q (constVec W d)).maxSz M1 :=
      maxSz_mulVecW_simple hQ (maxSz_mono (maxSz_constVec W d) hM)
    have hdq : (mulVecW (constVec W d) (constVec W q)).maxSz M1 :=
      maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W d) hM) (maxSz_mono (maxSz_constVec W q) hM)
    have hQd_q : (mulVecW (mulVecW Q (constVec W d)) (constVec W q)).maxSz Mtop :=
      maxSz_mono (maxSz_mulVecW_simple hQd (maxSz_mono (maxSz_constVec W q) (Nat.le_trans hM hM_M1))) hM2_top
    have hQ_dq : (mulVecW Q (mulVecW (constVec W d) (constVec W q))).maxSz Mtop :=
      maxSz_mono (maxSz_mulVecW_simple (maxSz_mono hQ hM_M1) hdq) hM2_top
    have hQm : (mulVecW Q (constVec W m)).maxSz Mtop :=
      maxSz_mono (maxSz_mulVecW_simple hQ (maxSz_mono (maxSz_constVec W m) hM)) hM1_top
    have s1 := fveceq_mul_assoc_top hΓt hQt hdt hqt hMt1 hU_top
    have s2 := fveceq_mul_cong_top hΓt hQt hQt (maxSz_mono hdq hM1_top) hmt hMt1 hU_top
      (fveceq_refl_top Q hΓt hQt hU_top) hdm
    have s12 := fveceq_trans_top hΓt hQd_q hQ_dq hQm hU_top s1 s2
    refine fveceq_mono s12 (Nat.mul_le_mul_right U ?_)
    have h16_3 : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 4 := bar_16_mul_pow W 3
    have h1_3 : 1 ≤ (W + 16) ^ 3 := Nat.pow_pos (by omega)
    omega
  have hQ1d := maxSz_mulVecW_simple h.hQ₁ (maxSz_mono (maxSz_constVec W d) hM)
  have hQ2d := maxSz_mulVecW_simple h.hQ₂ (maxSz_mono (maxSz_constVec W d) hM)
  have hQ1dq := maxSz_mulVecW_simple hQ1d (maxSz_mono (maxSz_constVec W q) (Nat.le_trans hM hM_M1))
  have hQ2dq := maxSz_mulVecW_simple hQ2d (maxSz_mono (maxSz_constVec W q) (Nat.le_trans hM hM_M1))
  have hQ1m := maxSz_mulVecW_simple h.hQ₁ (maxSz_mono (maxSz_constVec W m) hM)
  have hQ2m := maxSz_mulVecW_simple h.hQ₂ (maxSz_mono (maxSz_constVec W m) hM)
  have h1 := fveceq_add_cong_top hΓt hAt hAt (maxSz_mono hQ1dq hM2_top) (maxSz_mono hQ1m hM1_top) hU_top
    (fveceq_refl_top A hΓt hAt hU_top) (hswap h.Q₁ h.hQ₁)
  have h2 := fveceq_add_cong_top hΓt hBt hBt (maxSz_mono hQ2m hM1_top) (maxSz_mono hQ2dq hM2_top) hU_top
    (fveceq_refl_top B hΓt hBt hU_top)
    (fveceq_symm_top hΓt (maxSz_mono hQ2dq hM2_top) (maxSz_mono hQ2m hM1_top) hU_top (hswap h.Q₂ h.hQ₂))
  have hL_dq : (addVecW A (mulVecW (mulVecW h.Q₁ (constVec W d)) (constVec W q))).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA (Nat.le_trans hM_M1 (le_mulSz W M1).1)) hQ1dq) hMa1_top
  have hL_m : (addVecW A (mulVecW h.Q₁ (constVec W m))).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA hM_M1) hQ1m)
      (Nat.le_trans (addSz_mono (le_mulSz W M1).1) hMa1_top)
  have hR_m : (addVecW B (mulVecW h.Q₂ (constVec W m))).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hB hM_M1) hQ2m)
      (Nat.le_trans (addSz_mono (le_mulSz W M1).1) hMa1_top)
  have hR_dq : (addVecW B (mulVecW (mulVecW h.Q₂ (constVec W d)) (constVec W q))).maxSz Mtop :=
    maxSz_mono (maxSz_addVecW_simple (maxSz_mono hB (Nat.le_trans hM_M1 (le_mulSz W M1).1)) hQ2dq) hMa1_top
  have h12 := fveceq_trans_top hΓt hL_dq hL_m hR_m hU_top h1
    (fveceq_mono h.heq (by rw [Nat.one_mul]; exact hSU))
  have h123 := fveceq_trans_top hΓt hL_dq hR_m hR_dq hU_top h12 h2
  have hz_le : (W + 16) ^ 4 * (1 + 1) + 1 ≤ (W + 16) ^ 8 := by
    have h16_4 : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 8 :=
      Nat.le_trans (bar_16_mul_pow W 4) (bar_pow_le (by omega))
    have h1_4 : 1 ≤ (W + 16) ^ 4 := Nat.pow_pos (by omega)
    omega
  refine ⟨mulVecW h.Q₁ (constVec W d), mulVecW h.Q₂ (constVec W d), hQ1d, hQ2d,
    zeroAbove_mono hzQ1d (Nat.le_refl _) (Nat.mul_le_mul_right U hz_le),
    zeroAbove_mono hzQ2d (Nat.le_refl _) (Nat.mul_le_mul_right U hz_le),
    fveceq_mono h123 (Nat.mul_le_mul_right U ?_)⟩
  let p := W + 16
  have hp5 : p * p ^ 4 = p ^ 5 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ p 4, Nat.mul_comm]
  have h16_5 : 16 * p ^ 5 ≤ p ^ 8 := Nat.le_trans (bar_16_mul_pow W 5) (bar_pow_le (by omega))
  have h1_5 : p ≤ p ^ 5 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 5 by omega)
  have h16 : 16 ≤ p := by dsimp only [p]; omega
  have hm : p * (1 + p ^ 4) = p + p ^ 5 := by rw [Nat.mul_add, Nat.mul_one, hp5]
  have hm2 : p * (1 + (p ^ 4 + 1)) = 2 * p + p ^ 5 := by
    rw [show (1 : Nat) + (p ^ 4 + 1) = p ^ 4 + 2 by omega, Nat.mul_add, hp5, Nat.mul_comm p 2, Nat.add_comm]
  dsimp only [p] at hm hm2 h16_5 h1_5 h16 ⊢
  omega

/-- Divisibility lifting for `FModEq`: if `q ∣ m` (`m = q * d` with `d < 2 ^ K_d`, `m < 2 ^ W`),
then `A ≡ B (mod m)` implies `A ≡ B (mod q)`. -/
def fmodeq_of_dvd {W M K K_d S m q : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hdvd : q ∣ m) (hdK : m / q < 2 ^ K_d) (hmW : m < 2 ^ W)
    (h : FModEq Γ m K M A B S) :
    FModEq Γ q (K + K_d) (mulSz W M) A B
      ((W + 16) ^ 8 * (S + barStep W (barSz W M))) :=
  fmodeq_of_dvd_core hΓ hA hB hM hdvd hdK hmW (le_barSz W M).1
    (by
      dsimp only [barSz]
      exact Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1))
        (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
    (by
      dsimp only [barSz]
      exact Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))
        (le_mulSz W _).1)
    (by
      dsimp only [barSz]
      exact Nat.le_trans (addSz_le_mulSz W _)
        (mulSz_mono (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))))
    (Nat.le_add_left _ S) (Nat.le_add_right S _) h

/-- Constant modular congruence: if `a % m = b % m` and `a + b < 2 ^ W`, `a, b < 2 ^ K`, `1 ≤ m`,
then `FModEq Γ m K 1 (constVec W a) (constVec W b)`. -/
def fmodeq_const_eq {W M K m a b : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M)
    (haK : a < 2 ^ K) (hbK : b < 2 ^ K) (habW : a + b < 2 ^ W)
    (hmod : a % m = b % m) :
    FModEq Γ m K 1 (constVec W a) (constVec W b) ((W + 16) ^ 3 * barStep W M) := by
  let q1 := b / m
  let q2 := a / m
  let U := barStep W M
  have hq1_le : q1 * m ≤ b := by
    dsimp only [q1]; have := Nat.div_add_mod b m; rw [Nat.mul_comm] at this; omega
  have hq2_le : q2 * m ≤ a := by
    dsimp only [q2]; have := Nat.div_add_mod a m; rw [Nat.mul_comm] at this; omega
  have hq1K : q1 < 2 ^ K := Nat.lt_of_le_of_lt (Nat.div_le_self b m) hbK
  have hq2K : q2 < 2 ^ K := Nat.lt_of_le_of_lt (Nat.div_le_self a m) haK
  have heq_nat : a + q1 * m = b + q2 * m := by
    have h1 := Nat.div_add_mod a m
    have h2 := Nat.div_add_mod b m
    rw [Nat.mul_comm m (a / m)] at h1
    rw [Nat.mul_comm m (b / m)] at h2
    dsimp only [q1, q2]; omega
  have htotW : a + q1 * m < 2 ^ W := by omega
  have hU_rc : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) (Nat.le_refl U)
  have hM1 : M ≤ mulSz W M := (le_mulSz W M).1
  have hM1_bar : mulSz W M ≤ barSz W M := by
    dsimp only [barSz]
    exact Nat.le_trans (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1))
      (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hMa1_bar : addSz W (mulSz W M) ≤ barSz W M :=
    Nat.le_trans (addSz_le_mulSz W (mulSz W M)) (by
      dsimp only [barSz]
      exact Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M).1 (le_addSz W _).1)))
        (le_mulSz W _).1)
  have hcm1 : FVecEq Γ (mulVecW (constVec W q1) (constVec W m)) (constVec W (q1 * m)) (1 * U) := by
    have h0 := @frege_mulVecW_constVec W M Γ hΓ hM q1 m
    rw [Nat.mod_eq_of_lt (by omega : q1 * m < 2 ^ W)] at h0
    rw [Nat.one_mul]
    exact fveceq_mono h0 (constCost_le_barStep hM1_bar)
  have hcm2 : FVecEq Γ (mulVecW (constVec W q2) (constVec W m)) (constVec W (q2 * m)) (1 * U) := by
    have h0 := @frege_mulVecW_constVec W M Γ hΓ hM q2 m
    rw [Nat.mod_eq_of_lt (by omega : q2 * m < 2 ^ W)] at h0
    rw [Nat.one_mul]
    exact fveceq_mono h0 (constCost_le_barStep hM1_bar)
  have hca1 : FVecEq Γ (addVecW (constVec W a) (constVec W (q1 * m))) (constVec W (a + q1 * m)) (1 * U) := by
    have h0 := @frege_addVecW_constVec W M Γ hΓ hM a (q1 * m)
    rw [Nat.mod_eq_of_lt htotW] at h0
    rw [Nat.one_mul]
    exact fveceq_mono h0 (constCost_le_barStep (Nat.le_trans (addSz_le_mulSz W M) hM1_bar))
  have hca2 : FVecEq Γ (addVecW (constVec W b) (constVec W (q2 * m))) (constVec W (a + q1 * m)) (1 * U) := by
    have h0 := @frege_addVecW_constVec W M Γ hΓ hM b (q2 * m)
    rw [← heq_nat, Nat.mod_eq_of_lt htotW] at h0
    rw [Nat.one_mul]
    exact fveceq_mono h0 (constCost_le_barStep (Nat.le_trans (addSz_le_mulSz W M) hM1_bar))
  -- Combine directly at ceiling `M` via `frege_addVecW_cong_step` and `fveceq_trans`:
  have h_add_cong : ∀ {X Y Z : BVec W}, X.maxSz M → Y.maxSz (mulSz W M) → Z.maxSz (mulSz W M) →
      FVecEq Γ Y Z U → FVecEq Γ (addVecW X Y) (addVecW X Z) ((W + 16) * (2 * U)) := by
    intro X Y Z hX hY hZ hYZ
    have h0 := frege_addVecW_cong_step (M := mulSz W M) (Nat.le_trans hΓ hM1)
      (maxSz_mono hX hM1) (maxSz_mono hX hM1) hY hZ
      (fveceq_refl Γ X (Nat.le_trans hΓ hM1) (maxSz_mono hX hM1)) hYZ
    refine fveceq_mono h0 ?_
    have hrc1 : ruleCost (mulSz W M) ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hM1_bar (le_addSz W _).1)) (Nat.le_refl U)
    have hvs1 : vecStep W (mulSz W M) ≤ U :=
      Nat.le_trans (vecStep_le_barStep (Nat.le_trans hM1_bar (le_addSz W _).1)) (Nat.le_refl U)
    have h1 : (W + 12) * (ruleCost (mulSz W M) + U) + vecStep W (mulSz W M) ≤
        (W + 12) * (2 * U) + 2 * U := by
      have : ruleCost (mulSz W M) + U ≤ 2 * U := by omega
      exact Nat.add_le_add (Nat.mul_le_mul_left _ this) (by omega)
    have h2 : (W + 12) * (2 * U) + 2 * U ≤ (W + 16) * (2 * U) := by
      have : (W + 12 + 1) * (2 * U) ≤ (W + 16) * (2 * U) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    exact Nat.le_trans h1 h2
  have sL1 := h_add_cong (maxSz_mono (maxSz_constVec W a) hM)
    (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W q1) hM) (maxSz_mono (maxSz_constVec W m) hM))
    (maxSz_mono (maxSz_constVec W (q1 * m)) (Nat.le_trans hM hM1)) (by rw [Nat.one_mul] at hcm1; exact hcm1)
  have sR1 := h_add_cong (maxSz_mono (maxSz_constVec W b) hM)
    (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W q2) hM) (maxSz_mono (maxSz_constVec W m) hM))
    (maxSz_mono (maxSz_constVec W (q2 * m)) (Nat.le_trans hM hM1)) (by rw [Nat.one_mul] at hcm2; exact hcm2)
  have hΓa : Γ.bSize ≤ addSz W (mulSz W M) :=
    Nat.le_trans hΓ (Nat.le_trans hM1 (le_addSz W _).1)
  have hrcA : ruleCost (addSz W (mulSz W M)) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hMa1_bar (le_addSz W _).1)) (Nat.le_refl U)
  have hLA_sz : (addVecW (constVec W a) (mulVecW (constVec W q1) (constVec W m))).maxSz
      (addSz W (mulSz W M)) :=
    maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W a) (Nat.le_trans hM hM1))
      (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W q1) hM) (maxSz_mono (maxSz_constVec W m) hM))
  have hLB_sz : (addVecW (constVec W a) (constVec W (q1 * m))).maxSz (addSz W (mulSz W M)) :=
    maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W a) (Nat.le_trans hM hM1))
      (maxSz_mono (maxSz_constVec W (q1 * m)) (Nat.le_trans hM hM1))
  have hRA_sz : (addVecW (constVec W b) (mulVecW (constVec W q2) (constVec W m))).maxSz
      (addSz W (mulSz W M)) :=
    maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W b) (Nat.le_trans hM hM1))
      (maxSz_mulVecW_simple (maxSz_mono (maxSz_constVec W q2) hM) (maxSz_mono (maxSz_constVec W m) hM))
  have hRB_sz : (addVecW (constVec W b) (constVec W (q2 * m))).maxSz (addSz W (mulSz W M)) :=
    maxSz_addVecW_simple (maxSz_mono (maxSz_constVec W b) (Nat.le_trans hM hM1))
      (maxSz_mono (maxSz_constVec W (q2 * m)) (Nat.le_trans hM hM1))
  have hC_sz : (constVec W (a + q1 * m)).maxSz (addSz W (mulSz W M)) :=
    maxSz_mono (maxSz_constVec W _) (Nat.le_trans hM (Nat.le_trans hM1 (le_addSz W _).1))
  have sL := fveceq_trans hΓa hLA_sz hLB_sz hC_sz sL1 (by rw [Nat.one_mul] at hca1; exact hca1)
  have sR := fveceq_trans hΓa hRA_sz hRB_sz hC_sz sR1 (by rw [Nat.one_mul] at hca2; exact hca2)
  have sAll := fveceq_trans hΓa hLA_sz hC_sz hRA_sz sL (fveceq_symm hΓa hRA_sz hC_sz sR)
  have h1_p3 : 1 ≤ (W + 16) ^ 3 := Nat.pow_pos (by omega)
  refine ⟨constVec W q1, constVec W q2, maxSz_constVec W q1, maxSz_constVec W q2,
    zeroAbove_mono (zeroAbove_constVec hΓ q1 K hq1K) (Nat.le_refl K)
      (Nat.le_trans hU_rc (Nat.le_mul_of_pos_left U h1_p3)),
    zeroAbove_mono (zeroAbove_constVec hΓ q2 K hq2K) (Nat.le_refl K)
      (Nat.le_trans hU_rc (Nat.le_mul_of_pos_left U h1_p3)),
    fveceq_mono sAll ?_⟩
  have h10 : 10 * (W + 16) ≤ (W + 16) ^ 3 := by
    have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 2 := by simpa [Nat.pow_one] using bar_16_mul_pow W 1
    exact Nat.le_trans (by omega) (Nat.le_trans h16_1 (bar_pow_le (by omega)))
  have hsum : (W + 16) * (2 * U) + U + ruleCost (addSz W (mulSz W M)) +
      ((W + 16) * (2 * U) + U + ruleCost (addSz W (mulSz W M)) + ruleCost (addSz W (mulSz W M))) +
      ruleCost (addSz W (mulSz W M)) ≤ 10 * (W + 16) * U := by
    have h1 : (W + 16) * (2 * U) = 2 * (W + 16) * U := by
      rw [Nat.mul_left_comm (W + 16) 2, Nat.mul_assoc]
    have h2 : U ≤ (W + 16) * U := Nat.le_mul_of_pos_left U (by omega)
    have hrcW : ruleCost (addSz W (mulSz W M)) ≤ (W + 16) * U := Nat.le_trans hrcA h2
    rw [h1]
    have hA : 2 * (W + 16) * U + U + ruleCost (addSz W (mulSz W M)) ≤
        2 * (W + 16) * U + (W + 16) * U + (W + 16) * U :=
      Nat.add_le_add (Nat.add_le_add_left h2 _) hrcW
    have hB : 2 * (W + 16) * U + U + ruleCost (addSz W (mulSz W M)) + ruleCost (addSz W (mulSz W M)) ≤
        2 * (W + 16) * U + (W + 16) * U + (W + 16) * U + (W + 16) * U :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h2 _) hrcW) hrcW
    have hle := Nat.add_le_add (Nat.add_le_add hA hB) hrcW
    have h10eq : ∀ a b : Nat,
        (2 * a * b + a * b + a * b) + (2 * a * b + a * b + a * b + a * b) + a * b = 10 * a * b := by
      intro a b; rw [Nat.mul_assoc 2, Nat.mul_assoc 10]; generalize a * b = x; omega
    exact Nat.le_trans hle (Nat.le_of_eq (h10eq (W + 16) U))
  exact Nat.le_trans hsum (Nat.mul_le_mul_right U h10)

/-- Packed fixed-size `BForm` representing `A ≡ B (mod m)` for `K`-bit vectors `A, B`
via canonical `remConst` equality: `vecEqForm (remConst W K m A) (remConst W K m B)`. -/
def modEqForm (W K m : Nat) (A B : BVec W) : BForm :=
  vecEqForm (remConst W K m A) (remConst W K m B)

/-- Formula size bound for `modEqForm W K m A B`. -/
theorem bSize_modEqForm_le {W M : Nat} {A B : BVec W} (hA : A.maxSz M) (hB : B.maxSz M)
    (hM : 1 ≤ M) (K m : Nat) :
    (modEqForm W K m A B).bSize ≤ addSz W (addSz W (mulSz W (mulSz W M))) :=
  bSize_vecEqForm_le (maxSz_remConst hA hM K m) (maxSz_remConst hB hM K m)

/-- Extract canonical remainder equality `FVecEq Γ (remConst W K m A) (remConst W K m B)`
from `FModEq Γ m K' M' A B S` whenever `A, B` satisfy `ZeroAbove ... K`. -/
theorem fmodeq_remConst_eq {W M M' K K' S₀ S m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hMM' : mulSz W M ≤ M') (hm : 1 ≤ m) (hmK : m < 2 ^ K)
    (hKK' : K + 1 ≤ K') (hKW : 4 * K + 8 ≤ W) (hK'W : 2 * K' + 8 ≤ W)
    (hzA : ZeroAbove Γ A K S₀) (hzB : ZeroAbove Γ B K S₀)
    (hEq : FModEq Γ m K' M' A B S) :
    FVecEq Γ (remConst W K m A) (remConst W K m B)
      ((W + 16) ^ 77 * (S + divConstUnit W M' S₀)) := by
  let U0 := divConstUnit W M S₀
  let U := S + divConstUnit W M' S₀
  have hM_M1 : M ≤ mulSz W M := (le_mulSz W M).1
  have hM_M' : M ≤ M' := Nat.le_trans hM_M1 hMM'
  have hM'1 : 1 ≤ M' := Nat.le_trans hM hM_M'
  have hU0_U : U0 ≤ U :=
    Nat.le_trans (Nat.add_le_add_left (barStep_mono (barSz_mono (mulSz_mono (mulSz_mono hM_M')))) S₀)
      (Nat.le_add_left _ S)
  have hSU : S ≤ U := Nat.le_add_right S _
  have hspA := frege_divConst_spec hΓ hA hM hm hmK hKW hzA
  have hspB := frege_divConst_spec hΓ hB hM hm hmK hKW hzB
  have hmA := fmodeq_of_remConst hΓ hA hM hm hmK hKW hzA
  have hmB := fmodeq_of_remConst hΓ hB hM hm hmK hKW hzB
  let M2 := addSz W (mulSz W M')
  let M3 := addSz W M2
  have hM'_M2 : M' ≤ M2 := Nat.le_trans (le_mulSz W M').1 (le_addSz W _).1
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM'1 hM'_M2
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have hM3_1 : 1 ≤ M3 := (le_addSz W M2).2
  have hRA_sz : (remConst W K m A).maxSz M2 :=
    maxSz_mono (maxSz_remConst hA hM K m) (addSz_mono (mulSz_mono hMM'))
  have hRB_sz : (remConst W K m B).maxSz M2 :=
    maxSz_mono (maxSz_remConst hB hM K m) (addSz_mono (mulSz_mono hMM'))
  have hA2 : A.maxSz M2 := maxSz_mono hA (Nat.le_trans hM_M' hM'_M2)
  have hB2 : B.maxSz M2 := maxSz_mono hB (Nat.le_trans hM_M' hM'_M2)
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans hM_M' hM'_M2)
  have hM2_bar : mulSz W (addSz W M2) ≤ barSz W (mulSz W (mulSz W M')) := by
    dsimp only [M2, barSz]
    exact Nat.le_trans (mulSz_mono (addSz_mono (addSz_mono (le_mulSz W _).1)))
      (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hbar2 : barStep W (mulSz W (addSz W M2)) ≤ U :=
    Nat.le_trans (barStep_mono hM2_bar) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hrc2 : ruleCost (addSz W (mulSz W M2)) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (addSz_mono (Nat.le_trans
      (mulSz_mono (le_addSz W M2).1) (Nat.le_trans hM2_bar (le_barSz W _).1))))
      (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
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
      (addSz_mono (mulSz_mono (Nat.le_trans (le_addSz W M3).1
        (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))) (addSz_mono hM3_bar)))
      (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hvsM3 : vecStep W (mulSz W M3) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans
      (mulSz_mono (Nat.le_trans (le_addSz W M3).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
      (Nat.le_trans hM3_bar (le_addSz W _).1)))
      (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  -- Chain `R_A ≡ A ≡ B ≡ R_B (mod m)` and apply `fmodeq_unique_lt`:
  have h1 := fmodeq_symm hΓ2 hA2 hRA_sz hM2_1 (Nat.le_refl M2)
    (fmodeq_mono hmA hKK' (Nat.le_trans hMM' hM'_M2) (Nat.mul_le_mul_left _ hU0_U))
  have h1m := fmodeq_mono h1 (Nat.le_refl K') (Nat.le_refl M2) (by
    have h1_38 : 1 ≤ (W + 16) ^ 38 := Nat.pow_pos (by omega)
    have hU_38 : U ≤ (W + 16) ^ 38 * U := Nat.le_mul_of_pos_left U h1_38
    have h39 : 16 * (W + 16) ^ 38 ≤ (W + 16) ^ 39 := bar_16_mul_pow W 38
    have h2 : 2 * (W + 16) ^ 38 * U ≤ (W + 16) ^ 39 * U := Nat.mul_le_mul_right U (by omega)
    have hsum : (W + 16) ^ 38 * U + ruleCost (addSz W (mulSz W M2)) ≤ 2 * (W + 16) ^ 38 * U := by
      rw [Nat.two_mul, Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_trans hrc2 hU_38) _
    exact Nat.le_trans hsum h2)
  have hEqm : FModEq Γ m K' M2 A B ((W + 16) ^ 39 * U) :=
    fmodeq_mono hEq (Nat.le_refl K') hM'_M2
      (Nat.le_trans hSU (Nat.le_mul_of_pos_left U (Nat.pow_pos (n := 39) (show 0 < W + 16 by omega))))
  have hRAB := fmodeq_trans hΓ2 hRA_sz hA2 hB2 hM2_1 h1m hEqm
  have hmBm := fmodeq_mono hmB (by omega : K + 1 ≤ K' + 1) (Nat.le_trans hMM' (Nat.le_trans hM'_M2 hM2_M3))
    (by
      have h1 : (W + 16) ^ 38 * U0 ≤ (W + 16) ^ 38 * U := Nat.mul_le_mul_left _ hU0_U
      have h2 : (W + 16) ^ 38 ≤ (W + 16) ^ 39 := bar_pow_le (by omega)
      have h3 : (W + 16) ^ 39 * U ≤ (W + 16) ^ 8 * ((W + 16) ^ 39 * U + barStep W (mulSz W M3)) := by
        have : (W + 16) ^ 39 * U ≤ (W + 16) ^ 39 * U + barStep W (mulSz W M3) := Nat.le_add_right _ _
        exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
      exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_right U h2) h3))
  have hRARB := fmodeq_trans (M := M3) (Nat.le_trans hΓ2 hM2_M3)
    (maxSz_mono hRA_sz hM2_M3) (maxSz_mono hB2 hM2_M3) (maxSz_mono hRB_sz hM2_M3) hM3_1
    (fmodeq_mono hRAB (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)) hmBm
  have hRARBm : FModEq Γ m (K' + 2) (addSz W M3) (remConst W K m A) (remConst W K m B)
      ((W + 16) ^ 58 * U) := by
    refine fmodeq_mono hRARB (Nat.le_refl _) (Nat.le_refl _) ?_
    have hbar3 : barStep W (mulSz W (addSz W M3)) ≤ U := by
      have h1 : mulSz W (addSz W M3) ≤ barSz W (mulSz W (mulSz W M')) := by
        have hM3_in : M3 ≤ addSz W (addSz W (mulSz W (mulSz W M'))) :=
          addSz_mono (addSz_mono (le_mulSz W _).1)
        dsimp only [barSz]
        exact Nat.le_trans (mulSz_mono (addSz_mono hM3_in)) (by
          have ha3 := addSz3_le_mulSz W (mulSz W (mulSz W M'))
          exact Nat.le_trans (mulSz_mono ha3)
            (Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
              (le_mulSz W _).1))
      exact Nat.le_trans (barStep_mono h1) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
    let p := W + 16
    have h1_39 : 1 ≤ p ^ 39 := Nat.pow_pos (by omega)
    have hU_39 : U ≤ p ^ 39 * U := Nat.le_mul_of_pos_left U h1_39
    have hinner1 : p ^ 39 * U + barStep W (mulSz W (addSz W M2)) ≤ 2 * p ^ 39 * U := by
      have : 2 * p ^ 39 * U = p ^ 39 * U + p ^ 39 * U := by rw [Nat.two_mul, Nat.add_mul]
      omega
    have h8_39 : p ^ 8 * (2 * p ^ 39 * U) ≤ p ^ 48 * U := by
      have hre : p ^ 8 * (2 * p ^ 39 * U) = 2 * p ^ 47 * U := by
        rw [← Nat.mul_assoc (p ^ 8), Nat.mul_left_comm (p ^ 8) 2, ← Nat.pow_add]
      rw [hre]
      have h16_47 : 16 * p ^ 47 ≤ p ^ 48 := bar_16_mul_pow W 47
      exact Nat.mul_le_mul_right U (by omega)
    have hU_48 : U ≤ p ^ 48 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have hinner2 : p ^ 8 * (p ^ 39 * U + barStep W (mulSz W (addSz W M2))) +
        barStep W (mulSz W (addSz W M3)) ≤ 2 * p ^ 48 * U := by
      have hstep1 : p ^ 8 * (p ^ 39 * U + barStep W (mulSz W (addSz W M2))) ≤ p ^ 48 * U :=
        Nat.le_trans (Nat.mul_le_mul_left _ hinner1) h8_39
      have : 2 * p ^ 48 * U = p ^ 48 * U + p ^ 48 * U := by rw [Nat.two_mul, Nat.add_mul]
      omega
    have h8_48 : p ^ 8 * (2 * p ^ 48 * U) ≤ p ^ 58 * U := by
      have hre : p ^ 8 * (2 * p ^ 48 * U) = 2 * p ^ 56 * U := by
        rw [← Nat.mul_assoc (p ^ 8), Nat.mul_left_comm (p ^ 8) 2, ← Nat.pow_add]
      rw [hre]
      have h16_56 : 16 * p ^ 56 ≤ p ^ 58 := Nat.le_trans (bar_16_mul_pow W 56) (bar_pow_le (by omega))
      exact Nat.mul_le_mul_right U (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ hinner2) h8_48
  let M4 := addSz W M3
  have hM3_M4 : M3 ≤ M4 := (le_addSz W M3).1
  have huniq := fmodeq_unique_lt (M := M4) (Nat.le_trans hΓ2 (Nat.le_trans hM2_M3 hM3_M4))
    (maxSz_mono hRA_sz (Nat.le_trans hM2_M3 hM3_M4))
    (maxSz_mono hRB_sz (Nat.le_trans hM2_M3 hM3_M4)) (Nat.le_trans hM3_1 hM3_M4)
    (Nat.lt_of_lt_of_le hmK (two_pow_le_two_pow (by omega : K ≤ K' + 2))) (by omega)
    (hspA.2.2.1.mono (Nat.mul_le_mul_left _ hU0_U))
    (hspB.2.2.1.mono (Nat.mul_le_mul_left _ hU0_U)) hRARBm
  -- Bound `fmodeq_unique_lt` cost by `(W + 16) ^ 77 * U`, then pack via `fveceq_pack`!
  have hM4_bar : mulSz W (addSz W (addSz W (addSz W M4))) ≤ barSz W (barSz W (mulSz W (mulSz W M'))) := by
    have hM4_in : M4 ≤ addSz W (addSz W (addSz W (mulSz W (mulSz W M')))) :=
      addSz_mono (addSz_mono (addSz_mono (le_mulSz W _).1))
    have hM4_m : M4 ≤ mulSz W (mulSz W (mulSz W M')) :=
      Nat.le_trans hM4_in (addSz3_le_mulSz W _)
    have hM4_b : M4 ≤ barSz W (mulSz W (mulSz W M')) := by
      dsimp only [barSz]
      exact Nat.le_trans hM4_m
        (mulSz_mono (mulSz_mono (mulSz_mono
          (Nat.le_trans (le_mulSz W M').1 (Nat.le_trans (le_mulSz W _).1
            (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))))))
    dsimp only [barSz]
    exact Nat.le_trans (mulSz_mono (addSz3_le_mulSz W M4))
      (Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans hM4_b
        (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))) (le_mulSz W _).1)
  have hring4 : ringStep W (mulSz W (addSz W (addSz W (addSz W M4)))) ≤ U :=
    Nat.le_trans (ringStep_le_barStep hM4_bar) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hrc4 : ruleCost M4 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (Nat.le_trans (le_addSz W M4).1
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1 hM4_bar))))
      (le_addSz W _).1)) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hrcAM4 : ruleCost (addSz W (mulSz W M4)) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mono (mulSz_mono
      (Nat.le_trans (le_addSz W M4).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))))
      (addSz_mono hM4_bar))) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hvsM4 : vecStep W (mulSz W M4) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_mono
      (Nat.le_trans (le_addSz W M4).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
      (Nat.le_trans hM4_bar (le_addSz W _).1))) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  exact fveceq_mono huniq (by
    let p := W + 16
    have h1_58 : 1 ≤ p ^ 58 := Nat.pow_pos (by omega)
    have hU_58 : U ≤ p ^ 58 * U := Nat.le_mul_of_pos_left U h1_58
    have h36_58 : p ^ 36 * U ≤ p ^ 58 * U := Nat.mul_le_mul_right U (bar_pow_le (by omega))
    have hinner : ((p ^ 58 * U + ruleCost M4) + p ^ 36 * U +
        (p ^ 58 * U + 2 * vecStep W (mulSz W M4) + 2 * ruleCost (addSz W (mulSz W M4))) +
        ringStep W (mulSz W (addSz W (addSz W (addSz W M4))))) ≤ 10 * p ^ 58 * U := by
      have h10 : ∀ x : Nat, (x + x) + x + (x + 2 * x + 2 * x) + x = 9 * x := fun _ => by omega
      have hle := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_left (Nat.le_trans hrc4 hU_58) (p ^ 58 * U)) h36_58)
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_trans hvsM4 hU_58)) (p ^ 58 * U))
          (Nat.mul_le_mul_left 2 (Nat.le_trans hrcAM4 hU_58)))) (Nat.le_trans hring4 hU_58)
      rw [h10] at hle
      exact Nat.le_trans hle (by rw [Nat.mul_assoc 10]; exact Nat.mul_le_mul_right _ (by omega))
    exact Nat.le_trans (Nat.mul_le_mul_left (p ^ 6) (Nat.mul_le_mul_left (100 * p ^ 9) hinner))
      (mul_p6_100p9_10 W 58 U))

/-- Pack `FModEq Γ m K' M' A B S` into `FDerives Γ (modEqForm W K m A B)` whenever `A, B`
satisfy `ZeroAbove ... K`. -/
theorem fmodeq_pack_rem {W M M' K K' S₀ S m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hMM' : mulSz W M ≤ M') (hm : 1 ≤ m) (hmK : m < 2 ^ K)
    (hKK' : K + 1 ≤ K') (hKW : 4 * K + 8 ≤ W) (hK'W : 2 * K' + 8 ≤ W)
    (hzA : ZeroAbove Γ A K S₀) (hzB : ZeroAbove Γ B K S₀)
    (hEq : FModEq Γ m K' M' A B S) :
    FDerives Γ (modEqForm W K m A B) ((W + 16) ^ 82 * (S + divConstUnit W M' S₀)) := by
  let U := S + divConstUnit W M' S₀
  have hM_M' : M ≤ M' := Nat.le_trans (le_mulSz W M).1 hMM'
  let M2 := addSz W (mulSz W M')
  have hM'_M2 : M' ≤ M2 := Nat.le_trans (le_mulSz W M').1 (le_addSz W _).1
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ (Nat.le_trans hM_M' hM'_M2)
  have hRA_sz : (remConst W K m A).maxSz M2 :=
    maxSz_mono (maxSz_remConst hA hM K m) (addSz_mono (mulSz_mono hMM'))
  have hRB_sz : (remConst W K m B).maxSz M2 :=
    maxSz_mono (maxSz_remConst hB hM K m) (addSz_mono (mulSz_mono hMM'))
  have hRA_eq_RB := fmodeq_remConst_eq hΓ hA hB hM hMM' hm hmK hKK' hKW hK'W hzA hzB hEq
  have hrc2 : ruleCost M2 ≤ U := by
    have hM2_b : M2 ≤ addSz W (barSz W (barSz W (mulSz W (mulSz W M')))) :=
      addSz_mono (Nat.le_trans (mulSz_mono (le_mulSz W M').1)
        (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1))
    exact Nat.le_trans (ruleCost_le_barStep hM2_b) (Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_add_left _ S))
  have hpk := fveceq_pack (M := M2) hΓ2 hRA_sz hRB_sz hRA_eq_RB
  have hfold : ∀ V : Nat, ruleCost M2 ≤ V →
      (W + 1) * ((W + 16) ^ 77 * V + 50 * (M2 + W * (4 * M2 + 6) + (4 * M2 + 5) + 2)) ≤
        (W + 16) ^ 82 * V := fun V hrc => by
    have hlin : 50 * (M2 + W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤ (W + 16) * V := by
      have hW1 : M2 + W * (4 * M2 + 6) + (4 * M2 + 5) + 2 ≤ (W + 2) * (5 * M2 + 13) := by
        rw [Nat.add_mul W 2, Nat.two_mul]
        have : W * (4 * M2 + 6) ≤ W * (5 * M2 + 13) := Nat.mul_le_mul_left W (by omega)
        omega
      have h50 : 50 * (5 * M2 + 13) ≤ V := Nat.le_trans (by dsimp only [ruleCost]; omega) hrc
      calc 50 * (M2 + W * (4 * M2 + 6) + (4 * M2 + 5) + 2)
          ≤ 50 * ((W + 2) * (5 * M2 + 13)) := Nat.mul_le_mul_left 50 hW1
        _ = (W + 2) * (50 * (5 * M2 + 13)) := by rw [Nat.mul_left_comm]
        _ ≤ (W + 16) * V := Nat.mul_le_mul (by omega) h50
    have h77_80 : (W + 16) ^ 77 * V + (W + 16) * V ≤ 2 * (W + 16) ^ 77 * V := by
      have h1 : (W + 16) ≤ (W + 16) ^ 77 := by
        simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 77 by omega)
      have h2 := Nat.mul_le_mul_right V h1
      have h3 : 2 * (W + 16) ^ 77 * V = (W + 16) ^ 77 * V + (W + 16) ^ 77 * V := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    have hstep : (W + 1) * (2 * (W + 16) ^ 77 * V) ≤ (W + 16) ^ 82 * V := by
      have hre : (W + 16) * (2 * (W + 16) ^ 77 * V) = 2 * (W + 16) ^ 78 * V := by
        rw [← Nat.mul_assoc (W + 16), Nat.mul_left_comm (W + 16) 2, Nat.mul_comm (W + 16), ← Nat.pow_succ]
      have h16_78 : 16 * (W + 16) ^ 78 ≤ (W + 16) ^ 82 :=
        Nat.le_trans (bar_16_mul_pow W 78) (bar_pow_le (by omega))
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : W + 1 ≤ W + 16))
        (by rw [hre]; exact Nat.mul_le_mul_right V (by omega))
    exact Nat.le_trans (Nat.mul_le_mul_left (W + 1) (Nat.le_trans (Nat.add_le_add_left hlin _) h77_80)) hstep
  exact hpk.mono (hfold U hrc2)

/-- Opaque-unit algebraic combiner for `fmodeq_unpack_rem`: from `Q_A * m + R_A = A`,
`Q_B * m + R_B = B`, and `R_A = R_B`, derives `A + Q_B * m = B + Q_A * m`. -/
private theorem fmodeq_unpack_combine {W Mtop U m : Nat} {Γ : BForm} {A B QA QB RA RB : BVec W}
    (hΓt : Γ.bSize ≤ Mtop) (hAt : A.maxSz Mtop) (hBt : B.maxSz Mtop)
    (hRAt : RA.maxSz Mtop) (hRBt : RB.maxSz Mtop)
    (hQAm_t : (mulVecW QA (constVec W m)).maxSz Mtop)
    (hQBm_t : (mulVecW QB (constVec W m)).maxSz Mtop)
    (hQAm_RA_t : (addVecW (mulVecW QA (constVec W m)) RA).maxSz Mtop)
    (hQBm_RB_t : (addVecW (mulVecW QB (constVec W m)) RB).maxSz Mtop)
    (hQBm_RA_t : (addVecW (mulVecW QB (constVec W m)) RA).maxSz Mtop)
    (hRA_QBm_t : (addVecW RA (mulVecW QB (constVec W m))).maxSz Mtop)
    (hAQBm_t : (addVecW A (mulVecW QB (constVec W m))).maxSz Mtop)
    (hBQAm_t : (addVecW B (mulVecW QA (constVec W m))).maxSz Mtop)
    (h1_t : (addVecW (addVecW (mulVecW QA (constVec W m)) RA) (mulVecW QB (constVec W m))).maxSz Mtop)
    (h1b_t : (addVecW (mulVecW QA (constVec W m)) (addVecW RA (mulVecW QB (constVec W m)))).maxSz Mtop)
    (h1c_t : (addVecW (mulVecW QA (constVec W m)) (addVecW (mulVecW QB (constVec W m)) RA)).maxSz Mtop)
    (h2_t : (addVecW (addVecW (mulVecW QB (constVec W m)) RA) (mulVecW QA (constVec W m))).maxSz Mtop)
    (h3_t : (addVecW (addVecW (mulVecW QB (constVec W m)) RB) (mulVecW QA (constVec W m))).maxSz Mtop)
    (hU_top : barStep W Mtop ≤ U)
    (hA_eq : FVecEq Γ (addVecW (mulVecW QA (constVec W m)) RA) A ((W + 16) ^ 36 * U))
    (hB_eq : FVecEq Γ (addVecW (mulVecW QB (constVec W m)) RB) B ((W + 16) ^ 36 * U))
    (hR_eq : FVecEq Γ RA RB ((W + 16) ^ 4 * U)) :
    FVecEq Γ (addVecW A (mulVecW QB (constVec W m))) (addVecW B (mulVecW QA (constVec W m)))
      ((W + 16) ^ 40 * U) := by
  have s1 := fveceq_add_cong_top hΓt hAt hQAm_RA_t hQBm_t hQBm_t hU_top
    (fveceq_symm_top hΓt hQAm_RA_t hAt hU_top hA_eq) (fveceq_refl_top _ hΓt hQBm_t hU_top)
  have s2a := fveceq_add_assoc_top hΓt hQAm_t hRAt hQBm_t hU_top
  have s2b := fveceq_add_cong_top hΓt hQAm_t hQAm_t hRA_QBm_t hQBm_RA_t hU_top
    (fveceq_refl_top _ hΓt hQAm_t hU_top) (fveceq_add_comm_top hΓt hRAt hQBm_t hU_top)
  have s2c := fveceq_add_comm_top hΓt hQAm_t hQBm_RA_t hU_top
  have s2 := fveceq_trans_top hΓt h1_t h1c_t h2_t hU_top
    (fveceq_trans_top hΓt h1_t h1b_t h1c_t hU_top s2a s2b) s2c
  have s3 := fveceq_add_cong_top hΓt hQBm_RA_t hQBm_RB_t hQAm_t hQAm_t hU_top
    (fveceq_add_cong_top hΓt hQBm_t hQBm_t hRAt hRBt hU_top
      (fveceq_refl_top _ hΓt hQBm_t hU_top) hR_eq)
    (fveceq_refl_top _ hΓt hQAm_t hU_top)
  have s4 := fveceq_add_cong_top hΓt hQBm_RB_t hBt hQAm_t hQAm_t hU_top
    hB_eq (fveceq_refl_top _ hΓt hQAm_t hU_top)
  have s12 := fveceq_trans_top hΓt hAQBm_t h1_t h2_t hU_top s1 s2
  have s123 := fveceq_trans_top hΓt hAQBm_t h2_t h3_t hU_top s12 s3
  have s1234 := fveceq_trans_top hΓt hAQBm_t h3_t hBQAm_t hU_top s123 s4
  refine fveceq_mono s1234 (Nat.mul_le_mul_right U ?_)
  let p := W + 16
  have hp37 : p * p ^ 36 = p ^ 37 := by
    rw [show (37 : Nat) = 36 + 1 from rfl, Nat.pow_succ p 36, Nat.mul_comm]
  have hp5 : p * p ^ 4 = p ^ 5 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, Nat.pow_succ p 4, Nat.mul_comm]
  have hp6 : p * p ^ 5 = p ^ 6 := by
    rw [show (6 : Nat) = 5 + 1 from rfl, Nat.pow_succ p 5, Nat.mul_comm]
  have h16_37 : 16 * p ^ 37 ≤ p ^ 40 := Nat.le_trans (bar_16_mul_pow W 37) (bar_pow_le (by omega))
  have h6_37 : p ^ 6 ≤ p ^ 37 := bar_pow_le (by omega)
  have h2_37 : p ^ 2 ≤ p ^ 37 := bar_pow_le (by omega)
  have h1_37 : p ≤ p ^ 37 := by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 37 by omega)
  have h16 : 16 ≤ p := by dsimp only [p]; omega
  have hm1 : p * (p ^ 36 + 1 + 1) = p ^ 37 + 2 * p := by
    rw [show p ^ 36 + 1 + 1 = p ^ 36 + 2 by omega, Nat.mul_add, hp37, Nat.mul_comm p 2]
  have hm2 : p * (p * (1 + p ^ 4) + 1 + 1) = p ^ 6 + p ^ 2 + 2 * p := by
    have ha : p * (1 + p ^ 4) = p + p ^ 5 := by rw [Nat.mul_add, Nat.mul_one, hp5]
    rw [ha, show p + p ^ 5 + 1 + 1 = p ^ 5 + p + 2 by omega, Nat.mul_add, Nat.mul_add,
        hp6, ← Nat.pow_two p, Nat.mul_comm p 2]
  have hm3 : p * (p ^ 36 + 1) = p ^ 37 + p := by rw [Nat.mul_add, Nat.mul_one, hp37]
  have hm0 : p * (1 + 1) = 2 * p := by rw [Nat.mul_comm]
  dsimp only [p] at hm0 hm1 hm2 hm3 h16_37 h6_37 h2_37 h1_37 h16 ⊢
  omega

/-- Unpack `FDerives Γ (modEqForm W K m A B) S` back into `FModEq Γ m (K + 1) (mulSz W M) A B`. -/
def fmodeq_unpack_rem {W M K S₀ S m : Nat} {Γ : BForm} {A B : BVec W}
    (hΓ : Γ.bSize ≤ M) (hA : A.maxSz M) (hB : B.maxSz M) (hM : 1 ≤ M)
    (hm : 1 ≤ m) (hmK : m < 2 ^ K) (hKW : 4 * K + 8 ≤ W)
    (hzA : ZeroAbove Γ A K S₀) (hzB : ZeroAbove Γ B K S₀)
    (hF : FDerives Γ (modEqForm W K m A B) S) :
    FModEq Γ m (K + 1) (mulSz W M) A B ((W + 16) ^ 40 * (S + divConstUnit W M S₀)) := by
  let M1 := mulSz W M
  let M2 := addSz W (mulSz W M1)
  let Mtop := barSz W (mulSz W (mulSz W M))
  let U0 := divConstUnit W M S₀
  let U := S + U0
  have hU0_U : U0 ≤ U := Nat.le_add_left U0 S
  have hU_top : barStep W Mtop ≤ U := Nat.le_trans (Nat.le_add_left _ S₀) hU0_U
  have hSU : S ≤ U := Nat.le_add_right S U0
  have hspA := frege_divConst_spec hΓ hA hM hm hmK hKW hzA
  have hspB := frege_divConst_spec hΓ hB hM hm hmK hKW hzB
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := Nat.le_trans (le_mulSz W M1).1 (le_addSz W _).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_top : M2 ≤ Mtop := by
    dsimp only [M1, M2, Mtop, barSz]
    exact Nat.le_trans (le_addSz W _).1
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1))
  have hMa2_top : addSz W M2 ≤ Mtop := by
    dsimp only [M1, M2, Mtop, barSz]
    exact Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
  have hMaa2_top : addSz W (addSz W M2) ≤ Mtop := by
    dsimp only [M1, M2, Mtop, barSz]
    exact Nat.le_trans (addSz_le_mulSz W _) (Nat.le_trans (mulSz_mono (le_mulSz W _).1) (le_mulSz W _).1)
  have hRA_M2 : (remConst W K m A).maxSz M2 := maxSz_remConst hA hM K m
  have hRB_M2 : (remConst W K m B).maxSz M2 := maxSz_remConst hB hM K m
  have hR_raw := fveceq_unpack (M := M2) (Nat.le_trans hΓ hM_M2) hRA_M2 hRB_M2 hF
  have hR_eq : FVecEq Γ (remConst W K m A) (remConst W K m B) ((W + 16) ^ 4 * U) := by
    refine fveceq_mono hR_raw ?_
    have hrc2 : ruleCost (addSz W M2) ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans hMa2_top
        (Nat.le_trans (le_barSz W Mtop).1 (le_addSz W _).1))) hU_top
    have h50 : 50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) +
        10 * M2 + 8 * addSz W M2 + 8 * (4 * M2 + 5) + 20 ≤ 500 * (W + 2) ^ 2 * (addSz W M2 + 2) := by
      have hW4 : W * (4 * M2 + 6) + (4 * M2 + 5) + 2 ≤ (W + 2) * (4 * M2 + 6) := by
        rw [Nat.add_mul W 2, Nat.two_mul]; omega
      have hM2_A : M2 ≤ addSz W M2 := (le_addSz W M2).1
      have h1 : 50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2) ≤
          50 * (W + 2) ^ 2 * (4 * M2 + 6) := by
        rw [Nat.pow_two]
        calc 50 * (W + 1) * (W * (4 * M2 + 6) + (4 * M2 + 5) + 2)
            ≤ 50 * (W + 2) * ((W + 2) * (4 * M2 + 6)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 50 (by omega)) hW4
          _ = 50 * ((W + 2) * (W + 2)) * (4 * M2 + 6) := by
              rw [← Nat.mul_assoc, Nat.mul_assoc 50]
      have h2 : 50 * (W + 2) ^ 2 * (4 * M2 + 6) ≤ 250 * (W + 2) ^ 2 * (addSz W M2 + 2) := by
        calc 50 * (W + 2) ^ 2 * (4 * M2 + 6)
            ≤ 50 * (W + 2) ^ 2 * (5 * (addSz W M2 + 2)) := Nat.mul_le_mul_left _ (by omega)
          _ = 250 * (W + 2) ^ 2 * (addSz W M2 + 2) := by
              rw [Nat.mul_left_comm (50 * (W + 2) ^ 2) 5, ← Nat.mul_assoc 5 (50 * (W + 2) ^ 2),
                  ← Nat.mul_assoc 5 50]
      have h3 : 10 * M2 + 8 * addSz W M2 + 8 * (4 * M2 + 5) + 20 ≤ 60 * (addSz W M2 + 2) := by omega
      have h4 : 60 * (addSz W M2 + 2) ≤ 250 * (W + 2) ^ 2 * (addSz W M2 + 2) :=
        Nat.mul_le_mul_right _ (Nat.le_trans (by omega) (Nat.le_mul_of_pos_right 250 (Nat.pow_pos (by omega))))
      have hre : 250 * (W + 2) ^ 2 * (addSz W M2 + 2) + 250 * (W + 2) ^ 2 * (addSz W M2 + 2) =
          500 * (W + 2) ^ 2 * (addSz W M2 + 2) := by rw [← Nat.add_mul, ← Nat.add_mul]
      omega
    have hA_rc : 500 * (addSz W M2 + 2) ≤ ruleCost (addSz W M2) := by
      dsimp only [ruleCost]; omega
    have h500 : 500 * (W + 2) ^ 2 * (addSz W M2 + 2) ≤ (W + 16) ^ 2 * U := by
      calc 500 * (W + 2) ^ 2 * (addSz W M2 + 2)
          = (W + 2) ^ 2 * (500 * (addSz W M2 + 2)) := by rw [Nat.mul_comm 500, Nat.mul_assoc]
        _ ≤ (W + 16) ^ 2 * U := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.le_trans hA_rc hrc2)
    have h16_2 : 16 * (W + 16) ^ 2 ≤ (W + 16) ^ 4 :=
      Nat.le_trans (bar_16_mul_pow W 2) (bar_pow_le (by omega))
    have h1_2 : 1 ≤ (W + 16) ^ 2 := Nat.pow_pos (by omega)
    have hU2 : U ≤ (W + 16) ^ 2 * U := Nat.le_mul_of_pos_left U h1_2
    have h2u : (W + 16) ^ 2 * U + (W + 16) ^ 2 * U ≤ (W + 16) ^ 4 * U := by
      rw [← Nat.add_mul, ← Nat.two_mul]
      exact Nat.mul_le_mul_right U (by omega)
    omega
  have hQAm : (mulVecW (divConst W K m A) (constVec W m)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple (maxSz_divConst hA hM K m) (maxSz_mono (maxSz_constVec W m) (Nat.le_trans hM hM_M1))
  have hQBm : (mulVecW (divConst W K m B) (constVec W m)).maxSz (mulSz W M1) :=
    maxSz_mulVecW_simple (maxSz_divConst hB hM K m) (maxSz_mono (maxSz_constVec W m) (Nat.le_trans hM hM_M1))
  have hQAm_2 : (mulVecW (divConst W K m A) (constVec W m)).maxSz M2 :=
    maxSz_mono hQAm (le_addSz W _).1
  have hQBm_2 : (mulVecW (divConst W K m B) (constVec W m)).maxSz M2 :=
    maxSz_mono hQBm (le_addSz W _).1
  have hcomb := fmodeq_unpack_combine (Mtop := Mtop) (U := U) (m := m)
    (Nat.le_trans hΓ (Nat.le_trans hM_M2 hM2_top))
    (maxSz_mono hA (Nat.le_trans hM_M2 hM2_top))
    (maxSz_mono hB (Nat.le_trans hM_M2 hM2_top))
    (maxSz_mono hRA_M2 hM2_top) (maxSz_mono hRB_M2 hM2_top)
    (maxSz_mono hQAm_2 hM2_top) (maxSz_mono hQBm_2 hM2_top)
    (maxSz_mono (maxSz_addVecW_simple hQAm_2 hRA_M2) hMa2_top)
    (maxSz_mono (maxSz_addVecW_simple hQBm_2 hRB_M2) hMa2_top)
    (maxSz_mono (maxSz_addVecW_simple hQBm_2 hRA_M2) hMa2_top)
    (maxSz_mono (maxSz_addVecW_simple hRA_M2 hQBm_2) hMa2_top)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hA hM_M2) hQBm_2) hMa2_top)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hB hM_M2) hQAm_2) hMa2_top)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple hQAm_2 hRA_M2)
      (maxSz_mono hQBm_2 (le_addSz W M2).1)) hMaa2_top)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQAm_2 (le_addSz W M2).1)
      (maxSz_addVecW_simple hRA_M2 hQBm_2)) hMaa2_top)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_mono hQAm_2 (le_addSz W M2).1)
      (maxSz_addVecW_simple hQBm_2 hRA_M2)) hMaa2_top)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple hQBm_2 hRA_M2)
      (maxSz_mono hQAm_2 (le_addSz W M2).1)) hMaa2_top)
    (maxSz_mono (maxSz_addVecW_simple (maxSz_addVecW_simple hQBm_2 hRB_M2)
      (maxSz_mono hQAm_2 (le_addSz W M2).1)) hMaa2_top)
    hU_top
    (fveceq_mono hspA.2.2.2 (Nat.mul_le_mul_left _ hU0_U))
    (fveceq_mono hspB.2.2.2 (Nat.mul_le_mul_left _ hU0_U))
    hR_eq
  exact ⟨divConst W K m B, divConst W K m A,
    maxSz_divConst hB hM K m, maxSz_divConst hA hM K m,
    zeroAbove_mono hspB.1 (Nat.le_refl _) (Nat.le_trans (Nat.mul_le_mul_left _ hU0_U)
      (Nat.mul_le_mul_right U (bar_pow_le (by omega)))),
    zeroAbove_mono hspA.1 (Nat.le_refl _) (Nat.le_trans (Nat.mul_le_mul_left _ hU0_U)
      (Nat.mul_le_mul_right U (bar_pow_le (by omega)))),
    hcomb⟩

/-! ## Section 2: Iterated Modular Product Modulo a Small Prime (`prodModPrime`) -/

/-- Case list for discrete-log lookup modulo prime `p`: pairs `(R = r, dlog p r)` for `1 ≤ r < p`. -/
def dlogCases (W p : Nat) (R : BVec W) : List (BForm × BVec W) :=
  ((List.range (p - 1)).map (· + 1)).map fun r =>
    (eqVec R (constVec W r), constVec W (dlog p r))

/-- `NC¹` discrete-logarithm lookup vector for reduced residue `R ∈ {1, ..., p - 1}`. -/
def dlogVec (W p : Nat) (R : BVec W) : BVec W :=
  selectVec (dlogCases W p R)

/-- Case list for primitive-root exponentiation lookup modulo `p`: pairs `(E = e, g^e mod p)`. -/
def powPrimCases (W p : Nat) (E : BVec W) : List (BForm × BVec W) :=
  (List.range (p - 1)).map fun e =>
    (eqVec E (constVec W e), constVec W (powMod (primRoot p) e p))

/-- `NC¹` primitive-root exponentiation lookup vector for `E ∈ {0, ..., p - 2}`. -/
def powPrimVec (W p : Nat) (E : BVec W) : BVec W :=
  selectVec (powPrimCases W p E)

/-- Zero-factor detector for a list of `K`-bit vectors modulo `p`: `⋁_{A ∈ L} (remConst A = 0)`. -/
def hasZeroMod (W K p : Nat) (L : List (BVec W)) : BForm :=
  orList (L.map fun A => eqVec (remConst W K p A) (zeroVec W))

/-- Carry-save sum of discrete logarithms of all elements of `L` modulo prime `p`. -/
def dlogSumVec (W K p : Nat) (L : List (BVec W)) : BVec W :=
  sumVecsW (L.map fun A => dlogVec W p (remConst W K p A))

/-- Polynomial-size `NC¹` iterated modular product `∏_{A ∈ L} A mod p` modulo small prime `p`. -/
def prodModPrime (W K K_e p : Nat) (L : List (BVec W)) : BVec W :=
  iteVec (hasZeroMod W K p L) (zeroVec W)
    (powPrimVec W p (remConst W K_e (p - 1) (dlogSumVec W K p L)))

/-- Formula size bound for `dlogVec W p R` (`1 ≤ p`). -/
theorem maxSz_dlogVec {W M : Nat} {R : BVec W} (hR : R.maxSz M) (hM : 1 ≤ M) {p : Nat} (hp : 1 ≤ p) :
    (dlogVec W p R).maxSz (p * (2 * (W * (4 * M + 4) + 1) + 2)) := by
  have hlen : (dlogCases W p R).length = p - 1 := by
    dsimp only [dlogCases]; simp
  have hc : ∀ c ∈ dlogCases W p R,
      c.1.bSize ≤ W * (4 * M + 4) + 1 ∧ c.2.maxSz (W * (4 * M + 4) + 1) := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨r, _, rfl⟩
    refine ⟨bSize_eqVec_le hR (maxSz_mono (maxSz_constVec W r) hM),
            maxSz_mono (maxSz_constVec W (dlog p r)) (by omega)⟩
  have h0 := maxSz_selectVec (dlogCases W p R) hc
  rw [hlen] at h0
  refine maxSz_mono h0 (Nat.mul_le_mul_right _ (by omega))

/-- Formula size bound for `powPrimVec W p E` (`1 ≤ p`). -/
theorem maxSz_powPrimVec {W M : Nat} {E : BVec W} (hE : E.maxSz M) (hM : 1 ≤ M) {p : Nat} (hp : 1 ≤ p) :
    (powPrimVec W p E).maxSz (p * (2 * (W * (4 * M + 4) + 1) + 2)) := by
  have hlen : (powPrimCases W p E).length = p - 1 := by
    dsimp only [powPrimCases]; simp
  have hc : ∀ c ∈ powPrimCases W p E,
      c.1.bSize ≤ W * (4 * M + 4) + 1 ∧ c.2.maxSz (W * (4 * M + 4) + 1) := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨e, _, rfl⟩
    refine ⟨bSize_eqVec_le hE (maxSz_mono (maxSz_constVec W e) hM),
            maxSz_mono (maxSz_constVec W _) (by omega)⟩
  have h0 := maxSz_selectVec (powPrimCases W p E) hc
  rw [hlen] at h0
  refine maxSz_mono h0 (Nat.mul_le_mul_right _ (by omega))

/-- Uniform size ceiling helper for `dlogVec` / `powPrimVec`: `p * (2 * (W * (4 * M + 4) + 1) + 2) ≤ p * addSz W M`. -/
theorem selectConst_sz_le_mul_addSz (W M p : Nat) :
    p * (2 * (W * (4 * M + 4) + 1) + 2) ≤ p * addSz W M := by
  refine Nat.mul_le_mul_left p ?_
  dsimp only [addSz]
  have h2 : 2 * (W * (4 * M + 4)) = W * (8 * M + 8) := by
    rw [Nat.mul_left_comm 2 W, show 2 * (4 * M + 4) = 8 * M + 8 by omega]
  have h3 : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
    rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
  have h4 : W * (8 * M + 8) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
  omega

/-- Simplified formula size bound for `dlogVec W p R` (`1 ≤ p`). -/
theorem maxSz_dlogVec_simple {W M : Nat} {R : BVec W} (hR : R.maxSz M) (hM : 1 ≤ M) {p : Nat} (hp : 1 ≤ p) :
    (dlogVec W p R).maxSz (p * addSz W M) :=
  maxSz_mono (maxSz_dlogVec hR hM hp) (selectConst_sz_le_mul_addSz W M p)

/-- Simplified formula size bound for `powPrimVec W p E` (`1 ≤ p`). -/
theorem maxSz_powPrimVec_simple {W M : Nat} {E : BVec W} (hE : E.maxSz M) (hM : 1 ≤ M) {p : Nat} (hp : 1 ≤ p) :
    (powPrimVec W p E).maxSz (p * addSz W M) :=
  maxSz_mono (maxSz_powPrimVec hE hM hp) (selectConst_sz_le_mul_addSz W M p)

/-- Formula size bound for `hasZeroMod W K p L`. -/
theorem bSize_hasZeroMod_le {W M : Nat} {L : List (BVec W)} (hL : ∀ A ∈ L, A.maxSz M)
    (hM : 1 ≤ M) (K p : Nat) :
    let M_r := addSz W (mulSz W (mulSz W M))
    (hasZeroMod W K p L).bSize ≤ (L.length + 1) * addSz W M_r := by
  intro M_r
  have hmem : ∀ φ ∈ L.map (fun A => eqVec (remConst W K p A) (zeroVec W)),
      φ.bSize ≤ W * (4 * M_r + 4) + 1 := by
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨A, hA, rfl⟩
    exact bSize_eqVec_le (maxSz_remConst (hL A hA) hM K p)
      (maxSz_mono (maxSz_zeroVec W) (le_addSz W _).2)
  have h1 := bSize_orList_le _ _ hmem
  rw [List.length_map] at h1
  have h2 : W * (4 * M_r + 4) + 2 ≤ addSz W M_r := by
    dsimp only [addSz]
    have hW : W * (4 * M_r + 4) ≤ W * (16 * (M_r + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M_r + 2) = W * (16 * (M_r + 2)) + 2 * (16 * (M_r + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    omega
  calc (hasZeroMod W K p L).bSize
      ≤ L.length * (W * (4 * M_r + 4) + 2) + 1 := h1
    _ ≤ L.length * addSz W M_r + addSz W M_r := by
        have := (le_addSz W M_r).2
        exact Nat.add_le_add (Nat.mul_le_mul_left _ h2) (by omega)
    _ = (L.length + 1) * addSz W M_r := by rw [Nat.succ_mul]

/-- Uniform formula size ceiling for `prodModPrime W K K_e p L`. -/
def prodModPrimeSz (W Llen p M : Nat) : Nat :=
  let M_r := addSz W (mulSz W (mulSz W M))
  let M_dl := p * addSz W M_r
  let M_sum := sumBound W Llen M_dl
  let M_e := addSz W (mulSz W (mulSz W M_sum))
  let M_pow := p * addSz W M_e
  let M_z := (Llen + 1) * addSz W M_r
  4 * (M_pow + M_z + 1) + 4

/-- Formula size bound for `prodModPrime W K K_e p L` (`1 ≤ p`). -/
theorem maxSz_prodModPrime {W M : Nat} {L : List (BVec W)}
    (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M) (K K_e : Nat) {p : Nat} (hp : 1 ≤ p) :
    (prodModPrime W K K_e p L).maxSz (prodModPrimeSz W L.length p M) := by
  let M_r := addSz W (mulSz W (mulSz W M))
  let M_dl := p * addSz W M_r
  let M_sum := sumBound W L.length M_dl
  let M_e := addSz W (mulSz W (mulSz W M_sum))
  let M_pow := p * addSz W M_e
  let M_z := (L.length + 1) * addSz W M_r
  let M_in := M_pow + M_z + 1
  have hMr1 : 1 ≤ M_r := (le_addSz W _).2
  have hMdl1 : 1 ≤ M_dl := Nat.mul_pos (by omega) (le_addSz W M_r).2
  have hdl_all' : ∀ X ∈ L.map (fun A => dlogVec W p (remConst W K p A)), X.maxSz M_dl := by
    intro X hX
    rcases List.mem_map.mp hX with ⟨A, hA, rfl⟩
    exact maxSz_dlogVec_simple (maxSz_remConst (hL A hA) hM K p) hMr1 hp
  have hsum_sz' : (dlogSumVec W K p L).maxSz M_sum :=
    maxSz_sumVecsW_le_sumBound hMdl1 (by rw [List.length_map]; omega) hdl_all'
  have hMe1 : 1 ≤ M_e := (le_addSz W _).2
  have hrem_sz : (remConst W K_e (p - 1) (dlogSumVec W K p L)).maxSz M_e :=
    maxSz_remConst hsum_sz' (Nat.le_trans hMdl1 (le_sumBound W L.length M_dl)) K_e (p - 1)
  have hpow_sz : (powPrimVec W p (remConst W K_e (p - 1) (dlogSumVec W K p L))).maxSz M_pow :=
    maxSz_powPrimVec_simple hrem_sz hMe1 hp
  exact maxSz_iteVec (M := M_in)
    (Nat.le_trans (bSize_hasZeroMod_le hL hM K p) (Nat.le_trans (Nat.le_add_left M_z M_pow) (Nat.le_succ _)))
    (maxSz_mono (maxSz_zeroVec W) (Nat.le_add_left 1 (M_pow + M_z)))
    (maxSz_mono hpow_sz (Nat.le_trans (Nat.le_add_right M_pow M_z) (Nat.le_succ _)))

/-- Unconditional `ZeroAbove` for `dlogVec W p R` at cutoff `K_p` whenever `p ≤ 2 ^ K_p`. -/
theorem zeroAbove_dlogVec {W M K_p p : Nat} {Γ : BForm} {R : BVec W}
    (hΓ : Γ.bSize ≤ M) (hR : R.maxSz M) (hM : 1 ≤ M) (hp : IsPrime p) (hpK : p ≤ 2 ^ K_p) :
    ZeroAbove Γ (dlogVec W p R) K_p
      (p * ruleCost (p * (2 * addSz W M + 4))) := by
  have hc : ∀ c ∈ dlogCases W p R,
      c.1.bSize ≤ addSz W M ∧ ∀ j : Fin W, K_p ≤ j.1 → c.2 j = .bot := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨r, hr, rfl⟩
    rcases List.mem_map.mp hr with ⟨r', hr', rfl⟩
    have hr'_lt : r' < p - 1 := List.mem_range.mp hr'
    have hne : (r' + 1) % p ≠ 0 := by
      have hp2 := hp.1
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hdl_lt : dlog p (r' + 1) < p - 1 := (dlog_spec hp hne).1
    refine ⟨Nat.le_trans (bSize_eqVec_le hR (maxSz_mono (maxSz_constVec W _) hM)) (by
      dsimp only [addSz]
      have h1 : W * (4 * M + 4) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
      have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
        rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
      omega), fun j hj => ?_⟩
    dsimp only [constVec]
    have hlt : dlog p (r' + 1) < 2 ^ j.1 :=
      Nat.lt_of_lt_of_le (by have := hp.1; omega : dlog p (r' + 1) < 2 ^ K_p) (two_pow_le_two_pow hj)
    rw [Nat.testBit_lt_two_pow hlt]; rfl
  have h0 := zeroAbove_selectVec_const (dlogCases W p R)
    (Nat.le_trans hΓ (le_addSz W M).1) (le_addSz W M).2 hc
  have hlen : (dlogCases W p R).length = p - 1 := by dsimp only [dlogCases]; simp
  rw [hlen] at h0
  have hp1 : p - 1 + 1 = p := by have := hp.1; omega
  rw [hp1] at h0
  exact h0

/-- Unconditional `ZeroAbove` for `powPrimVec W p E` at cutoff `K_p` whenever `p ≤ 2 ^ K_p`. -/
theorem zeroAbove_powPrimVec {W M K_p p : Nat} {Γ : BForm} {E : BVec W}
    (hΓ : Γ.bSize ≤ M) (hE : E.maxSz M) (hM : 1 ≤ M) (hp : IsPrime p) (hpK : p ≤ 2 ^ K_p) :
    ZeroAbove Γ (powPrimVec W p E) K_p
      (p * ruleCost (p * (2 * addSz W M + 4))) := by
  have hc : ∀ c ∈ powPrimCases W p E,
      c.1.bSize ≤ addSz W M ∧ ∀ j : Fin W, K_p ≤ j.1 → c.2 j = .bot := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨e, _, rfl⟩
    have hpm_lt : powMod (primRoot p) e p < p := powMod_lt (by have := hp.1; omega)
    refine ⟨Nat.le_trans (bSize_eqVec_le hE (maxSz_mono (maxSz_constVec W _) hM)) (by
      dsimp only [addSz]
      have h1 : W * (4 * M + 4) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
      have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
        rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
      omega), fun j hj => ?_⟩
    dsimp only [constVec]
    have hlt : powMod (primRoot p) e p < 2 ^ j.1 :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpm_lt hpK) (two_pow_le_two_pow hj)
    rw [Nat.testBit_lt_two_pow hlt]; rfl
  have h0 := zeroAbove_selectVec_const (powPrimCases W p E)
    (Nat.le_trans hΓ (le_addSz W M).1) (le_addSz W M).2 hc
  have hlen : (powPrimCases W p E).length = p - 1 := by dsimp only [powPrimCases]; simp
  rw [hlen] at h0
  have hp1 : p - 1 + 1 = p := by have := hp.1; omega
  rw [hp1] at h0
  exact h0

/-- Lookup hit lemma for `dlogVec W p R`: under `Γ ∧ (R = r)` (`1 ≤ r < p < 2 ^ W`),
`dlogVec W p R = constVec W (dlog p r)` in polynomial Frege size. -/
theorem frege_dlogVec_hit {W M p r : Nat} {Γ : BForm} {R : BVec W}
    (hΓ : Γ.bSize ≤ M) (hR : R.maxSz M) (hM : 1 ≤ M)
    (hr1 : 1 ≤ r) (hrp : r < p) (hpW : p < 2 ^ W) :
    let M1 := addSz W M
    FVecEq (.and Γ (eqVec R (constVec W r))) (dlogVec W p R) (constVec W (dlog p r))
      ((p + 2) * (((W + 2) ^ 2 * ruleCost7 (orderBound W M) + 2 * ruleCost M1) +
        4 * ruleCost7 ((p + 1) * (2 * M1 + 3)))) := by
  intro M1
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hM1_1 : 1 ≤ M1 := (le_addSz W M).2
  have heq_sz : ∀ a : Nat, (eqVec R (constVec W a)).bSize ≤ W * (4 * M + 4) + 1 := fun a =>
    bSize_eqVec_le hR (maxSz_mono (maxSz_constVec W a) hM)
  have hW4_M1 : W * (4 * M + 4) + 1 ≤ M1 := by
    dsimp only [M1, addSz]
    have h1 : W * (4 * M + 4) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    omega
  have hΓr_sz : (BForm.and Γ (eqVec R (constVec W r))).bSize ≤ M1 := by
    have h1 : (eqVec R (constVec W r)).bSize ≤ W * (4 * M + 4) + 1 := heq_sz r
    dsimp only [M1, addSz, BForm.bSize]
    have h2 : W * (4 * M + 4) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    omega
  have hM1_ge : 32 ≤ M1 := by
    dsimp only [M1, addSz]
    have : 2 * 2 ≤ (W + 2) * (M + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_assoc 16]; omega
  let Γr := BForm.and Γ (eqVec R (constVec W r))
  let S_br := (W + 2) ^ 2 * ruleCost7 (orderBound W M) + 2 * ruleCost M1
  have hcases : ∀ c ∈ dlogCases W p R, c.1.bSize ≤ M1 ∧ c.2.maxSz M1 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨a, _, rfl⟩
    exact ⟨Nat.le_trans (heq_sz a) hW4_M1, maxSz_mono (maxSz_constVec W _) hM1_1⟩
  have hmem : (eqVec R (constVec W r), constVec W (dlog p r)) ∈ dlogCases W p R :=
    List.mem_map.mpr ⟨r, List.mem_map.mpr ⟨r - 1, List.mem_range.mpr (by omega), by omega⟩, rfl⟩
  have hΓr_le : Γr.bSize ≤ M1 := hΓr_sz
  have hg : FDerives Γr (eqVec R (constVec W r)) S_br := by
    refine (fderives_andER (fderives_id Γr)).mono ?_
    have h2 : (eqVec R (constVec W r)).bSize ≤ M1 := Nat.le_trans (heq_sz r) hW4_M1
    have hΓ_M1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
    refine Nat.le_trans ?_ (Nat.le_trans
      (Nat.le_mul_of_pos_left (ruleCost M1) (by omega : 0 < 2)) (Nat.le_add_left _ _))
    dsimp only [ruleCost, BForm.bSize] at hΓr_le h2 hΓ_M1 ⊢; omega
  have hUV : FVecEq Γr (constVec W (dlog p r)) (constVec W (dlog p r)) S_br :=
    fveceq_mono (fveceq_refl Γr _ hΓr_le (maxSz_mono (maxSz_constVec W _) hM1_1))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2)) (Nat.le_add_left _ _))
  have hagree : ∀ c ∈ dlogCases W p R, ∀ j : Fin W,
      FDerives Γr (.imp c.1 ((c.2 j).iff (constVec W (dlog p r) j))) S_br := by
    intro c hc j
    rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp ha with ⟨a', ha', rfl⟩
    have ha'_lt : a' < p - 1 := List.mem_range.mp ha'
    if hEq : a' + 1 = r then
      rw [hEq]
      let φ := eqVec R (constVec W r)
      let b0 := constVec W (dlog p r) j
      have hφ_sz : φ.bSize ≤ M1 := Nat.le_trans (heq_sz r) hW4_M1
      have hb0_sz : b0.bSize ≤ M1 := Nat.le_trans (maxSz_constVec W _ j) hM1_1
      let σ : Nat → BForm := fun | 0 => φ | 1 => b0 | _ => .bot
      let T : BForm := .imp (.var 0) (BForm.iff (.var 1) (.var 1))
      have ht : FProves (.imp φ (b0.iff b0)) (10 ^ 10 * (M1 + 1)) :=
        fproves_of_small_taut 2 M1 σ T (by decide) (by decide)
          (fun i hi => by match i with | 0 => exact hφ_sz | 1 => exact hb0_sz | _ + 2 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
      refine (fderives_weaken Γr ht).mono ?_
      refine Nat.le_trans ?_ (Nat.le_trans
        (Nat.le_mul_of_pos_left (ruleCost M1) (by omega : 0 < 2)) (Nat.le_add_left _ _))
      dsimp only [ruleCost, BForm.iff, BForm.bSize] at hΓr_le hφ_sz hb0_sz ⊢; omega
    else
      have hdisj := frege_eqVec_const_disjoint (X := R) hΓ hR hM (by omega) (by omega) (Ne.symm hEq)
      let φ := eqVec R (constVec W (a' + 1))
      let ψ := (constVec W (dlog p (a' + 1)) j).iff (constVec W (dlog p r) j)
      have hφ_sz : φ.bSize ≤ M1 := Nat.le_trans (heq_sz (a' + 1)) hW4_M1
      have hψ_sz : ψ.bSize ≤ M1 := by
        have h1 : (constVec W (dlog p (a' + 1)) j).bSize ≤ 1 := maxSz_constVec W _ j
        have h2 : (constVec W (dlog p r) j).bSize ≤ 1 := maxSz_constVec W _ j
        dsimp only [ψ, BForm.iff, BForm.bSize]; omega
      let σ : Nat → BForm := fun | 0 => φ | 1 => ψ | _ => .bot
      let T : BForm := .imp (.neg (.var 0)) (.imp (.var 0) (.var 1))
      have ht : FProves (.imp (.neg φ) (.imp φ ψ)) (10 ^ 10 * (M1 + 1)) :=
        fproves_of_small_taut 2 M1 σ T (by decide) (by decide)
          (fun i hi => by match i with | 0 => exact hφ_sz | 1 => exact hψ_sz | _ + 2 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
      refine (fderives_apply1 ht hdisj).mono ?_
      have hlin : 10 ^ 10 * (M1 + 1) + 12 * (Γr.bSize + (BForm.neg φ).bSize +
          (BForm.imp φ ψ).bSize) + 25 ≤ ruleCost M1 := by
        dsimp only [ruleCost, BForm.bSize] at hΓr_le hφ_sz hψ_sz ⊢; omega
      dsimp only [S_br]
      rw [Nat.add_assoc ((W + 2) ^ 2 * ruleCost7 (orderBound W M)),
          Nat.add_assoc ((W + 2) ^ 2 * ruleCost7 (orderBound W M))]
      exact Nat.add_le_add_left (Nat.le_trans hlin (Nat.le_mul_of_pos_left _ (by omega : 0 < 2))) _
  have h0 := frege_selectVec_hit (dlogCases W p R) hΓr_sz
    (maxSz_mono (maxSz_constVec W (dlog p r)) hM1_1) hcases hmem hg hUV hagree
  have hlen : (dlogCases W p R).length = p - 1 := by dsimp only [dlogCases]; simp
  rw [hlen] at h0
  refine fveceq_mono h0 ?_
  have hp1 : p - 1 + 3 = p + 2 := by omega
  have hp2 : p - 1 + 2 = p + 1 := by omega
  rw [hp1, hp2]
  exact Nat.le_refl _

/-- Lookup hit lemma for `powPrimVec W p E`: under `Γ ∧ (E = e)` (`e < p - 1`, `p < 2 ^ W`),
`powPrimVec W p E = constVec W (powMod (primRoot p) e p)` in polynomial Frege size. -/
theorem frege_powPrimVec_hit {W M p e : Nat} {Γ : BForm} {E : BVec W}
    (hΓ : Γ.bSize ≤ M) (hE : E.maxSz M) (hM : 1 ≤ M)
    (hep : e < p - 1) (hpW : p < 2 ^ W) :
    let M1 := addSz W M
    FVecEq (.and Γ (eqVec E (constVec W e))) (powPrimVec W p E) (constVec W (powMod (primRoot p) e p))
      ((p + 2) * (((W + 2) ^ 2 * ruleCost7 (orderBound W M) + 2 * ruleCost M1) +
        4 * ruleCost7 ((p + 1) * (2 * M1 + 3)))) := by
  intro M1
  have hM1_1 : 1 ≤ M1 := (le_addSz W M).2
  have heq_sz : ∀ a : Nat, (eqVec E (constVec W a)).bSize ≤ W * (4 * M + 4) + 1 := fun a =>
    bSize_eqVec_le hE (maxSz_mono (maxSz_constVec W a) hM)
  have hW4_M1 : W * (4 * M + 4) + 1 ≤ M1 := by
    dsimp only [M1, addSz]
    have h1 : W * (4 * M + 4) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    omega
  have hΓe_sz : (BForm.and Γ (eqVec E (constVec W e))).bSize ≤ M1 := by
    have h1 : (eqVec E (constVec W e)).bSize ≤ W * (4 * M + 4) + 1 := heq_sz e
    dsimp only [M1, addSz, BForm.bSize]
    have h2 : W * (4 * M + 4) ≤ W * (16 * (M + 2)) := Nat.mul_le_mul_left W (by omega)
    have hre : 16 * (W + 2) * (M + 2) = W * (16 * (M + 2)) + 2 * (16 * (M + 2)) := by
      rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
    omega
  have hM1_ge : 32 ≤ M1 := by
    dsimp only [M1, addSz]
    have : 2 * 2 ≤ (W + 2) * (M + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_assoc 16]; omega
  let Γe := BForm.and Γ (eqVec E (constVec W e))
  let S_br := (W + 2) ^ 2 * ruleCost7 (orderBound W M) + 2 * ruleCost M1
  have hcases : ∀ c ∈ powPrimCases W p E, c.1.bSize ≤ M1 ∧ c.2.maxSz M1 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨a, _, rfl⟩
    exact ⟨Nat.le_trans (heq_sz a) hW4_M1, maxSz_mono (maxSz_constVec W _) hM1_1⟩
  have hmem : (eqVec E (constVec W e), constVec W (powMod (primRoot p) e p)) ∈ powPrimCases W p E :=
    List.mem_map.mpr ⟨e, List.mem_range.mpr hep, rfl⟩
  have hΓe_le : Γe.bSize ≤ M1 := hΓe_sz
  have hM_M1 : M ≤ M1 := (le_addSz W M).1
  have hg : FDerives Γe (eqVec E (constVec W e)) S_br := by
    refine (fderives_andER (fderives_id Γe)).mono ?_
    have h2 : (eqVec E (constVec W e)).bSize ≤ M1 := Nat.le_trans (heq_sz e) hW4_M1
    have hΓ_M1 : Γ.bSize ≤ M1 := Nat.le_trans hΓ hM_M1
    refine Nat.le_trans ?_ (Nat.le_trans
      (Nat.le_mul_of_pos_left (ruleCost M1) (by omega : 0 < 2)) (Nat.le_add_left _ _))
    dsimp only [ruleCost, BForm.bSize] at hΓe_le h2 hΓ_M1 ⊢; omega
  have hUV : FVecEq Γe (constVec W (powMod (primRoot p) e p))
      (constVec W (powMod (primRoot p) e p)) S_br :=
    fveceq_mono (fveceq_refl Γe _ hΓe_le (maxSz_mono (maxSz_constVec W _) hM1_1))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2)) (Nat.le_add_left _ _))
  have hagree : ∀ c ∈ powPrimCases W p E, ∀ j : Fin W,
      FDerives Γe (.imp c.1 ((c.2 j).iff (constVec W (powMod (primRoot p) e p) j))) S_br := by
    intro c hc j
    rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
    have ha_lt : a < p - 1 := List.mem_range.mp ha
    if hEq : a = e then
      rw [hEq]
      let φ := eqVec E (constVec W e)
      let b0 := constVec W (powMod (primRoot p) e p) j
      have hφ_sz : φ.bSize ≤ M1 := Nat.le_trans (heq_sz e) hW4_M1
      have hb0_sz : b0.bSize ≤ M1 := Nat.le_trans (maxSz_constVec W _ j) hM1_1
      let σ : Nat → BForm := fun | 0 => φ | 1 => b0 | _ => .bot
      let T : BForm := .imp (.var 0) (BForm.iff (.var 1) (.var 1))
      have ht : FProves (.imp φ (b0.iff b0)) (10 ^ 10 * (M1 + 1)) :=
        fproves_of_small_taut 2 M1 σ T (by decide) (by decide)
          (fun i hi => by match i with | 0 => exact hφ_sz | 1 => exact hb0_sz | _ + 2 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval, BForm.bEval_iff]; cases v 0 <;> cases v 1 <;> rfl)
      refine (fderives_weaken Γe ht).mono ?_
      refine Nat.le_trans ?_ (Nat.le_trans
        (Nat.le_mul_of_pos_left (ruleCost M1) (by omega : 0 < 2)) (Nat.le_add_left _ _))
      dsimp only [ruleCost, BForm.iff, BForm.bSize] at hΓe_le hφ_sz hb0_sz ⊢; omega
    else
      have hdisj := frege_eqVec_const_disjoint (X := E) hΓ hE hM (by omega) (by omega) (Ne.symm hEq)
      let φ := eqVec E (constVec W a)
      let ψ := (constVec W (powMod (primRoot p) a p) j).iff (constVec W (powMod (primRoot p) e p) j)
      have hφ_sz : φ.bSize ≤ M1 := Nat.le_trans (heq_sz a) hW4_M1
      have hψ_sz : ψ.bSize ≤ M1 := by
        have h1 : (constVec W (powMod (primRoot p) a p) j).bSize ≤ 1 := maxSz_constVec W _ j
        have h2 : (constVec W (powMod (primRoot p) e p) j).bSize ≤ 1 := maxSz_constVec W _ j
        dsimp only [ψ, BForm.iff, BForm.bSize]; omega
      let σ : Nat → BForm := fun | 0 => φ | 1 => ψ | _ => .bot
      let T : BForm := .imp (.neg (.var 0)) (.imp (.var 0) (.var 1))
      have ht : FProves (.imp (.neg φ) (.imp φ ψ)) (10 ^ 10 * (M1 + 1)) :=
        fproves_of_small_taut 2 M1 σ T (by decide) (by decide)
          (fun i hi => by match i with | 0 => exact hφ_sz | 1 => exact hψ_sz | _ + 2 => omega)
          (varsLt_of_bool T (by decide))
          (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
      refine (fderives_apply1 ht hdisj).mono ?_
      have hlin : 10 ^ 10 * (M1 + 1) + 12 * (Γe.bSize + (BForm.neg φ).bSize +
          (BForm.imp φ ψ).bSize) + 25 ≤ ruleCost M1 := by
        dsimp only [ruleCost, BForm.bSize] at hΓe_le hφ_sz hψ_sz ⊢; omega
      dsimp only [S_br]
      rw [Nat.add_assoc ((W + 2) ^ 2 * ruleCost7 (orderBound W M)),
          Nat.add_assoc ((W + 2) ^ 2 * ruleCost7 (orderBound W M))]
      exact Nat.add_le_add_left (Nat.le_trans hlin (Nat.le_mul_of_pos_left _ (by omega : 0 < 2))) _
  have h0 := frege_selectVec_hit (powPrimCases W p E) hΓe_sz
    (maxSz_mono (maxSz_constVec W (powMod (primRoot p) e p)) hM1_1) hcases hmem hg hUV hagree
  have hlen : (powPrimCases W p E).length = p - 1 := by dsimp only [powPrimCases]; simp
  rw [hlen] at h0
  refine fveceq_mono h0 ?_
  have hp1 : p - 1 + 3 = p + 2 := by omega
  have hp2 : p - 1 + 2 = p + 1 := by omega
  rw [hp1, hp2]
  exact Nat.le_refl _

/-- Helper: `ZeroAbove` for `dlogSumVec W K p L` at cutoff `K_p + L.length` whenever `p ≤ 2 ^ K_p`. -/
theorem zeroAbove_dlogSumVec {W M K K_p p : Nat} {Γ : BForm} (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpK : p ≤ 2 ^ K_p) :
    let M_r := addSz W (mulSz W (mulSz W M))
    let M_dl := p * addSz W M_r
    let Mb := sumBound W L.length M_dl
    let S_dl := p * ruleCost (p * (2 * addSz W M_r + 4))
    ZeroAbove Γ (dlogSumVec W K p L) (K_p + L.length)
      ((W + 16) ^ 3 * (L.length + 1) *
        (S_dl + sumStep W L.length M_dl + barStep W (addSz W (addSz W Mb)))) := by
  intro M_r M_dl Mb S_dl
  have hMr1 : 1 ≤ M_r := (le_addSz W _).2
  have hMdl1 : 1 ≤ M_dl := Nat.mul_pos (by have := hp.1; omega) (le_addSz W M_r).2
  have hM_Mr : M ≤ M_r := Nat.le_trans (le_mulSz W M).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
  have hM_Mdl : M ≤ M_dl :=
    Nat.le_trans hM_Mr (Nat.le_trans (le_addSz W M_r).1
      (Nat.le_mul_of_pos_left _ (by have := hp.1; omega)))
  have hΓ_dl : Γ.bSize ≤ M_dl := Nat.le_trans hΓ hM_Mdl
  have hmap_sz : ∀ X ∈ L.map (fun A => dlogVec W p (remConst W K p A)), X.maxSz M_dl := by
    intro X hX
    rcases List.mem_map.mp hX with ⟨A, hA, rfl⟩
    exact maxSz_dlogVec_simple (maxSz_remConst (hL A hA) hM K p) hMr1 (by have := hp.1; omega)
  have hmap_z : ∀ X ∈ L.map (fun A => dlogVec W p (remConst W K p A)),
      ZeroAbove Γ X K_p S_dl := by
    intro X hX
    rcases List.mem_map.mp hX with ⟨A, hA, rfl⟩
    exact zeroAbove_dlogVec (Nat.le_trans hΓ hM_Mr) (maxSz_remConst (hL A hA) hM K p) hMr1 hp hpK
  have h0 := zeroAbove_sumVecsW (M := M_dl) (L.map fun A => dlogVec W p (remConst W K p A))
    hΓ_dl hMdl1 hmap_sz hmap_z
  rw [List.length_map] at h0
  exact h0

/-- Uniform cost unit for `prodModPrime` operations at prime `p` and list length `Llen`. -/
def prodPrimeUnit (W Llen p M : Nat) : Nat :=
  let M_p := prodModPrimeSz W Llen p M
  (p + 2) ^ 4 * (Llen + 2) ^ 2 *
    (sumStep W (Llen + 1) (p * addSz W (addSz W (mulSz W (mulSz W M)))) +
      barStep W (barSz W (mulSz W (mulSz W (addSz W (addSz W M_p))))))

/-- Base unit inside `prodPrimeUnit` before the `(p + 2) ^ 4 * (Llen + 2) ^ 2` multiplier. -/
def prodPrimeBase (W Llen p M : Nat) : Nat :=
  let M_p := prodModPrimeSz W Llen p M
  sumStep W (Llen + 1) (p * addSz W (addSz W (mulSz W (mulSz W M)))) +
    barStep W (barSz W (mulSz W (mulSz W (addSz W (addSz W M_p)))))

/-- Helper: `prodModPrimeSz` is monotone in list length `Llen`. -/
theorem prodModPrimeSz_mono_len {W L₁ L₂ p M : Nat} (h : L₁ ≤ L₂) :
    prodModPrimeSz W L₁ p M ≤ prodModPrimeSz W L₂ p M := by
  dsimp only [prodModPrimeSz]
  have hs : sumBound W L₁ (p * addSz W (addSz W (mulSz W (mulSz W M)))) ≤
      sumBound W L₂ (p * addSz W (addSz W (mulSz W (mulSz W M)))) :=
    sumBound_mono h (Nat.le_refl _)
  have he : addSz W (mulSz W (mulSz W (sumBound W L₁ _))) ≤
      addSz W (mulSz W (mulSz W (sumBound W L₂ _))) :=
    addSz_mono (mulSz_mono (mulSz_mono hs))
  have hp : p * addSz W (addSz W (mulSz W (mulSz W (sumBound W L₁ _)))) ≤
      p * addSz W (addSz W (mulSz W (mulSz W (sumBound W L₂ _)))) :=
    Nat.mul_le_mul_left p (addSz_mono he)
  have hz : (L₁ + 1) * addSz W (addSz W (mulSz W (mulSz W M))) ≤
      (L₂ + 1) * addSz W (addSz W (mulSz W (mulSz W M))) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Helper: `powMod (primRoot p) (n % (p - 1)) p = powMod (primRoot p) n p` for every prime `p`. -/
theorem powMod_primRoot_mod {p : Nat} (hp : IsPrime p) (n : Nat) :
    powMod (primRoot p) (n % (p - 1)) p = powMod (primRoot p) n p := by
  have hsp := primRoot_spec hp
  have hp2 := hp.1
  have hdm : (p - 1) * (n / (p - 1)) + n % (p - 1) = n := Nat.div_add_mod n (p - 1)
  have h1 : powMod (primRoot p) ((p - 1) * (n / (p - 1))) p = 1 := by
    rw [← powMod_mul]
    have hflt : powMod (primRoot p) (p - 1) p = 1 := by
      have hne : primRoot p % p ≠ 0 := by rw [Nat.mod_eq_of_lt hsp.2.1]; omega
      exact fermat_little hp hne
    rw [hflt, powMod_eq_pow_mod, Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  have hadd := powMod_add (primRoot p) ((p - 1) * (n / (p - 1))) (n % (p - 1)) p
  rw [hdm, h1, Nat.one_mul, Nat.mod_eq_of_lt (powMod_lt (by omega))] at hadd
  exact hadd.symm

/-- Key modular-product arithmetic identity for `dlog`: for prime `p`, `1 ≤ r < p`, and `e : Nat`,
`powMod (primRoot p) ((dlog p r + e) % (p - 1)) p = (r * powMod (primRoot p) e p) % p`. -/
theorem powMod_primRoot_dlog_add {p r e : Nat} (hp : IsPrime p) (hr1 : 1 ≤ r) (hrp : r < p) :
    powMod (primRoot p) ((dlog p r + e) % (p - 1)) p = (r * powMod (primRoot p) e p) % p := by
  rw [powMod_primRoot_mod hp (dlog p r + e), powMod_add]
  have hne : r % p ≠ 0 := by rw [Nat.mod_eq_of_lt hrp]; omega
  rw [(dlog_spec hp hne).2, Nat.mod_eq_of_lt hrp]

/-- Helper: `orderBound W M ≤ addSz W M`. -/
theorem orderBound_le_addSz (W M : Nat) : orderBound W M ≤ addSz W M := by
  dsimp only [orderBound, addSz]
  have h1 : (W + 1) * (8 * M + 18) ≤ (W + 1) * (16 * (M + 2)) :=
    Nat.mul_le_mul_left (W + 1) (by omega)
  have h2 : (W + 2) * (16 * (M + 2)) = 16 * (W + 2) * (M + 2) := by
    rw [Nat.mul_left_comm (W + 2) 16, Nat.mul_assoc]
  rw [← h2, Nat.succ_mul (W + 1)]
  exact Nat.add_le_add h1 (by omega)

/-- Helper: `M_e ≤ prodModPrimeSz W Llen p M` (`2 ≤ p`). -/
theorem me_le_prodModPrimeSz (W Llen p M : Nat) (hp : 2 ≤ p) :
    let M_r := addSz W (mulSz W (mulSz W M))
    let M_dl := p * addSz W M_r
    let M_sum := sumBound W Llen M_dl
    let M_e := addSz W (mulSz W (mulSz W M_sum))
    M_e ≤ prodModPrimeSz W Llen p M := by
  intro M_r M_dl M_sum M_e
  have h1 : M_e ≤ p * addSz W M_e :=
    Nat.le_trans (le_addSz W M_e).1 (Nat.le_mul_of_pos_left _ (by omega))
  dsimp only [prodModPrimeSz, M_e, M_sum, M_dl, M_r] at h1 ⊢
  omega

/-- Helper: `p * addSz W M_e ≤ prodModPrimeSz W Llen p M`. -/
theorem pow_le_prodModPrimeSz (W Llen p M : Nat) :
    let M_r := addSz W (mulSz W (mulSz W M))
    let M_dl := p * addSz W M_r
    let M_sum := sumBound W Llen M_dl
    let M_e := addSz W (mulSz W (mulSz W M_sum))
    p * addSz W M_e ≤ prodModPrimeSz W Llen p M := by
  intro M_r M_dl M_sum M_e
  dsimp only [prodModPrimeSz, M_e, M_sum, M_dl, M_r]
  omega

/-- Reusable helper: derive `Γ ⊢ ltVec X (constVec W b)` from `FVecEq Γ X (constVec W a) S`
and `a < b < 2 ^ W`. -/
theorem frege_ltVec_of_fveceq_const {W M S U a b : Nat} {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M)
    (hab : a < b) (hbW : b < 2 ^ W)
    (hU : barStep W (barSz W (mulSz W (mulSz W M))) ≤ U) (hSU : S ≤ U)
    (hXeq : FVecEq Γ X (constVec W a) S) :
    FDerives Γ (ltVec X (constVec W b)) ((W + 16) ^ 3 * U) := by
  have hbar_M : barStep W M ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans (le_mulSz W M).1
      (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1))) hU
  have hlt_c : FDerives Γ (ltVec (constVec W a) (constVec W b)) U :=
    (frege_ltVec_constVec_true hΓ hM hab hbW).mono (Nat.le_trans (constCost_le_barStep
      (Nat.le_trans (orderBound_le_addSz W M)
        (Nat.le_trans (addSz_le_mulSz W M) (Nat.le_trans (le_mulSz W _).1
          (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1))))) hU)
  have hcong := frege_ltVec_cong (M := M) hΓ hX (maxSz_mono (maxSz_constVec W a) hM)
    (maxSz_mono (maxSz_constVec W b) hM) (maxSz_mono (maxSz_constVec W b) hM)
    hXeq (fveceq_refl Γ _ hΓ (maxSz_mono (maxSz_constVec W b) hM))
  have hltX := fderives_iff_mpr hcong hlt_c
  refine hltX.mono ?_
  have hrcM : ruleCost M ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hbar_M
  have hrc7 : ruleCost7 (orderBound W M) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W M).1 (le_addSz W _).1)) hbar_M
  have hob_sz : ∀ (Y : BVec W), Y.maxSz M → (ltVec Y (constVec W b)).bSize ≤ orderBound W M :=
    fun Y hY => by
      refine Nat.le_trans (bSize_ltVec_le hY (maxSz_mono (maxSz_constVec W b) hM)) ?_
      dsimp only [orderBound]
      have := Nat.mul_le_mul (show W ≤ W + 1 by omega) (show 6 * M + 9 ≤ 8 * M + 18 by omega)
      omega
  have hsz1 := hob_sz X hX
  have hsz2 := hob_sz (constVec W a) (maxSz_mono (maxSz_constVec W a) hM)
  have hM_ob : M ≤ orderBound W M := (orderBound_bounds W M).1
  have hlin : 40 * (Γ.bSize + (ltVec X (constVec W b)).bSize +
      (ltVec (constVec W a) (constVec W b)).bSize) + 80 ≤ U := by
    have : 40 * (3 * orderBound W M) + 80 ≤ ruleCost7 (orderBound W M) := by dsimp only [ruleCost7]; omega
    omega
  have hW1 : (W + 1) * (S + ruleCost M + ruleCost7 (orderBound W M)) ≤ 4 * (W + 16) * U := by
    have h1 : S + ruleCost M + ruleCost7 (orderBound W M) ≤ 4 * U := by omega
    have h2 := Nat.mul_le_mul (show W + 1 ≤ W + 16 by omega) h1
    rw [Nat.mul_left_comm (W + 16) 4, ← Nat.mul_assoc 4] at h2; exact h2
  have h16_1 : 16 * (W + 16) ≤ (W + 16) ^ 3 :=
    Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega))
  have hU_w : U ≤ (W + 16) * U := Nat.le_mul_of_pos_left U (by omega)
  have htot : 4 * (W + 16) * U + U + U ≤ 16 * (W + 16) * U := by
    have hle := Nat.add_le_add (Nat.add_le_add_left hU_w (4 * (W + 16) * U)) hU_w
    have h16eq : ∀ a b : Nat, 4 * a * b + a * b + a * b ≤ 16 * a * b := by
      intro a b; rw [Nat.mul_assoc 4, Nat.mul_assoc 16]; generalize a * b = x; omega
    exact Nat.le_trans hle (h16eq (W + 16) U)
  have hre : ∀ a b c d : Nat, a + b + c + d = a + b + (c + d) := fun _ _ _ _ => by omega
  rw [hre]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hW1 (Nat.le_refl U)) hlin)
    (Nat.le_trans htot (Nat.mul_le_mul_right U h16_1))

/-- Opaque-unit core of `frege_remConst_constVec`. -/
private theorem frege_remConst_constVec_core {W M K P a U : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (hP : 1 ≤ P) (hPK : P < 2 ^ K)
    (haK : a < 2 ^ K) (hKW : 4 * K + 8 ≤ W)
    (hU_dc : divConstUnit W M (ruleCost M) ≤ U)
    (hU_bar : barStep W (barSz W (mulSz W (mulSz W M))) ≤ U) :
    FVecEq Γ (remConst W K P (constVec W a)) (constVec W (a % P))
      ((W + 16) ^ 70 * U) := by
  have hCa : (constVec W a).maxSz M := maxSz_mono (maxSz_constVec W a) hM
  have hza : ZeroAbove Γ (constVec W a) K (ruleCost M) := zeroAbove_constVec hΓ a K haK
  have hsp := frege_divConst_spec hΓ hCa hM hP hPK hKW hza
  have hm1 := fmodeq_of_remConst hΓ hCa hM hP hPK hKW hza
  have haW : a + a % P < 2 ^ W := by
    have hlt1 : a % P < P := Nat.mod_lt a (by omega)
    have hlt2 : 2 ^ K + 2 ^ K ≤ 2 ^ (K + 1) := by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.le_refl _
    have hlt3 : 2 ^ (K + 1) ≤ 2 ^ W := two_pow_le_two_pow (by omega)
    omega
  have hm2 := fmodeq_const_eq (K := K + 1) hΓ hM
    (Nat.lt_of_lt_of_le haK (two_pow_le_two_pow (by omega)))
    (Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.mod_lt a (by omega)) hPK) (two_pow_le_two_pow (by omega)))
    haW (Nat.mod_mod a P).symm
  let M1 := mulSz W M
  let M2 := addSz W (mulSz W M1)
  have hM_M1 : M ≤ M1 := (le_mulSz W M).1
  have hM1_M2 : M1 ≤ M2 := Nat.le_trans (le_mulSz W M1).1 (le_addSz W _).1
  have hM_M2 : M ≤ M2 := Nat.le_trans hM_M1 hM1_M2
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM hM_M2
  have hΓ2 : Γ.bSize ≤ M2 := Nat.le_trans hΓ hM_M2
  have hR_2 : (remConst W K P (constVec W a)).maxSz M2 := maxSz_remConst hCa hM K P
  have hCa_2 : (constVec W a).maxSz M2 := maxSz_mono hCa hM_M2
  have hCr_2 : (constVec W (a % P)).maxSz M2 := maxSz_mono (maxSz_constVec W _) hM2_1
  have hbarM_U : barStep W M ≤ U :=
    Nat.le_trans (barStep_mono (Nat.le_trans hM_M1 (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1))) hU_bar
  have hrc2_U : ruleCost (addSz W (mulSz W M2)) ≤ U := by
    have h1 : addSz W (mulSz W M2) ≤ addSz W (barSz W (barSz W (mulSz W (mulSz W M)))) := by
      have h2 : mulSz W M2 ≤ barSz W (mulSz W (mulSz W M)) := by
        dsimp only [M1, M2, barSz]
        exact Nat.le_trans (mulSz_mono (le_addSz W _).1) (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
      exact addSz_mono (Nat.le_trans h2 (le_barSz W _).1)
    exact Nat.le_trans (ruleCost_le_barStep h1) hU_bar
  have hbar2_U : barStep W (mulSz W (addSz W M2)) ≤ U := by
    have h1 : mulSz W (addSz W M2) ≤ barSz W (mulSz W (mulSz W M)) := by
      dsimp only [M1, M2, barSz]
      exact Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1
    exact Nat.le_trans (barStep_mono h1) hU_bar
  have h1s := fmodeq_symm hΓ2 hCa_2 hR_2 hM2_1 (Nat.le_refl M2)
    (fmodeq_mono hm1 (Nat.le_refl _) hM1_M2 (Nat.mul_le_mul_left _ hU_dc))
  have h1m : FModEq Γ P (K + 1) M2 (remConst W K P (constVec W a)) (constVec W a) ((W + 16) ^ 39 * U) :=
    fmodeq_mono h1s (Nat.le_refl _) (Nat.le_refl _) (by
      have h1 : 1 ≤ (W + 16) ^ 38 := Nat.pow_pos (by omega)
      have hU38 : U ≤ (W + 16) ^ 38 * U := Nat.le_mul_of_pos_left U h1
      have h16 : 16 * (W + 16) ^ 38 ≤ (W + 16) ^ 39 := bar_16_mul_pow W 38
      have h2 : 2 * (W + 16) ^ 38 * U ≤ (W + 16) ^ 39 * U := Nat.mul_le_mul_right U (by omega)
      have hsum : (W + 16) ^ 38 * U + ruleCost (addSz W (mulSz W M2)) ≤ 2 * (W + 16) ^ 38 * U := by
        rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_trans hrc2_U hU38) _
      exact Nat.le_trans hsum h2)
  have h2m : FModEq Γ P (K + 1) M2 (constVec W a) (constVec W (a % P)) ((W + 16) ^ 39 * U) :=
    fmodeq_mono hm2 (Nat.le_refl _) hM2_1 (Nat.le_trans (Nat.mul_le_mul_left _ hbarM_U)
      (Nat.mul_le_mul_right U (bar_pow_le (by omega))))
  have htr := fmodeq_trans hΓ2 hR_2 hCa_2 hCr_2 hM2_1 h1m h2m
  let M3 := addSz W M2
  have hM2_M3 : M2 ≤ M3 := (le_addSz W M2).1
  have htrm : FModEq Γ P (K + 2) M3 (remConst W K P (constVec W a)) (constVec W (a % P))
      ((W + 16) ^ 48 * U) := by
    refine fmodeq_mono htr (Nat.le_refl _) (Nat.le_refl _) ?_
    have hU39 : U ≤ (W + 16) ^ 39 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have hinner : (W + 16) ^ 39 * U + barStep W (mulSz W M3) ≤ 2 * (W + 16) ^ 39 * U := by
      rw [Nat.two_mul, Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_trans hbar2_U hU39) _
    have hre : (W + 16) ^ 8 * (2 * (W + 16) ^ 39 * U) = 2 * (W + 16) ^ 47 * U := by
      rw [← Nat.mul_assoc ((W + 16) ^ 8), Nat.mul_left_comm ((W + 16) ^ 8) 2, ← Nat.pow_add]
    have h16 : 16 * (W + 16) ^ 47 ≤ (W + 16) ^ 48 := bar_16_mul_pow W 47
    exact Nat.le_trans (Nat.mul_le_mul_left _ hinner) (by rw [hre]; exact Nat.mul_le_mul_right U (by omega))
  have hPW : P < 2 ^ W := Nat.lt_of_lt_of_le hPK (two_pow_le_two_pow (by omega))
  have hlt_r : FDerives Γ (ltVec (constVec W (a % P)) (constVec W P)) ((W + 16) ^ 36 * U) := by
    have hraw := frege_ltVec_constVec_true hΓ hM (Nat.mod_lt a (by omega)) hPW
    have hob : orderBound W M ≤ barSz W (barSz W (mulSz W (mulSz W M))) :=
      Nat.le_trans (orderBound_le_addSz W M)
        (Nat.le_trans (addSz_le_mulSz W M) (Nat.le_trans (le_mulSz W _).1
          (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)))
    exact hraw.mono (Nat.le_trans (constCost_le_barStep hob)
      (Nat.le_trans hU_bar (Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega)))))
  have huniq := fmodeq_unique_lt (M := M3) (Nat.le_trans hΓ2 hM2_M3)
    (maxSz_mono hR_2 hM2_M3) (maxSz_mono hCr_2 hM2_M3) (Nat.le_trans hM2_1 hM2_M3)
    (Nat.lt_of_lt_of_le hPK (two_pow_le_two_pow (by omega))) (by omega)
    (hsp.2.2.1.mono (Nat.mul_le_mul_left _ hU_dc)) hlt_r htrm
  refine fveceq_mono huniq ?_
  have hM3_bar : mulSz W (addSz W (addSz W (addSz W M3))) ≤ barSz W (barSz W (mulSz W (mulSz W M))) := by
    have hM3_in : M3 ≤ barSz W (mulSz W (mulSz W M)) := by
      dsimp only [M1, M2, M3, barSz]
      exact Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1 (le_mulSz W _).1)
    dsimp only [barSz]
    exact Nat.le_trans (mulSz_mono (addSz3_le_mulSz W M3))
      (Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans hM3_in
        (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))) (le_mulSz W _).1)
  have hring3 : ringStep W (mulSz W (addSz W (addSz W (addSz W M3)))) ≤ U :=
    Nat.le_trans (ringStep_le_barStep hM3_bar) hU_bar
  have hrcM3 : ruleCost M3 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (Nat.le_trans (le_addSz W M3).1
      (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_addSz W _).1
        (Nat.le_trans (le_mulSz W _).1 hM3_bar)))) (le_addSz W _).1)) hU_bar
  have hrcAM3 : ruleCost (addSz W (mulSz W M3)) ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (addSz_mono (mulSz_mono
      (Nat.le_trans (le_addSz W M3).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1))))
      (addSz_mono hM3_bar))) hU_bar
  have hvsM3 : vecStep W (mulSz W M3) ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_mono
      (Nat.le_trans (le_addSz W M3).1 (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))
      (Nat.le_trans hM3_bar (le_addSz W _).1))) hU_bar
  let q := W + 16
  have hU48 : U ≤ q ^ 48 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
  have h36_48 : q ^ 36 * U ≤ q ^ 48 * U := Nat.mul_le_mul_right U (bar_pow_le (by omega))
  have hinner : (q ^ 48 * U + ruleCost M3) + q ^ 36 * U +
      (q ^ 48 * U + 2 * vecStep W (mulSz W M3) + 2 * ruleCost (addSz W (mulSz W M3))) +
      ringStep W (mulSz W (addSz W (addSz W (addSz W M3)))) ≤ 10 * q ^ 48 * U := by
    have h1 : ruleCost M3 ≤ q ^ 48 * U := Nat.le_trans hrcM3 hU48
    have h2 : vecStep W (mulSz W M3) ≤ q ^ 48 * U := Nat.le_trans hvsM3 hU48
    have h3 : ruleCost (addSz W (mulSz W M3)) ≤ q ^ 48 * U := Nat.le_trans hrcAM3 hU48
    have h4 : ringStep W (mulSz W (addSz W (addSz W (addSz W M3)))) ≤ q ^ 48 * U :=
      Nat.le_trans hring3 hU48
    have h10 : ∀ x : Nat, (x + x) + x + (x + 2 * x + 2 * x) + x = 9 * x := fun _ => by omega
    have hle := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1 (q ^ 48 * U)) h36_48)
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h2) (q ^ 48 * U))
        (Nat.mul_le_mul_left 2 h3))) h4
    rw [h10] at hle
    exact Nat.le_trans hle (by rw [Nat.mul_assoc 10]; exact Nat.mul_le_mul_right _ (by omega))
  exact Nat.le_trans (Nat.mul_le_mul_left (q ^ 6) (Nat.mul_le_mul_left (100 * q ^ 9) hinner))
    (Nat.le_trans (mul_p6_100p9_10 W 48 U) (Nat.mul_le_mul_right U (bar_pow_le (by omega))))

/-- Helper: `remConst W K P (constVec W a) = constVec W (a % P)` whenever `a < 2 ^ K`, `1 ≤ P < 2 ^ K`,
and `4 * K + 8 ≤ W`. -/
theorem frege_remConst_constVec {W M K P a : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (hP : 1 ≤ P) (hPK : P < 2 ^ K)
    (haK : a < 2 ^ K) (hKW : 4 * K + 8 ≤ W) :
    FVecEq Γ (remConst W K P (constVec W a)) (constVec W (a % P))
      ((W + 16) ^ 70 * divConstUnit W M (ruleCost M)) :=
  frege_remConst_constVec_core hΓ hM hP hPK haK hKW (Nat.le_refl _) (Nat.le_add_left _ _)

/-- Opaque-unit core of `frege_dlogSumVec_divSpec`. -/
private def frege_dlogSumVec_divSpec_core {W M M_p B0 K K_p K_e p : Nat} {Γ : BForm} (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e)
    (hKpKe : K_p + L.length ≤ K_e) (hKeW : 4 * K_e + 8 ≤ W)
    (hMe_Mp : addSz W (mulSz W (mulSz W (sumBound W L.length (p * addSz W (addSz W (mulSz W (mulSz W M))))))) ≤ M_p)
    (hbar_B0 : barStep W (barSz W (mulSz W (mulSz W (addSz W (addSz W M_p))))) ≤ B0)
    (hsum_B0 : sumStep W L.length (p * addSz W (addSz W (mulSz W (mulSz W M)))) ≤ B0) :
    let M_r := addSz W (mulSz W (mulSz W M))
    let M_dl := p * addSz W M_r
    let M_sum := sumBound W L.length M_dl
    let E := remConst W K_e (p - 1) (dlogSumVec W K p L)
    PProd (FDerives Γ (ltVec E (constVec W (p - 1)))
      ((W + 16) ^ 40 * (p + 2) * (L.length + 2) * B0))
      (FModEq Γ (p - 1) (K_e + 1) (mulSz W M_sum) (dlogSumVec W K p L) E
        ((W + 16) ^ 42 * (p + 2) * (L.length + 2) * B0)) := by
  intro M_r M_dl M_sum E
  let M_e := addSz W (mulSz W (mulSz W M_sum))
  let M_top2 := addSz W (addSz W M_p)
  have hp2 := hp.1
  have hMr1 : 1 ≤ M_r := (le_addSz W _).2
  have hMdl1 : 1 ≤ M_dl := Nat.mul_pos (by omega) (le_addSz W M_r).2
  have hMsum1 : 1 ≤ M_sum := Nat.le_trans hMdl1 (le_sumBound W L.length M_dl)
  have hM_Mr : M ≤ M_r := Nat.le_trans (le_mulSz W M).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
  have hMr_Mdl : M_r ≤ M_dl := Nat.le_trans (le_addSz W M_r).1 (Nat.le_mul_of_pos_left _ (by omega))
  have hMdl_Msum : M_dl ≤ M_sum := le_sumBound W L.length M_dl
  have hMsum_Me : M_sum ≤ M_e :=
    Nat.le_trans (le_mulSz W M_sum).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
  have hMp_top2 : M_p ≤ M_top2 := Nat.le_trans (le_addSz W M_p).1 (le_addSz W _).1
  have hMsum_top2 : M_sum ≤ M_top2 := Nat.le_trans hMsum_Me (Nat.le_trans hMe_Mp hMp_top2)
  have hΓ_sum : Γ.bSize ≤ M_sum := Nat.le_trans hΓ (Nat.le_trans hM_Mr (Nat.le_trans hMr_Mdl hMdl_Msum))
  have hdsum_sz : (dlogSumVec W K p L).maxSz M_sum :=
    maxSz_sumVecsW_le_sumBound hMdl1 (by rw [List.length_map]; omega)
      (fun X hX => by
        rcases List.mem_map.mp hX with ⟨A, hA, rfl⟩
        exact maxSz_dlogVec_simple (maxSz_remConst (hL A hA) hM K p) hMr1 (by omega))
  have hbar_sum : barStep W (addSz W (addSz W M_sum)) ≤ B0 := by
    have h1 : addSz W (addSz W M_sum) ≤ M_top2 :=
      Nat.le_trans (addSz_mono (Nat.le_trans (addSz_le_mulSz W M_sum) (le_mulSz W _).1))
        (Nat.le_trans hMe_Mp hMp_top2)
    exact Nat.le_trans (barStep_mono (Nat.le_trans h1 (Nat.le_trans (le_mulSz W M_top2).1
      (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1)))) hbar_B0
  have hrc_dl : ruleCost (p * (2 * addSz W M_r + 4)) ≤ B0 := by
    have h1 : p * (2 * addSz W M_r + 4) ≤ 6 * M_dl := by
      have h1_a : 1 ≤ addSz W M_r := (le_addSz W M_r).2
      have h2 := Nat.mul_le_mul_left p (show 2 * addSz W M_r + 4 ≤ 6 * addSz W M_r by omega)
      rw [Nat.mul_left_comm p 6] at h2; exact h2
    have h2 : 6 * M_dl ≤ addSz W M_sum := by
      dsimp only [addSz]
      have := Nat.mul_le_mul_right (M_sum + 2) (show 16 ≤ 16 * (W + 2) by omega)
      omega
    exact Nat.le_trans (ruleCost_le_barStep (Nat.le_trans h1 (Nat.le_trans h2
      (addSz_mono (Nat.le_trans hMsum_top2 (Nat.le_trans (le_mulSz W M_top2).1
        (Nat.le_trans (le_mulSz W _).1
          (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)))))))) hbar_B0
  have hS0 : ZeroAbove Γ (dlogSumVec W K p L) K_e
      ((W + 16) ^ 3 * (L.length + 1) * ((p + 2) * B0)) := by
    refine zeroAbove_mono (zeroAbove_dlogSumVec (K := K) L hΓ hL hM hp hpKp) hKpKe ?_
    have hinner : p * ruleCost (p * (2 * addSz W M_r + 4)) + sumStep W L.length M_dl +
        barStep W (addSz W (addSz W M_sum)) ≤ (p + 2) * B0 := by
      have h1 : p * ruleCost (p * (2 * addSz W M_r + 4)) ≤ p * B0 := Nat.mul_le_mul_left p hrc_dl
      rw [Nat.add_mul p 2 B0, Nat.two_mul B0, ← Nat.add_assoc]
      exact Nat.add_le_add (Nat.add_le_add h1 hsum_B0) hbar_sum
    exact Nat.mul_le_mul_left _ hinner
  have hsp := frege_divConst_spec hΓ_sum hdsum_sz hMsum1 (by omega : 1 ≤ p - 1)
    (by omega : p - 1 < 2 ^ K_e) hKeW hS0
  have hmod := fmodeq_of_remConst hΓ_sum hdsum_sz hMsum1 (by omega : 1 ≤ p - 1)
    (by omega : p - 1 < 2 ^ K_e) hKeW hS0
  have hdiv_le : divConstUnit W M_sum ((W + 16) ^ 3 * (L.length + 1) * ((p + 2) * B0)) ≤
      (W + 16) ^ 4 * (p + 2) * (L.length + 2) * B0 := by
    dsimp only [divConstUnit]
    have hbar_ms : barStep W (barSz W (mulSz W (mulSz W M_sum))) ≤ B0 :=
      Nat.le_trans (barStep_mono (barSz_mono (mulSz_mono (mulSz_mono hMsum_top2)))) hbar_B0
    have h1 : (W + 16) ^ 3 * (L.length + 1) * ((p + 2) * B0) ≤
        (W + 16) ^ 3 * (p + 2) * (L.length + 2) * B0 := by
      have hre : (W + 16) ^ 3 * (L.length + 1) * ((p + 2) * B0) =
          (W + 16) ^ 3 * (p + 2) * (L.length + 1) * B0 := by
        rw [← Nat.mul_assoc, Nat.mul_assoc ((W + 16) ^ 3), Nat.mul_comm (L.length + 1) (p + 2),
            ← Nat.mul_assoc ((W + 16) ^ 3)]
      rw [hre]; exact Nat.mul_le_mul_right B0 (Nat.mul_le_mul_left _ (by omega))
    have h2 : B0 ≤ (W + 16) ^ 3 * (p + 2) * (L.length + 2) * B0 :=
      Nat.le_mul_of_pos_left B0 (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)) (by omega))
    have h16 : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 4 := bar_16_mul_pow W 3
    have h2m : 2 * ((W + 16) ^ 3 * (p + 2) * (L.length + 2) * B0) ≤
        (W + 16) ^ 4 * (p + 2) * (L.length + 2) * B0 := by
      rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
      exact Nat.mul_le_mul_right B0 (Nat.mul_le_mul_right (L.length + 2)
        (Nat.mul_le_mul_right (p + 2) (by omega)))
    omega
  refine ⟨hsp.2.2.1.mono ?_, fmodeq_mono hmod (Nat.le_refl _) (Nat.le_refl _) ?_⟩
  · refine Nat.le_trans (Nat.mul_le_mul_left _ hdiv_le) ?_
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add]
    exact Nat.le_refl _
  · refine Nat.le_trans (Nat.mul_le_mul_left _ hdiv_le) ?_
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add]
    exact Nat.le_refl _

/-- Folded division specification for `dlogSumVec W K p L` reduced modulo `p - 1`. -/
def frege_dlogSumVec_divSpec {W M K K_p K_e p : Nat} {Γ : BForm} (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e)
    (hKpKe : K_p + L.length ≤ K_e) (hKeW : 4 * K_e + 8 ≤ W) :
    let B0 := prodPrimeBase W L.length p M
    let M_r := addSz W (mulSz W (mulSz W M))
    let M_dl := p * addSz W M_r
    let M_sum := sumBound W L.length M_dl
    let E := remConst W K_e (p - 1) (dlogSumVec W K p L)
    PProd (FDerives Γ (ltVec E (constVec W (p - 1)))
      ((W + 16) ^ 40 * (p + 2) * (L.length + 2) * B0))
      (FModEq Γ (p - 1) (K_e + 1) (mulSz W M_sum) (dlogSumVec W K p L) E
        ((W + 16) ^ 42 * (p + 2) * (L.length + 2) * B0)) :=
  frege_dlogSumVec_divSpec_core (M_p := prodModPrimeSz W L.length p M) (B0 := prodPrimeBase W L.length p M)
    L hΓ hL hM hp hpKp hpKe hKpKe hKeW
    (me_le_prodModPrimeSz W L.length p M hp.1)
    (Nat.le_add_left _ _)
    (Nat.le_trans (sumStep_mono (by omega) (Nat.le_refl _)) (Nat.le_add_right _ _))

/-- Opaque-unit core of `frege_prodModPrime_lt`. -/
private theorem frege_prodModPrime_lt_core {W M M_p B0 U K K_p K_e p : Nat} {Γ : BForm} (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e)
    (hKpKe : K_p + L.length ≤ K_e) (hKeW : 4 * K_e + 8 ≤ W)
    (hMp_eq : prodModPrimeSz W L.length p M ≤ M_p)
    (hB0_eq : prodPrimeBase W L.length p M ≤ B0)
    (hbar_B0 : barStep W (barSz W (mulSz W (mulSz W (addSz W (addSz W M_p))))) ≤ B0)
    (hfac_U : (p + 2) ^ 3 * (L.length + 2) * B0 ≤ U)
    (hB0_U : B0 ≤ U) :
    FDerives Γ (ltVec (prodModPrime W K K_e p L) (constVec W p)) ((W + 16) ^ 44 * U) ∧
    ZeroAbove Γ (prodModPrime W K K_e p L) K_p ((W + 16) ^ 45 * U) := by
  let M_r := addSz W (mulSz W (mulSz W M))
  let M_dl := p * addSz W M_r
  let M_sum := sumBound W L.length M_dl
  let M_e := addSz W (mulSz W (mulSz W M_sum))
  let M_top := addSz W M_p
  let M_top2 := addSz W M_top
  let E := remConst W K_e (p - 1) (dlogSumVec W K p L)
  let Z := hasZeroMod W K p L
  let P := prodModPrime W K K_e p L
  have hp2 := hp.1
  have hMr1 : 1 ≤ M_r := (le_addSz W _).2
  have hMdl1 : 1 ≤ M_dl := Nat.mul_pos (by omega) (le_addSz W M_r).2
  have hMsum1 : 1 ≤ M_sum := Nat.le_trans hMdl1 (le_sumBound W L.length M_dl)
  have hMe1 : 1 ≤ M_e := (le_addSz W _).2
  have hM_Mr : M ≤ M_r := Nat.le_trans (le_mulSz W M).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
  have hMr_Mdl : M_r ≤ M_dl := Nat.le_trans (le_addSz W M_r).1 (Nat.le_mul_of_pos_left _ (by omega))
  have hMdl_Msum : M_dl ≤ M_sum := le_sumBound W L.length M_dl
  have hMsum_Me : M_sum ≤ M_e :=
    Nat.le_trans (le_mulSz W M_sum).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
  have hMe_Mp : M_e ≤ M_p := Nat.le_trans (me_le_prodModPrimeSz W L.length p M hp2) hMp_eq
  have hMp_top : M_p ≤ M_top := (le_addSz W M_p).1
  have htop_top2 : M_top ≤ M_top2 := (le_addSz W M_top).1
  have hM_Mp : M ≤ M_p :=
    Nat.le_trans hM_Mr (Nat.le_trans hMr_Mdl (Nat.le_trans hMdl_Msum (Nat.le_trans hMsum_Me hMe_Mp)))
  have hMp1 : 1 ≤ M_p := Nat.le_trans hM hM_Mp
  have htop1 : 1 ≤ M_top := Nat.le_trans hMp1 hMp_top
  have htop2_1 : 1 ≤ M_top2 := Nat.le_trans htop1 htop_top2
  have hZ_Mp : Z.bSize ≤ M_p := by
    have h1 := bSize_hasZeroMod_le hL hM K p
    have h2 : (L.length + 1) * addSz W M_r ≤ prodModPrimeSz W L.length p M := by
      dsimp only [prodModPrimeSz, M_r]; omega
    exact Nat.le_trans h1 (Nat.le_trans h2 hMp_eq)
  have hP_Mp : P.maxSz M_p := maxSz_mono (maxSz_prodModPrime hL hM K K_e (by omega)) hMp_eq
  have hdsum_sz : (dlogSumVec W K p L).maxSz M_sum :=
    maxSz_sumVecsW_le_sumBound hMdl1 (by rw [List.length_map]; omega)
      (fun X hX => by
        rcases List.mem_map.mp hX with ⟨A, hA, rfl⟩
        exact maxSz_dlogVec_simple (maxSz_remConst (hL A hA) hM K p) hMr1 (by omega))
  have hE_Me : E.maxSz M_e := maxSz_remConst hdsum_sz hMsum1 K_e (p - 1)
  have hPow_Mp : (powPrimVec W p E).maxSz M_p :=
    maxSz_mono (maxSz_powPrimVec_simple (p := p) hE_Me hMe1 (by omega))
      (Nat.le_trans (pow_le_prodModPrimeSz W L.length p M) hMp_eq)
  have hbar_top2_B0 : barStep W M_top2 ≤ B0 :=
    Nat.le_trans (barStep_mono (Nat.le_trans (le_mulSz W M_top2).1
      (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1))) hbar_B0
  have hbar_top_B0 : barStep W M_top ≤ B0 := Nat.le_trans (barStep_mono htop_top2) hbar_top2_B0
  have hbar_Mp_B0 : barStep W M_p ≤ B0 := Nat.le_trans (barStep_mono hMp_top) hbar_top_B0
  have hpW : p < 2 ^ W := Nat.lt_of_lt_of_le hpKe (two_pow_le_two_pow (by omega))
  have hΓZ_top : (BForm.and Γ Z).bSize ≤ M_top := by
    have h1 : Γ.bSize ≤ M_p := Nat.le_trans hΓ hM_Mp
    dsimp only [M_top, addSz, BForm.bSize]
    have : 16 * 2 * (M_p + 2) ≤ 16 * (W + 2) * (M_p + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (by omega))
    omega
  have hΓnZ_top : (BForm.and Γ (.neg Z)).bSize ≤ M_top := by
    have h1 : Γ.bSize ≤ M_p := Nat.le_trans hΓ hM_Mp
    dsimp only [M_top, addSz, BForm.bSize]
    have : 16 * 2 * (M_p + 2) ≤ 16 * (W + 2) * (M_p + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (by omega))
    omega
  -- Branch 1: under `Γ ∧ Z`, `P = zeroVec W < constVec W p`.
  have hbr1 : FDerives (.and Γ Z) (ltVec P (constVec W p)) ((W + 16) ^ 4 * B0) := by
    have hZ_self : FDerives (.and Γ Z) Z B0 :=
      fderives_andER_u (Nat.le_trans hΓ hM_Mp) hZ_Mp hbar_Mp_B0
    have hP0 := fveceq_iteVec_true (M := M_top) hΓZ_top (Nat.le_trans hZ_Mp hMp_top)
      (maxSz_mono (maxSz_zeroVec W) htop1) (maxSz_mono hPow_Mp hMp_top) hZ_self
    have hrc_top : ruleCost M_top ≤ B0 :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1)) hbar_top_B0
    have hP0' : FVecEq (.and Γ Z) P (constVec W 0) (2 * B0) := by
      rw [constVec_zero_eq_zeroVec]
      exact fveceq_mono hP0 (Nat.le_trans (Nat.add_le_add_left hrc_top B0) (by rw [Nat.two_mul]; exact Nat.le_refl _))
    have hraw := frege_ltVec_of_fveceq_const (M := M_top) (U := 2 * B0) hΓZ_top
      (maxSz_mono hP_Mp hMp_top) htop1 (by omega : 0 < p) hpW
      (Nat.le_trans (barStep_mono (barSz_mono (mulSz_mono (mulSz_mono htop_top2))))
        (Nat.le_trans hbar_B0 (by omega))) (Nat.le_refl _) hP0'
    refine hraw.mono ?_
    rw [Nat.mul_left_comm ((W + 16) ^ 3) 2, ← Nat.mul_assoc 2]
    have h16 : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 4 := bar_16_mul_pow W 3
    exact Nat.mul_le_mul_right B0 (by omega)
  -- Branch 2: under `Γ ∧ ¬ Z`, `P = powPrimVec W p E`, and `E < p - 1`, so case split on `e < p - 1`!
  have hbr2 : FDerives (.and Γ (.neg Z)) (ltVec P (constVec W p))
      ((W + 16) ^ 42 * (p + 2) ^ 3 * (L.length + 2) * B0) := by
    have hnZ_top : (BForm.neg Z).bSize ≤ M_top := by
      dsimp only [M_top, addSz, BForm.bSize]
      have : 16 * 2 * (M_p + 2) ≤ 16 * (W + 2) * (M_p + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (by omega))
      omega
    have hnZ_self : FDerives (.and Γ (.neg Z)) (.neg Z) B0 :=
      fderives_andER_u (Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top)) hnZ_top hbar_top_B0
    have hPpow := fveceq_iteVec_false (M := M_top) hΓnZ_top (Nat.le_trans hZ_Mp hMp_top)
      (maxSz_mono (maxSz_zeroVec W) htop1) (maxSz_mono hPow_Mp hMp_top) hnZ_self
    have hrc_top : ruleCost M_top ≤ B0 :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1)) hbar_top_B0
    have hltE0 := (frege_dlogSumVec_divSpec (K := K) L hΓ hL hM hp hpKp hpKe hKpKe hKeW).1.mono
      (Nat.mul_le_mul_left _ hB0_eq)
    have hltE_sz : (ltVec E (constVec W (p - 1))).bSize ≤ M_top := by
      have h1 := bSize_ltVec_le (maxSz_mono hE_Me hMe_Mp) (maxSz_mono (maxSz_constVec W (p - 1)) hMp1)
      dsimp only [M_top, addSz]
      have hW : W * (6 * M_p + 9) ≤ W * (16 * (M_p + 2)) := Nat.mul_le_mul_left W (by omega)
      have hre : 16 * (W + 2) * (M_p + 2) = W * (16 * (M_p + 2)) + 2 * (16 * (M_p + 2)) := by
        rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
      omega
    have hltE := fderives_weaken_andL (M := M_top) (U := B0)
      (Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top)) hnZ_top hltE_sz hbar_top_B0 hltE0
    have hltP_sz : (ltVec P (constVec W p)).bSize ≤ M_top := by
      have h1 := bSize_ltVec_le hP_Mp (maxSz_mono (maxSz_constVec W p) hMp1)
      dsimp only [M_top, addSz]
      have hW : W * (6 * M_p + 9) ≤ W * (16 * (M_p + 2)) := Nat.mul_le_mul_left W (by omega)
      have hre : 16 * (W + 2) * (M_p + 2) = W * (16 * (M_p + 2)) + 2 * (16 * (M_p + 2)) := by
        rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
      omega
    have hbranch : ∀ e < p - 1,
        FDerives (.and (.and Γ (.neg Z)) (eqVec E (constVec W e))) (ltVec P (constVec W p))
          ((W + 16) ^ 8 * (p + 2) ^ 2 * B0) := by
      intro e he
      have hhit := frege_powPrimVec_hit (M := M_top) hΓnZ_top
        (maxSz_mono hE_Me (Nat.le_trans hMe_Mp hMp_top)) htop1 he hpW
      have heqE_sz : (eqVec E (constVec W e)).bSize ≤ M_top := by
        have h1 := bSize_eqVec_le (maxSz_mono hE_Me hMe_Mp) (maxSz_mono (maxSz_constVec W e) hMp1)
        dsimp only [M_top, addSz]
        have hW : W * (4 * M_p + 4) ≤ W * (16 * (M_p + 2)) := Nat.mul_le_mul_left W (by omega)
        have hre : 16 * (W + 2) * (M_p + 2) = W * (16 * (M_p + 2)) + 2 * (16 * (M_p + 2)) := by
          rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
        omega
      have hΓe_sz : (BForm.and (.and Γ (.neg Z)) (eqVec E (constVec W e))).bSize ≤ M_top2 := by
        dsimp only [M_top2, addSz, BForm.bSize]
        have : 16 * 2 * (M_top + 2) ≤ 16 * (W + 2) * (M_top + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (by omega))
        omega
      have hPpow_e := fveceq_weaken_andL (M := M_top) (U := B0) hΓnZ_top heqE_sz
        (maxSz_mono hP_Mp hMp_top) (maxSz_mono hPow_Mp hMp_top) hbar_top2_B0 hPpow
      have hP_const := fveceq_trans (M := M_top2) hΓe_sz
        (maxSz_mono hP_Mp (Nat.le_trans hMp_top htop_top2))
        (maxSz_mono hPow_Mp (Nat.le_trans hMp_top htop_top2))
        (maxSz_mono (maxSz_constVec W _) htop2_1) hPpow_e hhit
      have hrc7_top : ruleCost7 (orderBound W M_top) ≤ B0 :=
        Nat.le_trans (ruleCost7_orderBound_le_barStep
          (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1)) hbar_top_B0
      have hrc_top2 : ruleCost M_top2 ≤ B0 :=
        Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_top2).1 (le_addSz W _).1)) hbar_top2_B0
      have hrc7_top2 : ruleCost7 (orderBound W M_top2) ≤ B0 :=
        Nat.le_trans (ruleCost7_orderBound_le_barStep
          (Nat.le_trans (le_barSz W M_top2).1 (le_addSz W _).1)) hbar_top2_B0
      have hhit_le := selectHit_bound_core (p := p) hrc7_top hrc_top2 hrc7_top2
      have hP_const_le : FVecEq (.and (.and Γ (.neg Z)) (eqVec E (constVec W e))) P
          (constVec W (powMod (primRoot p) e p)) ((W + 16) ^ 4 * (p + 2) ^ 2 * B0) := by
        refine fveceq_mono hP_const ?_
        have h16_2 : 16 * (W + 16) ^ 2 ≤ (W + 16) ^ 4 :=
          Nat.le_trans (bar_16_mul_pow W 2) (bar_pow_le (by omega))
        have hB0_le : B0 ≤ (W + 16) ^ 2 * (p + 2) ^ 2 * B0 :=
          Nat.le_mul_of_pos_left B0 (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
        have hL_le : B0 + ruleCost M_top + B0 ≤ 3 * ((W + 16) ^ 2 * (p + 2) ^ 2 * B0) := by
          have h1 := Nat.add_le_add (Nat.add_le_add hB0_le (Nat.le_trans hrc_top hB0_le)) hB0_le
          have h3eq : ∀ x : Nat, x + x + x = 3 * x := fun _ => by omega
          exact Nat.le_trans h1 (Nat.le_of_eq (h3eq _))
        have hR_le : ruleCost M_top2 ≤ (W + 16) ^ 2 * (p + 2) ^ 2 * B0 := Nat.le_trans hrc_top2 hB0_le
        have hle := Nat.add_le_add (Nat.add_le_add hL_le hhit_le) hR_le
        have h10eq : ∀ x : Nat, 3 * x + 6 * x + x = 10 * x := fun _ => by omega
        rw [Nat.mul_assoc 6 ((W + 16) ^ 2), Nat.mul_assoc 6] at hle
        exact Nat.le_trans hle (by
          rw [h10eq, ← Nat.mul_assoc 10, ← Nat.mul_assoc 10]
          exact Nat.mul_le_mul_right B0 (Nat.mul_le_mul_right ((p + 2) ^ 2) (by omega)))
      have hlt_raw := frege_ltVec_of_fveceq_const (M := M_top2)
        (U := (W + 16) ^ 4 * (p + 2) ^ 2 * B0) hΓe_sz
        (maxSz_mono hP_Mp (Nat.le_trans hMp_top htop_top2)) htop2_1
        (powMod_lt (by omega)) hpW
        (Nat.le_trans hbar_B0
          (Nat.le_mul_of_pos_left B0 (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))))
        (Nat.le_refl _) hP_const_le
      refine hlt_raw.mono ?_
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add]
      exact Nat.mul_le_mul_right B0 (Nat.mul_le_mul_right ((p + 2) ^ 2) (bar_pow_le (by omega)))
    have hcs := frege_caseSplit_lt_range (M := M_top) hΓnZ_top
      (maxSz_mono hE_Me (Nat.le_trans hMe_Mp hMp_top)) hltP_sz htop1 (by omega : p - 1 < 2 ^ W)
      hltE hbranch
    refine hcs.mono ?_
    have hrc7_top : ruleCost7 (orderBound W M_top) ≤ B0 :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep
        (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1)) hbar_top_B0
    have h200 : 200 * (W + 4) ^ 3 * ruleCost7 (orderBound W M_top) ≤ (W + 16) ^ 8 * (p + 2) ^ 2 * B0 := by
      have h1 : 200 * (W + 4) ^ 3 ≤ (W + 16) ^ 8 := by
        have ha : (W + 4) ^ 3 ≤ (W + 16) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hb : 16 * (W + 16) ^ 3 ≤ (W + 16) ^ 4 := bar_16_mul_pow W 3
        have hc : 16 * (W + 16) ^ 4 ≤ (W + 16) ^ 5 := bar_16_mul_pow W 4
        have hd : 200 * (W + 4) ^ 3 ≤ 16 * (16 * (W + 16) ^ 3) := by omega
        exact Nat.le_trans hd (Nat.le_trans (Nat.mul_le_mul_left 16 hb) (Nat.le_trans hc (bar_pow_le (by omega))))
      exact Nat.le_trans (Nat.mul_le_mul h1 hrc7_top)
        (Nat.mul_le_mul_right B0 (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
    have hstep1 : (p - 1 + 2) * ((W + 16) ^ 8 * (p + 2) ^ 2 * B0 +
        200 * (W + 4) ^ 3 * ruleCost7 (orderBound W M_top)) ≤
        2 * (W + 16) ^ 8 * (p + 2) ^ 3 * B0 := by
      have hsum : (W + 16) ^ 8 * (p + 2) ^ 2 * B0 + 200 * (W + 4) ^ 3 * ruleCost7 (orderBound W M_top) ≤
          2 * ((W + 16) ^ 8 * (p + 2) ^ 2 * B0) := by omega
      have hp_le : p - 1 + 2 ≤ p + 2 := by omega
      refine Nat.le_trans (Nat.mul_le_mul hp_le hsum) ?_
      have hre : (p + 2) * (2 * ((W + 16) ^ 8 * (p + 2) ^ 2 * B0)) =
          2 * (W + 16) ^ 8 * (p + 2) ^ 3 * B0 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ (p + 2) 2]
        calc (p + 2) * (2 * ((W + 16) ^ 8 * (p + 2) ^ 2 * B0))
            = 2 * ((p + 2) * ((W + 16) ^ 8 * (p + 2) ^ 2 * B0)) := by rw [Nat.mul_left_comm]
          _ = 2 * ((W + 16) ^ 8 * ((p + 2) ^ 2 * (p + 2)) * B0) := by
              congr 1; rw [← Nat.mul_assoc (p + 2), Nat.mul_left_comm (p + 2) ((W + 16) ^ 8),
                Nat.mul_comm (p + 2) ((p + 2) ^ 2), ← Nat.mul_assoc ((W + 16) ^ 8)]
          _ = 2 * (W + 16) ^ 8 * ((p + 2) ^ 2 * (p + 2)) * B0 := by
              rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
      rw [hre]; exact Nat.le_refl _
    have h40_le : (W + 16) ^ 40 * (p + 2) * (L.length + 2) * B0 + B0 ≤
        2 * (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 := by
      have hp13 : p + 2 ≤ (p + 2) ^ 3 := by
        rw [show (3 : Nat) = 1 + 2 from rfl, Nat.pow_add, Nat.pow_one]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have ha : (W + 16) ^ 40 * (p + 2) * (L.length + 2) * B0 ≤
          (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 :=
        Nat.mul_le_mul_right B0 (Nat.mul_le_mul_right (L.length + 2) (Nat.mul_le_mul_left _ hp13))
      have hb : B0 ≤ (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 :=
        Nat.le_mul_of_pos_left B0
          (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (by omega))
      have hre : 2 * (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 =
          (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 +
          (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 := by
        rw [Nat.two_mul]; repeat rw [Nat.add_mul]
      omega
    have h8_40 : 2 * (W + 16) ^ 8 * (p + 2) ^ 3 * B0 ≤
        2 * (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 := by
      have ha : (W + 16) ^ 8 ≤ (W + 16) ^ 40 := bar_pow_le (by omega)
      have hb : 2 * (W + 16) ^ 8 * (p + 2) ^ 3 ≤ 2 * (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ha))
          (Nat.le_mul_of_pos_right _ (by omega))
      exact Nat.mul_le_mul_right B0 hb
    have h16_40 : 16 * (W + 16) ^ 40 ≤ (W + 16) ^ 42 :=
      Nat.le_trans (bar_16_mul_pow W 40) (bar_pow_le (by omega))
    have h4m : 2 * (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 +
        2 * (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 ≤
        (W + 16) ^ 42 * (p + 2) ^ 3 * (L.length + 2) * B0 := by
      have hre : 4 * (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 =
          2 * (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 +
          2 * (W + 16) ^ 40 * (p + 2) ^ 3 * (L.length + 2) * B0 := by
        have : (4 : Nat) = 2 + 2 := rfl
        rw [this]; repeat rw [Nat.add_mul]
      rw [← hre]
      exact Nat.mul_le_mul_right B0 (Nat.mul_le_mul_right (L.length + 2)
        (Nat.mul_le_mul_right ((p + 2) ^ 3) (by omega)))
    omega
  -- Combine Branch 1 and Branch 2 via `fderives_caseSplit`!
  have hltP : FDerives Γ (ltVec P (constVec W p)) ((W + 16) ^ 44 * U) := by
    refine (fderives_caseSplit hbr1 hbr2).mono ?_
    have hlt_sz : (ltVec P (constVec W p)).bSize ≤ M_top := by
      have h1 := bSize_ltVec_le hP_Mp (maxSz_mono (maxSz_constVec W p) hMp1)
      dsimp only [M_top, addSz]
      have hW : W * (6 * M_p + 9) ≤ W * (16 * (M_p + 2)) := Nat.mul_le_mul_left W (by omega)
      have hre : 16 * (W + 2) * (M_p + 2) = W * (16 * (M_p + 2)) + 2 * (16 * (M_p + 2)) := by
        rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
      omega
    have hlin : 60000 * (Γ.bSize + Z.bSize + (ltVec P (constVec W p)).bSize) + 120000 ≤ B0 := by
      have h1 : 60000 * (Γ.bSize + Z.bSize + (ltVec P (constVec W p)).bSize) + 120000 ≤ ruleCost M_top := by
        have : Γ.bSize ≤ M_top := Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top)
        have : Z.bSize ≤ M_top := Nat.le_trans hZ_Mp hMp_top
        dsimp only [ruleCost]; omega
      exact Nat.le_trans h1 (Nat.le_trans (ruleCost_le_barStep
        (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1)) hbar_top_B0)
    have h4_42 : (W + 16) ^ 4 * B0 ≤ (W + 16) ^ 42 * U :=
      Nat.mul_le_mul (bar_pow_le (by omega)) hB0_U
    have hbr2_le : (W + 16) ^ 42 * (p + 2) ^ 3 * (L.length + 2) * B0 ≤ (W + 16) ^ 42 * U := by
      rw [Nat.mul_assoc ((W + 16) ^ 42), Nat.mul_assoc ((W + 16) ^ 42)]
      exact Nat.mul_le_mul_left _ hfac_U
    have hU42 : U ≤ (W + 16) ^ 42 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have h16_42 : 16 * (W + 16) ^ 42 ≤ (W + 16) ^ 44 :=
      Nat.le_trans (bar_16_mul_pow W 42) (bar_pow_le (by omega))
    have h3m : 3 * ((W + 16) ^ 42 * U) ≤ (W + 16) ^ 44 * U := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right U (by omega)
    omega
  refine ⟨hltP, zeroAbove_mono (zeroAbove_of_lt_constVec_le (M := M_p) (K := K_p)
    (Nat.le_trans hΓ hM_Mp) hP_Mp hMp1 hpKp (by omega) hltP) (Nat.le_refl K_p) ?_⟩
  have hrc7_Mp : ruleCost7 (orderBound W M_p) ≤ U :=
    Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W M_p).1 (le_addSz W _).1))
      (Nat.le_trans hbar_Mp_B0 hB0_U)
  have hW1 : (W + 1) * ruleCost7 (orderBound W M_p) ≤ (W + 16) ^ 44 * U := by
    have : W + 1 ≤ (W + 16) ^ 44 := Nat.le_trans (show W + 1 ≤ W + 16 by omega)
      (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 44 by omega))
    exact Nat.mul_le_mul this hrc7_Mp
  have h16_44 : 16 * (W + 16) ^ 44 ≤ (W + 16) ^ 45 := bar_16_mul_pow W 44
  have h2m : (W + 16) ^ 44 * U + (W + 16) ^ 44 * U ≤ (W + 16) ^ 45 * U := by
    rw [← Nat.add_mul, ← Nat.two_mul]; exact Nat.mul_le_mul_right U (by omega)
  omega

/-- Range theorem for `prodModPrime`: `Γ ⊢ ltVec (prodModPrime W K K_e p L) (constVec W p)`
and `ZeroAbove Γ (prodModPrime W K K_e p L) K_p`. -/
theorem frege_prodModPrime_lt {W M K K_p K_e p : Nat} {Γ : BForm} (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hL : ∀ A ∈ L, A.maxSz M) (hM : 1 ≤ M)
    (hp : IsPrime p) (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e)
    (hKpKe : K_p + L.length ≤ K_e) (hKeW : 4 * K_e + 8 ≤ W) :
    let U := prodPrimeUnit W L.length p M
    FDerives Γ (ltVec (prodModPrime W K K_e p L) (constVec W p)) ((W + 16) ^ 44 * U) ∧
    ZeroAbove Γ (prodModPrime W K K_e p L) K_p ((W + 16) ^ 45 * U) :=
  frege_prodModPrime_lt_core (M_p := prodModPrimeSz W L.length p M)
    (B0 := prodPrimeBase W L.length p M) (U := prodPrimeUnit W L.length p M)
    L hΓ hL hM hp hpKp hpKe hKpKe hKeW (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left _ _)
    (by
      dsimp only [prodPrimeUnit]
      have hp3 : (p + 2) ^ 3 ≤ (p + 2) ^ 4 := by
        rw [show (4 : Nat) = 3 + 1 from rfl, Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hL1 : L.length + 2 ≤ (L.length + 2) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hp3 hL1))
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))))

/-- Opaque-unit core of `frege_prodModPrime_nil`. -/
private theorem frege_prodModPrime_nil_core {W M M_p B0 U K K_p K_e p : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (hp : IsPrime p)
    (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e) (hKpKe : K_p ≤ K_e) (hKeW : 4 * K_e + 8 ≤ W)
    (hMp_eq : prodModPrimeSz W 0 p M ≤ M_p)
    (hB0_eq : prodPrimeBase W 0 p M ≤ B0)
    (hbar_B0 : barStep W (barSz W (mulSz W (mulSz W (addSz W (addSz W M_p))))) ≤ B0)
    (hU_fac : (p + 2) * (0 + 2) * B0 ≤ U)
    (hp2U : (p + 2) * ((p + 2) * B0) ≤ U)
    (hB0_U : B0 ≤ U) :
    FVecEq Γ (prodModPrime W K K_e p []) (constVec W 1) ((W + 16) ^ 76 * U) := by
  let M_r := addSz W (mulSz W (mulSz W M))
  let M_dl := p * addSz W M_r
  let M_sum := sumBound W 0 M_dl
  let M_e := addSz W (mulSz W (mulSz W M_sum))
  let M_top := addSz W M_p
  let M_top2 := addSz W M_top
  let E0 := remConst W K_e (p - 1) (dlogSumVec W K p [])
  have hp2 := hp.1
  have hMr1 : 1 ≤ M_r := (le_addSz W _).2
  have hMdl1 : 1 ≤ M_dl := Nat.mul_pos (by omega) (le_addSz W M_r).2
  have hMsum1 : 1 ≤ M_sum := Nat.le_trans hMdl1 (le_sumBound W 0 M_dl)
  have hMe1 : 1 ≤ M_e := (le_addSz W _).2
  have hM_Mr : M ≤ M_r := Nat.le_trans (le_mulSz W M).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
  have hMr_Mdl : M_r ≤ M_dl := Nat.le_trans (le_addSz W M_r).1 (Nat.le_mul_of_pos_left _ (by omega))
  have hMdl_Msum : M_dl ≤ M_sum := le_sumBound W 0 M_dl
  have hMsum_Me : M_sum ≤ M_e :=
    Nat.le_trans (le_mulSz W M_sum).1 (Nat.le_trans (le_mulSz W _).1 (le_addSz W _).1)
  have hMe_Mp : M_e ≤ M_p := Nat.le_trans (me_le_prodModPrimeSz W 0 p M hp2) hMp_eq
  have hMp_top : M_p ≤ M_top := (le_addSz W M_p).1
  have htop_top2 : M_top ≤ M_top2 := (le_addSz W M_top).1
  have hM_Mp : M ≤ M_p :=
    Nat.le_trans hM_Mr (Nat.le_trans hMr_Mdl (Nat.le_trans hMdl_Msum (Nat.le_trans hMsum_Me hMe_Mp)))
  have hMp1 : 1 ≤ M_p := Nat.le_trans hM hM_Mp
  have htop1 : 1 ≤ M_top := Nat.le_trans hMp1 hMp_top
  have htop2_1 : 1 ≤ M_top2 := Nat.le_trans htop1 htop_top2
  have hbar_top2_B0 : barStep W M_top2 ≤ B0 :=
    Nat.le_trans (barStep_mono (Nat.le_trans (le_mulSz W M_top2).1
      (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1))) hbar_B0
  have hbar_top_B0 : barStep W M_top ≤ B0 := Nat.le_trans (barStep_mono htop_top2) hbar_top2_B0
  have hpW : p < 2 ^ W := Nat.lt_of_lt_of_le hpKe (two_pow_le_two_pow (by omega))
  -- Step 1: `hasZeroMod [] = .bot`, so `prodModPrime [] = powPrimVec W p E0`.
  have hnot_bot : FDerives Γ (.neg .bot) B0 := by
    let σ : Nat → BForm := fun _ => .bot
    let T : BForm := .neg .bot
    have ht : FProves (.neg .bot) (10 ^ 10 * (M_top + 1)) :=
      fproves_of_small_taut 0 M_top σ T (by decide) (by decide)
        (fun _ hi => absurd hi (Nat.not_lt_zero _)) (varsLt_of_bool T (by decide)) (fun _ => rfl)
    refine (fderives_weaken Γ ht).mono ?_
    have hΓt : Γ.bSize ≤ M_top := Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top)
    have hrc : ruleCost M_top ≤ B0 :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1)) hbar_top_B0
    dsimp only [ruleCost, BForm.bSize] at hrc ⊢; omega
  have hnil_all : ∀ A ∈ ([] : List (BVec W)), A.maxSz M := fun _ h => False.elim (List.not_mem_nil h)
  have hnil_map_all : ∀ X ∈ ([] : List (BVec W)).map (fun A => dlogVec W p (remConst W K p A)),
      X.maxSz M_dl := fun _ h => False.elim (List.not_mem_nil h)
  have hE0_Me : E0.maxSz M_e := maxSz_remConst
    (maxSz_sumVecsW_le_sumBound hMdl1 (by simp) hnil_map_all) hMsum1 K_e (p - 1)
  have hPow_Mp : (powPrimVec W p E0).maxSz M_p :=
    maxSz_mono (maxSz_powPrimVec_simple (p := p) hE0_Me hMe1 (by omega))
      (Nat.le_trans (pow_le_prodModPrimeSz W 0 p M) hMp_eq)
  have hP_Mp : (prodModPrime W K K_e p []).maxSz M_p :=
    maxSz_mono (maxSz_prodModPrime hnil_all hM K K_e (by omega)) hMp_eq
  have hstep1 : FVecEq Γ (prodModPrime W K K_e p []) (powPrimVec W p E0) (2 * B0) := by
    have h0 := fveceq_iteVec_false (M := M_top) (c := .bot)
      (Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top)) htop1
      (maxSz_mono (maxSz_zeroVec W) htop1) (maxSz_mono hPow_Mp hMp_top) hnot_bot
    have hrc : ruleCost M_top ≤ B0 :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1)) hbar_top_B0
    exact fveceq_mono h0 (Nat.le_trans (Nat.add_le_add_left hrc B0) (by rw [Nat.two_mul]; exact Nat.le_refl _))
  -- Step 2: `E0 ≡ dlogSumVec [] = zeroVec W (mod p - 1)`, both `< p - 1`, so `E0 = zeroVec W`.
  have hdiv := frege_dlogSumVec_divSpec (K := K) [] hΓ hnil_all hM hp hpKp hpKe (by simpa using hKpKe) hKeW
  have hnil_eq : FVecEq Γ (dlogSumVec W K p []) (zeroVec W) B0 := by
    refine fveceq_mono (frege_sumVecsW_nil (W := W) hM hΓ) ?_
    exact Nat.le_trans (vecStep_le_barStep (Nat.le_trans (Nat.le_trans hM_Mp hMp_top)
      (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1))) hbar_top_B0
  have hnil_mod := fmodeq_of_fveceq (p - 1) (M := M_top)
    (Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top))
    (maxSz_mono (maxSz_sumVecsW_le_sumBound hMdl1 (by simp) hnil_map_all)
      (Nat.le_trans hMsum_Me (Nat.le_trans hMe_Mp hMp_top)))
    (maxSz_mono (maxSz_zeroVec W) htop1) htop1 hnil_eq
  have hdiv_symm := fmodeq_symm (M := M_top) (M_Q := M_top)
    (Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top))
    (maxSz_mono (maxSz_sumVecsW_le_sumBound hMdl1 (by simp) hnil_map_all)
      (Nat.le_trans hMsum_Me (Nat.le_trans hMe_Mp hMp_top)))
    (maxSz_mono hE0_Me (Nat.le_trans hMe_Mp hMp_top)) htop1 (Nat.le_refl _)
    (fmodeq_mono hdiv.2 (Nat.le_refl _)
      (Nat.le_trans (mulSz_mono (le_mulSz W M_sum).1)
        (Nat.le_trans (le_addSz W _).1 (Nat.le_trans hMe_Mp hMp_top))) (Nat.mul_le_mul_left _ hB0_eq))
  have hrc_am : ruleCost (addSz W (mulSz W M_top)) ≤ B0 :=
    Nat.le_trans (ruleCost_le_barStep (addSz_mono (Nat.le_trans (mulSz_mono htop_top2)
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1))))) hbar_B0
  have hvs_mt : vecStep W (mulSz W M_top) ≤ B0 :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (mulSz_mono htop_top2)
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_barSz W _).1
        (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))))) hbar_B0
  have hrc_mt : ruleCost (mulSz W M_top) ≤ B0 :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (mulSz_mono htop_top2)
      (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_barSz W _).1
        (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))))) hbar_B0
  have hS_mod : (W + 16) ^ 42 * (p + 2) * (0 + 2) * B0 + ruleCost (addSz W (mulSz W M_top)) ≤
      (W + 16) ^ 43 * U := by
    have h1 : (W + 16) ^ 42 * (p + 2) * (0 + 2) * B0 ≤ (W + 16) ^ 42 * U := by
      rw [Nat.mul_assoc ((W + 16) ^ 42), Nat.mul_assoc ((W + 16) ^ 42)]
      exact Nat.mul_le_mul_left _ hU_fac
    have hU42 : U ≤ (W + 16) ^ 42 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have h16 : 16 * (W + 16) ^ 42 ≤ (W + 16) ^ 43 := bar_16_mul_pow W 42
    have h2m : (W + 16) ^ 42 * U + (W + 16) ^ 42 * U ≤ (W + 16) ^ 43 * U := by
      rw [← Nat.add_mul, ← Nat.two_mul]; exact Nat.mul_le_mul_right U (by omega)
    exact Nat.le_trans (Nat.add_le_add h1 (Nat.le_trans (Nat.le_trans hrc_am hB0_U) hU42)) h2m
  have hnil_mod_le : (W + 12) * (B0 + ruleCost (mulSz W M_top)) + vecStep W (mulSz W M_top) ≤
      (W + 16) ^ 43 * U := by
    have h1 : (W + 12) * (B0 + ruleCost (mulSz W M_top)) + vecStep W (mulSz W M_top) ≤
        3 * (W + 16) * U := by
      have ha : (W + 12) * (B0 + ruleCost (mulSz W M_top)) ≤ 2 * (W + 16) * U := by
        have h2u : B0 + ruleCost (mulSz W M_top) ≤ 2 * U :=
          Nat.le_trans (Nat.add_le_add hB0_U (Nat.le_trans hrc_mt hB0_U)) (by rw [Nat.two_mul]; exact Nat.le_refl _)
        have hmul := Nat.mul_le_mul (show W + 12 ≤ W + 16 by omega) h2u
        rw [Nat.mul_left_comm (W + 16) 2, ← Nat.mul_assoc 2] at hmul; exact hmul
      have hb : U ≤ (W + 16) * U := Nat.le_mul_of_pos_left U (by omega)
      have hre : 3 * (W + 16) * U = 2 * (W + 16) * U + (W + 16) * U := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      rw [hre]; exact Nat.add_le_add ha (Nat.le_trans (Nat.le_trans hvs_mt hB0_U) hb)
    have h3_43 : 3 * (W + 16) ≤ (W + 16) ^ 43 :=
      Nat.le_trans (by omega : 3 * (W + 16) ≤ 16 * (W + 16))
        (Nat.le_trans (by simpa [Nat.pow_one] using bar_16_mul_pow W 1) (bar_pow_le (by omega)))
    exact Nat.le_trans h1 (Nat.mul_le_mul_right U h3_43)
  have hE0_mod := fmodeq_trans (M := M_top)
    (Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top))
    (maxSz_mono hE0_Me (Nat.le_trans hMe_Mp hMp_top))
    (maxSz_mono (maxSz_sumVecsW_le_sumBound hMdl1 (by simp) hnil_map_all)
      (Nat.le_trans hMsum_Me (Nat.le_trans hMe_Mp hMp_top)))
    (maxSz_mono (maxSz_zeroVec W) htop1) htop1
    (fmodeq_mono hdiv_symm (Nat.le_refl _) (Nat.le_refl _) hS_mod)
    (fmodeq_mono hnil_mod (Nat.zero_le _) htop1 hnil_mod_le)
  have hE0_mod_U : FModEq Γ (p - 1) (K_e + 2) M_top2 E0 (zeroVec W) ((W + 16) ^ 52 * U) := by
    refine fmodeq_mono hE0_mod (Nat.le_refl _) (Nat.le_refl _) ?_
    have hbar_mt2 : barStep W (mulSz W M_top2) ≤ U :=
      Nat.le_trans (barStep_mono (Nat.le_trans (le_mulSz W _).1 (le_barSz W _).1)) (Nat.le_trans hbar_B0 hB0_U)
    have hU43 : U ≤ (W + 16) ^ 43 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have hinner : (W + 16) ^ 43 * U + barStep W (mulSz W M_top2) ≤ 2 * (W + 16) ^ 43 * U := by
      have : 2 * (W + 16) ^ 43 * U = (W + 16) ^ 43 * U + (W + 16) ^ 43 * U := by
        rw [Nat.two_mul, Nat.add_mul]
      rw [this]; exact Nat.add_le_add_left (Nat.le_trans hbar_mt2 hU43) _
    have hre : (W + 16) ^ 8 * (2 * (W + 16) ^ 43 * U) = 2 * (W + 16) ^ 51 * U := by
      rw [← Nat.mul_assoc ((W + 16) ^ 8), Nat.mul_left_comm ((W + 16) ^ 8) 2, ← Nat.pow_add]
    have h16 : 16 * (W + 16) ^ 51 ≤ (W + 16) ^ 52 := bar_16_mul_pow W 51
    exact Nat.le_trans (Nat.mul_le_mul_left _ hinner) (by rw [hre]; exact Nat.mul_le_mul_right U (by omega))
  have h0_lt : FDerives Γ (ltVec (zeroVec W) (constVec W (p - 1))) ((W + 16) ^ 40 * U) := by
    have hraw := frege_ltVec_constVec_true (W := W) (M := M_top2)
      (Nat.le_trans hΓ (Nat.le_trans hM_Mp (Nat.le_trans hMp_top htop_top2))) htop2_1
      (a := 0) (b := p - 1) (by omega) (by omega)
    rw [constVec_zero_eq_zeroVec] at hraw
    have hob : orderBound W M_top2 ≤ barSz W (barSz W (mulSz W (mulSz W M_top2))) :=
      Nat.le_trans (orderBound_le_addSz W M_top2)
        (Nat.le_trans (addSz_le_mulSz W M_top2)
          (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)))
    exact hraw.mono (Nat.le_trans (constCost_le_barStep hob)
      (Nat.le_trans (Nat.le_trans hbar_B0 hB0_U)
        (Nat.le_mul_of_pos_left U (Nat.pow_pos (n := 40) (show 0 < W + 16 by omega)))))
  have hE0_lt : FDerives Γ (ltVec E0 (constVec W (p - 1))) ((W + 16) ^ 40 * U) :=
    hdiv.1.mono (by
      refine Nat.le_trans (Nat.mul_le_mul_left _ hB0_eq) ?_
      rw [Nat.mul_assoc ((W + 16) ^ 40), Nat.mul_assoc ((W + 16) ^ 40)]
      exact Nat.mul_le_mul_left _ hU_fac)
  have hE0_eq_0 := fmodeq_unique_lt (M := M_top2)
    (Nat.le_trans hΓ (Nat.le_trans hM_Mp (Nat.le_trans hMp_top htop_top2)))
    (maxSz_mono hE0_Me (Nat.le_trans hMe_Mp (Nat.le_trans hMp_top htop_top2)))
    (maxSz_mono (maxSz_zeroVec W) htop2_1) htop2_1
    (Nat.lt_of_lt_of_le (by omega : p - 1 < 2 ^ K_e) (two_pow_le_two_pow (show K_e ≤ K_e + 2 by omega))) (by omega)
    hE0_lt h0_lt hE0_mod_U
  have hE0_eq_0_U : FVecEq Γ E0 (constVec W 0) ((W + 16) ^ 72 * U) := by
    rw [constVec_zero_eq_zeroVec]
    refine fveceq_mono hE0_eq_0 ?_
    have hM_bar : mulSz W (addSz W (addSz W (addSz W M_top2))) ≤
        barSz W (barSz W (mulSz W (mulSz W M_top2))) := by
      dsimp only [barSz]
      exact Nat.le_trans (mulSz_mono (addSz3_le_mulSz W M_top2))
        (Nat.le_trans (mulSz_mono (mulSz_mono (Nat.le_trans (le_mulSz W M_top2).1
          (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_addSz W _).1
            (Nat.le_trans (le_addSz W _).1 (Nat.le_trans (le_mulSz W _).1
              (Nat.le_trans (le_mulSz W _).1 (Nat.le_trans (le_mulSz W _).1
                (Nat.le_trans (le_addSz W _).1 (le_addSz W _).1)))))))))) (le_mulSz W _).1)
    have hring : ringStep W (mulSz W (addSz W (addSz W (addSz W M_top2)))) ≤ U :=
      Nat.le_trans (ringStep_le_barStep hM_bar) (Nat.le_trans hbar_B0 hB0_U)
    have hrc2 : ruleCost M_top2 ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_top2).1 (le_addSz W _).1))
        (Nat.le_trans hbar_top2_B0 hB0_U)
    have hrcAM2 : ruleCost (addSz W (mulSz W M_top2)) ≤ U :=
      Nat.le_trans (ruleCost_le_barStep (addSz_mono (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1)))) (Nat.le_trans hbar_B0 hB0_U)
    have hvsM2 : vecStep W (mulSz W M_top2) ≤ U :=
      Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))))
        (Nat.le_trans hbar_B0 hB0_U)
    let q := W + 16
    have hU52 : U ≤ q ^ 52 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have h40_52 : q ^ 40 * U ≤ q ^ 52 * U := Nat.mul_le_mul_right U (bar_pow_le (by omega))
    have hinner : (q ^ 52 * U + ruleCost M_top2) + q ^ 40 * U +
        (q ^ 52 * U + 2 * vecStep W (mulSz W M_top2) + 2 * ruleCost (addSz W (mulSz W M_top2))) +
        ringStep W (mulSz W (addSz W (addSz W (addSz W M_top2)))) ≤ 10 * q ^ 52 * U := by
      have h10 : ∀ x : Nat, (x + x) + x + (x + 2 * x + 2 * x) + x = 9 * x := fun _ => by omega
      have hle := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_left (Nat.le_trans hrc2 hU52) (q ^ 52 * U)) h40_52)
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.le_trans hvsM2 hU52)) (q ^ 52 * U))
          (Nat.mul_le_mul_left 2 (Nat.le_trans hrcAM2 hU52)))) (Nat.le_trans hring hU52)
      rw [h10] at hle
      exact Nat.le_trans hle (by rw [Nat.mul_assoc 10]; exact Nat.mul_le_mul_right _ (by omega))
    exact Nat.le_trans (Nat.mul_le_mul_left (q ^ 6) (Nat.mul_le_mul_left (100 * q ^ 9) hinner))
      (Nat.le_trans (mul_p6_100p9_10 W 52 U) (Nat.mul_le_mul_right U (bar_pow_le (by omega))))
  -- Step 3: `eqVec E0 (constVec W 0)` + `frege_powPrimVec_hit` (`e = 0`) + `fderives_cut_and`!
  have heq_E0 := eqVec_of_fveceq (M := M_top)
    (Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top))
    (maxSz_mono hE0_Me (Nat.le_trans hMe_Mp hMp_top)) (maxSz_mono (maxSz_constVec W 0) htop1) hE0_eq_0_U
  have hhit0 := frege_powPrimVec_hit (M := M_top)
    (Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top))
    (maxSz_mono hE0_Me (Nat.le_trans hMe_Mp hMp_top)) htop1 (by omega : 0 < p - 1) hpW
  have hpow0_eq : powMod (primRoot p) 0 p = 1 := by
    dsimp only [powMod]; exact Nat.mod_eq_of_lt (by omega)
  rw [hpow0_eq] at hhit0
  have hpow_eq_1 : FVecEq Γ (powPrimVec W p E0) (constVec W 1) ((W + 16) ^ 75 * U) := fun j => by
    have hcut := fderives_cut_and heq_E0 (hhit0 j)
    refine hcut.mono ?_
    have hrc_top2 : ruleCost M_top2 ≤ B0 :=
      Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_top2).1 (le_addSz W _).1)) hbar_top2_B0
    have hrc7_top : ruleCost7 (orderBound W M_top) ≤ B0 :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1))
        hbar_top_B0
    have hrc7_top2 : ruleCost7 (orderBound W M_top2) ≤ B0 :=
      Nat.le_trans (ruleCost7_orderBound_le_barStep (Nat.le_trans (le_barSz W M_top2).1 (le_addSz W _).1))
        hbar_top2_B0
    have hhit_U : (p + 2) * (((W + 2) ^ 2 * ruleCost7 (orderBound W M_top) + 2 * ruleCost M_top2) +
        4 * ruleCost7 ((p + 1) * (2 * M_top2 + 3))) ≤ (W + 16) ^ 4 * U := by
      have h6 : 6 * (W + 16) ^ 2 ≤ (W + 16) ^ 4 :=
        Nat.le_trans (by omega : 6 * (W + 16) ^ 2 ≤ 16 * (W + 16) ^ 2)
          (Nat.le_trans (bar_16_mul_pow W 2) (bar_pow_le (by omega)))
      refine Nat.le_trans (selectHit_bound_core (p := p) hrc7_top hrc_top2 hrc7_top2) ?_
      rw [Nat.pow_two (p + 2), Nat.mul_assoc (6 * (W + 16) ^ 2), Nat.mul_assoc (p + 2)]
      exact Nat.mul_le_mul h6 hp2U
    have hpack_lin : 50 * (M_top + W * (4 * M_top + 4) + 4 * M_top + 5) ≤ (W + 16) * U := by
      have hW1 : M_top + W * (4 * M_top + 4) + 4 * M_top + 5 ≤ (W + 2) * (5 * M_top + 9) := by
        rw [Nat.add_mul W 2, Nat.two_mul]
        have : W * (4 * M_top + 4) ≤ W * (5 * M_top + 9) := Nat.mul_le_mul_left W (by omega)
        omega
      have h50 : 50 * (5 * M_top + 9) ≤ B0 :=
        Nat.le_trans (ruleCost_ge_50 M_top)
          (Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1)) hbar_top_B0)
      calc 50 * (M_top + W * (4 * M_top + 4) + 4 * M_top + 5)
          ≤ 50 * ((W + 2) * (5 * M_top + 9)) := Nat.mul_le_mul_left 50 hW1
        _ = (W + 2) * (50 * (5 * M_top + 9)) := by rw [Nat.mul_left_comm]
        _ ≤ (W + 16) * U := Nat.mul_le_mul (by omega) (Nat.le_trans h50 hB0_U)
    have hcut_lin : 3610 * (Γ.bSize + (eqVec E0 (constVec W 0)).bSize +
        ((powPrimVec W p E0 j).iff (constVec W 1 j)).bSize) + 7120 ≤ U := by
      have h1 : Γ.bSize ≤ M_top2 := Nat.le_trans hΓ (Nat.le_trans hM_Mp (Nat.le_trans hMp_top htop_top2))
      have h2 : (eqVec E0 (constVec W 0)).bSize ≤ M_top2 := by
        have ha := bSize_eqVec_le (maxSz_mono hE0_Me (Nat.le_trans hMe_Mp hMp_top))
          (maxSz_mono (maxSz_constVec W 0) htop1)
        dsimp only [M_top2, addSz]
        have hW : W * (4 * M_top + 4) ≤ W * (16 * (M_top + 2)) := Nat.mul_le_mul_left W (by omega)
        have hre : 16 * (W + 2) * (M_top + 2) = W * (16 * (M_top + 2)) + 2 * (16 * (M_top + 2)) := by
          rw [Nat.mul_comm 16 (W + 2), Nat.mul_assoc, Nat.add_mul W 2]
        omega
      have h3 : ((powPrimVec W p E0 j).iff (constVec W 1 j)).bSize ≤ M_top2 := by
        have ha := hPow_Mp j; have hb := maxSz_constVec W 1 j
        have h4 : 4 * M_p + 5 ≤ M_top := by
          dsimp only [M_top, addSz]
          have := Nat.mul_le_mul_right (M_p + 2) (show 16 ≤ 16 * (W + 2) by omega); omega
        dsimp only [BForm.iff, BForm.bSize]; omega
      have hsum3 := Nat.add_le_add_right (Nat.mul_le_mul_left 3610 (Nat.add_le_add (Nat.add_le_add h1 h2) h3)) 7120
      exact Nat.le_trans hsum3 (Nat.le_trans (ruleCost_ge_3610 M_top2) (Nat.le_trans hrc_top2 hB0_U))
    have hW72 : (W + 1) * ((W + 16) ^ 72 * U + 50 * (M_top + W * (4 * M_top + 4) + 4 * M_top + 5)) ≤
        2 * (W + 16) ^ 73 * U := by
      have h1 : (W + 16) * U ≤ (W + 16) ^ 72 * U :=
        Nat.mul_le_mul_right U (by simpa [Nat.pow_one] using bar_pow_le (W := W) (show 1 ≤ 72 by omega))
      have h2 : (W + 16) ^ 72 * U + 50 * (M_top + W * (4 * M_top + 4) + 4 * M_top + 5) ≤
          2 * ((W + 16) ^ 72 * U) :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hpack_lin h1) _) (by rw [Nat.two_mul]; exact Nat.le_refl _)
      refine Nat.le_trans (Nat.mul_le_mul (show W + 1 ≤ W + 16 by omega) h2) ?_
      rw [Nat.mul_left_comm (W + 16) 2, ← Nat.mul_assoc (W + 16), Nat.mul_comm (W + 16),
          ← Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.le_refl _
    have h4_73 : (W + 16) ^ 4 * U ≤ (W + 16) ^ 73 * U := Nat.mul_le_mul_right U (bar_pow_le (by omega))
    have hU73 : U ≤ (W + 16) ^ 73 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
    have h16_73 : 16 * (W + 16) ^ 73 ≤ (W + 16) ^ 75 :=
      Nat.le_trans (bar_16_mul_pow W 73) (bar_pow_le (by omega))
    have h4m : 4 * (W + 16) ^ 73 * U ≤ (W + 16) ^ 75 * U := Nat.mul_le_mul_right U (by omega)
    have hle := Nat.add_le_add (Nat.add_le_add hW72 (Nat.le_trans hhit_U h4_73)) (Nat.le_trans hcut_lin hU73)
    have h4eq : ∀ x : Nat, 2 * x + x + x = 4 * x := fun _ => by omega
    rw [Nat.mul_assoc 2] at hle
    have hle' : _ ≤ 4 * ((W + 16) ^ 73 * U) := Nat.le_trans hle (Nat.le_of_eq (h4eq ((W + 16) ^ 73 * U)))
    rw [← Nat.mul_assoc 4] at hle'
    have hre_cut : ∀ a b c d : Nat, a + b + c + d = a + b + (c + d) := fun _ _ _ _ => by omega
    rw [hre_cut]
    exact Nat.le_trans hle' h4m
  have hfin := fveceq_trans (M := M_top) (Nat.le_trans hΓ (Nat.le_trans hM_Mp hMp_top))
    (maxSz_mono hP_Mp hMp_top) (maxSz_mono hPow_Mp hMp_top) (maxSz_mono (maxSz_constVec W 1) htop1)
    hstep1 hpow_eq_1
  refine fveceq_mono hfin ?_
  have hrc : ruleCost M_top ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_barSz W M_top).1 (le_addSz W _).1))
      (Nat.le_trans hbar_top_B0 hB0_U)
  have hU75 : U ≤ (W + 16) ^ 75 * U := Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega))
  have h16_75 : 16 * (W + 16) ^ 75 ≤ (W + 16) ^ 76 := bar_16_mul_pow W 75
  have h4m : 4 * (W + 16) ^ 75 * U ≤ (W + 16) ^ 76 * U := Nat.mul_le_mul_right U (by omega)
  have h2b : 2 * B0 ≤ 2 * ((W + 16) ^ 75 * U) := Nat.mul_le_mul_left 2 (Nat.le_trans hB0_U hU75)
  have hle := Nat.add_le_add (Nat.add_le_add h2b (Nat.le_refl ((W + 16) ^ 75 * U))) (Nat.le_trans hrc hU75)
  have h4eq : ∀ x : Nat, 2 * x + x + x = 4 * x := fun _ => by omega
  rw [h4eq, ← Nat.mul_assoc 4] at hle
  exact Nat.le_trans hle h4m

/-- Empty-list identity for `prodModPrime`: `prodModPrime W K K_e p [] = constVec W 1`. -/
theorem frege_prodModPrime_nil {W M K K_p K_e p : Nat} {Γ : BForm}
    (hΓ : Γ.bSize ≤ M) (hM : 1 ≤ M) (hp : IsPrime p)
    (hpKp : p ≤ 2 ^ K_p) (hpKe : p < 2 ^ K_e) (hKpKe : K_p ≤ K_e) (hKeW : 4 * K_e + 8 ≤ W) :
    FVecEq Γ (prodModPrime W K K_e p []) (constVec W 1)
      ((W + 16) ^ 76 * prodPrimeUnit W 0 p M) :=
  frege_prodModPrime_nil_core (M_p := prodModPrimeSz W 0 p M)
    (B0 := prodPrimeBase W 0 p M) (U := prodPrimeUnit W 0 p M)
    hΓ hM hp hpKp hpKe hKpKe hKeW (Nat.le_refl _) (Nat.le_refl _) (Nat.le_add_left _ _)
    (by
      dsimp only [prodPrimeUnit]
      have hp1 : p + 2 ≤ (p + 2) ^ 4 := by
        rw [show (4 : Nat) = 1 + 3 from rfl, Nat.pow_add, Nat.pow_one]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
      have hL1 : 0 + 2 ≤ (0 + 2) ^ 2 := by rw [Nat.pow_two]; omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hp1 hL1))
    (by
      dsimp only [prodPrimeUnit]
      rw [← Nat.mul_assoc]
      have hp2_4 : (p + 2) * (p + 2) ≤ (p + 2) ^ 4 * (0 + 2) ^ 2 := by
        rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.mul_assoc, Nat.pow_two (p + 2)]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos
          (Nat.mul_pos (show 0 < p + 2 by omega) (show 0 < p + 2 by omega))
          (Nat.pow_pos (show 0 < 0 + 2 by omega)))
      exact Nat.mul_le_mul_right _ hp2_4)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))))

/-- Opaque-unit core of `frege_remConst_eq_const_of_fmodeq`. -/
private theorem frege_remConst_eq_const_of_fmodeq_core {W M M' K K' S₀ S P a U : Nat}
    {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M) (hMM' : mulSz W M ≤ M')
    (hP : 1 ≤ P) (hPK : P < 2 ^ K) (haK : a < 2 ^ K)
    (hKK' : K + 1 ≤ K') (hKW : 4 * K + 8 ≤ W) (hK'W : 2 * K' + 8 ≤ W)
    (hU : S + divConstUnit W M' S₀ ≤ U)
    (hzX : ZeroAbove Γ X K S₀)
    (hEq : FModEq Γ P K' M' X (constVec W a) S) :
    FVecEq Γ (remConst W K P X) (constVec W (a % P)) ((W + 16) ^ 78 * U) := by
  have hM_M' : M ≤ M' := Nat.le_trans (le_mulSz W M).1 hMM'
  have hrcM_bar : ruleCost M ≤ barStep W (barSz W (mulSz W (mulSz W M'))) :=
    ruleCost_le_barStep (Nat.le_trans hM_M'
      (Nat.le_trans (le_mulSz W M').1 (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1)))))
  have hza : ZeroAbove Γ (constVec W a) K (S₀ + ruleCost M) :=
    zeroAbove_mono (zeroAbove_constVec hΓ a K haK) (Nat.le_refl K) (Nat.le_add_left _ S₀)
  have hzX' : ZeroAbove Γ X K (S₀ + ruleCost M) :=
    zeroAbove_mono hzX (Nat.le_refl K) (Nat.le_add_right S₀ _)
  have h1 := fmodeq_remConst_eq hΓ hX (maxSz_mono (maxSz_constVec W a) hM) hM hMM' hP hPK hKK' hKW hK'W hzX' hza hEq
  have h2 := frege_remConst_constVec hΓ hM hP hPK haK hKW
  let M2 := addSz W (mulSz W M')
  have hM'_M2 : M' ≤ M2 := Nat.le_trans (le_mulSz W M').1 (le_addSz W _).1
  have hM2_1 : 1 ≤ M2 := Nat.le_trans hM (Nat.le_trans hM_M' hM'_M2)
  have hbar_U : barStep W (barSz W (mulSz W (mulSz W M'))) ≤ U :=
    Nat.le_trans (Nat.le_add_left _ S₀) (Nat.le_trans (Nat.le_add_left _ S) hU)
  have hrcM_U : ruleCost M ≤ U := Nat.le_trans hrcM_bar hbar_U
  have hrcM2 : ruleCost M2 ≤ U :=
    Nat.le_trans (ruleCost_le_barStep
      (addSz_mono (Nat.le_trans (mulSz_mono (le_mulSz W M').1)
        (Nat.le_trans (le_barSz W _).1 (le_barSz W _).1))))
      hbar_U
  have htr := fveceq_trans (M := M2) (Nat.le_trans hΓ (Nat.le_trans hM_M' hM'_M2))
    (maxSz_mono (maxSz_remConst hX hM K P) (addSz_mono (mulSz_mono hMM')))
    (maxSz_mono (maxSz_remConst (maxSz_mono (maxSz_constVec W a) hM) hM K P) (addSz_mono (mulSz_mono hMM')))
    (maxSz_mono (maxSz_constVec W (a % P)) hM2_1) h1 h2
  refine fveceq_mono htr ?_
  have hdiv1 : S + divConstUnit W M' (S₀ + ruleCost M) ≤ 2 * U := by
    have hre : ∀ a b c d : Nat, a + ((b + c) + d) = (a + (b + d)) + c := fun _ _ _ _ => by omega
    dsimp only [divConstUnit] at hU ⊢
    rw [hre, Nat.two_mul]
    exact Nat.add_le_add hU hrcM_U
  have hdiv2 : divConstUnit W M (ruleCost M) ≤ 2 * U := by
    have hbar_le : barStep W (barSz W (mulSz W (mulSz W M))) ≤ U :=
      Nat.le_trans (barStep_mono (barSz_mono (mulSz_mono (mulSz_mono hM_M')))) hbar_U
    dsimp only [divConstUnit]
    rw [Nat.two_mul]
    exact Nat.add_le_add hrcM_U hbar_le
  have h1_le : (W + 16) ^ 77 * (S + divConstUnit W M' (S₀ + ruleCost M)) ≤ 2 * ((W + 16) ^ 77 * U) := by
    rw [Nat.mul_left_comm 2]; exact Nat.mul_le_mul_left _ hdiv1
  have h2_le : (W + 16) ^ 70 * divConstUnit W M (ruleCost M) ≤ 2 * ((W + 16) ^ 77 * U) := by
    rw [Nat.mul_left_comm 2]
    exact Nat.mul_le_mul (bar_pow_le (by omega)) hdiv2
  have h3_le : ruleCost M2 ≤ (W + 16) ^ 77 * U :=
    Nat.le_trans hrcM2 (Nat.le_mul_of_pos_left U (Nat.pow_pos (by omega)))
  have h5 : ∀ x : Nat, 2 * x + 2 * x + x = 5 * x := fun _ => by omega
  have hsum := Nat.add_le_add (Nat.add_le_add h1_le h2_le) h3_le
  rw [h5, ← Nat.mul_assoc 5] at hsum
  have h16 : 16 * (W + 16) ^ 77 ≤ (W + 16) ^ 78 := bar_16_mul_pow W 77
  exact Nat.le_trans hsum (Nat.mul_le_mul_right U (by omega))

/-- Reduce `remConst W K P X` to `constVec W (a % P)` from `FModEq Γ P K' M' X (constVec W a) S`
and `ZeroAbove Γ X K S₀`. -/
theorem frege_remConst_eq_const_of_fmodeq {W M M' K K' S₀ S P a : Nat} {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M) (hMM' : mulSz W M ≤ M')
    (hP : 1 ≤ P) (hPK : P < 2 ^ K) (haK : a < 2 ^ K)
    (hKK' : K + 1 ≤ K') (hKW : 4 * K + 8 ≤ W) (hK'W : 2 * K' + 8 ≤ W)
    (hzX : ZeroAbove Γ X K S₀)
    (hEq : FModEq Γ P K' M' X (constVec W a) S) :
    FVecEq Γ (remConst W K P X) (constVec W (a % P))
      ((W + 16) ^ 78 * (S + divConstUnit W M' S₀)) :=
  frege_remConst_eq_const_of_fmodeq_core hΓ hX hM hMM' hP hPK haK hKK' hKW hK'W (Nat.le_refl _) hzX hEq

/-- Opaque-unit core of `frege_remConst_eq_const_of_fveceq`. -/
private theorem frege_remConst_eq_const_of_fveceq_core {W M K S P a U : Nat} {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M)
    (hP : 1 ≤ P) (hPK : P < 2 ^ K) (haK : a < 2 ^ K) (hKW : 4 * K + 8 ≤ W)
    (hU : S + divConstUnit W (mulSz W M) 0 ≤ U)
    (hEq : FVecEq Γ X (constVec W a) S) :
    FVecEq Γ (remConst W K P X) (constVec W (a % P)) ((W + 16) ^ 80 * U) := by
  let M' := mulSz W M
  have hM_M' : M ≤ M' := (le_mulSz W M).1
  have hM'1 : 1 ≤ M' := Nat.le_trans hM hM_M'
  have hbar_U : barStep W (barSz W (mulSz W (mulSz W M'))) ≤ U := by
    have h0 : barStep W (barSz W (mulSz W (mulSz W M'))) ≤ divConstUnit W M' 0 := Nat.le_add_left _ 0
    exact Nat.le_trans h0 (Nat.le_trans (Nat.le_add_left _ S) hU)
  have hrcM' : ruleCost M' ≤ U :=
    Nat.le_trans (ruleCost_le_barStep (Nat.le_trans (le_mulSz W M').1
      (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))))) hbar_U
  have hrcM : ruleCost M ≤ U := Nat.le_trans (ruleCost_mono hM_M') hrcM'
  have hvsM' : vecStep W M' ≤ U :=
    Nat.le_trans (vecStep_le_barStep (Nat.le_trans (le_mulSz W M').1
      (Nat.le_trans (le_mulSz W _).1
        (Nat.le_trans (le_barSz W _).1 (Nat.le_trans (le_barSz W _).1 (le_addSz W _).1))))) hbar_U
  have hSU : S ≤ U := Nat.le_trans (Nat.le_add_right S _) hU
  have hza := zeroAbove_constVec (W := W) hΓ a K haK
  have hca : (constVec W a).maxSz M := maxSz_mono (maxSz_constVec W a) hM
  have hEq_sym := fveceq_symm hΓ hX hca hEq
  have hzX : ZeroAbove Γ X K (4 * U) :=
    zeroAbove_mono (zeroAbove_of_fveceq hΓ hca hX hEq_sym hza) (Nat.le_refl K)
      (by
        have h4 : ∀ x : Nat, (x + x) + x + x = 4 * x := fun _ => by omega
        have hle := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hSU hrcM) hrcM) hrcM
        rw [h4] at hle; exact hle)
  have hmod_raw := fmodeq_of_fveceq P hΓ hX hca hM hEq
  have hmod : FModEq Γ P (K + 1) M' X (constVec W a) (2 * (W + 16) * U) :=
    fmodeq_mono hmod_raw (Nat.zero_le (K + 1)) hM'1 (by
      have h1 : (W + 12) * (S + ruleCost M') ≤ (W + 12) * (2 * U) :=
        Nat.mul_le_mul_left (W + 12) (by rw [Nat.two_mul]; exact Nat.add_le_add hSU hrcM')
      have hre : (W + 12) * (2 * U) + U ≤ (W + 16) * (2 * U) := by
        rw [show W + 16 = (W + 12) + 4 by omega, Nat.add_mul (W + 12) 4]
        exact Nat.add_le_add_left (by omega : U ≤ 4 * (2 * U)) _
      have hre2 : (W + 16) * (2 * U) = 2 * (W + 16) * U := by
        rw [Nat.mul_left_comm (W + 16) 2, Nat.mul_assoc]
      exact Nat.le_trans (Nat.add_le_add h1 hvsM') (by rw [← hre2]; exact hre))
  have hK1 : 1 ≤ K := by
    cases K with
    | zero => simp at hPK; omega
    | succ _ => omega
  have hres := frege_remConst_eq_const_of_fmodeq_core hΓ hX hM (Nat.le_refl M')
    hP hPK haK (Nat.le_refl (K + 1)) hKW (by omega)
    (Nat.le_refl (2 * (W + 16) * U + divConstUnit W M' (4 * U))) hzX hmod
  refine fveceq_mono hres ?_
  have hinner : 2 * (W + 16) * U + divConstUnit W M' (4 * U) ≤ (W + 16) ^ 2 * U := by
    have hdiv : divConstUnit W M' (4 * U) ≤ 5 * U := by
      dsimp only [divConstUnit]
      have h5eq : 4 * U + U = 5 * U := by omega
      exact Nat.le_trans (Nat.add_le_add_left hbar_U (4 * U)) (Nat.le_of_eq h5eq)
    have h5 : 5 * U ≤ (W + 16) * U := Nat.mul_le_mul_right U (by omega)
    have h3 : 2 * (W + 16) * U + (W + 16) * U = 3 * (W + 16) * U := by
      rw [← Nat.add_mul (2 * (W + 16)) (W + 16), show 2 * (W + 16) + (W + 16) = 3 * (W + 16) by omega]
    have hsq : 3 * (W + 16) ≤ (W + 16) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right (W + 16) (by omega)
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hdiv h5) _)
      (by rw [h3]; exact Nat.mul_le_mul_right U hsq)
  refine Nat.le_trans (Nat.mul_le_mul_left _ hinner) ?_
  rw [← Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.le_refl _

/-- Reduce `remConst W K P X` to `constVec W (a % P)` directly from `FVecEq Γ X (constVec W a) S`
without requiring an external `ZeroAbove` hypothesis. -/
theorem frege_remConst_eq_const_of_fveceq {W M K S P a : Nat} {Γ : BForm} {X : BVec W}
    (hΓ : Γ.bSize ≤ M) (hX : X.maxSz M) (hM : 1 ≤ M)
    (hP : 1 ≤ P) (hPK : P < 2 ^ K) (haK : a < 2 ^ K) (hKW : 4 * K + 8 ≤ W)
    (hEq : FVecEq Γ X (constVec W a) S) :
    FVecEq Γ (remConst W K P X) (constVec W (a % P))
      ((W + 16) ^ 80 * (S + divConstUnit W (mulSz W M) 0)) :=
  frege_remConst_eq_const_of_fveceq_core hΓ hX hM hP hPK haK hKW (Nat.le_refl _) hEq

/-- Head-zero branch of `hasZeroMod`: `Γ ∧ (remConst A = 0) ⊢ hasZeroMod (A :: L)`. -/
theorem frege_hasZeroMod_cons_of_head {W M K p : Nat} {Γ : BForm} (A : BVec W) (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hZA : (eqVec (remConst W K p A) (zeroVec W)).bSize ≤ M)
    (hZL : (hasZeroMod W K p L).bSize ≤ M) :
    FDerives (Γ.and (eqVec (remConst W K p A) (zeroVec W)))
      (hasZeroMod W K p (A :: L)) (10 ^ 10 * (M + 1)) := by
  cases L with
  | nil =>
    dsimp only [hasZeroMod, List.map, orList]
    let σ : Nat → BForm := fun | 0 => Γ | 1 => eqVec (remConst W K p A) (zeroVec W) | _ => .bot
    let T : BForm := .imp (.and (.var 0) (.var 1)) (.var 1)
    exact fproves_of_small_taut 2 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hΓ | 1 => exact hZA | _ + 2 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
  | cons B L' =>
    dsimp only [hasZeroMod, List.map, orList] at hZL ⊢
    let σ : Nat → BForm := fun
      | 0 => Γ | 1 => eqVec (remConst W K p A) (zeroVec W)
      | 2 => orList (List.map (fun X => eqVec (remConst W K p X) (zeroVec W)) (B :: L')) | _ => .bot
    let T : BForm := .imp (.and (.var 0) (.var 1)) (.or (.var 1) (.var 2))
    exact fproves_of_small_taut 3 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hΓ | 1 => exact hZA | 2 => exact hZL | _ + 3 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)

/-- Tail-zero branch of `hasZeroMod`: `Γ ∧ hasZeroMod L ⊢ hasZeroMod (A :: L)`. -/
theorem frege_hasZeroMod_cons_of_tail {W M K p : Nat} {Γ : BForm} (A : BVec W) (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hZA : (eqVec (remConst W K p A) (zeroVec W)).bSize ≤ M)
    (hZL : (hasZeroMod W K p L).bSize ≤ M) :
    FDerives (Γ.and (hasZeroMod W K p L))
      (hasZeroMod W K p (A :: L)) (10 ^ 10 * (M + 1)) := by
  cases L with
  | nil =>
    dsimp only [hasZeroMod, List.map, orList]
    let σ : Nat → BForm := fun | 0 => Γ | 1 => eqVec (remConst W K p A) (zeroVec W) | _ => .bot
    let T : BForm := .imp (.and (.var 0) .bot) (.var 1)
    exact fproves_of_small_taut 2 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hΓ | 1 => exact hZA | _ + 2 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
  | cons B L' =>
    dsimp only [hasZeroMod, List.map, orList] at hZL ⊢
    let σ : Nat → BForm := fun
      | 0 => Γ | 1 => eqVec (remConst W K p A) (zeroVec W)
      | 2 => orList (List.map (fun X => eqVec (remConst W K p X) (zeroVec W)) (B :: L')) | _ => .bot
    let T : BForm := .imp (.and (.var 0) (.var 2)) (.or (.var 1) (.var 2))
    exact fproves_of_small_taut 3 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hΓ | 1 => exact hZA | 2 => exact hZL | _ + 3 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)

/-- Nonzero branch of `hasZeroMod`: `(Γ ∧ ¬(remConst A = 0)) ∧ ¬hasZeroMod L ⊢ ¬hasZeroMod (A :: L)`. -/
theorem frege_not_hasZeroMod_cons {W M K p : Nat} {Γ : BForm} (A : BVec W) (L : List (BVec W))
    (hΓ : Γ.bSize ≤ M) (hZA : (eqVec (remConst W K p A) (zeroVec W)).bSize ≤ M)
    (hZL : (hasZeroMod W K p L).bSize ≤ M) :
    FDerives ((Γ.and (eqVec (remConst W K p A) (zeroVec W)).neg).and (hasZeroMod W K p L).neg)
      (hasZeroMod W K p (A :: L)).neg (10 ^ 10 * (M + 1)) := by
  cases L with
  | nil =>
    dsimp only [hasZeroMod, List.map, orList]
    let σ : Nat → BForm := fun | 0 => Γ | 1 => eqVec (remConst W K p A) (zeroVec W) | _ => .bot
    let T : BForm := .imp (.and (.and (.var 0) (.neg (.var 1))) (.neg .bot)) (.neg (.var 1))
    exact fproves_of_small_taut 2 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hΓ | 1 => exact hZA | _ + 2 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> rfl)
  | cons B L' =>
    dsimp only [hasZeroMod, List.map, orList] at hZL ⊢
    let σ : Nat → BForm := fun
      | 0 => Γ | 1 => eqVec (remConst W K p A) (zeroVec W)
      | 2 => orList (List.map (fun X => eqVec (remConst W K p X) (zeroVec W)) (B :: L')) | _ => .bot
    let T : BForm := .imp (.and (.and (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.neg (.or (.var 1) (.var 2)))
    exact fproves_of_small_taut 3 M σ T (by decide) (by decide)
      (fun i hi => by match i with | 0 => exact hΓ | 1 => exact hZA | 2 => exact hZL | _ + 3 => omega)
      (varsLt_of_bool T (by decide))
      (fun v => by simp only [T, BForm.bEval]; cases v 0 <;> cases v 1 <;> cases v 2 <;> rfl)

end PNP.BonetPitassiRazCRTPow

