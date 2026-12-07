/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToFregeV0

/-!
# Cook–Nguyen (2010) Chapter X: `V⁰` / `V0ExtProof` Quantifier & Induction Compiler

This helper module compiles the quantifier (`∀ ≤`, `∃ ≤`), bounded `Σ^B_0`-induction (`ind`), and
full `V0Proof` / `V0ExtProof` sequents into `O(log B)`-depth, polynomial-size `DAGDerives`
derivations (`compileV0ToDAG` and `compileV0ExtToDAG`), feeding `PNP.VNC1ToFregeTranslation`.
-/

namespace PNP.VNC1ToFregeTranslation

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

attribute [local irreducible] cDAGRule

/-! ## Section 1: Remaining `V⁰` / `V0ExtProof` Quantifier, Induction, and Proof Compilers -/

/-- Pure-`Nat` associativity helper for `c * a * a * a * b = c * (a * a * a) * b`. -/
private theorem mul_cube_assoc (c a b : Nat) :
    c * a * a * a * b = c * (a * a * a) * b := by
  rw [Nat.mul_assoc c a a, Nat.mul_assoc c (a * a) a]

/-- Pure-`Nat` five-term addition combine helper for `dag_quant_intro_elim_size_le`. -/
private theorem dag_five_term_sum_le {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) :
    a1 + a2 + a3 + a4 + a5 ≤ b1 + b2 + b3 + b4 + b5 := by
  omega

/-- Pure-`Nat` outer size helper for `dag_bAllR_compile` and `dag_bExL_compile`. -/
private theorem dag_quant_intro_elim_size_le {B₁ M L m s₀ bH sFs sMid1 sC1 sC2 sC3 : Nat}
    (hB1 : 1 ≤ B₁) (hMpos : 1 ≤ M) (hm : m ≤ B₁) (hL : 1 ≤ L)
    (hs0 : s₀ ≤ 80000 * (L + 5) * (L + 5) * (L + 5) * M + (cDAGRule + 200) * (6 * (L + 5) * M))
    (hbH : bH ≤ 6 * (L + 5) * M) (hsFs : sFs ≤ M)
    (hsMid : sMid1 + 20 ≤ (cDAGRule + 200) * (6 * (L + 5) * M))
    (hsCons : sC1 + sC2 + sC3 ≤ 25000 * (L + 5) * (L + 5) * (L + 5) * M) :
    m * s₀ + (2 * m + 1) * (1000 * bH + 2000) + 1000 * m * sFs + sMid1 + 20 + sC1 + sC2 + sC3 ≤
      (cDAGRule + 200) * (400000 * (L + 5) * (L + 5) * (L + 5)) * (B₁ * M) := by
  let L5 := (L + 5) * (L + 5) * (L + 5)
  let W := B₁ * M
  have hc200 : 2000 ≤ cDAGRule := cDAGRule_ge_2000
  have hc_ge : 1 ≤ cDAGRule + 200 := by omega
  have hL5_ge : 216 ≤ L5 := by
    have h6 : 6 ≤ L + 5 := by omega
    exact Nat.le_trans (by decide : 216 ≤ 36 * 6) (Nat.mul_le_mul (Nat.mul_le_mul h6 h6) h6)
  have hL_L5 : L + 5 ≤ L5 :=
    Nat.le_mul_of_pos_left (L + 5) (Nat.mul_pos (by omega : 0 < L + 5) (by omega : 0 < L + 5))
  have hm1 : m * s₀ ≤ (80000 * L5 + (cDAGRule + 200) * (6 * L5)) * W := by
    have hs' : s₀ ≤ (80000 * L5 + (cDAGRule + 200) * (6 * L5)) * M := by
      have h1 : 80000 * (L + 5) * (L + 5) * (L + 5) * M = 80000 * L5 * M :=
        mul_cube_assoc 80000 (L + 5) M
      have h2 : (cDAGRule + 200) * (6 * (L + 5) * M) ≤ (cDAGRule + 200) * (6 * L5) * M := by
        rw [Nat.mul_assoc (cDAGRule + 200) (6 * L5) M]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 6 hL_L5))
      rw [h1] at hs0; rw [Nat.add_mul]
      exact Nat.le_trans hs0 (Nat.add_le_add_left h2 _)
    calc m * s₀ ≤ B₁ * s₀ := Nat.mul_le_mul_right s₀ hm
      _ ≤ B₁ * ((80000 * L5 + (cDAGRule + 200) * (6 * L5)) * M) := Nat.mul_le_mul_left B₁ hs'
      _ = (80000 * L5 + (cDAGRule + 200) * (6 * L5)) * W := by dsimp only [W]; ac_rfl
  have hm2 : (2 * m + 1) * (1000 * bH + 2000) ≤ 24000 * L5 * W := by
    have h2m : 2 * m + 1 ≤ 3 * B₁ := by omega
    have hhb : 1000 * bH + 2000 ≤ 8000 * L5 * M := by
      have h2000 : 2000 ≤ 2000 * L5 * M := Nat.le_trans (Nat.le_mul_of_pos_right 2000 hMpos)
        (Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right 2000 (by omega)))
      have h1000 : 1000 * bH ≤ 6000 * L5 * M := by
        calc 1000 * bH ≤ 1000 * (6 * (L + 5) * M) := Nat.mul_le_mul_left 1000 hbH
          _ = 6000 * (L + 5) * M := by rw [Nat.mul_assoc 6 (L + 5) M, ← Nat.mul_assoc 1000 6, ← Nat.mul_assoc 6000]
          _ ≤ 6000 * L5 * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 6000 hL_L5)
      calc 1000 * bH + 2000 ≤ 6000 * L5 * M + 2000 * L5 * M := Nat.add_le_add h1000 h2000
        _ = (6000 * L5 + 2000 * L5) * M := by rw [← Nat.add_mul]
        _ = (6000 + 2000) * L5 * M := by rw [← Nat.add_mul 6000 2000 L5]
        _ = 8000 * L5 * M := rfl
    calc (2 * m + 1) * (1000 * bH + 2000) ≤ (3 * B₁) * (8000 * L5 * M) := Nat.mul_le_mul h2m hhb
      _ = 24000 * L5 * W := by dsimp only [W]; ac_rfl
  have hm3 : 1000 * m * sFs ≤ 1000 * L5 * W := by
    have h1 : 1000 * m * sFs ≤ 1000 * W := by
      calc 1000 * m * sFs ≤ 1000 * B₁ * M := Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hm) hsFs
        _ = 1000 * W := by dsimp only [W]; rw [Nat.mul_assoc]
    exact Nat.le_trans h1 (by
      calc 1000 * W ≤ 1000 * (L5 * W) := Nat.mul_le_mul_left 1000 (Nat.le_mul_of_pos_left W (by omega))
        _ = 1000 * L5 * W := (Nat.mul_assoc 1000 L5 W).symm)
  have hM_W : M ≤ W := Nat.le_mul_of_pos_left M hB1
  have hm4 : sMid1 + 20 ≤ (cDAGRule + 200) * (6 * L5) * W := by
    calc sMid1 + 20 ≤ (cDAGRule + 200) * (6 * (L + 5) * M) := hsMid
      _ ≤ (cDAGRule + 200) * (6 * L5 * W) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hL_L5) hM_W)
      _ = (cDAGRule + 200) * (6 * L5) * W := (Nat.mul_assoc _ _ _).symm
  have hm5 : sC1 + sC2 + sC3 ≤ 25000 * L5 * W := by
    have hsC' : sC1 + sC2 + sC3 ≤ 25000 * L5 * M :=
      Nat.le_trans hsCons (le_of_eq (mul_cube_assoc 25000 (L + 5) M))
    exact Nat.le_trans hsC' (Nat.mul_le_mul_left _ hM_W)
  have hc_sum : 80000 * L5 + (cDAGRule + 200) * (6 * L5) + 24000 * L5 + 1000 * L5 +
      (cDAGRule + 200) * (6 * L5) + 25000 * L5 ≤ (cDAGRule + 200) * (400000 * L5) := by
    have h130 : 80000 * L5 + 24000 * L5 + 1000 * L5 + 25000 * L5 = 130000 * L5 := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    have h130c : 80000 * L5 + 24000 * L5 + 1000 * L5 + 25000 * L5 ≤ (cDAGRule + 200) * (130000 * L5) :=
      Nat.le_trans (le_of_eq h130) (Nat.le_mul_of_pos_left _ hc_ge)
    have h12 : (cDAGRule + 200) * (6 * L5) + (cDAGRule + 200) * (6 * L5) =
        (cDAGRule + 200) * (12 * L5) := by
      rw [← Nat.mul_add, ← Nat.add_mul]
    have hcomb : (cDAGRule + 200) * (130000 * L5) + (cDAGRule + 200) * (12 * L5) ≤
        (cDAGRule + 200) * (400000 * L5) := by
      rw [← Nat.mul_add]; refine Nat.mul_le_mul_left _ ?_
      calc 130000 * L5 + 12 * L5 = (130000 + 12) * L5 := (Nat.add_mul _ _ _).symm
        _ ≤ 400000 * L5 := Nat.mul_le_mul_right L5 (by decide)
    calc 80000 * L5 + (cDAGRule + 200) * (6 * L5) + 24000 * L5 + 1000 * L5 +
          (cDAGRule + 200) * (6 * L5) + 25000 * L5
        = (80000 * L5 + 24000 * L5 + 1000 * L5 + 25000 * L5) +
            ((cDAGRule + 200) * (6 * L5) + (cDAGRule + 200) * (6 * L5)) := by ac_rfl
      _ ≤ (cDAGRule + 200) * (130000 * L5) + (cDAGRule + 200) * (12 * L5) :=
          Nat.add_le_add h130c (le_of_eq h12)
      _ ≤ (cDAGRule + 200) * (400000 * L5) := hcomb
  have hsum := dag_five_term_sum_le hm1 hm2 hm3 hm4 hm5
  have hfac : (80000 * L5 + (cDAGRule + 200) * (6 * L5)) * W + 24000 * L5 * W + 1000 * L5 * W +
      (cDAGRule + 200) * (6 * L5) * W + 25000 * L5 * W =
      (80000 * L5 + (cDAGRule + 200) * (6 * L5) + 24000 * L5 + 1000 * L5 +
        (cDAGRule + 200) * (6 * L5) + 25000 * L5) * W := by
    simp only [← Nat.add_mul]
  have hfin := Nat.le_trans hsum (Nat.le_trans (le_of_eq hfac) (Nat.mul_le_mul_right W hc_sum))
  have hL5_eq : 400000 * L5 = 400000 * (L + 5) * (L + 5) * (L + 5) := by
    dsimp only [L5]; ac_rfl
  calc m * s₀ + (2 * m + 1) * (1000 * bH + 2000) + 1000 * m * sFs + sMid1 + 20 + sC1 + sC2 + sC3
      = m * s₀ + (2 * m + 1) * (1000 * bH + 2000) + 1000 * m * sFs + (sMid1 + 20) +
          (sC1 + sC2 + sC3) := by omega
    _ ≤ (cDAGRule + 200) * (400000 * L5) * W := hfin
    _ = (cDAGRule + 200) * (400000 * (L + 5) * (L + 5) * (L + 5)) * (B₁ * M) := by
        dsimp only [W]; rw [hL5_eq]

/-- Pure-`Nat` prep-size repack helper for `dag_bAllR_compile`. -/
private theorem dag_bAllR_prep_pack {s1 u1a u1b u1c u2a u2b u2c m1 m2 t1 t2 R : Nat}
    (hu2b : u2b ≤ t1) (hm : m1 ≤ m2)
    (h : s1 + (u1a + u1b + u1c) + (u2a + t1 + u2c) + (m2 + 20) + t2 ≤ R) :
    s1 + u1a + u1b + u1c + u2a + u2b + u2c + m1 + 20 ≤ R := by
  omega

/-- Linear tail bound helper for `dag_inner_branch_size_le`. -/
private theorem dag_inner_tail_lin {s1 sF sG sD bG bD bfD LM M : Nat}
    (hs1 : s1 ≤ M) (hF : sF ≤ M) (hG : sG ≤ LM) (hD : sD ≤ LM)
    (hbG : bG ≤ 2 * sG + 1) (hbD : bD ≤ 2 * sD + 1) (hbfD : bfD ≤ 2 * (sF + sD) + 1) (hM : 1 ≤ M) :
    s1 + (90 * bfD + 500 * (1 + sG + sF + 4)) + (90 * (1 + bG + bD) + 500 * (sF + sD + sG + 4)) +
        (700 * (sF + bG + bD) + 1000) ≤
      10000 * LM + 10000 * M := by
  omega

/-- Pure-`Nat` sum reorder helper for `dag_inner_branch_size_le`. -/
private theorem dag_inner_sum_aux {s1 u1 u2 k1 k2 t A B C : Nat}
    (hu1 : u1 ≤ A + k1) (hu2 : u2 ≤ B + k2) (ht : s1 + k1 + k2 + t ≤ C) :
    s1 + u1 + u2 + t ≤ A + B + C := by
  omega

/-- Pure-`Nat` inner-branch size helper for `dag_bAllR_compile` and `dag_bExL_compile`. -/
private theorem dag_inner_branch_size_le {M L l₁ l₂ s₁ sF sG sD bG bD bfD bMid : Nat}
    (hMpos : 1 ≤ M) (hL : 1 ≤ L) (hl1 : l₁ ≤ L + 1) (hl2 : l₂ ≤ L + 1)
    (hs1 : s₁ ≤ M) (hF : sF ≤ M) (hG : sG ≤ L * M) (hD : sD ≤ L * M)
    (hbG : bG ≤ 2 * sG + 1) (hbD : bD ≤ 2 * sD + 1) (hbfD : bfD ≤ 2 * (sF + sD) + 1)
    (hbMid : bMid ≤ 6 * (L + 5) * M)
    {u1 u2 : Nat}
    (hu1 : u1 ≤ 20000 * (l₁ + 3) * (l₁ + 3) * (1 + sG + sF + 2) + 90 * bfD + 500 * (1 + sG + sF + 4))
    (hu2 : u2 ≤ 20000 * (l₂ + 3) * (l₂ + 3) * (sF + sD + sG + 2) + 90 * (1 + bG + bD) +
      500 * (sF + sD + sG + 4)) :
    s₁ + u1 + u2 + ((cDAGRule + 20) * bMid + 20) +
        (700 * (sF + bG + bD) + 1000) ≤
      80000 * (L + 5) * (L + 5) * (L + 5) * M + (cDAGRule + 200) * (6 * (L + 5) * M) := by
  let L5 := (L + 5) * (L + 5) * (L + 5)
  have h1 : l₁ + 3 ≤ L + 5 := by omega
  have h2 : l₂ + 3 ≤ L + 5 := by omega
  have hLsq1 : (l₁ + 3) * (l₁ + 3) ≤ (L + 5) * (L + 5) := Nat.mul_le_mul h1 h1
  have hLsq2 : (l₂ + 3) * (l₂ + 3) ≤ (L + 5) * (L + 5) := Nat.mul_le_mul h2 h2
  have ha1 : 1 + sG + sF + 2 ≤ (L + 5) * M := by
    have : 1 + sG + sF + 2 ≤ L * M + 4 * M := by omega
    have h4 : L * M + 4 * M = (L + 4) * M := by rw [Nat.add_mul]
    exact Nat.le_trans this (Nat.le_trans (le_of_eq h4) (Nat.mul_le_mul_right M (by omega)))
  have ha2 : sF + sD + sG + 2 ≤ 2 * (L + 5) * M := by
    have : sF + sD + sG + 2 ≤ 2 * (L * M) + 3 * M := by omega
    have h3 : 2 * (L * M) + 3 * M ≤ 2 * (L * M + 5 * M) := by omega
    have h4 : 2 * (L * M + 5 * M) = 2 * ((L + 5) * M) := by rw [← Nat.add_mul L 5 M]
    exact Nat.le_trans this (Nat.le_trans h3 (Nat.le_trans (le_of_eq h4) (by rw [Nat.mul_assoc])))
  have hL25 : (L + 5) * (L + 5) * ((L + 5) * M) = L5 * M := (Nat.mul_assoc ((L + 5) * (L + 5)) (L + 5) M).symm
  have hL_L5 : L + 5 ≤ L5 :=
    Nat.le_mul_of_pos_left (L + 5) (Nat.mul_pos (by omega : 0 < L + 5) (by omega : 0 < L + 5))
  have hL5_pos : 1 ≤ L5 := Nat.le_trans (by omega : 1 ≤ L + 5) hL_L5
  have hM_L5M : M ≤ L5 * M := Nat.le_mul_of_pos_left M hL5_pos
  have hb1 : 20000 * (l₁ + 3) * (l₁ + 3) * (1 + sG + sF + 2) ≤ 20000 * L5 * M := by
    calc 20000 * (l₁ + 3) * (l₁ + 3) * (1 + sG + sF + 2)
        ≤ 20000 * ((L + 5) * (L + 5)) * ((L + 5) * M) :=
          Nat.mul_le_mul (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 20000 hLsq1) ha1
      _ = 20000 * L5 * M := by rw [Nat.mul_assoc, hL25, ← Nat.mul_assoc]
  have hb2 : 20000 * (l₂ + 3) * (l₂ + 3) * (sF + sD + sG + 2) ≤ 40000 * L5 * M := by
    calc 20000 * (l₂ + 3) * (l₂ + 3) * (sF + sD + sG + 2)
        ≤ 20000 * ((L + 5) * (L + 5)) * (2 * (L + 5) * M) :=
          Nat.mul_le_mul (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 20000 hLsq2) ha2
      _ = (20000 * 2) * L5 * M := by
          dsimp only [L5]; ac_rfl
      _ = 40000 * L5 * M := rfl
  have htail : s₁ + (90 * bfD + 500 * (1 + sG + sF + 4)) + (90 * (1 + bG + bD) + 500 * (sF + sD + sG + 4)) +
      (700 * (sF + bG + bD) + 1000) ≤ 20000 * L5 * M := by
    have hlin := dag_inner_tail_lin hs1 hF hG hD hbG hbD hbfD hMpos
    have hLM : L * M ≤ L5 * M := Nat.mul_le_mul_right M (by omega)
    calc _ ≤ 10000 * (L5 * M) + 10000 * (L5 * M) :=
          Nat.le_trans hlin (Nat.add_le_add (Nat.mul_le_mul_left 10000 hLM) (Nat.mul_le_mul_left 10000 hM_L5M))
      _ = (10000 + 10000) * (L5 * M) := (Nat.add_mul 10000 10000 (L5 * M)).symm
      _ = 20000 * L5 * M := (Nat.mul_assoc 20000 L5 M).symm
  have hc_mid : (cDAGRule + 20) * bMid + 20 ≤ (cDAGRule + 200) * (6 * (L + 5) * M) := by
    have hc200 : 2000 ≤ cDAGRule := cDAGRule_ge_2000
    have h1' : (cDAGRule + 20) * bMid ≤ (cDAGRule + 20) * (6 * (L + 5) * M) :=
      Nat.mul_le_mul_left _ hbMid
    have h6pos : 1 ≤ 6 * (L + 5) * M := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hMpos
    have h20 : 20 ≤ 180 * (6 * (L + 5) * M) := by
      have : 180 ≤ 180 * (6 * (L + 5) * M) := Nat.le_mul_of_pos_right 180 h6pos; omega
    calc (cDAGRule + 20) * bMid + 20
        ≤ (cDAGRule + 20) * (6 * (L + 5) * M) + 180 * (6 * (L + 5) * M) := Nat.add_le_add h1' h20
      _ = (cDAGRule + 200) * (6 * (L + 5) * M) := by rw [← Nat.add_mul]
  have hsum : s₁ + u1 + u2 + (700 * (sF + bG + bD) + 1000) ≤
      80000 * (L + 5) * (L + 5) * (L + 5) * M := by
    rw [Nat.add_assoc (20000 * (l₁ + 3) * (l₁ + 3) * (1 + sG + sF + 2))] at hu1
    rw [Nat.add_assoc (20000 * (l₂ + 3) * (l₂ + 3) * (sF + sD + sG + 2))] at hu2
    have hu1b := Nat.le_trans hu1 (Nat.add_le_add_right hb1 _)
    have hu2b := Nat.le_trans hu2 (Nat.add_le_add_right hb2 _)
    have hre := dag_inner_sum_aux hu1b hu2b htail
    have h80 : 20000 * L5 * M + 40000 * L5 * M + 20000 * L5 * M =
        80000 * (L + 5) * (L + 5) * (L + 5) * M := by
      calc 20000 * L5 * M + 40000 * L5 * M + 20000 * L5 * M
          = ((20000 + 40000) + 20000) * L5 * M := by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        _ = 80000 * L5 * M := rfl
        _ = 80000 * (L + 5) * (L + 5) * (L + 5) * M := by dsimp only [L5]; ac_rfl
    exact Nat.le_trans hre (le_of_eq h80)
  have hfin := Nat.add_le_add hsum hc_mid
  calc s₁ + u1 + u2 + ((cDAGRule + 20) * bMid + 20) + (700 * (sF + bG + bD) + 1000)
      = (s₁ + u1 + u2 + (700 * (sF + bG + bD) + 1000)) + ((cDAGRule + 20) * bMid + 20) := by omega
    _ ≤ _ := hfin

/-- Linear tail bound helper for `dag_quant_outer_cons_size_le`. -/
private theorem dag_outer_tail_lin {bFb sOpp bMain LM M : Nat}
    (hbFb : bFb ≤ 2 * M + 1) (hsOpp : sOpp ≤ LM) (hbMain : bMain ≤ 2 * LM + 1) (hM : 1 ≤ M) :
    90 * bMain + 500 * (bFb + sOpp + 4) ≤ 1000 * LM + 4000 * M := by
  omega

/-- Pure-`Nat` outer `cons` size helper for `dag_bAllR_compile` and `dag_bExL_compile`. -/
private theorem dag_quant_outer_cons_size_le {M L lOpp bFb sOpp bMain : Nat}
    (hMpos : 1 ≤ M) (hL : 1 ≤ L) (hl : lOpp ≤ L + 1)
    (hbFb : bFb ≤ 2 * M + 1) (hsOpp : sOpp ≤ L * M) (hbMain : bMain ≤ 2 * (L * M) + 1) :
    20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2) + 90 * bMain + 500 * (bFb + sOpp + 4) ≤
      25000 * (L + 5) * (L + 5) * (L + 5) * M := by
  let L5 := (L + 5) * (L + 5) * (L + 5)
  have hLD : lOpp + 3 ≤ L + 5 := by omega
  have hsq : (lOpp + 3) * (lOpp + 3) ≤ (L + 5) * (L + 5) := Nat.mul_le_mul hLD hLD
  have hsum : bFb + sOpp + 2 ≤ (L + 5) * M := by
    have : bFb + sOpp + 2 ≤ L * M + 5 * M := by omega
    have h5 : L * M + 5 * M = (L + 5) * M := (Nat.add_mul L 5 M).symm
    omega
  have hbig : 20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2) ≤ 20000 * L5 * M := by
    calc 20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2)
        ≤ 20000 * ((L + 5) * (L + 5)) * ((L + 5) * M) :=
          Nat.mul_le_mul (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 20000 hsq) hsum
      _ = 20000 * L5 * M := by
          dsimp only [L5]; rw [← Nat.mul_assoc 20000 ((L + 5) * (L + 5)) (L + 5), Nat.mul_assoc _ _ M]
  have hL_L5 : L + 5 ≤ L5 :=
    Nat.le_mul_of_pos_left (L + 5) (Nat.mul_pos (by omega : 0 < L + 5) (by omega : 0 < L + 5))
  have hL5_pos : 1 ≤ L5 := Nat.le_trans (by omega : 1 ≤ L + 5) hL_L5
  have hrest : 90 * bMain + 500 * (bFb + sOpp + 4) ≤ 5000 * L5 * M := by
    have hlin := dag_outer_tail_lin hbFb hsOpp hbMain hMpos
    have hLM : L * M ≤ L5 * M := Nat.mul_le_mul_right M (by omega)
    have hMM : M ≤ L5 * M := Nat.le_mul_of_pos_left M hL5_pos
    calc _ ≤ 1000 * (L5 * M) + 4000 * (L5 * M) :=
          Nat.le_trans hlin (Nat.add_le_add (Nat.mul_le_mul_left 1000 hLM) (Nat.mul_le_mul_left 4000 hMM))
      _ = (1000 + 4000) * (L5 * M) := (Nat.add_mul 1000 4000 (L5 * M)).symm
      _ = 5000 * L5 * M := (Nat.mul_assoc 5000 L5 M).symm
  have hadd := Nat.add_le_add hbig hrest
  calc 20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2) + 90 * bMain + 500 * (bFb + sOpp + 4)
      = 20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2) + (90 * bMain + 500 * (bFb + sOpp + 4)) := by ac_rfl
    _ ≤ 20000 * L5 * M + 5000 * L5 * M := hadd
    _ = (20000 + 5000) * L5 * M := by rw [← Nat.add_mul, ← Nat.add_mul]
    _ = 25000 * L5 * M := rfl
    _ = 25000 * (L + 5) * (L + 5) * (L + 5) * M := by
        dsimp only [L5]; ac_rfl

/-- Pure-`Nat` depth bounds for `dag_bAllR_compile` and `dag_bExL_compile`. -/
private theorem dag_bAllR_bExL_depth_le
    {dFb dFi dFG dFD dFs bG bD bFiD lG lD lG1 lD1 lFG1 lFs dBase lMax d : Nat}
    (h1 : dFb ≤ dBase) (h2 : dFi ≤ dBase) (h3 : dFG ≤ dBase) (h4 : dFD ≤ dBase)
    (h5 : dFs + lFs ≤ dBase + lMax)
    (hbG : bG ≤ lG + dFG + 1) (hbD : bD ≤ lD + dFD + 1) (hbfD : bFiD ≤ lD1 + max dFi dFD + 1)
    (hlG : lG ≤ lMax) (hlD : lD ≤ lMax) (hlG1 : lG1 ≤ lMax) (hlD1 : lD1 ≤ lMax) (hlFG1 : lFG1 ≤ lMax)
    (hd : dBase + lMax + 120 ≤ d) :
    (max bFiD (max 0 dFG + lG1 + 2) + 28 ≤ d) ∧
    (max (max 0 bG + 1) (max dFi dFD + lD1 + 2) + 28 ≤ d) ∧
    (max bG (max dFi bD) + 60 ≤ d) ∧
    (max (max bG (bD + 1) + 1) (dFs + lFs + 1) + 16 ≤ d) ∧
    (max bG (max bD dFb) + 60 ≤ d) ∧
    (max bG (max dFb dFD + lD1 + 2) + 28 ≤ d) ∧
    (max bD (max 0 (max dFi dFG) + lFG1 + 2) + 28 ≤ d) ∧
    (max (lG1 + max dFi dFG + 1) bD + 60 ≤ d) ∧
    (max bD (max dFi dFG + lG1 + 2) + 28 ≤ d) ∧
    (max dFi (max bG bD) + 12 ≤ d) ∧
    (max (max bG bD + 1) (dFs + lFs + 2) + 8 ≤ d) ∧
    (max dFb (max bG bD) + 12 ≤ d) ∧
    (max bD (max dFb dFG + lG1 + 2) + 28 ≤ d) := by
  omega

/-- Shared bounded universal-right rule compiler on `bformSequent` (`V0Proof` and `V0ExtProof`). -/
theorem dag_bAllR_compile {Γ Δ : List SigmaB0Form} (x z : Nat) (b : NumTerm) (φ ψ : SigmaB0Form)
    (hfb : b.maxVar < z) (hfG : ∀ γ ∈ Γ, γ.maxVar < z) (hfD : ∀ δ ∈ Δ, δ.maxVar < z)
    (hψ : ∀ i ρ E, bformTranslate (updateEnv ρ z i) E ψ = bformTranslate (updateEnv ρ x i) E φ)
    (hih : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (.lt (.var z) b :: Γ) (ψ :: Δ))) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (.bAll x b φ :: Δ)) := by
  obtain ⟨cD₁, dC₁, e₁, h1⟩ := hih
  let eb := max 1 b.polyExp
  let Δ' := SigmaB0Form.bAll x b φ :: Δ
  let cD := max (max cD₁ (eb + (eb + 1) * max φ.bformLogCoeff (ψ.bformLogCoeff + cD₁)))
    (max (bformListLogCoeff Γ) (bformListLogCoeff Δ'))
  let dC₀ := max (max dC₁ φ.bformDepthConst) (max (bformListDepthConst Γ) (bformListDepthConst Δ'))
  let dC := dC₀ + (Γ.length + Δ.length + 12) + 120
  let eBase := max (max (eb * e₁) (eb + eb * φ.bformSizeExp)) (max (bformListSizeExp Γ) (bformListSizeExp Δ'))
  let L := Γ.length + Δ.length + 12
  let C := 400000 * (L + 5) * (L + 5) * (L + 5)
  have hLpos : 1 ≤ L := by dsimp only [L]; omega
  have hCpos : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  refine ⟨cD, dC, eBase + eb + cDAGRulePow + C, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  let B₁ := B ^ eb
  have hBB1 : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eb]; omega) B
  have hE1 : BFormEnvBounded B₁ D S E := hE.mono hBB1 (Nat.le_refl D) (Nat.le_refl S)
  let Fb := bformTranslate ρ E (.bAll x b φ)
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  let m := b.evalLen ρ (fun U => (E U).length)
  have hm_le : m ≤ B₁ := Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 b.polyExp))
  by_cases hm0 : m = 0
  · have htop_mem : .top ∈ Δ'.map (bformTranslate ρ E) := by
      have : Fb = .top := by simp [Fb, bformTranslate, m, hm0, bBigAnd]
      rw [← this]; exact List.mem_cons_self
    refine dag_seq_top_mem_compile (cD := cD) (dC₀ := dC₀) (eBase := eBase) (eb := eb)
      (C := C) (L := L) hB hS hE ρ hρ
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (by dsimp only [L, Δ']; simp only [List.length_cons]; omega)
      (by
        dsimp only [C]
        have hL2 : (L + 2) * (L + 2) ≤ (L + 5) * (L + 5) := Nat.mul_le_mul (by omega) (by omega)
        have h5 : (L + 5) * (L + 5) ≤ (L + 5) * (L + 5) * (L + 5) := Nat.le_mul_of_pos_right _ (by omega)
        calc 2000 * (L + 2) * (L + 2) = 2000 * ((L + 2) * (L + 2)) := by rw [Nat.mul_assoc]
          _ ≤ 2000 * ((L + 5) * (L + 5) * (L + 5)) := Nat.mul_le_mul_left 2000 (Nat.le_trans hL2 h5)
          _ ≤ 400000 * ((L + 5) * (L + 5) * (L + 5)) := Nat.mul_le_mul_right _ (by decide)
          _ = 400000 * (L + 5) * (L + 5) * (L + 5) := by ac_rfl)
      (by dsimp only [dC, Δ'] at hd; simp only [List.length_cons] at *; omega)
      htop_mem
  · let fs := (List.range m).map fun i => bformTranslate (updateEnv ρ x i) E φ
    let M := B ^ eBase * S
    have hMpos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hDFG := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ Γ
      (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
    have hDFD' := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ Δ'
      (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
    have hDF_max : bMaxDepth (Δ'.map (bformTranslate ρ E)) = max Fb.bDepth (bMaxDepth FΔ) := by
      simp only [Δ', List.map_cons, bMaxDepth, Fb, FΔ]
    have hDFb : Fb.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : Fb.bDepth ≤ bMaxDepth (Δ'.map (bformTranslate ρ E)) := by rw [hDF_max]; omega
      omega
    have hDFD : bMaxDepth FΔ ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : bMaxDepth FΔ ≤ bMaxDepth (Δ'.map (bformTranslate ρ E)) := by rw [hDF_max]; omega
      omega
    have ⟨hDfs_log, hSfs'⟩ := bformTranslate_range_bounds (cD := cD) (dC₀ := dC₀) (eBase := eBase)
      hB hS (Nat.le_max_left 1 b.polyExp) hE ρ hρ x m φ hm_le
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (eb + 1) (Nat.le_max_left _ _)) eb)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hSfs : bSumSize fs ≤ M := hSfs'
    have hlogG : Nat.log2 FΓ.length ≤ L := by
      have := nat_log2_le_self_local FΓ.length; have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
    have hlogD : Nat.log2 FΔ.length ≤ L := by
      have := nat_log2_le_self_local FΔ.length; have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
    have hlogG1 : Nat.log2 (FΓ.length + 1) ≤ L := by
      have := nat_log2_le_self_local (FΓ.length + 1)
      have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
    have hlogD1 : Nat.log2 (FΔ.length + 1) ≤ L := by
      have := nat_log2_le_self_local (FΔ.length + 1)
      have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
    have hDG := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDD := bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    let H := BForm.and (bBigAnd FΓ) (.neg (balOr FΔ))
    let s₀ := 80000 * (L + 5) * (L + 5) * (L + 5) * M + (cDAGRule + 200) * (6 * (L + 5) * M)
    have hG := bSumSize_map_le_bound (eBase := eBase) (L := L) hB hS hE ρ hρ Γ
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (by dsimp only [L]; omega)
    have hD := bSumSize_map_le_bound (eBase := eBase) (L := L) hB hS hE ρ hρ Δ
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (by dsimp only [L]; omega)
    have hhd : D + cD * (Nat.log2 B + 1) + dC₀ + L + 120 ≤ d := by dsimp only [dC, L] at hd; omega
    have hall : ∀ i < fs.length, DAGDerives d s₀ (.imp H (fs.getD i .top)) := fun i hi => by
      have hilt : i < m := by simp [fs] at hi; exact hi
      have hρi : ∀ y, updateEnv ρ z i y ≤ B₁ := fun y => by
        by_cases hy : y = z
        · subst hy; rw [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hilt) hm_le
        · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB1
      have hd1 : D + cD₁ * (Nat.log2 B₁ + 1) + dC₁ ≤ d := by
        have hlogB1 : Nat.log2 B₁ + 1 ≤ (eb + 1) * (Nat.log2 B + 1) := by
          have := nat_log2_pow_le B eb; dsimp only [B₁]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hce : eb + (eb + 1) * (ψ.bformLogCoeff + cD₁) ≤ cD := by
          have h1' : eb + (eb + 1) * max φ.bformLogCoeff (ψ.bformLogCoeff + cD₁) ≤ cD :=
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          have h2' := Nat.mul_le_mul_left (eb + 1) (Nat.le_max_right φ.bformLogCoeff (ψ.bformLogCoeff + cD₁))
          omega
        have hmul : cD₁ * (Nat.log2 B₁ + 1) ≤ cD * (Nat.log2 B + 1) :=
          calc cD₁ * (Nat.log2 B₁ + 1) ≤ cD₁ * ((eb + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul_left _ hlogB1
            _ = ((eb + 1) * cD₁) * (Nat.log2 B + 1) := by ac_rfl
            _ ≤ cD * (Nat.log2 B + 1) := Nat.mul_le_mul_right _ (by
                have := Nat.mul_le_mul_left (eb + 1) (Nat.le_add_left cD₁ ψ.bformLogCoeff); omega)
        have hdc1 : dC₁ ≤ dC₀ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        dsimp only [dC] at hd; omega
      have hpi := h1 B₁ D S d (Nat.le_trans hB hBB1) hS (updateEnv ρ z i) E hρi hE1 hd1
      have hlt_top : bformTranslate (updateEnv ρ z i) E (.lt (.var z) b) = .top := by
        dsimp only [bformTranslate]
        rw [evalLen_update_above b _ _ z i hfb, ite_eq_left_iff]
        intro hc; exact (hc (by simp [NumTerm.evalLen, updateEnv_same]; exact hilt)).elim
      have hG_eq : Γ.map (bformTranslate (updateEnv ρ z i) E) = FΓ := List.map_congr_left fun γ hγ =>
        bformTranslate_update_above E γ ρ z i (hfG γ hγ)
      have hD_eq : Δ.map (bformTranslate (updateEnv ρ z i) E) = FΔ := List.map_congr_left fun δ hδ =>
        bformTranslate_update_above E δ ρ z i (hfD δ hδ)
      have hfi_eq : bformTranslate (updateEnv ρ z i) E ψ = fs.getD i .top := by
        rw [hψ i ρ E]; simp [fs, hilt]
      dsimp only [bformSequent] at hpi
      rw [List.map_cons, List.map_cons, hlt_top, hG_eq, hD_eq, hfi_eq] at hpi
      change DAGDerives d (B₁ ^ e₁ * S) (.imp (bBigAnd (.top :: FΓ)) (balOr (fs.getD i .top :: FΔ))) at hpi
      let fi := fs.getD i .top
      have hmem : fi ∈ fs := List.mem_map.mpr ⟨i, List.mem_range.mpr hilt, by simp [fi, fs, hilt]⟩
      have hfiD : fi.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ :=
        Nat.le_trans (bDepth_le_bMaxDepth_of_mem hmem) (Nat.le_trans (Nat.le_add_right _ _) hDfs_log)
      have hfiS : fi.bSize ≤ M := Nat.le_trans (bSize_le_bSumSize_of_mem hmem) hSfs
      have hbfD := bDepth_balOr_le (fi :: FΔ) (bMaxDepth (fi :: FΔ)) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
      have hbfD' : (balOr (fi :: FΔ)).bDepth ≤
          Nat.log2 (FΔ.length + 1) + max fi.bDepth (bMaxDepth FΔ) + 1 := by
        simpa only [List.length_cons, bMaxDepth] using hbfD
      have hD_all := dag_bAllR_bExL_depth_le
        (dFb := Fb.bDepth) (dFi := fi.bDepth) (dFG := bMaxDepth FΓ) (dFD := bMaxDepth FΔ)
        (dFs := bMaxDepth fs) (bG := (bBigAnd FΓ).bDepth) (bD := (balOr FΔ).bDepth)
        (bFiD := (balOr (fi :: FΔ)).bDepth)
        (lG := Nat.log2 FΓ.length) (lD := Nat.log2 FΔ.length)
        (lG1 := Nat.log2 (FΓ.length + 1)) (lD1 := Nat.log2 (FΔ.length + 1))
        (lFG1 := Nat.log2 (FΓ.length + 1)) (lFs := Nat.log2 fs.length)
        (dBase := D + cD * (Nat.log2 B + 1) + dC₀) (lMax := L) (d := d)
        hDFb hfiD hDFG hDFD (Nat.le_trans hDfs_log (Nat.le_add_right _ L))
        hDG hDD hbfD' hlogG hlogD hlogG1 hlogD1 hlogG1 hhd
      have hu1 := dag_uncons_bBigAnd_L hpi hD_all.1
      have hu2 := dag_uncons_balOr_R hu1 (by simpa only [BForm.bDepth] using hD_all.2.1)
      have hpr := dag_bAllR_prep_rule hu2 hD_all.2.2.1
      refine hpr.mono (Nat.le_refl d) ?_
      have hs1 : B₁ ^ e₁ * S ≤ M := by
        have hpow : B₁ ^ e₁ = B ^ (eb * e₁) := (Nat.pow_mul B eb e₁).symm
        dsimp only [B₁, M]; rw [hpow]
        exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
      have hbfS : (balOr (fi :: FΔ)).bSize ≤ 2 * (fi.bSize + bSumSize FΔ) + 1 := by
        simpa only [bSumSize] using bSize_balOr_le (fi :: FΔ)
      have hlenG : FΓ.length ≤ L + 1 := by have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
      have hlenD : FΔ.length ≤ L + 1 := by have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
      have hbG_le := bSize_bBigAnd_le FΓ
      have hbD_le := bSize_balOr_le FΔ
      have hbMid_le : 1 + (bBigAnd FΓ).bSize + fi.bSize + (balOr FΔ).bSize + 1 ≤ 6 * (L + 5) * M := by
        have h6 : 6 * (L + 5) * M = 6 * (L * M) + 30 * M := by
          rw [Nat.mul_assoc 6 (L + 5) M, Nat.add_mul L 5 M, Nat.mul_add 6 (L * M) (5 * M), ← Nat.mul_assoc 6 5 M]
        have h2G : (bBigAnd FΓ).bSize ≤ 2 * (L * M) + 1 :=
          Nat.le_trans hbG_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hG) 1)
        have h2D : (balOr FΔ).bSize ≤ 2 * (L * M) + 1 :=
          Nat.le_trans hbD_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hD) 1)
        have h4 : 1 + (bBigAnd FΓ).bSize + fi.bSize + (balOr FΔ).bSize + 1 ≤ 6 * (L * M) + 30 * M := by
          clear h6; exact by
            have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h2G 1) hfiS) h2D
            have hM4 : 4 ≤ 29 * M := by clear h2G h2D this; omega
            clear h2G h2D; omega
        exact Nat.le_trans h4 (le_of_eq h6.symm)
      have h1add : 1 + bSumSize FΓ + 2 ≤ 1 + bSumSize FΓ + fi.bSize + 2 := Nat.add_le_add_right (Nat.le_add_right _ _) 2
      have h2add : 1 + bSumSize FΓ + 4 ≤ 1 + bSumSize FΓ + fi.bSize + 4 := Nat.add_le_add_right (Nat.le_add_right _ _) 4
      have hu1' : 20000 * (FΓ.length + 3) * (FΓ.length + 3) * (1 + bSumSize FΓ + 2) +
            90 * (balOr (fi :: FΔ)).bSize + 500 * (1 + bSumSize FΓ + 4) ≤
          20000 * (FΓ.length + 3) * (FΓ.length + 3) * (1 + bSumSize FΓ + fi.bSize + 2) +
            90 * (balOr (fi :: FΔ)).bSize + 500 * (1 + bSumSize FΓ + fi.bSize + 4) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h1add) _) (Nat.mul_le_mul_left 500 h2add)
      have h3add : fi.bSize + bSumSize FΔ + 2 ≤ fi.bSize + bSumSize FΔ + bSumSize FΓ + 2 :=
        Nat.add_le_add_right (Nat.le_add_right _ _) 2
      have h4add : fi.bSize + bSumSize FΔ + 4 ≤ fi.bSize + bSumSize FΔ + bSumSize FΓ + 4 :=
        Nat.add_le_add_right (Nat.le_add_right _ _) 4
      have hu2' : 20000 * (FΔ.length + 3) * (FΔ.length + 3) * (fi.bSize + bSumSize FΔ + 2) +
            90 * (1 + (bBigAnd FΓ).bSize + (balOr FΔ).bSize) + 500 * (fi.bSize + bSumSize FΔ + 4) ≤
          20000 * (FΔ.length + 3) * (FΔ.length + 3) * (fi.bSize + bSumSize FΔ + bSumSize FΓ + 2) +
            90 * (1 + (bBigAnd FΓ).bSize + (balOr FΔ).bSize) + 500 * (fi.bSize + bSumSize FΔ + bSumSize FΓ + 4) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h3add) _) (Nat.mul_le_mul_left 500 h4add)
      have h_inner := dag_inner_branch_size_le hMpos hLpos hlenG hlenD hs1 hfiS hG hD
        hbG_le hbD_le hbfS hbMid_le hu1' hu2'
      have hle_and : (BForm.and .top (bBigAnd FΓ)).bSize ≤ 1 + (bBigAnd FΓ).bSize + (balOr FΔ).bSize := by
        have hpos := (balOr FΔ).bSize_pos
        have heq : (BForm.and .top (bBigAnd FΓ)).bSize = 1 + (bBigAnd FΓ).bSize + 1 := rfl
        rw [heq]; omega
      have h90 : 90 * (BForm.and .top (bBigAnd FΓ)).bSize ≤
          90 * (1 + (bBigAnd FΓ).bSize + (balOr FΔ).bSize) := Nat.mul_le_mul_left 90 hle_and
      have hmid_le : (cDAGRule + 20) * (1 + (bBigAnd FΓ).bSize + fi.bSize + (balOr FΔ).bSize) ≤
          (cDAGRule + 20) * (1 + (bBigAnd FΓ).bSize + fi.bSize + (balOr FΔ).bSize + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      have htop1 : BForm.top.bSize = 1 := rfl
      rw [htop1]
      exact dag_bAllR_prep_pack h90 hmid_le h_inner
    have hD_outer := dag_bAllR_bExL_depth_le
      (dFb := Fb.bDepth) (dFi := 0) (dFG := bMaxDepth FΓ) (dFD := bMaxDepth FΔ)
      (dFs := bMaxDepth fs) (bG := (bBigAnd FΓ).bDepth) (bD := (balOr FΔ).bDepth)
      (bFiD := 0) (lG := Nat.log2 FΓ.length) (lD := Nat.log2 FΔ.length)
      (lG1 := Nat.log2 (FΓ.length + 1)) (lD1 := Nat.log2 (FΔ.length + 1))
      (lFG1 := Nat.log2 (FΓ.length + 1)) (lFs := Nat.log2 fs.length)
      (dBase := D + cD * (Nat.log2 B + 1) + dC₀) (lMax := L) (d := d)
      hDFb (Nat.zero_le _) hDFG hDFD (Nat.le_trans hDfs_log (Nat.le_add_right _ L)) hDG hDD (Nat.zero_le _)
      hlogG hlogD hlogG1 hlogD1 hlogG1 hhd
    have hbi := dag_bBigAnd_intro H fs hall (by simpa only [H, BForm.bDepth] using hD_outer.2.2.2.1)
    change DAGDerives d _ (.imp H Fb) at hbi
    have hpost := dag_bAllR_post_rule hbi hD_outer.2.2.2.2.1
    have hcons := dag_cons_balOr_R hpost hD_outer.2.2.2.2.2.1
    change DAGDerives d _ (bformSequent ρ E Γ Δ') at hcons
    refine hcons.mono (Nat.le_refl d) ?_
    have hB1_pos : 1 ≤ B₁ := Nat.pow_pos (by omega)
    have hm_len : fs.length ≤ B₁ := by simp [fs]; exact hm_le
    have hbG := bSize_bBigAnd_le FΓ
    have hbD := bSize_balOr_le FΔ
    have hbG' : (bBigAnd FΓ).bSize ≤ 2 * (L * M) + 1 :=
      Nat.le_trans hbG (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hG) 1)
    have hbD' : (balOr FΔ).bSize ≤ 2 * (L * M) + 1 :=
      Nat.le_trans hbD (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hD) 1)
    have hbFb : Fb.bSize ≤ 2 * bSumSize fs + 1 := by
      have hFb_eq : Fb = bBigAnd fs := rfl
      rw [hFb_eq]; exact bSize_bBigAnd_le fs
    have hFb_M : Fb.bSize ≤ 2 * M + 1 :=
      Nat.le_trans hbFb (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hSfs) 1)
    have h6eq : 6 * (L + 5) * M = 6 * (L * M) + 30 * M := by
      rw [Nat.mul_assoc 6 (L + 5) M, Nat.add_mul L 5 M, Nat.mul_add 6 (L * M) (5 * M), ← Nat.mul_assoc 6 5 M]
    have hbH : H.bSize ≤ 6 * (L + 5) * M := by
      have hHdef : H.bSize = (bBigAnd FΓ).bSize + ((balOr FΔ).bSize + 1) + 1 := rfl
      rw [hHdef]
      have h1 : (bBigAnd FΓ).bSize + ((balOr FΔ).bSize + 1) + 1 ≤ 6 * (L * M) + 30 * M := by
        clear h6eq; omega
      exact Nat.le_trans h1 (le_of_eq h6eq.symm)
    have hsMid : (cDAGRule + 20) * ((bBigAnd FΓ).bSize + (balOr FΔ).bSize + Fb.bSize + 1) + 20 ≤
        (cDAGRule + 200) * (6 * (L + 5) * M) := by
      have hc200 : 2000 ≤ cDAGRule := cDAGRule_ge_2000
      have h1' : (bBigAnd FΓ).bSize + (balOr FΔ).bSize + Fb.bSize + 1 ≤ 6 * (L * M) + 30 * M := by
        clear h6eq hbH; omega
      have h1'' : (bBigAnd FΓ).bSize + (balOr FΔ).bSize + Fb.bSize + 1 ≤ 6 * (L + 5) * M :=
        Nat.le_trans h1' (le_of_eq h6eq.symm)
      have h2' := Nat.mul_le_mul_left (cDAGRule + 20) h1''
      have h6pos : 1 ≤ 6 * (L + 5) * M := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hMpos
      have h20 : 20 ≤ 180 * (6 * (L + 5) * M) := by
        have : 180 ≤ 180 * (6 * (L + 5) * M) := Nat.le_mul_of_pos_right 180 h6pos; omega
      calc _ ≤ (cDAGRule + 20) * (6 * (L + 5) * M) + 180 * (6 * (L + 5) * M) := Nat.add_le_add h2' h20
        _ = (cDAGRule + 200) * (6 * (L + 5) * M) := by rw [← Nat.add_mul]
    have hLD_len : FΔ.length ≤ L + 1 := by
      have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
    have hsCons := dag_quant_outer_cons_size_le hMpos hLpos hLD_len hFb_M hD hbG'
    have hmain := dag_quant_intro_elim_size_le
      (s₀ := s₀)
      (sMid1 := (cDAGRule + 20) * ((bBigAnd FΓ).bSize + (balOr FΔ).bSize + Fb.bSize + 1))
      hB1_pos hMpos hm_len hLpos (le_of_eq rfl) hbH hSfs hsMid hsCons
    have hpow := dag_const_rule_pow_le (S := S) hB hCpos (eBase := eBase + eb)
    have hBM : (cDAGRule + 200) * (400000 * (L + 5) * (L + 5) * (L + 5)) * (B₁ * M) =
        (cDAGRule + 200) * C * (B ^ (eBase + eb) * S) := by
      dsimp only [C, M, B₁]; rw [← Nat.mul_assoc (B ^ eb) (B ^ eBase) S, ← Nat.pow_add, Nat.add_comm eb eBase]
    exact Nat.le_trans hmain (Nat.le_trans (le_of_eq hBM) hpow)

/-- Pure-`Nat` prep-size repack helper for `dag_bExL_compile`. -/
private theorem dag_bExL_prep_pack {s1 u1a u1b u1c m1 m2 u2a u2b u2c c1a c1b t1 R : Nat}
    (hm : m1 ≤ m2) (hc : c1a + c1b ≤ t1)
    (h : s1 + (u1a + u1b + u1c) + (u2a + u2b + u2c) + (m2 + 20) + t1 ≤ R) :
    s1 + u1a + u1b + u1c + m1 + 20 + u2a + u2b + u2c + c1a + c1b ≤ R := by
  omega

/-- Pure-`Nat` outer-size repack helper for `dag_bExL_compile`. -/
private theorem dag_bExL_outer_pack {m s₀ bH sFs q1 q2 sUnc1 sMid1 c1 c2 c3 R : Nat}
    (hq1 : q1 ≤ 1000 * bH + 2000) (hq2 : q2 ≤ 1000 * m * sFs) (hunc : sUnc1 + 600 ≤ sMid1 + 20)
    (h : m * s₀ + (2 * m + 1) * (1000 * bH + 2000) + 1000 * m * sFs + sMid1 + 20 + c1 + c2 + c3 ≤ R) :
    m * s₀ + (2 * m + 1) * q1 + q2 + sUnc1 + 600 + c1 + c2 + c3 ≤ R := by
  have hmul : (2 * m + 1) * q1 ≤ (2 * m + 1) * (1000 * bH + 2000) := Nat.mul_le_mul_left _ hq1
  omega

/-- Pure-`Nat` bound for `dag_seq_bot_mem_compile`. -/
private theorem dag_bot_mem_pow_le {B S L : Nat} (_hB : 2 ≤ B) (hS : 1 ≤ S)
    {M : Nat} (hM : B ^ 0 * S ≤ M) (hs1 : Nat)
    (hs1_le : hs1 ≤ L * M) (hs2 : Nat) (hs2_le : hs2 ≤ L * M) :
    600 * (Nat.log2 L + 2) * (hs1 + 1) + (2 * hs2 + 3) +
      90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130 ≤
      B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M) := by
  have hMpos : 1 ≤ M := Nat.le_trans (by simp; exact hS) hM
  have hlog : Nat.log2 L + 2 ≤ L + 2 := Nat.add_le_add_right (nat_log2_le_self_local L) 2
  have h1 : hs1 + 1 ≤ (L + 1) * M := by
    calc hs1 + 1 ≤ L * M + M := Nat.add_le_add hs1_le hMpos
      _ = (L + 1) * M := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : 600 * (Nat.log2 L + 2) * (hs1 + 1) ≤ 600 * (L + 2) * (L + 2) * M := by
    calc 600 * (Nat.log2 L + 2) * (hs1 + 1)
        ≤ 600 * (L + 2) * ((L + 1) * M) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 600 hlog) h1
      _ ≤ 600 * (L + 2) * ((L + 2) * M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M (by omega))
      _ = 600 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
  have h4L2 : 4 ≤ (L + 2) * (L + 2) := Nat.mul_le_mul (by omega : 2 ≤ L + 2) (by omega : 2 ≤ L + 2)
  have hL_le : L ≤ (L + 2) * (L + 2) :=
    Nat.le_trans (by omega : L ≤ L + 2) (Nat.le_mul_of_pos_right _ (by omega))
  have h184L : 184 * (L * M) ≤ 184 * (L + 2) * (L + 2) * M := by
    calc 184 * (L * M) = 184 * L * M := by rw [Nat.mul_assoc]
      _ ≤ 184 * ((L + 2) * (L + 2)) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 184 hL_le)
      _ = 184 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
  have h182L : 182 * (L * M) ≤ 182 * (L + 2) * (L + 2) * M := by
    calc 182 * (L * M) = 182 * L * M := by rw [Nat.mul_assoc]
      _ ≤ 182 * ((L + 2) * (L + 2)) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 182 hL_le)
      _ = 182 * (L + 2) * (L + 2) * M := by simp only [Nat.mul_assoc]
  have h2500M : 2500 ≤ 1000 * (L + 2) * (L + 2) * M := by
    have h4000 : 2500 ≤ 1000 * ((L + 2) * (L + 2)) :=
      Nat.le_trans (by decide : 2500 ≤ 1000 * 4) (Nat.mul_le_mul_left 1000 h4L2)
    exact Nat.le_trans (Nat.le_mul_of_pos_right 2500 hMpos)
      (Nat.mul_le_mul_right M (by rw [Nat.mul_assoc]; exact h4000))
  have h3 : (2 * hs2 + 3) + 90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130 ≤
      1400 * (L + 2) * (L + 2) * M := by
    have h1' : (2 * hs2 + 3) + 90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130 =
        180 * hs1 + 182 * hs2 + 2203 := by omega
    have h2' : 180 * hs1 + 182 * hs2 + 2203 ≤
        184 * (L * M) + 182 * (L * M) + 2500 := by
      have ha := Nat.le_trans (Nat.mul_le_mul_left 180 hs1_le)
        (Nat.mul_le_mul_right (L * M) (by decide : 180 ≤ 184))
      have hb := Nat.mul_le_mul_left 182 hs2_le
      exact Nat.add_le_add (Nat.add_le_add ha hb) (by decide)
    have hcomb : 184 * (L + 2) * (L + 2) * M + 182 * (L + 2) * (L + 2) * M +
        1000 * (L + 2) * (L + 2) * M ≤ 1400 * (L + 2) * (L + 2) * M := by
      simp only [Nat.mul_assoc]; rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by decide)
    exact Nat.le_trans (le_of_eq h1')
      (Nat.le_trans h2' (Nat.le_trans (Nat.add_le_add (Nat.add_le_add h184L h182L) h2500M) hcomb))
  have h2000 : 600 * (L + 2) * (L + 2) * M + 1400 * (L + 2) * (L + 2) * M =
      2000 * (L + 2) * (L + 2) * M := by
    have h600 : 600 * (L + 2) * (L + 2) * M = 600 * ((L + 2) * (L + 2) * M) := by ac_rfl
    have h1400 : 1400 * (L + 2) * (L + 2) * M = 1400 * ((L + 2) * (L + 2) * M) := by ac_rfl
    rw [h600, h1400, ← Nat.add_mul]
    calc (600 + 1400) * ((L + 2) * (L + 2) * M) = 2000 * ((L + 2) * (L + 2) * M) := rfl
      _ = 2000 * (L + 2) * (L + 2) * M := by ac_rfl
  have hpow : 1 ≤ B ^ cDAGRulePow := Nat.pow_pos (by omega : 0 < B)
  have hmul_pow : 2000 * (L + 2) * (L + 2) * M ≤ B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M) :=
    Nat.le_mul_of_pos_left (2000 * (L + 2) * (L + 2) * M) hpow
  have hsum : 600 * (L + 2) * (L + 2) * M + 1400 * (L + 2) * (L + 2) * M ≤
      B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M) :=
    Nat.le_trans (le_of_eq h2000) hmul_pow
  have hreord : 600 * (Nat.log2 L + 2) * (hs1 + 1) + (2 * hs2 + 3) +
        90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130 =
      600 * (Nat.log2 L + 2) * (hs1 + 1) +
        ((2 * hs2 + 3) + 90 * ((2 * hs1 + 1) + 1 + (2 * hs2 + 1) + 20) + 130) := by omega
  exact Nat.le_trans (le_of_eq hreord) (Nat.le_trans (Nat.add_le_add h2 h3) hsum)

/-- Shared falsum-member closing helper when `.bot ∈ Γ.map (bformTranslate ρ E)`. -/
private theorem dag_seq_bot_mem_compile {Γ Δ : List SigmaB0Form}
    {B D S d cD dC₀ eBase eb C L : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {E : Nat → List BForm} (hE : BFormEnvBounded B D S E) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (hcG : bformListLogCoeff Γ ≤ cD) (hcD : bformListLogCoeff Δ ≤ cD)
    (hdG : bformListDepthConst Γ ≤ dC₀) (hdD : bformListDepthConst Δ ≤ dC₀)
    (heG : bformListSizeExp Γ ≤ eBase) (heD : bformListSizeExp Δ ≤ eBase)
    (hL : Γ.length + Δ.length + 10 ≤ L)
    (hC : 2000 * (L + 2) * (L + 2) ≤ C)
    (hd : D + cD * (Nat.log2 B + 1) + dC₀ + (Γ.length + Δ.length + 10) + 60 ≤ d)
    (hmem : .bot ∈ Γ.map (bformTranslate ρ E)) :
    DAGDerives d (B ^ (eBase + eb + cDAGRulePow + C) * S) (bformSequent ρ E Γ Δ) := by
  have hDG := bMaxDepth_map_le_bound hB hE ρ hρ Γ hcG hdG
  have hDD := bMaxDepth_map_le_bound hB hE ρ hρ Δ hcD hdD
  have hlenG : (Γ.map (bformTranslate ρ E)).length ≤ L := by simp; omega
  have hlenD : (Δ.map (bformTranslate ρ E)).length ≤ L := by simp; omega
  have hlG := nat_log2_mono (by simp; omega :
    (Γ.map (bformTranslate ρ E)).length ≤ Γ.length + Δ.length + 10)
  have hlD := nat_log2_mono (by simp; omega :
    (Δ.map (bformTranslate ρ E)).length ≤ Γ.length + Δ.length + 10)
  have hl0 := nat_log2_le_self_local (Γ.length + Δ.length + 10)
  have hproj := dag_bBigAnd_proj (d := d) (Γ.map (bformTranslate ρ E)) .bot hmem (by omega)
  have hDDb := bDepth_balOr_le (Δ.map (bformTranslate ρ E)) (bMaxDepth (Δ.map (bformTranslate ρ E)))
    (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hbotE := DAGDerives.ax (.axBotE (balOr (Δ.map (bformTranslate ρ E))))
    (d := d) (s := (balOr (Δ.map (bformTranslate ρ E))).bSize + 2)
    (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
    (by simp only [FregeAxiom.formula, BForm.bSize]; omega)
  have hDGb := bDepth_bBigAnd_le (Γ.map (bformTranslate ρ E)) (bMaxDepth (Γ.map (bformTranslate ρ E)))
    (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hSGb := bSize_bBigAnd_le (Γ.map (bformTranslate ρ E))
  have hSDb := bSize_balOr_le (Δ.map (bformTranslate ρ E))
  have hs := dag_syl hproj hbotE (by simp only [BForm.bDepth]; omega)
  change DAGDerives d _ (bformSequent ρ E Γ Δ) at hs
  refine hs.mono (Nat.le_refl d) ?_
  let M := B ^ eBase * S
  have hsG := bSumSize_map_le_bound hB hS hE ρ hρ Γ heG (by simpa only [List.length_map] using hlenG)
  have hsD := bSumSize_map_le_bound hB hS hE ρ hρ Δ heD (by simpa only [List.length_map] using hlenD)
  have hM_ge : B ^ 0 * S ≤ M := by
    simp only [Nat.pow_zero, Nat.one_mul, M]; exact Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))
  have hbot_le := dag_bot_mem_pow_le hB hS hM_ge
    (bSumSize (Γ.map (bformTranslate ρ E))) hsG (bSumSize (Δ.map (bformTranslate ρ E))) hsD
  have hC_le : 2000 * (L + 2) * (L + 2) ≤ B ^ C := Nat.le_trans hC (nat_le_pow_self hB C)
  have hpow_le : B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M) ≤
      B ^ (eBase + eb + cDAGRulePow + C) * S := by
    calc B ^ cDAGRulePow * (2000 * (L + 2) * (L + 2) * M)
        = (2000 * (L + 2) * (L + 2)) * (B ^ cDAGRulePow * M) := by ac_rfl
      _ ≤ B ^ C * (B ^ cDAGRulePow * M) := Nat.mul_le_mul_right _ hC_le
      _ ≤ B ^ C * (B ^ cDAGRulePow * (B ^ eb * M)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left M (Nat.pow_pos (by omega))))
      _ = B ^ (eBase + eb + cDAGRulePow + C) * S := by
          dsimp only [M]; simp only [← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega
  have hlogG_le : Nat.log2 (Γ.map (bformTranslate ρ E)).length ≤ Nat.log2 L := nat_log2_mono hlenG
  have hlog_mul : 600 * (Nat.log2 (Γ.map (bformTranslate ρ E)).length + 2) *
      (bSumSize (Γ.map (bformTranslate ρ E)) + 1) ≤
      600 * (Nat.log2 L + 2) * (bSumSize (Γ.map (bformTranslate ρ E)) + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 600 (by omega))
  have hbot1 : BForm.bot.bSize = 1 := rfl
  have hsd_le : (balOr (Δ.map (bformTranslate ρ E))).bSize + 2 ≤
      2 * bSumSize (Δ.map (bformTranslate ρ E)) + 3 :=
    Nat.le_trans (Nat.add_le_add_right hSDb 2) (le_of_eq (Nat.add_assoc _ 1 2))
  have h90_in : (bBigAnd (Γ.map (bformTranslate ρ E))).bSize + BForm.bot.bSize +
        (balOr (Δ.map (bformTranslate ρ E))).bSize + 20 ≤
      (2 * bSumSize (Γ.map (bformTranslate ρ E)) + 1) + 1 +
        (2 * bSumSize (Δ.map (bformTranslate ρ E)) + 1) + 20 := by
    rw [hbot1]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hSGb 1) hSDb) 20
  have hlin := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hlog_mul hsd_le)
    (Nat.mul_le_mul_left 90 h90_in)) 130
  have h_drop20 :
      600 * (Nat.log2 (Γ.map (bformTranslate ρ E)).length + 2) *
          (bSumSize (Γ.map (bformTranslate ρ E)) + 1) +
        ((balOr (Δ.map (bformTranslate ρ E))).bSize + 2) +
        90 * ((bBigAnd (Γ.map (bformTranslate ρ E))).bSize + BForm.bot.bSize +
          (balOr (Δ.map (bformTranslate ρ E))).bSize) + 130 ≤
      600 * (Nat.log2 (Γ.map (bformTranslate ρ E)).length + 2) *
          (bSumSize (Γ.map (bformTranslate ρ E)) + 1) +
        ((balOr (Δ.map (bformTranslate ρ E))).bSize + 2) +
        90 * ((bBigAnd (Γ.map (bformTranslate ρ E))).bSize + BForm.bot.bSize +
          (balOr (Δ.map (bformTranslate ρ E))).bSize + 20) + 130 :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 90 (Nat.le_add_right _ 20)) _) 130
  exact Nat.le_trans h_drop20 (Nat.le_trans hlin (Nat.le_trans hbot_le hpow_le))

private theorem dag_unc_le (x c : Nat) (hc : 2000 ≤ c) :
    400 * x + 600 ≤ (c + 20) * (x + 1) + 20 := by
  rw [Nat.mul_add]
  have h1 : 400 * x ≤ (c + 20) * x := Nat.mul_le_mul_right x (by omega)
  omega

/-- Pure-`Nat` inner-branch size bound for `dag_bExL_compile`. -/
private theorem dag_bExL_branch_size_le
    (M L lG1 lG s1 sFi sG sD bG bD bFiG _bMid : Nat)
    (hMpos : 1 ≤ M) (hLpos : 1 ≤ L) (hl1 : lG1 ≤ L + 1) (hl : lG ≤ L + 1)
    (hs1 : s1 ≤ M) (hfiS : sFi ≤ M) (hG : sG ≤ L * M) (hD : sD ≤ L * M)
    (hbG : bG ≤ 2 * sG + 1) (hbD : bD ≤ 2 * sD + 1)
    (_hbFiG : bFiG ≤ 2 * (sFi + sG) + 1) (hbMid : 1 + bFiG + bD + 1 ≤ 6 * (L + 5) * M) :
    s1 + 20000 * (lG1 + 3) * (lG1 + 3) * (1 + (sFi + sG) + 2) + 90 * bD + 500 * (1 + (sFi + sG) + 4) +
        (cDAGRule + 20) * (1 + bFiG + bD + 1) + 20 +
        20000 * (lG + 3) * (lG + 3) * (sFi + sG + 2) + 90 * bD + 500 * (sFi + sG + 4) +
        700 * (sFi + bG + bD) + 1000 ≤
      80000 * (L + 5) * (L + 5) * (L + 5) * M + (cDAGRule + 200) * (6 * (L + 5) * M) := by
  have hbD_bf : bD ≤ 2 * (sFi + sD) + 1 :=
    Nat.le_trans hbD (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)) 1)
  have h1a : 1 + (sFi + sG) + 2 = 1 + sG + sFi + 2 := by omega
  have h1b : 1 + (sFi + sG) + 4 = 1 + sG + sFi + 4 := by omega
  have hu1' : 20000 * (lG1 + 3) * (lG1 + 3) * (1 + (sFi + sG) + 2) +
        90 * bD + 500 * (1 + (sFi + sG) + 4) ≤
      20000 * (lG1 + 3) * (lG1 + 3) * (1 + sG + sFi + 2) +
        90 * bD + 500 * (1 + sG + sFi + 4) := by
    rw [h1a, h1b]
  have hu2' : 20000 * (lG + 3) * (lG + 3) * (sFi + sG + 2) + 90 * bD + 500 * (sFi + sG + 4) ≤
      20000 * (lG + 3) * (lG + 3) * (sFi + sD + sG + 2) +
        90 * (1 + bG + bD) + 500 * (sFi + sD + sG + 4) := by
    have h2a := Nat.mul_le_mul_left (20000 * (lG + 3) * (lG + 3))
      (show sFi + sG + 2 ≤ sFi + sD + sG + 2 by omega)
    have h2b : 90 * bD ≤ 90 * (1 + bG + bD) := by omega
    have h2c := Nat.mul_le_mul_left 500 (show sFi + sG + 4 ≤ sFi + sD + sG + 4 by omega)
    exact Nat.add_le_add (Nat.add_le_add h2a h2b) h2c
  have h_inner := dag_inner_branch_size_le hMpos hLpos hl1 hl hs1 hfiS hG hD
    hbG hbD hbD_bf hbMid hu1' hu2'
  exact dag_bExL_prep_pack (Nat.le_refl _) (Nat.le_refl _) h_inner

/-- Shared bounded existential-left rule compiler on `bformSequent` (`V0Proof` and `V0ExtProof`). -/
theorem dag_bExL_compile {Γ Δ : List SigmaB0Form} (x z : Nat) (b : NumTerm) (φ ψ : SigmaB0Form)
    (hfb : b.maxVar < z) (hfG : ∀ γ ∈ Γ, γ.maxVar < z) (hfD : ∀ δ ∈ Δ, δ.maxVar < z)
    (hψ : ∀ i ρ E, bformTranslate (updateEnv ρ z i) E ψ = bformTranslate (updateEnv ρ x i) E φ)
    (hih : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (.lt (.var z) b :: ψ :: Γ) Δ)) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (.bEx x b φ :: Γ) Δ) := by
  obtain ⟨cD₁, dC₁, e₁, h1⟩ := hih
  let eb := max 1 b.polyExp
  let Γ' := SigmaB0Form.bEx x b φ :: Γ
  let cD := max (max cD₁ (eb + (eb + 1) * max φ.bformLogCoeff (ψ.bformLogCoeff + cD₁)))
    (max (bformListLogCoeff Γ') (bformListLogCoeff Δ))
  let dC₀ := max (max dC₁ φ.bformDepthConst) (max (bformListDepthConst Γ') (bformListDepthConst Δ))
  let dC := dC₀ + (Γ.length + Δ.length + 12) + 120
  let eBase := max (max (eb * e₁) (eb + eb * φ.bformSizeExp)) (max (bformListSizeExp Γ') (bformListSizeExp Δ))
  let L := Γ.length + Δ.length + 12
  let C := 400000 * (L + 5) * (L + 5) * (L + 5)
  have hLpos : 1 ≤ L := by dsimp only [L]; omega
  have hCpos : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  refine ⟨cD, dC, eBase + eb + cDAGRulePow + C, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  let B₁ := B ^ eb
  have hBB1 : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eb]; omega) B
  have hE1 : BFormEnvBounded B₁ D S E := hE.mono hBB1 (Nat.le_refl D) (Nat.le_refl S)
  let Fb := bformTranslate ρ E (.bEx x b φ)
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  let m := b.evalLen ρ (fun U => (E U).length)
  have hm_le : m ≤ B₁ := Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 b)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 b.polyExp))
  by_cases hm0 : m = 0
  · have hbot_mem : .bot ∈ Γ'.map (bformTranslate ρ E) := by
      have : Fb = .bot := by simp [Fb, bformTranslate, m, hm0, balOr]
      rw [← this]; exact List.mem_cons_self
    refine dag_seq_bot_mem_compile (cD := cD) (dC₀ := dC₀) (eBase := eBase) (eb := eb)
      (C := C) (L := L) hB hS hE ρ hρ
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (by dsimp only [L, Γ']; simp only [List.length_cons]; omega)
      (by
        dsimp only [C]
        have hL2 : (L + 2) * (L + 2) ≤ (L + 5) * (L + 5) := Nat.mul_le_mul (by omega) (by omega)
        have h5 : (L + 5) * (L + 5) ≤ (L + 5) * (L + 5) * (L + 5) := Nat.le_mul_of_pos_right _ (by omega)
        calc 2000 * (L + 2) * (L + 2) = 2000 * ((L + 2) * (L + 2)) := by rw [Nat.mul_assoc]
          _ ≤ 2000 * ((L + 5) * (L + 5) * (L + 5)) := Nat.mul_le_mul_left 2000 (Nat.le_trans hL2 h5)
          _ ≤ 400000 * ((L + 5) * (L + 5) * (L + 5)) := Nat.mul_le_mul_right _ (by decide)
          _ = 400000 * (L + 5) * (L + 5) * (L + 5) := by ac_rfl)
      (by dsimp only [dC, Γ'] at hd; simp only [List.length_cons] at *; omega)
      hbot_mem
  · let fs := (List.range m).map fun i => bformTranslate (updateEnv ρ x i) E φ
    let M := B ^ eBase * S
    have hMpos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hDFG' := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ Γ'
      (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
    have hDFD := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC₀) hB hE ρ hρ Δ
      (by dsimp only [cD]; omega) (by dsimp only [dC₀]; omega)
    have hDF_max : bMaxDepth (Γ'.map (bformTranslate ρ E)) = max Fb.bDepth (bMaxDepth FΓ) := by
      simp only [Γ', List.map_cons, bMaxDepth, Fb, FΓ]
    have hDFb : Fb.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : Fb.bDepth ≤ bMaxDepth (Γ'.map (bformTranslate ρ E)) := by rw [hDF_max]; omega
      omega
    have hDFG : bMaxDepth FΓ ≤ D + cD * (Nat.log2 B + 1) + dC₀ := by
      have : bMaxDepth FΓ ≤ bMaxDepth (Γ'.map (bformTranslate ρ E)) := by rw [hDF_max]; omega
      omega
    have ⟨hDfs_log, hSfs'⟩ := bformTranslate_range_bounds (cD := cD) (dC₀ := dC₀) (eBase := eBase)
      hB hS (Nat.le_max_left 1 b.polyExp) hE ρ hρ x m φ hm_le
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (eb + 1) (Nat.le_max_left _ _)) eb)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hSfs : bSumSize fs ≤ M := hSfs'
    have hlogG : Nat.log2 FΓ.length ≤ L := by
      have := nat_log2_le_self_local FΓ.length; have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
    have hlogD : Nat.log2 FΔ.length ≤ L := by
      have := nat_log2_le_self_local FΔ.length; have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
    have hlogG1 : Nat.log2 (FΓ.length + 1) ≤ L := by
      have := nat_log2_le_self_local (FΓ.length + 1)
      have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
    have hlogD1 : Nat.log2 (FΔ.length + 1) ≤ L := by
      have := nat_log2_le_self_local (FΔ.length + 1)
      have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
    have hDG := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hDD := bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    let Q := BForm.imp (bBigAnd FΓ) (balOr FΔ)
    let s₀ := 80000 * (L + 5) * (L + 5) * (L + 5) * M + (cDAGRule + 200) * (6 * (L + 5) * M)
    have hG := bSumSize_map_le_bound (eBase := eBase) (L := L) hB hS hE ρ hρ Γ
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
      (by dsimp only [L]; omega)
    have hD := bSumSize_map_le_bound (eBase := eBase) (L := L) hB hS hE ρ hρ Δ
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      (by dsimp only [L]; omega)
    have hhd : D + cD * (Nat.log2 B + 1) + dC₀ + L + 120 ≤ d := by dsimp only [dC, L] at hd; omega
    have hall : ∀ i < fs.length, DAGDerives d s₀ (.imp (fs.getD i .bot) Q) := fun i hi => by
      have hilt : i < m := by simp [fs] at hi; exact hi
      have hρi : ∀ y, updateEnv ρ z i y ≤ B₁ := fun y => by
        by_cases hy : y = z
        · subst hy; rw [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hilt) hm_le
        · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB1
      have hd1 : D + cD₁ * (Nat.log2 B₁ + 1) + dC₁ ≤ d := by
        have hlogB1 : Nat.log2 B₁ + 1 ≤ (eb + 1) * (Nat.log2 B + 1) := by
          have := nat_log2_pow_le B eb; dsimp only [B₁]; rw [Nat.add_mul, Nat.one_mul]; omega
        have hce : eb + (eb + 1) * (ψ.bformLogCoeff + cD₁) ≤ cD := by
          have h1' : eb + (eb + 1) * max φ.bformLogCoeff (ψ.bformLogCoeff + cD₁) ≤ cD :=
            Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          have h2' := Nat.mul_le_mul_left (eb + 1) (Nat.le_max_right φ.bformLogCoeff (ψ.bformLogCoeff + cD₁))
          omega
        have hmul : cD₁ * (Nat.log2 B₁ + 1) ≤ cD * (Nat.log2 B + 1) :=
          calc cD₁ * (Nat.log2 B₁ + 1) ≤ cD₁ * ((eb + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul_left _ hlogB1
            _ = ((eb + 1) * cD₁) * (Nat.log2 B + 1) := by ac_rfl
            _ ≤ cD * (Nat.log2 B + 1) := Nat.mul_le_mul_right _ (by
                have := Nat.mul_le_mul_left (eb + 1) (Nat.le_add_left cD₁ ψ.bformLogCoeff); omega)
        have hdc1 : dC₁ ≤ dC₀ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        dsimp only [dC] at hd; omega
      have hpi := h1 B₁ D S d (Nat.le_trans hB hBB1) hS (updateEnv ρ z i) E hρi hE1 hd1
      have hlt_top : bformTranslate (updateEnv ρ z i) E (.lt (.var z) b) = .top := by
        dsimp only [bformTranslate]
        rw [evalLen_update_above b _ _ z i hfb, ite_eq_left_iff]
        intro hc; exact (hc (by simp [NumTerm.evalLen, updateEnv_same]; exact hilt)).elim
      have hG_eq : Γ.map (bformTranslate (updateEnv ρ z i) E) = FΓ := List.map_congr_left fun γ hγ =>
        bformTranslate_update_above E γ ρ z i (hfG γ hγ)
      have hD_eq : Δ.map (bformTranslate (updateEnv ρ z i) E) = FΔ := List.map_congr_left fun δ hδ =>
        bformTranslate_update_above E δ ρ z i (hfD δ hδ)
      have hfi_eq : bformTranslate (updateEnv ρ z i) E ψ = fs.getD i .bot := by
        rw [hψ i ρ E]; simp [fs, hilt]
      dsimp only [bformSequent] at hpi
      rw [List.map_cons, List.map_cons, hlt_top, hG_eq, hD_eq, hfi_eq] at hpi
      change DAGDerives d (B₁ ^ e₁ * S) (.imp (bBigAnd (.top :: fs.getD i .bot :: FΓ)) (balOr FΔ)) at hpi
      let fi := fs.getD i .bot
      change DAGDerives d (B₁ ^ e₁ * S) (.imp (bBigAnd (.top :: fi :: FΓ)) (balOr FΔ)) at hpi
      have hmem : fi ∈ fs := List.mem_map.mpr ⟨i, List.mem_range.mpr hilt, by simp [fi, fs, hilt]⟩
      have hfiD : fi.bDepth ≤ D + cD * (Nat.log2 B + 1) + dC₀ :=
        Nat.le_trans (bDepth_le_bMaxDepth_of_mem hmem) (Nat.le_trans (Nat.le_add_right _ _) hDfs_log)
      have hfiS : fi.bSize ≤ M := Nat.le_trans (bSize_le_bSumSize_of_mem hmem) hSfs
      have hlogG2 : Nat.log2 ((fi :: FΓ).length + 1) ≤ L := by
        have hlen1 : (fi :: FΓ).length + 1 = FΓ.length + 2 := rfl
        have h1 := nat_log2_le_self_local (FΓ.length + 2)
        have hlen : FΓ.length = Γ.length := List.length_map _
        rw [hlen1]; exact Nat.le_trans h1 (by dsimp only [L]; omega)
      have hD_all := dag_bAllR_bExL_depth_le
        (dFb := Fb.bDepth) (dFi := fi.bDepth) (dFG := bMaxDepth FΓ) (dFD := bMaxDepth FΔ)
        (dFs := bMaxDepth fs) (bG := (bBigAnd FΓ).bDepth) (bD := (balOr FΔ).bDepth)
        (bFiD := 0) (lG := Nat.log2 FΓ.length) (lD := Nat.log2 FΔ.length)
        (lG1 := Nat.log2 (FΓ.length + 1)) (lD1 := Nat.log2 (FΔ.length + 1))
        (lFG1 := Nat.log2 ((fi :: FΓ).length + 1)) (lFs := Nat.log2 fs.length)
        (dBase := D + cD * (Nat.log2 B + 1) + dC₀) (lMax := L) (d := d)
        hDFb hfiD hDFG hDFD (Nat.le_trans hDfs_log (Nat.le_add_right _ L)) hDG hDD (Nat.zero_le _)
        hlogG hlogD hlogG1 hlogD1 hlogG2 hhd
      have hu1 := dag_uncons_bBigAnd_L hpi (by simpa only [BForm.bDepth, bMaxDepth] using hD_all.2.2.2.2.2.2.1)
      have hbg_fi : (bBigAnd (fi :: FΓ)).bDepth ≤
          Nat.log2 (FΓ.length + 1) + max fi.bDepth (bMaxDepth FΓ) + 1 := by
        simpa only [List.length_cons, bMaxDepth] using
          bDepth_bBigAnd_le (fi :: FΓ) (bMaxDepth (fi :: FΓ)) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
      have hpr := dag_bExL_prep_rule hu1 (Nat.le_trans
        (Nat.add_le_add_right (Nat.max_le.mpr ⟨Nat.le_trans hbg_fi (Nat.le_max_left _ _),
          Nat.le_max_right _ _⟩) 60)
        hD_all.2.2.2.2.2.2.2.1)
      have hu2 := dag_uncons_bBigAnd_L hpr hD_all.2.2.2.2.2.2.2.2.1
      have hcur := dag_curry hu2 hD_all.2.2.2.2.2.2.2.2.2.1
      change DAGDerives d _ (.imp fi Q) at hcur
      refine hcur.mono (Nat.le_refl d) ?_
      have hs1 : B₁ ^ e₁ * S ≤ M := by
        have hpow : B₁ ^ e₁ = B ^ (eb * e₁) := (Nat.pow_mul B eb e₁).symm
        dsimp only [B₁, M]; rw [hpow]
        exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
      have hlenG : FΓ.length ≤ L + 1 := by have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
      have hlenG1 : (fi :: FΓ).length ≤ L + 1 := by
        have : FΓ.length = Γ.length := List.length_map _; simp only [List.length_cons]; dsimp only [L]; omega
      have hbG_le := bSize_bBigAnd_le FΓ
      have hbD_le := bSize_balOr_le FΔ
      have hbFiG_le : (bBigAnd (fi :: FΓ)).bSize ≤ 2 * (fi.bSize + bSumSize FΓ) + 1 := by
        simpa only [bSumSize] using bSize_bBigAnd_le (fi :: FΓ)
      have hbD_bf : (balOr FΔ).bSize ≤ 2 * (fi.bSize + bSumSize FΔ) + 1 :=
        Nat.le_trans hbD_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)) 1)
      have hbMid_le : 1 + (bBigAnd (fi :: FΓ)).bSize + (balOr FΔ).bSize + 1 ≤ 6 * (L + 5) * M := by
        have h6 : 6 * (L + 5) * M = 6 * (L * M) + 30 * M := by
          rw [Nat.mul_assoc 6 (L + 5) M, Nat.add_mul L 5 M, Nat.mul_add 6 (L * M) (5 * M),
            ← Nat.mul_assoc 6 5 M]
        have h2FiG : (bBigAnd (fi :: FΓ)).bSize ≤ 2 * (M + L * M) + 1 :=
          Nat.le_trans hbFiG_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add hfiS hG)) 1)
        have h2D : (balOr FΔ).bSize ≤ 2 * (L * M) + 1 :=
          Nat.le_trans hbD_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hD) 1)
        have h4 : 1 + (bBigAnd (fi :: FΓ)).bSize + (balOr FΔ).bSize + 1 ≤ 6 * (L * M) + 30 * M := by
          have hadd := Nat.add_le_add h2FiG h2D
          have hM4 : 4 ≤ 28 * M := by clear h6 h2FiG h2D hadd hbFiG_le hbG_le hbD_le hpi hu1 hpr hu2 hcur; omega
          clear h6 hbFiG_le hbG_le hbD_le hpi hu1 hpr hu2 hcur
          omega
        exact Nat.le_trans h4 (le_of_eq h6.symm)
      have htop1 : BForm.top.bSize = 1 := rfl
      have hbs : bSumSize (fi :: FΓ) = fi.bSize + bSumSize FΓ := rfl
      rw [htop1, hbs]
      dsimp only [s₀]
      have h_br := dag_bExL_branch_size_le M L (fi :: FΓ).length FΓ.length (B₁ ^ e₁ * S)
        fi.bSize (bSumSize FΓ) (bSumSize FΔ) (bBigAnd FΓ).bSize (balOr FΔ).bSize
        (bBigAnd (fi :: FΓ)).bSize (1 + (bBigAnd (fi :: FΓ)).bSize + (balOr FΔ).bSize + 1)
        hMpos hLpos hlenG1 hlenG hs1 hfiS hG hD hbG_le hbD_le hbFiG_le hbMid_le
      clear hd hd1 hpi hD_all hu1 hpr hu2 hcur hmem hfiD hfiS hlogG2 hbg_fi hbG_le hbD_le
        hbFiG_le hbMid_le htop1 hbs hs1 hlenG hlenG1 hG hD hMpos hLpos
      exact h_br
    have hD_outer := dag_bAllR_bExL_depth_le
      (dFb := Fb.bDepth) (dFi := 0) (dFG := bMaxDepth FΓ) (dFD := bMaxDepth FΔ)
      (dFs := bMaxDepth fs) (bG := (bBigAnd FΓ).bDepth) (bD := (balOr FΔ).bDepth)
      (bFiD := 0) (lG := Nat.log2 FΓ.length) (lD := Nat.log2 FΔ.length)
      (lG1 := Nat.log2 (FΓ.length + 1)) (lD1 := Nat.log2 (FΔ.length + 1))
      (lFG1 := Nat.log2 (FΓ.length + 1)) (lFs := Nat.log2 fs.length)
      (dBase := D + cD * (Nat.log2 B + 1) + dC₀) (lMax := L) (d := d)
      hDFb (Nat.zero_le _) hDFG hDFD (Nat.le_trans hDfs_log (Nat.le_add_right _ L)) hDG hDD (Nat.zero_le _)
      hlogG hlogD hlogG1 hlogD1 hlogG1 hhd
    have helim := dag_balOr_elim fs Q hall
      (by simpa only [Q, BForm.bDepth] using hD_outer.2.2.2.2.2.2.2.2.2.2.1)
    have hunc := dag_uncurry helim (by
      have h12 := hD_outer.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [Q, Fb, bformTranslate, BForm.bDepth] at h12 ⊢
      exact h12)
    change DAGDerives d _ (.imp (.and Fb (bBigAnd FΓ)) (balOr FΔ)) at hunc
    have hcons := dag_cons_bBigAnd_L hunc hD_outer.2.2.2.2.2.2.2.2.2.2.2.2
    change DAGDerives d _ (bformSequent ρ E Γ' Δ) at hcons
    refine hcons.mono (Nat.le_refl d) ?_
    have hB1_pos : 1 ≤ B₁ := Nat.pow_pos (by omega)
    have hm_len : fs.length ≤ B₁ := by simp [fs]; exact hm_le
    have hbG := bSize_bBigAnd_le FΓ
    have hbD := bSize_balOr_le FΔ
    have hbG' : (bBigAnd FΓ).bSize ≤ 2 * (L * M) + 1 :=
      Nat.le_trans hbG (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hG) 1)
    have hbD' : (balOr FΔ).bSize ≤ 2 * (L * M) + 1 :=
      Nat.le_trans hbD (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hD) 1)
    have hbFb : Fb.bSize ≤ 2 * bSumSize fs + 1 := by
      have hFb_eq : Fb = balOr fs := rfl
      rw [hFb_eq]; exact bSize_balOr_le fs
    have hFb_M : Fb.bSize ≤ 2 * M + 1 :=
      Nat.le_trans hbFb (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hSfs) 1)
    have h6eq : 6 * (L + 5) * M = 6 * (L * M) + 30 * M := by
      rw [Nat.mul_assoc 6 (L + 5) M, Nat.add_mul L 5 M, Nat.mul_add 6 (L * M) (5 * M),
        ← Nat.mul_assoc 6 5 M]
    have hbQ : Q.bSize ≤ 6 * (L + 5) * M := by
      have hQdef : Q.bSize = (bBigAnd FΓ).bSize + (balOr FΔ).bSize + 1 := rfl
      rw [hQdef]
      have h1 : (bBigAnd FΓ).bSize + (balOr FΔ).bSize + 1 ≤ 6 * (L * M) + 30 * M := by
        clear h6eq; omega
      exact Nat.le_trans h1 (le_of_eq h6eq.symm)
    have hsMid : (cDAGRule + 20) * (Fb.bSize + (bBigAnd FΓ).bSize + (balOr FΔ).bSize + 1) + 20 ≤
        (cDAGRule + 200) * (6 * (L + 5) * M) := by
      have hc200 : 2000 ≤ cDAGRule := cDAGRule_ge_2000
      have h1' : Fb.bSize + (bBigAnd FΓ).bSize + (balOr FΔ).bSize + 1 ≤ 6 * (L * M) + 30 * M := by
        clear h6eq hbQ; omega
      have h1'' : Fb.bSize + (bBigAnd FΓ).bSize + (balOr FΔ).bSize + 1 ≤ 6 * (L + 5) * M :=
        Nat.le_trans h1' (le_of_eq h6eq.symm)
      have h2' := Nat.mul_le_mul_left (cDAGRule + 20) h1''
      have h6pos : 1 ≤ 6 * (L + 5) * M := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hMpos
      have h20 : 20 ≤ 180 * (6 * (L + 5) * M) := by
        have : 180 ≤ 180 * (6 * (L + 5) * M) := Nat.le_mul_of_pos_right 180 h6pos; omega
      calc _ ≤ (cDAGRule + 20) * (6 * (L + 5) * M) + 180 * (6 * (L + 5) * M) := Nat.add_le_add h2' h20
        _ = (cDAGRule + 200) * (6 * (L + 5) * M) := by rw [← Nat.add_mul]
    have hLG_len : FΓ.length ≤ L + 1 := by
      have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
    have hsCons := dag_quant_outer_cons_size_le hMpos hLpos hLG_len hFb_M hG hbD'
    have hmain := dag_quant_intro_elim_size_le
      (s₀ := s₀)
      (sMid1 := (cDAGRule + 20) * (Fb.bSize + (bBigAnd FΓ).bSize + (balOr FΔ).bSize + 1))
      hB1_pos hMpos hm_len hLpos (le_of_eq rfl) hbQ hSfs hsMid hsCons
    have hq1 : 100 * Q.bSize + 100 ≤ 1000 * Q.bSize + 2000 := by omega
    have hq2 : 100 * fs.length * bSumSize fs ≤ 1000 * fs.length * bSumSize fs := by
      rw [Nat.mul_assoc 100, Nat.mul_assoc 1000]
      exact Nat.mul_le_mul_right _ (by decide)
    have hunc_le : 400 * (Fb.bSize + (bBigAnd FΓ).bSize + (balOr FΔ).bSize) + 600 ≤
        (cDAGRule + 20) * (Fb.bSize + (bBigAnd FΓ).bSize + (balOr FΔ).bSize + 1) + 20 :=
      dag_unc_le _ cDAGRule cDAGRule_ge_2000
    have hQeq : Q.bSize = (bBigAnd FΓ).bSize + (balOr FΔ).bSize + 1 := rfl
    have hpack := dag_bExL_outer_pack (m := fs.length) (s₀ := s₀) (bH := Q.bSize)
      (sFs := bSumSize fs) hq1 hq2 hunc_le hmain
    have hpow := dag_const_rule_pow_le (S := S) hB hCpos (eBase := eBase + eb)
    have hBM : (cDAGRule + 200) * (400000 * (L + 5) * (L + 5) * (L + 5)) * (B₁ * M) =
        (cDAGRule + 200) * C * (B ^ (eBase + eb) * S) := by
      dsimp only [C, M, B₁]
      rw [← Nat.mul_assoc (B ^ eb) (B ^ eBase) S, ← Nat.pow_add, Nat.add_comm eb eBase]
    have hfin := Nat.le_trans hpack (Nat.le_trans (le_of_eq hBM) hpow)
    rw [hQeq] at hfin
    exact hfin

/-- Linear tail arithmetic bound for `dag_ind_step_cons_size_le`, avoiding product/let-unfolding. -/
private theorem dag_ind_step_tail_lin {bFb sOpp bMain LM M : Nat}
    (hbFb : bFb ≤ 2 * M + 1) (hsOpp : sOpp ≤ LM) (hbMain : bMain ≤ 2 * LM + 2 * M + 2)
    (hM : 1 ≤ M) :
    90 * bMain + 500 * (bFb + sOpp + 4) ≤ 1000 * LM + 4000 * M := by
  have h1 : 90 * bMain ≤ 180 * LM + 180 * M + 180 := by
    calc 90 * bMain ≤ 90 * (2 * LM + 2 * M + 2) := Nat.mul_le_mul_left 90 hbMain
      _ = 180 * LM + 180 * M + 180 := by
          rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have ha : bFb + sOpp + 4 ≤ LM + 2 * M + 5 := by
    calc bFb + sOpp + 4 ≤ (2 * M + 1) + LM + 4 := Nat.add_le_add_right (Nat.add_le_add hbFb hsOpp) 4
      _ = LM + 2 * M + 5 := by
          rw [Nat.add_assoc (2 * M + 1) LM 4, Nat.add_comm LM 4, ← Nat.add_assoc (2 * M + 1),
              Nat.add_assoc (2 * M) 1 4, Nat.add_comm (2 * M + 5) LM, Nat.add_assoc]
  have h2 : 500 * (bFb + sOpp + 4) ≤ 500 * LM + 1000 * M + 2500 := by
    calc 500 * (bFb + sOpp + 4) ≤ 500 * (LM + 2 * M + 5) := Nat.mul_le_mul_left 500 ha
      _ = 500 * LM + 1000 * M + 2500 := by rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc]
  have hM2680 : 2680 ≤ 2820 * M :=
    Nat.le_trans (by decide : 2680 ≤ 2820) (Nat.le_mul_of_pos_right 2820 hM)
  have hcomb : (180 * LM + 180 * M + 180) + (500 * LM + 1000 * M + 2500) =
      (180 + 500) * LM + (180 + 1000) * M + (180 + 2500) := by
    rw [Nat.add_mul 180 500 LM, Nat.add_mul 180 1000 M]; ac_rfl
  calc 90 * bMain + 500 * (bFb + sOpp + 4)
      ≤ (180 * LM + 180 * M + 180) + (500 * LM + 1000 * M + 2500) := Nat.add_le_add h1 h2
    _ = 680 * LM + 1180 * M + 2680 := hcomb
    _ ≤ 1000 * LM + (1180 * M + 2820 * M) := by
        rw [← Nat.add_assoc (1000 * LM) (1180 * M) (2820 * M)]
        exact Nat.add_le_add
          (Nat.add_le_add_right (Nat.mul_le_mul_right LM (by decide : 680 ≤ 1000)) (1180 * M))
          hM2680
    _ = 1000 * LM + 4000 * M := by rw [← Nat.add_mul]

/-- Pure-`Nat` step-`cons` size helper for `dag_ind_compile` (allows `2 * (L * M) + 2 * M + 2`). -/
private theorem dag_ind_step_cons_size_le {M L lOpp bFb sOpp bMain : Nat}
    (hMpos : 1 ≤ M) (hL : 1 ≤ L) (hl : lOpp ≤ L + 1)
    (hbFb : bFb ≤ 2 * M + 1) (hsOpp : sOpp ≤ L * M) (hbMain : bMain ≤ 2 * (L * M) + 2 * M + 2) :
    20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2) + 90 * bMain + 500 * (bFb + sOpp + 4) ≤
      25000 * (L + 5) * (L + 5) * (L + 5) * M := by
  let L5 := (L + 5) * (L + 5) * (L + 5)
  have hLD : lOpp + 3 ≤ L + 5 := by omega
  have hsq : (lOpp + 3) * (lOpp + 3) ≤ (L + 5) * (L + 5) := Nat.mul_le_mul hLD hLD
  have hsum : bFb + sOpp + 2 ≤ (L + 5) * M := by
    have : bFb + sOpp + 2 ≤ L * M + 5 * M := by omega
    have h5 : L * M + 5 * M = (L + 5) * M := (Nat.add_mul L 5 M).symm
    omega
  have hbig : 20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2) ≤ 20000 * L5 * M := by
    calc 20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2)
        ≤ 20000 * ((L + 5) * (L + 5)) * ((L + 5) * M) :=
          Nat.mul_le_mul (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 20000 hsq) hsum
      _ = 20000 * L5 * M := by
          dsimp only [L5]; rw [← Nat.mul_assoc 20000 ((L + 5) * (L + 5)) (L + 5), Nat.mul_assoc _ _ M]
  have hL_L5 : L + 5 ≤ L5 :=
    Nat.le_mul_of_pos_left (L + 5) (Nat.mul_pos (by omega : 0 < L + 5) (by omega : 0 < L + 5))
  have hL5_pos : 1 ≤ L5 := Nat.le_trans (by omega : 1 ≤ L + 5) hL_L5
  have hrest : 90 * bMain + 500 * (bFb + sOpp + 4) ≤ 5000 * L5 * M := by
    have hlin : 90 * bMain + 500 * (bFb + sOpp + 4) ≤ 1000 * (L * M) + 4000 * M :=
      dag_ind_step_tail_lin hbFb hsOpp hbMain hMpos
    have hLM : L * M ≤ L5 * M := Nat.mul_le_mul_right M (Nat.le_trans (by omega : L ≤ L + 5) hL_L5)
    have hMM : M ≤ L5 * M := Nat.le_mul_of_pos_left M hL5_pos
    calc _ ≤ 1000 * (L5 * M) + 4000 * (L5 * M) :=
          Nat.le_trans hlin (Nat.add_le_add (Nat.mul_le_mul_left 1000 hLM) (Nat.mul_le_mul_left 4000 hMM))
      _ = (1000 + 4000) * (L5 * M) := (Nat.add_mul 1000 4000 (L5 * M)).symm
      _ = 5000 * L5 * M := (Nat.mul_assoc 5000 L5 M).symm
  have hadd := Nat.add_le_add hbig hrest
  calc 20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2) + 90 * bMain + 500 * (bFb + sOpp + 4)
      = 20000 * (lOpp + 3) * (lOpp + 3) * (bFb + sOpp + 2) + (90 * bMain + 500 * (bFb + sOpp + 4)) := by ac_rfl
    _ ≤ 20000 * L5 * M + 5000 * L5 * M := hadd
    _ = (20000 + 5000) * L5 * M := by rw [← Nat.add_mul, ← Nat.add_mul]
    _ = 25000 * L5 * M := rfl
    _ = 25000 * (L + 5) * (L + 5) * (L + 5) * M := by dsimp only [L5]; ac_rfl

/-- Linear-depth bounded induction chain in `DAGDerives`. -/
private theorem dag_ind_chain_aux {d s0 sStep bH bR dMax bMax : Nat}
    (H R : BForm) (F : Nat → BForm) (n : Nat)
    (hH : H.bSize ≤ bH) (hR : R.bSize ≤ bR)
    (hFD : ∀ i ≤ n, (F i).bDepth ≤ dMax) (hFS : ∀ i ≤ n, (F i).bSize ≤ bMax)
    (hd : max H.bDepth (max dMax R.bDepth) + 60 ≤ d)
    (h0 : DAGDerives d s0 (.imp H (.or (F 0) R)))
    (hstep : ∀ i < n, DAGDerives d sStep (.imp (.and (F i) H) (.or (F (i + 1)) R))) :
    ∀ k ≤ n, DAGDerives d ((k + 1) * (s0 + sStep + (cDAGRule + 20) * (bH + bMax + bR + bMax) + 20))
      (.imp H (.or (F k) R))
  | 0, _ => h0.mono (Nat.le_refl d) (by omega)
  | k + 1, hk => by
      have hk_lt : k < n := hk
      have ih := dag_ind_chain_aux H R F n hH hR hFD hFS hd h0 hstep k (Nat.le_of_lt hk_lt)
      have hst := hstep k hk_lt
      have hd_step : max H.bDepth (max (F k).bDepth (max R.bDepth (F (k + 1)).bDepth)) + 60 ≤ d := by
        have h1 := hFD k (Nat.le_of_lt hk_lt); have h2 := hFD (k + 1) hk; omega
      have hc := dag_ind_step_rule ih hst hd_step
      refine hc.mono (Nat.le_refl d) ?_
      have hFk := hFS k (Nat.le_of_lt hk_lt)
      have hFk1 := hFS (k + 1) hk
      have hmul : (cDAGRule + 20) * (H.bSize + (F k).bSize + R.bSize + (F (k + 1)).bSize) ≤
          (cDAGRule + 20) * (bH + bMax + bR + bMax) :=
        Nat.mul_le_mul_left _ (by omega)
      let W := s0 + sStep + (cDAGRule + 20) * (bH + bMax + bR + bMax) + 20
      have hW : (k + 1 + 1) * W = (k + 1) * W + W := Nat.succ_mul (k + 1) W
      dsimp only [W] at hW ⊢
      omega

/-- Shared bounded induction rule compiler on `bformSequent` (`V0Proof` and `V0ExtProof`). -/
theorem dag_ind_compile {Γ Δ : List SigmaB0Form} (x z : Nat) (t : NumTerm) (φ ψ₀ ψl ψs : SigmaB0Form)
    (hfG : ∀ γ ∈ Γ, γ.maxVar < z) (hfD : ∀ δ ∈ Δ, δ.maxVar < z)
    (hψ0 : ∀ ρ E, bformTranslate ρ E ψ₀ = bformTranslate (updateEnv ρ x 0) E φ)
    (hψl : ∀ i ρ E, bformTranslate (updateEnv ρ z i) E ψl = bformTranslate (updateEnv ρ x i) E φ)
    (hψs : ∀ i ρ E, bformTranslate (updateEnv ρ z i) E ψs = bformTranslate (updateEnv ρ x (i + 1)) E φ)
    (h0 : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (ψ₀ :: Δ)))
    (hs : ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E (ψl :: Γ) (ψs :: Δ))) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ (φ.substNum x t :: Δ)) := by
  obtain ⟨cD₀, dC₀, e₀, hbase⟩ := h0
  obtain ⟨cD₁, dC₁, e₁, hstep⟩ := hs
  let eb := max 1 t.polyExp
  let eb2 := eb + 1
  let Δ' := φ.substNum x t :: Δ
  let cD := max (max cD₀ ((eb2 + 1) * max cD₁ φ.bformLogCoeff))
    (max (bformListLogCoeff Γ) (bformListLogCoeff Δ'))
  let dC_base := max (max dC₀ dC₁)
    (max φ.bformDepthConst (max (bformListDepthConst Γ) (bformListDepthConst Δ')))
  let L := Γ.length + Δ.length + 12
  let dC := dC_base + L + 120
  let eM := max (max e₀ (eb2 * e₁))
    (max (eb2 * φ.bformSizeExp) (max (bformListSizeExp Γ) (bformListSizeExp Δ')))
  let C := 400000 * (L + 5) * (L + 5) * (L + 5)
  have hLpos : 1 ≤ L := by dsimp only [L]; omega
  have hCpos : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
  refine ⟨cD, dC, eb + 2 + eM + cDAGRulePow + C, fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  let B₁ := B ^ eb
  let B₂ := B ^ eb2
  have hBB1 : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eb]; omega) B
  have hB1B2 : B₁ * 2 ≤ B₂ := by
    calc B₁ * 2 ≤ B₁ * B := Nat.mul_le_mul_left B₁ hB
      _ = B ^ (eb + 1) := (Nat.pow_succ B eb).symm
  have hBB2 : B ≤ B₂ := Nat.le_trans hBB1 (Nat.le_trans (Nat.le_mul_of_pos_right B₁ (by decide)) hB1B2)
  have hE2 : BFormEnvBounded B₂ D S E := hE.mono hBB2 (Nat.le_refl D) (Nat.le_refl S)
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := Δ.map (bformTranslate ρ E)
  let H := bBigAnd FΓ
  let R := balOr FΔ
  let F : Nat → BForm := fun i => bformTranslate (updateEnv ρ x i) E φ
  let m := t.evalLen ρ (fun U => (E U).length)
  have hm_le : m ≤ B₁ := Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
    (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 1 t.polyExp))
  have hm_B2 : m + 1 ≤ B₂ := by have hB1_pos : 1 ≤ B₁ := Nat.pow_pos (by omega); omega
  let dBase := D + cD * (Nat.log2 B + 1) + dC_base
  let M := B ^ eM * S
  have hMpos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hDG : bMaxDepth FΓ ≤ dBase := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC_base) hB hE ρ hρ Γ
    (by dsimp only [cD]; omega) (by dsimp only [dC_base]; omega)
  have hDD : bMaxDepth FΔ ≤ dBase := bMaxDepth_map_le_bound (cD := cD) (dC₀ := dC_base) hB hE ρ hρ Δ
    (by
      have : bformListLogCoeff Δ ≤ bformListLogCoeff Δ' := Nat.le_max_right _ _
      dsimp only [cD, Δ'] at *; omega)
    (by
      have : bformListDepthConst Δ ≤ bformListDepthConst Δ' := Nat.le_max_right _ _
      dsimp only [dC_base, Δ'] at *; omega)
  have hDGb := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hDDb := bDepth_balOr_le FΔ (bMaxDepth FΔ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hlogG : Nat.log2 FΓ.length ≤ L := by
    have := nat_log2_le_self_local FΓ.length; have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
  have hlogD : Nat.log2 FΔ.length ≤ L := by
    have := nat_log2_le_self_local FΔ.length; have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
  have hlogG1 : Nat.log2 (FΓ.length + 1) ≤ L := by
    have := nat_log2_le_self_local (FΓ.length + 1)
    have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
  have hlogD1 : Nat.log2 (FΔ.length + 1) ≤ L := by
    have := nat_log2_le_self_local (FΔ.length + 1)
    have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
  have hlogB2 : Nat.log2 B₂ + 1 ≤ (eb2 + 1) * (Nat.log2 B + 1) := by
    have := nat_log2_pow_le B eb2; dsimp only [B₂]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hcD0 : D + cD₀ * (Nat.log2 B + 1) + dC₀ ≤ d := by
    have : cD₀ ≤ cD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have := Nat.mul_le_mul_right (Nat.log2 B + 1) this
    have : dC₀ ≤ dC_base := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    dsimp only [dC] at hd; omega
  have hFD : ∀ i ≤ m + 1, (F i).bDepth ≤ dBase := fun i hi => by
    have hρi : ∀ y, updateEnv ρ x i y ≤ B₂ := fun y => by
      by_cases hy : y = x
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB2
    have hD1 := bDepth_bformTranslate_le φ B₂ D S (Nat.le_trans hB hBB2) (updateEnv ρ x i) E hρi hE2
    have hmul : φ.bformLogCoeff * (Nat.log2 B₂ + 1) ≤ cD * (Nat.log2 B + 1) :=
      calc φ.bformLogCoeff * (Nat.log2 B₂ + 1)
          ≤ φ.bformLogCoeff * ((eb2 + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul_left _ hlogB2
        _ = ((eb2 + 1) * φ.bformLogCoeff) * (Nat.log2 B + 1) := by ac_rfl
        _ ≤ cD * (Nat.log2 B + 1) := Nat.mul_le_mul_right _ (by
            have h1' : (eb2 + 1) * φ.bformLogCoeff ≤ (eb2 + 1) * max cD₁ φ.bformLogCoeff :=
              Nat.mul_le_mul_left (eb2 + 1) (Nat.le_max_right cD₁ φ.bformLogCoeff)
            have h2' : (eb2 + 1) * max cD₁ φ.bformLogCoeff ≤ cD :=
              Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
            exact Nat.le_trans h1' h2')
    have hdc : φ.bformDepthConst ≤ dC_base := by dsimp only [dC_base]; omega
    dsimp only [F, dBase]; omega
  have hFS : ∀ i ≤ m + 1, (F i).bSize ≤ M := fun i hi => by
    have hρi : ∀ y, updateEnv ρ x i y ≤ B₂ := fun y => by
      by_cases hy : y = x
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB2
    have hS1 := bSize_bformTranslate_le φ B₂ D S (Nat.le_trans hB hBB2) hS (updateEnv ρ x i) E hρi hE2
    have hpow : B₂ ^ φ.bformSizeExp = B ^ (eb2 * φ.bformSizeExp) := (Nat.pow_mul B eb2 φ.bformSizeExp).symm
    have hpow' : B₂ ^ φ.bformSizeExp * S ≤ M := by
      rw [hpow]
      exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    exact Nat.le_trans hS1 hpow'
  have hbase_p := hbase B D S d hB hS ρ E hρ hE hcD0
  dsimp only [bformSequent] at hbase_p
  rw [List.map_cons, hψ0 ρ E] at hbase_p
  change DAGDerives d (B ^ e₀ * S) (.imp H (balOr (F 0 :: FΔ))) at hbase_p
  have hu0 := dag_uncons_balOr_R hbase_p (by
    have hF0 := hFD 0 (Nat.zero_le _)
    have := hDG; have := hDD; have := hDGb; have := hlogG; have := hlogD1; have := hd
    dsimp only [H, dBase, dC] at *; omega)
  have hstep_p : ∀ i < m, DAGDerives d
      (M + (25000 * (L + 5) * (L + 5) * (L + 5) * M) + (25000 * (L + 5) * (L + 5) * (L + 5) * M))
      (.imp (.and (F i) H) (.or (F (i + 1)) R)) := fun i hi => by
    have hρi : ∀ y, updateEnv ρ z i y ≤ B₂ := fun y => by
      by_cases hy : y = z
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hBB2
    have hd1 : D + cD₁ * (Nat.log2 B₂ + 1) + dC₁ ≤ d := by
      have hmul : cD₁ * (Nat.log2 B₂ + 1) ≤ cD * (Nat.log2 B + 1) :=
        calc cD₁ * (Nat.log2 B₂ + 1) ≤ cD₁ * ((eb2 + 1) * (Nat.log2 B + 1)) := Nat.mul_le_mul_left _ hlogB2
          _ = ((eb2 + 1) * cD₁) * (Nat.log2 B + 1) := by ac_rfl
          _ ≤ cD * (Nat.log2 B + 1) := Nat.mul_le_mul_right _ (by
              have h1' : (eb2 + 1) * cD₁ ≤ (eb2 + 1) * max cD₁ φ.bformLogCoeff :=
                Nat.mul_le_mul_left (eb2 + 1) (Nat.le_max_left cD₁ φ.bformLogCoeff)
              have h2' : (eb2 + 1) * max cD₁ φ.bformLogCoeff ≤ cD :=
                Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
              exact Nat.le_trans h1' h2')
      have hdc1 : dC₁ ≤ dC_base := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      dsimp only [dC] at hd; omega
    have hpi := hstep B₂ D S d (Nat.le_trans hB hBB2) hS (updateEnv ρ z i) E hρi hE2 hd1
    have hG_eq : Γ.map (bformTranslate (updateEnv ρ z i) E) = FΓ := List.map_congr_left fun γ hγ =>
      bformTranslate_update_above E γ ρ z i (hfG γ hγ)
    have hD_eq : Δ.map (bformTranslate (updateEnv ρ z i) E) = FΔ := List.map_congr_left fun δ hδ =>
      bformTranslate_update_above E δ ρ z i (hfD δ hδ)
    dsimp only [bformSequent] at hpi
    rw [List.map_cons, List.map_cons, hG_eq, hD_eq, hψl i ρ E, hψs i ρ E] at hpi
    change DAGDerives d (B₂ ^ e₁ * S) (.imp (bBigAnd (F i :: FΓ)) (balOr (F (i + 1) :: FΔ))) at hpi
    have hFi := hFD i (by omega); have hFi1 := hFD (i + 1) (by omega)
    have huG := dag_uncons_bBigAnd_L hpi (by
      have hb1 := bDepth_balOr_le (F (i + 1) :: FΔ) (bMaxDepth (F (i + 1) :: FΔ))
        (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
      simp only [List.length_cons, bMaxDepth] at hb1
      have := hDG; have := hDD; have := hlogD1; have := hlogG1; have := hd
      dsimp only [dBase, dC] at *; omega)
    have huD := dag_uncons_balOr_R huG (by
      have hdg := hDGb
      have hfd1 : ((F i).and H).bDepth ≤ max (F i).bDepth (Nat.log2 FΓ.length + bMaxDepth FΓ + 1) + 1 := by
        dsimp only [H]; simp only [BForm.bDepth]; omega
      have := hDG; have := hDD; have := hlogD1; have := hlogG1; have := hd
      dsimp only [H, dBase, dC] at *; omega)
    refine huD.mono (Nat.le_refl d) ?_
    have hs_M : B₂ ^ e₁ * S ≤ M := by
      have hpow : B₂ ^ e₁ = B ^ (eb2 * e₁) := (Nat.pow_mul B eb2 e₁).symm
      rw [hpow]; exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
    have hG_sz : bSumSize FΓ ≤ L * M := bSumSize_map_le_bound (eBase := eM) (L := L) hB hS hE ρ hρ Γ
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (by dsimp only [L]; omega)
    have hD_sz : bSumSize FΔ ≤ L * M := bSumSize_map_le_bound (eBase := eM) (L := L) hB hS hE ρ hρ Δ
      (by
        have : bformListSizeExp Δ ≤ bformListSizeExp Δ' := Nat.le_max_right _ _
        dsimp only [eM, Δ'] at *; omega)
      (by dsimp only [L]; omega)
    have hFiS := hFS i (by omega); have hFi1S := hFS (i + 1) (by omega)
    have hLG1 : FΓ.length ≤ L + 1 := by have : FΓ.length = Γ.length := List.length_map _; dsimp only [L]; omega
    have hLD1 : FΔ.length ≤ L + 1 := by have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
    have hbD1 := bSize_balOr_le (F (i + 1) :: FΔ)
    have hbD1' : (balOr (F (i + 1) :: FΔ)).bSize ≤ 2 * (L * M) + 2 * M + 2 := by
      have : bSumSize (F (i + 1) :: FΔ) = (F (i + 1)).bSize + bSumSize FΔ := rfl
      rw [this] at hbD1; clear this; omega
    have hbFiG1 : ((F i).and (bBigAnd FΓ)).bSize ≤ 2 * (L * M) + 2 * M + 2 := by
      have := bSize_bBigAnd_le FΓ
      have := hG_sz; have := hFiS
      simp only [BForm.bSize]; omega
    have hcon1 := dag_ind_step_cons_size_le hMpos hLpos hLG1
      (Nat.le_trans hFiS (by omega : M ≤ 2 * M + 1)) hG_sz hbD1'
    have hcon2 := dag_ind_step_cons_size_le hMpos hLpos hLD1
      (Nat.le_trans hFi1S (by omega : M ≤ 2 * M + 1)) hD_sz hbFiG1
    have htot := Nat.add_le_add (Nat.add_le_add hs_M hcon1) hcon2
    simp only [← Nat.add_assoc] at htot ⊢
    exact htot
  have hG_sz : bSumSize FΓ ≤ L * M := bSumSize_map_le_bound (eBase := eM) (L := L) hB hS hE ρ hρ Γ
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    (by dsimp only [L]; omega)
  have hD_sz : bSumSize FΔ ≤ L * M := bSumSize_map_le_bound (eBase := eM) (L := L) hB hS hE ρ hρ Δ
    (by
      have : bformListSizeExp Δ ≤ bformListSizeExp Δ' := Nat.le_max_right _ _
      dsimp only [eM, Δ'] at *; omega)
    (by dsimp only [L]; omega)
  have hbH : H.bSize ≤ 3 * L * M := by
    have h1 := bSize_bBigAnd_le FΓ; have h1LM : 1 ≤ L * M := Nat.mul_pos hLpos hMpos
    dsimp only [H]
    have h2 : 2 * bSumSize FΓ + 1 ≤ 3 * (L * M) := by omega
    rw [Nat.mul_assoc]; exact Nat.le_trans h1 h2
  have hbR : R.bSize ≤ 3 * L * M := by
    have h1 := bSize_balOr_le FΔ; have h1LM : 1 ≤ L * M := Nat.mul_pos hLpos hMpos
    dsimp only [R]
    have h2 : 2 * bSumSize FΔ + 1 ≤ 3 * (L * M) := by omega
    rw [Nat.mul_assoc]; exact Nat.le_trans h1 h2
  have h0_sz : B ^ e₀ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have hLD_len : FΔ.length ≤ L + 1 := by
    have : FΔ.length = Δ.length := List.length_map _; dsimp only [L]; omega
  have hbH2 : H.bSize ≤ 2 * (L * M) + 1 :=
    Nat.le_trans (bSize_bBigAnd_le FΓ) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hG_sz) 1)
  have h0_bound : B ^ e₀ * S + 20000 * (FΔ.length + 3) * (FΔ.length + 3) * ((F 0).bSize + bSumSize FΔ + 2) +
      90 * H.bSize + 500 * ((F 0).bSize + bSumSize FΔ + 4) ≤
      M + 25000 * (L + 5) * (L + 5) * (L + 5) * M := by
    have hF0S : (F 0).bSize ≤ 2 * M + 1 := Nat.le_trans (hFS 0 (Nat.zero_le _)) (by omega)
    have hq := dag_quant_outer_cons_size_le hMpos hLpos hLD_len hF0S hD_sz hbH2
    have hadd := Nat.add_le_add h0_sz hq
    rw [← Nat.add_assoc, ← Nat.add_assoc] at hadd
    exact hadd
  have hchain := dag_ind_chain_aux H R F m hbH hbR
    (fun i hi => hFD i (Nat.le_succ_of_le hi)) (fun i hi => hFS i (Nat.le_succ_of_le hi))
    (by have := hDG; have := hDD; have := hDGb; have := hDDb; have := hlogG; have := hlogD; have := hd
        dsimp only [H, R, dBase, dC] at *; omega)
    (hu0.mono (Nat.le_refl d) h0_bound) hstep_p m (Nat.le_refl m)
  have hcons := dag_cons_balOr_R hchain (by
    have hFm := hFD m (Nat.le_succ m)
    have := hDG; have := hDD; have := hDGb; have := hlogG; have := hlogD1; have := hd
    dsimp only [H, R, dBase, dC] at *; omega)
  have hFm_eq : F m = bformTranslate ρ E (φ.substNum x t) := (bformTranslate_substNum x t E φ ρ).symm
  dsimp only [bformSequent]; rw [List.map_cons, ← hFm_eq]
  change DAGDerives d (B ^ (eb + 2 + eM + cDAGRulePow + C) * S) (.imp H (balOr (F m :: FΔ)))
  refine hcons.mono (Nat.le_refl d) ?_
  have hcons_le : 20000 * (FΔ.length + 3) * (FΔ.length + 3) * ((F m).bSize + bSumSize FΔ + 2) +
      90 * H.bSize + 500 * ((F m).bSize + bSumSize FΔ + 4) ≤
      25000 * (L + 5) * (L + 5) * (L + 5) * M :=
    dag_quant_outer_cons_size_le hMpos hLpos hLD_len
      (Nat.le_trans (hFS m (Nat.le_succ m)) (by omega : M ≤ 2 * M + 1))
      hD_sz hbH2
  let L5 := (L + 5) * (L + 5) * (L + 5)
  have hc200 : 2000 ≤ cDAGRule := cDAGRule_ge_2000
  have hL5_pos : 1 ≤ L5 := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hL_L5 : L ≤ L5 :=
    Nat.le_trans (by omega : L ≤ L + 5) (Nat.le_mul_of_pos_left (L + 5) (Nat.mul_pos (by omega) (by omega)))
  have hm1_le : m + 1 ≤ 2 * B₁ := by have hB1_pos : 1 ≤ B₁ := Nat.pow_pos (by omega); omega
  have hstep_sz : (M + 25000 * L5 * M) +
      (M + 25000 * L5 * M + 25000 * L5 * M) +
      (cDAGRule + 20) * (3 * L * M + M + 3 * L * M + M) + 20 ≤
      (cDAGRule + 200) * (100000 * L5 * M) := by
    have hM_L5M : M ≤ L5 * M := Nat.le_mul_of_pos_left M hL5_pos
    have hLM_L5M : L * M ≤ L5 * M := Nat.mul_le_mul_right M hL_L5
    have hmid_le : 3 * L * M + M + 3 * L * M + M ≤ 8 * (L5 * M) := by
      have : 3 * L * M + M + 3 * L * M + M = 6 * (L * M) + 2 * M := by rw [Nat.mul_assoc 3 L M]; omega
      omega
    have h1 : (M + 25000 * L5 * M) + (M + 25000 * L5 * M + 25000 * L5 * M) + 20 ≤ 75022 * (L5 * M) := by
      have : 20 ≤ 20 * (L5 * M) := Nat.le_mul_of_pos_right 20 (Nat.mul_pos hL5_pos hMpos)
      rw [Nat.mul_assoc 25000 L5 M]; omega
    have h2 : (cDAGRule + 20) * (3 * L * M + M + 3 * L * M + M) ≤ (cDAGRule + 200) * (8 * (L5 * M)) :=
      Nat.mul_le_mul (by omega) hmid_le
    have h1' : 75022 * (L5 * M) ≤ (cDAGRule + 200) * (75022 * (L5 * M)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hcomb : (cDAGRule + 200) * (75022 * (L5 * M)) + (cDAGRule + 200) * (8 * (L5 * M)) ≤
        (cDAGRule + 200) * (100000 * L5 * M) := by
      rw [← Nat.mul_add]; refine Nat.mul_le_mul_left _ ?_
      rw [← Nat.add_mul, Nat.mul_assoc 100000 L5 M]
      exact Nat.mul_le_mul_right (L5 * M) (by decide)
    have hre : (M + 25000 * L5 * M) + (M + 25000 * L5 * M + 25000 * L5 * M) +
          (cDAGRule + 20) * (3 * L * M + M + 3 * L * M + M) + 20 =
        ((M + 25000 * L5 * M) + (M + 25000 * L5 * M + 25000 * L5 * M) + 20) +
          (cDAGRule + 20) * (3 * L * M + M + 3 * L * M + M) := by omega
    exact Nat.le_trans (le_of_eq hre)
      (Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_trans (Nat.add_le_add_right h1' _) hcomb))
  have htot1 : (m + 1) * ((M + 25000 * (L + 5) * (L + 5) * (L + 5) * M) +
      (M + 25000 * (L + 5) * (L + 5) * (L + 5) * M + 25000 * (L + 5) * (L + 5) * (L + 5) * M) +
      (cDAGRule + 20) * (3 * L * M + M + 3 * L * M + M) + 20) +
      (20000 * (FΔ.length + 3) * (FΔ.length + 3) * ((F m).bSize + bSumSize FΔ + 2) +
        90 * H.bSize + 500 * ((F m).bSize + bSumSize FΔ + 4)) ≤
      (cDAGRule + 200) * C * (2 * B₁ * M) := by
    have hpart1 : (m + 1) * _ ≤ (2 * B₁) * ((cDAGRule + 200) * (100000 * L5 * M)) :=
      Nat.mul_le_mul hm1_le hstep_sz
    have hpart2 : 25000 * L5 * M ≤ (cDAGRule + 200) * (25000 * L5 * M) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h2' : 25000 * L5 * M ≤ (cDAGRule + 200) * (25000 * L5 * M) * (2 * B₁) :=
      Nat.le_trans hpart2 (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))))
    have hcons_le' : 20000 * (FΔ.length + 3) * (FΔ.length + 3) * ((F m).bSize + bSumSize FΔ + 2) +
        90 * H.bSize + 500 * ((F m).bSize + bSumSize FΔ + 4) ≤ 25000 * L5 * M :=
      Nat.le_trans hcons_le (le_of_eq (by dsimp only [L5]; ac_rfl))
    have hcons' := Nat.le_trans hcons_le' h2'
    have hadd := Nat.add_le_add hpart1 hcons'
    have heq : (2 * B₁) * ((cDAGRule + 200) * (100000 * L5 * M)) +
        (cDAGRule + 200) * (25000 * L5 * M) * (2 * B₁) ≤
        (cDAGRule + 200) * C * (2 * B₁ * M) := by
      have hf : (2 * B₁) * ((cDAGRule + 200) * (100000 * L5 * M)) +
          (cDAGRule + 200) * (25000 * L5 * M) * (2 * B₁) =
          (cDAGRule + 200) * ((100000 + 25000) * L5) * (2 * B₁ * M) := by
        rw [Nat.mul_assoc 100000 L5 M, Nat.mul_assoc 25000 L5 M]
        have ha : (2 * B₁) * ((cDAGRule + 200) * (100000 * (L5 * M))) =
            (cDAGRule + 200) * (100000 * L5) * (2 * B₁ * M) := by ac_rfl
        have hb : (cDAGRule + 200) * (25000 * (L5 * M)) * (2 * B₁) =
            (cDAGRule + 200) * (25000 * L5) * (2 * B₁ * M) := by ac_rfl
        rw [ha, hb, ← Nat.add_mul, ← Nat.mul_add, ← Nat.add_mul]
      rw [hf]
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
      dsimp only [C, L5]
      calc (100000 + 25000) * ((L + 5) * (L + 5) * (L + 5))
          ≤ 400000 * ((L + 5) * (L + 5) * (L + 5)) := Nat.mul_le_mul_right _ (by decide)
        _ = 400000 * (L + 5) * (L + 5) * (L + 5) := by ac_rfl
    have hL5_mul : 25000 * (L + 5) * (L + 5) * (L + 5) * M = 25000 * L5 * M := by
      dsimp only [L5]; ac_rfl
    rw [hL5_mul]
    exact Nat.le_trans hadd heq
  rw [← Nat.add_assoc, ← Nat.add_assoc] at htot1
  have hpow := dag_const_rule_pow_le (S := S) hB hCpos (eBase := eM + (eb + 2))
  have hB2M : (cDAGRule + 200) * C * (2 * B₁ * M) ≤
      (cDAGRule + 200) * C * (B ^ (eM + (eb + 2)) * S) := by
    refine Nat.mul_le_mul_left _ ?_
    have h4 : 2 * B₁ ≤ B ^ (eb + 2) := by
      have : 2 ≤ B ^ 2 := by
        calc 2 ≤ B := hB
          _ = B ^ 1 := (Nat.pow_one B).symm
          _ ≤ B ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
      calc 2 * B₁ = B₁ * 2 := Nat.mul_comm 2 B₁
        _ ≤ B₁ * B ^ 2 := Nat.mul_le_mul_left B₁ this
        _ = B ^ (eb + 2) := (Nat.pow_add B eb 2).symm
    calc 2 * B₁ * M ≤ B ^ (eb + 2) * M := Nat.mul_le_mul_right M h4
      _ = B ^ (eM + (eb + 2)) * S := by
          dsimp only [M]; rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm (eb + 2) eM]
  have hfin := Nat.le_trans htot1 (Nat.le_trans hB2M hpow)
  have hexp : eb + 2 + eM + cDAGRulePow + C = eM + (eb + 2) + cDAGRulePow + C := by omega
  rw [hexp]
  simp only [← Nat.add_assoc] at hfin ⊢
  exact hfin

/-- `V0Proof.ax` compilation in `bformSequent`. -/
theorem dag_seq_ax_compile (φ : SigmaB0Form) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E [φ] [φ]) := by
  refine ⟨φ.bformLogCoeff, φ.bformDepthConst + 4, φ.bformSizeExp + 6,
    fun B D S d hB hS ρ E hρ hE hd => ?_⟩
  have hD := bDepth_bformTranslate_le φ B D S hB ρ E hρ hE
  have hSφ := bSize_bformTranslate_le φ B D S hB hS ρ E hρ hE
  have hax := dag_seq_ax (d := d) (bformTranslate ρ E φ) (by omega)
  change DAGDerives d _ (bformSequent ρ E [φ] [φ]) at hax
  refine hax.mono (Nat.le_refl d) ?_
  have h1 : 45 ≤ B ^ 6 := by
    calc 45 ≤ 64 := by decide
      _ = 2 ^ 6 := rfl
      _ ≤ B ^ 6 := Nat.pow_le_pow_left hB 6
  have hS1 : 1 ≤ (bformTranslate ρ E φ).bSize := BForm.bSize_pos _
  have h25 : 25 * (bformTranslate ρ E φ).bSize + 20 ≤ 45 * (bformTranslate ρ E φ).bSize := by omega
  calc 25 * (bformTranslate ρ E φ).bSize + 20
      ≤ 45 * (bformTranslate ρ E φ).bSize := h25
    _ ≤ B ^ 6 * (B ^ φ.bformSizeExp * S) := Nat.mul_le_mul h1 hSφ
    _ = B ^ (φ.bformSizeExp + 6) * S := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm 6 φ.bformSizeExp]

/-- Ground constant `.iff` compilation for `V0Proof.basicLtSucc`. -/
theorem dag_seq_const_ltSucc (t₁ t₂ : NumTerm) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E [] [.iff (.lt t₁ (.add t₂ .one)) (.le t₁ t₂)]) := by
  refine ⟨0, 72, cDAGRulePow + 1, fun B D S d hB hS ρ E _ _ hd => ?_⟩
  let sT : BSchema := .imp .top (.and (.or (.neg .top) .top) (.or (.neg .top) .top))
  let sF : BSchema := .imp .top (.and (.or (.neg .bot) .bot) (.or (.neg .bot) .bot))
  have hpow : cDAGRule * 1 ≤ B ^ (cDAGRulePow + 1) * S := by
    have h1 := dag_const_rule_pow_le (B := B) (eBase := 0) (C := 1) (S := S) hB (by decide)
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.zero_add] at h1
    have h2 : cDAGRule * 1 ≤ (cDAGRule + 200) * S :=
      Nat.le_trans (by omega : cDAGRule * 1 ≤ cDAGRule + 200) (Nat.le_mul_of_pos_right _ hS)
    exact Nat.le_trans h2 h1
  dsimp only [bformSequent, bSeqForm, SigmaB0Form.iff, SigmaB0Form.imp, List.map, bformTranslate]
  rw [bBigAnd.eq_def, balOr.eq_def]
  by_cases hle : t₁.evalLen ρ (fun U => (E U).length) ≤ t₂.evalLen ρ (fun U => (E U).length)
  · have h1 : decide (t₁.evalLen ρ (fun U => (E U).length) ≤
        t₂.evalLen ρ (fun U => (E U).length)) = true := decide_eq_true hle
    have h2 : decide (t₁.evalLen ρ (fun U => (E U).length) <
        (NumTerm.add t₂ .one).evalLen ρ (fun U => (E U).length)) = true :=
      decide_eq_true (by simp only [NumTerm.evalLen]; exact Nat.lt_succ_of_le hle)
    rw [h1, h2]; simp only [↓reduceIte]
    exact (dag_rule4 sT rfl (by decide) (by decide) (by decide) [] 0 1 d (by decide)
      (fun _ hm => by cases hm) (fun _ hm => by cases hm) (by omega)).mono (Nat.le_refl d) hpow
  · have h1 : decide (t₁.evalLen ρ (fun U => (E U).length) ≤
        t₂.evalLen ρ (fun U => (E U).length)) = false := decide_eq_false hle
    have h2 : decide (t₁.evalLen ρ (fun U => (E U).length) <
        (NumTerm.add t₂ .one).evalLen ρ (fun U => (E U).length)) = false :=
      decide_eq_false (by simp only [NumTerm.evalLen]; omega)
    rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact (dag_rule4 sF rfl (by decide) (by decide) (by decide) [] 0 1 d (by decide)
      (fun _ hm => by cases hm) (fun _ hm => by cases hm) (by omega)).mono (Nat.le_refl d) hpow

/-- Ground constant `.iff` compilation for `V0Proof.basicLeIff`. -/
theorem dag_seq_const_leIff (t₁ t₂ : NumTerm) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E [] [.iff (.le t₁ t₂) (.or (.lt t₁ t₂) (.eq t₁ t₂))]) := by
  refine ⟨0, 72, cDAGRulePow + 1, fun B D S d hB hS ρ E _ _ hd => ?_⟩
  let s11 : BSchema := .imp .top (.and (.or (.neg .top) (.or .top .top)) (.or (.neg (.or .top .top)) .top))
  let s10 : BSchema := .imp .top (.and (.or (.neg .top) (.or .top .bot)) (.or (.neg (.or .top .bot)) .top))
  let s01 : BSchema := .imp .top (.and (.or (.neg .top) (.or .bot .top)) (.or (.neg (.or .bot .top)) .top))
  let s00 : BSchema := .imp .top (.and (.or (.neg .bot) (.or .bot .bot)) (.or (.neg (.or .bot .bot)) .bot))
  have hpow : cDAGRule * 1 ≤ B ^ (cDAGRulePow + 1) * S := by
    have h1 := dag_const_rule_pow_le (B := B) (eBase := 0) (C := 1) (S := S) hB (by decide)
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.zero_add] at h1
    have h2 : cDAGRule * 1 ≤ (cDAGRule + 200) * S :=
      Nat.le_trans (by omega : cDAGRule * 1 ≤ cDAGRule + 200) (Nat.le_mul_of_pos_right _ hS)
    exact Nat.le_trans h2 h1
  dsimp only [bformSequent, bSeqForm, SigmaB0Form.iff, SigmaB0Form.imp, List.map, bformTranslate]
  rw [bBigAnd.eq_def, balOr.eq_def]
  simp only [beq_iff_eq]
  by_cases hlt : t₁.evalLen ρ (fun U => (E U).length) < t₂.evalLen ρ (fun U => (E U).length)
  · have hc : decide (t₁.evalLen ρ (fun U => (E U).length) <
        t₂.evalLen ρ (fun U => (E U).length)) = true := decide_eq_true hlt
    have hb : decide (t₁.evalLen ρ (fun U => (E U).length) ≤
        t₂.evalLen ρ (fun U => (E U).length)) = true := decide_eq_true (Nat.le_of_lt hlt)
    by_cases heq : t₁.evalLen ρ (fun U => (E U).length) = t₂.evalLen ρ (fun U => (E U).length)
    · rw [hb, hc]; simp only [heq, ↓reduceIte]
      exact (dag_rule4 s11 rfl (by decide) (by decide) (by decide) [] 0 1 d (by decide)
        (fun _ hm => by cases hm) (fun _ hm => by cases hm) (by omega)).mono (Nat.le_refl d) hpow
    · rw [hb, hc]; simp only [heq, ↓reduceIte]
      exact (dag_rule4 s10 rfl (by decide) (by decide) (by decide) [] 0 1 d (by decide)
        (fun _ hm => by cases hm) (fun _ hm => by cases hm) (by omega)).mono (Nat.le_refl d) hpow
  · have hc : decide (t₁.evalLen ρ (fun U => (E U).length) <
        t₂.evalLen ρ (fun U => (E U).length)) = false := decide_eq_false hlt
    by_cases heq : t₁.evalLen ρ (fun U => (E U).length) = t₂.evalLen ρ (fun U => (E U).length)
    · have hb : decide (t₁.evalLen ρ (fun U => (E U).length) ≤
          t₂.evalLen ρ (fun U => (E U).length)) = true := decide_eq_true (Nat.le_of_eq heq)
      rw [hb, hc]; simp only [heq, ↓reduceIte]
      exact (dag_rule4 s01 rfl (by decide) (by decide) (by decide) [] 0 1 d (by decide)
        (fun _ hm => by cases hm) (fun _ hm => by cases hm) (by omega)).mono (Nat.le_refl d) hpow
    · have hb : decide (t₁.evalLen ρ (fun U => (E U).length) ≤
          t₂.evalLen ρ (fun U => (E U).length)) = false := decide_eq_false (by omega)
      rw [hb, hc]; simp only [heq, ↓reduceIte]
      exact (dag_rule4 s00 rfl (by decide) (by decide) (by decide) [] 0 1 d (by decide)
        (fun _ hm => by cases hm) (fun _ hm => by cases hm) (by omega)).mono (Nat.le_refl d) hpow

/-- Compile any `V0Proof Γ Δ` into `O(log B)`-depth, polynomial-size `DAGDerives`. -/
theorem compileV0ToDAG {Γ Δ : List SigmaB0Form} (π : V0Proof Γ Δ) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ Δ) := by
  induction π with
  | ax φ => exact dag_seq_ax_compile φ
  | weakL φ _ ih =>
      exact dag_struct_compile (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) ih
  | weakR φ _ ih =>
      exact dag_struct_compile (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) ih
  | contrL φ _ ih =>
      exact dag_struct_compile (fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self) id)
        (fun _ h => h) ih
  | contrR φ _ ih =>
      exact dag_struct_compile (fun _ h => h)
        (fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self) id) ih
  | exchL φ ψ _ ih =>
      exact dag_struct_compile (fun _ h => by
        simp only [List.mem_append, List.mem_cons] at h ⊢; tauto) (fun _ h => h) ih
  | exchR φ ψ _ ih =>
      exact dag_struct_compile (fun _ h => h) (fun _ h => by
        simp only [List.mem_append, List.mem_cons] at h ⊢; tauto) ih
  | cut φ _ _ ih1 ih2 => exact dag_cut_compile _ _ φ ih1 ih2
  | constFalseL =>
      refine ⟨0, 4, 6, fun B D S d hB hS ρ E _ _ hd => ?_⟩
      refine (dag_seq_constFalseL (d := d) (by omega)).mono (Nat.le_refl d) ?_
      have h1 : 45 ≤ B ^ 6 := Nat.le_trans (by decide : 45 ≤ 2 ^ 6) (Nat.pow_le_pow_left hB 6)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hS)
  | constTrueR =>
      refine ⟨0, 4, 6, fun B D S d hB hS ρ E _ _ hd => ?_⟩
      refine (dag_seq_constTrueR (d := d) (by omega)).mono (Nat.le_refl d) ?_
      have h1 : 45 ≤ B ^ 6 := Nat.le_trans (by decide : 45 ≤ 2 ^ 6) (Nat.pow_le_pow_left hB 6)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hS)
  | negL φ _ ih => exact dag_seq_negL_compile φ ih
  | negR φ _ ih => exact dag_seq_negR_compile φ ih
  | andL₁ φ ψ _ ih => exact dag_seq_andL1_compile φ ψ ih
  | andL₂ φ ψ _ ih => exact dag_seq_andL2_compile φ ψ ih
  | andR φ ψ _ _ ih1 ih2 => exact dag_seq_andR_compile φ ψ ih1 ih2
  | orL φ ψ _ _ ih1 ih2 => exact dag_seq_orL_compile φ ψ ih1 ih2
  | orR₁ φ ψ _ ih => exact dag_seq_orR1_compile φ ψ ih
  | orR₂ φ ψ _ ih => exact dag_seq_orR2_compile φ ψ ih
  | bAllL x b s φ _ ih => exact dag_bAllL_compile x b s φ ih
  | bAllR x b φ hfresh _ ih =>
      exact dag_bAllR_compile x x b φ φ hfresh.1 hfresh.2.1 hfresh.2.2 (fun _ _ _ => rfl) ih
  | bExL x b φ hfresh _ ih =>
      exact dag_bExL_compile x x b φ φ hfresh.1 hfresh.2.1 hfresh.2.2 (fun _ _ _ => rfl) ih
  | bExR x b s φ _ ih => exact dag_bExR_compile x b s φ ih
  | basicAddZero t =>
      exact dag_seq_basicArith_compile (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen]⟩)
  | basicAddSucc t₁ t₂ =>
      exact dag_seq_basicArith_compile (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen, Nat.add_assoc]⟩)
  | basicMulZero t =>
      exact dag_seq_basicArith_compile (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen]⟩)
  | basicMulSucc t₁ t₂ =>
      exact dag_seq_basicArith_compile (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by
          simp [satArithAtom, NumTerm.evalLen, Nat.mul_add]⟩)
  | basicLtZero t =>
      exact dag_seq_basicArith_compile (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L h => by have := h _ List.mem_cons_self; simp [satArithAtom, NumTerm.evalLen] at this)
  | basicLtSucc t₁ t₂ => exact dag_seq_const_ltSucc t₁ t₂
  | basicLeIff t₁ t₂ => exact dag_seq_const_leIff t₁ t₂
  | basicEqRefl t =>
      exact dag_seq_basicArith_compile (fun _ h => by simp at h; subst h; rfl)
        (fun ρ L _ => ⟨_, List.mem_cons_self, by simp [satArithAtom]⟩)
  | basicEqSymm t₁ t₂ =>
      exact dag_seq_basicArith_compile (fun _ h => by simp at h; rcases h with rfl | rfl <;> rfl)
        (fun ρ L h => ⟨_, List.mem_cons_self, by
          have := h _ List.mem_cons_self; simp [satArithAtom] at this ⊢; exact this.symm⟩)
  | basicEqTrans t₁ t₂ t₃ =>
      exact dag_seq_basicArith_compile (fun _ h => by simp at h; rcases h with rfl | rfl | rfl <;> rfl)
        (fun ρ L h => ⟨_, List.mem_cons_self, by
          have h1 := h _ List.mem_cons_self
          have h2 := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp [satArithAtom] at h1 h2 ⊢; exact h1.trans h2⟩)
  | basicMemLtLen t X => exact dag_seq_basicMemLtLen_compile t X
  | basicMemCong t₁ t₂ X => exact dag_seq_basicMemCong_compile t₁ t₂ X
  | basicArith hatoms hvalid => exact dag_seq_basicArith_compile hatoms hvalid
  | ind x t φ hfresh _ _ ih0 ihs =>
      exact dag_ind_compile x x t φ (φ.substNum x .zero) φ (φ.substNum x (.add (.var x) .one))
        hfresh.1 hfresh.2
        (fun ρ E => bformTranslate_substNum x .zero E φ ρ |>.trans (by simp [NumTerm.evalLen]))
        (fun _ _ _ => rfl)
        (fun i ρ E => by
          rw [bformTranslate_substNum]; simp only [NumTerm.evalLen, updateEnv_same]
          exact bformTranslate_congr_env E φ _ _ fun y _ => by
            by_cases hy : y = x
            · subst hy; simp [updateEnv_same]
            · simp [updateEnv, hy])
        ih0 ihs

/-- Compile any `V0ExtProof Γ Δ` into `O(log B)`-depth, polynomial-size `DAGDerives`. -/
theorem compileV0ExtToDAG {Γ Δ : List SigmaB0Form} (π : V0ExtProof Γ Δ) :
    ∃ (cD dC eP : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ eP * S) (bformSequent ρ E Γ Δ) := by
  induction π with
  | ofV0 π₀ => exact compileV0ToDAG π₀
  | ax φ => exact dag_seq_ax_compile φ
  | struct hL hR _ ih => exact dag_struct_compile hL hR ih
  | cut φ _ _ ih1 ih2 => exact dag_cut_compile _ _ φ ih1 ih2
  | constFalseL =>
      refine ⟨0, 4, 6, fun B D S d hB hS ρ E _ _ hd => ?_⟩
      refine (dag_seq_constFalseL (d := d) (by omega)).mono (Nat.le_refl d) ?_
      have h1 : 45 ≤ B ^ 6 := Nat.le_trans (by decide : 45 ≤ 2 ^ 6) (Nat.pow_le_pow_left hB 6)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hS)
  | constTrueR =>
      refine ⟨0, 4, 6, fun B D S d hB hS ρ E _ _ hd => ?_⟩
      refine (dag_seq_constTrueR (d := d) (by omega)).mono (Nat.le_refl d) ?_
      have h1 : 45 ≤ B ^ 6 := Nat.le_trans (by decide : 45 ≤ 2 ^ 6) (Nat.pow_le_pow_left hB 6)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hS)
  | negL φ _ ih => exact dag_seq_negL_compile φ ih
  | negR φ _ ih => exact dag_seq_negR_compile φ ih
  | andL₁ φ ψ _ ih => exact dag_seq_andL1_compile φ ψ ih
  | andL₂ φ ψ _ ih => exact dag_seq_andL2_compile φ ψ ih
  | andR φ ψ _ _ ih1 ih2 => exact dag_seq_andR_compile φ ψ ih1 ih2
  | orL φ ψ _ _ ih1 ih2 => exact dag_seq_orL_compile φ ψ ih1 ih2
  | orR₁ φ ψ _ ih => exact dag_seq_orR1_compile φ ψ ih
  | orR₂ φ ψ _ ih => exact dag_seq_orR2_compile φ ψ ih
  | bAllL x b s φ _ ih => exact dag_bAllL_compile x b s φ ih
  | bAllR x z b φ hfresh _ ih =>
      exact dag_bAllR_compile x z b φ (φ.substNum x (.var z)) hfresh.1 hfresh.2.2.1 hfresh.2.2.2
        (fun i ρ E => bformTranslate_update_fresh_subst x z i φ ρ E hfresh.2.1) ih
  | bExL x z b φ hfresh _ ih =>
      exact dag_bExL_compile x z b φ (φ.substNum x (.var z)) hfresh.1 hfresh.2.2.1 hfresh.2.2.2
        (fun i ρ E => bformTranslate_update_fresh_subst x z i φ ρ E hfresh.2.1) ih
  | bExR x b s φ _ ih => exact dag_bExR_compile x b s φ ih
  | basicMemLtLen t X => exact dag_seq_basicMemLtLen_compile t X
  | basicMemCong t₁ t₂ X => exact dag_seq_basicMemCong_compile t₁ t₂ X
  | basicArith hatoms hvalid => exact dag_seq_basicArith_compile hatoms hvalid
  | ind x z t φ hfresh _ _ ih0 ihs =>
      exact dag_ind_compile x z t φ (φ.substNum x .zero) (φ.substNum x (.var z))
        (φ.substNum x (.add (.var z) .one))
        hfresh.2.1 hfresh.2.2
        (fun ρ E => bformTranslate_substNum x .zero E φ ρ |>.trans (by simp [NumTerm.evalLen]))
        (fun i ρ E => bformTranslate_update_fresh_subst x z i φ ρ E hfresh.1)
        (fun i ρ E => bformTranslate_update_fresh_succ x z i φ ρ E hfresh.1)
        ih0 ihs

/-! ## Section 2: `VNC1Proof` (`SecondOrderProof .vnc1`) Witness Compiler -/

/-- Exact string-length side condition for second-order context `L : List (Nat × NumTerm)`. -/
def bformEnvMatchesLen (L : List (Nat × NumTerm)) (ρ : Nat → Nat) (E : Nat → List BForm) : Prop :=
  ∀ p ∈ L, (E p.1).length = p.2.evalLen ρ (fun U => (E U).length)

/-- Witness-list bundle for translating a `Σ^B_1` succedent `Δ : List SigmaB1Form`
into `List BForm`, storing one `List BForm` witness per existential formula `.bExStr`. -/
def BFormWitList : List SigmaB1Form → Type
  | [] => Unit
  | .s0 _ :: Δ => BFormWitList Δ
  | .bExStr _ _ _ :: Δ => List BForm × BFormWitList Δ

/-- Translate a `Σ^B_1` list `Δ` into `List BForm` using witness tuple `w : BFormWitList Δ`. -/
def bformTranslateS1List (ρ : Nat → Nat) (E : Nat → List BForm) :
    (Δ : List SigmaB1Form) → BFormWitList Δ → List BForm
  | [], _ => []
  | .s0 φ :: Δ, w => bformTranslate ρ E φ :: bformTranslateS1List ρ E Δ w
  | .bExStr Y _ φ :: Δ, (fs, w) =>
      bformTranslate ρ (updateEnv E Y fs) φ :: bformTranslateS1List ρ E Δ w

/-- Exact length of `bformTranslateS1List ρ E Δ w`. -/
@[simp] theorem bformTranslateS1List_length (ρ : Nat → Nat) (E : Nat → List BForm) :
    ∀ (Δ : List SigmaB1Form) (w : BFormWitList Δ), (bformTranslateS1List ρ E Δ w).length = Δ.length
  | [], _ => rfl
  | .s0 _ :: Δ, w => by simp [bformTranslateS1List, bformTranslateS1List_length ρ E Δ w]
  | .bExStr _ _ _ :: Δ, (_, w) => by simp [bformTranslateS1List, bformTranslateS1List_length ρ E Δ w]

/-- Depth, size, and exact length bounds for every witness list inside `w : BFormWitList Δ`. -/
def BFormWitOk (B D_W eW S : Nat) (ρ : Nat → Nat) (E : Nat → List BForm) :
    (Δ : List SigmaB1Form) → BFormWitList Δ → Prop
  | [], _ => True
  | .s0 _ :: Δ, w => BFormWitOk B D_W eW S ρ E Δ w
  | .bExStr _ t _ :: Δ, (fs, w) =>
      fs.length = t.evalLen ρ (fun U => (E U).length) ∧
      (∀ f ∈ fs, f.bDepth ≤ D_W ∧ f.bSize ≤ B ^ eW * S) ∧
      BFormWitOk B D_W eW S ρ E Δ w

/-- Monotonicity of `BFormWitOk` in `(B, D_W, eW, S)`. -/
theorem BFormWitOk.mono {B B' D_W D_W' eW eW' S S' : Nat} {ρ : Nat → Nat}
    {E : Nat → List BForm} (hB : 1 ≤ B) (hBB : B ≤ B') (hDD : D_W ≤ D_W') (hee : eW ≤ eW')
    (hSS : S ≤ S') :
    ∀ {Δ : List SigmaB1Form} {w : BFormWitList Δ},
      BFormWitOk B D_W eW S ρ E Δ w → BFormWitOk B' D_W' eW' S' ρ E Δ w
  | [], _, _ => trivial
  | .s0 _ :: Δ, w, hw => BFormWitOk.mono (Δ := Δ) (w := w) hB hBB hDD hee hSS hw
  | .bExStr _ _ _ :: Δ, (_, w), ⟨hlen, hf, hrest⟩ =>
      ⟨hlen, fun f hmem =>
        let ⟨hd, hs⟩ := hf f hmem
        have hpow : B ^ eW ≤ B' ^ eW' :=
          Nat.le_trans (Nat.pow_le_pow_left hBB eW) (Nat.pow_le_pow_right (by omega) hee)
        ⟨Nat.le_trans hd hDD, Nat.le_trans hs (Nat.mul_le_mul hpow hSS)⟩,
        BFormWitOk.mono (Δ := Δ) (w := w) hB hBB hDD hee hSS hrest⟩

/-- Witness list for an all-`Σ^B_0` succedent `Δ.map .s0`. -/
def BFormWitList.ofS0 : (Δ : List SigmaB0Form) → BFormWitList (Δ.map .s0)
  | [] => ()
  | _ :: Δ => BFormWitList.ofS0 Δ

/-- `BFormWitOk` holds trivially for `BFormWitList.ofS0`. -/
theorem BFormWitOk_ofS0 {B D_W eW S : Nat} (ρ : Nat → Nat) (E : Nat → List BForm) :
    ∀ (Δ : List SigmaB0Form), BFormWitOk B D_W eW S ρ E (Δ.map .s0) (BFormWitList.ofS0 Δ)
  | [] => trivial
  | _ :: Δ => BFormWitOk_ofS0 ρ E Δ

/-- `bformTranslateS1List` on `BFormWitList.ofS0` reduces to `Δ.map (bformTranslate ρ E)`. -/
theorem bformTranslateS1List_ofS0 (ρ : Nat → Nat) (E : Nat → List BForm) :
    ∀ (Δ : List SigmaB0Form),
      bformTranslateS1List ρ E (Δ.map .s0) (BFormWitList.ofS0 Δ) = Δ.map (bformTranslate ρ E)
  | [] => rfl
  | _ :: Δ => by
      dsimp only [List.map, BFormWitList.ofS0, bformTranslateS1List]
      rw [bformTranslateS1List_ofS0 ρ E Δ]

/-- Dummy witness list filling every `.bExStr` slot with all-`.bot` bits of exact length. -/
def BFormWitList.dummy (ρ : Nat → Nat) (E : Nat → List BForm) : (Δ : List SigmaB1Form) → BFormWitList Δ
  | [] => ()
  | .s0 _ :: Δ => BFormWitList.dummy ρ E Δ
  | .bExStr _ t _ :: Δ =>
      (List.replicate (t.evalLen ρ (fun U => (E U).length)) .bot, BFormWitList.dummy ρ E Δ)

/-- `BFormWitOk` for `BFormWitList.dummy`. -/
theorem BFormWitOk_dummy {B D_W eW S : Nat} (hB : 1 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) (E : Nat → List BForm) :
    ∀ (Δ : List SigmaB1Form), BFormWitOk B D_W eW S ρ E Δ (BFormWitList.dummy ρ E Δ)
  | [] => trivial
  | .s0 _ :: Δ => BFormWitOk_dummy hB hS ρ E Δ
  | .bExStr _ t _ :: Δ => by
      refine ⟨List.length_replicate, fun f hf => ?_, BFormWitOk_dummy hB hS ρ E Δ⟩
      rw [List.mem_replicate] at hf
      rcases hf with ⟨_, rfl⟩
      have hpos : 1 ≤ B ^ eW * S := Nat.mul_pos (Nat.pow_pos hB) hS
      exact ⟨Nat.zero_le _, hpos⟩

/-- Split a witness tuple across list append `Δ₁ ++ Δ₂`. -/
def BFormWitList.split {Δ₂ : List SigmaB1Form} :
    (Δ₁ : List SigmaB1Form) → BFormWitList (Δ₁ ++ Δ₂) → BFormWitList Δ₁ × BFormWitList Δ₂
  | [], w => ((), w)
  | .s0 _ :: Δ₁, w => BFormWitList.split Δ₁ w
  | .bExStr _ _ _ :: Δ₁, (fs, w) =>
      let (w₁, w₂) := BFormWitList.split Δ₁ w
      ((fs, w₁), w₂)

/-- Join two witness tuples across list append `Δ₁ ++ Δ₂`. -/
def BFormWitList.append {Δ₂ : List SigmaB1Form} :
    (Δ₁ : List SigmaB1Form) → BFormWitList Δ₁ → BFormWitList Δ₂ → BFormWitList (Δ₁ ++ Δ₂)
  | [], _, w₂ => w₂
  | .s0 _ :: Δ₁, w₁, w₂ => BFormWitList.append Δ₁ w₁ w₂
  | .bExStr _ _ _ :: Δ₁, (fs, w₁), w₂ => (fs, BFormWitList.append Δ₁ w₁ w₂)

/-- `BFormWitOk` splits across `BFormWitList.split`. -/
theorem BFormWitOk_split {B D_W eW S : Nat} {ρ : Nat → Nat} {E : Nat → List BForm}
    {Δ₂ : List SigmaB1Form} :
    ∀ (Δ₁ : List SigmaB1Form) (w : BFormWitList (Δ₁ ++ Δ₂)),
      BFormWitOk B D_W eW S ρ E (Δ₁ ++ Δ₂) w →
      BFormWitOk B D_W eW S ρ E Δ₁ (BFormWitList.split Δ₁ w).1 ∧
      BFormWitOk B D_W eW S ρ E Δ₂ (BFormWitList.split Δ₁ w).2
  | [], _, hw => ⟨trivial, hw⟩
  | .s0 _ :: Δ₁, w, hw => BFormWitOk_split Δ₁ w hw
  | .bExStr _ _ _ :: Δ₁, (_, w), ⟨hl, hf, hr⟩ =>
      let ⟨h1, h2⟩ := BFormWitOk_split Δ₁ w hr
      ⟨⟨hl, hf, h1⟩, h2⟩

/-- `BFormWitOk` joins across `BFormWitList.append`. -/
theorem BFormWitOk_append {B D_W eW S : Nat} {ρ : Nat → Nat} {E : Nat → List BForm}
    {Δ₂ : List SigmaB1Form} :
    ∀ (Δ₁ : List SigmaB1Form) {w₁ : BFormWitList Δ₁} {w₂ : BFormWitList Δ₂},
      BFormWitOk B D_W eW S ρ E Δ₁ w₁ → BFormWitOk B D_W eW S ρ E Δ₂ w₂ →
      BFormWitOk B D_W eW S ρ E (Δ₁ ++ Δ₂) (BFormWitList.append Δ₁ w₁ w₂)
  | [], _, _, _, h2 => h2
  | .s0 _ :: Δ₁, _, _, h1, h2 => BFormWitOk_append Δ₁ h1 h2
  | .bExStr _ _ _ :: Δ₁, (_, _), _, ⟨hl, hf, h1⟩, h2 => ⟨hl, hf, BFormWitOk_append Δ₁ h1 h2⟩

/-- Translation commutes with `BFormWitList.append`. -/
theorem bformTranslateS1List_append (ρ : Nat → Nat) (E : Nat → List BForm)
    {Δ₂ : List SigmaB1Form} :
    ∀ (Δ₁ : List SigmaB1Form) (w₁ : BFormWitList Δ₁) (w₂ : BFormWitList Δ₂),
      bformTranslateS1List ρ E (Δ₁ ++ Δ₂) (BFormWitList.append Δ₁ w₁ w₂) =
        bformTranslateS1List ρ E Δ₁ w₁ ++ bformTranslateS1List ρ E Δ₂ w₂
  | [], _, _ => rfl
  | .s0 φ :: Δ₁, w₁, w₂ => by
      simp [bformTranslateS1List, BFormWitList.append, bformTranslateS1List_append ρ E Δ₁ w₁ w₂]
  | .bExStr _ _ _ :: Δ₁, (_, w₁), w₂ => by
      simp [bformTranslateS1List, BFormWitList.append, bformTranslateS1List_append ρ E Δ₁ w₁ w₂]

/-- Translation commutes with `BFormWitList.split`. -/
theorem bformTranslateS1List_split (ρ : Nat → Nat) (E : Nat → List BForm)
    {Δ₂ : List SigmaB1Form} :
    ∀ (Δ₁ : List SigmaB1Form) (w : BFormWitList (Δ₁ ++ Δ₂)),
      bformTranslateS1List ρ E (Δ₁ ++ Δ₂) w =
        bformTranslateS1List ρ E Δ₁ (BFormWitList.split Δ₁ w).1 ++
        bformTranslateS1List ρ E Δ₂ (BFormWitList.split Δ₁ w).2
  | [], _ => rfl
  | .s0 φ :: Δ₁, w => by
      simp [bformTranslateS1List, BFormWitList.split, bformTranslateS1List_split ρ E Δ₁ w]
  | .bExStr _ _ _ :: Δ₁, (_, w) => by
      simp [bformTranslateS1List, BFormWitList.split, bformTranslateS1List_split ρ E Δ₁ w]

/-- Swap the first two witness slots of `BFormWitList (δ₁ :: δ₂ :: Δ)`. -/
def BFormWitList.swapHead :
    (δ₁ δ₂ : SigmaB1Form) → (Δ : List SigmaB1Form) →
    BFormWitList (δ₁ :: δ₂ :: Δ) → BFormWitList (δ₂ :: δ₁ :: Δ)
  | .s0 _, .s0 _, _, w => w
  | .s0 _, .bExStr _ _ _, _, (fs, w) => (fs, w)
  | .bExStr _ _ _, .s0 _, _, (fs, w) => (fs, w)
  | .bExStr _ _ _, .bExStr _ _ _, _, (fs₁, fs₂, w) => (fs₂, fs₁, w)

/-- `BFormWitOk` is preserved by `BFormWitList.swapHead`. -/
theorem BFormWitOk_swapHead {B D_W eW S : Nat} {ρ : Nat → Nat} {E : Nat → List BForm}
    {δ₁ δ₂ : SigmaB1Form} {Δ : List SigmaB1Form} {w : BFormWitList (δ₁ :: δ₂ :: Δ)} :
    BFormWitOk B D_W eW S ρ E (δ₁ :: δ₂ :: Δ) w →
    BFormWitOk B D_W eW S ρ E (δ₂ :: δ₁ :: Δ) (BFormWitList.swapHead δ₁ δ₂ Δ w) := by
  cases δ₁ <;> cases δ₂ <;> intro hw
  · exact hw
  · exact hw
  · exact hw
  · exact ⟨hw.2.2.1, hw.2.2.2.1, hw.1, hw.2.1, hw.2.2.2.2⟩

/-- `bformTranslateS1List` swaps the first two elements under `BFormWitList.swapHead`. -/
theorem bformTranslateS1List_swapHead (ρ : Nat → Nat) (E : Nat → List BForm)
    {δ₁ δ₂ : SigmaB1Form} {Δ : List SigmaB1Form} (w : BFormWitList (δ₁ :: δ₂ :: Δ)) :
    bformTranslateS1List ρ E (δ₂ :: δ₁ :: Δ) (BFormWitList.swapHead δ₁ δ₂ Δ w) =
      match bformTranslateS1List ρ E (δ₁ :: δ₂ :: Δ) w with
      | a :: b :: rest => b :: a :: rest
      | l => l := by
  cases δ₁ <;> cases δ₂ <;> rfl

/-- Bitwise conditional witness combination `iteForm c a b` across two witness strings. -/
def bformIteList (c : BForm) (F₁ F₂ : List BForm) : List BForm :=
  (F₁.zip F₂).map fun p => iteForm c p.1 p.2

/-- Exact length of `bformIteList c F₁ F₂`. -/
@[simp] theorem bformIteList_length (c : BForm) (F₁ F₂ : List BForm) :
    (bformIteList c F₁ F₂).length = min F₁.length F₂.length := by
  dsimp only [bformIteList]; rw [List.length_map, List.length_zip]

/-- Lookup at `i < min F₁.length F₂.length` in `bformIteList c F₁ F₂`. -/
theorem bformIteList_getD (c : BForm) (F₁ F₂ : List BForm) (i : Nat)
    (hi₁ : i < F₁.length) (hi₂ : i < F₂.length) :
    (bformIteList c F₁ F₂).getD i .bot = iteForm c (F₁.getD i .bot) (F₂.getD i .bot) := by
  dsimp only [bformIteList]
  have hzip : i < (F₁.zip F₂).length := by rw [List.length_zip]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hzip,
    List.getElem_zip, Option.map_some, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]

/-- Pointwise `bformIteList` combination of two witness tuples `w₁, w₂` under selector `c`. -/
def BFormWitList.ite (c : BForm) :
    (Δ : List SigmaB1Form) → BFormWitList Δ → BFormWitList Δ → BFormWitList Δ
  | [], _, _ => ()
  | .s0 _ :: Δ, w₁, w₂ => BFormWitList.ite c Δ w₁ w₂
  | .bExStr _ _ _ :: Δ, (F₁, w₁), (F₂, w₂) => (bformIteList c F₁ F₂, BFormWitList.ite c Δ w₁ w₂)

/-- `BFormWitOk` bound for `BFormWitList.ite c Δ w₁ w₂`. -/
theorem BFormWitOk_ite {B D_W eW S dC eC : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {ρ : Nat → Nat} {E : Nat → List BForm} {c : BForm}
    (hcD : c.bDepth ≤ D_W + dC) (hcS : c.bSize ≤ B ^ eC * S)
    {Δ : List SigmaB1Form} {w₁ w₂ : BFormWitList Δ}
    (h1 : BFormWitOk B D_W eW S ρ E Δ w₁) (h2 : BFormWitOk B D_W eW S ρ E Δ w₂) :
    BFormWitOk B (D_W + dC + 3) (max eW eC + 3) S ρ E Δ (BFormWitList.ite c Δ w₁ w₂) := by
  induction Δ with
  | nil => trivial
  | cons δ Δ ih =>
      cases δ with
      | s0 _ => exact ih h1 h2
      | bExStr _ t _ =>
          rcases w₁ with ⟨F₁, w₁'⟩; rcases w₂ with ⟨F₂, w₂'⟩
          rcases h1 with ⟨hl1, hF1, hr1⟩; rcases h2 with ⟨hl2, hF2, hr2⟩
          refine ⟨by rw [bformIteList_length, hl1, hl2, Nat.min_self], ?_, ih hr1 hr2⟩
          intro f hf
          dsimp only [bformIteList] at hf
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hf
          have ⟨ha1, ha2⟩ := hF1 a (List.of_mem_zip hab).1
          have ⟨hb1, hb2⟩ := hF2 b (List.of_mem_zip hab).2
          have h1m : B ^ eW * S ≤ B ^ max eW eC * S :=
            Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
          have h2m : B ^ eC * S ≤ B ^ max eW eC * S :=
            Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
          have hpos : 1 ≤ B ^ max eW eC * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
          have h8 : 8 * (B ^ max eW eC * S) ≤ B ^ (max eW eC + 3) * S := by
            have h8B : 8 ≤ B ^ 3 := by
              calc 8 = 2 ^ 3 := rfl
                _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
            calc 8 * (B ^ max eW eC * S) ≤ B ^ 3 * (B ^ max eW eC * S) := Nat.mul_le_mul_right _ h8B
              _ = B ^ (max eW eC + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
          dsimp only [iteForm, BForm.bDepth, BForm.bSize]
          exact ⟨by omega, by omega⟩

/-- Maximum `bformLogCoeff` across all formulas in a `Σ^B_1` list `Δ`. -/
def bformS1ListLogCoeff : List SigmaB1Form → Nat
  | [] => 0
  | .s0 φ :: Δ => max φ.bformLogCoeff (bformS1ListLogCoeff Δ)
  | .bExStr _ t φ :: Δ =>
      max (max 1 t.polyExp * φ.bformLogCoeff + φ.bformLogCoeff) (bformS1ListLogCoeff Δ)

/-- Maximum `bformDepthConst` across all formulas in a `Σ^B_1` list `Δ`. -/
def bformS1ListDepthConst : List SigmaB1Form → Nat
  | [] => 0
  | .s0 φ :: Δ => max φ.bformDepthConst (bformS1ListDepthConst Δ)
  | .bExStr _ _ φ :: Δ => max φ.bformDepthConst (bformS1ListDepthConst Δ)

/-- Maximum `bformSizeExp` across all formulas in a `Σ^B_1` list `Δ`. -/
def bformS1ListSizeExp : List SigmaB1Form → Nat
  | [] => 0
  | .s0 φ :: Δ => max φ.bformSizeExp (bformS1ListSizeExp Δ)
  | .bExStr _ t φ :: Δ => max (max 1 t.polyExp * φ.bformSizeExp) (bformS1ListSizeExp Δ)

/-- Updating an unused string variable preserves `bformTranslateS1List`. -/
theorem bformTranslateS1List_updateStr_unused (Z : Nat) (F : List BForm)
    (ρ : Nat → Nat) (E : Nat → List BForm) :
    ∀ (Δ : List SigmaB1Form) (w : BFormWitList Δ),
      (∀ δ ∈ Δ, δ.hasStrVar Z = false) →
      bformTranslateS1List ρ (updateEnv E Z F) Δ w = bformTranslateS1List ρ E Δ w
  | [], _, _ => rfl
  | .s0 φ :: Δ, w, hΔ => by
      have hφ : φ.hasStrVar Z = false := hΔ (.s0 φ) List.mem_cons_self
      have hr : ∀ δ ∈ Δ, δ.hasStrVar Z = false := fun δ h => hΔ δ (List.mem_cons_of_mem _ h)
      dsimp only [bformTranslateS1List]
      rw [bformTranslate_updateStr_unused Z F E φ ρ hφ,
        bformTranslateS1List_updateStr_unused Z F ρ E Δ w hr]
  | .bExStr Y t φ :: Δ, (F₁, w), hΔ => by
      have hhead : SigmaB1Form.hasStrVar Z (.bExStr Y t φ) = false :=
        hΔ (.bExStr Y t φ) List.mem_cons_self
      dsimp only [SigmaB1Form.hasStrVar] at hhead
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hhead
      have hYZ : Y ≠ Z := hhead.1.1
      have hφZ : φ.hasStrVar Z = false := hhead.2
      have hr : ∀ δ ∈ Δ, δ.hasStrVar Z = false := fun δ h => hΔ δ (List.mem_cons_of_mem _ h)
      have hEeq : updateEnv (updateEnv E Z F) Y F₁ = updateEnv (updateEnv E Y F₁) Z F := by
        funext U
        by_cases hUY : U = Y
        · subst hUY; simp [updateEnv, hYZ]
        · by_cases hUZ : U = Z
          · subst hUZ; simp [updateEnv, Ne.symm hYZ]
          · simp [updateEnv, hUY, hUZ]
      dsimp only [bformTranslateS1List]
      rw [hEeq, bformTranslate_updateStr_unused Z F (updateEnv E Y F₁) φ ρ hφZ,
        bformTranslateS1List_updateStr_unused Z F ρ E Δ w hr]

/-- Updating an unused string variable `Z` preserves `BFormWitOk`. -/
theorem BFormWitOk_updateStr_unused {B D_W eW S : Nat} (Z : Nat) (F : List BForm)
    (ρ : Nat → Nat) (E : Nat → List BForm) :
    ∀ (Δ : List SigmaB1Form) (w : BFormWitList Δ),
      (∀ δ ∈ Δ, δ.hasStrVar Z = false) →
      BFormWitOk B D_W eW S ρ (updateEnv E Z F) Δ w → BFormWitOk B D_W eW S ρ E Δ w
  | [], _, _, _ => trivial
  | .s0 _ :: Δ, w, hΔ, hw =>
      BFormWitOk_updateStr_unused Z F ρ E Δ w (fun δ h => hΔ δ (List.mem_cons_of_mem _ h)) hw
  | .bExStr Y t φ :: Δ, (F₁, w), hΔ, ⟨hlen, hF, hr⟩ => by
      have hhead : SigmaB1Form.hasStrVar Z (.bExStr Y t φ) = false :=
        hΔ (.bExStr Y t φ) List.mem_cons_self
      dsimp only [SigmaB1Form.hasStrVar] at hhead
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hhead
      have hLfun : (fun U => (updateEnv E Z F U).length) =
          updateEnv (fun U => (E U).length) Z F.length := by
        funext U; by_cases hU : U = Z <;> simp [updateEnv, hU]
      rw [hLfun, evalLen_updateStr_unused Z F.length ρ _ t hhead.1.2] at hlen
      exact ⟨hlen, hF, BFormWitOk_updateStr_unused Z F ρ E Δ w
        (fun δ h => hΔ δ (List.mem_cons_of_mem _ h)) hr⟩

/-- Collapse iterated base `B ^ eT` inside `BFormWitOk`. -/
theorem BFormWitOk_pow_base {B eT D_W eW₂ eW₁ S : Nat}
    {ρ : Nat → Nat} {E : Nat → List BForm} :
    ∀ {Δ : List SigmaB1Form} {w : BFormWitList Δ},
      BFormWitOk (B ^ eT) D_W eW₂ (B ^ eW₁ * S) ρ E Δ w →
      BFormWitOk B D_W (eT * eW₂ + eW₁) S ρ E Δ w
  | [], _, _ => trivial
  | .s0 _ :: Δ, w, hw => BFormWitOk_pow_base (Δ := Δ) (w := w) hw
  | .bExStr _ _ _ :: Δ, (_, w), ⟨hl, hF, hr⟩ => by
      refine ⟨hl, fun f hf => ?_, BFormWitOk_pow_base (Δ := Δ) (w := w) hr⟩
      have ⟨hd, hs⟩ := hF f hf
      have heq : (B ^ eT) ^ eW₂ * (B ^ eW₁ * S) = B ^ (eT * eW₂ + eW₁) * S := by
        rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
      exact ⟨hd, by rwa [heq] at hs⟩

/-- Depth bound for `bformTranslateS1List ρ E Δ w`. -/
theorem bMaxDepth_bformTranslateS1List_le {B D D_W eW S : Nat} (hB : 2 ≤ B)
    (ρ : Nat → Nat) (E : Nat → List BForm) (hρ : ∀ x, ρ x ≤ B)
    (hE : BFormEnvBounded B D S E) (hDD : D ≤ D_W) :
    ∀ {Δ : List SigmaB1Form} {w : BFormWitList Δ},
      BFormWitOk B D_W eW S ρ E Δ w →
      bMaxDepth (bformTranslateS1List ρ E Δ w) ≤
        D_W + bformS1ListLogCoeff Δ * (Nat.log2 B + 1) + bformS1ListDepthConst Δ
  | [], _, _ => Nat.zero_le _
  | .s0 φ :: Δ, w, hw => by
      have h1 := bDepth_bformTranslate_le φ B D S hB ρ E hρ hE
      have h2 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD (Δ := Δ) (w := w) hw
      dsimp only [bformTranslateS1List, bMaxDepth, bformS1ListLogCoeff, bformS1ListDepthConst]
      have hmul := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left φ.bformLogCoeff (bformS1ListLogCoeff Δ))
      have hmul2 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right φ.bformLogCoeff (bformS1ListLogCoeff Δ))
      have ha : (bformTranslate ρ E φ).bDepth ≤
          D_W + max φ.bformLogCoeff (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) +
            max φ.bformDepthConst (bformS1ListDepthConst Δ) := by
        clear h2 hmul2; omega
      have hb : bMaxDepth (bformTranslateS1List ρ E Δ w) ≤
          D_W + max φ.bformLogCoeff (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) +
            max φ.bformDepthConst (bformS1ListDepthConst Δ) := by
        clear h1 hmul; omega
      exact Nat.max_le.mpr ⟨ha, hb⟩
  | .bExStr Y t φ :: Δ, (fs, w), ⟨hlen, hfs, hw⟩ => by
      let eT := max 1 t.polyExp
      let B₁ := B ^ eT
      have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
      have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
      have hfsL : fs.length ≤ B₁ := by
        rw [hlen]
        exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
          (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
      have hEb : BFormEnvBounded B₁ D_W (max S (B ^ eW * S)) (updateEnv E Y fs) :=
        bformEnvBounded_update (hE.mono hB1_ge hDD (Nat.le_max_left _ _)) Y fs hfsL
          (fun f hf => ⟨(hfs f hf).1, Nat.le_trans (hfs f hf).2 (Nat.le_max_right _ _)⟩)
      have h1 := bDepth_bformTranslate_le φ B₁ D_W (max S (B ^ eW * S)) hB1 ρ (updateEnv E Y fs)
        (fun x => Nat.le_trans (hρ x) hB1_ge) hEb
      have hlog : φ.bformLogCoeff * (Nat.log2 B₁ + 1) ≤
          (eT * φ.bformLogCoeff + φ.bformLogCoeff) * (Nat.log2 B + 1) := by
        have hl : Nat.log2 B₁ + 1 ≤ (eT + 1) * (Nat.log2 B + 1) := by
          have hl0 := nat_log2_pow_le B eT
          rw [Nat.add_mul, Nat.one_mul]
          change Nat.log2 (B ^ eT) + 1 ≤ eT * (Nat.log2 B + 1) + (Nat.log2 B + 1)
          omega
        have hmul := Nat.mul_le_mul_left φ.bformLogCoeff hl
        calc φ.bformLogCoeff * (Nat.log2 B₁ + 1)
            ≤ φ.bformLogCoeff * ((eT + 1) * (Nat.log2 B + 1)) := hmul
          _ = (φ.bformLogCoeff * (eT + 1)) * (Nat.log2 B + 1) := (Nat.mul_assoc _ _ _).symm
          _ = (eT * φ.bformLogCoeff + φ.bformLogCoeff) * (Nat.log2 B + 1) := by
              rw [Nat.mul_comm φ.bformLogCoeff (eT + 1), Nat.add_mul, Nat.one_mul]
      have h2 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD (Δ := Δ) (w := w) hw
      dsimp only [bformTranslateS1List, bMaxDepth, bformS1ListLogCoeff, bformS1ListDepthConst]
      have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1)
        (Nat.le_max_left (eT * φ.bformLogCoeff + φ.bformLogCoeff) (bformS1ListLogCoeff Δ))
      have hm2 := Nat.mul_le_mul_right (Nat.log2 B + 1)
        (Nat.le_max_right (eT * φ.bformLogCoeff + φ.bformLogCoeff) (bformS1ListLogCoeff Δ))
      dsimp only [eT] at hlog hm1 hm2
      have ha : (bformTranslate ρ (updateEnv E Y fs) φ).bDepth ≤
          D_W + max (max 1 t.polyExp * φ.bformLogCoeff + φ.bformLogCoeff)
            (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) +
            max φ.bformDepthConst (bformS1ListDepthConst Δ) := by
        clear h2 hm2; omega
      have hb : bMaxDepth (bformTranslateS1List ρ E Δ w) ≤
          D_W + max (max 1 t.polyExp * φ.bformLogCoeff + φ.bformLogCoeff)
            (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) +
            max φ.bformDepthConst (bformS1ListDepthConst Δ) := by
        clear h1 hlog hm1; omega
      exact Nat.max_le.mpr ⟨ha, hb⟩

/-- Size bound for `bformTranslateS1List ρ E Δ w`. -/
theorem bSumSize_bformTranslateS1List_le {B D D_W eW S : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    (ρ : Nat → Nat) (E : Nat → List BForm) (hρ : ∀ x, ρ x ≤ B)
    (hE : BFormEnvBounded B D S E) :
    ∀ {Δ : List SigmaB1Form} {w : BFormWitList Δ},
      BFormWitOk B D_W eW S ρ E Δ w →
      bSumSize (bformTranslateS1List ρ E Δ w) ≤ Δ.length * (B ^ (bformS1ListSizeExp Δ + eW) * S)
  | [], _, _ => by simp [bformTranslateS1List, bSumSize]
  | .s0 φ :: Δ, w, hw => by
      have h1 := bSize_bformTranslate_le φ B D S hB hS ρ E hρ hE
      have h1' : (bformTranslate ρ E φ).bSize ≤ B ^ (bformS1ListSizeExp (.s0 φ :: Δ) + eW) * S :=
        Nat.le_trans h1 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (by dsimp only [bformS1ListSizeExp]; omega)))
      have h2 := bSumSize_bformTranslateS1List_le hB hS ρ E hρ hE (Δ := Δ) (w := w) hw
      have h2' : bSumSize (bformTranslateS1List ρ E Δ w) ≤
          Δ.length * (B ^ (bformS1ListSizeExp (.s0 φ :: Δ) + eW) * S) :=
        Nat.le_trans h2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (by dsimp only [bformS1ListSizeExp]; omega))))
      dsimp only [bformTranslateS1List, bSumSize, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (Δ.length * _)]
      exact Nat.add_le_add h1' h2'
  | .bExStr Y t φ :: Δ, (fs, w), ⟨hlen, hfs, hw⟩ => by
      let eT := max 1 t.polyExp
      let B₁ := B ^ eT
      have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
      have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
      have hS1 : 1 ≤ B ^ eW * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have hfsL : fs.length ≤ B₁ := by
        rw [hlen]
        exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
          (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
      have h1 := bSize_bformTranslate_le φ B₁ (max D D_W) (B ^ eW * S) hB1 hS1 ρ (updateEnv E Y fs)
        (fun x => Nat.le_trans (hρ x) hB1_ge)
        (bformEnvBounded_update (hE.mono hB1_ge (Nat.le_max_left _ _)
          (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) Y fs hfsL
          (fun f hf => ⟨Nat.le_trans (hfs f hf).1 (Nat.le_max_right _ _), (hfs f hf).2⟩))
      have hpow1 : B₁ ^ φ.bformSizeExp * (B ^ eW * S) = B ^ (eT * φ.bformSizeExp + eW) * S := by
        dsimp only [B₁]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
      rw [hpow1] at h1
      have h1' : (bformTranslate ρ (updateEnv E Y fs) φ).bSize ≤
          B ^ (bformS1ListSizeExp (.bExStr Y t φ :: Δ) + eW) * S :=
        Nat.le_trans h1 (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (by dsimp only [bformS1ListSizeExp, eT]; omega)))
      have h2 := bSumSize_bformTranslateS1List_le hB hS ρ E hρ hE (Δ := Δ) (w := w) hw
      have h2' : bSumSize (bformTranslateS1List ρ E Δ w) ≤
          Δ.length * (B ^ (bformS1ListSizeExp (.bExStr Y t φ :: Δ) + eW) * S) :=
        Nat.le_trans h2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
          (by dsimp only [bformS1ListSizeExp]; omega))))
      dsimp only [bformTranslateS1List, bSumSize, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (Δ.length * _)]
      exact Nat.add_le_add h1' h2'

/-- Unified depth and size bounds for `bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w)`. -/
theorem bformS1_seq_bounds {B D D_W eW S : Nat} (hB : 2 ≤ B) (hS : 1 ≤ S)
    {ρ : Nat → Nat} {E : Nat → List BForm} (hρ : ∀ x, ρ x ≤ B) (hE : BFormEnvBounded B D S E)
    (hDD : D ≤ D_W) {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} {w : BFormWitList Δ}
    (hw : BFormWitOk B D_W eW S ρ E Δ w)
    {d eBase : Nat}
    (hcD : D_W + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) +
      max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) + Nat.log2 (max Γ.length Δ.length + 1) + 4 ≤ d)
    (heΓ : bformListSizeExp Γ ≤ eBase) (heΔ : bformS1ListSizeExp Δ + eW ≤ eBase) :
    bMaxDepth (Γ.map (bformTranslate ρ E)) ≤ d ∧
    bMaxDepth (bformTranslateS1List ρ E Δ w) ≤ d ∧
    (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w)).bDepth ≤ d ∧
    bSumSize (Γ.map (bformTranslate ρ E)) ≤ Γ.length * (B ^ eBase * S) ∧
    bSumSize (bformTranslateS1List ρ E Δ w) ≤ Δ.length * (B ^ eBase * S) ∧
    (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w)).bSize ≤
      3 * (Γ.length + Δ.length + 2) * (B ^ eBase * S) := by
  have hDG := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ
  have hDD_l := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hw
  have hlogG : bformListLogCoeff Γ * (Nat.log2 B + 1) ≤
      max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have hlogD : bformS1ListLogCoeff Δ * (Nat.log2 B + 1) ≤
      max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have hD1 : bMaxDepth (Γ.map (bformTranslate ρ E)) ≤ d := by omega
  have hD2 : bMaxDepth (bformTranslateS1List ρ E Δ w) ≤ d := by omega
  have hDb1 := bDepth_bBigAnd_le (Γ.map (bformTranslate ρ E)) (bMaxDepth (Γ.map (bformTranslate ρ E)))
    (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hDb2 := bDepth_balOr_le (bformTranslateS1List ρ E Δ w) (bMaxDepth (bformTranslateS1List ρ E Δ w))
    (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hlenG : (Γ.map (bformTranslate ρ E)).length = Γ.length := List.length_map _
  have hlenD : (bformTranslateS1List ρ E Δ w).length = Δ.length := bformTranslateS1List_length ρ E Δ w
  have hlG_le : Nat.log2 (Γ.map (bformTranslate ρ E)).length ≤ Nat.log2 (max Γ.length Δ.length + 1) := by
    rw [hlenG]; exact nat_log2_mono (by omega)
  have hlD_le : Nat.log2 (bformTranslateS1List ρ E Δ w).length ≤ Nat.log2 (max Γ.length Δ.length + 1) := by
    rw [hlenD]; exact nat_log2_mono (by omega)
  have hDseq : (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w)).bDepth ≤ d := by
    dsimp only [bSeqForm, BForm.bDepth]; omega
  have hSG := bSumSize_map_le_bound hB hS hE ρ hρ Γ heΓ (Nat.le_refl Γ.length)
  have hSD0 := bSumSize_bformTranslateS1List_le hB hS ρ E hρ hE hw
  have hSD : bSumSize (bformTranslateS1List ρ E Δ w) ≤ Δ.length * (B ^ eBase * S) :=
    Nat.le_trans hSD0 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heΔ)))
  have hSb1 := bSize_bBigAnd_le (Γ.map (bformTranslate ρ E))
  have hSb2 := bSize_balOr_le (bformTranslateS1List ρ E Δ w)
  have hpos : 1 ≤ B ^ eBase * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hSseq : (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w)).bSize ≤
      3 * (Γ.length + Δ.length + 2) * (B ^ eBase * S) := by
    dsimp only [bSeqForm, BForm.bSize]
    have ha : bSumSize (Γ.map (bformTranslate ρ E)) + bSumSize (bformTranslateS1List ρ E Δ w) ≤
        (Γ.length + Δ.length) * (B ^ eBase * S) := by
      rw [Nat.add_mul]; exact Nat.add_le_add hSG hSD
    have hconst : 3 * ((Γ.length + Δ.length) * (B ^ eBase * S)) + 5 ≤
        3 * (Γ.length + Δ.length + 2) * (B ^ eBase * S) := by
      have h5 : 5 ≤ 6 * (B ^ eBase * S) := by omega
      have hmul : 3 * ((Γ.length + Δ.length) * (B ^ eBase * S)) + 6 * (B ^ eBase * S) =
          3 * (Γ.length + Δ.length + 2) * (B ^ eBase * S) := by
        calc 3 * ((Γ.length + Δ.length) * (B ^ eBase * S)) + 6 * (B ^ eBase * S)
            = (3 * (Γ.length + Δ.length) + 3 * 2) * (B ^ eBase * S) := by
                rw [← Nat.mul_assoc 3 (Γ.length + Δ.length), ← Nat.add_mul]
          _ = 3 * (Γ.length + Δ.length + 2) * (B ^ eBase * S) := by
                rw [← Nat.mul_add 3 (Γ.length + Δ.length) 2, Nat.mul_assoc 3]
      exact Nat.le_trans (Nat.add_le_add_left h5 _) (le_of_eq hmul)
    have hcomb : 2 * bSumSize (Γ.map (bformTranslate ρ E)) + 1 +
        (2 * bSumSize (bformTranslateS1List ρ E Δ w) + 1) + 1 ≤
        3 * ((Γ.length + Δ.length) * (B ^ eBase * S)) + 5 := by
      have hm := Nat.mul_le_mul_left 2 ha
      rw [Nat.mul_add] at hm
      omega
    have hstep : (bBigAnd (List.map (bformTranslate ρ E) Γ)).bSize +
        (balOr (bformTranslateS1List ρ E Δ w)).bSize + 1 ≤
        2 * bSumSize (Γ.map (bformTranslate ρ E)) + 1 +
          (2 * bSumSize (bformTranslateS1List ρ E Δ w) + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add hSb1 hSb2) 1
    exact Nat.le_trans hstep (Nat.le_trans hcomb hconst)
  exact ⟨hD1, hD2, hDseq, hSG, hSD, hSseq⟩

/-- Symmetry under an implication guard `H → (A ↔ B)` ⇒ `H → (B ↔ A)`. -/
theorem dag_iff_symm_under {d s : Nat} {H A B : BForm}
    (h : DAGDerives d s (.imp H (A.iff B)))
    (hd : max H.bDepth (max A.bDepth B.bDepth) + 60 ≤ d) :
    DAGDerives d (s + (cDAGRule + 20) * (H.bSize + A.bSize + B.bSize) + 20) (.imp H (B.iff A)) := by
  let s0 : BSchema := .imp (.imp (.atom 0) (.iff (.atom 1) (.atom 2)))
    (.imp (.atom 0) (.iff (.atom 2) (.atom 1)))
  have hbD : ∀ φ ∈ [H, A, B], φ.bDepth ≤ max H.bDepth (max A.bDepth B.bDepth) := fun φ hφ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> omega
  have hbS : ∀ φ ∈ [H, A, B], φ.bSize ≤ H.bSize + A.bSize + B.bSize := fun φ hφ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl <;> omega
  have hS : 1 ≤ H.bSize + A.bSize + B.bSize := by have := H.bSize_pos; omega
  have ht := dag_rule4 s0 rfl (by decide) (by decide) (by decide) [H, A, B] _ _ d hS hbD hbS hd
  change DAGDerives d _ (.imp (.imp H (A.iff B)) (.imp H (B.iff A))) at ht
  refine (ht.mp h).mono (Nat.le_refl d) ?_
  simp only [BForm.iff, BForm.bSize, Nat.add_mul]; omega

/-- Branch-parameterized congruence (`isTrue = true` under `c` targeting `F₁`;
`isTrue = false` under `.neg c` targeting `F₂`) for `φ` under `updateEnv E Y (bformIteList c F₁ F₂)`. -/
theorem bform_ite_branch_congr (Y : Nat) (t : NumTerm) (φ : SigmaB0Form) :
    ∃ (cD dC eC : Nat), ∀ (isTrue : Bool) (B D D_W eW dCe eCe S d : Nat),
      2 ≤ B → 1 ≤ S → D ≤ D_W →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm) (c : BForm) (F₁ F₂ : List BForm),
        (∀ x, ρ x ≤ B) → BFormEnvBounded B D S E →
        c.bDepth ≤ D_W + dCe → c.bSize ≤ B ^ eCe * S →
        F₁.length = t.evalLen ρ (fun U => (E U).length) →
        F₂.length = t.evalLen ρ (fun U => (E U).length) →
        (∀ f ∈ F₁, f.bDepth ≤ D_W ∧ f.bSize ≤ B ^ eW * S) →
        (∀ f ∈ F₂, f.bDepth ≤ D_W ∧ f.bSize ≤ B ^ eW * S) →
        D_W + dCe + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ (max 1 t.polyExp * eC + max eW eCe + cDAGRulePow + 5) * S)
          (.imp (if isTrue then c else .neg c)
            ((bformTranslate ρ (updateEnv E Y (bformIteList c F₁ F₂)) φ).iff
             (bformTranslate ρ (updateEnv E Y (if isTrue then F₁ else F₂)) φ))) := by
  obtain ⟨cDc, dCc, eCc, hCong⟩ := bform_env_congr_under φ
  let eT := max 1 t.polyExp
  refine ⟨(eT + 1) * cDc, dCc + 64, eCc, fun isTrue B D D_W eW dCe eCe S d
      hB hS hDD ρ E c F₁ F₂ hρ hE hcD hcS hl1 hl2 hF1 hF2 hd => ?_⟩
  let F_ite := bformIteList c F₁ F₂
  let F_tgt := if isTrue then F₁ else F₂
  let H := if isTrue then c else .neg c
  let B₁ := B ^ eT
  have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
  have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
  let D_ite := D_W + dCe + 3
  let S_ite := B ^ (max eW eCe + 3) * S
  have hSite_pos : 1 ≤ S_ite := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hF1L : F₁.length ≤ B₁ := by
    rw [hl1]; exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
      (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
  have hF2L : F₂.length ≤ B₁ := by rw [hl2, ← hl1]; exact hF1L
  have hFiteL : F_ite.length = F_tgt.length := by
    dsimp only [F_ite, F_tgt]; rw [bformIteList_length, hl1, hl2, Nat.min_self]
    cases isTrue <;> simp [hl1, hl2]
  have hFite_len : F_ite.length ≤ B₁ := by
    rw [hFiteL]; dsimp only [F_tgt]; split <;> assumption
  have hFtgt_len : F_tgt.length ≤ B₁ := by
    dsimp only [F_tgt]; split <;> assumption
  have hS_le_Site : S ≤ S_ite := Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))
  have hWe_le_Site : B ^ eW * S ≤ S_ite :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
  have hCe_le_Site : B ^ eCe * S ≤ S_ite :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
  have h8 : 8 ≤ B ^ 3 := by
    calc 8 = 2 ^ 3 := rfl
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have hE_base : BFormEnvBounded B₁ D_ite S_ite E :=
    hE.mono hB1_ge (by dsimp only [D_ite]; omega) hS_le_Site
  have hFite_mem : ∀ f ∈ F_ite, f.bDepth ≤ D_ite ∧ f.bSize ≤ S_ite := by
    intro f hf
    dsimp only [F_ite, bformIteList] at hf
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hf
    have ⟨ha1, ha2⟩ := hF1 a (List.of_mem_zip hab).1
    have ⟨hb1, hb2⟩ := hF2 b (List.of_mem_zip hab).2
    have h1m : B ^ eW * S ≤ B ^ max eW eCe * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
    have h2m : B ^ eCe * S ≤ B ^ max eW eCe * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    have h8m : 8 * (B ^ max eW eCe * S) ≤ S_ite := by
      calc 8 * (B ^ max eW eCe * S) ≤ B ^ 3 * (B ^ max eW eCe * S) := Nat.mul_le_mul_right _ h8
        _ = S_ite := by dsimp only [S_ite]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    have hpos : 1 ≤ B ^ max eW eCe * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    dsimp only [iteForm, BForm.bDepth, BForm.bSize, D_ite]
    exact ⟨by omega, by omega⟩
  have hFtgt_mem : ∀ f ∈ F_tgt, f.bDepth ≤ D_ite ∧ f.bSize ≤ S_ite := by
    intro f hf
    dsimp only [F_tgt] at hf
    cases isTrue
    · simp only [↓reduceIte, Bool.false_eq_true] at hf
      exact ⟨Nat.le_trans (hF2 f hf).1 (by dsimp only [D_ite]; omega),
        Nat.le_trans (hF2 f hf).2 hWe_le_Site⟩
    · simp only [↓reduceIte] at hf
      exact ⟨Nat.le_trans (hF1 f hf).1 (by dsimp only [D_ite]; omega),
        Nat.le_trans (hF1 f hf).2 hWe_le_Site⟩
  have hE1 : BFormEnvBounded B₁ D_ite S_ite (updateEnv E Y F_ite) :=
    bformEnvBounded_update hE_base Y F_ite hFite_len hFite_mem
  have hE2 : BFormEnvBounded B₁ D_ite S_ite (updateEnv E Y F_tgt) :=
    bformEnvBounded_update hE_base Y F_tgt hFtgt_len hFtgt_mem
  have hlenU : ∀ U, (updateEnv E Y F_ite U).length = (updateEnv E Y F_tgt U).length := fun U => by
    by_cases hU : U = Y
    · subst hU; simp [updateEnv, hFiteL]
    · simp [updateEnv, hU]
  let D_H := D_W + dCe + 1
  let S_H := S_ite
  have hHD : H.bDepth ≤ D_H := by
    dsimp only [H]; cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bDepth, D_H] <;> omega
  have hHS : H.bSize ≤ S_H := by
    have : H.bSize ≤ B ^ eCe * S + 1 := by
      dsimp only [H]; cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bSize] <;> omega
    have hpos : 1 ≤ B ^ max eW eCe * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hm := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (n := B) (by omega) (Nat.le_max_right eW eCe))
    have h8m : 2 * (B ^ max eW eCe * S) ≤ S_ite := by
      calc 2 * (B ^ max eW eCe * S) ≤ B ^ 3 * (B ^ max eW eCe * S) :=
            Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2 ≤ 8) h8)
        _ = S_ite := by dsimp only [S_ite]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    dsimp only [S_H]; exact Nat.le_trans (by omega) h8m
  let sBit := cDAGRule * (4 * (B ^ max eW eCe * S))
  have hsBit_pos : 1 ≤ sBit := Nat.mul_pos (by have := cDAGRule_ge_2000; omega)
    (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by omega)) hS))
  have hlogB1 : Nat.log2 B₁ + 1 ≤ (eT + 1) * (Nat.log2 B + 1) := by
    have := nat_log2_pow_le B eT; dsimp only [B₁]; rw [Nat.add_mul eT 1, Nat.one_mul]; omega
  have hd_congr : max D_H D_ite + cDc * (Nat.log2 B₁ + 1) + dCc ≤ d := by
    have hm := Nat.mul_le_mul_left cDc hlogB1
    rw [← Nat.mul_assoc, Nat.mul_comm cDc (eT + 1)] at hm
    dsimp only [D_H, D_ite] at *; omega
  have hbits : ∀ U i, i < (updateEnv E Y F_ite U).length →
      DAGDerives d sBit (.imp H (((updateEnv E Y F_ite U).getD i .bot).iff
        ((updateEnv E Y F_tgt U).getD i .bot))) := by
    intro U i hi
    by_cases hUY : U = Y
    · subst hUY
      rw [updateEnv_same] at hi ⊢
      have hl_eq : F_ite.length = F₁.length := by
        dsimp only [F_ite]; rw [bformIteList_length, hl1, hl2, Nat.min_self]
      have hi1 : i < F₁.length := hl_eq ▸ hi
      have hi2 : i < F₂.length := by rw [hl2, ← hl1]; exact hi1
      let a := F₁.getD i .bot
      let b := F₂.getD i .bot
      have ha_mem : a ∈ F₁ := by
        dsimp only [a]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
        exact List.getElem_mem hi1
      have hb_mem : b ∈ F₂ := by
        dsimp only [b]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
        exact List.getElem_mem hi2
      have ⟨haD, haS⟩ := hF1 a ha_mem
      have ⟨hbD, hbS⟩ := hF2 b hb_mem
      have hite_at : F_ite.getD i .bot = iteForm c a b := bformIteList_getD c F₁ F₂ i hi1 hi2
      rw [hite_at]
      have hd_ite : max c.bDepth (max a.bDepth b.bDepth) + 60 ≤ d := by omega
      have hsz_ite : cDAGRule * (c.bSize + a.bSize + b.bSize) ≤ sBit := by
        apply Nat.mul_le_mul_left cDAGRule
        have h1m : B ^ eW * S ≤ B ^ max eW eCe * S :=
          Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
        have h2m : B ^ eCe * S ≤ B ^ max eW eCe * S :=
          Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
        omega
      dsimp only [H, F_tgt]
      cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true, updateEnv_same]
      · exact (dag_ite_false c a b hd_ite).mono (Nat.le_refl d) hsz_ite
      · exact (dag_ite_true c a b hd_ite).mono (Nat.le_refl d) hsz_ite
    · rw [updateEnv_ne _ _ hUY, updateEnv_ne _ _ hUY]
      let g := (E U).getD i .bot
      have hg_mem : g ∈ E U := by
        rw [updateEnv_ne _ _ hUY] at hi
        dsimp only [g]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      have ⟨hgD, hgS⟩ := hE.2 U g hg_mem
      have hr := dag_weaken H (dag_iff_refl (d := d) g (by omega))
        (by simp only [BForm.iff, BForm.bDepth]; omega)
      refine hr.mono (Nat.le_refl d) ?_
      have hpos : 1 ≤ B ^ max eW eCe * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have h2m : B ^ eCe * S ≤ B ^ max eW eCe * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hgS_m : g.bSize ≤ B ^ max eW eCe * S :=
        Nat.le_trans hgS (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))
      have hcDAG : 2000 ≤ cDAGRule := cDAGRule_ge_2000
      dsimp only [sBit]
      have hsum : 70 * g.bSize + 60 + 4 * (H.bSize + (g.iff g).bSize) + 4 ≤
          2000 * (4 * (B ^ max eW eCe * S)) := by
        have hH_le : H.bSize ≤ B ^ max eW eCe * S + 1 := by
          dsimp only [H]
          cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bSize] <;> omega
        simp only [BForm.iff, BForm.bSize]
        omega
      exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hcDAG)
  have hder := hCong B₁ D_ite S_ite D_H S_H sBit d hB1 hSite_pos hSite_pos hsBit_pos
    H ρ (updateEnv E Y F_ite) (updateEnv E Y F_tgt) hHD hHS
    (fun x => Nat.le_trans (hρ x) hB1_ge) hE1 hE2 hlenU hbits hd_congr
  refine hder.mono (Nat.le_refl d) ?_
  have h1 : sBit + S_ite + S_H ≤ 60000 * (cDAGRule + 2000) * (B ^ (max eW eCe + 3) * S) := by
    have hc : sBit ≤ 4 * cDAGRule * (B ^ (max eW eCe + 3) * S) := by
      have hpos : 1 ≤ B ^ max eW eCe * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have hm : B ^ max eW eCe * S ≤ B ^ (max eW eCe + 3) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
      dsimp only [sBit]
      calc cDAGRule * (4 * (B ^ max eW eCe * S))
          = (4 * cDAGRule) * (B ^ max eW eCe * S) := by ac_rfl
        _ ≤ (4 * cDAGRule) * (B ^ (max eW eCe + 3) * S) := Nat.mul_le_mul_left _ hm
    dsimp only [S_H, S_ite] at hc ⊢
    have hpos3 : 1 ≤ B ^ (max eW eCe + 3) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have h4 : 4 * cDAGRule + 2 ≤ 60000 * (cDAGRule + 2000) := by omega
    calc sBit + B ^ (max eW eCe + 3) * S + B ^ (max eW eCe + 3) * S
        ≤ 4 * cDAGRule * (B ^ (max eW eCe + 3) * S) + 2 * (B ^ (max eW eCe + 3) * S) := by omega
      _ = (4 * cDAGRule + 2) * (B ^ (max eW eCe + 3) * S) := by
          rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ 60000 * (cDAGRule + 2000) * (B ^ (max eW eCe + 3) * S) := Nat.mul_le_mul_right _ h4
  have h2 := Nat.mul_le_mul_left (B₁ ^ eCc) h1
  have hC : 60000 * (cDAGRule + 2000) ≤ B ^ cDAGRulePow := cDAGRule_le_pow hB
  have hfin : B₁ ^ eCc * (60000 * (cDAGRule + 2000) * (B ^ (max eW eCe + 3) * S)) ≤
      B ^ (eT * eCc + max eW eCe + cDAGRulePow + 5) * S := by
    calc B₁ ^ eCc * (60000 * (cDAGRule + 2000) * (B ^ (max eW eCe + 3) * S))
        ≤ B₁ ^ eCc * (B ^ cDAGRulePow * (B ^ (max eW eCe + 3) * S)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC)
      _ = B ^ (eT * eCc + max eW eCe + cDAGRulePow + 3) * S := by
          dsimp only [B₁]; rw [← Nat.pow_mul]
          have hEadd : B ^ (eT * eCc) * (B ^ cDAGRulePow * (B ^ (max eW eCe + 3) * S)) =
              B ^ (eT * eCc + max eW eCe + cDAGRulePow + 3) * S := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
            congr 1; congr 1; omega
          exact hEadd
      _ ≤ B ^ (eT * eCc + max eW eCe + cDAGRulePow + 5) * S :=
          Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
            (Nat.add_le_add_left (by decide : 3 ≤ 5) _))
  exact Nat.le_trans h2 hfin

private theorem succ_le_two_pow_succ : ∀ k : Nat, k + 1 ≤ 2 ^ (k + 1)
  | 0 => by decide
  | n + 1 => by
      have ih := succ_le_two_pow_succ n
      calc n + 1 + 1 ≤ (n + 1) + (n + 1) := Nat.add_le_add_left (Nat.succ_pos n) (n + 1)
        _ ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := Nat.add_le_add ih ih
        _ = 2 ^ (n + 1) * 2 := (Nat.mul_two _).symm
        _ = 2 ^ (n + 1 + 1) := (Nat.pow_succ 2 (n + 1)).symm

private theorem exp_reassoc_arith (a b c d e : Nat) :
    13 + (b + (a + c + d + e)) = a + b + 13 + c + d + e := by omega

private theorem exp_slack_arith (a b c d : Nat) :
    a + b + 13 + c + d + 6 ≤ a + b + 10 + c + d + 12 := by omega

private theorem exp_add33_arith (a b c : Nat) : a + (b + 3) + (c + 3) = a + b + c + 6 := by omega

private theorem exp_add3_le6_arith (a b c : Nat) : a + (b + 3) + c ≤ a + b + c + 6 := by omega

/-- Pure-`Nat` size arithmetic for `bform_s1_ite_congr`, free of formula/list `let`-bindings. -/
private theorem bform_s1_ite_congr_size_arith
    {B S len eP eL K maxEC hs hSum1 hSum2 hH : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hK : K = max eP eL)
    (hs_le : hs ≤ B ^ (eP + maxEC + cDAGRulePow + 6) * S)
    (hSum_le : hSum1 + hSum2 + 2 ≤ 2 * (len + 1) * (B ^ (K + maxEC + 3) * S))
    (hH_le : hH ≤ B ^ (K + maxEC + 3) * S) :
    2 * len * (hs + 600 * (Nat.log2 len + 2) * (hSum1 + hSum2 + 2) +
        (cDAGRule + 200) * (hH + 3 * (hSum1 + hSum2) + 4)) +
      20000 * (2 * len + 1) * (hH + 3 * (hSum1 + hSum2) + 4) +
      4000 * len * (hSum1 + hSum2) + 12000 ≤
      B ^ (K + 3 * (len + 1) + 10 + maxEC + cDAGRulePow + 12) * S := by
  let P0 := B ^ (K + maxEC + 3) * S
  let PB := B ^ (K + maxEC + cDAGRulePow + 6) * S
  let M3 := (len + 1) * (len + 1) * (len + 1)
  have h1B : 1 ≤ B := Nat.le_trans (by decide : 1 ≤ 2) hB
  have hP0_pos : 1 ≤ P0 := Nat.mul_pos (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hB)) hS
  have hM3_pos : 1 ≤ M3 := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hP0_PB : P0 ≤ PB := by
    refine Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B ?_)
    calc K + maxEC + 3 ≤ K + maxEC + 6 := Nat.add_le_add_left (by decide : 3 ≤ 6) _
      _ ≤ K + maxEC + (cDAGRulePow + 6) := Nat.add_le_add_left (Nat.le_add_left 6 cDAGRulePow) _
      _ = K + maxEC + cDAGRulePow + 6 := (Nat.add_assoc _ cDAGRulePow 6).symm
  have hs0 : hs ≤ PB := by
    refine Nat.le_trans hs_le (Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B ?_))
    have heK : eP ≤ K := hK ▸ Nat.le_max_left eP eL
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right heK maxEC) cDAGRulePow) 6
  have hLen2B : len + 1 ≤ B ^ (len + 1) :=
    Nat.le_trans (succ_le_two_pow_succ len) (Nat.pow_le_pow_left hB _)
  have hL2 : (len + 1) * (len + 1) ≤ M3 := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hL3 : M3 ≤ B ^ (3 * (len + 1)) := by
    rw [show 3 = 1 + 1 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hLen2B hLen2B) hLen2B
  have h13 : 8192 ≤ B ^ 13 := Nat.pow_le_pow_left hB 13
  have hC : 60000 * (cDAGRule + 2000) ≤ B ^ cDAGRulePow := cDAGRule_le_pow hB
  have h8 : 8 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have h480000 : 480000 * P0 ≤ PB := by
    have h480 : 480000 ≤ 60000 * (cDAGRule + 2000) * 8 :=
      Nat.le_trans (by decide : 480000 ≤ 60000 * 2000 * 8)
        (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_left 60000 (Nat.le_add_left 2000 cDAGRule)))
    calc 480000 * P0 ≤ 60000 * (cDAGRule + 2000) * 8 * P0 := Nat.mul_le_mul_right P0 h480
      _ ≤ B ^ cDAGRulePow * B ^ 3 * P0 := Nat.mul_le_mul_right P0 (Nat.mul_le_mul hC h8)
      _ = PB := by
          dsimp only [PB, P0]
          calc B ^ cDAGRulePow * B ^ 3 * (B ^ (K + maxEC + 3) * S)
              = (B ^ (cDAGRulePow + 3) * B ^ (K + maxEC + 3)) * S := by
                  rw [← Nat.pow_add, Nat.mul_assoc]
            _ = B ^ ((K + maxEC + 3) + (cDAGRulePow + 3)) * S := by
                  rw [Nat.mul_comm (B ^ (cDAGRulePow + 3)), ← Nat.pow_add]
            _ = B ^ (K + maxEC + cDAGRulePow + 6) * S := by
                  congr 2; exact exp_add33_arith K maxEC cDAGRulePow
  have h400k : 400000 * P0 ≤ PB :=
    Nat.le_trans (Nat.mul_le_mul_right P0 (by decide : 400000 ≤ 480000)) h480000
  have h8k : 8000 * P0 ≤ PB :=
    Nat.le_trans (Nat.mul_le_mul_right P0 (by decide : 8000 ≤ 480000)) h480000
  have h12k : 12000 ≤ PB :=
    Nat.le_trans (by decide : 12000 ≤ 480000)
      (Nat.le_trans (Nat.le_mul_of_pos_right 480000 hP0_pos) h480000)
  have hCDAG_P0 : (cDAGRule + 200) * P0 ≤ PB := by
    have hc : cDAGRule + 200 ≤ 60000 * (cDAGRule + 2000) :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 200 ≤ 2000) cDAGRule)
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 60000))
    calc (cDAGRule + 200) * P0 ≤ 60000 * (cDAGRule + 2000) * P0 := Nat.mul_le_mul_right P0 hc
      _ ≤ B ^ cDAGRulePow * P0 := Nat.mul_le_mul_right P0 hC
      _ ≤ PB := by
          dsimp only [PB, P0]
          rw [← Nat.mul_assoc, Nat.mul_comm (B ^ cDAGRulePow), ← Nat.pow_add]
          refine Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B ?_)
          exact exp_add3_le6_arith K maxEC cDAGRulePow
  have hRHS_bd : hH + 3 * (hSum1 + hSum2) + 4 ≤ 10 * (len + 1) * P0 := by
    have h46 : hH + 3 * (hSum1 + hSum2) + 4 ≤ hH + 3 * (hSum1 + hSum2 + 2) := by
      rw [Nat.mul_add 3 (hSum1 + hSum2) 2, Nat.add_assoc hH]
      exact Nat.add_le_add_left (Nat.add_le_add_left (by decide : 4 ≤ 3 * 2) _) hH
    have hP0_le : P0 ≤ (len + 1) * P0 := Nat.le_mul_of_pos_left P0 (Nat.succ_pos len)
    have h7 : P0 + 3 * (2 * (len + 1) * P0) ≤ 10 * (len + 1) * P0 := by
      calc P0 + 3 * (2 * (len + 1) * P0)
          = P0 + 6 * ((len + 1) * P0) := by
              rw [Nat.mul_assoc 2, ← Nat.mul_assoc 3 2]
        _ ≤ (len + 1) * P0 + 6 * ((len + 1) * P0) := Nat.add_le_add_right hP0_le _
        _ = 1 * ((len + 1) * P0) + 6 * ((len + 1) * P0) := by rw [Nat.one_mul]
        _ = (1 + 6) * ((len + 1) * P0) := (Nat.add_mul 1 6 _).symm
        _ ≤ 10 * ((len + 1) * P0) := Nat.mul_le_mul_right _ (by decide : 1 + 6 ≤ 10)
        _ = 10 * (len + 1) * P0 := (Nat.mul_assoc 10 (len + 1) P0).symm
    exact Nat.le_trans h46 (Nat.le_trans (Nat.add_le_add hH_le (Nat.mul_le_mul_left 3 hSum_le)) h7)
  have hlog : Nat.log2 len + 2 ≤ 2 * (len + 1) := by
    calc Nat.log2 len + 2 ≤ len + 2 := Nat.add_le_add_right (Nat.log2_le_self len) 2
      _ ≤ (len + 1) + (len + 1) := Nat.add_le_add_left (Nat.succ_pos len) (len + 1)
      _ = 2 * (len + 1) := (Nat.two_mul (len + 1)).symm
  have h2l : 2 * len ≤ 2 * (len + 1) := Nat.mul_le_mul_left 2 (Nat.le_succ len)
  have h2l1 : 2 * len + 1 ≤ 2 * (len + 1) := by
    calc 2 * len + 1 ≤ 2 * len + 2 := Nat.le_succ _
      _ = 2 * (len + 1) := (Nat.mul_succ 2 len).symm
  have hterm1 : 2 * len * hs ≤ 2 * M3 * PB := by
    calc 2 * len * hs ≤ 2 * (len + 1) * PB := Nat.mul_le_mul h2l hs0
      _ = 2 * ((len + 1) * PB) := Nat.mul_assoc 2 _ _
      _ ≤ 2 * (M3 * PB) := Nat.mul_le_mul_left 2
            (Nat.mul_le_mul_right PB (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) hL2))
      _ = 2 * M3 * PB := (Nat.mul_assoc 2 M3 PB).symm
  have hterm2 : 2 * len * (600 * (Nat.log2 len + 2) * (hSum1 + hSum2 + 2)) ≤ 4800 * M3 * PB := by
    have heq : 2 * (len + 1) * (600 * (2 * (len + 1)) * (2 * (len + 1) * P0)) = 4800 * M3 * P0 := by
      dsimp only [M3]
      have h1 : ∀ a x : Nat, 2 * x * (600 * (2 * x) * (2 * x * a)) =
          4800 * (x * x * x) * a := fun a x => by ac_rfl
      exact h1 P0 (len + 1)
    calc 2 * len * (600 * (Nat.log2 len + 2) * (hSum1 + hSum2 + 2))
        ≤ 2 * (len + 1) * (600 * (2 * (len + 1)) * (2 * (len + 1) * P0)) :=
          Nat.mul_le_mul h2l (Nat.mul_le_mul (Nat.mul_le_mul_left 600 hlog) hSum_le)
      _ = 4800 * M3 * P0 := heq
      _ ≤ 4800 * M3 * PB := Nat.mul_le_mul_left _ hP0_PB
  have hterm3 : 2 * len * ((cDAGRule + 200) * (hH + 3 * (hSum1 + hSum2) + 4)) ≤ 20 * M3 * PB := by
    have heq : 2 * (len + 1) * ((cDAGRule + 200) * (10 * (len + 1) * P0)) =
        20 * ((len + 1) * (len + 1)) * ((cDAGRule + 200) * P0) := by
      have h1 : ∀ a b c : Nat, 2 * a * (b * (10 * a * c)) = 20 * (a * a) * (b * c) :=
        fun a b c => by ac_rfl
      exact h1 (len + 1) (cDAGRule + 200) P0
    calc 2 * len * ((cDAGRule + 200) * (hH + 3 * (hSum1 + hSum2) + 4))
        ≤ 2 * (len + 1) * ((cDAGRule + 200) * (10 * (len + 1) * P0)) :=
          Nat.mul_le_mul h2l (Nat.mul_le_mul_left _ hRHS_bd)
      _ = 20 * ((len + 1) * (len + 1)) * ((cDAGRule + 200) * P0) := heq
      _ ≤ 20 * M3 * PB := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hL2) hCDAG_P0
  have hterm4 : 20000 * (2 * len + 1) * (hH + 3 * (hSum1 + hSum2) + 4) ≤ 2 * M3 * PB := by
    have heq : 20000 * (2 * (len + 1)) * (10 * (len + 1) * P0) =
        ((len + 1) * (len + 1)) * (400000 * P0) := by
      have h1 : ∀ a c : Nat, 20000 * (2 * a) * (10 * a * c) = (a * a) * (400000 * c) :=
        fun a c => by ac_rfl
      exact h1 (len + 1) P0
    calc 20000 * (2 * len + 1) * (hH + 3 * (hSum1 + hSum2) + 4)
        ≤ 20000 * (2 * (len + 1)) * (10 * (len + 1) * P0) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 20000 h2l1) hRHS_bd
      _ = ((len + 1) * (len + 1)) * (400000 * P0) := heq
      _ ≤ M3 * PB := Nat.mul_le_mul hL2 h400k
      _ ≤ 2 * M3 * PB := by rw [Nat.mul_assoc 2 M3 PB]; exact Nat.le_mul_of_pos_left _ (by decide)
  have hterm5 : 4000 * len * (hSum1 + hSum2) ≤ M3 * PB := by
    have hs2 : hSum1 + hSum2 ≤ 2 * (len + 1) * P0 := Nat.le_trans (Nat.le_add_right _ 2) hSum_le
    have h4l : 4000 * len ≤ 4000 * (len + 1) := Nat.mul_le_mul_left 4000 (Nat.le_succ len)
    have heq : 4000 * (len + 1) * (2 * (len + 1) * P0) = ((len + 1) * (len + 1)) * (8000 * P0) := by
      have h1 : ∀ a c : Nat, 4000 * a * (2 * a * c) = (a * a) * (8000 * c) :=
        fun a c => by ac_rfl
      exact h1 (len + 1) P0
    calc 4000 * len * (hSum1 + hSum2) ≤ 4000 * (len + 1) * (2 * (len + 1) * P0) :=
          Nat.mul_le_mul h4l hs2
      _ = ((len + 1) * (len + 1)) * (8000 * P0) := heq
      _ ≤ M3 * PB := Nat.mul_le_mul hL2 h8k
  have hterm6 : 12000 ≤ M3 * PB := Nat.le_trans h12k (Nat.le_mul_of_pos_left PB hM3_pos)
  have hdist : 2 * len * (hs + 600 * (Nat.log2 len + 2) * (hSum1 + hSum2 + 2) +
      (cDAGRule + 200) * (hH + 3 * (hSum1 + hSum2) + 4)) ≤ (2 + 4800 + 20) * M3 * PB := by
    rw [Nat.mul_add, Nat.mul_add]
    have h123 : 2 * M3 * PB + 4800 * M3 * PB + 20 * M3 * PB = (2 + 4800 + 20) * M3 * PB := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3) (le_of_eq h123)
  have hsum_coef : (2 + 4800 + 20) * M3 * PB + 2 * M3 * PB + M3 * PB + M3 * PB ≤ 8192 * M3 * PB := by
    calc (2 + 4800 + 20) * M3 * PB + 2 * M3 * PB + M3 * PB + M3 * PB
        = 4822 * (M3 * PB) + 2 * (M3 * PB) + 1 * (M3 * PB) + 1 * (M3 * PB) := by
            rw [Nat.mul_assoc, Nat.mul_assoc 2, Nat.one_mul]
      _ = (4822 + 2 + 1 + 1) * (M3 * PB) := by rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
      _ ≤ 8192 * (M3 * PB) := Nat.mul_le_mul_right (M3 * PB) (by decide)
      _ = 8192 * M3 * PB := (Nat.mul_assoc 8192 M3 PB).symm
  have htot := Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hdist hterm4) hterm5) hterm6) hsum_coef
  calc _ ≤ 8192 * M3 * PB := htot
    _ ≤ B ^ 13 * B ^ (3 * (len + 1)) * PB := Nat.mul_le_mul_right PB (Nat.mul_le_mul h13 hL3)
    _ = B ^ (K + 3 * (len + 1) + 13 + maxEC + cDAGRulePow + 6) * S := by
        dsimp only [PB]
        rw [Nat.mul_assoc (B ^ 13), ← Nat.mul_assoc (B ^ (3 * (len + 1))), ← Nat.pow_add,
          ← Nat.mul_assoc (B ^ 13), ← Nat.pow_add]
        congr 2
        exact exp_reassoc_arith K (3 * (len + 1)) maxEC cDAGRulePow 6
    _ ≤ B ^ (K + 3 * (len + 1) + 10 + maxEC + cDAGRulePow + 12) * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B
          (exp_slack_arith K (3 * (len + 1)) maxEC cDAGRulePow))

/-- Lift `bform_ite_branch_congr` across a full `Σ^B_1` list `Δ`, producing the balanced-disjunction
equivalence `H → (balOr (bformTranslateS1List ρ E Δ W_tgt) ↔ balOr (bformTranslateS1List ρ E Δ (ite c Δ W₁ W₂)))`. -/
theorem bform_s1_ite_congr (Δ : List SigmaB1Form) :
    ∃ (cD dC eC : Nat), ∀ (isTrue : Bool) (B D D_W eW dCe eCe S d : Nat),
      2 ≤ B → 1 ≤ S → D ≤ D_W →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm) (c : BForm) (W₁ W₂ : BFormWitList Δ),
        (∀ x, ρ x ≤ B) → BFormEnvBounded B D S E →
        c.bDepth ≤ D_W + dCe → c.bSize ≤ B ^ eCe * S →
        BFormWitOk B D_W eW S ρ E Δ W₁ → BFormWitOk B D_W eW S ρ E Δ W₂ →
        D_W + dCe + cD * (Nat.log2 B + 1) + dC ≤ d →
        DAGDerives d (B ^ (eC + max eW eCe + cDAGRulePow + 12) * S)
          (.imp (if isTrue then c else .neg c)
            ((balOr (bformTranslateS1List ρ E Δ (if isTrue then W₁ else W₂))).iff
             (balOr (bformTranslateS1List ρ E Δ (BFormWitList.ite c Δ W₁ W₂))))) := by
  have hpoint : ∃ (cD dC eC : Nat), ∀ (isTrue : Bool) (B D D_W eW dCe eCe S d : Nat),
      2 ≤ B → 1 ≤ S → D ≤ D_W →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm) (c : BForm) (W₁ W₂ : BFormWitList Δ),
        (∀ x, ρ x ≤ B) → BFormEnvBounded B D S E →
        c.bDepth ≤ D_W + dCe → c.bSize ≤ B ^ eCe * S →
        BFormWitOk B D_W eW S ρ E Δ W₁ → BFormWitOk B D_W eW S ρ E Δ W₂ →
        D_W + dCe + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∀ i < Δ.length,
          DAGDerives d (B ^ (eC + max eW eCe + cDAGRulePow + 6) * S)
            (.imp (if isTrue then c else .neg c)
              (((bformTranslateS1List ρ E Δ (if isTrue then W₁ else W₂)).getD i .bot).iff
               ((bformTranslateS1List ρ E Δ (BFormWitList.ite c Δ W₁ W₂)).getD i .bot))) := by
    induction Δ with
    | nil =>
        refine ⟨0, 4, 0, ?_⟩
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i hi
        exact False.elim (Nat.not_lt_zero i hi)
    | cons δ Δ ih =>
        obtain ⟨cR, dR, eR, hR⟩ := ih
        cases δ with
        | s0 φ =>
            refine ⟨max cR φ.bformLogCoeff, max dR (φ.bformDepthConst + 8), max eR φ.bformSizeExp,
              fun isTrue B D D_W eW dCe eCe S d hB hS hDD ρ E c W₁ W₂ hρ hE hcD hcS hW1 hW2 hd i hi => ?_⟩
            cases i with
            | zero =>
                let f := bformTranslate ρ E φ
                have hfD : f.bDepth ≤ D + φ.bformLogCoeff * (Nat.log2 B + 1) + φ.bformDepthConst :=
                  bDepth_bformTranslate_le φ B D S hB ρ E hρ hE
                have hfS : f.bSize ≤ B ^ φ.bformSizeExp * S :=
                  bSize_bformTranslate_le φ B D S hB hS ρ E hρ hE
                have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cR φ.bformLogCoeff)
                let H := if isTrue then c else .neg c
                have hHD : H.bDepth ≤ D_W + dCe + 1 := by
                  dsimp only [H]
                  cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bDepth] <;> omega
                have hr := dag_weaken H (dag_iff_refl (d := d) f (by omega))
                  (by simp only [BForm.iff, BForm.bDepth]; omega)
                have hfin : DAGDerives d (B ^ (max eR φ.bformSizeExp + max eW eCe + cDAGRulePow + 6) * S)
                    (.imp H (f.iff f)) := by
                  refine hr.mono (Nat.le_refl d) ?_
                  have hpos : 1 ≤ B ^ max eW eCe * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
                  have hfS' : f.bSize ≤ B ^ (max eR φ.bformSizeExp + max eW eCe) * S :=
                    Nat.le_trans hfS (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega)))
                  have hcS' : H.bSize ≤ B ^ (max eR φ.bformSizeExp + max eW eCe) * S + 1 := by
                    have hm : B ^ eCe * S ≤ B ^ (max eR φ.bformSizeExp + max eW eCe) * S :=
                      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
                    dsimp only [H]
                    cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bSize] <;> omega
                  have hposA : 1 ≤ B ^ (max eR φ.bformSizeExp + max eW eCe) * S :=
                    Nat.mul_pos (Nat.pow_pos (by omega)) hS
                  have h256 : 256 ≤ B ^ (cDAGRulePow + 6) := by
                    have hC := cDAGRule_le_pow hB
                    have h256c : 256 ≤ 60000 * (cDAGRule + 2000) :=
                      Nat.le_trans (by decide : 256 ≤ 60000 * 2000)
                        (Nat.mul_le_mul_left 60000 (Nat.le_add_left 2000 cDAGRule))
                    exact Nat.le_trans (Nat.le_trans h256c hC)
                      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 6))
                  have hmul256 : 256 * (B ^ (max eR φ.bformSizeExp + max eW eCe) * S) ≤
                      B ^ (max eR φ.bformSizeExp + max eW eCe + cDAGRulePow + 6) * S := by
                    calc _ ≤ B ^ (cDAGRulePow + 6) * (B ^ (max eR φ.bformSizeExp + max eW eCe) * S) :=
                          Nat.mul_le_mul_right _ h256
                      _ = B ^ (max eR φ.bformSizeExp + max eW eCe + cDAGRulePow + 6) * S := by
                          rw [← Nat.mul_assoc, Nat.mul_comm (B ^ (cDAGRulePow + 6)), ← Nat.pow_add,
                            Nat.add_assoc (max eR φ.bformSizeExp + max eW eCe)]
                  simp only [BForm.iff, BForm.bSize]
                  omega
                exact hfin
            | succ j =>
                have hj : j < Δ.length := by simp only [List.length_cons] at hi; omega
                have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cR φ.bformLogCoeff)
                have hrec := hR isTrue B D D_W eW dCe eCe S d hB hS hDD ρ E c W₁ W₂
                  hρ hE hcD hcS hW1 hW2 (by omega) j hj
                have hpow := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (n := B) (by omega)
                  (show eR + max eW eCe + cDAGRulePow + 6 ≤
                    max eR φ.bformSizeExp + max eW eCe + cDAGRulePow + 6 by omega))
                cases isTrue <;> exact hrec.mono (Nat.le_refl d) hpow
        | bExStr Y t φ =>
            obtain ⟨cH, dH, eH, hH⟩ := bform_ite_branch_congr Y t φ
            let eT := max 1 t.polyExp
            let eHead := max (eT * eH) (eT * φ.bformSizeExp + 3)
            let cHead := max cH ((eT + 1) * φ.bformLogCoeff)
            let dHead := max dH (φ.bformDepthConst + 4) + 64
            refine ⟨max cR cHead, max dR dHead, max eR eHead,
              fun isTrue B D D_W eW dCe eCe S d hB hS hDD ρ E c (F₁, w₁) (F₂, w₂)
                hρ hE hcD hcS hW1 hW2 hd i hi => ?_⟩
            cases i with
            | zero =>
                rcases hW1 with ⟨hl1, hF1, _⟩; rcases hW2 with ⟨hl2, hF2, _⟩
                have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cR cHead)
                have hm1b := Nat.mul_le_mul_right (Nat.log2 B + 1)
                  (Nat.le_max_left cH ((eT + 1) * φ.bformLogCoeff))
                have hder := hH isTrue B D D_W eW dCe eCe S d hB hS hDD ρ E c F₁ F₂ hρ hE hcD hcS
                  hl1 hl2 hF1 hF2 (by dsimp only [cHead, dHead] at *; omega)
                let H := if isTrue then c else .neg c
                let A := bformTranslate ρ (updateEnv E Y (bformIteList c F₁ F₂)) φ
                let B0 := bformTranslate ρ (updateEnv E Y (if isTrue then F₁ else F₂)) φ
                let B₁ := B ^ eT
                have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
                have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
                have hl_eq : F₁.length = F₂.length := by rw [hl1, hl2]
                have hF1L : F₁.length ≤ B₁ := by
                  rw [hl1]; exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
                    (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
                have hF2L : F₂.length ≤ B₁ := hl_eq ▸ hF1L
                have hFiteL : (bformIteList c F₁ F₂).length ≤ B₁ := by
                  rw [bformIteList_length, ← hl_eq, Nat.min_self]; exact hF1L
                let S_ite := B ^ (max eW eCe + 3) * S
                let D_ite := D_W + dCe + 3
                have hSite_pos : 1 ≤ S_ite := Nat.mul_pos (Nat.pow_pos (by omega)) hS
                have h8 : 8 ≤ B ^ 3 := by
                  calc 8 = 2 ^ 3 := rfl
                    _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
                have hWe : B ^ eW * S ≤ S_ite :=
                  Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))
                have hE_base : BFormEnvBounded B₁ D_ite S_ite E :=
                  hE.mono hB1_ge (by dsimp only [D_ite]; omega)
                    (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))
                have hFite_mem : ∀ f ∈ bformIteList c F₁ F₂, f.bDepth ≤ D_ite ∧ f.bSize ≤ S_ite := by
                  intro f hf; dsimp only [bformIteList] at hf
                  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hf
                  have ⟨ha1, ha2⟩ := hF1 a (List.of_mem_zip hab).1
                  have ⟨hb1, hb2⟩ := hF2 b (List.of_mem_zip hab).2
                  have hpos : 1 ≤ B ^ max eW eCe * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
                  have h1m : B ^ eW * S ≤ B ^ max eW eCe * S :=
                    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
                  have h2m : B ^ eCe * S ≤ B ^ max eW eCe * S :=
                    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
                  have h8m : 8 * (B ^ max eW eCe * S) ≤ S_ite := by
                    calc 8 * (B ^ max eW eCe * S) ≤ B ^ 3 * (B ^ max eW eCe * S) := Nat.mul_le_mul_right _ h8
                      _ = S_ite := by dsimp only [S_ite]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
                  dsimp only [iteForm, BForm.bDepth, BForm.bSize, D_ite]; exact ⟨by omega, by omega⟩
                have hE_ite : BFormEnvBounded B₁ D_ite S_ite (updateEnv E Y (bformIteList c F₁ F₂)) :=
                  bformEnvBounded_update hE_base Y (bformIteList c F₁ F₂) hFiteL hFite_mem
                have hE_tgt : BFormEnvBounded B₁ D_ite S_ite
                    (updateEnv E Y (if isTrue then F₁ else F₂)) := by
                  refine bformEnvBounded_update hE_base Y _
                    (by cases isTrue <;> [exact hF2L; exact hF1L]) ?_
                  intro f hf; cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true] at hf
                  · exact ⟨Nat.le_trans (hF2 f hf).1 (by dsimp only [D_ite]; omega),
                      Nat.le_trans (hF2 f hf).2 hWe⟩
                  · exact ⟨Nat.le_trans (hF1 f hf).1 (by dsimp only [D_ite]; omega),
                      Nat.le_trans (hF1 f hf).2 hWe⟩
                have hρ1 : ∀ x, ρ x ≤ B₁ := fun x => Nat.le_trans (hρ x) hB1_ge
                have hlogB1 : Nat.log2 B₁ + 1 ≤ (eT + 1) * (Nat.log2 B + 1) := by
                  have := nat_log2_pow_le B eT; dsimp only [B₁]; rw [Nat.add_mul eT 1, Nat.one_mul]; omega
                have hlogφ : φ.bformLogCoeff * (Nat.log2 B₁ + 1) ≤ cHead * (Nat.log2 B + 1) := by
                  have h1 := Nat.mul_le_mul_left φ.bformLogCoeff hlogB1
                  rw [← Nat.mul_assoc, Nat.mul_comm φ.bformLogCoeff (eT + 1)] at h1
                  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
                have hDA : A.bDepth ≤ D_ite + cHead * (Nat.log2 B + 1) + φ.bformDepthConst := by
                  have := bDepth_bformTranslate_le φ B₁ D_ite S_ite hB1 ρ
                    (updateEnv E Y (bformIteList c F₁ F₂)) hρ1 hE_ite
                  dsimp only [A]; omega
                have hDB : B0.bDepth ≤ D_ite + cHead * (Nat.log2 B + 1) + φ.bformDepthConst := by
                  have := bDepth_bformTranslate_le φ B₁ D_ite S_ite hB1 ρ
                    (updateEnv E Y (if isTrue then F₁ else F₂)) hρ1 hE_tgt
                  dsimp only [B0]; omega
                have hDH : H.bDepth ≤ D_W + dCe + 1 := by
                  dsimp only [H]
                  cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bDepth] <;> omega
                have hSA : A.bSize ≤ B ^ (eT * φ.bformSizeExp + max eW eCe + 3) * S := by
                  have h1 := bSize_bformTranslate_le φ B₁ D_ite S_ite hB1 hSite_pos ρ
                    (updateEnv E Y (bformIteList c F₁ F₂)) hρ1 hE_ite
                  have heq : B₁ ^ φ.bformSizeExp * S_ite =
                      B ^ (eT * φ.bformSizeExp + max eW eCe + 3) * S := by
                    dsimp only [B₁, S_ite]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
                  rwa [heq] at h1
                have hSB : B0.bSize ≤ B ^ (eT * φ.bformSizeExp + max eW eCe + 3) * S := by
                  have h1 := bSize_bformTranslate_le φ B₁ D_ite S_ite hB1 hSite_pos ρ
                    (updateEnv E Y (if isTrue then F₁ else F₂)) hρ1 hE_tgt
                  have heq : B₁ ^ φ.bformSizeExp * S_ite =
                      B ^ (eT * φ.bformSizeExp + max eW eCe + 3) * S := by
                    dsimp only [B₁, S_ite]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
                  rwa [heq] at h1
                have hSH : H.bSize ≤ B ^ (eT * φ.bformSizeExp + max eW eCe + 3) * S := by
                  have hpos : 1 ≤ B ^ max eW eCe * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
                  have hle : H.bSize ≤ 2 * (B ^ max eW eCe * S) := by
                    have hm : B ^ eCe * S ≤ B ^ max eW eCe * S :=
                      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
                    dsimp only [H]
                    cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true, BForm.bSize] <;> omega
                  have h8m : 2 * (B ^ max eW eCe * S) ≤ B ^ (max eW eCe + 3) * S := by
                    calc _ ≤ B ^ 3 * (B ^ max eW eCe * S) :=
                          Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2 ≤ 8) h8)
                      _ = B ^ (max eW eCe + 3) * S := by
                          rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
                  exact Nat.le_trans hle (Nat.le_trans h8m (Nat.mul_le_mul_right S
                    (Nat.pow_le_pow_right (by omega) (by omega))))
                have hm2 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cR cHead)
                have hsym0 := dag_iff_symm_under hder
                  (by
                    have h1 : D_W + dCe + 3 + φ.bformDepthConst + 60 ≤ D_W + dCe + dHead := by
                      dsimp only [dHead]; omega
                    have hmD : max H.bDepth (max A.bDepth B0.bDepth) ≤
                        D_W + dCe + 3 + cHead * (Nat.log2 B + 1) + φ.bformDepthConst := by
                      dsimp only [D_ite] at hDA hDB; omega
                    calc max H.bDepth (max A.bDepth B0.bDepth) + 60
                        ≤ (D_W + dCe + 3 + cHead * (Nat.log2 B + 1) + φ.bformDepthConst) + 60 :=
                          Nat.add_le_add_right hmD 60
                      _ = (D_W + dCe + 3 + φ.bformDepthConst + 60) + cHead * (Nat.log2 B + 1) := by omega
                      _ ≤ (D_W + dCe + dHead) + max cR cHead * (Nat.log2 B + 1) := Nat.add_le_add h1 hm2
                      _ = D_W + dCe + max cR cHead * (Nat.log2 B + 1) + dHead := by omega
                      _ ≤ D_W + dCe + max cR cHead * (Nat.log2 B + 1) + max dR dHead := by
                          exact Nat.add_le_add_left (Nat.le_max_right dR dHead) _
                      _ ≤ d := hd)
                have hsym : DAGDerives d (B ^ (max eR eHead + max eW eCe + cDAGRulePow + 6) * S)
                    (.imp H (B0.iff A)) := by
                  refine hsym0.mono (Nat.le_refl d) ?_
                  let K := max eR eHead + max eW eCe
                  have hder_le : B ^ (eT * eH + max eW eCe + cDAGRulePow + 5) * S ≤
                      B ^ (K + cDAGRulePow + 5) * S :=
                    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
                      (by dsimp only [K, eHead]; omega))
                  have hsz_le : B ^ (eT * φ.bformSizeExp + max eW eCe + 3) * S ≤
                      B ^ (K + 3) * S :=
                    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
                      (by dsimp only [K, eHead]; omega))
                  have hdagC : (cDAGRule + 20) * (H.bSize + A.bSize + B0.bSize) + 20 ≤
                      4 * (cDAGRule + 2000) * (B ^ (K + 3) * S) := by
                    have hpos3 : 1 ≤ B ^ (K + 3) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
                    have hsum : H.bSize + A.bSize + B0.bSize ≤ 3 * (B ^ (K + 3) * S) := by omega
                    have hc := cDAGRule_ge_2000
                    have hmul := Nat.mul_le_mul_left (cDAGRule + 20) hsum
                    calc (cDAGRule + 20) * (H.bSize + A.bSize + B0.bSize) + 20
                        ≤ (cDAGRule + 20) * (3 * (B ^ (K + 3) * S)) + 20 * (B ^ (K + 3) * S) :=
                          Nat.add_le_add hmul (Nat.le_mul_of_pos_right 20 hpos3)
                      _ = ((cDAGRule + 20) * 3 + 20) * (B ^ (K + 3) * S) := by
                          rw [← Nat.mul_assoc, ← Nat.add_mul]
                      _ ≤ 4 * (cDAGRule + 2000) * (B ^ (K + 3) * S) :=
                          Nat.mul_le_mul_right _ (by omega)
                  have hdagPow : 4 * (cDAGRule + 2000) ≤ B ^ cDAGRulePow :=
                    Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 60000)) (cDAGRule_le_pow hB)
                  have hdagP : (cDAGRule + 20) * (H.bSize + A.bSize + B0.bSize) + 20 ≤
                      B ^ (K + cDAGRulePow + 5) * S := by
                    calc _ ≤ 4 * (cDAGRule + 2000) * (B ^ (K + 3) * S) := hdagC
                      _ ≤ B ^ cDAGRulePow * (B ^ (K + 3) * S) := Nat.mul_le_mul_right _ hdagPow
                      _ = B ^ (K + cDAGRulePow + 3) * S := by
                          rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1
                          clear hdagC hdagPow hder hsym0 hDA hDB hSA hSB hSH hE_base hE_ite hE_tgt
                            hFite_mem hR; omega
                      _ ≤ B ^ (K + cDAGRulePow + 5) * S :=
                          Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
                            (by clear hdagC hdagPow hder hsym0 hDA hDB hSA hSB hSH hE_base hE_ite
                                  hE_tgt hFite_mem hR; omega))
                  have hpos5 : 1 ≤ B ^ (K + cDAGRulePow + 5) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
                  have h2fin : 2 * (B ^ (K + cDAGRulePow + 5) * S) ≤
                      B ^ (K + cDAGRulePow + 6) * S := by
                    calc _ ≤ B * (B ^ (K + cDAGRulePow + 5) * S) := Nat.mul_le_mul_right _ hB
                      _ = B ^ (K + cDAGRulePow + 6) * S := by
                          rw [← Nat.mul_assoc, Nat.mul_comm B, ← Nat.pow_succ]
                  calc _ ≤ B ^ (K + cDAGRulePow + 5) * S + B ^ (K + cDAGRulePow + 5) * S :=
                        Nat.add_le_add hder_le hdagP
                    _ = 2 * (B ^ (K + cDAGRulePow + 5) * S) := (Nat.two_mul _).symm
                    _ ≤ B ^ (max eR eHead + max eW eCe + cDAGRulePow + 6) * S := h2fin
                cases isTrue <;> exact hsym
            | succ j =>
                have hj : j < Δ.length := by simp only [List.length_cons] at hi; omega
                have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cR cHead)
                have hrec := hR isTrue B D D_W eW dCe eCe S d hB hS hDD ρ E c w₁ w₂
                  hρ hE hcD hcS hW1.2.2 hW2.2.2 (by dsimp only [dHead] at *; omega) j hj
                have hpow := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (n := B) (by omega)
                  (show eR + max eW eCe + cDAGRulePow + 6 ≤
                    max eR eHead + max eW eCe + cDAGRulePow + 6 by omega))
                cases isTrue <;> exact hrec.mono (Nat.le_refl d) hpow
  obtain ⟨cP, dP, eP, hP⟩ := hpoint
  refine ⟨max cP (bformS1ListLogCoeff Δ), max dP (bformS1ListDepthConst Δ + 74) + Nat.log2 (Δ.length + 1),
    max eP (bformS1ListSizeExp Δ) + 3 * (Δ.length + 1) + 10,
    fun isTrue B D D_W eW dCe eCe S d hB hS hDD ρ E c W₁ W₂ hρ hE hcD hcS hW1 hW2 hd => ?_⟩
  let W_tgt := if isTrue then W₁ else W₂
  let W_ite := BFormWitList.ite c Δ W₁ W₂
  let l₁ := bformTranslateS1List ρ E Δ W_tgt
  let l₂ := bformTranslateS1List ρ E Δ W_ite
  let H := if isTrue then c else .neg c
  have hlen : l₁.length = l₂.length := by simp only [l₁, l₂, bformTranslateS1List_length]
  have hall : ∀ i < l₁.length, DAGDerives d (B ^ (eP + max eW eCe + cDAGRulePow + 6) * S)
      (.imp H ((l₁.getD i .bot).iff (l₂.getD i .bot))) := by
    intro i hi
    rw [bformTranslateS1List_length] at hi
    have hpi := hP isTrue B D D_W eW dCe eCe S d hB hS hDD ρ E c W₁ W₂ hρ hE hcD hcS hW1 hW2
      (by
        have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cP (bformS1ListLogCoeff Δ))
        omega) i hi
    cases isTrue <;> exact hpi
  let D_ite := D_W + dCe + 3
  have hW_tgt : BFormWitOk B D_ite (max eW eCe + 3) S ρ E Δ W_tgt := by
    have htgt : BFormWitOk B D_W eW S ρ E Δ W_tgt := by
      dsimp only [W_tgt]; cases isTrue <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        [exact hW2; exact hW1]
    exact htgt.mono (by omega) (Nat.le_refl B) (by dsimp only [D_ite]; omega) (by omega) (Nat.le_refl S)
  have hW_ite : BFormWitOk B D_ite (max eW eCe + 3) S ρ E Δ W_ite :=
    BFormWitOk_ite hB hS hcD hcS hW1 hW2
  have hD1 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE (by dsimp only [D_ite]; omega) hW_tgt
  have hD2 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE (by dsimp only [D_ite]; omega) hW_ite
  have hHD : H.bDepth ≤ D_W + dCe + 1 := by
    dsimp only [H]; cases isTrue <;>
      simp only [↓reduceIte, Bool.false_eq_true, BForm.bDepth] <;> omega
  have hl1_len : l₁.length = Δ.length := bformTranslateS1List_length ρ E Δ W_tgt
  have hlogL : Nat.log2 l₁.length ≤ Nat.log2 (Δ.length + 1) := by
    rw [hl1_len]; exact nat_log2_mono (Nat.le_succ _)
  have hm_log : bformS1ListLogCoeff Δ * (Nat.log2 B + 1) ≤
      max cP (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have hcong := dag_cong_balOr_under hlen hall (by dsimp only [l₁, l₂, D_ite] at *; omega)
  refine hcong.mono (Nat.le_refl d) ?_
  let K := max eP (bformS1ListSizeExp Δ)
  have hS1 := bSumSize_bformTranslateS1List_le hB hS ρ E hρ hE hW_tgt
  have hS2 := bSumSize_bformTranslateS1List_le hB hS ρ E hρ hE hW_ite
  have hSum_le : bSumSize l₁ + bSumSize l₂ + 2 ≤ 2 * (Δ.length + 1) * (B ^ (K + max eW eCe + 3) * S) := by
    have hp : bformS1ListSizeExp Δ + (max eW eCe + 3) ≤ K + max eW eCe + 3 := by dsimp only [K]; omega
    have hpow := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (n := B) (by omega) hp)
    have hpos : 1 ≤ B ^ (K + max eW eCe + 3) * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have h1 : bSumSize l₁ ≤ Δ.length * (B ^ (K + max eW eCe + 3) * S) :=
      Nat.le_trans hS1 (Nat.mul_le_mul_left _ hpow)
    have h2 : bSumSize l₂ ≤ Δ.length * (B ^ (K + max eW eCe + 3) * S) :=
      Nat.le_trans hS2 (Nat.mul_le_mul_left _ hpow)
    rw [Nat.mul_assoc 2, Nat.add_mul Δ.length 1, Nat.one_mul, Nat.mul_add]
    omega
  have hHS : H.bSize ≤ B ^ (K + max eW eCe + 3) * S := by
    have hpos : 1 ≤ B ^ max eW eCe * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hle : H.bSize ≤ 2 * (B ^ max eW eCe * S) := by
      have hm : B ^ eCe * S ≤ B ^ max eW eCe * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      dsimp only [H]; cases isTrue <;>
        simp only [↓reduceIte, Bool.false_eq_true, BForm.bSize] <;> omega
    have h8 : 8 ≤ B ^ 3 := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
    have h8m : 2 * (B ^ max eW eCe * S) ≤ B ^ (max eW eCe + 3) * S := by
      calc _ ≤ B ^ 3 * (B ^ max eW eCe * S) :=
            Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 2 ≤ 8) h8)
        _ = B ^ (max eW eCe + 3) * S := by rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 3), ← Nat.pow_add]
    exact Nat.le_trans hle (Nat.le_trans h8m (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))))
  rw [hl1_len]
  exact bform_s1_ite_congr_size_arith (len := Δ.length) (eP := eP) (eL := bformS1ListSizeExp Δ)
    (K := K) (maxEC := max eW eCe) hB hS rfl (Nat.le_refl _) hSum_le hHS

end PNP.VNC1ToFregeTranslation
