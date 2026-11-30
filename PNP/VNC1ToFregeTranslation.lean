/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1ToFregeV0Ext

/-!
# Cook–Nguyen (2010) Chapter X: Exact `VNC¹ → NC¹`-Frege / Frege Translation

This module completes the constructive propositional translation from Cook and Nguyen's bounded
arithmetic theory `VNC¹ = V⁰ + BFV` (`SecondOrderProof .vnc1`) into polynomial-size,
`O(log n)`-depth `NC¹`-Frege derivations (`DAGFregeProof` and balanced `TreeFregeProof`), building
on `PNP.VNC1ToFregeCore`, `PNP.VNC1ToFregeFormula`, `PNP.VNC1ToFregeBFV`, and `PNP.VNC1ToFregeV0`.

## Main Results

1. **Simultaneous Witness Extraction & `VNC1Proof` Compilation (`Section 2`):**
   - `BFormWitList`, `bformTranslateS1List`, `BFormWitOk`, and `BFormWitList.ite` manage
     `O(log B)`-depth, polynomial-size `BForm` string witnesses across every `Σ^B_1` succedent
     formula in `VNC1Proof L Γ Δ`.
   - `compileVNC1Proof`: structural induction over `VNC1Proof L Γ Δ` covering `ofV0`, `ofV0Ext`,
     `lenAx`, all structural rules, `exStrR`, `exStrRename`, `comp`, `cutSigmaB0`, `cutSigmaB1`,
     and `bfvAx` (via `dag_derives_bfvForm`).
2. **Main Theorem 2 & Lower-Bound Transfers (`Section 3`):**
   - **`vnc1_proof_translates_to_poly_frege_env`**, **`vnc1_proof_translates_to_poly_nc1_frege`**,
     and **`vnc1_proof_translates_to_poly_frege`**: every `VNC1Proof [] Γ (Δ.map .s0)` translates
     constructively into polynomial-size, `O(log n)`-depth `DAGFregeProof` and `TreeFregeProof`
     derivations.
   - **`frege_superpoly_lb_implies_vnc1_unprovable`** and
     **`frege_cnf_superpoly_lb_implies_vnc1_unprovable`**: superpolynomial lower bounds for
     `dagFregeCNFSystem`, `treeFregeCNFSystem`, or `logDepthFregeCNFSystem` imply `VNC¹`
     unprovability.
-/

namespace PNP.VNC1ToFregeTranslation

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

attribute [local irreducible] cDAGRule

/-! ## Section 2: `VNC1Proof` (`SecondOrderProof .vnc1`) Witness Compiler -/

/-- Pure `BForm` cut+ITE combiner: from `H → c ∨ D₁`, `c ∧ H → D₂`,
`c → (D₂ ↔ D_ite)`, and `¬ c → (D₁ ↔ D_ite)`, derive `H → D_ite`. -/
private theorem dag_cut_ite_core {d s₁ s₂ s₃ s₄ : Nat} {H c D₁ D₂ D_ite : BForm}
    (h1 : DAGDerives d s₁ (.imp H (.or c D₁)))
    (h2 : DAGDerives d s₂ (.imp (.and c H) D₂))
    (hcT : DAGDerives d s₃ (.imp c (D₂.iff D_ite)))
    (hcF : DAGDerives d s₄ (.imp (.neg c) (D₁.iff D_ite)))
    (hd : max (max H.bDepth c.bDepth) (max (max D₁.bDepth D₂.bDepth) D_ite.bDepth) + 60 ≤ d) :
    DAGDerives d (s₁ + s₂ + s₃ + s₄ + 4 * cDAGRule * (H.bSize + c.bSize + D₁.bSize + D₂.bSize + D_ite.bSize) + 200)
      (.imp H D_ite) := by
  have env4 : ∀ (A B C E : BForm),
      (∀ φ ∈ [A, B, C, E], φ.bDepth ≤ max (max A.bDepth B.bDepth) (max C.bDepth E.bDepth)) ∧
      (∀ φ ∈ [A, B, C, E], φ.bSize ≤ A.bSize + B.bSize + C.bSize + E.bSize) := fun A B C E => by
    constructor
    · intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl <;> omega
    · intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl <;> omega
  let sT : BSchema := .imp (.imp (.and (.atom 1) (.atom 0)) (.atom 2))
    (.imp (.imp (.atom 1) (.iff (.atom 2) (.atom 3))) (.imp (.atom 0) (.imp (.atom 1) (.atom 3))))
  have ⟨hbDT, hbST⟩ := env4 H c D₂ D_ite
  have hST_pos : 1 ≤ H.bSize + c.bSize + D₂.bSize + D_ite.bSize := by have := H.bSize_pos; omega
  have htT := dag_rule4 sT rfl (by decide) (by decide) (by decide) [H, c, D₂, D_ite] _ _ d hST_pos
    hbDT hbST (by omega)
  change DAGDerives d _ (.imp (.imp (.and c H) D₂)
    (.imp (.imp c (D₂.iff D_ite)) (.imp H (.imp c D_ite)))) at htT
  have hT := (htT.mp h2).mp hcT
  let sF : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 2)))
    (.imp (.imp (.neg (.atom 1)) (.iff (.atom 2) (.atom 3))) (.imp (.atom 0) (.imp (.neg (.atom 1)) (.atom 3))))
  have ⟨hbDF, hbSF⟩ := env4 H c D₁ D_ite
  have hSF_pos : 1 ≤ H.bSize + c.bSize + D₁.bSize + D_ite.bSize := by have := H.bSize_pos; omega
  have htF := dag_rule4 sF rfl (by decide) (by decide) (by decide) [H, c, D₁, D_ite] _ _ d hSF_pos
    hbDF hbSF (by omega)
  change DAGDerives d _ (.imp (.imp H (.or c D₁))
    (.imp (.imp (.neg c) (D₁.iff D_ite)) (.imp H (.imp (.neg c) D_ite)))) at htF
  have hF := (htF.mp h1).mp hcF
  let sC : BSchema := .imp (.imp (.atom 0) (.imp (.atom 1) (.atom 2)))
    (.imp (.imp (.atom 0) (.imp (.neg (.atom 1)) (.atom 2))) (.imp (.atom 0) (.atom 2)))
  have ⟨hbDC, hbSC⟩ := env4 H c D_ite .bot
  have hSC_pos : 1 ≤ H.bSize + c.bSize + D_ite.bSize + BForm.bot.bSize := by have := H.bSize_pos; omega
  have htC := dag_rule4 sC rfl (by decide) (by decide) (by decide) [H, c, D_ite, .bot] _ _ d hSC_pos
    hbDC hbSC (by simp only [BForm.bDepth]; omega)
  change DAGDerives d _ (.imp (.imp H (.imp c D_ite))
    (.imp (.imp H (.imp (.neg c) D_ite)) (.imp H D_ite))) at htC
  have hC := (htC.mp hT).mp hF
  refine hC.mono (Nat.le_refl d) ?_
  let S_all := H.bSize + c.bSize + D₁.bSize + D₂.bSize + D_ite.bSize
  have hcDAG : 2000 ≤ cDAGRule := cDAGRule_ge_2000
  have hS_pos : 1 ≤ S_all := by have := H.bSize_pos; dsimp only [S_all]; omega
  have hT_le : H.bSize + c.bSize + D₂.bSize + D_ite.bSize ≤ S_all := by dsimp only [S_all]; omega
  have hF_le : H.bSize + c.bSize + D₁.bSize + D_ite.bSize ≤ S_all := by dsimp only [S_all]; omega
  have hC_le : H.bSize + c.bSize + D_ite.bSize + BForm.bot.bSize ≤ S_all + 1 := by
    have hbot : BForm.bot.bSize = 1 := rfl
    dsimp only [S_all]; omega
  have hmulT := Nat.mul_le_mul_left cDAGRule hT_le
  have hmulF := Nat.mul_le_mul_left cDAGRule hF_le
  have hmulC := Nat.mul_le_mul_left cDAGRule hC_le
  rw [Nat.mul_add cDAGRule S_all 1, Nat.mul_one] at hmulC
  have hS5 : 5 ≤ S_all := by
    have := H.bSize_pos; have := c.bSize_pos; have := D₁.bSize_pos
    have := D₂.bSize_pos; have := D_ite.bSize_pos
    dsimp only [S_all]; omega
  have hc5 : cDAGRule + 50 * S_all ≤ cDAGRule * S_all := by
    have h2 : cDAGRule * 1 + 50 * S_all ≤ cDAGRule * 1 + cDAGRule * (S_all - 1) := by
      have : 50 * S_all ≤ 2000 * (S_all - 1) := by omega
      exact Nat.add_le_add_left (Nat.le_trans this (Nat.mul_le_mul_right _ hcDAG)) _
    calc cDAGRule + 50 * S_all = cDAGRule * 1 + 50 * S_all := by rw [Nat.mul_one]
      _ ≤ cDAGRule * 1 + cDAGRule * (S_all - 1) := h2
      _ = cDAGRule * (1 + (S_all - 1)) := (Nat.mul_add _ _ _).symm
      _ = cDAGRule * S_all := by rw [Nat.add_sub_cancel' (by omega)]
  have hbot : BForm.bot.bSize = 1 := rfl
  simp only [BForm.bSize, BForm.iff] at *
  have h4eq : 4 * cDAGRule * S_all =
      cDAGRule * S_all + cDAGRule * S_all + cDAGRule * S_all + cDAGRule * S_all := by
    rw [Nat.mul_assoc 4 cDAGRule S_all]
    have : (4 : Nat) = 1 + 1 + 1 + 1 := rfl
    rw [this, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  dsimp only [S_all] at hT_le hF_le hC_le hmulT hmulF hmulC hc5 h4eq
  omega

/-- Pure `BForm` contraction+ITE combiner: from `H → c ∨ (c₂ ∨ D)`,
`c → (c ↔ cF)`, and `¬ c → (c₂ ↔ cF)`, derive `H → cF ∨ D`. -/
private theorem dag_contr_ite_core {d s₀ s₁ s₂ : Nat} {H c c₂ cF D : BForm}
    (h0 : DAGDerives d s₀ (.imp H (.or c (.or c₂ D))))
    (hcT : DAGDerives d s₁ (.imp c (c.iff cF)))
    (hcF : DAGDerives d s₂ (.imp (.neg c) (c₂.iff cF)))
    (hd : max (max H.bDepth c.bDepth) (max (max c₂.bDepth cF.bDepth) D.bDepth) + 64 ≤ d) :
    DAGDerives d (s₀ + s₁ + s₂ + 5 * cDAGRule * (H.bSize + c.bSize + c₂.bSize + cF.bSize + D.bSize) + 300)
      (.imp H (.or cF D)) := by
  have env4 : ∀ (A B C E : BForm),
      (∀ φ ∈ [A, B, C, E], φ.bDepth ≤ max (max A.bDepth B.bDepth) (max C.bDepth E.bDepth)) ∧
      (∀ φ ∈ [A, B, C, E], φ.bSize ≤ A.bSize + B.bSize + C.bSize + E.bSize) := fun A B C E => by
    constructor
    · intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl <;> omega
    · intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl <;> omega
  let s1 : BSchema := .imp (.imp (.atom 0) (.iff (.atom 0) (.atom 1)))
    (.imp (.imp (.neg (.atom 0)) (.iff (.atom 2) (.atom 1))) (.imp (.or (.atom 0) (.atom 2)) (.atom 1)))
  have ⟨hbD1, hbS1⟩ := env4 c cF c₂ .bot
  have hS1 : 1 ≤ c.bSize + cF.bSize + c₂.bSize + BForm.bot.bSize := by have := c.bSize_pos; omega
  have ht1 := dag_rule4 s1 rfl (by decide) (by decide) (by decide) [c, cF, c₂, .bot] _ _ d hS1
    hbD1 hbS1 (by simp only [BForm.bDepth]; omega)
  change DAGDerives d _ (.imp (.imp c (c.iff cF))
    (.imp (.imp (.neg c) (c₂.iff cF)) (.imp (.or c c₂) cF))) at ht1
  have hOrToCF := (ht1.mp hcT).mp hcF
  let s2 : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.or (.atom 2) (.atom 3))))
    (.imp (.atom 0) (.or (.or (.atom 1) (.atom 2)) (.atom 3)))
  have ⟨hbD2, hbS2⟩ := env4 H c c₂ D
  have hS2 : 1 ≤ H.bSize + c.bSize + c₂.bSize + D.bSize := by have := H.bSize_pos; omega
  have ht2 := dag_rule4 s2 rfl (by decide) (by decide) (by decide) [H, c, c₂, D] _ _ d hS2
    hbD2 hbS2 (by omega)
  change DAGDerives d _ (.imp (.imp H (.or c (.or c₂ D))) (.imp H (.or (.or c c₂) D))) at ht2
  have hReassoc := ht2.mp h0
  let s3 : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 2)))
    (.imp (.imp (.atom 1) (.atom 3)) (.imp (.atom 0) (.or (.atom 3) (.atom 2))))
  have ⟨hbD3, hbS3⟩ := env4 H (BForm.or c c₂) D cF
  have hS3 : 1 ≤ H.bSize + (BForm.or c c₂).bSize + D.bSize + cF.bSize := by have := H.bSize_pos; omega
  have ht3 := dag_rule4 s3 rfl (by decide) (by decide) (by decide) [H, BForm.or c c₂, D, cF] _ _ d hS3
    hbD3 hbS3 (by simp only [BForm.bDepth]; omega)
  change DAGDerives d _ (.imp (.imp H (.or (.or c c₂) D))
    (.imp (.imp (.or c c₂) cF) (.imp H (.or cF D)))) at ht3
  have hFin := (ht3.mp hReassoc).mp hOrToCF
  refine hFin.mono (Nat.le_refl d) ?_
  let S_all := H.bSize + c.bSize + c₂.bSize + cF.bSize + D.bSize
  have hcDAG : 2000 ≤ cDAGRule := cDAGRule_ge_2000
  have hS5 : 5 ≤ S_all := by
    have := H.bSize_pos; have := c.bSize_pos; have := c₂.bSize_pos
    have := cF.bSize_pos; have := D.bSize_pos
    dsimp only [S_all]; omega
  have h1_le : c.bSize + cF.bSize + c₂.bSize + BForm.bot.bSize ≤ S_all + 1 := by
    have hbot : BForm.bot.bSize = 1 := rfl
    dsimp only [S_all]; omega
  have h2_le : H.bSize + c.bSize + c₂.bSize + D.bSize ≤ S_all := by dsimp only [S_all]; omega
  have h3_le : H.bSize + (BForm.or c c₂).bSize + D.bSize + cF.bSize ≤ S_all + 1 := by
    have hor : (BForm.or c c₂).bSize = c.bSize + c₂.bSize + 1 := rfl
    dsimp only [S_all]; omega
  have hm1 := Nat.mul_le_mul_left cDAGRule h1_le
  have hm2 := Nat.mul_le_mul_left cDAGRule h2_le
  have hm3 := Nat.mul_le_mul_left cDAGRule h3_le
  rw [Nat.mul_add cDAGRule S_all 1, Nat.mul_one] at hm1 hm3
  have hc50 : 2 * cDAGRule + 50 * S_all ≤ 2 * (cDAGRule * S_all) := by
    have h1 : 50 * S_all ≤ cDAGRule * (S_all - 1) := by
      have : 50 * S_all ≤ 2000 * (S_all - 1) := by omega
      exact Nat.le_trans this (Nat.mul_le_mul_right _ hcDAG)
    have h2 : cDAGRule * 1 + 50 * S_all ≤ cDAGRule * S_all := by
      calc cDAGRule * 1 + 50 * S_all ≤ cDAGRule * 1 + cDAGRule * (S_all - 1) := Nat.add_le_add_left h1 _
        _ = cDAGRule * (1 + (S_all - 1)) := (Nat.mul_add _ _ _).symm
        _ = cDAGRule * S_all := by rw [Nat.add_sub_cancel' (by omega)]
    have h3 : cDAGRule ≤ cDAGRule * S_all := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_one] at h2; omega
  have h5eq : 5 * cDAGRule * S_all =
      cDAGRule * S_all + cDAGRule * S_all + cDAGRule * S_all +
      cDAGRule * S_all + cDAGRule * S_all := by
    rw [Nat.mul_assoc 5 cDAGRule S_all]
    have : (5 : Nat) = 1 + 1 + 1 + 1 + 1 := rfl
    rw [this, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hbot : BForm.bot.bSize = 1 := rfl
  simp only [BForm.bSize, BForm.iff] at *
  dsimp only [S_all] at hm1 hm2 hm3 hc50 h5eq
  omega

private theorem three_mul_self_eq (x : Nat) : x + x + x = 3 * x := by omega

private theorem sum9_mul_eq (a : Nat) : 2 * a + a + 2 * a + 2 * a + 2 * a = 9 * a := by omega

private theorem sum9_33111_eq (x : Nat) : 3 * x + 3 * x + x + x + x = 9 * x := by omega

private theorem triple_le_quad (m : Nat) : m + m + m ≤ 4 * m := by omega

/-- Pure-`Nat` size arithmetic for `bform_combine_cut_ite`, free of `BForm` / derivation context. -/
private theorem bform_combine_cut_ite_size_arith
    {B S eB eCg_tot eP₁ eP₂ gLen dLen hSz d1Sz d2Sz diteSz cSz sumD1 sumG2 : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S)
    (heP1 : eP₁ ≤ eB) (heP2 : eP₂ ≤ eB)
    (hcSz : cSz ≤ B ^ eB * S)
    (hH_sz : hSz ≤ 2 * (gLen + 1) * (B ^ eB * S))
    (hD1_sz : d1Sz ≤ 2 * (dLen + 1) * (B ^ eB * S))
    (hD2_sz : d2Sz ≤ 2 * (dLen + 1) * (B ^ eB * S))
    (hDite_sz : diteSz ≤ 2 * (dLen + 1) * (B ^ eB * S))
    (hsumD1 : sumD1 ≤ dLen * (B ^ eB * S))
    (hsumG2 : sumG2 ≤ gLen * (B ^ eB * S)) :
    (B ^ eP₁ * S + 20000 * (dLen + 3) * (dLen + 3) * (cSz + sumD1 + 2) +
        90 * hSz + 500 * (cSz + sumD1 + 4)) +
      (B ^ eP₂ * S + 20000 * (gLen + 3) * (gLen + 3) * (cSz + sumG2 + 2) +
        90 * d2Sz + 500 * (cSz + sumG2 + 4)) +
      B ^ eCg_tot * S + B ^ eCg_tot * S +
      4 * cDAGRule * (hSz + cSz + d1Sz + d2Sz + diteSz) + 200 ≤
      B ^ (max (max eB eCg_tot) (eB + cDAGRulePow + 5) + 3 * (max gLen dLen + 4) + 12) * S := by
  let M0 := B ^ eB * S
  let E_mp := max (max eB eCg_tot) (eB + cDAGRulePow + 5)
  let MP := B ^ E_mp * S
  let Lmax := max gLen dLen + 4
  have h1B : 1 ≤ B := Nat.le_trans (by decide : 1 ≤ 2) hB
  have hM0_pos : 1 ≤ M0 := Nat.mul_pos (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hB)) hS
  have hM0_MP : M0 ≤ MP :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B
      (Nat.le_trans (Nat.le_max_left eB eCg_tot) (Nat.le_max_left _ _)))
  have hP1_M0 : B ^ eP₁ * S ≤ M0 := Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B heP1)
  have hP2_M0 : B ^ eP₂ * S ≤ M0 := Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B heP2)
  have hCg_MP : B ^ eCg_tot * S ≤ MP :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B
      (Nat.le_trans (Nat.le_max_right eB eCg_tot) (Nat.le_max_left _ _)))
  have hLen2B : Lmax ≤ B ^ Lmax := by
    calc Lmax ≤ 2 ^ Lmax := by
          dsimp only [Lmax]
          induction max gLen dLen with
          | zero => decide
          | succ n ihn =>
              calc n + 1 + 4 ≤ (n + 4) + (n + 4) := by omega
                _ ≤ 2 ^ (n + 4) + 2 ^ (n + 4) := Nat.add_le_add ihn ihn
                _ = 2 ^ (n + 4) * 2 := (Nat.mul_two _).symm
                _ = 2 ^ (n + 1 + 4) := (Nat.pow_succ 2 (n + 4)).symm
      _ ≤ B ^ Lmax := Nat.pow_le_pow_left hB _
  have hL3 : Lmax * Lmax * Lmax ≤ B ^ (3 * Lmax) := by
    have h3 : ∀ x : Nat, 3 * x = x + x + x := fun x => by omega
    rw [h3 Lmax, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hLen2B hLen2B) hLen2B
  have hC : 60000 * (cDAGRule + 2000) ≤ B ^ cDAGRulePow := cDAGRule_le_pow hB
  have hM0_cDAG : 60000 * (cDAGRule + 2000) * M0 ≤ MP := by
    calc 60000 * (cDAGRule + 2000) * M0 ≤ B ^ cDAGRulePow * M0 := Nat.mul_le_mul_right M0 hC
      _ = B ^ (eB + cDAGRulePow) * S := by
          dsimp only [M0]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ cDAGRulePow), ← Nat.pow_add]
      _ ≤ MP := Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B
          (Nat.le_trans (Nat.le_add_right _ 5) (Nat.le_max_right _ _)))
  have h40k : 40000 * M0 ≤ MP :=
    Nat.le_trans (Nat.mul_le_mul_right M0
      (Nat.le_trans (by decide : 40000 ≤ 60000 * 2000)
        (Nat.mul_le_mul_left 60000 (Nat.le_add_left 2000 cDAGRule)))) hM0_cDAG
  have h1200 : 1200 * M0 ≤ MP :=
    Nat.le_trans (Nat.mul_le_mul_right M0 (by decide : 1200 ≤ 40000)) h40k
  have h36c : 36 * cDAGRule * M0 + 200 ≤ MP := by
    have h1 : 36 * cDAGRule + 200 ≤ 60000 * (cDAGRule + 2000) := by
      calc 36 * cDAGRule + 200 ≤ 60000 * cDAGRule + 200 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right cDAGRule (by decide : 36 ≤ 60000)) 200
        _ ≤ 60000 * cDAGRule + 60000 * 2000 :=
            Nat.add_le_add_left (by decide : 200 ≤ 60000 * 2000) _
        _ = 60000 * (cDAGRule + 2000) := (Nat.mul_add 60000 cDAGRule 2000).symm
    calc 36 * cDAGRule * M0 + 200 ≤ 36 * cDAGRule * M0 + 200 * M0 :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right 200 hM0_pos) _
      _ = (36 * cDAGRule + 200) * M0 := (Nat.add_mul _ _ _).symm
      _ ≤ 60000 * (cDAGRule + 2000) * M0 := Nat.mul_le_mul_right M0 h1
      _ ≤ MP := hM0_cDAG
  have hG_L : gLen + 1 ≤ Lmax := Nat.add_le_add (Nat.le_max_left gLen dLen) (by decide : 1 ≤ 4)
  have hD_L : dLen + 3 ≤ Lmax := Nat.add_le_add (Nat.le_max_right gLen dLen) (by decide : 3 ≤ 4)
  have hG_L3 : gLen + 3 ≤ Lmax := Nat.add_le_add (Nat.le_max_left gLen dLen) (by decide : 3 ≤ 4)
  have hD_L1 : dLen + 1 ≤ Lmax := Nat.add_le_add (Nat.le_max_right gLen dLen) (by decide : 1 ≤ 4)
  have hL_pos : 1 ≤ Lmax := Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_add_left 4 _)
  have hL3_pos : 1 ≤ Lmax * Lmax * Lmax := Nat.mul_pos (Nat.mul_pos hL_pos hL_pos) hL_pos
  have hLM : Lmax ≤ Lmax * Lmax * Lmax := by
    rw [Nat.mul_assoc Lmax Lmax Lmax]
    exact Nat.le_mul_of_pos_right Lmax (Nat.mul_pos hL_pos hL_pos)
  have hunconsR_sz : B ^ eP₁ * S +
      20000 * (dLen + 3) * (dLen + 3) * (cSz + sumD1 + 2) +
      90 * hSz + 500 * (cSz + sumD1 + 4) ≤ 3 * (Lmax * Lmax * Lmax) * MP := by
    have h1 : cSz + sumD1 + 4 ≤ 2 * Lmax * M0 := by
      have h4 : 4 ≤ 4 * M0 := Nat.le_mul_of_pos_right 4 hM0_pos
      have h5l : 1 + dLen + 4 ≤ 2 * Lmax := by
        calc 1 + dLen + 4 = dLen + (1 + 4) := by rw [Nat.add_comm 1 dLen, Nat.add_assoc]
          _ ≤ max gLen dLen + (4 + 4) :=
              Nat.add_le_add (Nat.le_max_right gLen dLen) (by decide : 1 + 4 ≤ 4 + 4)
          _ = Lmax + 4 := (Nat.add_assoc _ 4 4).symm
          _ ≤ Lmax + Lmax := Nat.add_le_add_left (Nat.le_add_left 4 _) Lmax
          _ = 2 * Lmax := (Nat.two_mul Lmax).symm
      calc cSz + sumD1 + 4 ≤ M0 + dLen * M0 + 4 * M0 :=
            Nat.add_le_add (Nat.add_le_add hcSz hsumD1) h4
        _ = 1 * M0 + dLen * M0 + 4 * M0 := by rw [Nat.one_mul]
        _ = (1 + dLen + 4) * M0 := by rw [Nat.add_mul, Nat.add_mul]
        _ ≤ (2 * Lmax) * M0 := Nat.mul_le_mul_right M0 h5l
    have h2 : 20000 * (dLen + 3) * (dLen + 3) * (cSz + sumD1 + 2) ≤ (Lmax * Lmax * Lmax) * MP := by
      have hsq : (dLen + 3) * (dLen + 3) ≤ Lmax * Lmax := Nat.mul_le_mul hD_L hD_L
      have hc2 : cSz + sumD1 + 2 ≤ 2 * Lmax * M0 :=
        Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 4) _) h1
      have heq : ∀ a m : Nat, 20000 * (a * a) * (2 * a * m) = (a * a * a) * (40000 * m) :=
        fun a m => by ac_rfl
      calc 20000 * (dLen + 3) * (dLen + 3) * (cSz + sumD1 + 2)
          ≤ 20000 * (Lmax * Lmax) * (2 * Lmax * M0) := by
            rw [Nat.mul_assoc 20000]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 20000 hsq) hc2
        _ = (Lmax * Lmax * Lmax) * (40000 * M0) := heq Lmax M0
        _ ≤ (Lmax * Lmax * Lmax) * MP := Nat.mul_le_mul_left _ h40k
    have h3 : 90 * hSz + 500 * (cSz + sumD1 + 4) ≤ (Lmax * Lmax * Lmax) * MP := by
      have hmH : 90 * hSz ≤ 180 * Lmax * M0 := by
        have h1m : 90 * (2 * (gLen + 1) * M0) = 180 * (gLen + 1) * M0 := by
          rw [← Nat.mul_assoc 90, ← Nat.mul_assoc 90 2]
        exact Nat.le_trans (Nat.mul_le_mul_left 90 hH_sz) (Nat.le_trans (le_of_eq h1m)
          (Nat.mul_le_mul_right M0 (Nat.mul_le_mul_left 180 hG_L)))
      have hmC : 500 * (cSz + sumD1 + 4) ≤ 1000 * Lmax * M0 := by
        have h1m : 500 * (2 * Lmax * M0) = 1000 * Lmax * M0 := by
          rw [← Nat.mul_assoc 500, ← Nat.mul_assoc 500 2]
        exact Nat.le_trans (Nat.mul_le_mul_left 500 h1) (le_of_eq h1m)
      have h1200l : 90 * hSz + 500 * (cSz + sumD1 + 4) ≤ Lmax * (1200 * M0) := by
        calc 90 * hSz + 500 * (cSz + sumD1 + 4) ≤ 180 * Lmax * M0 + 1000 * Lmax * M0 :=
              Nat.add_le_add hmH hmC
          _ = (180 + 1000) * Lmax * M0 := by rw [Nat.add_mul, Nat.add_mul]
          _ ≤ 1200 * Lmax * M0 := Nat.mul_le_mul_right M0 (Nat.mul_le_mul_right Lmax (by decide))
          _ = Lmax * (1200 * M0) := by rw [Nat.mul_comm 1200 Lmax, Nat.mul_assoc]
      exact Nat.le_trans h1200l (Nat.mul_le_mul hLM h1200)
    have h1MP : B ^ eP₁ * S ≤ (Lmax * Lmax * Lmax) * MP :=
      Nat.le_trans hP1_M0 (Nat.le_trans hM0_MP (Nat.le_mul_of_pos_left MP hL3_pos))
    have heq3 : (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP =
        3 * (Lmax * Lmax * Lmax) * MP := by
      calc (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP
          = 3 * ((Lmax * Lmax * Lmax) * MP) := three_mul_self_eq _
        _ = 3 * (Lmax * Lmax * Lmax) * MP := (Nat.mul_assoc 3 _ MP).symm
    rw [← heq3, Nat.add_assoc (B ^ eP₁ * S + _)]
    exact Nat.add_le_add (Nat.add_le_add h1MP h2) h3
  have hunconsL_sz : B ^ eP₂ * S +
      20000 * (gLen + 3) * (gLen + 3) * (cSz + sumG2 + 2) +
      90 * d2Sz + 500 * (cSz + sumG2 + 4) ≤ 3 * (Lmax * Lmax * Lmax) * MP := by
    have h1 : cSz + sumG2 + 4 ≤ 2 * Lmax * M0 := by
      have h4 : 4 ≤ 4 * M0 := Nat.le_mul_of_pos_right 4 hM0_pos
      have h5l : 1 + gLen + 4 ≤ 2 * Lmax := by
        calc 1 + gLen + 4 = gLen + (1 + 4) := by rw [Nat.add_comm 1 gLen, Nat.add_assoc]
          _ ≤ max gLen dLen + (4 + 4) :=
              Nat.add_le_add (Nat.le_max_left gLen dLen) (by decide : 1 + 4 ≤ 4 + 4)
          _ = Lmax + 4 := (Nat.add_assoc _ 4 4).symm
          _ ≤ Lmax + Lmax := Nat.add_le_add_left (Nat.le_add_left 4 _) Lmax
          _ = 2 * Lmax := (Nat.two_mul Lmax).symm
      calc cSz + sumG2 + 4 ≤ M0 + gLen * M0 + 4 * M0 :=
            Nat.add_le_add (Nat.add_le_add hcSz hsumG2) h4
        _ = 1 * M0 + gLen * M0 + 4 * M0 := by rw [Nat.one_mul]
        _ = (1 + gLen + 4) * M0 := by rw [Nat.add_mul, Nat.add_mul]
        _ ≤ (2 * Lmax) * M0 := Nat.mul_le_mul_right M0 h5l
    have h2 : 20000 * (gLen + 3) * (gLen + 3) * (cSz + sumG2 + 2) ≤ (Lmax * Lmax * Lmax) * MP := by
      have hsq : (gLen + 3) * (gLen + 3) ≤ Lmax * Lmax := Nat.mul_le_mul hG_L3 hG_L3
      have hc2 : cSz + sumG2 + 2 ≤ 2 * Lmax * M0 :=
        Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 4) _) h1
      have heq : ∀ a m : Nat, 20000 * (a * a) * (2 * a * m) = (a * a * a) * (40000 * m) :=
        fun a m => by ac_rfl
      calc 20000 * (gLen + 3) * (gLen + 3) * (cSz + sumG2 + 2)
          ≤ 20000 * (Lmax * Lmax) * (2 * Lmax * M0) := by
            rw [Nat.mul_assoc 20000]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 20000 hsq) hc2
        _ = (Lmax * Lmax * Lmax) * (40000 * M0) := heq Lmax M0
        _ ≤ (Lmax * Lmax * Lmax) * MP := Nat.mul_le_mul_left _ h40k
    have h3 : 90 * d2Sz + 500 * (cSz + sumG2 + 4) ≤ (Lmax * Lmax * Lmax) * MP := by
      have hmD : 90 * d2Sz ≤ 180 * Lmax * M0 := by
        have h1m : 90 * (2 * (dLen + 1) * M0) = 180 * (dLen + 1) * M0 := by
          rw [← Nat.mul_assoc 90, ← Nat.mul_assoc 90 2]
        exact Nat.le_trans (Nat.mul_le_mul_left 90 hD2_sz) (Nat.le_trans (le_of_eq h1m)
          (Nat.mul_le_mul_right M0 (Nat.mul_le_mul_left 180 hD_L1)))
      have hmC : 500 * (cSz + sumG2 + 4) ≤ 1000 * Lmax * M0 := by
        have h1m : 500 * (2 * Lmax * M0) = 1000 * Lmax * M0 := by
          rw [← Nat.mul_assoc 500, ← Nat.mul_assoc 500 2]
        exact Nat.le_trans (Nat.mul_le_mul_left 500 h1) (le_of_eq h1m)
      have h1200l : 90 * d2Sz + 500 * (cSz + sumG2 + 4) ≤ Lmax * (1200 * M0) := by
        calc 90 * d2Sz + 500 * (cSz + sumG2 + 4) ≤ 180 * Lmax * M0 + 1000 * Lmax * M0 :=
              Nat.add_le_add hmD hmC
          _ = (180 + 1000) * Lmax * M0 := by rw [Nat.add_mul, Nat.add_mul]
          _ ≤ 1200 * Lmax * M0 := Nat.mul_le_mul_right M0 (Nat.mul_le_mul_right Lmax (by decide))
          _ = Lmax * (1200 * M0) := by rw [Nat.mul_comm 1200 Lmax, Nat.mul_assoc]
      exact Nat.le_trans h1200l (Nat.mul_le_mul hLM h1200)
    have h2MP : B ^ eP₂ * S ≤ (Lmax * Lmax * Lmax) * MP :=
      Nat.le_trans hP2_M0 (Nat.le_trans hM0_MP (Nat.le_mul_of_pos_left MP hL3_pos))
    have heq3 : (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP =
        3 * (Lmax * Lmax * Lmax) * MP := by
      calc (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP
          = 3 * ((Lmax * Lmax * Lmax) * MP) := three_mul_self_eq _
        _ = 3 * (Lmax * Lmax * Lmax) * MP := (Nat.mul_assoc 3 _ MP).symm
    rw [← heq3, Nat.add_assoc (B ^ eP₂ * S + _)]
    exact Nat.add_le_add (Nat.add_le_add h2MP h2) h3
  have hmid : 4 * cDAGRule * (hSz + cSz + d1Sz + d2Sz + diteSz) + 200 ≤
      (Lmax * Lmax * Lmax) * MP := by
    have hsum5 : hSz + cSz + d1Sz + d2Sz + diteSz ≤ 9 * Lmax * M0 := by
      have hH' : hSz ≤ 2 * Lmax * M0 :=
        Nat.le_trans hH_sz (Nat.mul_le_mul_right M0 (Nat.mul_le_mul_left 2 hG_L))
      have h1' : d1Sz ≤ 2 * Lmax * M0 :=
        Nat.le_trans hD1_sz (Nat.mul_le_mul_right M0 (Nat.mul_le_mul_left 2 hD_L1))
      have h2' : d2Sz ≤ 2 * Lmax * M0 :=
        Nat.le_trans hD2_sz (Nat.mul_le_mul_right M0 (Nat.mul_le_mul_left 2 hD_L1))
      have hi' : diteSz ≤ 2 * Lmax * M0 :=
        Nat.le_trans hDite_sz (Nat.mul_le_mul_right M0 (Nat.mul_le_mul_left 2 hD_L1))
      have hc' : cSz ≤ Lmax * M0 := Nat.le_trans hcSz (Nat.le_mul_of_pos_left M0 hL_pos)
      have hadd : 2 * Lmax * M0 + Lmax * M0 + 2 * Lmax * M0 + 2 * Lmax * M0 + 2 * Lmax * M0 =
          9 * Lmax * M0 := by
        calc 2 * Lmax * M0 + Lmax * M0 + 2 * Lmax * M0 + 2 * Lmax * M0 + 2 * Lmax * M0
            = 2 * (Lmax * M0) + (Lmax * M0) + 2 * (Lmax * M0) + 2 * (Lmax * M0) + 2 * (Lmax * M0) := by
                rw [Nat.mul_assoc 2 Lmax M0]
          _ = 9 * (Lmax * M0) := sum9_mul_eq (Lmax * M0)
          _ = 9 * Lmax * M0 := (Nat.mul_assoc 9 Lmax M0).symm
      rw [← hadd]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hH' hc') h1') h2') hi'
    have heq36 : 4 * cDAGRule * (9 * Lmax * M0) = Lmax * (36 * cDAGRule * M0) := by
      have h1 : ∀ c l m : Nat, 4 * c * (9 * l * m) = l * (36 * c * m) := fun c l m => by ac_rfl
      exact h1 cDAGRule Lmax M0
    have hmul : 4 * cDAGRule * (9 * Lmax * M0) + 200 ≤ Lmax * MP := by
      calc 4 * cDAGRule * (9 * Lmax * M0) + 200
          = Lmax * (36 * cDAGRule * M0) + 200 := by rw [heq36]
        _ ≤ Lmax * (36 * cDAGRule * M0) + Lmax * 200 :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left 200 hL_pos) _
        _ = Lmax * (36 * cDAGRule * M0 + 200) := (Nat.mul_add _ _ _).symm
        _ ≤ Lmax * MP := Nat.mul_le_mul_left Lmax h36c
    exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * cDAGRule) hsum5) 200)
      (Nat.le_trans hmul (Nat.mul_le_mul_right MP hLM))
  have hCg_mul : B ^ eCg_tot * S ≤ (Lmax * Lmax * Lmax) * MP :=
    Nat.le_trans hCg_MP (Nat.le_mul_of_pos_left MP hL3_pos)
  have h16 : 16 ≤ B ^ 4 := Nat.pow_le_pow_left hB 4
  have hfin : 3 * (Lmax * Lmax * Lmax) * MP + 3 * (Lmax * Lmax * Lmax) * MP +
      (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP ≤
      B ^ (E_mp + 3 * Lmax + 12) * S := by
    have h9 : 3 * (Lmax * Lmax * Lmax) * MP + 3 * (Lmax * Lmax * Lmax) * MP +
        (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP =
        9 * (Lmax * Lmax * Lmax) * MP := by
      calc 3 * (Lmax * Lmax * Lmax) * MP + 3 * (Lmax * Lmax * Lmax) * MP +
            (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP
          = 3 * ((Lmax * Lmax * Lmax) * MP) + 3 * ((Lmax * Lmax * Lmax) * MP) +
              (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP := by
              rw [Nat.mul_assoc 3 _ MP]
        _ = 9 * ((Lmax * Lmax * Lmax) * MP) := sum9_33111_eq _
        _ = 9 * (Lmax * Lmax * Lmax) * MP := (Nat.mul_assoc 9 _ MP).symm
    have h9_16 : 9 ≤ B ^ 4 := Nat.le_trans (by decide : 9 ≤ 16) h16
    have hexp : 4 + (E_mp + 3 * Lmax) = E_mp + 3 * Lmax + 4 := by omega
    calc 3 * (Lmax * Lmax * Lmax) * MP + 3 * (Lmax * Lmax * Lmax) * MP +
          (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP + (Lmax * Lmax * Lmax) * MP
        = 9 * (Lmax * Lmax * Lmax) * MP := h9
      _ ≤ B ^ 4 * B ^ (3 * Lmax) * MP := Nat.mul_le_mul_right MP (Nat.mul_le_mul h9_16 hL3)
      _ = B ^ (E_mp + 3 * Lmax + 4) * S := by
          dsimp only [MP]
          rw [Nat.mul_assoc (B ^ 4), ← Nat.mul_assoc (B ^ (3 * Lmax)), Nat.mul_comm (B ^ (3 * Lmax)),
            ← Nat.pow_add, ← Nat.mul_assoc (B ^ 4), ← Nat.pow_add, hexp]
      _ ≤ B ^ (E_mp + 3 * Lmax + 12) * S :=
          Nat.mul_le_mul_right S (Nat.pow_le_pow_right h1B
            (Nat.add_le_add_left (by decide : 4 ≤ 12) _))
  have hstep1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add hunconsR_sz hunconsL_sz) hCg_mul) hCg_mul) hmid
  rw [← Nat.add_assoc (_ + B ^ eCg_tot * S + B ^ eCg_tot * S)] at hstep1
  exact Nat.le_trans hstep1 hfin

/-- Combined cut-and-ITE witness compiler for `cutSigmaB0` and `cutSigmaB1`: combines two derivations
`Γ ⊢ c, Δ[w₁]` and `c, Γ ⊢ Δ[w₂]` into `Γ ⊢ Δ[w₂.ite c w₁]`. -/
private theorem bform_combine_cut_ite (Γ : List SigmaB0Form) (Δ : List SigmaB1Form)
    (cD₁ dC₁ eP₁ cW₁ dW₁ eW₁ cD₂ dC₂ eP₂ cW₂ dW₂ eW₂ cDc dCc eC : Nat) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm) (c : BForm)
        (w₁ w₂ : BFormWitList Δ),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E →
        c.bDepth ≤ D + cDc * (Nat.log2 B + 1) + dCc →
        c.bSize ≤ B ^ eC * S →
        BFormWitOk B (D + cW₁ * (Nat.log2 B + 1) + dW₁) eW₁ S ρ E Δ w₁ →
        BFormWitOk B (D + cW₂ * (Nat.log2 B + 1) + dW₂) eW₂ S ρ E Δ w₂ →
        D + cD₁ * (Nat.log2 B + 1) + dC₁ ≤ d →
        D + cD₂ * (Nat.log2 B + 1) + dC₂ ≤ d →
        DAGDerives d (B ^ eP₁ * S)
          (bSeqForm (Γ.map (bformTranslate ρ E)) (c :: bformTranslateS1List ρ E Δ w₁)) →
        DAGDerives d (B ^ eP₂ * S)
          (bSeqForm (c :: Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w₂)) →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ (BFormWitList.ite c Δ w₂ w₁) ∧
        DAGDerives d (B ^ eP * S)
          (bSeqForm (Γ.map (bformTranslate ρ E))
            (bformTranslateS1List ρ E Δ (BFormWitList.ite c Δ w₂ w₁))) := by
  obtain ⟨cCg, dCg, eCg, hCg⟩ := bform_s1_ite_congr Δ
  let cW_in := max cW₁ cW₂
  let dW_in := max dW₁ dW₂
  let eW_in := max eW₁ eW₂
  let cW := max cW_in cDc
  let dW := max dW_in dCc + 3
  let eW := max eW_in eC + 3
  let eB := max (max eP₁ eP₂) (max (max (bformListSizeExp Γ) (bformS1ListSizeExp Δ + eW)) eC)
  let eCg_tot := eCg + max eW_in eC + cDAGRulePow + 12
  let eP := max (max eB eCg_tot) (eB + cDAGRulePow + 5) + 3 * (max Γ.length Δ.length + 4) + 12
  let cD := max (max cD₁ cD₂) (max (max (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ))
    (cW_in + cDc + cCg)) cW_in)
  let dC := max (max dC₁ dC₂) (max (dW + max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) +
    Nat.log2 (max Γ.length Δ.length + 1) + 70) (dW_in + dCc + dCg + 70))
  refine ⟨cD, dC, eP, cW, dW, eW, fun B D S d hB hS ρ E c w₁ w₂ hρ hE hcD hcS hw₁ hw₂
      hd₁ hd₂ hder₁ hder₂ hd => ?_⟩
  let D_in := D + cW_in * (Nat.log2 B + 1) + dW_in
  have hw₁' : BFormWitOk B D_in eW_in S ρ E Δ w₁ :=
    hw₁.mono (by omega) (Nat.le_refl B)
      (by have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cW₁ cW₂)
          dsimp only [D_in, cW_in, dW_in]; omega)
      (Nat.le_max_left _ _) (Nat.le_refl S)
  have hw₂' : BFormWitOk B D_in eW_in S ρ E Δ w₂ :=
    hw₂.mono (by omega) (Nat.le_refl B)
      (by have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cW₁ cW₂)
          dsimp only [D_in, cW_in, dW_in]; omega)
      (Nat.le_max_right _ _) (Nat.le_refl S)
  have hcD' : c.bDepth ≤ D_in + (cDc * (Nat.log2 B + 1) + dCc) := by
    dsimp only [D_in]; omega
  have hwOut : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ
      (BFormWitList.ite c Δ w₂ w₁) := by
    have hD_m : D_in ≤ D + max cW_in cDc * (Nat.log2 B + 1) + max dW_in dCc := by
      have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cW_in cDc)
      dsimp only [D_in]; omega
    have hW₂m := hw₂'.mono (by omega) (Nat.le_refl B) hD_m (Nat.le_refl eW_in) (Nat.le_refl S)
    have hW₁m := hw₁'.mono (by omega) (Nat.le_refl B) hD_m (Nat.le_refl eW_in) (Nat.le_refl S)
    have hcDm : c.bDepth ≤ (D + max cW_in cDc * (Nat.log2 B + 1) + max dW_in dCc) + 0 := by
      have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cW_in cDc)
      omega
    have hite := BFormWitOk_ite hB hS hcDm hcS hW₂m hW₁m
    simpa only [cW, dW, eW, Nat.add_zero, Nat.add_assoc] using hite
  refine ⟨hwOut, ?_⟩
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ₁ := bformTranslateS1List ρ E Δ w₁
  let FΔ₂ := bformTranslateS1List ρ E Δ w₂
  let FΔ_ite := bformTranslateS1List ρ E Δ (BFormWitList.ite c Δ w₂ w₁)
  let H := bBigAnd FΓ
  have hDD_in : D ≤ D_in := by dsimp only [D_in]; omega
  have hDD_out : D ≤ D + cW * (Nat.log2 B + 1) + dW := by omega
  have h_mcW : (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ)) * (Nat.log2 B + 1) ≤
      cD * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right _ (by dsimp only [cD]; omega)
  have h_mcIn : (cW_in + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ)) * (Nat.log2 B + 1) ≤
      cD * (Nat.log2 B + 1) := by
    have : cW_in ≤ cW := Nat.le_max_left _ _
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h_mcW
  have h_mCg : (cW_in + cDc + cCg) * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right _ (by dsimp only [cD]; omega)
  have hcD_d : D_in + (cDc * (Nat.log2 B + 1) + dCc) + cCg * (Nat.log2 B + 1) + dCg ≤ d := by
    have hmul : (cW_in + cDc + cCg) * (Nat.log2 B + 1) =
        cW_in * (Nat.log2 B + 1) + cDc * (Nat.log2 B + 1) + cCg * (Nat.log2 B + 1) := by
      rw [Nat.add_mul, Nat.add_mul]
    dsimp only [D_in, dC] at hd h_mCg ⊢; omega
  have hbds_ite := bformS1_seq_bounds hB hS hρ hE hDD_out hwOut (Γ := Γ) (d := d) (eBase := eB)
    (by
      have hm : (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ)) * (Nat.log2 B + 1) =
          cW * (Nat.log2 B + 1) + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) :=
        Nat.add_mul _ _ _
      dsimp only [dC] at hd; omega)
    (by dsimp only [eB]; omega) (by dsimp only [eB]; omega)
  have hbds_1 := bformS1_seq_bounds hB hS hρ hE hDD_in hw₁' (Γ := Γ) (d := d) (eBase := eB)
    (by
      have hm : (cW_in + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ)) * (Nat.log2 B + 1) =
          cW_in * (Nat.log2 B + 1) + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) :=
        Nat.add_mul _ _ _
      dsimp only [D_in, dC, dW, dW_in] at hd ⊢; omega)
    (by dsimp only [eB]; omega) (by dsimp only [eB, eW, eW_in]; omega)
  have hbds_2 := bformS1_seq_bounds hB hS hρ hE hDD_in hw₂' (Γ := Γ) (d := d) (eBase := eB)
    (by
      have hm : (cW_in + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ)) * (Nat.log2 B + 1) =
          cW_in * (Nat.log2 B + 1) + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) :=
        Nat.add_mul _ _ _
      dsimp only [D_in, dC, dW, dW_in] at hd ⊢; omega)
    (by dsimp only [eB]; omega) (by dsimp only [eB, eW, eW_in]; omega)
  have hmcW_in : cW_in * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right _ (by dsimp only [cD]; omega)
  have hmcDc : cDc * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
    have : cDc ≤ cW_in + cDc + cCg := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ this) h_mCg
  have hcD_d2 : c.bDepth + 68 ≤ d := by dsimp only [dC] at hd; omega
  have hD_G_le : bMaxDepth FΓ ≤ D + bformListLogCoeff Γ * (Nat.log2 B + 1) + bformListDepthConst Γ :=
    bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ
  have hD_D1_le : bMaxDepth FΔ₁ ≤ D_in + bformS1ListLogCoeff Δ * (Nat.log2 B + 1) + bformS1ListDepthConst Δ :=
    bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD_in hw₁'
  have hD_D2_le : bMaxDepth FΔ₂ ≤ D_in + bformS1ListLogCoeff Δ * (Nat.log2 B + 1) + bformS1ListDepthConst Δ :=
    bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD_in hw₂'
  have hD_Dite_le : bMaxDepth FΔ_ite ≤
      D + cW * (Nat.log2 B + 1) + dW + bformS1ListLogCoeff Δ * (Nat.log2 B + 1) + bformS1ListDepthConst Δ := by
    have := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD_out hwOut; omega
  have hlogG_len : Nat.log2 FΓ.length ≤ Nat.log2 (max Γ.length Δ.length + 1) := by
    dsimp only [FΓ]; rw [List.length_map]; exact nat_log2_mono (by omega)
  have hlogG1_len : Nat.log2 (FΓ.length + 1) ≤ Nat.log2 (max Γ.length Δ.length + 1) := by
    dsimp only [FΓ]; rw [List.length_map]; exact nat_log2_mono (by omega)
  have hlogD_len : Nat.log2 (FΔ₁.length + 1) ≤ Nat.log2 (max Γ.length Δ.length + 1) := by
    dsimp only [FΔ₁]; rw [bformTranslateS1List_length]; exact nat_log2_mono (by omega)
  have hlD2_len : Nat.log2 FΔ₂.length ≤ Nat.log2 (max Γ.length Δ.length + 1) := by
    dsimp only [FΔ₂]; rw [bformTranslateS1List_length]; exact nat_log2_mono (by omega)
  have hlDite_len : Nat.log2 FΔ_ite.length ≤ Nat.log2 (max Γ.length Δ.length + 1) := by
    dsimp only [FΔ_ite]; rw [bformTranslateS1List_length]; exact nat_log2_mono (by omega)
  have hlD1_len : Nat.log2 FΔ₁.length ≤ Nat.log2 (max Γ.length Δ.length + 1) := by
    dsimp only [FΔ₁]; rw [bformTranslateS1List_length]; exact nat_log2_mono (by omega)
  have hmLG : bformListLogCoeff Γ * (Nat.log2 B + 1) ≤
      max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
  have hmLD : bformS1ListLogCoeff Δ * (Nat.log2 B + 1) ≤
      max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
  have hmCW : (cW * (Nat.log2 B + 1) + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1)) =
      (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ)) * (Nat.log2 B + 1) := (Nat.add_mul _ _ _).symm
  have hmCIn : (cW_in * (Nat.log2 B + 1) + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) * (Nat.log2 B + 1)) =
      (cW_in + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ)) * (Nat.log2 B + 1) := (Nat.add_mul _ _ _).symm
  have hD_G_sl : bMaxDepth FΓ + Nat.log2 (max Γ.length Δ.length + 1) + 70 ≤ d := by
    have h1 := Nat.le_max_left (bformListDepthConst Γ) (bformS1ListDepthConst Δ)
    have h2 : dW + max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) +
        Nat.log2 (max Γ.length Δ.length + 1) + 70 ≤ dC := by
      dsimp only [dC]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h3 : (cW * (Nat.log2 B + 1) + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) *
        (Nat.log2 B + 1)) ≤ cD * (Nat.log2 B + 1) := by rw [hmCW]; exact h_mcW
    have h4 : cW * (Nat.log2 B + 1) + bformListLogCoeff Γ * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) :=
      Nat.le_trans (Nat.add_le_add_left hmLG _) h3
    clear hCg h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂
      hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega
  have hD_D1_sl : bMaxDepth FΔ₁ + Nat.log2 (max Γ.length Δ.length + 1) + 70 ≤ d := by
    have h1 : dW_in + 3 ≤ dW := by dsimp only [dW]; exact Nat.add_le_add_right (Nat.le_max_left _ _) 3
    have h2 : dW + max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) +
        Nat.log2 (max Γ.length Δ.length + 1) + 70 ≤ dC := by
      dsimp only [dC]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h3 : cW_in * (Nat.log2 B + 1) + bformS1ListLogCoeff Δ * (Nat.log2 B + 1) ≤
        cD * (Nat.log2 B + 1) := by
      rw [← hmCIn] at h_mcIn; exact Nat.le_trans (Nat.add_le_add_left hmLD _) h_mcIn
    have h4 : bformS1ListDepthConst Δ ≤ max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) :=
      Nat.le_max_right _ _
    dsimp only [D_in] at hD_D1_le
    clear hCg h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂
      hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega
  have hD_D2_sl : bMaxDepth FΔ₂ + Nat.log2 (max Γ.length Δ.length + 1) + 70 ≤ d := by
    have h1 : dW_in + 3 ≤ dW := by dsimp only [dW]; exact Nat.add_le_add_right (Nat.le_max_left _ _) 3
    have h2 : dW + max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) +
        Nat.log2 (max Γ.length Δ.length + 1) + 70 ≤ dC := by
      dsimp only [dC]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h3 : cW_in * (Nat.log2 B + 1) + bformS1ListLogCoeff Δ * (Nat.log2 B + 1) ≤
        cD * (Nat.log2 B + 1) := by
      rw [← hmCIn] at h_mcIn; exact Nat.le_trans (Nat.add_le_add_left hmLD _) h_mcIn
    have h4 : bformS1ListDepthConst Δ ≤ max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) :=
      Nat.le_max_right _ _
    dsimp only [D_in] at hD_D2_le
    clear hCg h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂
      hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega
  have hD_Dite_sl : bMaxDepth FΔ_ite + Nat.log2 (max Γ.length Δ.length + 1) + 70 ≤ d := by
    have h2 : dW + max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) +
        Nat.log2 (max Γ.length Δ.length + 1) + 70 ≤ dC := by
      dsimp only [dC]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have h3 : cW * (Nat.log2 B + 1) + bformS1ListLogCoeff Δ * (Nat.log2 B + 1) ≤
        cD * (Nat.log2 B + 1) := by
      rw [← hmCW] at h_mcW; exact Nat.le_trans (Nat.add_le_add_left hmLD _) h_mcW
    have h4 : bformS1ListDepthConst Δ ≤ max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) :=
      Nat.le_max_right _ _
    clear hCg h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂
      hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega
  have hD_H : H.bDepth ≤ max (bMaxDepth FΓ) (bMaxDepth FΔ₁) + Nat.log2 FΓ.length + 2 := by
    have hdb := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hml := Nat.le_max_left (bMaxDepth FΓ) (bMaxDepth FΔ₁)
    dsimp only [H]; omega
  have hc_sl : c.bDepth + Nat.log2 (max Γ.length Δ.length + 1) + 32 ≤ d := by
    have h1 : cDc * (Nat.log2 B + 1) ≤ cW * (Nat.log2 B + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_max_right cW_in cDc)
    have h2 : cW * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
      have : cW ≤ cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) := Nat.le_add_right _ _
      exact Nat.le_trans (Nat.mul_le_mul_right _ this) h_mcW
    have h3 : dW + max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) +
        Nat.log2 (max Γ.length Δ.length + 1) + 70 ≤ dC := by
      dsimp only [dC]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    clear hCg h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂ hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega
  have hunconsR := dag_uncons_balOr_R hder₁ (by
    have hbH := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    dsimp only [FΓ, FΔ₁] at hbH hD_G_sl hD_D1_sl hlogG_len hlogD_len ⊢
    clear hCg h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂ hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega)
  have hunconsL := dag_uncons_bBigAnd_L hder₂ (by
    have hbD := bDepth_balOr_le FΔ₂ (bMaxDepth FΔ₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    dsimp only [FΓ, FΔ₂] at hbD hD_G_sl hD_D2_sl hlogG1_len hlD2_len ⊢
    clear hCg h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂ hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega)
  have hcT := hCg true B D D_in eW_in (cDc * (Nat.log2 B + 1) + dCc) eC S d hB hS hDD_in
    ρ E c w₂ w₁ hρ hE hcD' hcS hw₂' hw₁' hcD_d
  have hcF := hCg false B D D_in eW_in (cDc * (Nat.log2 B + 1) + dCc) eC S d hB hS hDD_in
    ρ E c w₂ w₁ hρ hE hcD' hcS hw₂' hw₁' hcD_d
  dsimp only [ite] at hcT hcF
  have hD_H2 : H.bDepth + 64 ≤ d := by
    have hbH := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    dsimp only [H]
    clear hCg hcT hcF h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂ hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega
  have hD_D1 : (balOr FΔ₁).bDepth + 64 ≤ d := by
    have hbD := bDepth_balOr_le FΔ₁ (bMaxDepth FΔ₁) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    clear hCg hcT hcF h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂ hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega
  have hD_D2 : (balOr FΔ₂).bDepth + 64 ≤ d := by
    have hbD := bDepth_balOr_le FΔ₂ (bMaxDepth FΔ₂) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    clear hCg hcT hcF h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂ hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega
  have hD_Dite : (balOr FΔ_ite).bDepth + 64 ≤ d := by
    have hbD := bDepth_balOr_le FΔ_ite (bMaxDepth FΔ_ite) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    clear hCg hcT hcF h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂ hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
    omega
  have hcut := dag_cut_ite_core hunconsR hunconsL hcT hcF (by
    dsimp only [H, FΓ, FΔ₁, FΔ₂, FΔ_ite] at hD_H2 hD_D1 hD_D2 hD_Dite ⊢
    clear hCg hcT hcF h_mCg hmCW hmCIn hd₁ hd₂ hder₁ hder₂ hw₁ hw₂ hw₁' hw₂' hwOut hbds_ite hbds_1 hbds_2
      hunconsR hunconsL
    omega)
  refine hcut.mono (Nat.le_refl d) ?_
  have hM0_pos : 1 ≤ B ^ eB * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hG_eq : 2 * (Γ.length + 1) * (B ^ eB * S) =
      2 * (Γ.length * (B ^ eB * S)) + 2 * (B ^ eB * S) := by
    rw [Nat.mul_assoc 2, Nat.add_mul, Nat.one_mul, Nat.mul_add]
  have hD_eq : 2 * (Δ.length + 1) * (B ^ eB * S) =
      2 * (Δ.length * (B ^ eB * S)) + 2 * (B ^ eB * S) := by
    rw [Nat.mul_assoc 2, Nat.add_mul, Nat.one_mul, Nat.mul_add]
  have hH_sz : H.bSize ≤ 2 * (Γ.length + 1) * (B ^ eB * S) := by
    have hsb := bSize_bBigAnd_le FΓ; have hG := hbds_1.2.2.2.1
    dsimp only [H, FΓ] at hsb ⊢; rw [hG_eq]; exact Nat.le_trans hsb (by omega)
  have hD1_sz : (balOr FΔ₁).bSize ≤ 2 * (Δ.length + 1) * (B ^ eB * S) := by
    have hsb := bSize_balOr_le FΔ₁; have hD := hbds_1.2.2.2.2.1
    dsimp only [FΔ₁] at hsb ⊢; rw [hD_eq]; exact Nat.le_trans hsb (by omega)
  have hD2_sz : (balOr FΔ₂).bSize ≤ 2 * (Δ.length + 1) * (B ^ eB * S) := by
    have hsb := bSize_balOr_le FΔ₂; have hD := hbds_2.2.2.2.2.1
    dsimp only [FΔ₂] at hsb ⊢; rw [hD_eq]; exact Nat.le_trans hsb (by omega)
  have hDite_sz : (balOr FΔ_ite).bSize ≤ 2 * (Δ.length + 1) * (B ^ eB * S) := by
    have hsb := bSize_balOr_le FΔ_ite; have hD := hbds_ite.2.2.2.2.1
    dsimp only [FΔ_ite] at hsb ⊢; rw [hD_eq]; exact Nat.le_trans hsb (by omega)
  have hcSz : c.bSize ≤ B ^ eB * S :=
    Nat.le_trans hcS (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have hlen1 : FΔ₁.length = Δ.length := by dsimp only [FΔ₁]; exact bformTranslateS1List_length ρ E Δ w₁
  have hlen2 : FΓ.length = Γ.length := by dsimp only [FΓ]; exact List.length_map _
  rw [hlen1, hlen2]
  exact bform_combine_cut_ite_size_arith (eB := eB) (eCg_tot := eCg_tot) (eP₁ := eP₁) (eP₂ := eP₂)
    hB hS (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    hcSz hH_sz hD1_sz hD2_sz hDite_sz hbds_1.2.2.2.2.1 hbds_2.2.2.2.1

/-- Exponential domination `k ≤ B ^ k` and `k ^ 3 ≤ B ^ (3 * k)` for `2 ≤ B`. -/
private theorem le_pow_cube {B : Nat} (hB : 2 ≤ B) (k : Nat) :
    k ≤ B ^ k ∧ k * k * k ≤ B ^ (3 * k) := by
  have hk : k ≤ 2 ^ k := by
    induction k with
    | zero => decide
    | succ n ih => have h2 : 1 ≤ 2 ^ n := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega
  have h1 := Nat.le_trans hk (Nat.pow_le_pow_left hB k)
  refine ⟨h1, ?_⟩
  rw [show 3 * k = k + k + k by omega, Nat.pow_add, Nat.pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1

/-- Lift a budgeted `bSeqForm [] [headF]` derivation to
`bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E (δ :: Δ) w)` whenever `headF`
is a member of the translated succedent list. -/
private theorem bformS1_struct_from_single {B D D_W eW S d eBase Lmax : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hDD : D ≤ D_W)
    {ρ : Nat → Nat} {E : Nat → List BForm} (hρ : ∀ y, ρ y ≤ B) (hE : BFormEnvBounded B D S E)
    {Γ : List SigmaB0Form} {δ : SigmaB1Form} {Δ : List SigmaB1Form} {w : BFormWitList (δ :: Δ)}
    (hw : BFormWitOk B D_W eW S ρ E (δ :: Δ) w)
    {headF : BForm} (hHead : headF ∈ bformTranslateS1List ρ E (δ :: Δ) w)
    (hLmax : Γ.length + Δ.length + 7 ≤ Lmax)
    (heG : bformListSizeExp Γ ≤ eBase) (heD : bformS1ListSizeExp (δ :: Δ) + eW ≤ eBase)
    (hcD : D_W + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (δ :: Δ)) * (Nat.log2 B + 1) +
      max (bformListDepthConst Γ) (bformS1ListDepthConst (δ :: Δ)) + Nat.log2 Lmax + 30 ≤ d)
    (hsingle : DAGDerives d (B ^ eBase * S + 4) (bSeqForm [] [headF])) :
    DAGDerives d (B ^ (eBase + 3 * Lmax + 16) * S)
      (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E (δ :: Δ) w)) := by
  have hbds := bformS1_seq_bounds hB hS hρ hE hDD hw (Γ := Γ) (d := d) (eBase := eBase)
    (by
      have hlogL : Nat.log2 (max Γ.length (δ :: Δ).length + 1) ≤ Nat.log2 Lmax :=
        nat_log2_mono (by rw [List.length_cons]; omega)
      omega) heG heD
  have hst := dag_struct (Γ₂ := Γ.map (bformTranslate ρ E))
    (Δ₂ := bformTranslateS1List ρ E (δ :: Δ) w) hsingle (fun _ h => by cases h)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hHead)
    (by
      have h1 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ
      have h2 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hw
      have hmG := Nat.mul_le_mul_right (Nat.log2 B + 1)
        (Nat.le_max_left (bformListLogCoeff Γ) (bformS1ListLogCoeff (δ :: Δ)))
      have hmD := Nat.mul_le_mul_right (Nat.log2 B + 1)
        (Nat.le_max_right (bformListLogCoeff Γ) (bformS1ListLogCoeff (δ :: Δ)))
      have hc0 : headF.bDepth ≤ bMaxDepth (bformTranslateS1List ρ E (δ :: Δ) w) :=
        bDepth_le_bMaxDepth_of_mem hHead
      have hlogG : Nat.log2 (Γ.map (bformTranslate ρ E)).length ≤ Nat.log2 Lmax := by
        rw [List.length_map]; exact nat_log2_mono (by omega)
      have hlogD : Nat.log2 (bformTranslateS1List ρ E (δ :: Δ) w).length ≤ Nat.log2 Lmax := by
        rw [bformTranslateS1List_length]; exact nat_log2_mono (by rw [List.length_cons]; omega)
      have hb0 : bMaxDepth ([] : List BForm) = 0 := rfl
      have hb1 : bMaxDepth [headF] = headF.bDepth := by simp [bMaxDepth]
      have hl0 : ([] : List BForm).length = 0 := rfl
      have hl1 : ([headF] : List BForm).length = 1 := rfl
      have hz0 : Nat.log2 0 = 0 := rfl
      have hz1 : Nat.log2 1 = 0 := rfl
      rw [hb0, hb1, hl0, hl1, hz0, hz1]
      omega)
  refine hst.mono (Nat.le_refl d) ?_
  let M := B ^ eBase * S
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hHead_M : headF.bSize ≤ (Δ.length + 1) * M := by
    simpa only [List.length_cons] using Nat.le_trans (bSize_le_bSumSize_of_mem hHead) hbds.2.2.2.2.1
  have hlenEq : ([] : List BForm).length + (Γ.map (bformTranslate ρ E)).length +
      ([headF] : List BForm).length + (bformTranslateS1List ρ E (δ :: Δ) w).length + 4 ≤ Lmax := by
    simp only [List.length_nil, List.length_map, bformTranslateS1List_length, List.length_cons]
    omega
  have hS_le : bSumSize ([] : List BForm) + bSumSize (Γ.map (bformTranslate ρ E)) +
      bSumSize [headF] + bSumSize (bformTranslateS1List ρ E (δ :: Δ) w) + 4 ≤ 2 * Lmax * M := by
    have h1 : bSumSize (Γ.map (bformTranslate ρ E)) ≤ Γ.length * M := hbds.2.2.2.1
    have h2 : bSumSize (bformTranslateS1List ρ E (δ :: Δ) w) ≤ (Δ.length + 1) * M := by
      simpa only [List.length_cons] using hbds.2.2.2.2.1
    have h0 : bSumSize ([] : List BForm) = 0 := rfl
    have hsing : bSumSize [headF] = headF.bSize := by simp [bSumSize]
    have h4M : 4 ≤ 4 * M := Nat.le_mul_of_pos_right 4 hM_pos
    have hm := Nat.mul_le_mul_right M (by omega : Γ.length + (Δ.length + 1) + (Δ.length + 1) + 4 ≤ 2 * Lmax)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hm
    omega
  have ⟨_, hL3⟩ := le_pow_cube hB Lmax
  have h8005 : 8005 ≤ B ^ 13 := Nat.le_trans (by decide : 8005 ≤ 2 ^ 13) (Nat.pow_le_pow_left hB 13)
  have hL3_pos : 1 ≤ Lmax * Lmax * Lmax := by
    have hp : 1 ≤ Lmax := by omega
    exact Nat.mul_pos (Nat.mul_pos hp hp) hp
  have htot1 : B ^ eBase * S + 4 ≤ 5 * (Lmax * Lmax * Lmax) * M := by
    have h4M : 4 ≤ 4 * (Lmax * Lmax * Lmax) * M := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right 4 (Nat.mul_pos hL3_pos hM_pos)
    have h1M : M ≤ 1 * (Lmax * Lmax * Lmax) * M := by
      rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left M hL3_pos
    calc B ^ eBase * S + 4 = M + 4 := rfl
      _ ≤ 1 * (Lmax * Lmax * Lmax) * M + 4 * (Lmax * Lmax * Lmax) * M := Nat.add_le_add h1M h4M
      _ = 5 * (Lmax * Lmax * Lmax) * M := by rw [← Nat.add_mul, ← Nat.add_mul]
  calc _ ≤ 5 * (Lmax * Lmax * Lmax) * M + 4000 * Lmax * Lmax * (2 * Lmax * M) :=
        Nat.add_le_add htot1 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hlenEq) hlenEq) hS_le)
    _ = 8005 * (Lmax * Lmax * Lmax) * M := by
        have heq : 4000 * Lmax * Lmax * (2 * Lmax * M) = 8000 * (Lmax * Lmax * Lmax) * M := by ac_rfl
        rw [heq, ← Nat.add_mul, ← Nat.add_mul]
    _ ≤ B ^ 13 * B ^ (3 * Lmax) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul h8005 hL3)
    _ ≤ B ^ (eBase + 3 * Lmax + 16) * S := by
        dsimp only [M]; rw [← Nat.mul_assoc (B ^ 13 * B ^ (3 * Lmax)), ← Nat.pow_add, ← Nat.pow_add]
        exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))

/-- Pure-`Nat` size-bound algebra for `bformS1_dag_struct`. -/
private theorem bformS1_dag_struct_size_arith {B S eP₀ eB Ltot sSum : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hLtot : 4 ≤ Ltot)
    (heP : eP₀ ≤ eB) (hS_le : sSum + 4 ≤ Ltot * (B ^ eB * S)) :
    B ^ eP₀ * S + 4000 * Ltot * Ltot * (sSum + 4) ≤ B ^ (eB + 3 * Ltot + 16) * S := by
  let M := B ^ eB * S
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hLenB : Ltot ≤ B ^ Ltot := (le_pow_cube hB Ltot).1
  have hL3 : Ltot * Ltot * Ltot ≤ B ^ (3 * Ltot) := by
    rw [show 3 * Ltot = Ltot + Ltot + Ltot by omega, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hLenB hLenB) hLenB
  have hP0_M : B ^ eP₀ * S ≤ M := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heP)
  have h4001 : 4001 ≤ B ^ 12 := Nat.le_trans (by decide : 4001 ≤ 2 ^ 12) (Nat.pow_le_pow_left hB 12)
  have hL1_pos : 1 ≤ Ltot * Ltot * Ltot := by
    have hp : 1 ≤ Ltot := by omega
    exact Nat.mul_pos (Nat.mul_pos hp hp) hp
  have hmul : 4000 * Ltot * Ltot * (sSum + 4) ≤ 4000 * (Ltot * Ltot * Ltot) * M := by
    have h2 : 4000 * Ltot * Ltot * (Ltot * M) = 4000 * (Ltot * Ltot * Ltot) * M := by ac_rfl
    exact Nat.le_trans (Nat.mul_le_mul_left _ hS_le) (Nat.le_of_eq h2)
  have h1 : B ^ eP₀ * S ≤ 1 * (Ltot * Ltot * Ltot) * M := by
    rw [Nat.one_mul]; exact Nat.le_trans hP0_M (Nat.le_mul_of_pos_left M hL1_pos)
  calc B ^ eP₀ * S + 4000 * Ltot * Ltot * (sSum + 4)
      ≤ 1 * (Ltot * Ltot * Ltot) * M + 4000 * (Ltot * Ltot * Ltot) * M := Nat.add_le_add h1 hmul
    _ = 4001 * (Ltot * Ltot * Ltot) * M := by rw [← Nat.add_mul, ← Nat.add_mul]
    _ ≤ B ^ 12 * B ^ (3 * Ltot) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul h4001 hL3)
    _ ≤ B ^ (eB + 3 * Ltot + 16) * S := by
        dsimp only [M]
        rw [← Nat.mul_assoc (B ^ 12 * B ^ (3 * Ltot)), ← Nat.pow_add, ← Nat.pow_add]
        exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))

/-- Structural weakening/contraction/exchange combiner on `bSeqForm (Γ.map _) (bformTranslateS1List _ _)`. -/
private theorem bformS1_dag_struct (L : List (Nat × NumTerm)) {Γ₁ Γ₂ : List SigmaB0Form}
    {Δ₁ Δ₂ : List SigmaB1Form} (cD₀ dC₀ eP₀ cW₀ dW₀ eW₀ : Nat)
    (h : ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD₀ * (Nat.log2 B + 1) + dC₀ ≤ d →
        ∃ w₁ : BFormWitList Δ₁,
          BFormWitOk B (D + cW₀ * (Nat.log2 B + 1) + dW₀) eW₀ S ρ E Δ₁ w₁ ∧
          DAGDerives d (B ^ eP₀ * S)
            (bSeqForm (Γ₁.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ₁ w₁)))
    (hG : ∀ φ ∈ Γ₁, φ ∈ Γ₂)
    (hD : ∀ (B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (E : Nat → List BForm) (w₁ : BFormWitList Δ₁),
      BFormWitOk B (D + cW₀ * (Nat.log2 B + 1) + dW₀) eW₀ S ρ E Δ₁ w₁ →
      ∃ w₂ : BFormWitList Δ₂,
        BFormWitOk B (D + cW₀ * (Nat.log2 B + 1) + dW₀) eW₀ S ρ E Δ₂ w₂ ∧
        ∀ f ∈ bformTranslateS1List ρ E Δ₁ w₁, f ∈ bformTranslateS1List ρ E Δ₂ w₂) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w₂ : BFormWitList Δ₂,
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ₂ w₂ ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ₂.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ₂ w₂)) := by
  let Ltot := Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 4
  let eB := max eP₀ (max (max (bformListSizeExp Γ₁) (bformListSizeExp Γ₂))
    (max (bformS1ListSizeExp Δ₁ + eW₀) (bformS1ListSizeExp Δ₂ + eW₀)))
  let cD := max cD₀ (cW₀ + max (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
    (max (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂)))
  let dC := max dC₀ (dW₀ + max (max (bformListDepthConst Γ₁) (bformListDepthConst Γ₂))
    (max (bformS1ListDepthConst Δ₁) (bformS1ListDepthConst Δ₂)) + Nat.log2 Ltot + 30)
  let eP := eB + 3 * Ltot + 16
  refine ⟨cD, dC, eP, cW₀, dW₀, eW₀, fun B D S d hB hS ρ E hρ hE hLen hd => ?_⟩
  have hd0 : D + cD₀ * (Nat.log2 B + 1) + dC₀ ≤ d := by
    have hm : cD₀ * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
      dsimp only [cD]; exact Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cD₀ _)
    have hdC : dC₀ ≤ dC := by dsimp only [dC]; exact Nat.le_max_left _ _
    clear h hD
    omega
  obtain ⟨w₁, hw₁, hder⟩ := h B D S d hB hS ρ E hρ hE hLen hd0
  obtain ⟨w₂, hw₂, hmemD⟩ := hD B D S hB hS ρ E w₁ hw₁
  refine ⟨w₂, hw₂, ?_⟩
  have hDD : D ≤ D + cW₀ * (Nat.log2 B + 1) + dW₀ := by omega
  have hb1 := bformS1_seq_bounds hB hS hρ hE hDD hw₁ (Γ := Γ₁) (d := d) (eBase := eB)
    (by
      have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) (by
        dsimp only [cD]
        exact Nat.le_max_right cD₀ _ : cW₀ + max (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
          (max (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂)) ≤ cD)
      have hm2 : cW₀ + max (bformListLogCoeff Γ₁) (bformS1ListLogCoeff Δ₁) ≤
          cW₀ + max (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
            (max (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂)) := by omega
      have hml := Nat.mul_le_mul_right (Nat.log2 B + 1) hm2
      rw [Nat.add_mul] at hml
      have hlogL : Nat.log2 (max Γ₁.length Δ₁.length + 1) ≤ Nat.log2 Ltot :=
        nat_log2_mono (by dsimp only [Ltot]; omega)
      have hdC : dW₀ + max (max (bformListDepthConst Γ₁) (bformListDepthConst Γ₂))
          (max (bformS1ListDepthConst Δ₁) (bformS1ListDepthConst Δ₂)) + Nat.log2 Ltot + 30 ≤ dC := by
        dsimp only [dC]; exact Nat.le_max_right _ _
      clear h hD hder hw₁ hw₂ hmemD
      omega)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hb2 := bformS1_seq_bounds hB hS hρ hE hDD hw₂ (Γ := Γ₂) (d := d) (eBase := eB)
    (by
      have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) (by
        dsimp only [cD]
        exact Nat.le_max_right cD₀ _ : cW₀ + max (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
          (max (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂)) ≤ cD)
      have hm2 : cW₀ + max (bformListLogCoeff Γ₂) (bformS1ListLogCoeff Δ₂) ≤
          cW₀ + max (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
            (max (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂)) := by omega
      have hml := Nat.mul_le_mul_right (Nat.log2 B + 1) hm2
      rw [Nat.add_mul] at hml
      have hlogL : Nat.log2 (max Γ₂.length Δ₂.length + 1) ≤ Nat.log2 Ltot :=
        nat_log2_mono (by dsimp only [Ltot]; omega)
      have hdC : dW₀ + max (max (bformListDepthConst Γ₁) (bformListDepthConst Γ₂))
          (max (bformS1ListDepthConst Δ₁) (bformS1ListDepthConst Δ₂)) + Nat.log2 Ltot + 30 ≤ dC := by
        dsimp only [dC]; exact Nat.le_max_right _ _
      clear h hD hder hw₁ hw₂ hmemD hb1
      omega)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hmemG : ∀ f ∈ Γ₁.map (bformTranslate ρ E), f ∈ Γ₂.map (bformTranslate ρ E) := by
    intro f hf
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hf
    exact List.mem_map_of_mem (hG φ hφ)
  have hlogG1 : Nat.log2 (Γ₁.map (bformTranslate ρ E)).length ≤ Nat.log2 Ltot := by
    rw [List.length_map]; exact nat_log2_mono (by dsimp only [Ltot]; omega)
  have hlogG2 : Nat.log2 (Γ₂.map (bformTranslate ρ E)).length ≤ Nat.log2 Ltot := by
    rw [List.length_map]; exact nat_log2_mono (by dsimp only [Ltot]; omega)
  have hlogD1 : Nat.log2 (bformTranslateS1List ρ E Δ₁ w₁).length ≤ Nat.log2 Ltot := by
    rw [bformTranslateS1List_length]; exact nat_log2_mono (by dsimp only [Ltot]; omega)
  have hlogD2 : Nat.log2 (bformTranslateS1List ρ E Δ₂ w₂).length ≤ Nat.log2 Ltot := by
    rw [bformTranslateS1List_length]; exact nat_log2_mono (by dsimp only [Ltot]; omega)
  have hst := dag_struct hder hmemG hmemD (by
    have h1 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ₁
    have h2 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ₂
    have h3 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hw₁
    have h4 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hw₂
    have hm_cD : (cW₀ + max (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
        (max (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂))) * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) :=
      Nat.mul_le_mul_right (Nat.log2 B + 1) (by dsimp only [cD]; exact Nat.le_max_right _ _)
    rw [Nat.add_mul] at hm_cD
    have hml1 := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (Nat.le_max_left (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
    have hml2 := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (Nat.le_max_right (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
    have hml3 := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (Nat.le_max_left (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂))
    have hml4 := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (Nat.le_max_right (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂))
    have hml12 := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (Nat.le_max_left (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
        (max (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂)))
    have hml34 := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (Nat.le_max_right (max (bformListLogCoeff Γ₁) (bformListLogCoeff Γ₂))
        (max (bformS1ListLogCoeff Δ₁) (bformS1ListLogCoeff Δ₂)))
    have hdC : dW₀ + max (max (bformListDepthConst Γ₁) (bformListDepthConst Γ₂))
        (max (bformS1ListDepthConst Δ₁) (bformS1ListDepthConst Δ₂)) + Nat.log2 Ltot + 30 ≤ dC := by
      dsimp only [dC]; exact Nat.le_max_right _ _
    clear h hD hder hw₁ hw₂ hmemD hmemG hb1 hb2
    omega)
  refine hst.mono (Nat.le_refl d) ?_
  have hlenEq : (Γ₁.map (bformTranslate ρ E)).length + (Γ₂.map (bformTranslate ρ E)).length +
      (bformTranslateS1List ρ E Δ₁ w₁).length + (bformTranslateS1List ρ E Δ₂ w₂).length + 4 = Ltot := by
    simp only [List.length_map, bformTranslateS1List_length, Ltot]
  have hS_le : bSumSize (Γ₁.map (bformTranslate ρ E)) + bSumSize (Γ₂.map (bformTranslate ρ E)) +
      bSumSize (bformTranslateS1List ρ E Δ₁ w₁) + bSumSize (bformTranslateS1List ρ E Δ₂ w₂) + 4 ≤
      Ltot * (B ^ eB * S) := by
    have ha := hb1.2.2.2.1; have hb := hb2.2.2.2.1
    have hc := hb1.2.2.2.2.1; have hd' := hb2.2.2.2.2.1
    have h4M : 4 ≤ 4 * (B ^ eB * S) := Nat.le_mul_of_pos_right 4 (Nat.mul_pos (Nat.pow_pos (by omega)) hS)
    have hsum : Γ₁.length * (B ^ eB * S) + Γ₂.length * (B ^ eB * S) + Δ₁.length * (B ^ eB * S) +
        Δ₂.length * (B ^ eB * S) + 4 * (B ^ eB * S) = Ltot * (B ^ eB * S) := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    clear h hD hst hder hw₁ hw₂ hmemD hmemG hb1 hb2
    omega
  clear h hD hst hder hw₁ hw₂ hmemD hmemG hb1 hb2
  rw [hlenEq]
  dsimp only [eP]
  exact bformS1_dag_struct_size_arith hB hS (by dsimp only [Ltot]; omega)
    (by dsimp only [eB]; exact Nat.le_max_left _ _) hS_le

/-- Every leaf sum `bSumSize l` is bounded by the balanced disjunction size `(balOr l).bSize`. -/
private theorem bSumSize_le_bSize_balOr : ∀ (l : List BForm), bSumSize l ≤ (balOr l).bSize
  | [] => by simp [balOr, bSumSize, BForm.bSize]
  | [a] => by simp [balOr, bSumSize]
  | a :: b :: t => by
      have hlt1 : ((a :: b :: t).take ((a :: b :: t).length / 2)).length < (a :: b :: t).length := by
        simp only [List.length_take, List.length_cons]; omega
      have hlt2 : ((a :: b :: t).drop ((a :: b :: t).length / 2)).length < (a :: b :: t).length := by
        simp only [List.length_drop, List.length_cons]; omega
      have ih1 := bSumSize_le_bSize_balOr ((a :: b :: t).take ((a :: b :: t).length / 2))
      have ih2 := bSumSize_le_bSize_balOr ((a :: b :: t).drop ((a :: b :: t).length / 2))
      have heq : (balOr (a :: b :: t)).bSize =
          (balOr ((a :: b :: t).take ((a :: b :: t).length / 2))).bSize +
            (balOr ((a :: b :: t).drop ((a :: b :: t).length / 2))).bSize + 1 := by
        rw [balOr.eq_def]; rfl
      have hsum : bSumSize (a :: b :: t) =
          bSumSize ((a :: b :: t).take ((a :: b :: t).length / 2)) +
            bSumSize ((a :: b :: t).drop ((a :: b :: t).length / 2)) := by
        conv_lhs => rw [← List.take_append_drop ((a :: b :: t).length / 2) (a :: b :: t)]
        exact bSumSize_append _ _
      omega
termination_by l => l.length

/-- Pure-`Nat` size arithmetic for `dag_seq_replace_headR`. -/
private theorem dag_seq_replace_headR_arith {s₁ s₂ k A B sumD H B_or mp₁ mp₂ : Nat}
    (hcDAG : 2000 ≤ cDAGRule) (hA : 1 ≤ A) (hB : 1 ≤ B) (hH : 1 ≤ H) (hsumD : sumD ≤ B_or)
    (hmp₁ : mp₁ ≤ 4 * (H + A + B + B_or) + 10) (hmp₂ : mp₂ ≤ 4 * (H + A + B + B_or) + 10) :
    cDAGRule * (H + A + B + B_or) +
        (s₁ + 20000 * (k + 3) * (k + 3) * (A + sumD + 2) + 90 * H + 500 * (A + sumD + 4)) + mp₁ + s₂ + mp₂ +
      20000 * (k + 3) * (k + 3) * (B + sumD + 2) + 90 * H + 500 * (B + sumD + 4) ≤
    s₁ + s₂ + 40000 * (k + 3) * (k + 3) * (A + B + sumD + 4) +
      200 * H + 2 * cDAGRule * (H + A + B + B_or) + 1200 := by
  have hcMul : 2000 * (H + A + B + B_or) ≤ cDAGRule * (H + A + B + B_or) :=
    Nat.mul_le_mul_right _ hcDAG
  have h1 : 20000 * (k + 3) * (k + 3) * (A + sumD + 2) +
      20000 * (k + 3) * (k + 3) * (B + sumD + 2) =
      20000 * ((k + 3) * (k + 3)) * (A + B + (sumD + sumD) + 4) := by
    rw [Nat.mul_assoc 20000 (k + 3), ← Nat.mul_add]
    congr 1; omega
  have h2 : 20000 * ((k + 3) * (k + 3)) * (A + B + (sumD + sumD) + 4) ≤
      40000 * (k + 3) * (k + 3) * (A + B + sumD + 4) := by
    have h40 : 40000 * (k + 3) * (k + 3) * (A + B + sumD + 4) =
        20000 * ((k + 3) * (k + 3)) * (2 * (A + B + sumD + 4)) := by
      calc 40000 * (k + 3) * (k + 3) * (A + B + sumD + 4)
          = 2 * 20000 * (k + 3) * (k + 3) * (A + B + sumD + 4) := rfl
        _ = 20000 * ((k + 3) * (k + 3)) * (2 * (A + B + sumD + 4)) := by ac_rfl
    rw [h40]; exact Nat.mul_le_mul_left _ (by omega)
  have h500 : 90 * H + 90 * H + 500 * (A + sumD + 4) + 500 * (B + sumD + 4) + (mp₁ + mp₂) ≤
      200 * H + 2000 * (H + A + B + B_or) + 1200 := by
    clear hcMul h1 h2; omega
  have h500c : 90 * H + 90 * H + 500 * (A + sumD + 4) + 500 * (B + sumD + 4) + (mp₁ + mp₂) ≤
      200 * H + cDAGRule * (H + A + B + B_or) + 1200 :=
    Nat.le_trans h500 (Nat.add_le_add_right (Nat.add_le_add_left hcMul _) 1200)
  have hmain := Nat.add_le_add h2 h500c
  rw [← h1] at hmain
  have hL : cDAGRule * (H + A + B + B_or) +
        (s₁ + 20000 * (k + 3) * (k + 3) * (A + sumD + 2) + 90 * H + 500 * (A + sumD + 4)) + mp₁ + s₂ + mp₂ +
      20000 * (k + 3) * (k + 3) * (B + sumD + 2) + 90 * H + 500 * (B + sumD + 4) =
      s₁ + s₂ + cDAGRule * (H + A + B + B_or) +
        (20000 * (k + 3) * (k + 3) * (A + sumD + 2) + 20000 * (k + 3) * (k + 3) * (B + sumD + 2) +
          (90 * H + 90 * H + 500 * (A + sumD + 4) + 500 * (B + sumD + 4) + (mp₁ + mp₂))) := by
    ac_rfl
  have hR : s₁ + s₂ + 40000 * (k + 3) * (k + 3) * (A + B + sumD + 4) +
      200 * H + 2 * cDAGRule * (H + A + B + B_or) + 1200 =
      s₁ + s₂ + cDAGRule * (H + A + B + B_or) +
        (40000 * (k + 3) * (k + 3) * (A + B + sumD + 4) +
          (200 * H + cDAGRule * (H + A + B + B_or) + 1200)) := by
    rw [Nat.mul_assoc 2, Nat.two_mul]
    ac_rfl
  rw [hL, hR]
  exact Nat.add_le_add_left hmain _

/-- Replace the head succedent formula along an equivalence `A ↔ B`. -/
private theorem dag_seq_replace_headR {d s₁ s₂ : Nat} {Γ : List BForm} {A B : BForm} {Δ : List BForm}
    (hseq : DAGDerives d s₁ (bSeqForm Γ (A :: Δ)))
    (hiff : DAGDerives d s₂ (A.iff B))
    (hd : max (bBigAnd Γ).bDepth (max (max A.bDepth B.bDepth) (bMaxDepth Δ) +
      Nat.log2 (Δ.length + 1) + 2) + 64 ≤ d) :
    DAGDerives d (s₁ + s₂ + 40000 * (Δ.length + 3) * (Δ.length + 3) * (A.bSize + B.bSize + bSumSize Δ + 4) +
        200 * (bBigAnd Γ).bSize + 2 * cDAGRule * ((bBigAnd Γ).bSize + A.bSize + B.bSize + (balOr Δ).bSize) +
        1200)
      (bSeqForm Γ (B :: Δ)) := by
  have hD_D := bDepth_balOr_le Δ (bMaxDepth Δ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
  have hlog_sub : Nat.log2 Δ.length ≤ Nat.log2 (Δ.length + 1) := nat_log2_mono (Nat.le_succ _)
  have hu := dag_uncons_balOr_R hseq (by omega)
  let s0 : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 3)))
    (.imp (.iff (.atom 1) (.atom 2)) (.imp (.atom 0) (.or (.atom 2) (.atom 3))))
  have hbD : ∀ φ ∈ [bBigAnd Γ, A, B, balOr Δ],
      φ.bDepth ≤ max (max (bBigAnd Γ).bDepth A.bDepth) (max B.bDepth (balOr Δ).bDepth) := by
    intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl <;> omega
  have hbS : ∀ φ ∈ [bBigAnd Γ, A, B, balOr Δ],
      φ.bSize ≤ (bBigAnd Γ).bSize + A.bSize + B.bSize + (balOr Δ).bSize := by
    intro φ hφ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl <;> omega
  have hS : 1 ≤ (bBigAnd Γ).bSize + A.bSize + B.bSize + (balOr Δ).bSize := by
    have := (bBigAnd Γ).bSize_pos; omega
  have ht := dag_rule4 s0 rfl (by decide) (by decide) (by decide) [bBigAnd Γ, A, B, balOr Δ]
    (max (max (bBigAnd Γ).bDepth A.bDepth) (max B.bDepth (balOr Δ).bDepth))
    ((bBigAnd Γ).bSize + A.bSize + B.bSize + (balOr Δ).bSize) d hS
    hbD hbS (by omega)
  change DAGDerives d _ (.imp (.imp (bBigAnd Γ) (.or A (balOr Δ)))
    (.imp (A.iff B) (.imp (bBigAnd Γ) (.or B (balOr Δ))))) at ht
  have hmid := (ht.mp hu).mp hiff
  have hc := dag_cons_balOr_R hmid (by omega)
  refine hc.mono (Nat.le_refl d) ?_
  have hmp1 : (BForm.imp (A.iff B) (.imp (bBigAnd Γ) (.or B (balOr Δ)))).bSize ≤
      4 * ((bBigAnd Γ).bSize + A.bSize + B.bSize + (balOr Δ).bSize) + 10 := by
    simp only [BForm.bSize, BForm.iff]; omega
  have hmp2 : (BForm.imp (bBigAnd Γ) (.or B (balOr Δ))).bSize ≤
      4 * ((bBigAnd Γ).bSize + A.bSize + B.bSize + (balOr Δ).bSize) + 10 := by
    simp only [BForm.bSize]; omega
  exact dag_seq_replace_headR_arith (s₁ := s₁) (s₂ := s₂) (k := Δ.length)
    (A := A.bSize) (B := B.bSize) (sumD := bSumSize Δ) (H := (bBigAnd Γ).bSize) (B_or := (balOr Δ).bSize)
    cDAGRule_ge_2000 A.bSize_pos B.bSize_pos (bBigAnd Γ).bSize_pos (bSumSize_le_bSize_balOr Δ) hmp1 hmp2

/-- Arithmetic helper: regroup box-cubed multiplication bound. -/
private theorem nat_box3_arith (L M : Nat) :
    20000 * (L * L) * (2 * (L * M)) = (L * L * L) * (40000 * M) := by
  have h1 : 20000 * (L * L) * (2 * (L * M)) = 20000 * 2 * (L * L * L * M) := by ac_rfl
  have h2 : (L * L * L) * (40000 * M) = 40000 * (L * L * L * M) := by ac_rfl
  rw [h1, h2]

/-- Arithmetic helper: sum bound `3 * L`. -/
private theorem nat_cons_le3 (L s0 a b c : Nat) (hs : s0 ≤ L) (ha : a ≤ L) (hbc : b + c ≤ L) :
    s0 + a + b + c ≤ 3 * L := by omega

/-- Arithmetic helper: two-step MP sum bound `7 * L`. -/
private theorem nat_mp2_le7 (L f1 f2 : Nat) (h1 : f1 ≤ L) (h2 : f2 ≤ L) :
    L + 3 * L + f1 + L + f2 ≤ 7 * L := by omega

/-- Arithmetic helper: contraction sum bound `12 * L`. -/
private theorem nat_add_722_le12 (L x : Nat) (hx : x + 300 ≤ L) :
    7 * L + 2 * L + 2 * L + x + 300 ≤ 12 * L := by omega

/-- Arithmetic helper: final `cons` sum bound `14 * L`. -/
private theorem nat_cons_le14 (L a b c : Nat) (ha : a ≤ L) (hbc : b + c ≤ L) :
    12 * L + a + b + c ≤ 14 * L := by omega

/-- Tail builder + size arithmetic for `compileVNC1_contrR` (`.bExStr` case): takes raw `hder`,
`hcT0`, `hcF0` with step bounds `≤ B ^ eB * S` so every `whnf`/`Nat` check is tiny and direct. -/
private theorem compileVNC1_contrR_exStr_tail {B S d eB eP Lmax lenG lenD s0 s1 s2 : Nat}
    {FΓ : List BForm} {c c₂ cF : BForm} {FΔt : List BForm}
    (hB : 2 ≤ B) (hS : 1 ≤ S)
    (heP : eB + cDAGRulePow + 3 * Lmax + 9 ≤ eP)
    (hLmax : Lmax = max lenG (lenD + 2) + 4)
    (hFΔt_len : FΔt.length = lenD)
    (hs0 : s0 ≤ B ^ eB * S) (hs1 : s1 ≤ B ^ eB * S) (hs2 : s2 ≤ B ^ eB * S)
    (hc_sz : c.bSize ≤ B ^ eB * S) (hc2_sz : c₂.bSize ≤ B ^ eB * S) (hcF_sz : cF.bSize ≤ B ^ eB * S)
    (hsumG : bSumSize FΓ ≤ lenG * (B ^ eB * S))
    (hsumDt : bSumSize FΔt ≤ lenD * (B ^ eB * S))
    (hd70 : 70 ≤ d) (hd_H : (bBigAnd FΓ).bDepth ≤ d - 68)
    (hd_c_bd : c.bDepth + Nat.log2 Lmax + 2 ≤ d - 68)
    (hd_c2_bd : c₂.bDepth + Nat.log2 Lmax + 2 ≤ d - 68)
    (hd_cF_bd : cF.bDepth + Nat.log2 Lmax + 2 ≤ d - 68)
    (hd_Dt_bd : bMaxDepth FΔt + Nat.log2 Lmax + 2 ≤ d - 68)
    (hder : DAGDerives d s0 (.imp (bBigAnd FΓ) (balOr (c :: c₂ :: FΔt))))
    (hcT0 : DAGDerives d s1 (.imp c (cF.iff c)))
    (hcF0 : DAGDerives d s2 (.imp c.neg (cF.iff c₂))) :
    DAGDerives d (B ^ eP * S) (bSeqForm FΓ (cF :: FΔt)) := by
  have hd_c : c.bDepth ≤ d - 68 := by clear * - hd_c_bd; omega
  have hd_c2 : c₂.bDepth ≤ d - 68 := by clear * - hd_c2_bd; omega
  have hd_cF : cF.bDepth ≤ d - 68 := by clear * - hd_cF_bd; omega
  have hlogDt : Nat.log2 (FΔt.length + 1) ≤ Nat.log2 Lmax :=
    nat_log2_mono (by rw [hFΔt_len, hLmax]; clear * -; omega)
  have hlogC2Dt : Nat.log2 ((c₂ :: FΔt).length + 1) ≤ Nat.log2 Lmax :=
    nat_log2_mono (by rw [List.length_cons, hFΔt_len, hLmax]; clear * -; omega)
  have hd_Dt : (balOr FΔt).bDepth ≤ d - 68 := by
    have hb := bDepth_balOr_le FΔt (bMaxDepth FΔt) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hl : Nat.log2 FΔt.length ≤ Nat.log2 Lmax :=
      nat_log2_mono (by rw [hFΔt_len, hLmax]; clear * -; omega)
    clear * - hb hl hd_Dt_bd; omega
  have hcT := dag_iff_symm_under hcT0 (by clear * - hd_c hd_cF hd70; omega)
  have hcF := dag_iff_symm_under hcF0 (by
    have hNegC : c.neg.bDepth = c.bDepth + 1 := rfl
    rw [hNegC]; clear * - hd_c hd_c2 hd_cF hd70; omega)
  have hu1 := dag_uncons_balOr_R hder (by
    dsimp only [bMaxDepth]
    clear * - hd_H hd_c_bd hd_c2_bd hd_Dt_bd hlogC2Dt hd70; omega)
  have hcons2 := dag_balOr_cons_iff c₂ FΔt (d := d) (by
    clear * - hd_c2_bd hd_Dt_bd hlogDt hd70; omega)
  let sAssoc : BSchema := .imp (.imp (.atom 0) (.or (.atom 1) (.atom 2)))
    (.imp (.iff (.atom 2) (.atom 3)) (.imp (.atom 0) (.or (.atom 1) (.atom 3))))
  have hbD_assoc : ∀ ψ ∈ [bBigAnd FΓ, c, balOr (c₂ :: FΔt), BForm.or c₂ (balOr FΔt)],
      ψ.bDepth ≤ max (max (bBigAnd FΓ).bDepth c.bDepth)
        (max (balOr (c₂ :: FΔt)).bDepth (BForm.or c₂ (balOr FΔt)).bDepth) := fun ψ hψ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl <;> omega
  have hbS_assoc : ∀ ψ ∈ [bBigAnd FΓ, c, balOr (c₂ :: FΔt), BForm.or c₂ (balOr FΔt)],
      ψ.bSize ≤ (bBigAnd FΓ).bSize + c.bSize + (balOr (c₂ :: FΔt)).bSize +
        (BForm.or c₂ (balOr FΔt)).bSize := fun ψ hψ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl <;> omega
  have hS_pos_assoc : 1 ≤ (bBigAnd FΓ).bSize + c.bSize + (balOr (c₂ :: FΔt)).bSize +
      (BForm.or c₂ (balOr FΔt)).bSize := by have := (bBigAnd FΓ).bSize_pos; omega
  have hD_c2Dt : (balOr (c₂ :: FΔt)).bDepth ≤ d - 68 := by
    have hb := bDepth_balOr_le (c₂ :: FΔt) (bMaxDepth (c₂ :: FΔt))
      (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hl : Nat.log2 (c₂ :: FΔt).length ≤ Nat.log2 Lmax :=
      nat_log2_mono (by rw [List.length_cons, hFΔt_len, hLmax]; clear * -; omega)
    dsimp only [bMaxDepth] at hb; clear * - hb hl hd_c2_bd hd_Dt_bd; omega
  have ht_assoc := dag_rule4 sAssoc rfl (by decide) (by decide) (by decide)
    [bBigAnd FΓ, c, balOr (c₂ :: FΔt), BForm.or c₂ (balOr FΔt)] _ _ d hS_pos_assoc hbD_assoc hbS_assoc
    (by
      have hOr_c2 : (BForm.or c₂ (balOr FΔt)).bDepth = max c₂.bDepth (balOr FΔt).bDepth + 1 := rfl
      rw [hOr_c2]; clear * - hd_H hd_c hd_c2 hd_Dt hD_c2Dt hd70; omega)
  change DAGDerives d _ (.imp (.imp (bBigAnd FΓ) (.or c (balOr (c₂ :: FΔt))))
    (.imp ((balOr (c₂ :: FΔt)).iff (.or c₂ (balOr FΔt)))
      (.imp (bBigAnd FΓ) (.or c (.or c₂ (balOr FΔt)))))) at ht_assoc
  -- Size monotonicity per step into multiples of `L3M = Lmax^3 * B^(eB + cDAGRulePow + 5) * S`.
  have hcd_ge : 2000 ≤ cDAGRule := cDAGRule_ge_2000
  have hC : 60000 * (cDAGRule + 2000) ≤ B ^ cDAGRulePow := cDAGRule_le_pow hB
  let M0 := B ^ eB * S
  let MP := B ^ (eB + cDAGRulePow + 5) * S
  let L3M := (Lmax * Lmax * Lmax) * MP
  have hL4 : 4 ≤ Lmax := by clear * - hLmax; omega
  have hL_pos : 1 ≤ Lmax := by clear * - hL4; omega
  have hM0_pos : 1 ≤ M0 := Nat.mul_pos (Nat.pow_pos (by clear * - hB; omega)) hS
  have hM_L : M0 ≤ Lmax * M0 := Nat.le_mul_of_pos_left M0 hL_pos
  have h4M_L : 4 * M0 ≤ Lmax * M0 := Nat.mul_le_mul_right M0 hL4
  have hLM_pos : 1 ≤ Lmax * M0 := Nat.mul_pos hL_pos hM0_pos
  have hM0_cD : 60000 * (cDAGRule + 2000) * M0 ≤ MP := by
    calc 60000 * (cDAGRule + 2000) * M0 ≤ B ^ cDAGRulePow * M0 := Nat.mul_le_mul_right M0 hC
      _ = B ^ (eB + cDAGRulePow) * S := by
          dsimp only [M0]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ cDAGRulePow), ← Nat.pow_add]
      _ ≤ MP := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear * - hB; omega) (by clear * -; omega))
  have hM0_MP : M0 ≤ MP :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear * - hB; omega) (by clear * -; omega))
  have hL_L3 : Lmax ≤ Lmax * Lmax * Lmax := by
    have h1 := Nat.le_mul_of_pos_right Lmax (Nat.mul_pos hL_pos hL_pos)
    rwa [← Nat.mul_assoc] at h1
  have hL3_pos : 1 ≤ Lmax * Lmax * Lmax := Nat.mul_pos (Nat.mul_pos hL_pos hL_pos) hL_pos
  have hM0_L3M : M0 ≤ L3M := Nat.le_trans hM0_MP (Nat.le_mul_of_pos_left MP hL3_pos)
  have hcD_L3M : (cDAGRule + 20) * (10 * Lmax * M0) + 1000 ≤ L3M := by
    have h1 : (cDAGRule + 20) * (10 * Lmax * M0) + 1000 ≤ 60000 * (cDAGRule + 2000) * (Lmax * M0) := by
      have hc1 : (cDAGRule + 20) * (10 * Lmax * M0) = (10 * (cDAGRule + 20)) * (Lmax * M0) := by
        rw [Nat.mul_assoc 10, ← Nat.mul_assoc (cDAGRule + 20) 10, Nat.mul_comm (cDAGRule + 20) 10]
      have h1000 : 1000 ≤ 1000 * (Lmax * M0) := Nat.le_mul_of_pos_right 1000 hLM_pos
      have hco : 10 * (cDAGRule + 20) + 1000 ≤ 60000 * (cDAGRule + 2000) := by clear * -; omega
      calc _ ≤ (10 * (cDAGRule + 20)) * (Lmax * M0) + 1000 * (Lmax * M0) := by
            rw [hc1]; exact Nat.add_le_add_left h1000 _
        _ = (10 * (cDAGRule + 20) + 1000) * (Lmax * M0) := (Nat.add_mul _ _ _).symm
        _ ≤ 60000 * (cDAGRule + 2000) * (Lmax * M0) := Nat.mul_le_mul_right _ hco
    have h2 : 60000 * (cDAGRule + 2000) * (Lmax * M0) ≤ L3M := by
      rw [Nat.mul_left_comm _ Lmax M0]; exact Nat.mul_le_mul hL_L3 hM0_cD
    exact Nat.le_trans h1 h2
  have h40_L3M : 40 * (Lmax * M0) + 1000 ≤ L3M := by
    have h1 : 40 ≤ 10 * (cDAGRule + 20) := by clear * - hcd_ge; omega
    have h2 : 40 * (Lmax * M0) ≤ (cDAGRule + 20) * (10 * Lmax * M0) := by
      rw [Nat.mul_assoc 10]
      calc 40 * (Lmax * M0) ≤ (10 * (cDAGRule + 20)) * (Lmax * M0) := Nat.mul_le_mul_right _ h1
        _ = (cDAGRule + 20) * (10 * (Lmax * M0)) := by rw [Nat.mul_comm 10, Nat.mul_assoc]
    exact Nat.le_trans (Nat.add_le_add_right h2 1000) hcD_L3M
  have h40k_L3M : 40000 * M0 ≤ MP := by
    have h1 : 40000 ≤ 60000 * (cDAGRule + 2000) := by clear * - hcd_ge; omega
    exact Nat.le_trans (Nat.mul_le_mul_right M0 h1) hM0_cD
  have hFG_pad : bSumSize FΓ + M0 ≤ Lmax * M0 := by
    have hm : lenG * M0 + 1 * M0 ≤ Lmax * M0 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by clear * - hLmax; omega)
    rw [Nat.one_mul] at hm; exact Nat.le_trans (Nat.add_le_add_right hsumG _) hm
  have hFDt_pad : bSumSize FΔt + M0 ≤ Lmax * M0 := by
    have hm : lenD * M0 + 1 * M0 ≤ Lmax * M0 := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by clear * - hLmax; omega)
    rw [Nat.one_mul] at hm; exact Nat.le_trans (Nat.add_le_add_right hsumDt _) hm
  have hFDt_sum : bSumSize FΔt ≤ Lmax * M0 := Nat.le_trans (Nat.le_add_right _ _) hFDt_pad
  have hH_sz : (bBigAnd FΓ).bSize ≤ 2 * (Lmax * M0) := by
    have hsb := bSize_bBigAnd_le FΓ; clear * - hsb hFG_pad hM0_pos; omega
  have hDt_sz : (balOr FΔt).bSize ≤ 2 * (Lmax * M0) := by
    have hsb := bSize_balOr_le FΔt; clear * - hsb hFDt_pad hM0_pos; omega
  have h2Dt_sz : (balOr (c₂ :: FΔt)).bSize ≤ 3 * (Lmax * M0) := by
    have hsb := bSize_balOr_le (c₂ :: FΔt); dsimp only [bSumSize] at hsb
    clear * - hsb hc2_sz hFDt_pad hM_L hM0_pos; omega
  have hlenDt : FΔt.length + 3 ≤ Lmax := by rw [hFΔt_len]; clear * - hLmax; omega
  have hlenC2Dt : (c₂ :: FΔt).length + 3 ≤ Lmax := by
    rw [List.length_cons, hFΔt_len]; clear * - hLmax; omega
  have hlin_L3M : 90 * (bBigAnd FΓ).bSize + 500 * (max c.bSize cF.bSize + bSumSize (c₂ :: FΔt) + 4) ≤ L3M := by
    have hlin1 : 90 * (bBigAnd FΓ).bSize + 500 * (max c.bSize cF.bSize + bSumSize (c₂ :: FΔt) + 4) ≤
        2000 * (Lmax * M0) := by
      dsimp only [bSumSize]; clear * - hH_sz hc_sz hc2_sz hcF_sz hFDt_sum hM_L h4M_L hM0_pos; omega
    have h2k : 2000 * (Lmax * M0) ≤ (cDAGRule + 20) * (10 * Lmax * M0) + 1000 := by
      have h1 : 2000 ≤ 10 * (cDAGRule + 20) := by clear * - hcd_ge; omega
      rw [Nat.mul_assoc 10]
      calc 2000 * (Lmax * M0) ≤ (10 * (cDAGRule + 20)) * (Lmax * M0) := Nat.mul_le_mul_right _ h1
        _ = (cDAGRule + 20) * (10 * (Lmax * M0)) := by rw [Nat.mul_comm 10, Nat.mul_assoc]
        _ ≤ _ := Nat.le_add_right _ 1000
    exact Nat.le_trans hlin1 (Nat.le_trans h2k hcD_L3M)
  have hB_box : ∀ x s, x ≤ Lmax → s ≤ 2 * (Lmax * M0) → 20000 * x * x * s ≤ L3M := fun x s hx hs => by
    have h1 : 20000 * x * x * s ≤ 20000 * (Lmax * Lmax) * (2 * (Lmax * M0)) := by
      rw [Nat.mul_assoc 20000]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 20000 (Nat.mul_le_mul hx hx)) hs
    rw [nat_box3_arith] at h1; exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h40k_L3M)
  have hB_un1 := hB_box ((c₂ :: FΔt).length + 3) (c.bSize + bSumSize (c₂ :: FΔt) + 2) hlenC2Dt (by
    dsimp only [bSumSize]; clear * - hc_sz hc2_sz hFDt_sum h4M_L hM0_pos; omega)
  have hB_cons2 := hB_box (FΔt.length + 3) (max c₂.bSize cF.bSize + bSumSize FΔt + 2) hlenDt (by
    clear * - hc2_sz hcF_sz hFDt_sum h4M_L hM0_pos; omega)
  have hcT' : DAGDerives d (2 * L3M) (.imp c (c.iff cF)) := by
    refine hcT.mono (Nat.le_refl d) ?_
    have hsum : c.bSize + cF.bSize + c.bSize ≤ 10 * Lmax * M0 := by
      rw [Nat.mul_assoc 10]; clear * - hc_sz hcF_sz hM_L hM0_pos; omega
    have h1 := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (cDAGRule + 20) hsum) 20)
      (Nat.add_le_add_left (by decide : 20 ≤ 1000) _)
    rw [Nat.two_mul, Nat.add_assoc s1]
    exact Nat.add_le_add (Nat.le_trans hs1 hM0_L3M) (Nat.le_trans h1 hcD_L3M)
  have hcF' : DAGDerives d (2 * L3M) (.imp (.neg c) (c₂.iff cF)) := by
    refine hcF.mono (Nat.le_refl d) ?_
    have hNeg : c.neg.bSize = c.bSize + 1 := rfl
    have hsum : c.neg.bSize + cF.bSize + c₂.bSize ≤ 10 * Lmax * M0 := by
      rw [hNeg, Nat.mul_assoc 10]; clear * - hc_sz hc2_sz hcF_sz hM_L hM0_pos; omega
    have h1 := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (cDAGRule + 20) hsum) 20)
      (Nat.add_le_add_left (by decide : 20 ≤ 1000) _)
    rw [Nat.two_mul, Nat.add_assoc s2]
    exact Nat.add_le_add (Nat.le_trans hs2 hM0_L3M) (Nat.le_trans h1 hcD_L3M)
  have hu1' : DAGDerives d (3 * L3M) (.imp (bBigAnd FΓ) (.or c (balOr (c₂ :: FΔt)))) := by
    refine hu1.mono (Nat.le_refl d) ?_
    have hlin : 90 * (bBigAnd FΓ).bSize + 500 * (c.bSize + bSumSize (c₂ :: FΔt) + 4) ≤ L3M :=
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 500 (by clear * -; omega)) _) hlin_L3M
    exact nat_cons_le3 L3M s0 _ _ _ (Nat.le_trans hs0 hM0_L3M) hB_un1 hlin
  have hcons2' : DAGDerives d L3M ((balOr (c₂ :: FΔt)).iff (.or c₂ (balOr FΔt))) := by
    refine hcons2.mono (Nat.le_refl d) ?_
    have hm : 20000 * (FΔt.length + 3) * (FΔt.length + 3) * (c₂.bSize + bSumSize FΔt + 2) ≤
        20000 * (FΔt.length + 3) * (FΔt.length + 3) * (max c₂.bSize cF.bSize + bSumSize FΔt + 2) :=
      Nat.mul_le_mul_left _ (by clear * -; omega)
    exact Nat.le_trans hm hB_cons2
  have ht_assoc' : DAGDerives d L3M (.imp (.imp (bBigAnd FΓ) (.or c (balOr (c₂ :: FΔt))))
      (.imp ((balOr (c₂ :: FΔt)).iff (.or c₂ (balOr FΔt)))
        (.imp (bBigAnd FΓ) (.or c (.or c₂ (balOr FΔt)))))) := by
    refine ht_assoc.mono (Nat.le_refl d) ?_
    have hOr2 : (BForm.or c₂ (balOr FΔt)).bSize = c₂.bSize + (balOr FΔt).bSize + 1 := rfl
    have hsum : (bBigAnd FΓ).bSize + c.bSize + (balOr (c₂ :: FΔt)).bSize +
        (BForm.or c₂ (balOr FΔt)).bSize ≤ 10 * Lmax * M0 := by
      rw [hOr2, Nat.mul_assoc 10]; clear * - hH_sz hc_sz hc2_sz hDt_sz h2Dt_sz hM_L hM0_pos; omega
    have h1 : cDAGRule * ((bBigAnd FΓ).bSize + c.bSize + (balOr (c₂ :: FΔt)).bSize +
        (BForm.or c₂ (balOr FΔt)).bSize) ≤ (cDAGRule + 20) * (10 * Lmax * M0) + 1000 :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_add_right _ 20) hsum) (Nat.le_add_right _ 1000)
    exact Nat.le_trans h1 hcD_L3M
  have hAssoc' : DAGDerives d (7 * L3M) (.imp (bBigAnd FΓ) (.or c (.or c₂ (balOr FΔt)))) := by
    refine ((ht_assoc'.mp hu1').mp hcons2').mono (Nat.le_refl d) ?_
    have hb1 : (BForm.imp ((balOr (c₂ :: FΔt)).iff (.or c₂ (balOr FΔt)))
        (.imp (bBigAnd FΓ) (.or c (.or c₂ (balOr FΔt))))).bSize ≤ L3M := by
      have hs : (BForm.imp ((balOr (c₂ :: FΔt)).iff (.or c₂ (balOr FΔt)))
          (.imp (bBigAnd FΓ) (.or c (.or c₂ (balOr FΔt))))).bSize ≤ 40 * (Lmax * M0) := by
        simp only [BForm.bSize, BForm.iff]
        clear * - hH_sz hc_sz hc2_sz hDt_sz h2Dt_sz hM_L hM0_pos; omega
      exact Nat.le_trans hs (Nat.le_trans (Nat.le_add_right _ 1000) h40_L3M)
    have hb2 : (BForm.imp (bBigAnd FΓ) (.or c (.or c₂ (balOr FΔt)))).bSize ≤ L3M := by
      have hs : (BForm.imp (bBigAnd FΓ) (.or c (.or c₂ (balOr FΔt)))).bSize ≤ 40 * (Lmax * M0) := by
        simp only [BForm.bSize]; clear * - hH_sz hc_sz hc2_sz hDt_sz hM_L hM0_pos; omega
      exact Nat.le_trans hs (Nat.le_trans (Nat.le_add_right _ 1000) h40_L3M)
    exact nat_mp2_le7 L3M _ _ hb1 hb2
  have hcontr0 := dag_contr_ite_core hAssoc' hcT' hcF' (by
    clear * - hd_H hd_c hd_c2 hd_cF hd_Dt hd70; omega)
  have hcontr : DAGDerives d (12 * L3M) (.imp (bBigAnd FΓ) (.or cF (balOr FΔt))) := by
    refine hcontr0.mono (Nat.le_refl d) ?_
    have hsum : (bBigAnd FΓ).bSize + c.bSize + c₂.bSize + cF.bSize + (balOr FΔt).bSize ≤
        10 * (Lmax * M0) := by
      clear * - hH_sz hc_sz hc2_sz hcF_sz hDt_sz hM_L hM0_pos; omega
    have hcd5 : 5 * cDAGRule * ((bBigAnd FΓ).bSize + c.bSize + c₂.bSize + cF.bSize + (balOr FΔt).bSize) +
        300 ≤ L3M := by
      have h1 : 5 * cDAGRule * ((bBigAnd FΓ).bSize + c.bSize + c₂.bSize + cF.bSize + (balOr FΔt).bSize) +
          300 ≤ (cDAGRule + 20) * (50 * (Lmax * M0)) + 1000 := by
        have hm1 : 5 * cDAGRule ≤ 5 * (cDAGRule + 20) := Nat.mul_le_mul_left 5 (Nat.le_add_right cDAGRule 20)
        have hm2 := Nat.mul_le_mul hm1 hsum
        have heq : 5 * (cDAGRule + 20) * (10 * (Lmax * M0)) = (cDAGRule + 20) * (50 * (Lmax * M0)) := by
          rw [Nat.mul_comm 5 (cDAGRule + 20), Nat.mul_assoc (cDAGRule + 20) 5, ← Nat.mul_assoc 5 10]
        rw [heq] at hm2; exact Nat.add_le_add hm2 (by decide)
      have h2 : (cDAGRule + 20) * (50 * (Lmax * M0)) + 1000 ≤ 60000 * (cDAGRule + 2000) * (Lmax * M0) := by
        have hc1 : (cDAGRule + 20) * (50 * (Lmax * M0)) = (50 * (cDAGRule + 20)) * (Lmax * M0) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (cDAGRule + 20) 50]
        have h1000 : 1000 ≤ 1000 * (Lmax * M0) := Nat.le_mul_of_pos_right 1000 hLM_pos
        have hco : 50 * (cDAGRule + 20) + 1000 ≤ 60000 * (cDAGRule + 2000) := by clear * -; omega
        calc _ ≤ (50 * (cDAGRule + 20)) * (Lmax * M0) + 1000 * (Lmax * M0) := by
              rw [hc1]; exact Nat.add_le_add_left h1000 _
          _ = (50 * (cDAGRule + 20) + 1000) * (Lmax * M0) := (Nat.add_mul _ _ _).symm
          _ ≤ 60000 * (cDAGRule + 2000) * (Lmax * M0) := Nat.mul_le_mul_right _ hco
      have h3 : 60000 * (cDAGRule + 2000) * (Lmax * M0) ≤ L3M := by
        rw [Nat.mul_left_comm _ Lmax M0]; exact Nat.mul_le_mul hL_L3 hM0_cD
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    exact nat_add_722_le12 L3M _ hcd5
  have hfin_seq := dag_cons_balOr_R hcontr (by clear * - hd_H hd_cF_bd hd_Dt_bd hlogDt hd70; omega)
  refine hfin_seq.mono (Nat.le_refl d) ?_
  have hconsF : 20000 * (FΔt.length + 3) * (FΔt.length + 3) * (cF.bSize + bSumSize FΔt + 2) ≤ L3M :=
    Nat.le_trans (Nat.mul_le_mul_left _ (by clear * -; omega)) hB_cons2
  have hlinF : 90 * (bBigAnd FΓ).bSize + 500 * (cF.bSize + bSumSize FΔt + 4) ≤ L3M :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 500 (by
      dsimp only [bSumSize]; clear * -; omega)) _) hlin_L3M
  have hLenB : Lmax ≤ B ^ Lmax := by
    calc Lmax ≤ 2 ^ Lmax := by
          clear * -; induction Lmax with
          | zero => decide
          | succ n ihn => have h2n : 1 ≤ 2 ^ n := Nat.pow_pos (by decide); rw [Nat.pow_succ]; omega
      _ ≤ B ^ Lmax := Nat.pow_le_pow_left hB _
  have hL3 : Lmax * Lmax * Lmax ≤ B ^ (3 * Lmax) := by
    rw [show 3 * Lmax = Lmax + Lmax + Lmax by clear * -; omega, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hLenB hLenB) hLenB
  have h14 : 14 ≤ B ^ 4 := Nat.le_trans (by decide : 14 ≤ 2 ^ 4) (Nat.pow_le_pow_left hB 4)
  have h14_B : 14 * L3M ≤ B ^ eP * S := by
    calc 14 * L3M = 14 * (Lmax * Lmax * Lmax) * MP := by dsimp only [L3M]; rw [Nat.mul_assoc 14]
      _ ≤ B ^ 4 * B ^ (3 * Lmax) * MP := Nat.mul_le_mul_right MP (Nat.mul_le_mul h14 hL3)
      _ = B ^ (4 + 3 * Lmax) * (B ^ (eB + cDAGRulePow + 5) * S) := by dsimp only [MP]; rw [← Nat.pow_add]
      _ = B ^ ((4 + 3 * Lmax) + (eB + cDAGRulePow + 5)) * S := by
          rw [← Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ B ^ eP * S := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear * - hB; omega)
          (by clear * - heP; omega))
  exact Nat.le_trans (nat_cons_le14 L3M _ _ _ hconsF hlinF) h14_B

/-- Witness-preserving `contrR` compiler (`s₀` via `bformS1_dag_struct`, `.bExStr` via ITE). -/
private theorem compileVNC1_contrR (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (δ : SigmaB1Form)
    (cD₀ dC₀ eP₀ cW₀ dW₀ eW₀ : Nat)
    (h : ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD₀ * (Nat.log2 B + 1) + dC₀ ≤ d →
        ∃ w : BFormWitList (δ :: δ :: Δ),
          BFormWitOk B (D + cW₀ * (Nat.log2 B + 1) + dW₀) eW₀ S ρ E (δ :: δ :: Δ) w ∧
          DAGDerives d (B ^ eP₀ * S)
            (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E (δ :: δ :: Δ) w))) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w : BFormWitList (δ :: Δ),
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E (δ :: Δ) w ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E (δ :: Δ) w)) := by
  cases δ with
  | s0 φ =>
      -- Identical witnesses `w` across `δ :: δ :: Δ` and `δ :: Δ`; `dag_struct` collapses head pair.
      let Ltot := Γ.length + Γ.length + (.s0 φ :: .s0 φ :: Δ).length + (.s0 φ :: Δ).length + 4
      let eB := max eP₀ (max (bformListSizeExp Γ) (bformS1ListSizeExp (.s0 φ :: Δ) + eW₀))
      let cD := max cD₀ (cW₀ + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.s0 φ :: Δ)))
      let dC := max dC₀ (dW₀ + max (bformListDepthConst Γ) (bformS1ListDepthConst (.s0 φ :: Δ)) +
        Nat.log2 Ltot + 30)
      refine ⟨cD, dC, eB + 3 * Ltot + 16, cW₀, dW₀, eW₀, fun B D S d hB hS ρ E hρ hE hLen hd => ?_⟩
      have hd0 : D + cD₀ * (Nat.log2 B + 1) + dC₀ ≤ d := by
        have hm : cD₀ * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
          dsimp only [cD]
          exact Nat.mul_le_mul_right (Nat.log2 B + 1)
            (Nat.le_max_left cD₀ (cW₀ + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.s0 φ :: Δ))))
        have hdC : dC₀ ≤ dC := by dsimp only [dC]; exact Nat.le_max_left _ _
        omega
      obtain ⟨w, hw, hder⟩ := h B D S d hB hS ρ E hρ hE hLen hd0
      refine ⟨w, hw, ?_⟩
      let w' : BFormWitList (.s0 φ :: Δ) := w
      have hw' : BFormWitOk B (D + cW₀ * (Nat.log2 B + 1) + dW₀) eW₀ S ρ E (.s0 φ :: Δ) w' := hw
      have hDD : D ≤ D + cW₀ * (Nat.log2 B + 1) + dW₀ := by omega
      have hb1 := bformS1_seq_bounds hB hS hρ hE hDD hw (Γ := Γ) (d := d) (eBase := eB)
        (by
          have hlogEq : bformS1ListLogCoeff (.s0 φ :: .s0 φ :: Δ) = bformS1ListLogCoeff (.s0 φ :: Δ) := by
            dsimp only [bformS1ListLogCoeff]; omega
          have hm : (cW₀ + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.s0 φ :: Δ))) *
              (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
            dsimp only [cD]; exact Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cD₀ _)
          rw [Nat.add_mul] at hm
          have hl : Nat.log2 (max Γ.length (.s0 φ :: .s0 φ :: Δ).length + 1) ≤ Nat.log2 Ltot :=
            nat_log2_mono (by dsimp only [Ltot, List.length_cons]; omega)
          have hdC : dW₀ + max (bformListDepthConst Γ) (bformS1ListDepthConst (.s0 φ :: Δ)) +
              Nat.log2 Ltot + 30 ≤ dC := by
            dsimp only [dC]; exact Nat.le_max_right _ _
          rw [hlogEq]; dsimp only [bformS1ListDepthConst] at *; omega)
        (by dsimp only [eB]; omega)
        (by dsimp only [bformS1ListSizeExp, eB]; omega)
      have hb2 := bformS1_seq_bounds hB hS hρ hE hDD hw' (Γ := Γ) (d := d) (eBase := eB)
        (by
          have hm : (cW₀ + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.s0 φ :: Δ))) *
              (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
            dsimp only [cD]; exact Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cD₀ _)
          rw [Nat.add_mul] at hm
          have hl : Nat.log2 (max Γ.length (.s0 φ :: Δ).length + 1) ≤ Nat.log2 Ltot :=
            nat_log2_mono (by dsimp only [Ltot, List.length_cons]; omega)
          have hdC : dW₀ + max (bformListDepthConst Γ) (bformS1ListDepthConst (.s0 φ :: Δ)) +
              Nat.log2 Ltot + 30 ≤ dC := by
            dsimp only [dC]; exact Nat.le_max_right _ _
          omega)
        (by dsimp only [eB]; omega) (by dsimp only [eB]; omega)
      have hmem : ∀ f ∈ bformTranslateS1List ρ E (.s0 φ :: .s0 φ :: Δ) w,
          f ∈ bformTranslateS1List ρ E (.s0 φ :: Δ) w' := fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · exact List.mem_cons_self
        · exact hf'
      have hlogG : Nat.log2 (Γ.map (bformTranslate ρ E)).length ≤ Nat.log2 Ltot := by
        rw [List.length_map]; exact nat_log2_mono (by dsimp only [Ltot]; omega)
      have hlogD1 : Nat.log2 (bformTranslateS1List ρ E (.s0 φ :: .s0 φ :: Δ) w).length ≤ Nat.log2 Ltot := by
        rw [bformTranslateS1List_length]; exact nat_log2_mono (by dsimp only [Ltot]; omega)
      have hlogD2 : Nat.log2 (bformTranslateS1List ρ E (.s0 φ :: Δ) w').length ≤ Nat.log2 Ltot := by
        rw [bformTranslateS1List_length ρ E (.s0 φ :: Δ) w']; exact nat_log2_mono (by dsimp only [Ltot]; omega)
      have hst := dag_struct hder (fun _ hx => hx) hmem (by
        have h1 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ
        have h2 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hw
        have h3 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hw'
        have hm : (cW₀ + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.s0 φ :: Δ))) *
            (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
          dsimp only [cD]; exact Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cD₀ _)
        rw [Nat.add_mul] at hm
        have hlogEq : bformS1ListLogCoeff (.s0 φ :: .s0 φ :: Δ) = bformS1ListLogCoeff (.s0 φ :: Δ) := by
          dsimp only [bformS1ListLogCoeff]; omega
        have hdEq : bformS1ListDepthConst (.s0 φ :: .s0 φ :: Δ) = bformS1ListDepthConst (.s0 φ :: Δ) := by
          dsimp only [bformS1ListDepthConst]; omega
        have hmlG := Nat.mul_le_mul_right (Nat.log2 B + 1)
          (Nat.le_max_left (bformListLogCoeff Γ) (bformS1ListLogCoeff (.s0 φ :: Δ)))
        have hmlD := Nat.mul_le_mul_right (Nat.log2 B + 1)
          (Nat.le_max_right (bformListLogCoeff Γ) (bformS1ListLogCoeff (.s0 φ :: Δ)))
        have hdC : dW₀ + max (bformListDepthConst Γ) (bformS1ListDepthConst (.s0 φ :: Δ)) +
            Nat.log2 Ltot + 30 ≤ dC := by
          dsimp only [dC]; exact Nat.le_max_right _ _
        rw [hlogEq, hdEq] at h2
        clear hder hw hw' hmem hb1 hb2
        omega)
      refine hst.mono (Nat.le_refl d) ?_
      have hlenEq : (Γ.map (bformTranslate ρ E)).length + (Γ.map (bformTranslate ρ E)).length +
          (bformTranslateS1List ρ E (.s0 φ :: .s0 φ :: Δ) w).length +
          (bformTranslateS1List ρ E (.s0 φ :: Δ) w').length + 4 = Ltot := by
        simp only [List.length_map, bformTranslateS1List_length, Ltot]
      have hS_le : bSumSize (Γ.map (bformTranslate ρ E)) + bSumSize (Γ.map (bformTranslate ρ E)) +
          bSumSize (bformTranslateS1List ρ E (.s0 φ :: .s0 φ :: Δ) w) +
          bSumSize (bformTranslateS1List ρ E (.s0 φ :: Δ) w') + 4 ≤ Ltot * (B ^ eB * S) := by
        have ha := hb1.2.2.2.1; have hb := hb1.2.2.2.2.1; have hc := hb2.2.2.2.2.1
        have h4M : 4 ≤ 4 * (B ^ eB * S) := Nat.le_mul_of_pos_right 4 (Nat.mul_pos (Nat.pow_pos (by omega)) hS)
        have hsum : Γ.length * (B ^ eB * S) + Γ.length * (B ^ eB * S) +
            (.s0 φ :: .s0 φ :: Δ).length * (B ^ eB * S) +
            (.s0 φ :: Δ).length * (B ^ eB * S) + 4 * (B ^ eB * S) = Ltot * (B ^ eB * S) := by
          rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        clear hst hder hw hw' hmem hb1 hb2
        omega
      clear hst hder hw hw' hmem hb1 hb2
      rw [hlenEq]
      exact bformS1_dag_struct_size_arith hB hS (by dsimp only [Ltot]; omega)
        (Nat.le_max_left _ _) hS_le
  | bExStr Y t φ =>
      obtain ⟨cH, dH, eH, hH⟩ := bform_ite_branch_congr Y t φ
      let eT := max 1 t.polyExp
      let cC := cW₀ + (eT + 1) * φ.bformLogCoeff
      let dC_f := dW₀ + φ.bformDepthConst
      let eC := eT * φ.bformSizeExp + eW₀
      let cW := max cW₀ cC
      let dW := max dW₀ dC_f + 3
      let eW := max eW₀ eC + 3
      let eH_tot := eT * eH + max eW₀ eC + cDAGRulePow + 5
      let eB := max (max eP₀ eH_tot) (max (bformListSizeExp Γ) (bformS1ListSizeExp (.bExStr Y t φ :: Δ) + eW))
      let Lmax := max Γ.length (Δ.length + 2) + 4
      let eP := eB + cDAGRulePow + 3 * Lmax + 16
      let cD := max (max cD₀ (cW₀ + cH + (eT + 1) * φ.bformLogCoeff))
        (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)))
      let dC := max (max dC₀ (dW₀ + dH + φ.bformDepthConst + 70))
        (dW + max (bformListDepthConst Γ) (bformS1ListDepthConst (.bExStr Y t φ :: Δ)) +
          Nat.log2 Lmax + 70)
      refine ⟨cD, dC, eP, cW, dW, eW, fun B D S d hB hS ρ E hρ hE hLen hd => ?_⟩
      have hd0 : D + cD₀ * (Nat.log2 B + 1) + dC₀ ≤ d := by
        have hm : cD₀ * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
          dsimp only [cD]
          exact Nat.mul_le_mul_right (Nat.log2 B + 1)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        have hdC : dC₀ ≤ dC := by
          dsimp only [dC]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
        omega
      obtain ⟨⟨F₁, F₂, W_t⟩, ⟨hl1, hF1, hl2, hF2, hWt⟩, hder⟩ := h B D S d hB hS ρ E hρ hE hLen hd0
      let c := bformTranslate ρ (updateEnv E Y F₁) φ
      let c₂ := bformTranslate ρ (updateEnv E Y F₂) φ
      let F := bformIteList c F₁ F₂
      let D_in := D + cW₀ * (Nat.log2 B + 1) + dW₀
      let B₁ := B ^ eT
      have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
      have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
      have hS1 : 1 ≤ B ^ eW₀ * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      have hF1L : F₁.length ≤ B₁ := by
        rw [hl1]; exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
          (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
      have hF2L : F₂.length ≤ B₁ := by rw [hl2, ← hl1]; exact hF1L
      have hEbase : BFormEnvBounded B₁ D_in (B ^ eW₀ * S) E :=
        hE.mono hB1_ge (by dsimp only [D_in]; omega) (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))
      have hE1 := bformEnvBounded_update hEbase Y F₁ hF1L hF1
      have hE2 := bformEnvBounded_update hEbase Y F₂ hF2L hF2
      have hlogB1 : Nat.log2 B₁ + 1 ≤ (eT + 1) * (Nat.log2 B + 1) := by
        have := nat_log2_pow_le B eT; rw [Nat.add_mul, Nat.one_mul]; dsimp only [B₁]; omega
      have hc_log : φ.bformLogCoeff * (Nat.log2 B₁ + 1) ≤ (eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := by
        have h1 := Nat.mul_le_mul_left φ.bformLogCoeff hlogB1
        rw [← Nat.mul_assoc, Nat.mul_comm φ.bformLogCoeff (eT + 1)] at h1; exact h1
      have hcD : c.bDepth ≤ D + cC * (Nat.log2 B + 1) + dC_f := by
        have h1 := bDepth_bformTranslate_le φ B₁ D_in (B ^ eW₀ * S) hB1 ρ (updateEnv E Y F₁)
          (fun x => Nat.le_trans (hρ x) hB1_ge) hE1
        have hmul : cC * (Nat.log2 B + 1) =
            cW₀ * (Nat.log2 B + 1) + (eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := Nat.add_mul _ _ _
        dsimp only [c, D_in, cC, dC_f] at h1 hc_log hmul ⊢; omega
      have hpowC : B₁ ^ φ.bformSizeExp * (B ^ eW₀ * S) = B ^ eC * S := by
        dsimp only [B₁, eC]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
      have hcS : c.bSize ≤ B ^ eC * S := by
        rw [← hpowC]; exact bSize_bformTranslate_le φ B₁ D_in (B ^ eW₀ * S) hB1 hS1 ρ
          (updateEnv E Y F₁) (fun x => Nat.le_trans (hρ x) hB1_ge) hE1
      have hc2D : c₂.bDepth ≤ D + cC * (Nat.log2 B + 1) + dC_f := by
        have h1 := bDepth_bformTranslate_le φ B₁ D_in (B ^ eW₀ * S) hB1 ρ (updateEnv E Y F₂)
          (fun x => Nat.le_trans (hρ x) hB1_ge) hE2
        have hmul : cC * (Nat.log2 B + 1) =
            cW₀ * (Nat.log2 B + 1) + (eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := Nat.add_mul _ _ _
        dsimp only [c₂, D_in, cC, dC_f] at h1 hc_log hmul ⊢; omega
      have hc2S : c₂.bSize ≤ B ^ eC * S := by
        rw [← hpowC]; exact bSize_bformTranslate_le φ B₁ D_in (B ^ eW₀ * S) hB1 hS1 ρ
          (updateEnv E Y F₂) (fun x => Nat.le_trans (hρ x) hB1_ge) hE2
      have hm_cW : cW₀ * (Nat.log2 B + 1) ≤ cW * (Nat.log2 B + 1) := by
        dsimp only [cW]; exact Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cW₀ cC)
      have hWt_m : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ W_t :=
        hWt.mono (by omega) (Nat.le_refl B)
          (by dsimp only [dW]; omega)
          (by omega) (Nat.le_refl S)
      have hF_ok : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E [.bExStr Y t φ] (F, ()) := by
        have h1 : BFormWitOk B (D + cW * (Nat.log2 B + 1) + max dW₀ dC_f) eW₀ S ρ E [.bExStr Y t φ] (F₁, ()) :=
          ⟨hl1, fun f hf => ⟨(hF1 f hf).1.trans (by omega), (hF1 f hf).2⟩, trivial⟩
        have h2 : BFormWitOk B (D + cW * (Nat.log2 B + 1) + max dW₀ dC_f) eW₀ S ρ E [.bExStr Y t φ] (F₂, ()) :=
          ⟨hl2, fun f hf => ⟨(hF2 f hf).1.trans (by omega), (hF2 f hf).2⟩, trivial⟩
        have hcDm : c.bDepth ≤ D + cW * (Nat.log2 B + 1) + max dW₀ dC_f + 0 := by
          have hm : cC * (Nat.log2 B + 1) ≤ cW * (Nat.log2 B + 1) := by
            dsimp only [cW]; exact Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cW₀ cC)
          omega
        simpa only [Nat.add_zero, Nat.add_assoc, BFormWitList.ite, F, dW, eW] using
          BFormWitOk_ite hB hS hcDm hcS h1 h2
      have hWout : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E (.bExStr Y t φ :: Δ) (F, W_t) :=
        ⟨hF_ok.1, hF_ok.2.1, hWt_m⟩
      refine ⟨(F, W_t), hWout, ?_⟩
      let FΓ := Γ.map (bformTranslate ρ E)
      let FΔt := bformTranslateS1List ρ E Δ W_t
      let cF := bformTranslate ρ (updateEnv E Y F) φ
      have hDD_in : D ≤ D_in := by dsimp only [D_in]; omega
      have hDD_out : D ≤ D + cW * (Nat.log2 B + 1) + dW := by omega
      have hW_in2 : BFormWitOk B D_in eW S ρ E (.bExStr Y t φ :: .bExStr Y t φ :: Δ) (F₁, F₂, W_t) :=
        ⟨hl1, fun f hf => ⟨(hF1 f hf).1, Nat.le_trans (hF1 f hf).2
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eW]; omega)))⟩,
         ⟨hl2, fun f hf => ⟨(hF2 f hf).1, Nat.le_trans (hF2 f hf).2
           (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eW]; omega)))⟩,
          hWt.mono (by omega) (Nat.le_refl B) (Nat.le_refl _) (by dsimp only [eW]; omega) (Nat.le_refl S)⟩⟩
      have hm_out : (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ))) *
          (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      have hm_cW : cW * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega : cW ≤ cW + _)) hm_out
      have hm_h : (cW₀ + cH + (eT + 1) * φ.bformLogCoeff) * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      have hbds_out := bformS1_seq_bounds hB hS hρ hE hDD_out hWout (Γ := Γ) (d := d) (eBase := eB)
        (by
          have hmul : (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ))) *
              (Nat.log2 B + 1) = cW * (Nat.log2 B + 1) +
              max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) * (Nat.log2 B + 1) :=
            Nat.add_mul _ _ _
          have hlogL : Nat.log2 (max Γ.length (.bExStr Y t φ :: Δ).length + 1) ≤ Nat.log2 Lmax :=
            nat_log2_mono (by dsimp only [Lmax, List.length_cons]; omega)
          dsimp only [dC] at hd; omega)
        (by dsimp only [eB]; omega) (by dsimp only [eB]; omega)
      have hbds_in := bformS1_seq_bounds hB hS hρ hE hDD_in hW_in2 (Γ := Γ) (d := d) (eBase := eB)
        (by
          have hlogEq : bformS1ListLogCoeff (.bExStr Y t φ :: .bExStr Y t φ :: Δ) =
              bformS1ListLogCoeff (.bExStr Y t φ :: Δ) := by
            dsimp only [bformS1ListLogCoeff]; omega
          have hdEq : bformS1ListDepthConst (.bExStr Y t φ :: .bExStr Y t φ :: Δ) =
              bformS1ListDepthConst (.bExStr Y t φ :: Δ) := by
            dsimp only [bformS1ListDepthConst]; omega
          have hmul : (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ))) *
              (Nat.log2 B + 1) = cW * (Nat.log2 B + 1) +
              max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) * (Nat.log2 B + 1) :=
            Nat.add_mul _ _ _
          have hcW_le : cW₀ ≤ cW := Nat.le_max_left _ _
          have hcW_m := Nat.mul_le_mul_right (Nat.log2 B + 1) hcW_le
          have hlogL : Nat.log2 (max Γ.length (.bExStr Y t φ :: .bExStr Y t φ :: Δ).length + 1) ≤
              Nat.log2 Lmax := nat_log2_mono (by dsimp only [Lmax, List.length_cons]; omega)
          rw [hlogEq, hdEq]
          dsimp only [D_in, dC, dW] at hd ⊢; omega)
        (by dsimp only [eB]; omega)
        (by dsimp only [bformS1ListSizeExp, eB]; omega)
      have hH_bd : (bBigAnd FΓ).bDepth ≤ d - 68 := by
        have h1 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ
        have hb := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
        have hmul : (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ))) *
            (Nat.log2 B + 1) = cW * (Nat.log2 B + 1) +
            max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) * (Nat.log2 B + 1) :=
          Nat.add_mul _ _ _
        have hmlG := Nat.mul_le_mul_right (Nat.log2 B + 1)
          (Nat.le_max_left (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)))
        have hlogG : Nat.log2 FΓ.length ≤ Nat.log2 Lmax := by
          dsimp only [FΓ]; rw [List.length_map]; exact nat_log2_mono (by dsimp only [Lmax]; omega)
        dsimp only [FΓ, dC] at hb h1 hd hlogG ⊢; omega
      have hmlG_out := Nat.mul_le_mul_right (Nat.log2 B + 1)
        (Nat.le_max_left (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)))
      have hmlD_out := Nat.mul_le_mul_right (Nat.log2 B + 1)
        (Nat.le_max_right (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)))
      have hmul_out : (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ))) *
          (Nat.log2 B + 1) = cW * (Nat.log2 B + 1) +
          max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) * (Nat.log2 B + 1) :=
        Nat.add_mul _ _ _
      have hdC_out : dW + max (bformListDepthConst Γ) (bformS1ListDepthConst (.bExStr Y t φ :: Δ)) +
          Nat.log2 Lmax + 70 ≤ dC := by dsimp only [dC]; exact Nat.le_max_right _ _
      have hdC_h : dW₀ + dH + φ.bformDepthConst + 70 ≤ dC := by
        dsimp only [dC]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hcF_bd : cF.bDepth + Nat.log2 Lmax + 2 ≤ d - 68 := by
        have h1 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD_out hWout
        dsimp only [bformTranslateS1List, bMaxDepth, cF] at h1
        have hc0 : cF.bDepth ≤ max (bformTranslate ρ (updateEnv E Y F) φ).bDepth (bMaxDepth FΔt) := by
          dsimp only [cF, FΔt]; exact Nat.le_max_left _ _
        have hd_dc : bformS1ListDepthConst (.bExStr Y t φ :: Δ) ≤
            max (bformListDepthConst Γ) (bformS1ListDepthConst (.bExStr Y t φ :: Δ)) :=
          Nat.le_max_right _ _
        dsimp only [cF, FΔt] at h1 hc0 ⊢; omega
      have hcF_d : cF.bDepth ≤ d - 68 := by omega
      have hc_d : c.bDepth ≤ d - 68 := by
        have hmul : (cW₀ + cH + (eT + 1) * φ.bformLogCoeff) * (Nat.log2 B + 1) =
            cW₀ * (Nat.log2 B + 1) + cH * (Nat.log2 B + 1) +
            (eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := by rw [Nat.add_mul, Nat.add_mul]
        dsimp only [cC, dC_f] at hcD; rw [Nat.add_mul] at hcD; omega
      have hc_bd : c.bDepth + Nat.log2 Lmax + 2 ≤ d - 68 := by
        have hmC : cC * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
          have h1 : cC ≤ cW := Nat.le_max_right cW₀ cC
          have h2 : cW ≤ cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) :=
            Nat.le_add_right _ _
          have h3 : cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) ≤ cD := by
            dsimp only [cD]; exact Nat.le_max_right _ _
          exact Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_trans (Nat.le_trans h1 h2) h3)
        have hdC_f_le : dC_f ≤ dW := by dsimp only [dW]; omega
        have hd_dc : bformListDepthConst Γ ≤ max (bformListDepthConst Γ)
            (bformS1ListDepthConst (.bExStr Y t φ :: Δ)) := Nat.le_max_left _ _
        omega
      have hc2_bd : c₂.bDepth + Nat.log2 Lmax + 2 ≤ d - 68 := by
        have hmC : cC * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
          have h1 : cC ≤ cW := Nat.le_max_right cW₀ cC
          have h2 : cW ≤ cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) :=
            Nat.le_add_right _ _
          have h3 : cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) ≤ cD := by
            dsimp only [cD]; exact Nat.le_max_right _ _
          exact Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_trans (Nat.le_trans h1 h2) h3)
        have hdC_f_le : dC_f ≤ dW := by dsimp only [dW]; omega
        have hd_dc : bformListDepthConst Γ ≤ max (bformListDepthConst Γ)
            (bformS1ListDepthConst (.bExStr Y t φ :: Δ)) := Nat.le_max_left _ _
        omega
      have hc2_d : c₂.bDepth ≤ d - 68 := by omega
      have hFΔt_bd : bMaxDepth FΔt + Nat.log2 Lmax + 2 ≤ d - 68 := by
        have h1 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD_out hWout
        dsimp only [bformTranslateS1List, bMaxDepth] at h1
        have h2 : bMaxDepth FΔt ≤ max (bformTranslate ρ (updateEnv E Y F) φ).bDepth (bMaxDepth FΔt) := by
          dsimp only [FΔt]; exact Nat.le_max_right _ _
        have hd_dc : bformS1ListDepthConst (.bExStr Y t φ :: Δ) ≤
            max (bformListDepthConst Γ) (bformS1ListDepthConst (.bExStr Y t φ :: Δ)) :=
          Nat.le_max_right _ _
        dsimp only [FΔt] at h1 h2 ⊢; omega
      have hDt_d : (balOr FΔt).bDepth ≤ d - 68 := by
        have hb := bDepth_balOr_le FΔt (bMaxDepth FΔt) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
        have hlogD : Nat.log2 FΔt.length ≤ Nat.log2 Lmax := by
          dsimp only [FΔt]; rw [bformTranslateS1List_length]; exact nat_log2_mono (by dsimp only [Lmax]; omega)
        dsimp only [FΔt] at hb hlogD hFΔt_bd ⊢; omega
      have hd70 : 70 ≤ d := by omega
      have hOr_c2 : (BForm.or c₂ (balOr FΔt)).bDepth = max c₂.bDepth (balOr FΔt).bDepth + 1 := rfl
      have hc_Hd : D_in + ((eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) + φ.bformDepthConst) +
          cH * (Nat.log2 B + 1) + dH ≤ d := by
        have hmul : (cW₀ + cH + (eT + 1) * φ.bformLogCoeff) * (Nat.log2 B + 1) =
            cW₀ * (Nat.log2 B + 1) + cH * (Nat.log2 B + 1) +
            (eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := by rw [Nat.add_mul, Nat.add_mul]
        dsimp only [D_in, dC] at hd hm_h hmul ⊢; omega
      have hcT0 := hH true B D D_in eW₀ ((eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) + φ.bformDepthConst)
        eC S d hB hS hDD_in ρ E c F₁ F₂ hρ hE
        (by have hmul : cC * (Nat.log2 B + 1) =
              cW₀ * (Nat.log2 B + 1) + (eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := Nat.add_mul _ _ _
            dsimp only [D_in, cC, dC_f] at hcD hmul ⊢; omega)
        hcS hl1 hl2 hF1 hF2 hc_Hd
      have hcF0 := hH false B D D_in eW₀ ((eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) + φ.bformDepthConst)
        eC S d hB hS hDD_in ρ E c F₁ F₂ hρ hE
        (by have hmul : cC * (Nat.log2 B + 1) =
              cW₀ * (Nat.log2 B + 1) + (eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := Nat.add_mul _ _ _
            dsimp only [D_in, cC, dC_f] at hcD hmul ⊢; omega)
        hcS hl1 hl2 hF1 hF2 hc_Hd
      change DAGDerives d _ (.imp c (cF.iff c)) at hcT0
      change DAGDerives d _ (.imp c.neg (cF.iff c₂)) at hcF0
      have hsumDt : bSumSize FΔt ≤ Δ.length * (B ^ eB * S) := by
        have h1 := bSumSize_bformTranslateS1List_le hB hS ρ E hρ hE hWt_m
        have hexp : bformS1ListSizeExp Δ + eW ≤ eB := by
          have hle : bformS1ListSizeExp Δ ≤ bformS1ListSizeExp (.bExStr Y t φ :: Δ) := by
            dsimp only [bformS1ListSizeExp]; exact Nat.le_max_right _ _
          exact Nat.le_trans (Nat.add_le_add_right hle eW)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        exact Nat.le_trans h1 (Nat.mul_le_mul_left Δ.length
          (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear * - hB; omega) hexp)))
      have hcF_sz : cF.bSize ≤ B ^ eB * S := by
        have hFL_le : F.length ≤ B₁ := by rw [hF_ok.1, ← hl1]; exact hF1L
        have hE_F := bformEnvBounded_update
          (hE.mono hB1_ge hDD_out (Nat.le_mul_of_pos_left S (Nat.pow_pos (by clear * - hB; omega))))
          Y F hFL_le hF_ok.2.1
        have hsz := bSize_bformTranslate_le φ B₁ (D + cW * (Nat.log2 B + 1) + dW) (B ^ eW * S)
          hB1 (Nat.mul_pos (Nat.pow_pos (by clear * - hB; omega)) hS) ρ (updateEnv E Y F)
          (fun x => Nat.le_trans (hρ x) hB1_ge) hE_F
        have hpow : B₁ ^ φ.bformSizeExp * (B ^ eW * S) = B ^ (eT * φ.bformSizeExp + eW) * S := by
          dsimp only [B₁]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
        have hexp : eT * φ.bformSizeExp + eW ≤ eB := by
          have h1 : eT * φ.bformSizeExp ≤ bformS1ListSizeExp (.bExStr Y t φ :: Δ) := by
            dsimp only [eT, bformS1ListSizeExp]; exact Nat.le_max_left _ _
          exact Nat.le_trans (Nat.add_le_add_right h1 eW)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        exact Nat.le_trans hsz (hpow ▸ Nat.mul_le_mul_right S
          (Nat.pow_le_pow_right (by clear * - hB; omega) hexp))
      have heW_eB : eW ≤ eB :=
        Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      have heC_eB : eC ≤ eB := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ 3)) heW_eB
      have hc_sz : c.bSize ≤ B ^ eB * S :=
        Nat.le_trans hcS (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear * - hB; omega) heC_eB))
      have hc2_sz : c₂.bSize ≤ B ^ eB * S :=
        Nat.le_trans hc2S (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear * - hB; omega) heC_eB))
      have hs0 : B ^ eP₀ * S ≤ B ^ eB * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear * - hB; omega)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
      have hs1 : B ^ (max 1 t.polyExp * eH + max eW₀ eC + cDAGRulePow + 5) * S ≤ B ^ eB * S :=
        Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear * - hB; omega)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
      have heP_le : eB + cDAGRulePow + 3 * Lmax + 9 ≤ eP := by
        dsimp only [eP]; exact Nat.add_le_add_left (by decide) _
      have hFG_sum : bSumSize FΓ ≤ Γ.length * (B ^ eB * S) := hbds_out.2.2.2.1
      have hFΔt_len : FΔt.length = Δ.length := by dsimp only [FΔt]; exact bformTranslateS1List_length _ _ _ _
      have hder' : DAGDerives d (B ^ eP₀ * S) (.imp (bBigAnd FΓ) (balOr (c :: c₂ :: FΔt))) := hder
      exact compileVNC1_contrR_exStr_tail (eB := eB) (eP := eP) (Lmax := Lmax)
        hB hS heP_le rfl hFΔt_len hs0 hs1 hs1 hc_sz hc2_sz hcF_sz hFG_sum hsumDt
        hd70 hH_bd hc_bd hc2_bd hcF_bd hFΔt_bd hder' hcT0 hcF0

/-- Pure-`Nat` size arithmetic for `compileVNC1_exStrR`. -/
private theorem compileVNC1_substStr_size_arith
    {B S eB eP₀ eSub Lmax sA sB0 sumD sH sOrD lenD : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (heP0 : eP₀ ≤ eB) (heSub : eSub ≤ eB)
    (hlenD : lenD + 3 ≤ Lmax) (hL4 : 4 ≤ Lmax)
    (hSA : sA ≤ B ^ eB * S) (hSB : sB0 ≤ B ^ eB * S) (hSDt : sumD ≤ Lmax * (B ^ eB * S))
    (hSH : sH ≤ 2 * Lmax * (B ^ eB * S)) (hSD_b : sOrD ≤ 2 * Lmax * (B ^ eB * S)) :
    B ^ eP₀ * S + B ^ eSub * S + 40000 * (lenD + 3) * (lenD + 3) * (sA + sB0 + sumD + 4) +
      200 * sH + 2 * cDAGRule * (sH + sA + sB0 + sOrD) + 1200 ≤
    B ^ (eB + cDAGRulePow + 3 * Lmax + 16) * S := by
  let M0 := B ^ eB * S
  let MP := B ^ (eB + cDAGRulePow + 5) * S
  have hM0_pos : 1 ≤ M0 := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hL_pos : 1 ≤ Lmax := by omega
  have hC : 60000 * (cDAGRule + 2000) ≤ B ^ cDAGRulePow := cDAGRule_le_pow hB
  have hM0_MP : M0 ≤ MP :=
    Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear hC; omega) (by clear * -; omega))
  have ⟨_, hL3⟩ := le_pow_cube hB Lmax
  have h4 : B ^ eP₀ * S ≤ M0 := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear hC; omega) heP0)
  have hsub_M : B ^ eSub * S ≤ M0 := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear hC; omega) heSub)
  have hcD_M : 60000 * (cDAGRule + 2000) * M0 ≤ MP := by
    calc 60000 * (cDAGRule + 2000) * M0 ≤ B ^ cDAGRulePow * M0 := Nat.mul_le_mul_right M0 hC
      _ = B ^ (eB + cDAGRulePow) * S := by
          dsimp only [M0]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ cDAGRulePow), ← Nat.pow_add]
      _ ≤ MP := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear hC; omega) (Nat.le_add_right _ 5))
  have h120 : 120000 * M0 ≤ 2 * MP := by
    have h120_le : 120000 ≤ 60000 * (cDAGRule + 2000) := by
      calc 120000 = 60000 * 2 := rfl
        _ ≤ 60000 * (cDAGRule + 2000) := Nat.mul_le_mul_left 60000
            (Nat.le_trans (by decide : 2 ≤ 2000) (Nat.le_add_left 2000 cDAGRule))
    have h1 : 120000 * M0 ≤ 60000 * (cDAGRule + 2000) * M0 := Nat.mul_le_mul_right M0 h120_le
    exact Nat.le_trans h1 (Nat.le_trans hcD_M (Nat.le_mul_of_pos_left MP (by decide)))
  have hB1 : 40000 * (lenD + 3) * (lenD + 3) * (sA + sB0 + sumD + 4) ≤
      2 * (Lmax * Lmax * Lmax) * MP := by
    have hsq : (lenD + 3) * (lenD + 3) ≤ Lmax * Lmax := Nat.mul_le_mul hlenD hlenD
    have h1M : M0 ≤ Lmax * M0 := Nat.le_mul_of_pos_left M0 hL_pos
    have hm1 : 4 ≤ 4 * M0 := Nat.le_mul_of_pos_right 4 hM0_pos
    have hs1 : sA + sB0 + sumD + 4 ≤ M0 + M0 + Lmax * M0 + 4 * M0 := by
      dsimp only [M0] at hSA hSB hSDt ⊢
      clear hC hcD_M h120 hL3 h4 hsub_M
      omega
    have hs2 : M0 + M0 + Lmax * M0 + 4 * M0 ≤ 3 * Lmax * M0 + 4 * M0 := by
      have ha : M0 + M0 + Lmax * M0 ≤ 3 * (Lmax * M0) := by
        calc M0 + M0 + Lmax * M0 ≤ Lmax * M0 + Lmax * M0 + Lmax * M0 :=
              Nat.add_le_add (Nat.add_le_add h1M h1M) (Nat.le_refl _)
          _ = 3 * (Lmax * M0) := by rw [← Nat.two_mul, ← Nat.succ_mul]
      rw [Nat.mul_assoc 3 Lmax M0]; exact Nat.add_le_add_right ha _
    have hs : sA + sB0 + sumD + 4 ≤ 3 * Lmax * M0 + 4 * M0 := Nat.le_trans hs1 hs2
    have h3L : 3 * Lmax * M0 + 4 * M0 ≤ 4 * Lmax * M0 := by
      have : 4 * M0 ≤ Lmax * M0 := Nat.mul_le_mul_right M0 hL4
      calc 3 * Lmax * M0 + 4 * M0 ≤ 3 * Lmax * M0 + Lmax * M0 := Nat.add_le_add_left this _
        _ = (3 + 1) * (Lmax * M0) := by rw [Nat.mul_assoc 3, Nat.add_mul, Nat.one_mul]
        _ = 4 * Lmax * M0 := by rw [← Nat.mul_assoc]
    have hs' : sA + sB0 + sumD + 4 ≤ 4 * Lmax * M0 := Nat.le_trans hs h3L
    have h160 : 160000 * M0 ≤ 2 * MP := by
      have hmul_eq : 120000 = 2 * 60000 := rfl
      have h16_le : 160000 ≤ 2 * (60000 * (cDAGRule + 2000)) := by
        calc 160000 ≤ 120000 * 2000 := by decide
          _ ≤ 120000 * (cDAGRule + 2000) := Nat.mul_le_mul_left 120000 (Nat.le_add_left 2000 cDAGRule)
          _ = (2 * 60000) * (cDAGRule + 2000) := by rw [hmul_eq]
          _ = 2 * (60000 * (cDAGRule + 2000)) := Nat.mul_assoc 2 60000 _
      calc 160000 * M0 ≤ (2 * (60000 * (cDAGRule + 2000))) * M0 := Nat.mul_le_mul_right M0 h16_le
        _ = 2 * (60000 * (cDAGRule + 2000) * M0) := by rw [Nat.mul_assoc]
        _ ≤ 2 * MP := Nat.mul_le_mul_left 2 hcD_M
    calc 40000 * (lenD + 3) * (lenD + 3) * (sA + sB0 + sumD + 4)
        = 40000 * ((lenD + 3) * (lenD + 3)) * (sA + sB0 + sumD + 4) := by rw [Nat.mul_assoc 40000]
      _ ≤ 40000 * (Lmax * Lmax) * (4 * Lmax * M0) := Nat.mul_le_mul (Nat.mul_le_mul_left 40000 hsq) hs'
      _ = (Lmax * Lmax * Lmax) * (160000 * M0) := by ac_rfl
      _ ≤ (Lmax * Lmax * Lmax) * (2 * MP) := Nat.mul_le_mul_left _ h160
      _ = 2 * (Lmax * Lmax * Lmax) * MP := by ac_rfl
  have hB2 : 200 * sH + 2 * cDAGRule * (sH + sA + sB0 + sOrD) + 1200 ≤
      (Lmax * Lmax * Lmax) * MP := by
    have h1M : M0 ≤ Lmax * M0 := Nat.le_mul_of_pos_left M0 hL_pos
    have hs4 : sH + sA + sB0 + sOrD ≤ 6 * Lmax * M0 := by
      have h12 : sA + sB0 ≤ 2 * (Lmax * M0) := by
        calc sA + sB0 ≤ M0 + M0 := Nat.add_le_add hSA hSB
          _ ≤ Lmax * M0 + Lmax * M0 := Nat.add_le_add h1M h1M
          _ = 2 * (Lmax * M0) := (Nat.two_mul _).symm
      have hSH' : sH ≤ 2 * (Lmax * M0) := by dsimp only [M0]; rw [← Nat.mul_assoc]; exact hSH
      have hSD' : sOrD ≤ 2 * (Lmax * M0) := by dsimp only [M0]; rw [← Nat.mul_assoc]; exact hSD_b
      calc sH + sA + sB0 + sOrD = sH + (sA + sB0) + sOrD := by ac_rfl
        _ ≤ 2 * (Lmax * M0) + 2 * (Lmax * M0) + 2 * (Lmax * M0) :=
            Nat.add_le_add (Nat.add_le_add hSH' h12) hSD'
        _ = (2 + 2 + 2) * (Lmax * M0) := by rw [← Nat.add_mul, ← Nat.add_mul]
        _ = 6 * Lmax * M0 := by rw [← Nat.mul_assoc]
    have h200 : 200 * sH ≤ 400 * Lmax * M0 := by
      calc 200 * sH ≤ 200 * (2 * Lmax * M0) := Nat.mul_le_mul_left 200 hSH
        _ = 400 * Lmax * M0 := by ac_rfl
    have hc : 2 * cDAGRule * (sH + sA + sB0 + sOrD) ≤ 2 * cDAGRule * (6 * Lmax * M0) :=
      Nat.mul_le_mul_left _ hs4
    have hl : Lmax * (60000 * (cDAGRule + 2000) * M0) = 60000 * (cDAGRule + 2000) * (Lmax * M0) := by ac_rfl
    have hl2 : 2 * cDAGRule * (6 * Lmax * M0) = 12 * cDAGRule * (Lmax * M0) := by ac_rfl
    have h400 : 400 * Lmax * M0 = 400 * (Lmax * M0) := by ac_rfl
    have h1200 : 1200 ≤ 1200 * (Lmax * M0) := Nat.le_mul_of_pos_right 1200 (Nat.mul_pos hL_pos hM0_pos)
    have hco : 12 * cDAGRule + 400 + 1200 ≤ 60000 * (cDAGRule + 2000) := by
      have hc1 : 12 * cDAGRule + 400 + 1200 ≤ 60000 * cDAGRule + 60000 * 2000 := by clear * -; omega
      rwa [← Nat.mul_add] at hc1
    have ha : 12 * cDAGRule * (Lmax * M0) + 400 * (Lmax * M0) + 1200 * (Lmax * M0) =
        (12 * cDAGRule + 400 + 1200) * (Lmax * M0) := by rw [Nat.add_mul, Nat.add_mul]
    have hc12 : 2 * cDAGRule * (6 * Lmax * M0) + 400 * Lmax * M0 + 1200 ≤
        Lmax * (60000 * (cDAGRule + 2000) * M0) := by
      rw [hl, hl2, h400]
      calc 12 * cDAGRule * (Lmax * M0) + 400 * (Lmax * M0) + 1200
          ≤ 12 * cDAGRule * (Lmax * M0) + 400 * (Lmax * M0) + 1200 * (Lmax * M0) :=
            Nat.add_le_add_left h1200 _
        _ = (12 * cDAGRule + 400 + 1200) * (Lmax * M0) := ha
        _ ≤ 60000 * (cDAGRule + 2000) * (Lmax * M0) := Nat.mul_le_mul_right _ hco
    have hL_L3 : Lmax ≤ Lmax * Lmax * Lmax := by
      have h1 := Nat.le_mul_of_pos_right Lmax (Nat.mul_pos hL_pos hL_pos)
      rwa [← Nat.mul_assoc] at h1
    calc 200 * sH + 2 * cDAGRule * (sH + sA + sB0 + sOrD) + 1200
        ≤ 400 * Lmax * M0 + 2 * cDAGRule * (6 * Lmax * M0) + 1200 :=
          Nat.add_le_add (Nat.add_le_add h200 hc) (Nat.le_refl 1200)
      _ = 2 * cDAGRule * (6 * Lmax * M0) + 400 * Lmax * M0 + 1200 := by ac_rfl
      _ ≤ Lmax * (60000 * (cDAGRule + 2000) * M0) := hc12
      _ ≤ (Lmax * Lmax * Lmax) * MP := Nat.mul_le_mul hL_L3 hcD_M
  have h16 : 16 ≤ B ^ 4 := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_left hB 4)
  have hL3_pos : 1 ≤ Lmax * Lmax * Lmax := Nat.mul_pos (Nat.mul_pos hL_pos hL_pos) hL_pos
  have hP0_L : B ^ eP₀ * S ≤ (Lmax * Lmax * Lmax) * MP :=
    Nat.le_trans h4 (Nat.le_trans hM0_MP (Nat.le_mul_of_pos_left MP hL3_pos))
  have hsub_L : B ^ eSub * S ≤ (Lmax * Lmax * Lmax) * MP :=
    Nat.le_trans hsub_M (Nat.le_trans hM0_MP (Nat.le_mul_of_pos_left MP hL3_pos))
  have h5 : 5 ≤ B ^ 4 := by clear * - h16; omega
  have htot5 : 5 * (Lmax * Lmax * Lmax) * MP ≤ B ^ (eB + cDAGRulePow + 3 * Lmax + 16) * S := by
    calc 5 * (Lmax * Lmax * Lmax) * MP ≤ B ^ 4 * B ^ (3 * Lmax) * MP :=
          Nat.mul_le_mul_right MP (Nat.mul_le_mul h5 hL3)
      _ = (B ^ 4 * B ^ (3 * Lmax)) * (B ^ (eB + cDAGRulePow + 5) * S) := by dsimp only [MP]
      _ = B ^ (4 + 3 * Lmax) * (B ^ (eB + cDAGRulePow + 5) * S) := by rw [← Nat.pow_add]
      _ = (B ^ (4 + 3 * Lmax) * B ^ (eB + cDAGRulePow + 5)) * S := by rw [Nat.mul_assoc]
      _ = B ^ ((4 + 3 * Lmax) + (eB + cDAGRulePow + 5)) * S := by rw [← Nat.pow_add]
      _ ≤ B ^ (eB + cDAGRulePow + 3 * Lmax + 16) * S :=
          Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear * - hB; omega) (by clear * -; omega))
  let L3M := (Lmax * Lmax * Lmax) * MP
  have hB1' : 40000 * (lenD + 3) * (lenD + 3) * (sA + sB0 + sumD + 4) ≤ 2 * L3M := by
    dsimp only [L3M]; rw [← Nat.mul_assoc]; exact hB1
  have h5sum : L3M + L3M + 2 * L3M + L3M = 5 * L3M := by clear * -; omega
  calc B ^ eP₀ * S + B ^ eSub * S + 40000 * (lenD + 3) * (lenD + 3) * (sA + sB0 + sumD + 4) +
        200 * sH + 2 * cDAGRule * (sH + sA + sB0 + sOrD) + 1200
      = B ^ eP₀ * S + B ^ eSub * S + 40000 * (lenD + 3) * (lenD + 3) * (sA + sB0 + sumD + 4) +
          (200 * sH + 2 * cDAGRule * (sH + sA + sB0 + sOrD) + 1200) := by ac_rfl
    _ ≤ L3M + L3M + 2 * L3M + L3M :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hP0_L hsub_L) hB1') hB2
    _ = 5 * L3M := h5sum
    _ = 5 * (Lmax * Lmax * Lmax) * MP := by dsimp only [L3M]; rw [← Nat.mul_assoc]
    _ ≤ B ^ (eB + cDAGRulePow + 3 * Lmax + 16) * S := htot5

/-- Size monotonicity wrapper for `compileVNC1_exStrR`. -/
private theorem compileVNC1_exStrR_mono {B S d eB eP₀ eSub Lmax : Nat}
    {FΓ FΔ : List BForm} {A B0 : BForm}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (heP0 : eP₀ ≤ eB) (heSub : eSub ≤ eB)
    (hL_G : FΓ.length + 1 ≤ Lmax) (hL_D : FΔ.length + 1 ≤ Lmax)
    (hlenD : FΔ.length + 3 ≤ Lmax) (hL4 : 4 ≤ Lmax)
    (hSA : A.bSize ≤ B ^ eB * S) (hSB : B0.bSize ≤ B ^ eB * S)
    (hsumG : bSumSize FΓ ≤ FΓ.length * (B ^ eB * S))
    (hsumD : bSumSize FΔ ≤ FΔ.length * (B ^ eB * S))
    (hrep : DAGDerives d
      (B ^ eP₀ * S + B ^ eSub * S +
        40000 * (FΔ.length + 3) * (FΔ.length + 3) * (A.bSize + B0.bSize + bSumSize FΔ + 4) +
        200 * (bBigAnd FΓ).bSize +
        2 * cDAGRule * ((bBigAnd FΓ).bSize + A.bSize + B0.bSize + (balOr FΔ).bSize) + 1200)
      (bSeqForm FΓ (B0 :: FΔ))) :
    DAGDerives d (B ^ (eB + cDAGRulePow + 3 * Lmax + 16) * S) (bSeqForm FΓ (B0 :: FΔ)) := by
  have hSDt : bSumSize FΔ ≤ Lmax * (B ^ eB * S) :=
    Nat.le_trans hsumD (Nat.mul_le_mul_right _ (by omega))
  have h1 : 1 ≤ B ^ eB * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hSH : (bBigAnd FΓ).bSize ≤ 2 * Lmax * (B ^ eB * S) := by
    have hsb := bSize_bBigAnd_le FΓ
    have hgm : bSumSize FΓ + B ^ eB * S ≤ Lmax * (B ^ eB * S) := by
      have hm : FΓ.length * (B ^ eB * S) + 1 * (B ^ eB * S) ≤ Lmax * (B ^ eB * S) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hL_G
      rw [Nat.one_mul] at hm; exact Nat.le_trans (Nat.add_le_add_right hsumG _) hm
    rw [Nat.mul_assoc]; clear hrep hSA hSB hsumD hSDt; omega
  have hSD_b : (balOr FΔ).bSize ≤ 2 * Lmax * (B ^ eB * S) := by
    have hsb := bSize_balOr_le FΔ
    have hdm : bSumSize FΔ + B ^ eB * S ≤ Lmax * (B ^ eB * S) := by
      have hm : FΔ.length * (B ^ eB * S) + 1 * (B ^ eB * S) ≤ Lmax * (B ^ eB * S) := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hL_D
      rw [Nat.one_mul] at hm; exact Nat.le_trans (Nat.add_le_add_right hsumD _) hm
    rw [Nat.mul_assoc]; clear hrep hSA hSB hsumG hSH; omega
  exact hrep.mono (Nat.le_refl d)
    (compileVNC1_substStr_size_arith hB hS heP0 heSub hlenD hL4 hSA hSB hSDt hSH hSD_b)

/-- Replacement and depth-checking helper for `compileVNC1_exStrR`. -/
private theorem compileVNC1_exStrR_der {Γ : List SigmaB0Form}
    {Δ : List SigmaB1Form} {Y : Nat} {t : NumTerm} {φ : SigmaB0Form} {F : SigmaB0StrDef}
    {B D S d eP₀ eSub cW dW eW eB Lmax cD dC : Nat}
    {ρ : Nat → Nat} {E : Nat → List BForm} {w : BFormWitList (.s0 (φ.substStr Y F) :: Δ)}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hρ : ∀ y, ρ y ≤ B) (hE : BFormEnvBounded B D S E)
    (heB_G : bformListSizeExp Γ ≤ eB)
    (heB_D : bformS1ListSizeExp (.bExStr Y t φ :: Δ) + eW ≤ eB)
    (hLmax : Lmax = Δ.length + Γ.length + 4)
    (hcD_lo : cW + max (bformListLogCoeff Γ)
      (max (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformLogCoeff) ≤ cD)
    (hdC_lo : dW + max (bformListDepthConst Γ)
      (max (bformS1ListDepthConst (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformDepthConst) +
      Nat.log2 Lmax + 70 ≤ dC)
    (hd : D + cD * (Nat.log2 B + 1) + dC ≤ d)
    (hDD : D ≤ D + cW * (Nat.log2 B + 1) + dW)
    (hw_m : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ w)
    (hWout : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E
      (.bExStr Y t φ :: Δ) (bformStrOfDef ρ E F, w))
    (hder : DAGDerives d (B ^ eP₀ * S)
      (bSeqForm (Γ.map (bformTranslate ρ E))
        (bformTranslateS1List ρ E (.s0 (φ.substStr Y F) :: Δ) w)))
    (hsub : DAGDerives d (B ^ eSub * S)
      ((bformTranslate ρ E (φ.substStr Y F)).iff
        (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ))) :
    bSumSize (Γ.map (bformTranslate ρ E)) ≤ Γ.length * (B ^ eB * S) ∧
    bSumSize (bformTranslateS1List ρ E Δ w) ≤ Δ.length * (B ^ eB * S) ∧
    DAGDerives d
      (B ^ eP₀ * S + B ^ eSub * S +
        40000 * ((bformTranslateS1List ρ E Δ w).length + 3) *
          ((bformTranslateS1List ρ E Δ w).length + 3) *
          ((bformTranslate ρ E (φ.substStr Y F)).bSize +
            (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ).bSize +
            bSumSize (bformTranslateS1List ρ E Δ w) + 4) +
        200 * (bBigAnd (Γ.map (bformTranslate ρ E))).bSize +
        2 * cDAGRule * ((bBigAnd (Γ.map (bformTranslate ρ E))).bSize +
          (bformTranslate ρ E (φ.substStr Y F)).bSize +
          (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ).bSize +
          (balOr (bformTranslateS1List ρ E Δ w)).bSize) + 1200)
      (bSeqForm (Γ.map (bformTranslate ρ E))
        (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ ::
          bformTranslateS1List ρ E Δ w)) := by
  have hb_in := bformS1_seq_bounds hB hS hρ hE hDD hw_m (Γ := Γ) (d := d) (eBase := eB)
    (by
      have hm2 : cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff Δ) ≤ cD := by
        have h1 : bformS1ListLogCoeff Δ ≤
            max (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformLogCoeff :=
          Nat.le_trans (by dsimp only [bformS1ListLogCoeff]; exact Nat.le_max_right _ _) (Nat.le_max_left _ _)
        omega
      have hml := Nat.mul_le_mul_right (Nat.log2 B + 1) hm2
      rw [Nat.add_mul] at hml
      have hdL : max (bformListDepthConst Γ) (bformS1ListDepthConst Δ) ≤
          max (bformListDepthConst Γ)
            (max (bformS1ListDepthConst (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformDepthConst) := by
        have h1 : bformS1ListDepthConst Δ ≤ bformS1ListDepthConst (.bExStr Y t φ :: Δ) := by
          dsimp only [bformS1ListDepthConst]; exact Nat.le_max_right _ _
        omega
      have hlogL : Nat.log2 (max Γ.length Δ.length + 1) ≤ Nat.log2 Lmax :=
        nat_log2_mono (by rw [hLmax]; omega)
      omega)
    heB_G
    (Nat.le_trans (Nat.add_le_add_right (by dsimp only [bformS1ListSizeExp]; exact Nat.le_max_right _ _) eW) heB_D)
  let A := bformTranslate ρ E (φ.substStr Y F)
  let B0 := bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := bformTranslateS1List ρ E Δ w
  have hlogD : Nat.log2 (FΔ.length + 1) ≤ Nat.log2 Lmax := by
    have hlenF : FΔ.length = Δ.length := by dsimp only [FΔ]; exact bformTranslateS1List_length ρ E Δ w
    rw [hlenF]; exact nat_log2_mono (by rw [hLmax]; omega)
  have hm_cD : (cW + max (bformListLogCoeff Γ)
      (max (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformLogCoeff)) * (Nat.log2 B + 1) ≤
      cD * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right (Nat.log2 B + 1) hcD_lo
  rw [Nat.add_mul] at hm_cD
  have hDA : A.bDepth + Nat.log2 (FΔ.length + 1) + 2 ≤ d - 66 := by
    have h1 := bDepth_bformTranslate_le (φ.substStr Y F) B D S hB ρ E hρ hE
    have hm := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (show (φ.substStr Y F).bformLogCoeff ≤ cD by omega)
    dsimp only [A] at h1 ⊢; omega
  have hDB : B0.bDepth + Nat.log2 (FΔ.length + 1) + 2 ≤ d - 66 := by
    have h1 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hWout
    dsimp only [bformTranslateS1List, bMaxDepth] at h1
    have h2 : B0.bDepth ≤ max (bformTranslate ρ (updateEnv E Y (bformStrOfDef ρ E F)) φ).bDepth
        (bMaxDepth (bformTranslateS1List ρ E Δ w)) := by dsimp only [B0]; exact Nat.le_max_left _ _
    have hmL := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (show bformS1ListLogCoeff (.bExStr Y t φ :: Δ) ≤ max (bformListLogCoeff Γ)
        (max (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformLogCoeff) by omega)
    omega
  have hDD_l : bMaxDepth FΔ + Nat.log2 (FΔ.length + 1) + 2 ≤ d - 66 := by
    have h1 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hw_m
    have hDc : bformS1ListDepthConst Δ ≤ bformS1ListDepthConst (.bExStr Y t φ :: Δ) := by
      dsimp only [bformS1ListDepthConst]; exact Nat.le_max_right _ _
    have hmL : bformS1ListLogCoeff Δ * (Nat.log2 B + 1) ≤
        max (bformListLogCoeff Γ)
          (max (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformLogCoeff) *
        (Nat.log2 B + 1) := by
      have hlogD : bformS1ListLogCoeff Δ ≤ bformS1ListLogCoeff (.bExStr Y t φ :: Δ) := by
        dsimp only [bformS1ListLogCoeff]; exact Nat.le_max_right _ _
      exact Nat.mul_le_mul_right _ (by omega)
    dsimp only [FΔ] at h1 hlogD ⊢; omega
  have hDG_l : (bBigAnd FΓ).bDepth ≤ d - 66 := by
    have h1 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ
    have hb := bDepth_bBigAnd_le FΓ (bMaxDepth FΓ) (fun _ hx => bDepth_le_bMaxDepth_of_mem hx)
    have hlogG : Nat.log2 FΓ.length ≤ Nat.log2 Lmax := by
      dsimp only [FΓ]; rw [List.length_map]; exact nat_log2_mono (by rw [hLmax]; omega)
    have hmL := Nat.mul_le_mul_right (Nat.log2 B + 1)
      (show bformListLogCoeff Γ ≤ max (bformListLogCoeff Γ)
        (max (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformLogCoeff) by omega)
    dsimp only [FΓ] at hb h1 hlogG ⊢; omega
  have hd70 : 70 ≤ d := by omega
  have hd_rep : max (bBigAnd FΓ).bDepth
      (max (max A.bDepth B0.bDepth) (bMaxDepth FΔ) + Nat.log2 (FΔ.length + 1) + 2) + 64 ≤ d := by
    clear * - hDA hDB hDD_l hDG_l hd70; omega
  exact ⟨hb_in.2.2.2.1, hb_in.2.2.2.2.1, dag_seq_replace_headR hder hsub hd_rep⟩

/-- Witness-preserving `exStrR` compiler using `bformStrOfDef` and `bform_substStr_iff`. -/
private theorem compileVNC1_exStrR (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (Y : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (F : SigmaB0StrDef) (hlen : F.lenTerm = t)
    (cD₀ dC₀ eP₀ cW₀ dW₀ eW₀ : Nat)
    (h : ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD₀ * (Nat.log2 B + 1) + dC₀ ≤ d →
        ∃ w : BFormWitList (.s0 (φ.substStr Y F) :: Δ),
          BFormWitOk B (D + cW₀ * (Nat.log2 B + 1) + dW₀) eW₀ S ρ E (.s0 (φ.substStr Y F) :: Δ) w ∧
          DAGDerives d (B ^ eP₀ * S)
            (bSeqForm (Γ.map (bformTranslate ρ E))
              (bformTranslateS1List ρ E (.s0 (φ.substStr Y F) :: Δ) w))) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w : BFormWitList (.bExStr Y t φ :: Δ),
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E (.bExStr Y t φ :: Δ) w ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ.map (bformTranslate ρ E))
              (bformTranslateS1List ρ E (.bExStr Y t φ :: Δ) w)) := by
  obtain ⟨cSub, dSub, eSub, hSub⟩ := bform_substStr_iff Y F φ
  let cF := (F.lenTerm.polyExp + 1) * F.bitForm.bformLogCoeff
  let dF := F.bitForm.bformDepthConst
  let eF := F.lenTerm.polyExp * F.bitForm.bformSizeExp
  let cW := max cW₀ cF
  let dW := max dW₀ dF
  let eW := max eW₀ eF
  let eB := max (max eP₀ eSub) (max (bformListSizeExp Γ)
    (max (bformS1ListSizeExp (.bExStr Y t φ :: Δ) + eW) ((φ.substStr Y F).bformSizeExp)))
  let Lmax := Δ.length + Γ.length + 4
  let eP := eB + cDAGRulePow + 3 * Lmax + 16
  let cD := max (max cD₀ cSub) (cW + max (bformListLogCoeff Γ)
    (max (bformS1ListLogCoeff (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformLogCoeff))
  let dC := max (max dC₀ dSub) (dW + max (bformListDepthConst Γ)
    (max (bformS1ListDepthConst (.bExStr Y t φ :: Δ)) (φ.substStr Y F).bformDepthConst) +
    Nat.log2 Lmax + 70)
  refine ⟨cD, dC, eP, cW, dW, eW, fun B D S d hB hS ρ E hρ hE hLen hd => ?_⟩
  have hd0 : D + cD₀ * (Nat.log2 B + 1) + dC₀ ≤ d := by
    have hc_le : cD₀ ≤ cD := by
      dsimp only [cD]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) hc_le
    omega
  obtain ⟨w, hw, hder⟩ := h B D S d hB hS ρ E hρ hE hLen hd0
  obtain ⟨_, hFb⟩ := bformStrOfDef_bounded hB hS ρ E F hρ hE
  let fs := bformStrOfDef ρ E F
  have hfs_len : fs.length = t.evalLen ρ (fun U => (E U).length) := by
    dsimp only [fs]; rw [bformStrOfDef_length, hlen]
  have hfs_bd : ∀ f ∈ fs, f.bDepth ≤ D + cW * (Nat.log2 B + 1) + dW ∧ f.bSize ≤ B ^ eW * S := by
    intro f hf
    have ⟨hf1, hf2⟩ := hFb f hf
    have hm1 : cF * (Nat.log2 B + 1) ≤ cW * (Nat.log2 B + 1) :=
      Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cW₀ cF)
    have hpow : B ^ eF * S ≤ B ^ eW * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
    change f.bDepth ≤ D + cF * (Nat.log2 B + 1) + dF at hf1
    have hdW_le : dF ≤ dW := by dsimp only [dW]; exact Nat.le_max_right dW₀ dF
    exact ⟨by omega, Nat.le_trans hf2 hpow⟩
  have hw_m : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ w :=
    hw.mono (by omega) (Nat.le_refl B)
      (by have hm : cW₀ * (Nat.log2 B + 1) ≤ cW * (Nat.log2 B + 1) :=
            Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cW₀ cF)
          dsimp only [dW]; omega)
      (Nat.le_max_left _ _) (Nat.le_refl S)
  have hWout : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E (.bExStr Y t φ :: Δ) (fs, w) :=
    ⟨hfs_len, hfs_bd, hw_m⟩
  refine ⟨(fs, w), hWout, ?_⟩
  have hDD : D ≤ D + cW * (Nat.log2 B + 1) + dW := by omega
  have hsub := hSub B D S d hB hS ρ E hρ hE (by
    have hc_le : cSub ≤ cD := by
      dsimp only [cD]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hd_le : dSub ≤ dC := by
      dsimp only [dC]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) hc_le
    omega)
  obtain ⟨hsumG, hsumD, hrep⟩ := compileVNC1_exStrR_der (eB := eB) (Lmax := Lmax) (cD := cD) (dC := dC)
    hB hS hρ hE (by dsimp only [eB]; omega) (by dsimp only [eB]; omega) rfl
    (by dsimp only [cD]; exact Nat.le_max_right _ _) (by dsimp only [dC]; exact Nat.le_max_right _ _)
    hd hDD hw_m hWout hder hsub
  let A := bformTranslate ρ E (φ.substStr Y F)
  let B0 := bformTranslate ρ (updateEnv E Y fs) φ
  let FΓ := Γ.map (bformTranslate ρ E)
  let FΔ := bformTranslateS1List ρ E Δ w
  have hSA : A.bSize ≤ B ^ eB * S :=
    Nat.le_trans (bSize_bformTranslate_le (φ.substStr Y F) B D S hB hS ρ E hρ hE)
      (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eB]; omega)))
  have hSB : B0.bSize ≤ B ^ eB * S := by
    let eT := max 1 t.polyExp
    let B₁ := B ^ eT
    have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
    have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
    have hS1 : 1 ≤ B ^ eW * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have hEbase : BFormEnvBounded B₁ (D + cW * (Nat.log2 B + 1) + dW) (B ^ eW * S) E :=
      hE.mono hB1_ge hDD (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))
    have hfsL : fs.length ≤ B₁ := by
      rw [hfs_len]; exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
        (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
    have hE_upd := bformEnvBounded_update hEbase Y fs hfsL hfs_bd
    have hsz := bSize_bformTranslate_le φ B₁ (D + cW * (Nat.log2 B + 1) + dW) (B ^ eW * S)
      hB1 hS1 ρ (updateEnv E Y fs) (fun x => Nat.le_trans (hρ x) hB1_ge) hE_upd
    have hpow : B₁ ^ φ.bformSizeExp * (B ^ eW * S) = B ^ (eT * φ.bformSizeExp + eW) * S := by
      dsimp only [B₁]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
    have hexp : eT * φ.bformSizeExp + eW ≤ eB := by
      have h1 : eT * φ.bformSizeExp ≤ bformS1ListSizeExp (.bExStr Y t φ :: Δ) := by
        dsimp only [eT, bformS1ListSizeExp]; exact Nat.le_max_left _ _
      dsimp only [eB]; omega
    exact Nat.le_trans hsz (hpow ▸ Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hexp))
  have hlenG : FΓ.length = Γ.length := by dsimp only [FΓ]; exact List.length_map _
  have hlenF : FΔ.length = Δ.length := by dsimp only [FΔ]; exact bformTranslateS1List_length ρ E Δ w
  have hres := compileVNC1_exStrR_mono (eB := eB) (Lmax := Lmax) hB hS
    (by dsimp only [eB]; omega) (by dsimp only [eB]; omega)
    (by rw [hlenG]; dsimp only [Lmax]; omega) (by rw [hlenF]; dsimp only [Lmax]; omega)
    (by rw [hlenF]; dsimp only [Lmax]; omega) (by dsimp only [Lmax]; omega)
    hSA hSB (by rw [hlenG]; exact hsumG) (by rw [hlenF]; exact hsumD) hrep
  change DAGDerives d (B ^ (eB + cDAGRulePow + 3 * Lmax + 16) * S) (bSeqForm FΓ (B0 :: FΔ))
  exact hres

/-- Witness-preserving `exStrRename` compiler reusing `E Z` directly via `bformTranslate_renameStr`. -/
private theorem compileVNC1_exStrRename (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form) (hL : (Z, t) ∈ L)
    (cD₀ dC₀ eP₀ cW₀ dW₀ eW₀ : Nat)
    (h : ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD₀ * (Nat.log2 B + 1) + dC₀ ≤ d →
        ∃ w : BFormWitList (.s0 (sigmaB0RenameStr Y Z φ) :: Δ),
          BFormWitOk B (D + cW₀ * (Nat.log2 B + 1) + dW₀) eW₀ S ρ E
            (.s0 (sigmaB0RenameStr Y Z φ) :: Δ) w ∧
          DAGDerives d (B ^ eP₀ * S)
            (bSeqForm (Γ.map (bformTranslate ρ E))
              (bformTranslateS1List ρ E (.s0 (sigmaB0RenameStr Y Z φ) :: Δ) w))) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w : BFormWitList (.bExStr Y t φ :: Δ),
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E (.bExStr Y t φ :: Δ) w ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ.map (bformTranslate ρ E))
              (bformTranslateS1List ρ E (.bExStr Y t φ :: Δ) w)) := by
  refine ⟨cD₀, dC₀, eP₀, cW₀, dW₀, eW₀, fun B D S d hB hS ρ E hρ hE hLen hd => ?_⟩
  obtain ⟨w, hw, hder⟩ := h B D S d hB hS ρ E hρ hE hLen hd
  refine ⟨(E Z, w), ⟨hLen (Z, t) hL, fun f hf => ?_, hw⟩, ?_⟩
  · have ⟨hfD, hfS⟩ := hE.2 Z f hf
    have hpow : S ≤ B ^ eW₀ * S := Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega))
    exact ⟨by omega, Nat.le_trans hfS hpow⟩
  · dsimp only [bformTranslateS1List] at hder ⊢
    rwa [← bformTranslate_renameStr Y Z E φ ρ]

/-- Pure-`Nat` budget bound for the `fs` comprehension conjunction in `compileVNC1_comp`. -/
private theorem compileVNC1_comp_hand_arith {B S eB eT eW fsLen fsSum : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S) (hFs_len : fsLen ≤ B ^ eT) (heW : eW ≤ eB)
    (hFs_sz : fsSum ≤ B ^ (eT + eW + 4) * S) :
    fsLen * (cDAGRule * B ^ eW * S + 100) + (2 * fsLen + 1) * (1000 * 1 + 2000) +
      1000 * fsLen * fsSum ≤ B ^ (eB + 2 * eT + cDAGRulePow + 7) * S := by
  let B₁ := B ^ eT
  let M0 := B ^ eB * S
  let MP0 := B ^ (eB + 2 * eT + cDAGRulePow + 5) * S
  let MP := B ^ (eB + 2 * eT + cDAGRulePow + 7) * S
  have hM0_pos : 1 ≤ M0 := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hcDAG : 2000 ≤ cDAGRule := cDAGRule_ge_2000
  have hC : 60000 * (cDAGRule + 2000) ≤ B ^ cDAGRulePow := cDAGRule_le_pow hB
  have heW_B : B ^ eW * S ≤ M0 := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) heW)
  have hM0_cD : 60000 * (cDAGRule + 2000) * (B₁ * M0) ≤ MP0 := by
    have hpow : B ^ cDAGRulePow * (B₁ * M0) = B ^ (eB + eT + cDAGRulePow) * S := by
      dsimp only [B₁, M0]
      calc B ^ cDAGRulePow * (B ^ eT * (B ^ eB * S))
          = (B ^ eB * B ^ eT * B ^ cDAGRulePow) * S := by ac_rfl
        _ = B ^ (eB + eT + cDAGRulePow) * S := by rw [← Nat.pow_add, ← Nat.pow_add]
    have hle : eB + eT + cDAGRulePow ≤ eB + 2 * eT + cDAGRulePow + 5 := by
      clear * -; omega
    calc 60000 * (cDAGRule + 2000) * (B₁ * M0) ≤ B ^ cDAGRulePow * (B₁ * M0) :=
          Nat.mul_le_mul_right _ hC
      _ = B ^ (eB + eT + cDAGRulePow) * S := hpow
      _ ≤ MP0 := Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by clear hC; omega) hle)
  have hMP2 : 1000 * B₁ * (B ^ (eT + eW + 4) * S) ≤ MP0 := by
    have h4_le : B ^ 4 ≤ B ^ 5 := Nat.pow_le_pow_right (by clear hC hM0_cD; omega) (by decide)
    have h1000 : 1000 ≤ 60000 * (cDAGRule + 2000) := by
      calc 1000 ≤ 60000 * 2000 := by decide
        _ ≤ 60000 * (cDAGRule + 2000) := Nat.mul_le_mul_left 60000 (Nat.le_add_left 2000 cDAGRule)
    have hstep1 : B₁ * (B ^ (eT + eW + 4) * S) ≤ B₁ * (B ^ 4 * (B₁ * M0)) := by
      refine Nat.mul_le_mul_left B₁ ?_
      calc B ^ (eT + eW + 4) * S = B ^ 4 * (B ^ eT * (B ^ eW * S)) := by
            rw [← Nat.mul_assoc (B ^ eT), ← Nat.pow_add, ← Nat.mul_assoc (B ^ 4), ← Nat.pow_add,
              show 4 + (eT + eW) = eT + eW + 4 by clear hC hM0_cD h1000; omega]
        _ ≤ B ^ 4 * (B ^ eT * M0) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ heW_B)
    calc 1000 * B₁ * (B ^ (eT + eW + 4) * S) = 1000 * (B₁ * (B ^ (eT + eW + 4) * S)) := by ac_rfl
      _ ≤ 1000 * (B₁ * (B ^ 4 * (B₁ * M0))) := Nat.mul_le_mul_left 1000 hstep1
      _ = B ^ 4 * (1000 * (B₁ * (B₁ * M0))) := by ac_rfl
      _ ≤ B ^ 5 * (B ^ cDAGRulePow * (B₁ * (B₁ * M0))) :=
          Nat.mul_le_mul h4_le (Nat.le_trans (Nat.mul_le_mul_right _ h1000) (Nat.mul_le_mul_right _ hC))
      _ = MP0 := by
          dsimp only [MP0, B₁, M0]
          rw [← Nat.mul_assoc (B ^ eT) (B ^ eB), ← Nat.pow_add, ← Nat.mul_assoc (B ^ eT), ← Nat.pow_add,
            ← Nat.mul_assoc (B ^ cDAGRulePow), ← Nat.pow_add, ← Nat.mul_assoc (B ^ 5), ← Nat.pow_add]
          congr 1; congr 1; clear hC hM0_cD h1000; omega
  have hterm1 : fsLen * (cDAGRule * B ^ eW * S + 100) ≤ MP0 := by
    have hm1 : cDAGRule * B ^ eW * S + 100 ≤ (cDAGRule + 100) * M0 := by
      have h100 : 100 ≤ 100 * M0 := Nat.le_mul_of_pos_right 100 hM0_pos
      calc cDAGRule * B ^ eW * S + 100 = cDAGRule * (B ^ eW * S) + 100 := by rw [Nat.mul_assoc]
        _ ≤ cDAGRule * M0 + 100 * M0 := Nat.add_le_add (Nat.mul_le_mul_left cDAGRule heW_B) h100
        _ = (cDAGRule + 100) * M0 := (Nat.add_mul _ _ _).symm
    have hC_le : cDAGRule + 100 ≤ 60000 * (cDAGRule + 2000) := by
      have hc1 : cDAGRule + 100 ≤ cDAGRule + 2000 := Nat.add_le_add_left (by decide) cDAGRule
      exact Nat.le_trans hc1 (Nat.le_mul_of_pos_left _ (by decide))
    exact Nat.le_trans (Nat.mul_le_mul hFs_len hm1) (by
      calc B₁ * ((cDAGRule + 100) * M0) = (cDAGRule + 100) * (B₁ * M0) := by ac_rfl
        _ ≤ 60000 * (cDAGRule + 2000) * (B₁ * M0) := Nat.mul_le_mul_right _ hC_le
        _ ≤ MP0 := hM0_cD)
  have hterm2 : (2 * fsLen + 1) * (1000 * 1 + 2000) ≤ MP0 := by
    have hposB1 : 1 ≤ B₁ := Nat.pow_pos (by clear hC hM0_cD; omega)
    have h9k : (2 * fsLen + 1) * (1000 * 1 + 2000) ≤ 9000 * (B₁ * M0) := by
      have h2f : 2 * fsLen + 1 ≤ 3 * B₁ := by
        have := Nat.mul_le_mul_left 2 hFs_len
        have h3eq : 2 * B₁ + 1 * B₁ = 3 * B₁ := (Nat.add_mul 2 1 B₁).symm
        rw [Nat.one_mul] at h3eq
        exact Nat.le_trans (Nat.add_le_add this hposB1) (Nat.le_of_eq h3eq)
      calc _ ≤ 3 * B₁ * 3000 := Nat.mul_le_mul_right 3000 h2f
        _ = 9000 * B₁ := by ac_rfl
        _ ≤ 9000 * (B₁ * M0) := Nat.mul_le_mul_left 9000 (Nat.le_mul_of_pos_right B₁ hM0_pos)
    have h9_le : 9000 ≤ 60000 * (cDAGRule + 2000) := by
      calc 9000 ≤ 60000 * 2000 := by decide
        _ ≤ 60000 * (cDAGRule + 2000) := Nat.mul_le_mul_left 60000 (Nat.le_add_left 2000 cDAGRule)
    exact Nat.le_trans h9k (Nat.le_trans (Nat.mul_le_mul_right _ h9_le) hM0_cD)
  have hterm3 : 1000 * fsLen * fsSum ≤ MP0 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hFs_len) hFs_sz) hMP2
  have h4 : 4 ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hB hB
  clear hB hS hFs_len heW hFs_sz hM0_pos hcDAG hC heW_B hM0_cD hMP2 B₁ M0
  calc fsLen * (cDAGRule * B ^ eW * S + 100) + (2 * fsLen + 1) * (1000 * 1 + 2000) +
        1000 * fsLen * fsSum
      ≤ MP0 + MP0 + MP0 := Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
    _ = 3 * MP0 := by rw [← Nat.two_mul, ← Nat.succ_mul]
    _ ≤ 4 * MP0 := Nat.mul_le_mul_right MP0 (by decide)
    _ ≤ B ^ 2 * MP0 := Nat.mul_le_mul_right MP0 h4
    _ = MP := by dsimp only [MP, MP0]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 2), ← Nat.pow_add]

/-- Pure-`Nat` size arithmetic for `compileVNC1_comp`. -/
private theorem compileVNC1_comp_size_arith
    {B S eB eT Lmax lenSum lenG lenD sG sHead sD sHand : Nat}
    (hB : 2 ≤ B) (hS : 1 ≤ S)
    (hlen : lenSum ≤ Lmax) (hL_ge : lenG + (lenD + 1) + (lenD + 1) + 4 ≤ Lmax) (hLpos : 1 ≤ Lmax)
    (h1g : sG ≤ lenG * (B ^ eB * S)) (h3 : sHead ≤ (lenD + 1) * (B ^ eB * S))
    (h2d : sD ≤ (lenD + 1) * (B ^ eB * S))
    (hHand : sHand ≤ B ^ (eB + 2 * eT + cDAGRulePow + 7) * S) :
    sHand + 4000 * lenSum * lenSum * (sG + sHead + sD + 4) ≤
      B ^ (eB + 2 * eT + cDAGRulePow + 3 * Lmax + 19) * S := by
  let M0 := B ^ eB * S
  let MP := B ^ (eB + 2 * eT + cDAGRulePow + 7) * S
  have hM0_pos : 1 ≤ M0 := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hM0_MP : M0 ≤ MP := by
    have hle : eB ≤ eB + 2 * eT + cDAGRulePow + 7 := by clear * -; omega
    exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) hle)
  have hsumM : sG + sHead + sD + 4 ≤ Lmax * M0 := by
    have h4M : 4 ≤ 4 * M0 := Nat.le_mul_of_pos_right 4 hM0_pos
    have hm := Nat.mul_le_mul_right M0 hL_ge
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hm
    have hs3 : sG + sHead + sD + 4 ≤ lenG * M0 + (lenD + 1) * M0 + (lenD + 1) * M0 + 4 * M0 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1g h3) h2d) h4M
    exact Nat.le_trans hs3 hm
  have hS_le : sG + sHead + sD + 4 ≤ Lmax * MP :=
    Nat.le_trans hsumM (Nat.mul_le_mul_left Lmax hM0_MP)
  have ⟨_, hL3⟩ := le_pow_cube hB Lmax
  have h4001 : 4001 ≤ B ^ 12 := Nat.le_trans (by decide : 4001 ≤ 2 ^ 12) (Nat.pow_le_pow_left hB 12)
  have hL3_pos : 1 ≤ Lmax * Lmax * Lmax := Nat.mul_pos (Nat.mul_pos hLpos hLpos) hLpos
  have hm3 : 4000 * lenSum * lenSum ≤ 4000 * Lmax * Lmax :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4000 hlen) hlen
  have hm4 : 4000 * lenSum * lenSum * (sG + sHead + sD + 4) ≤ 4000 * (Lmax * Lmax * Lmax) * MP := by
    have heq : 4000 * Lmax * Lmax * (Lmax * MP) = 4000 * (Lmax * Lmax * Lmax) * MP := by ac_rfl
    exact Nat.le_trans (Nat.mul_le_mul hm3 hS_le) (Nat.le_of_eq heq)
  have hmp1 : sHand ≤ 1 * (Lmax * Lmax * Lmax) * MP := by
    rw [Nat.one_mul]; exact Nat.le_trans hHand (Nat.le_mul_of_pos_left MP hL3_pos)
  calc sHand + 4000 * lenSum * lenSum * (sG + sHead + sD + 4)
      ≤ 1 * (Lmax * Lmax * Lmax) * MP + 4000 * (Lmax * Lmax * Lmax) * MP := Nat.add_le_add hmp1 hm4
    _ = 4001 * (Lmax * Lmax * Lmax) * MP := by rw [← Nat.add_mul, ← Nat.add_mul]
    _ ≤ B ^ 12 * B ^ (3 * Lmax) * MP := Nat.mul_le_mul_right MP (Nat.mul_le_mul h4001 hL3)
    _ ≤ B ^ (eB + 2 * eT + cDAGRulePow + 3 * Lmax + 19) * S := by
        dsimp only [MP]
        rw [← Nat.mul_assoc (B ^ 12 * B ^ (3 * Lmax)), ← Nat.pow_add, ← Nat.pow_add]
        exact Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega))

/-- Witness-preserving `Σ^B_0`-comprehension (`comp`) compiler using `bformStrOfDef`. -/
private theorem compileVNC1_comp (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
    (hY_t : t.hasStrVar Y = false) (hY_ψ : ψ.hasStrVar Y = false) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w : BFormWitList (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ),
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E
            (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ) w ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ.map (bformTranslate ρ E))
              (bformTranslateS1List ρ E
                (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ) w)) := by
  let φComp := SigmaB0Form.bAll x t (.iff (.mem (.var x) Y) ψ)
  let eT := max 1 t.polyExp
  let cW := (eT + 1) * ψ.bformLogCoeff
  let dW := ψ.bformDepthConst
  let eW := eT * ψ.bformSizeExp
  let eB := max (bformListSizeExp Γ) (bformS1ListSizeExp (.bExStr Y t φComp :: Δ) + eW)
  let Lmax := Γ.length + 2 * Δ.length + 8
  let eP := eB + 2 * eT + cDAGRulePow + 3 * Lmax + 19
  let cD := max (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φComp :: Δ)))
    (eT + cW)
  let dC := max (dW + max (bformListDepthConst Γ) (bformS1ListDepthConst (.bExStr Y t φComp :: Δ)) +
    Nat.log2 Lmax + 70) (dW + 70)
  refine ⟨cD, dC, eP, cW, dW, eW, fun B D S d hB hS ρ E hρ hE _ hd => ?_⟩
  let m := t.evalLen ρ (fun U => (E U).length)
  let F : List BForm := (List.range m).map fun i => bformTranslate (updateEnv ρ x i) E ψ
  let B₁ := B ^ eT
  have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
  have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
  have hm_le : m ≤ B₁ := Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
    (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
  have hlogB1 : Nat.log2 B₁ + 1 ≤ (eT + 1) * (Nat.log2 B + 1) := by
    have := nat_log2_pow_le B eT; rw [Nat.add_mul, Nat.one_mul]; dsimp only [B₁]; omega
  have hF_b : ∀ f ∈ F, f.bDepth ≤ D + cW * (Nat.log2 B + 1) + dW ∧ f.bSize ≤ B ^ eW * S := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hilt : i < m := List.mem_range.mp hi
    have hρ' : ∀ y, updateEnv ρ x i y ≤ B₁ := fun y => by
      by_cases hy : y = x
      · subst hy; rw [updateEnv_same]; omega
      · rw [updateEnv_ne _ _ hy]; exact Nat.le_trans (hρ y) hB1_ge
    have hD := bDepth_bformTranslate_le ψ B₁ D S hB1 (updateEnv ρ x i) E hρ'
      (hE.mono hB1_ge (Nat.le_refl D) (Nat.le_refl S))
    have hmul : ψ.bformLogCoeff * (Nat.log2 B₁ + 1) ≤ cW * (Nat.log2 B + 1) := by
      have h1 := Nat.mul_le_mul_left ψ.bformLogCoeff hlogB1
      rw [← Nat.mul_assoc, Nat.mul_comm ψ.bformLogCoeff (eT + 1)] at h1; exact h1
    have hsz := bSize_bformTranslate_le ψ B₁ D S hB1 hS (updateEnv ρ x i) E hρ'
      (hE.mono hB1_ge (Nat.le_refl D) (Nat.le_refl S))
    rw [show B₁ ^ ψ.bformSizeExp = B ^ eW by dsimp only [B₁, eW]; rw [← Nat.pow_mul]] at hsz
    exact ⟨by dsimp only [dW]; omega, hsz⟩
  let W_tail := BFormWitList.dummy ρ E Δ
  have hW_tail : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ W_tail :=
    BFormWitOk_dummy (by omega) hS ρ E Δ
  have hW : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E (.bExStr Y t φComp :: Δ) (F, W_tail) :=
    ⟨by dsimp only [F]; rw [List.length_map, List.length_range], hF_b, hW_tail⟩
  refine ⟨(F, W_tail), hW, ?_⟩
  have hDD : D ≤ D + cW * (Nat.log2 B + 1) + dW := by omega
  have hbds := bformS1_seq_bounds hB hS hρ hE hDD hW (Γ := Γ) (d := d) (eBase := eB)
    (by
      have hm : (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φComp :: Δ))) *
          (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
        dsimp only [cD]
        exact Nat.mul_le_mul_right (Nat.log2 B + 1)
          (Nat.le_max_left (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φComp :: Δ)))
            (eT + cW))
      rw [Nat.add_mul] at hm
      have hlogL : Nat.log2 (max Γ.length (.bExStr Y t φComp :: Δ).length + 1) ≤ Nat.log2 Lmax :=
        nat_log2_mono (by dsimp only [Lmax, List.length_cons]; omega)
      have hdC : dW + max (bformListDepthConst Γ) (bformS1ListDepthConst (.bExStr Y t φComp :: Δ)) +
          Nat.log2 Lmax + 70 ≤ dC := by
        dsimp only [dC]; exact Nat.le_max_left _ _
      omega)
    (by dsimp only [eB]; omega) (by dsimp only [eB]; omega)
  have ht_eq : t.evalLen ρ (fun U => (updateEnv E Y F U).length) = m := by
    have hL : (fun U => (updateEnv E Y F U).length) = updateEnv (fun U => (E U).length) Y F.length := by
      funext U; by_cases hU : U = Y <;> simp [updateEnv, hU]
    rw [hL, evalLen_updateStr_unused Y F.length ρ _ t hY_t]
  let fs : List BForm := (List.range m).map fun i =>
    bformTranslate (updateEnv ρ x i) (updateEnv E Y F) (.iff (.mem (.var x) Y) ψ)
  have hcomp_eq : bformTranslate ρ (updateEnv E Y F) φComp = bBigAnd fs := by
    dsimp only [φComp, bformTranslate, fs]; rw [ht_eq]
  have hfs_iff : ∀ i < m, bformTranslate (updateEnv ρ x i) (updateEnv E Y F) (.iff (.mem (.var x) Y) ψ) =
      .and (.or (.neg (bformTranslate (updateEnv ρ x i) E ψ)) (bformTranslate (updateEnv ρ x i) E ψ))
           (.or (.neg (bformTranslate (updateEnv ρ x i) E ψ)) (bformTranslate (updateEnv ρ x i) E ψ)) :=
    fun i hi => by
      dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, bformTranslate, NumTerm.evalLen]
      rw [updateEnv_same, updateEnv_same, bformTranslate_updateStr_unused Y F E ψ _ hY_ψ]
      have hget : F.getD i .bot = bformTranslate (updateEnv ρ x i) E ψ := by
        dsimp only [F]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
          Option.map_some, Option.getD_some]
      rw [hget]
  have hm_log : Nat.log2 fs.length ≤ eT * (Nat.log2 B + 1) := by
    rw [show fs.length = m by dsimp only [fs]; rw [List.length_map, List.length_range]]
    have h1 := nat_log2_mono hm_le
    have h2 := nat_log2_pow_le B eT
    dsimp only [B₁] at h1; omega
  have hfor : ∀ i < fs.length, DAGDerives d (cDAGRule * B ^ eW * S + 100) (.imp .top (fs.getD i .top)) := by
    intro i hi
    have hi' : i < m := by dsimp only [fs] at hi; rw [List.length_map, List.length_range] at hi; exact hi
    have hget : fs.getD i .top =
        bformTranslate (updateEnv ρ x i) (updateEnv E Y F) (.iff (.mem (.var x) Y) ψ) := by
      dsimp only [fs]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
        Option.map_some, Option.getD_some]
    rw [hget, hfs_iff i hi']
    let g := bformTranslate (updateEnv ρ x i) E ψ
    have ⟨hgD, hgS⟩ := hF_b g (List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩)
    let sRefl : BSchema := .imp .top (.and (.or (.neg (.atom 0)) (.atom 0)) (.or (.neg (.atom 0)) (.atom 0)))
    have hbD : ∀ φ0 ∈ [g], φ0.bDepth ≤ g.bDepth := fun φ0 hφ0 => by
      rw [List.mem_singleton.mp hφ0]
    have hbS : ∀ φ0 ∈ [g], φ0.bSize ≤ g.bSize := fun φ0 hφ0 => by
      rw [List.mem_singleton.mp hφ0]
    have hm_cD : cW * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_left cW eT) (Nat.le_max_right _ _))
    have ht := dag_rule4 sRefl rfl (by decide) (by decide) (by decide) [g] g.bDepth g.bSize d
      g.bSize_pos hbD hbS (by dsimp only [dC, dW] at hgD hd ⊢; omega)
    change DAGDerives d _ (.imp .top (.and (.or (.neg g) g) (.or (.neg g) g))) at ht
    refine ht.mono (Nat.le_refl d) ?_
    have hmul : cDAGRule * g.bSize ≤ cDAGRule * (B ^ eW * S) := Nat.mul_le_mul_left cDAGRule hgS
    rw [← Nat.mul_assoc] at hmul; omega
  have hFs_d : bMaxDepth fs ≤ D + cW * (Nat.log2 B + 1) + dW + 3 := by
    rw [bMaxDepth_le_iff]; intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    have hi' : i < m := List.mem_range.mp hi
    rw [hfs_iff i hi']
    have ⟨hgD, _⟩ := hF_b _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
    simp only [BForm.bDepth]; omega
  have hFs_sz : bSumSize fs ≤ B ^ (eT + eW + 4) * S := by
    have hmem : ∀ f ∈ fs, f.bSize ≤ 16 * (B ^ eW * S) := by
      intro f hf
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
      have hi' : i < m := List.mem_range.mp hi
      rw [hfs_iff i hi']
      have ⟨_, hgS⟩ := hF_b _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
      have hpos : 1 ≤ B ^ eW * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
      simp only [BForm.bSize]; omega
    have hsum := bSumSize_le_length_mul (16 * (B ^ eW * S)) fs hmem
    rw [show fs.length = m by dsimp only [fs]; rw [List.length_map, List.length_range]] at hsum
    have h16 : 16 ≤ B ^ 4 := by
      calc 16 = 2 ^ 4 := rfl
        _ ≤ B ^ 4 := Nat.pow_le_pow_left hB 4
    calc bSumSize fs ≤ m * (16 * (B ^ eW * S)) := hsum
      _ ≤ B₁ * (B ^ 4 * (B ^ eW * S)) := Nat.mul_le_mul hm_le (Nat.mul_le_mul_right _ h16)
      _ = B ^ (eT + eW + 4) * S := by
          dsimp only [B₁]; rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
          congr 1; congr 1; omega
  have hand := dag_bBigAnd_intro .top fs hfor (by
    have htop : BForm.top.bDepth = 0 := rfl
    have hm : (eT + cW) * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
      dsimp only [cD]; exact Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right _ (eT + cW))
    rw [Nat.add_mul] at hm
    have hdC : dW + 70 ≤ dC := by dsimp only [dC]; exact Nat.le_max_right _ _
    rw [htop]
    omega)
  let sHand := fs.length * (cDAGRule * B ^ eW * S + 100) +
    (2 * fs.length + 1) * (1000 * BForm.top.bSize + 2000) +
    1000 * fs.length * bSumSize fs
  have hcomp_der : DAGDerives d sHand (bSeqForm [] [bformTranslate ρ (updateEnv E Y F) φComp]) := by
    rw [bSeqForm, bBigAnd.eq_def, balOr.eq_def, hcomp_eq]; exact hand
  have hst := dag_struct (Γ₂ := Γ.map (bformTranslate ρ E))
    (Δ₂ := bformTranslateS1List ρ E (.bExStr Y t φComp :: Δ) (F, W_tail))
    hcomp_der (fun _ h => by cases h)
    (fun x hx => by
      rw [List.mem_singleton.mp hx]
      dsimp only [bformTranslateS1List]
      exact List.mem_cons_self)
    (by
      have h1 := bMaxDepth_map_bformTranslate_le hB hE ρ hρ Γ
      have h2 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hW
      have hm : (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φComp :: Δ))) *
          (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) := by
        dsimp only [cD]
        exact Nat.mul_le_mul_right (Nat.log2 B + 1)
          (Nat.le_max_left (cW + max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φComp :: Δ)))
            (eT + cW))
      rw [Nat.add_mul] at hm
      have hmlG := Nat.mul_le_mul_right (Nat.log2 B + 1)
        (Nat.le_max_left (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φComp :: Δ)))
      have hmlD := Nat.mul_le_mul_right (Nat.log2 B + 1)
        (Nat.le_max_right (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y t φComp :: Δ)))
      have hdC : dW + max (bformListDepthConst Γ) (bformS1ListDepthConst (.bExStr Y t φComp :: Δ)) +
          Nat.log2 Lmax + 70 ≤ dC := by
        dsimp only [dC]; exact Nat.le_max_left _ _
      have hc0 : (bformTranslate ρ (updateEnv E Y F) φComp).bDepth ≤
          bMaxDepth (bformTranslateS1List ρ E (.bExStr Y t φComp :: Δ) (F, W_tail)) := by
        dsimp only [bformTranslateS1List, bMaxDepth]; exact Nat.le_max_left _ _
      have hlogG : Nat.log2 (Γ.map (bformTranslate ρ E)).length ≤ Nat.log2 Lmax := by
        rw [List.length_map]; exact nat_log2_mono (by dsimp only [Lmax]; omega)
      have hlogD : Nat.log2 (bformTranslateS1List ρ E (.bExStr Y t φComp :: Δ) (F, W_tail)).length ≤
          Nat.log2 Lmax := by
        rw [bformTranslateS1List_length ρ E (.bExStr Y t φComp :: Δ) (F, W_tail)]
        exact nat_log2_mono (by dsimp only [Lmax, List.length_cons]; omega)
      have hb0 : bMaxDepth ([] : List BForm) = 0 := rfl
      have hb1 : bMaxDepth [bformTranslate ρ (updateEnv E Y F) φComp] =
          (bformTranslate ρ (updateEnv E Y F) φComp).bDepth := by simp [bMaxDepth]
      have hl0 : ([] : List BForm).length = 0 := rfl
      have hl1 : ([bformTranslate ρ (updateEnv E Y F) φComp] : List BForm).length = 1 := rfl
      have hz0 : Nat.log2 0 = 0 := rfl
      have hz1 : Nat.log2 1 = 0 := rfl
      rw [hb0, hb1, hl0, hl1, hz0, hz1]
      clear hcomp_der hand hfor hbds hW hW_tail hF_b
      omega)
  refine hst.mono (Nat.le_refl d) ?_
  have h1_g := hbds.2.2.2.1
  have h2_d := hbds.2.2.2.2.1
  have hlenEq : ([] : List BForm).length + (Γ.map (bformTranslate ρ E)).length +
      ([bformTranslate ρ (updateEnv E Y F) φComp] : List BForm).length +
      (bformTranslateS1List ρ E (.bExStr Y t φComp :: Δ) (F, W_tail)).length + 4 ≤ Lmax := by
    rw [bformTranslateS1List_length ρ E (.bExStr Y t φComp :: Δ) (F, W_tail)]
    simp only [List.length_nil, List.length_map, List.length_cons, Lmax]
    omega
  have h3 : (bformTranslate ρ (updateEnv E Y F) φComp).bSize ≤ (Δ.length + 1) * (B ^ eB * S) := by
    dsimp only [bformTranslateS1List, bSumSize] at h2_d
    have := Nat.le_trans (Nat.le_add_right _ _) h2_d
    rw [List.length_cons] at this; exact this
  have h2_d' : bSumSize (bformTranslateS1List ρ E (.bExStr Y t φComp :: Δ) (F, W_tail)) ≤
      (Δ.length + 1) * (B ^ eB * S) := by
    simpa only [List.length_cons] using h2_d
  have h0 : bSumSize ([] : List BForm) = 0 := rfl
  have hsing : bSumSize [bformTranslate ρ (updateEnv E Y F) φComp] =
      (bformTranslate ρ (updateEnv E Y F) φComp).bSize := by simp [bSumSize]
  rw [h0, hsing, Nat.zero_add]
  have hFs_len : fs.length ≤ B₁ := by
    dsimp only [fs]; rw [List.length_map, List.length_range]; exact hm_le
  have htop : BForm.top.bSize = 1 := rfl
  have hB1_pow : sHand ≤ B ^ (eB + 2 * eT + cDAGRulePow + 7) * S := by
    dsimp only [sHand]; rw [htop]
    exact compileVNC1_comp_hand_arith hB hS hFs_len
      (by dsimp only [eB, bformS1ListSizeExp]; exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_right _ _))
      hFs_sz
  clear hcomp_der hand hfor hst hbds hW hW_tail hF_b
  have hLg : Γ.length + (Δ.length + 1) + (Δ.length + 1) + 4 ≤ Lmax :=
    show Γ.length + (Δ.length + 1) + (Δ.length + 1) + 4 ≤ Γ.length + 2 * Δ.length + 8 by
      clear * -; omega
  have hLpos : 1 ≤ Lmax := show 1 ≤ Γ.length + 2 * Δ.length + 8 by clear * -; omega
  have hRes := compileVNC1_comp_size_arith hB hS hlenEq hLg hLpos h1_g h3 h2_d' hB1_pow
  dsimp only [eP]
  exact hRes

/-- Witness-preserving `cutSigmaB0` compiler via `bform_combine_cut_ite`. -/
private theorem compileVNC1_cutSigmaB0 (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (φ : SigmaB0Form)
    (cD₁ dC₁ eP₁ cW₁ dW₁ eW₁ cD₂ dC₂ eP₂ cW₂ dW₂ eW₂ : Nat)
    (h1 : ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD₁ * (Nat.log2 B + 1) + dC₁ ≤ d →
        ∃ w : BFormWitList (.s0 φ :: Δ),
          BFormWitOk B (D + cW₁ * (Nat.log2 B + 1) + dW₁) eW₁ S ρ E (.s0 φ :: Δ) w ∧
          DAGDerives d (B ^ eP₁ * S)
            (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E (.s0 φ :: Δ) w)))
    (h2 : ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD₂ * (Nat.log2 B + 1) + dC₂ ≤ d →
        ∃ w : BFormWitList Δ,
          BFormWitOk B (D + cW₂ * (Nat.log2 B + 1) + dW₂) eW₂ S ρ E Δ w ∧
          DAGDerives d (B ^ eP₂ * S)
            (bSeqForm ((φ :: Γ).map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w))) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w : BFormWitList Δ,
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ w ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w)) := by
  obtain ⟨cD, dC, eP, cW, dW, eW, hComb⟩ :=
    bform_combine_cut_ite Γ Δ cD₁ dC₁ eP₁ cW₁ dW₁ eW₁ cD₂ dC₂ eP₂ cW₂ dW₂ eW₂
      φ.bformLogCoeff φ.bformDepthConst φ.bformSizeExp
  refine ⟨max cD (max cD₁ cD₂), max dC (max dC₁ dC₂), eP, cW, dW, eW,
    fun B D S d hB hS ρ E hρ hE hLen hd => ?_⟩
  have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1)
    (Nat.le_trans (Nat.le_max_left cD₁ cD₂) (Nat.le_max_right cD (max cD₁ cD₂)))
  have hm2 := Nat.mul_le_mul_right (Nat.log2 B + 1)
    (Nat.le_trans (Nat.le_max_right cD₁ cD₂) (Nat.le_max_right cD (max cD₁ cD₂)))
  have hmc := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cD (max cD₁ cD₂))
  obtain ⟨w₁, hw₁, hder₁⟩ := h1 B D S d hB hS ρ E hρ hE hLen (by omega)
  obtain ⟨w₂, hw₂, hder₂⟩ := h2 B D S d hB hS ρ E hρ hE hLen (by omega)
  exact ⟨_, hComb B D S d hB hS ρ E (bformTranslate ρ E φ) w₁ w₂ hρ hE
    (bDepth_bformTranslate_le φ B D S hB ρ E hρ hE)
    (bSize_bformTranslate_le φ B D S hB hS ρ E hρ hE)
    hw₁ hw₂ (by omega) (by omega) hder₁ hder₂ (by omega)⟩

/-- Renaming-update equality helper for `cutSigmaB1`: under `Z = Y ∨ φ.hasStrVar Z = false`,
translating `sigmaB0RenameStr Y Z φ` at `updateEnv E Z F` equals translating `φ` at `updateEnv E Y F`. -/
private theorem bformTranslate_renameStr_update (Y Z : Nat) (F : List BForm) (φ : SigmaB0Form)
    (hZY : Z = Y ∨ φ.hasStrVar Z = false) (ρ : Nat → Nat) (E : Nat → List BForm) :
    bformTranslate ρ (updateEnv E Z F) (sigmaB0RenameStr Y Z φ) =
      bformTranslate ρ (updateEnv E Y F) φ := by
  rw [bformTranslate_renameStr Y Z (updateEnv E Z F) φ ρ, updateEnv_same]
  rcases hZY with rfl | hZφ
  · have heq : updateEnv (updateEnv E Z F) Z F = updateEnv E Z F := by
      funext U; by_cases hU : U = Z <;> simp [updateEnv, hU]
    rw [heq]
  · by_cases hEq : Z = Y
    · subst hEq
      have heq : updateEnv (updateEnv E Z F) Z F = updateEnv E Z F := by
        funext U; by_cases hU : U = Z <;> simp [updateEnv, hU]
      rw [heq]
    · have hswap : updateEnv (updateEnv E Z F) Y F = updateEnv (updateEnv E Y F) Z F := by
        funext U
        by_cases hUY : U = Y
        · subst hUY; rw [updateEnv_same, updateEnv_ne _ _ (Ne.symm hEq), updateEnv_same]
        · by_cases hUZ : U = Z
          · subst hUZ; simp [updateEnv, hUY]
          · simp [updateEnv, hUY, hUZ]
      rw [hswap, bformTranslate_updateStr_unused Z F (updateEnv E Y F) φ ρ hZφ]

/-- Witness-preserving `cutSigmaB1` compiler extending `E` at `Z` with the witness of `bExStr Y t φ`
and recombining branches via `bform_combine_cut_ite`. -/
private theorem compileVNC1_cutSigmaB1 (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
    (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZ_t : t.hasStrVar Z = false)
    (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
    (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
    (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false)
    (cD₁ dC₁ eP₁ cW₁ dW₁ eW₁ cD₂ dC₂ eP₂ cW₂ dW₂ eW₂ : Nat)
    (h1 : ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD₁ * (Nat.log2 B + 1) + dC₁ ≤ d →
        ∃ w : BFormWitList (.bExStr Y t φ :: Δ),
          BFormWitOk B (D + cW₁ * (Nat.log2 B + 1) + dW₁) eW₁ S ρ E (.bExStr Y t φ :: Δ) w ∧
          DAGDerives d (B ^ eP₁ * S)
            (bSeqForm (Γ.map (bformTranslate ρ E))
              (bformTranslateS1List ρ E (.bExStr Y t φ :: Δ) w)))
    (h2 : ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen ((Z, t) :: L) ρ E →
        D + cD₂ * (Nat.log2 B + 1) + dC₂ ≤ d →
        ∃ w : BFormWitList Δ,
          BFormWitOk B (D + cW₂ * (Nat.log2 B + 1) + dW₂) eW₂ S ρ E Δ w ∧
          DAGDerives d (B ^ eP₂ * S)
            (bSeqForm ((sigmaB0RenameStr Y Z φ :: Γ).map (bformTranslate ρ E))
              (bformTranslateS1List ρ E Δ w))) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w : BFormWitList Δ,
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ w ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w)) := by
  let eT := max 1 t.polyExp
  let cD2' := cW₁ + (eT + 1) * cD₂
  let dC2' := dW₁ + dC₂
  let eP2' := eT * eP₂ + eW₁
  let cW2' := cW₁ + (eT + 1) * cW₂
  let dW2' := dW₁ + dW₂
  let eW2' := eT * eW₂ + eW₁
  let cDc := cW₁ + (eT + 1) * φ.bformLogCoeff
  let dCc := dW₁ + φ.bformDepthConst
  let eC := eT * φ.bformSizeExp + eW₁
  obtain ⟨cD, dC, eP, cW, dW, eW, hComb⟩ :=
    bform_combine_cut_ite Γ Δ cD₁ dC₁ eP₁ cW₁ dW₁ eW₁ cD2' dC2' eP2' cW2' dW2' eW2' cDc dCc eC
  refine ⟨max cD (max cD₁ cD2'), max dC (max dC₁ dC2'), eP, cW, dW, eW,
    fun B D S d hB hS ρ E hρ hE hLen hd => ?_⟩
  have hm1 := Nat.mul_le_mul_right (Nat.log2 B + 1)
    (Nat.le_trans (Nat.le_max_left cD₁ cD2') (Nat.le_max_right cD (max cD₁ cD2')))
  have hm2 := Nat.mul_le_mul_right (Nat.log2 B + 1)
    (Nat.le_trans (Nat.le_max_right cD₁ cD2') (Nat.le_max_right cD (max cD₁ cD2')))
  have hmc := Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cD (max cD₁ cD2'))
  obtain ⟨⟨F, w₁⟩, ⟨hlF, hFb, hw₁⟩, hder₁⟩ := h1 B D S d hB hS ρ E hρ hE hLen (by omega)
  let B₁ := B ^ eT
  let D₁ := D + cW₁ * (Nat.log2 B + 1) + dW₁
  let S₁ := B ^ eW₁ * S
  let E' := updateEnv E Z F
  have hB1_ge : B ≤ B₁ := Nat.le_self_pow (by dsimp only [eT]; omega) B
  have hB1 : 2 ≤ B₁ := Nat.le_trans hB hB1_ge
  have hS1 : 1 ≤ S₁ := Nat.mul_pos (Nat.pow_pos (by omega)) hS
  have hFL : F.length ≤ B₁ := by
    rw [hlF]; exact Nat.le_trans (NumTerm.evalLen_le_pow B hB ρ _ hρ hE.1 t)
      (Nat.pow_le_pow_right (by omega) (by dsimp only [eT]; omega))
  have hEbase : BFormEnvBounded B₁ D₁ S₁ E :=
    hE.mono hB1_ge (by dsimp only [D₁]; omega) (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))
  have hE' : BFormEnvBounded B₁ D₁ S₁ E' := bformEnvBounded_update hEbase Z F hFL hFb
  have hLen' : bformEnvMatchesLen ((Z, t) :: L) ρ E' := by
    intro p hp
    have hLfun : (fun U => (E' U).length) = updateEnv (fun U => (E U).length) Z F.length := by
      funext U; by_cases hU : U = Z <;> simp [E', updateEnv, hU]
    rcases List.mem_cons.mp hp with rfl | hp'
    · dsimp only [E']; rw [updateEnv_same, hLfun, evalLen_updateStr_unused Z F.length ρ _ t hZ_t]; exact hlF
    · have ⟨hne, hZu⟩ := hZ_L p hp'
      dsimp only [E']; rw [updateEnv_ne _ _ hne, hLfun, evalLen_updateStr_unused Z F.length ρ _ p.2 hZu]
      exact hLen p hp'
  have hlogB1 : Nat.log2 B₁ + 1 ≤ (eT + 1) * (Nat.log2 B + 1) := by
    have := nat_log2_pow_le B eT; rw [Nat.add_mul, Nat.one_mul]; dsimp only [B₁]; omega
  have hd2' : D₁ + cD₂ * (Nat.log2 B₁ + 1) + dC₂ ≤ d := by
    have h1 := Nat.mul_le_mul_left cD₂ hlogB1
    rw [← Nat.mul_assoc, Nat.mul_comm cD₂ (eT + 1)] at h1
    have hmul : cD2' * (Nat.log2 B + 1) = cW₁ * (Nat.log2 B + 1) + (eT + 1) * cD₂ * (Nat.log2 B + 1) :=
      Nat.add_mul _ _ _
    dsimp only [D₁, cD2', dC2'] at *; omega
  obtain ⟨w₂, hw₂', hder₂'⟩ := h2 B₁ D₁ S₁ d hB1 hS1 ρ E' (fun x => Nat.le_trans (hρ x) hB1_ge) hE' hLen' hd2'
  have hw₂ : BFormWitOk B (D + cW2' * (Nat.log2 B + 1) + dW2') eW2' S ρ E Δ w₂ := by
    have h1u := BFormWitOk_updateStr_unused Z F ρ E Δ w₂ hZ_Δ hw₂'
    have h2p := BFormWitOk_pow_base h1u
    have hD_m : D₁ + cW₂ * (Nat.log2 B₁ + 1) + dW₂ ≤ D + cW2' * (Nat.log2 B + 1) + dW2' := by
      have h1 := Nat.mul_le_mul_left cW₂ hlogB1
      rw [← Nat.mul_assoc, Nat.mul_comm cW₂ (eT + 1)] at h1
      have hmul : cW2' * (Nat.log2 B + 1) = cW₁ * (Nat.log2 B + 1) + (eT + 1) * cW₂ * (Nat.log2 B + 1) :=
        Nat.add_mul _ _ _
      dsimp only [D₁, cW2', dW2'] at *; omega
    exact h2p.mono (by omega) (Nat.le_refl B) hD_m (Nat.le_refl _) (Nat.le_refl S)
  have hΓ_eq : Γ.map (bformTranslate ρ E') = Γ.map (bformTranslate ρ E) :=
    List.map_congr_left fun γ hγ => bformTranslate_updateStr_unused Z F E γ ρ (hZ_Γ γ hγ)
  have hΔ_eq : bformTranslateS1List ρ E' Δ w₂ = bformTranslateS1List ρ E Δ w₂ :=
    bformTranslateS1List_updateStr_unused Z F ρ E Δ w₂ hZ_Δ
  let c := bformTranslate ρ (updateEnv E Y F) φ
  have hren : bformTranslate ρ E' (sigmaB0RenameStr Y Z φ) = c :=
    bformTranslate_renameStr_update Y Z F φ hZ_φ ρ E
  have hder₂ : DAGDerives d (B ^ eP2' * S)
      (bSeqForm (c :: Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w₂)) := by
    have heP : B₁ ^ eP₂ * S₁ = B ^ eP2' * S := by
      dsimp only [B₁, S₁, eP2']; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
    rw [List.map_cons, hren, hΓ_eq, hΔ_eq, heP] at hder₂'
    exact hder₂'
  have hEY : BFormEnvBounded B₁ D₁ S₁ (updateEnv E Y F) := bformEnvBounded_update hEbase Y F hFL hFb
  have hcD : c.bDepth ≤ D + cDc * (Nat.log2 B + 1) + dCc := by
    have h1 := bDepth_bformTranslate_le φ B₁ D₁ S₁ hB1 ρ (updateEnv E Y F)
      (fun x => Nat.le_trans (hρ x) hB1_ge) hEY
    have hm := Nat.mul_le_mul_left φ.bformLogCoeff hlogB1
    rw [← Nat.mul_assoc, Nat.mul_comm φ.bformLogCoeff (eT + 1)] at hm
    have hmul : cDc * (Nat.log2 B + 1) =
        cW₁ * (Nat.log2 B + 1) + (eT + 1) * φ.bformLogCoeff * (Nat.log2 B + 1) := Nat.add_mul _ _ _
    dsimp only [c, D₁, cDc, dCc] at h1 hm hmul ⊢; omega
  have hcS : c.bSize ≤ B ^ eC * S := by
    have h1 := bSize_bformTranslate_le φ B₁ D₁ S₁ hB1 hS1 ρ (updateEnv E Y F)
      (fun x => Nat.le_trans (hρ x) hB1_ge) hEY
    have heq : B₁ ^ φ.bformSizeExp * S₁ = B ^ eC * S := by
      dsimp only [B₁, S₁, eC]; rw [← Nat.pow_mul, ← Nat.mul_assoc, ← Nat.pow_add]
    rwa [heq] at h1
  exact ⟨_, hComb B D S d hB hS ρ E c w₁ w₂ hρ hE hcD hcS hw₁ hw₂ (by omega) (by omega)
    hder₁ hder₂ (by omega)⟩

/-- Witness-preserving `bfvAx` compiler wrapping `dag_derives_bfvForm` and `bformCompileBFV`. -/
private theorem compileVNC1_bfvAx (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ : List SigmaB1Form) (spec : BFVSpec) (Y : Nat) (hY : spec.hasStrVar Y = false) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w : BFormWitList (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ),
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E
            (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ) w ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ.map (bformTranslate ρ E))
              (bformTranslateS1List ρ E (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ) w)) := by
  obtain ⟨cB, dB, _, eS, hBfvBd⟩ := bformCompileBFV_bounds spec
  obtain ⟨cAx, dAx, eAx, hAx⟩ := dag_derives_bfvForm spec Y hY
  let eB0 := max eAx (max (bformListSizeExp Γ)
    (bformS1ListSizeExp (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ) + eS))
  let eB1 := eB0 + Δ.length + 1
  let eB := eB1 + 11
  let Lmax := Γ.length + Δ.length + 7
  let eP := eB + 3 * Lmax + 16
  let cD := max cAx (cB + max (bformListLogCoeff Γ)
    (bformS1ListLogCoeff (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ)))
  let dC := max dAx (dB + max (bformListDepthConst Γ)
    (bformS1ListDepthConst (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ)) + Nat.log2 Lmax + 30)
  refine ⟨cD, dC, eP, cB, dB, eS, fun B D S d hB hS ρ E hρ hE _ hd => ?_⟩
  obtain ⟨_, hFb⟩ := hBfvBd B D S hB hS ρ E hρ hE
  let F := bformCompileBFV spec ρ E
  let W_tail := BFormWitList.dummy ρ E Δ
  have hW_tail : BFormWitOk B (D + cB * (Nat.log2 B + 1) + dB) eS S ρ E Δ W_tail :=
    BFormWitOk_dummy (by omega) hS ρ E Δ
  have hW : BFormWitOk B (D + cB * (Nat.log2 B + 1) + dB) eS S ρ E
      (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ) (F, W_tail) :=
    ⟨bformCompileBFV_length spec ρ E, hFb, hW_tail⟩
  refine ⟨(F, W_tail), hW, ?_⟩
  have hd_ax : D + cAx * (Nat.log2 B + 1) + dAx ≤ d := by
    have hm : cAx * (Nat.log2 B + 1) ≤ cD * (Nat.log2 B + 1) :=
      Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_left cAx _)
    dsimp only [dC] at hd; omega
  have hax0 := hAx B D S d hB hS ρ E hρ hE hd_ax
  let φBfv := bformTranslate ρ (updateEnv E Y F) (bfvForm spec Y)
  have hDD : D ≤ D + cB * (Nat.log2 B + 1) + dB := by omega
  have hlogL : Nat.log2 (max Γ.length (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ).length + 1) ≤
      Nat.log2 Lmax := nat_log2_mono (by dsimp only [Lmax, List.length_cons]; omega)
  have hm_cD : (cB + max (bformListLogCoeff Γ)
      (bformS1ListLogCoeff (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ))) * (Nat.log2 B + 1) ≤
      cD * (Nat.log2 B + 1) :=
    Nat.mul_le_mul_right (Nat.log2 B + 1) (Nat.le_max_right cAx _)
  rw [Nat.add_mul] at hm_cD
  have hbds0 := bformS1_seq_bounds hB hS hρ hE hDD hW (Γ := Γ) (d := d) (eBase := eB0)
    (by dsimp only [dC] at hd ⊢; omega)
    (by dsimp only [eB0]; omega) (by dsimp only [eB0]; omega)
  have hφ_sz : φBfv.bSize ≤ B ^ eB1 * S := by
    have h1 := hbds0.2.2.2.2.1
    dsimp only [bformTranslateS1List, bSumSize, φBfv] at h1
    have hle1 : φBfv.bSize ≤ (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ).length * (B ^ eB0 * S) :=
      Nat.le_trans (Nat.le_add_right _ _) h1
    rw [List.length_cons] at hle1
    have hpowD := (le_pow_cube hB (Δ.length + 1)).1
    calc φBfv.bSize ≤ (Δ.length + 1) * (B ^ eB0 * S) := hle1
      _ ≤ B ^ (Δ.length + 1) * (B ^ eB0 * S) := Nat.mul_le_mul_right _ hpowD
      _ = B ^ eB0 * B ^ (Δ.length + 1) * S := by
          rw [← Nat.mul_assoc, Nat.mul_comm (B ^ (Δ.length + 1)) (B ^ eB0)]
      _ = B ^ eB1 * S := by dsimp only [eB1]; rw [← Nat.pow_add, Nat.add_assoc]
  have hφ_dp : φBfv.bDepth + 16 ≤ d := by
    have h1 := bMaxDepth_bformTranslateS1List_le hB ρ E hρ hE hDD hW
    dsimp only [bformTranslateS1List, bMaxDepth, φBfv] at h1
    have h3 : (bformS1ListLogCoeff (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ)) * (Nat.log2 B + 1) ≤
        max (bformListLogCoeff Γ) (bformS1ListLogCoeff (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ)) *
          (Nat.log2 B + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
    have h4 : bformS1ListDepthConst (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ) ≤
        max (bformListDepthConst Γ) (bformS1ListDepthConst (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ)) :=
      Nat.le_max_right _ _
    have hle : φBfv.bDepth ≤ max (bformTranslate ρ (updateEnv E Y F) (bfvForm spec Y)).bDepth
        (bMaxDepth (bformTranslateS1List ρ E Δ W_tail)) := Nat.le_max_left _ _
    dsimp only [φBfv] at hle ⊢
    dsimp only [dC] at hd; omega
  have hseq0 : DAGDerives d (B ^ eB * S + 4) (bSeqForm [] [φBfv]) := by
    have htop : BForm.top.bSize = 1 := rfl
    have htopD : BForm.top.bDepth = 0 := rfl
    dsimp only [φBfv, F] at hφ_dp hφ_sz
    have hwk := dag_weaken .top hax0 (by omega)
    have hAx_B : B ^ eAx * S ≤ B ^ eB1 * S :=
      Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by dsimp only [eB1, eB0]; omega))
    have hpos1 : 1 ≤ B ^ eB1 * S := Nat.mul_pos (Nat.pow_pos (by omega)) hS
    have h2048 : 2048 * (B ^ eB1 * S) ≤ B ^ eB * S := by
      have h11 : 2048 ≤ B ^ 11 := Nat.pow_le_pow_left hB 11
      calc 2048 * (B ^ eB1 * S) ≤ B ^ 11 * (B ^ eB1 * S) := Nat.mul_le_mul_right _ h11
        _ = B ^ eB * S := by dsimp only [eB]; rw [← Nat.mul_assoc, Nat.mul_comm (B ^ 11), ← Nat.pow_add]
    simpa only [bSeqForm, bBigAnd.eq_def, balOr.eq_def] using hwk.mono (Nat.le_refl d) (by omega)
  exact bformS1_struct_from_single hB hS hDD hρ hE hW List.mem_cons_self
    (by dsimp only [Lmax]; omega) (by dsimp only [eB, eB1, eB0]; omega) (by dsimp only [eB, eB1, eB0]; omega)
    (by
      have hmax : cB + max (bformListLogCoeff Γ)
          (bformS1ListLogCoeff (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ)) ≤ cD :=
        Nat.le_max_right _ _
      have hm := Nat.mul_le_mul_right (Nat.log2 B + 1) hmax
      rw [Nat.add_mul] at hm
      dsimp only [dC] at hd ⊢; omega)
    hseq0

private theorem compileVNC1_exchR (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form)
    (Δ₁ Δ₂ : List SigmaB1Form) (δ₁ δ₂ : SigmaB1Form)
    (cD dC eP cW dW eW : Nat)
    (h : ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w₁ : BFormWitList (Δ₁ ++ δ₁ :: δ₂ :: Δ₂),
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E
            (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) w₁ ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ.map (bformTranslate ρ E))
              (bformTranslateS1List ρ E (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) w₁))) :
    ∃ (cD' dC' eP' cW' dW' eW' : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD' * (Nat.log2 B + 1) + dC' ≤ d →
        ∃ w₂ : BFormWitList (Δ₁ ++ δ₂ :: δ₁ :: Δ₂),
          BFormWitOk B (D + cW' * (Nat.log2 B + 1) + dW') eW' S ρ E
            (Δ₁ ++ δ₂ :: δ₁ :: Δ₂) w₂ ∧
          DAGDerives d (B ^ eP' * S)
            (bSeqForm (Γ.map (bformTranslate ρ E))
              (bformTranslateS1List ρ E (Δ₁ ++ δ₂ :: δ₁ :: Δ₂) w₂)) := by
  refine bformS1_dag_struct L cD dC eP cW dW eW h (fun _ hx => hx)
    (fun B D S _ _ ρ E w₁ hw₁ => ?_)
  let sp := BFormWitList.split Δ₁ w₁
  have ⟨hsp1, hsp2⟩ := BFormWitOk_split Δ₁ w₁ hw₁
  let w₂ := BFormWitList.append Δ₁ sp.1 (BFormWitList.swapHead δ₁ δ₂ Δ₂ sp.2)
  have hw₂ : BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E
      (Δ₁ ++ δ₂ :: δ₁ :: Δ₂) w₂ :=
    BFormWitOk_append Δ₁ hsp1 (BFormWitOk_swapHead hsp2)
  refine ⟨w₂, hw₂, fun f hf => ?_⟩
  rw [bformTranslateS1List_split ρ E Δ₁ w₁, List.mem_append] at hf
  rw [bformTranslateS1List_append, List.mem_append]
  rcases hf with hf1 | hf2
  · exact Or.inl hf1
  · refine Or.inr ?_
    rw [bformTranslateS1List_swapHead]
    cases δ₁ <;> cases δ₂ <;> try simp only [bformTranslateS1List] at hf2 ⊢
    · rcases List.mem_cons.mp hf2 with rfl | hf2'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hf2' with rfl | hf2''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf2'')
    · rcases List.mem_cons.mp hf2 with rfl | hf2'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hf2' with rfl | hf2''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf2'')
    · rcases List.mem_cons.mp hf2 with rfl | hf2'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hf2' with rfl | hf2''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf2'')
    · rcases List.mem_cons.mp hf2 with rfl | hf2'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hf2' with rfl | hf2''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf2'')

/-- **Complete Constructive `VNC¹` (`SecondOrderProof .vnc1`) DAG-Frege Compiler:**
compiles every `VNC1Proof L Γ Δ` into `O(log B)`-depth, polynomial-size `DAGDerives` together with
witnesses `w : BFormWitList Δ` satisfying `BFormWitOk`. -/
theorem compileVNC1Proof {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VNC1Proof L Γ Δ) :
    ∃ (cD dC eP cW dW eW : Nat), ∀ (B D S d : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        D + cD * (Nat.log2 B + 1) + dC ≤ d →
        ∃ w : BFormWitList Δ,
          BFormWitOk B (D + cW * (Nat.log2 B + 1) + dW) eW S ρ E Δ w ∧
          DAGDerives d (B ^ eP * S)
            (bSeqForm (Γ.map (bformTranslate ρ E)) (bformTranslateS1List ρ E Δ w)) := by
  induction π with
  | ofV0 π₀ =>
      obtain ⟨cD, dC, eP, h⟩ := compileV0ToDAG π₀
      refine ⟨cD, dC, eP, 0, 0, 0, fun B D S d hB hS ρ E hρ hE _ hd => ?_⟩
      refine ⟨BFormWitList.ofS0 _, BFormWitOk_ofS0 ρ E _, ?_⟩
      rw [bformTranslateS1List_ofS0]
      exact h B D S d hB hS ρ E hρ hE hd
  | ofV0Ext π₀ =>
      obtain ⟨cD, dC, eP, h⟩ := compileV0ExtToDAG π₀
      refine ⟨cD, dC, eP, 0, 0, 0, fun B D S d hB hS ρ E hρ hE _ hd => ?_⟩
      refine ⟨BFormWitList.ofS0 _, BFormWitOk_ofS0 ρ E _, ?_⟩
      rw [bformTranslateS1List_ofS0]
      exact h B D S d hB hS ρ E hρ hE hd
  | lenAx X t hL =>
      rename_i L₀ Γ₀ Δ₀
      let Lmax := Γ₀.length + Δ₀.length + 7
      let eB := max (bformListSizeExp Γ₀) (bformS1ListSizeExp (.s0 (.eq (.len X) t) :: Δ₀)) + 8
      let cD := max (bformListLogCoeff Γ₀) (bformS1ListLogCoeff (.s0 (.eq (.len X) t) :: Δ₀))
      let dC := max (bformListDepthConst Γ₀) (bformS1ListDepthConst (.s0 (.eq (.len X) t) :: Δ₀)) +
        Nat.log2 Lmax + 30
      refine ⟨cD, dC, eB + 3 * Lmax + 16, 0, 0, 0, fun B D S d hB hS ρ E hρ hE hLen hd => ?_⟩
      let w := BFormWitList.dummy ρ E Δ₀
      have hw : BFormWitOk B (D + 0 * (Nat.log2 B + 1) + 0) 0 S ρ E (.s0 (.eq (.len X) t) :: Δ₀) w :=
        BFormWitOk_dummy (by omega) hS ρ E Δ₀
      refine ⟨w, hw, ?_⟩
      have hDD : D ≤ D + 0 * (Nat.log2 B + 1) + 0 := by omega
      have hbds := bformS1_seq_bounds hB hS hρ hE hDD hw (Γ := Γ₀) (d := d) (eBase := eB)
        (by
          have hlogL : Nat.log2 (max Γ₀.length (.s0 (.eq (.len X) t) :: Δ₀).length + 1) ≤ Nat.log2 Lmax :=
            nat_log2_mono (by dsimp only [Lmax, List.length_cons]; omega)
          dsimp only [cD, dC] at hd ⊢; omega)
        (by dsimp only [eB]; omega) (by dsimp only [eB]; omega)
      have htop : bformTranslate ρ E (.eq (.len X) t) = .top := by
        dsimp only [bformTranslate]
        have heq := hLen (X, t) hL
        dsimp only [NumTerm.evalLen] at heq ⊢
        simp [heq]
      have hax0 : DAGDerives d (B ^ eB * S + 4)
          (bSeqForm [] [bformTranslate ρ E (.eq (.len X) t)]) := by
        rw [htop]
        have hax := DAGDerives.ax .axTop (d := d) (s := 1) (Nat.zero_le d) (Nat.le_refl 1)
        have hwk := dag_weaken .top hax (by simp only [FregeAxiom.formula, BForm.bDepth]; omega)
        have htopS : BForm.top.bSize = 1 := rfl
        have haxS : FregeAxiom.axTop.formula.bSize = 1 := rfl
        have h256 : 256 ≤ B ^ eB * S := by
          have h8 : 256 ≤ B ^ 8 := Nat.pow_le_pow_left hB 8
          have he : 8 ≤ eB := by dsimp only [eB]; omega
          have hpow : B ^ 8 ≤ B ^ eB := Nat.pow_le_pow_right (by omega) he
          exact Nat.le_trans h8 (Nat.le_trans hpow (Nat.le_mul_of_pos_right _ hS))
        simpa only [FregeAxiom.formula, bSeqForm, bBigAnd.eq_def, balOr.eq_def] using
          hwk.mono (Nat.le_refl d) (by omega)
      exact bformS1_struct_from_single hB hS hDD hρ hE hw List.mem_cons_self
        (by dsimp only [Lmax]; omega) (by dsimp only [eB]; omega) (by dsimp only [eB]; omega)
        (by dsimp only [cD, dC] at hd ⊢; omega) hax0
  | weakLen p _ ih =>
      obtain ⟨cD, dC, eP, cW, dW, eW, h⟩ := ih
      exact ⟨cD, dC, eP, cW, dW, eW, fun B D S d hB hS ρ E hρ hE hLen hd =>
        h B D S d hB hS ρ E hρ hE (fun q hq => hLen q (List.mem_cons_of_mem p hq)) hd⟩
  | weakL φ _ ih =>
      obtain ⟨cD, dC, eP, cW, dW, eW, h⟩ := ih
      exact bformS1_dag_struct _ cD dC eP cW dW eW h (fun _ hφ => List.mem_cons_of_mem φ hφ)
        (fun _ _ _ _ _ _ _ w₁ hw₁ => ⟨w₁, hw₁, fun _ hmem => hmem⟩)
  | weakR δ _ ih =>
      obtain ⟨cD, dC, eP, cW, dW, eW, h⟩ := ih
      refine bformS1_dag_struct _ cD dC eP cW dW eW h (fun _ hφ => hφ)
        (fun B D S hB hS ρ E w₁ hw₁ => ?_)
      cases δ with
      | s0 φ => exact ⟨w₁, hw₁, fun _ hx => List.mem_cons_of_mem _ hx⟩
      | bExStr Y t φ =>
          exact ⟨(List.replicate (t.evalLen ρ (fun U => (E U).length)) .bot, w₁),
            ⟨List.length_replicate, fun f hf => by
              rw [List.mem_replicate] at hf; rcases hf with ⟨_, rfl⟩
              exact ⟨Nat.zero_le _, Nat.mul_pos (Nat.pow_pos (by omega)) hS⟩, hw₁⟩,
            fun _ hx => List.mem_cons_of_mem _ hx⟩
  | contrL φ _ ih =>
      obtain ⟨cD, dC, eP, cW, dW, eW, h⟩ := ih
      exact bformS1_dag_struct _ cD dC eP cW dW eW h
        (fun ψ hψ => by rcases List.mem_cons.mp hψ with rfl | hψ' <;> [exact List.mem_cons_self; exact hψ'])
        (fun _ _ _ _ _ _ _ w₁ hw₁ => ⟨w₁, hw₁, fun _ hx => hx⟩)
  | contrR δ _ ih =>
      obtain ⟨cD, dC, eP, cW, dW, eW, h⟩ := ih
      exact compileVNC1_contrR _ _ _ δ cD dC eP cW dW eW h
  | exchL φ ψ _ ih =>
      obtain ⟨cD, dC, eP, cW, dW, eW, h⟩ := ih
      exact bformS1_dag_struct _ cD dC eP cW dW eW h
        (fun χ hχ => by
          rcases List.mem_append.mp hχ with h1 | h2
          · exact List.mem_append_left _ h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp h2' with rfl | h2''
              · exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2'')))
        (fun _ _ _ _ _ _ _ w₁ hw₁ => ⟨w₁, hw₁, fun _ hx => hx⟩)
  | exchR δ₁ δ₂ _ ih =>
      obtain ⟨cD, dC, eP, cW, dW, eW, h⟩ := ih
      exact compileVNC1_exchR _ _ _ _ δ₁ δ₂ cD dC eP cW dW eW h
  | exStrR Y t φ F hlen _ ih =>
      obtain ⟨cD, dC, eP, cW, dW, eW, h⟩ := ih
      exact compileVNC1_exStrR _ _ _ Y t φ F hlen cD dC eP cW dW eW h
  | exStrRename Y Z t φ hL _ ih =>
      obtain ⟨cD, dC, eP, cW, dW, eW, h⟩ := ih
      exact compileVNC1_exStrRename _ _ _ Y Z t φ hL cD dC eP cW dW eW h
  | comp Y t ψ x _ hY_t hY_ψ =>
      exact compileVNC1_comp _ _ _ Y t ψ x hY_t hY_ψ
  | cutSigmaB0 φ _ _ ih1 ih2 =>
      obtain ⟨cD₁, dC₁, eP₁, cW₁, dW₁, eW₁, h1⟩ := ih1
      obtain ⟨cD₂, dC₂, eP₂, cW₂, dW₂, eW₂, h2⟩ := ih2
      exact compileVNC1_cutSigmaB0 _ _ _ φ cD₁ dC₁ eP₁ cW₁ dW₁ eW₁ cD₂ dC₂ eP₂ cW₂ dW₂ eW₂ h1 h2
  | cutSigmaB1 Y Z t φ hZ_L hZ_t hZ_Γ hZ_Δ hZ_φ _ _ ih1 ih2 =>
      obtain ⟨cD₁, dC₁, eP₁, cW₁, dW₁, eW₁, h1⟩ := ih1
      obtain ⟨cD₂, dC₂, eP₂, cW₂, dW₂, eW₂, h2⟩ := ih2
      exact compileVNC1_cutSigmaB1 _ _ _ Y Z t φ hZ_L hZ_t hZ_Γ hZ_Δ hZ_φ
        cD₁ dC₁ eP₁ cW₁ dW₁ eW₁ cD₂ dC₂ eP₂ cW₂ dW₂ eW₂ h1 h2
  | numOnesAx hT _ _ _ _ _ _ _ => cases hT
  | bfvAx _ spec Y hY => exact compileVNC1_bfvAx _ _ _ spec Y hY
  | indSigmaB1 hT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hT

/-! ## Section 3: Main Theorem 2 (`VNC¹ → NC¹`-Frege / `Frege`) & Lower-Bound Transfers -/

/-- Canonical `n`-bit atomic `BForm` string environment mapping every string variable to the
`n` propositional input bits `.var 0, …, .var (n - 1)`. -/
def stdBFormEnv (n : Nat) : Nat → List BForm :=
  fun _ => (List.range n).map .var

/-- Exact length of every string in `stdBFormEnv n` is `n`. -/
theorem stdBFormEnv_length (n U : Nat) : (stdBFormEnv n U).length = n := by
  dsimp only [stdBFormEnv]; rw [List.length_map, List.length_range]

/-- Every string in `stdBFormEnv n` is bounded at `(n + 2, 0, 1)`. -/
theorem stdBFormEnv_bounded (n : Nat) : BFormEnvBounded (n + 2) 0 1 (stdBFormEnv n) := by
  refine ⟨fun U => by rw [stdBFormEnv_length]; omega, fun U f hf => ?_⟩
  dsimp only [stdBFormEnv] at hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  exact ⟨Nat.le_refl 0, Nat.le_refl 1⟩

/-- Translation of a pure `Σ^B_0` succedent list under any `BFormWitList (Δ.map .s0)` equals
`Δ.map (bformTranslate ρ E)`. -/
private theorem bformTranslateS1List_s0_eq (ρ : Nat → Nat) (E : Nat → List BForm) :
    ∀ (Δ : List SigmaB0Form) (w : BFormWitList (Δ.map .s0)),
      bformTranslateS1List ρ E (Δ.map .s0) w = Δ.map (bformTranslate ρ E)
  | [], _ => rfl
  | φ :: Δ, w => by
      dsimp only [List.map, bformTranslateS1List]
      rw [bformTranslateS1List_s0_eq ρ E Δ w]

/-- Environment-parametric translation theorem for `VNC¹`: every `VNC1Proof L Γ (Δ.map .s0)`
yields constants `cD dC eSz` producing `O(D + log B)`-depth, `O(B^eSz * S)`-size `DAGFregeProof`s
of `bSeqForm (Γ.map (bformTranslate ρ E)) (Δ.map (bformTranslate ρ E))`. -/
theorem vnc1_proof_translates_to_poly_frege_env {L : List (Nat × NumTerm)}
    {Γ Δ : List SigmaB0Form} (π : VNC1Proof L Γ (Δ.map .s0)) :
    ∃ cD dC eSz : Nat, ∀ (B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen L ρ E →
        ∃ D_dag : DAGFregeProof (bSeqForm (Γ.map (bformTranslate ρ E)) (Δ.map (bformTranslate ρ E))),
          D_dag.dagMaxDepth ≤ D + cD * (Nat.log2 B + 1) + dC ∧
          D_dag.dagSize ≤ B ^ eSz * S := by
  obtain ⟨cD, dC, eP, _, _, _, h⟩ := compileVNC1Proof π
  refine ⟨cD, dC, eP, fun B D S hB hS ρ E hρ hE hLen => ?_⟩
  obtain ⟨w, _, hder⟩ := h B D S (D + cD * (Nat.log2 B + 1) + dC) hB hS ρ E hρ hE hLen (Nat.le_refl _)
  rw [bformTranslateS1List_s0_eq] at hder
  exact hder

/-- **Main Theorem 2A (Cook–Nguyen Ch. X: `VNC¹` → `NC¹`-Frege `[DAG & Tree]`):**
every `VNC¹` proof `π : VNC1Proof [] Γ (Δ.map .s0)` translates constructively into constants
`c₁, c₂, k, cT₁, cT₂, kT : Nat` such that for every input length `n`, the translated sequent
`bSeqForm (Γ.map ...) (Δ.map ...)` has both:
1. a `DAGFregeProof` of depth `≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂` and size `≤ (n + 2) ^ k`; and
2. a balanced `TreeFregeProof` of depth `≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂` and size `≤ (n + 2) ^ kT`. -/
theorem vnc1_proof_translates_to_poly_nc1_frege {Γ Δ : List SigmaB0Form}
    (π : VNC1Proof [] Γ (Δ.map .s0)) :
    ∃ (c₁ c₂ k cT₁ cT₂ kT : Nat), ∀ n : Nat,
      (∃ D_dag : DAGFregeProof
          (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
                    (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
        D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧
        D_dag.dagSize ≤ (n + 2) ^ k) ∧
      (∃ T_tree : TreeFregeProof
          (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
                    (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
        T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧
        T_tree.treeSize ≤ (n + 2) ^ kT) := by
  obtain ⟨cD, dC, eSz, h⟩ := vnc1_proof_translates_to_poly_frege_env π
  let cT₁ := cD + 33 * (eSz + 2) + 40
  let cT₂ := dC + 550
  let kT := 30 * (eSz + 2) + 130
  refine ⟨cD, dC, eSz, cT₁, cT₂, kT, fun n => ?_⟩
  obtain ⟨D_dag, hD_dp, hD_sz⟩ := h (n + 2) 0 1 (by omega) (Nat.le_refl 1)
    (fun _ => 0) (stdBFormEnv n) (fun _ => Nat.zero_le _) (stdBFormEnv_bounded n) (fun _ hp => by cases hp)
  rw [Nat.zero_add] at hD_dp
  rw [Nat.mul_one] at hD_sz
  refine ⟨⟨D_dag, hD_dp, hD_sz⟩, ?_⟩
  have hlog := logDepthFrege_p_simulates_frege D_dag
  obtain ⟨T_tree, hT_sz, hT_dp⟩ := hlog.2.2.2
  have hB : 2 ≤ n + 2 := by omega
  have htarget_dp : (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
      (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))).bDepth ≤ D_dag.dagMaxDepth := by
    have hlen := list_length_pos_of_ne_nil D_dag.nonempty
    have h1 := D_dag.bDepth_le_dagMaxDepth (k := D_dag.steps.length - 1) (by omega)
    rwa [← List.getLast_eq_getElem D_dag.nonempty, D_dag.concl_eq] at h1
  have hlog_sz : Nat.log2 (D_dag.dagSize + 2) ≤ (eSz + 2) * (Nat.log2 (n + 2) + 1) := by
    have h1 : D_dag.dagSize + 2 ≤ (n + 2) ^ (eSz + 2) := by
      have hpos : 1 ≤ (n + 2) ^ eSz := Nat.pow_pos (by omega)
      have h4 : 4 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hB 2
      have hmul : 4 * (n + 2) ^ eSz ≤ (n + 2) ^ (eSz + 2) := by
        calc 4 * (n + 2) ^ eSz ≤ (n + 2) ^ 2 * (n + 2) ^ eSz := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ (eSz + 2) := by rw [Nat.mul_comm, ← Nat.pow_add]
      omega
    have hl := nat_log2_mono h1
    have hl2 := nat_log2_pow_le (n + 2) (eSz + 2)
    omega
  have hT_dp' : T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ := by
    have hl1 : Nat.log2 (D_dag.dagSize + 1) ≤ Nat.log2 (D_dag.dagSize + 2) := nat_log2_mono (by omega)
    have hmul : 33 * Nat.log2 (D_dag.dagSize + 2) ≤ 33 * (eSz + 2) * (Nat.log2 (n + 2) + 1) := by
      calc _ ≤ 33 * ((eSz + 2) * (Nat.log2 (n + 2) + 1)) := Nat.mul_le_mul_left 33 hlog_sz
        _ = 33 * (eSz + 2) * (Nat.log2 (n + 2) + 1) := (Nat.mul_assoc 33 _ _).symm
    have hcm : (cD + 33 * (eSz + 2)) * (Nat.log2 (n + 2) + 1) ≤ cT₁ * (Nat.log2 (n + 2) + 1) :=
      Nat.mul_le_mul_right _ (by dsimp only [cT₁]; omega)
    rw [Nat.add_mul] at hcm
    dsimp only [cT₂]
    omega
  have hT_sz' : T_tree.treeSize ≤ (n + 2) ^ kT := by
    have h1 : D_dag.dagSize + 1 ≤ (n + 2) ^ (eSz + 2) := by
      have hpos : 1 ≤ (n + 2) ^ eSz := Nat.pow_pos (by omega)
      have h4 : 4 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hB 2
      have hmul : 2 * (n + 2) ^ eSz ≤ (n + 2) ^ (eSz + 2) := by
        calc 2 * (n + 2) ^ eSz ≤ 4 * (n + 2) ^ eSz := by omega
          _ ≤ (n + 2) ^ 2 * (n + 2) ^ eSz := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ (eSz + 2) := by rw [Nat.mul_comm, ← Nat.pow_add]
      omega
    have hp30 : (D_dag.dagSize + 1) ^ 30 ≤ (n + 2) ^ (30 * (eSz + 2)) := by
      calc (D_dag.dagSize + 1) ^ 30 ≤ ((n + 2) ^ (eSz + 2)) ^ 30 := Nat.pow_le_pow_left h1 30
        _ = (n + 2) ^ (30 * (eSz + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm (eSz + 2) 30]
    have h10_38 : 10 ^ 38 ≤ (n + 2) ^ 130 :=
      Nat.le_trans (by decide : 10 ^ 38 ≤ 2 ^ 130) (Nat.pow_le_pow_left hB 130)
    calc T_tree.treeSize ≤ 10 ^ 38 * (D_dag.dagSize + 1) ^ 30 := hT_sz
      _ ≤ (n + 2) ^ 130 * (n + 2) ^ (30 * (eSz + 2)) := Nat.mul_le_mul h10_38 hp30
      _ = (n + 2) ^ kT := by dsimp only [kT]; rw [← Nat.pow_add, Nat.add_comm 130]
  exact ⟨T_tree, hT_dp', hT_sz'⟩

/-- **Main Theorem 2B (Cook–Nguyen Ch. X: `VNC¹` → Polynomial-Size `Frege`):**
forgetting the `O(log n)` depth bound yields polynomial-size unrestricted `DAGFregeProof` and
`TreeFregeProof` translations of every `VNC1Proof [] Γ (Δ.map .s0)`. -/
theorem vnc1_proof_translates_to_poly_frege {Γ Δ : List SigmaB0Form}
    (π : VNC1Proof [] Γ (Δ.map .s0)) :
    ∃ k kT : Nat, ∀ n : Nat,
      (∃ D_dag : DAGFregeProof
          (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
                    (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
        D_dag.dagSize ≤ (n + 2) ^ k) ∧
      (∃ T_tree : TreeFregeProof
          (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
                    (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
        T_tree.treeSize ≤ (n + 2) ^ kT) := by
  obtain ⟨_, _, k, _, _, kT, h⟩ := vnc1_proof_translates_to_poly_nc1_frege π
  exact ⟨k, kT, fun n => let ⟨⟨d, _, hd⟩, ⟨t, _, ht⟩⟩ := h n; ⟨⟨d, hd⟩, ⟨t, ht⟩⟩⟩

/-- **Lower-Bound Transfer (Tautologies: `Frege` / `NC¹`-Frege Superpolynomial LB ⇒ `VNC¹` Unprovability):**
if a `Σ^B_0` tautology family `φ` requires superpolynomial `O(log n)`-depth `DAGFregeProof`s (or
superpolynomial `Frege` proofs), then `VNC¹` cannot prove `[] ⇒ [.s0 φ]`. -/
theorem frege_superpoly_lb_implies_vnc1_unprovable (φ : SigmaB0Form)
    (hlb : ∀ c₁ c₂ k : Nat, ∃ n : Nat,
      ∀ D_dag : DAGFregeProof (bformTranslate (fun _ => 0) (stdBFormEnv n) φ),
        D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ →
        (n + 2) ^ k < D_dag.dagSize) :
    IsEmpty (VNC1Proof [] [] [.s0 φ]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨c₁, c₂, k, _, _, _, hD⟩ := vnc1_proof_translates_to_poly_nc1_frege (Γ := []) (Δ := [φ]) π
  let sMP : BSchema := .imp (.imp .top (.atom 0)) (.atom 0)
  obtain ⟨n, hgt⟩ := hlb (c₁ + 1) (c₂ + 80) (k + cDAGRulePow + 1)
  obtain ⟨D_dag0, hdp, hsz⟩ := (hD n).1
  let Φ := bformTranslate (fun _ => 0) (stdBFormEnv n) φ
  have hSeq_eq : bSeqForm ([].map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
      ([φ].map (bformTranslate (fun _ => 0) (stdBFormEnv n))) = .imp .top Φ := by
    dsimp only [bSeqForm, List.map]; rw [bBigAnd.eq_def, balOr.eq_def]
  let D_dag : DAGFregeProof (.imp .top Φ) :=
    ⟨D_dag0.steps, D_dag0.nonempty, D_dag0.valid, hSeq_eq ▸ D_dag0.concl_eq⟩
  have hbD : ∀ ψ ∈ [Φ], ψ.bDepth ≤ Φ.bDepth := fun ψ hψ => by rw [List.mem_singleton.mp hψ]
  have hbS : ∀ ψ ∈ [Φ], ψ.bSize ≤ Φ.bSize := fun ψ hψ => by rw [List.mem_singleton.mp hψ]
  have hΦ_dp : Φ.bDepth ≤ D_dag.dagMaxDepth := by
    have hlen := list_length_pos_of_ne_nil D_dag.nonempty
    have h1 := D_dag.bDepth_le_dagMaxDepth (k := D_dag.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem D_dag.nonempty, D_dag.concl_eq] at h1
    dsimp only [BForm.bDepth] at h1; omega
  have hΦ_sz : Φ.bSize ≤ D_dag.dagSize := by
    have hlen := list_length_pos_of_ne_nil D_dag.nonempty
    have h1 := D_dag.line_bSize_le_dagSize (k := D_dag.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem D_dag.nonempty, D_dag.concl_eq] at h1
    dsimp only [BForm.bSize] at h1; omega
  have hder0 : DAGDerives (D_dag.dagMaxDepth + 64) D_dag.dagSize (.imp .top Φ) :=
    ⟨D_dag, by omega, Nat.le_refl _⟩
  have hRule := dag_rule4 sMP rfl (by decide) (by decide) (by decide) [Φ] Φ.bDepth Φ.bSize
    (D_dag.dagMaxDepth + 64) Φ.bSize_pos hbD hbS (by omega)
  change DAGDerives (D_dag.dagMaxDepth + 64) _ (.imp (.imp .top Φ) Φ) at hRule
  obtain ⟨D_φ, hφ_dp, hφ_sz⟩ := hRule.mp hder0
  have hB : 2 ≤ n + 2 := by omega
  have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
  have hC_pow : 60000 * (cDAGRule + 2000) ≤ (n + 2) ^ cDAGRulePow := cDAGRule_le_pow hB
  have hC : D_φ.dagSize ≤ (n + 2) ^ (k + cDAGRulePow + 1) := by
    have hM_phi : Φ.bSize ≤ (n + 2) ^ k := Nat.le_trans hΦ_sz hsz
    have hm : cDAGRule * Φ.bSize ≤ cDAGRule * (n + 2) ^ k := Nat.mul_le_mul_left cDAGRule hM_phi
    have hmul : cDAGRule * Φ.bSize + D_dag.dagSize + Φ.bSize ≤ (cDAGRule + 2) * (n + 2) ^ k := by
      calc cDAGRule * Φ.bSize + D_dag.dagSize + Φ.bSize
          ≤ cDAGRule * (n + 2) ^ k + (n + 2) ^ k + (n + 2) ^ k :=
            Nat.add_le_add (Nat.add_le_add hm hsz) hM_phi
        _ = (cDAGRule + 1 + 1) * (n + 2) ^ k := by
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        _ = (cDAGRule + 2) * (n + 2) ^ k := rfl
    have h2 : cDAGRule + 2 ≤ 60000 * (cDAGRule + 2000) :=
      Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 2000) cDAGRule)
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 60000))
    calc D_φ.dagSize ≤ cDAGRule * Φ.bSize + D_dag.dagSize + Φ.bSize := by
            clear hdp hsz hC_pow hM_phi hm hmul h2 hgt hRule hder0; omega
      _ ≤ (cDAGRule + 2) * (n + 2) ^ k := hmul
      _ ≤ (n + 2) ^ cDAGRulePow * (n + 2) ^ k := Nat.mul_le_mul_right _ (Nat.le_trans h2 hC_pow)
      _ ≤ (n + 2) ^ (k + cDAGRulePow + 1) := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right (Nat.le_trans (by decide : 1 ≤ 2) hB)
            (Nat.le_trans (by rw [Nat.add_comm]) (Nat.le_succ (k + cDAGRulePow)))
  have hD_dp : D_φ.dagMaxDepth ≤ (c₁ + 1) * (Nat.log2 (n + 2) + 1) + (c₂ + 80) := by
    have hD_eq : D_dag.dagMaxDepth = D_dag0.dagMaxDepth := rfl
    have h1 : D_φ.dagMaxDepth ≤ D_dag0.dagMaxDepth + 64 := hD_eq ▸ hφ_dp
    have h2 : c₁ * (Nat.log2 (n + 2) + 1) ≤ (c₁ + 1) * (Nat.log2 (n + 2) + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ c₁)
    calc D_φ.dagMaxDepth ≤ D_dag0.dagMaxDepth + 64 := h1
      _ ≤ (c₁ * (Nat.log2 (n + 2) + 1) + c₂) + 64 := Nat.add_le_add_right hdp 64
      _ ≤ (c₁ + 1) * (Nat.log2 (n + 2) + 1) + (c₂ + 80) := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add h2 (Nat.add_le_add_left (by decide : 64 ≤ 80) c₂)
  exact Nat.not_lt_of_ge hC (hgt D_φ hD_dp)

/-- **Lower-Bound Transfer (CNF Refutations: `Frege` / `NC¹`-Frege Superpolynomial LB ⇒ `VNC¹` Unprovability):**
suppose `cnf n` implies `Φ` (`bformTranslate ... Φ`) in polynomial-size `O(log n)`-depth `DAGFrege`,
and `dagFregeCNFSystem` (or `logDepthFregeCNFSystem` / `treeFregeCNFSystem`) has no polynomial-size
refutations of `cnf`. Then `VNC¹` cannot refute `Φ` (`IsEmpty (VNC1Proof [] [Φ] [])`). -/
theorem frege_cnf_superpoly_lb_implies_vnc1_unprovable
    (cnf : (n : Nat) → CNF n) (Φ : SigmaB0Form) (k₀ : Nat)
    (hBridge : ∀ n : Nat,
      ∃ D₀ : DAGFregeProof (.imp (cnfToBalBForm (cnf n)) (bformTranslate (fun _ => 0) (stdBFormEnv n) Φ)),
        D₀.dagSize ≤ (n + 2) ^ k₀)
    (hlb : ∀ k : Nat, ∃ n : Nat,
      ∀ R : dagFregeCNFSystem.Proof (cnf n), (n + 2) ^ k < dagFregeCNFSystem.size R) :
    IsEmpty (VNC1Proof [] [Φ] []) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨k₁, _, hD₁⟩ := vnc1_proof_translates_to_poly_frege (Γ := [Φ]) (Δ := []) π
  let k := max k₀ k₁ + cDAGRulePow + 4
  obtain ⟨n, hgt⟩ := hlb k
  obtain ⟨D₀, hle₀⟩ := hBridge n
  obtain ⟨D₁0, hle₁⟩ := (hD₁ n).1
  let B_n := bformTranslate (fun _ => 0) (stdBFormEnv n) Φ
  have hSeq_eq : bSeqForm ([Φ].map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
      ([].map (bformTranslate (fun _ => 0) (stdBFormEnv n))) = .imp B_n .bot := by
    dsimp only [bSeqForm, List.map]; rw [bBigAnd.eq_def, balOr.eq_def]
  let D₁ : DAGFregeProof (.imp B_n .bot) :=
    ⟨D₁0.steps, D₁0.nonempty, D₁0.valid, hSeq_eq ▸ D₁0.concl_eq⟩
  let A_n := cnfToBalBForm (cnf n)
  let sCut : BSchema := .imp (.imp (.atom 0) (.atom 1)) (.imp (.imp (.atom 1) .bot) (.neg (.atom 0)))
  let d := max D₀.dagMaxDepth D₁.dagMaxDepth + 64
  have hA_dp : A_n.bDepth ≤ d - 64 := by
    have hlen := list_length_pos_of_ne_nil D₀.nonempty
    have h1 := D₀.bDepth_le_dagMaxDepth (k := D₀.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem D₀.nonempty, D₀.concl_eq] at h1
    dsimp only [A_n, BForm.bDepth] at h1 ⊢; omega
  have hB_dp : B_n.bDepth ≤ d - 64 := by
    have hlen := list_length_pos_of_ne_nil D₁.nonempty
    have h1 := D₁.bDepth_le_dagMaxDepth (k := D₁.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem D₁.nonempty, D₁.concl_eq] at h1
    dsimp only [B_n, BForm.bDepth] at h1 ⊢; omega
  have hA_sz : A_n.bSize ≤ D₀.dagSize := by
    have hlen := list_length_pos_of_ne_nil D₀.nonempty
    have h1 := D₀.line_bSize_le_dagSize (k := D₀.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem D₀.nonempty, D₀.concl_eq] at h1
    dsimp only [A_n, BForm.bSize] at h1 ⊢; omega
  have hB_sz : B_n.bSize ≤ D₁.dagSize := by
    have hlen := list_length_pos_of_ne_nil D₁.nonempty
    have h1 := D₁.line_bSize_le_dagSize (k := D₁.steps.length - 1) (by omega)
    rw [← List.getLast_eq_getElem D₁.nonempty, D₁.concl_eq] at h1
    dsimp only [B_n, BForm.bSize] at h1 ⊢; omega
  have hbD : ∀ ψ ∈ [A_n, B_n], ψ.bDepth ≤ max A_n.bDepth B_n.bDepth := fun ψ hψ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ; rcases hψ with rfl | rfl <;> omega
  have hbS : ∀ ψ ∈ [A_n, B_n], ψ.bSize ≤ A_n.bSize + B_n.bSize := fun ψ hψ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ; rcases hψ with rfl | rfl <;> omega
  have hS_pos : 1 ≤ A_n.bSize + B_n.bSize := by have := A_n.bSize_pos; omega
  have hRule := dag_rule4 sCut rfl (by decide) (by decide) (by decide) [A_n, B_n]
    (max A_n.bDepth B_n.bDepth) (A_n.bSize + B_n.bSize) d hS_pos hbD hbS (by omega)
  change DAGDerives d _ (.imp (.imp A_n B_n) (.imp (.imp B_n .bot) (.neg A_n))) at hRule
  have hd0 : DAGDerives d D₀.dagSize (.imp A_n B_n) := ⟨D₀, by omega, Nat.le_refl _⟩
  have hd1 : DAGDerives d D₁.dagSize (.imp B_n .bot) := ⟨D₁, by omega, Nat.le_refl _⟩
  obtain ⟨R, _, hR_sz⟩ := (hRule.mp hd0).mp hd1
  have hB2 : 2 ≤ n + 2 := by omega
  have h0' : D₀.dagSize ≤ (n + 2) ^ max k₀ k₁ :=
    Nat.le_trans hle₀ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have h1' : D₁.dagSize ≤ (n + 2) ^ max k₀ k₁ :=
    Nat.le_trans hle₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  have hC : 60000 * (cDAGRule + 2000) ≤ (n + 2) ^ cDAGRulePow := cDAGRule_le_pow hB2
  have hposM : 1 ≤ (n + 2) ^ max k₀ k₁ := Nat.pow_pos (by omega)
  have hbound : R.dagSize ≤ (n + 2) ^ k := by
    have hA_p : A_n.bSize ≤ (n + 2) ^ max k₀ k₁ := Nat.le_trans hA_sz h0'
    have hB_p : B_n.bSize ≤ (n + 2) ^ max k₀ k₁ := Nat.le_trans hB_sz h1'
    have ha : A_n.bSize + B_n.bSize ≤ 2 * (n + 2) ^ max k₀ k₁ := by
      calc A_n.bSize + B_n.bSize ≤ (n + 2) ^ max k₀ k₁ + (n + 2) ^ max k₀ k₁ := Nat.add_le_add hA_p hB_p
        _ = 2 * (n + 2) ^ max k₀ k₁ := (Nat.two_mul _).symm
    have hlin : ((B_n.imp .bot).imp A_n.neg).bSize + A_n.neg.bSize ≤ 4 * (n + 2) ^ max k₀ k₁ + 5 := by
      have hbot : BForm.bot.bSize = 1 := rfl
      have hs1 : ((B_n.imp .bot).imp A_n.neg).bSize = (B_n.bSize + 1 + 1) + (A_n.bSize + 1) + 1 := rfl
      have hs2 : A_n.neg.bSize = A_n.bSize + 1 := rfl
      rw [hs1, hs2]
      calc (B_n.bSize + 1 + 1) + (A_n.bSize + 1) + 1 + (A_n.bSize + 1)
          = B_n.bSize + A_n.bSize + A_n.bSize + 5 := by omega
        _ ≤ (n + 2) ^ max k₀ k₁ + (n + 2) ^ max k₀ k₁ + (n + 2) ^ max k₀ k₁ + 5 :=
            Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hB_p hA_p) hA_p) 5
        _ ≤ 4 * (n + 2) ^ max k₀ k₁ + 5 :=
            Nat.add_le_add_right (triple_le_quad ((n + 2) ^ max k₀ k₁)) 5
    have hmul : R.dagSize ≤ (2 * cDAGRule + 11) * (n + 2) ^ max k₀ k₁ := by
      let M := (n + 2) ^ max k₀ k₁
      have hm : cDAGRule * (A_n.bSize + B_n.bSize) ≤ 2 * cDAGRule * M := by
        calc cDAGRule * (A_n.bSize + B_n.bSize) ≤ cDAGRule * (2 * M) :=
              Nat.mul_le_mul_left cDAGRule ha
          _ = 2 * cDAGRule * M := by rw [← Nat.mul_assoc, Nat.mul_comm cDAGRule 2]
      have hlin' : ((B_n.imp .bot).imp A_n.neg).bSize + A_n.neg.bSize ≤ 9 * M := by
        calc _ ≤ 4 * M + 5 := hlin
          _ ≤ 4 * M + 5 * M := Nat.add_le_add_left (Nat.le_mul_of_pos_right 5 hposM) _
          _ = 9 * M := (Nat.add_mul 4 5 M).symm
      have hsum : R.dagSize ≤ 2 * cDAGRule * M + M + 9 * M + M := by
        have hperm : cDAGRule * (A_n.bSize + B_n.bSize) + D₀.dagSize +
            ((B_n.imp .bot).imp A_n.neg).bSize + D₁.dagSize + A_n.neg.bSize =
            cDAGRule * (A_n.bSize + B_n.bSize) + D₀.dagSize +
            (((B_n.imp .bot).imp A_n.neg).bSize + A_n.neg.bSize) + D₁.dagSize := by
          have h1 : ∀ a b c d e : Nat, a + b + c + d + e = a + b + (c + e) + d :=
            fun a b c d e => by omega
          exact h1 _ _ _ _ _
        calc R.dagSize ≤ cDAGRule * (A_n.bSize + B_n.bSize) + D₀.dagSize +
              ((B_n.imp .bot).imp A_n.neg).bSize + D₁.dagSize + A_n.neg.bSize := hR_sz
          _ = cDAGRule * (A_n.bSize + B_n.bSize) + D₀.dagSize +
              (((B_n.imp .bot).imp A_n.neg).bSize + A_n.neg.bSize) + D₁.dagSize := hperm
          _ ≤ 2 * cDAGRule * M + M + 9 * M + M :=
              Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hm h0') hlin') h1'
      have h11 : 2 * cDAGRule * M + M + 9 * M + M = (2 * cDAGRule + 11) * M := by
        calc 2 * cDAGRule * M + M + 9 * M + M
            = (2 * cDAGRule) * M + 1 * M + 9 * M + 1 * M := by rw [Nat.one_mul]
          _ = (2 * cDAGRule + 1 + 9 + 1) * M := by rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
          _ = (2 * cDAGRule + 11) * M := rfl
      exact Nat.le_trans hsum (le_of_eq h11)
    have h2c : 2 * cDAGRule + 11 ≤ 60000 * (cDAGRule + 2000) := by
      have h1 : 2 * cDAGRule + 11 ≤ 3 * cDAGRule + 3 * 2000 :=
        Nat.add_le_add (Nat.mul_le_mul_right cDAGRule (by decide : 2 ≤ 3)) (by decide : 11 ≤ 3 * 2000)
      rw [← Nat.mul_add] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by decide : 3 ≤ 60000))
    calc R.dagSize ≤ (2 * cDAGRule + 11) * (n + 2) ^ max k₀ k₁ := hmul
      _ ≤ 60000 * (cDAGRule + 2000) * (n + 2) ^ max k₀ k₁ := Nat.mul_le_mul_right _ h2c
      _ ≤ (n + 2) ^ cDAGRulePow * (n + 2) ^ max k₀ k₁ := Nat.mul_le_mul_right _ hC
      _ ≤ (n + 2) ^ k := by
          rw [← Nat.pow_add]
          have hexp : cDAGRulePow + max k₀ k₁ ≤ k := by
            dsimp only [k]; rw [Nat.add_comm cDAGRulePow]
            exact Nat.le_add_right _ 4
          exact Nat.pow_le_pow_right (Nat.le_trans (by decide : 1 ≤ 2) hB2) hexp
  exact Nat.not_lt_of_ge hbound (hgt R)

end PNP.VNC1ToFregeTranslation
