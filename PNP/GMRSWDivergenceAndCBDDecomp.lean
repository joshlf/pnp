/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DeterministicQueryLiftingCore
import PNP.MNSW98RoundEliminationCore
import PNP.Dinur23HellingerAndMissingElementCore

/-!
# Discrepancy, Finite Max-Divergence & CBD Decomposition (`GMRSW25` §5.1–5.3)

This module formalizes the information-theoretic and structural primitives from Section 5 of
Parikshit Gopalan, Raghu Meka, Prasad Raghavendra, Mihir Singhal, and Avi Wigderson, *The
communication complexity of distributed estimation* (`https://arxiv.org/abs/2511.21015`,
`doi:10.48550/arXiv.2511.21015`):

1. **Product-Distribution Discrepancy & Finite Max-Divergence (`Def 5.1`, `Def 5.8`):**
   - `rectDisc`: combinatorial rectangle discrepancy `Disc_Θ(f)` over finite `X × Y` (`Finset.sup'`)
     and `prodDisc`: `inf_{Θ_X × Θ_Y} Disc_Θ(f)`.
   - `maxRatio`, `maxDiv` (`D_∞(P ‖ Θ)`), `RatioBound`: completely finite likelihood-ratio and
     log₂ max-divergence calculus (`0` `MeasureTheory`).
2. **Typical Leaf Divergence for Interactive Protocols (`Lem 5.9` & `[GMRSW25-E1]`):**
   - `lem5_9_typical_maxDiv`: general Markov typicality on finite `(X, Z)` joint distributions.
   - `detComm_interactive_typical_maxDiv`: interactive `DetCommProtocol` leaf typicality via fixed-`y`
     Alice leaf-count (`≤ 2 ^ aliceCost`) and fixed-`x` Bob leaf-count (`≤ 2 ^ bobCost`), obtaining
     probability `≥ 3 / 4` (`C = 3`, `1 - 2 * 2^(-3) = 3 / 4`) of a constant-output rectangle
     `condA_leaf × condB_leaf` satisfying `D_∞ ≤ aliceCost + 3` and `D_∞ ≤ bobCost + 3`.
3. **Finite Abel Summation Discrepancy Bound (`Lem 5.11` & `[GMRSW25-E5]`):**
   - `finite_abel_decomp` and `lem5_11_discrepancy_of_maxDiv`: decomposes bounded nonnegative ratios
     via finite level-set peeling (`Finset.min'`) to prove `|𝔼_{P_X × Q_Y}[f]| ≤ 2^{C_X + C_Y} · Disc_Θ(f)`
     with zero `MeasureTheory` imports.
4. **Conjunctive Blockwise-Dense Decomposition (`Def 5.12`, `Lem 5.13` & `[GMRSW25-E4]`):**
   - `IsCBD`: finite `k`-conjunctive blockwise-dense distributions on `Fin t → Q`.
   - `lem5_13_cbd_decomposition`: proves `(F1)` marginal monotonicity, `(F2)` conditioning
     inequality, and `(F3)` inclusion-maximal `ρ`-heavy pair extraction (`ρ = 10k + 10 log₂ 100 / t`,
     using `[GMRSW25-E4]` `7 ≤ k * t` so `ρ ≤ 20k`), partitioning `Fin t → Q` into `(20k)`-CBD good
     pieces with `≤ t / 10` fixed coordinates plus a single error set of mass `≤ 1 / 100`.
5. **Pairwise Product Discrepancy (`Lem 5.19`, `Lem 5.17`, `Lem 5.18` & `[GMRSW25-E6]`):**
   - `lem5_19_typical_cond` / `lem5_19_typical_cond_maxDiv`: conditional distribution typicality.
   - `lem5_17_decoupled_pairwise_product`: `|𝔼[f(X₁, Y₁) f(X₂, Y₂)]| ≤ 2^(C_X + C_Y + 2C) Disc + 2^(1-C)`.
   - `lem5_18_mixed_pair_product`: 2-bin conditioning proving `2^(C_X + C_Y + 2C) Disc + 3 * 2^(-C)`.
-/

set_option autoImplicit false

namespace PNP.GMRSWDivergenceAndCBDDecomp

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore
open PNP.MNSW98RoundEliminationCore

/-! ## Section 1: Discrepancy (`Def 5.1`) and Finite Max-Divergence (`Def 5.8`) -/

section DiscrepancyAndMaxDiv

/-- Finite-domain rectangle discrepancy `Disc_Θ(f)` (`Def 5.1`) under `Θ_X × Θ_Y`. -/
noncomputable def rectDisc {X Y : Type} [Fintype X] [Fintype Y]
    (ΘX : X → ℝ) (ΘY : Y → ℝ) (f : X → Y → ℝ) : ℝ :=
  (Finset.univ : Finset (Finset X × Finset Y)).sup' ⟨(∅, ∅), Finset.mem_univ _⟩
    fun R => |∑ x ∈ R.1, ∑ y ∈ R.2, ΘX x * ΘY y * f x y|

/-- Rectangle discrepancy is always nonnegative. -/
theorem rectDisc_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    (ΘX : X → ℝ) (ΘY : Y → ℝ) (f : X → Y → ℝ) :
    0 ≤ rectDisc ΘX ΘY f := by
  have h0 : |∑ x ∈ (∅ : Finset X), ∑ y ∈ (∅ : Finset Y), ΘX x * ΘY y * f x y| = 0 := by simp
  rw [← h0]
  exact Finset.le_sup' (f := fun R : Finset X × Finset Y =>
    |∑ x ∈ R.1, ∑ y ∈ R.2, ΘX x * ΘY y * f x y|) (Finset.mem_univ ((∅, ∅) : Finset X × Finset Y))

/-- Every combinatorial rectangle `A × B` has `Θ_X × Θ_Y`-weighted sum at most `rectDisc`. -/
theorem abs_sum_rect_le_rectDisc {X Y : Type} [Fintype X] [Fintype Y]
    (ΘX : X → ℝ) (ΘY : Y → ℝ) (f : X → Y → ℝ) (A : Finset X) (B : Finset Y) :
    |∑ x ∈ A, ∑ y ∈ B, ΘX x * ΘY y * f x y| ≤ rectDisc ΘX ΘY f :=
  Finset.le_sup' (f := fun R : Finset X × Finset Y =>
    |∑ x ∈ R.1, ∑ y ∈ R.2, ΘX x * ΘY y * f x y|) (Finset.mem_univ (A, B))

/-- Upper bound `rectDisc ΘX ΘY f ≤ D` from uniform rectangle bounds. -/
theorem rectDisc_le_of_all {X Y : Type} [Fintype X] [Fintype Y]
    (ΘX : X → ℝ) (ΘY : Y → ℝ) (f : X → Y → ℝ) {D : ℝ}
    (hD : ∀ (A : Finset X) (B : Finset Y), |∑ x ∈ A, ∑ y ∈ B, ΘX x * ΘY y * f x y| ≤ D) :
    rectDisc ΘX ΘY f ≤ D :=
  Finset.sup'_le _ _ fun R _ => hD R.1 R.2

/-- For probability distributions `Θ_X, Θ_Y` and `|f| ≤ 1`, `rectDisc ΘX ΘY f ≤ 1`. -/
theorem rectDisc_le_one {X Y : Type} [Fintype X] [Fintype Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} (hX : IsDist ΘX) (hY : IsDist ΘY)
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) :
    rectDisc ΘX ΘY f ≤ 1 := by
  refine rectDisc_le_of_all ΘX ΘY f fun A B => ?_
  calc |∑ x ∈ A, ∑ y ∈ B, ΘX x * ΘY y * f x y|
      ≤ ∑ x ∈ A, |∑ y ∈ B, ΘX x * ΘY y * f x y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ A, ∑ y ∈ B, |ΘX x * ΘY y * f x y| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ A, ∑ y ∈ B, ΘX x * ΘY y := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hX.nonneg x), abs_of_nonneg (hY.nonneg y)]
        exact mul_le_of_le_one_right (mul_nonneg (hX.nonneg x) (hY.nonneg y)) (hf x y)
    _ ≤ ∑ x ∈ A, ∑ y : Y, ΘX x * ΘY y := by
        refine Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun y _ _ =>
            mul_nonneg (hX.nonneg x) (hY.nonneg y)
    _ ≤ ∑ x : X, ∑ y : Y, ΘX x * ΘY y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ =>
          Finset.sum_nonneg fun y _ => mul_nonneg (hX.nonneg x) (hY.nonneg y)
    _ = 1 := by
        simp_rw [← Finset.mul_sum, hY.sum_eq_one, mul_one]
        exact hX.sum_eq_one

/-- Product-distribution discrepancy `Disc^×(f) = inf_{Θ_X × Θ_Y} Disc_Θ(f)` (`Def 5.1`). -/
noncomputable def prodDisc {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ) : ℝ :=
  sInf { d : ℝ | ∃ (ΘX : X → ℝ) (ΘY : Y → ℝ), IsDist ΘX ∧ IsDist ΘY ∧ d = rectDisc ΘX ΘY f }

/-- `prodDisc f` is always nonnegative (`0 ≤ Disc^×(f)`). -/
theorem prodDisc_nonneg {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) : 0 ≤ prodDisc f :=
  Real.sInf_nonneg fun _ ⟨ΘX, ΘY, _, _, hd⟩ => hd ▸ rectDisc_nonneg ΘX ΘY f

/-- `prodDisc f ≤ rectDisc ΘX ΘY f` for any product distribution `Θ_X × Θ_Y`. -/
theorem prodDisc_le_rectDisc {X Y : Type} [Fintype X] [Fintype Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} (hX : IsDist ΘX) (hY : IsDist ΘY) (f : X → Y → ℝ) :
    prodDisc f ≤ rectDisc ΘX ΘY f :=
  csInf_le ⟨0, fun _ ⟨a, b, _, _, hd⟩ => hd ▸ rectDisc_nonneg a b f⟩ ⟨ΘX, ΘY, hX, hY, rfl⟩

/-- For any `d > prodDisc f`, there exists a product distribution `Θ_X × Θ_Y` with
`rectDisc ΘX ΘY f < d`. -/
theorem exists_dist_rectDisc_lt {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) {d : ℝ} (hd : prodDisc f < d) :
    ∃ (ΘX : X → ℝ) (ΘY : Y → ℝ), IsDist ΘX ∧ IsDist ΘY ∧ rectDisc ΘX ΘY f < d := by
  have hne : { r : ℝ | ∃ (ΘX : X → ℝ) (ΘY : Y → ℝ),
      IsDist ΘX ∧ IsDist ΘY ∧ r = rectDisc ΘX ΘY f }.Nonempty :=
    ⟨rectDisc unifDist unifDist f, unifDist, unifDist, isDist_unifDist, isDist_unifDist, rfl⟩
  obtain ⟨r, ⟨ΘX, ΘY, hX, hY, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne hd
  exact ⟨ΘX, ΘY, hX, hY, hr⟩

/-- Absolute continuity of finite functions: `Θ a = 0 → P a = 0`. -/
def AbsCont {α : Type} (P Θ : α → ℝ) : Prop :=
  ∀ a, Θ a = 0 → P a = 0

/-- Upper likelihood ratio `max_a (P a / Θ a)` (`Def 5.8`, `0` where `Θ a = P a = 0`). -/
noncomputable def maxRatio {α : Type} [Fintype α] [Nonempty α] (P Θ : α → ℝ) : ℝ :=
  (Finset.univ : Finset α).sup' Finset.univ_nonempty
    fun a => if Θ a = 0 then (if P a = 0 then 0 else 1) else P a / Θ a

/-- Finite base-2 max-divergence `D_∞(P ‖ Θ) = log₂(max_a P(a) / Θ(a))` (`Def 5.8`). -/
noncomputable def maxDiv {α : Type} [Fintype α] [Nonempty α] (P Θ : α → ℝ) : ℝ :=
  Real.logb 2 (maxRatio P Θ)

/-- Pointwise likelihood-ratio certificate `∀ a, 0 ≤ P a ∧ 0 ≤ Θ a ∧ P a ≤ M * Θ a`. -/
def RatioBound {α : Type} (P Θ : α → ℝ) (M : ℝ) : Prop :=
  (∀ a, 0 ≤ P a) ∧ (∀ a, 0 ≤ Θ a) ∧ ∀ a, P a ≤ M * Θ a

/-- `RatioBound` implies absolute continuity `AbsCont P Θ`. -/
theorem RatioBound.absCont {α : Type} {P Θ : α → ℝ} {M : ℝ} (h : RatioBound P Θ M) :
    AbsCont P Θ := fun a ha => by
  have h1 := h.1 a
  have h2 := h.2.2 a
  rw [ha, mul_zero] at h2
  linarith

/-- Nonnegative `M`-ratio bound implies `maxRatio P Θ ≤ M`. -/
theorem RatioBound.maxRatio_le {α : Type} [Fintype α] [Nonempty α] {P Θ : α → ℝ} {M : ℝ}
    (h : RatioBound P Θ M) (hM : 0 ≤ M) : maxRatio P Θ ≤ M := by
  refine Finset.sup'_le _ _ fun a _ => ?_
  by_cases h0 : Θ a = 0
  · simp only [h0, ↓reduceIte, h.absCont a h0]
    exact hM
  · have hpos : 0 < Θ a := lt_of_le_of_ne (h.2.1 a) (Ne.symm h0)
    simp only [h0, ↓reduceIte]
    exact (div_le_iff₀ hpos).mpr (h.2.2 a)

/-- `RatioBound P Θ M₁` and `M₁ ≤ M₂` (with `0 ≤ Θ`) give `RatioBound P Θ M₂`. -/
theorem RatioBound.mono {α : Type} {P Θ : α → ℝ} {M₁ M₂ : ℝ}
    (h : RatioBound P Θ M₁) (hle : M₁ ≤ M₂) : RatioBound P Θ M₂ :=
  ⟨h.1, h.2.1, fun a => le_trans (h.2.2 a) (mul_le_mul_of_nonneg_right hle (h.2.1 a))⟩

/-- Composing `RatioBound P D M₁` and `RatioBound D Θ M₂` multiplies the ratio bounds. -/
theorem RatioBound.trans {α : Type} {P D Θ : α → ℝ} {M₁ M₂ : ℝ}
    (h₁ : RatioBound P D M₁) (h₂ : RatioBound D Θ M₂) (hM₁ : 0 ≤ M₁) :
    RatioBound P Θ (M₁ * M₂) :=
  ⟨h₁.1, h₂.2.1, fun a =>
    le_trans (h₁.2.2 a) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h₂.2.2 a) hM₁)⟩

/-- For nonnegative `P, Θ` with `AbsCont P Θ`, `maxRatio P Θ ≥ 0` and `P a ≤ maxRatio P Θ * Θ a`. -/
theorem ratioBound_maxRatio {α : Type} [Fintype α] [Nonempty α] {P Θ : α → ℝ}
    (hP : ∀ a, 0 ≤ P a) (hΘ : ∀ a, 0 ≤ Θ a) (hac : AbsCont P Θ) :
    0 ≤ maxRatio P Θ ∧ RatioBound P Θ (maxRatio P Θ) := by
  have hmax_nn : 0 ≤ maxRatio P Θ := by
    let a0 : α := Classical.arbitrary α
    have h0 : 0 ≤ (if Θ a0 = 0 then (if P a0 = 0 then (0 : ℝ) else 1) else P a0 / Θ a0) := by
      split_ifs
      · norm_num
      · norm_num
      · exact div_nonneg (hP a0) (hΘ a0)
    exact le_trans h0 (Finset.le_sup' (f := fun a =>
      if Θ a = 0 then (if P a = 0 then (0 : ℝ) else 1) else P a / Θ a) (Finset.mem_univ a0))
  refine ⟨hmax_nn, hP, hΘ, fun a => ?_⟩
  by_cases h0 : Θ a = 0
  · rw [h0, mul_zero, hac a h0]
  · have hpos : 0 < Θ a := lt_of_le_of_ne (hΘ a) (Ne.symm h0)
    have hle := Finset.le_sup' (f := fun b =>
      if Θ b = 0 then (if P b = 0 then (0 : ℝ) else 1) else P b / Θ b) (Finset.mem_univ a)
    simp only [h0, ↓reduceIte] at hle
    exact (div_le_iff₀ hpos).mp hle

/-- Every pair of absolutely continuous distributions satisfies `1 ≤ maxRatio P Θ` and `0 ≤ maxDiv P Θ`. -/
theorem one_le_maxRatio_of_isDist {α : Type} [Fintype α] [Nonempty α] {P Θ : α → ℝ}
    (hP : IsDist P) (hΘ : IsDist Θ) (hac : AbsCont P Θ) :
    1 ≤ maxRatio P Θ ∧ 0 ≤ maxDiv P Θ := by
  have ⟨_, hrb⟩ := ratioBound_maxRatio hP.nonneg hΘ.nonneg hac
  have h1 : 1 ≤ maxRatio P Θ := by
    calc (1 : ℝ) = ∑ a, P a := hP.sum_eq_one.symm
      _ ≤ ∑ a, maxRatio P Θ * Θ a := Finset.sum_le_sum fun a _ => hrb.2.2 a
      _ = maxRatio P Θ * ∑ a, Θ a := (Finset.mul_sum _ _ _).symm
      _ = maxRatio P Θ := by rw [hΘ.sum_eq_one, mul_one]
  refine ⟨h1, Real.logb_nonneg (by norm_num) h1⟩

/-- Equivalence `maxDiv P Θ ≤ C ↔ maxRatio P Θ ≤ 2 ^ C` for absolutely continuous distributions. -/
theorem maxDiv_le_iff_maxRatio_le {α : Type} [Fintype α] [Nonempty α] {P Θ : α → ℝ}
    (hP : IsDist P) (hΘ : IsDist Θ) (hac : AbsCont P Θ) (C : ℝ) :
    maxDiv P Θ ≤ C ↔ maxRatio P Θ ≤ (2 : ℝ) ^ C := by
  have ⟨h1, _⟩ := one_le_maxRatio_of_isDist hP hΘ hac
  exact Real.logb_le_iff_le_rpow (by norm_num) (lt_of_lt_of_le zero_lt_one h1)

/-- For distributions with `AbsCont P Θ`, `maxDiv P Θ ≤ C ↔ RatioBound P Θ (2 ^ C)`. -/
theorem maxDiv_le_iff_ratioBound {α : Type} [Fintype α] [Nonempty α] {P Θ : α → ℝ}
    (hP : IsDist P) (hΘ : IsDist Θ) (hac : AbsCont P Θ) (C : ℝ) :
    maxDiv P Θ ≤ C ↔ RatioBound P Θ ((2 : ℝ) ^ C) := by
  rw [maxDiv_le_iff_maxRatio_le hP hΘ hac C]
  constructor
  · intro hle
    exact (ratioBound_maxRatio hP.nonneg hΘ.nonneg hac).2.mono hle
  · intro hrb
    exact hrb.maxRatio_le (by positivity)

/-- Data-processing / triangle bound: `maxDiv P Θ ≤ maxDiv P D + maxDiv D Θ`. -/
theorem maxDiv_trans_le {α : Type} [Fintype α] [Nonempty α] {P D Θ : α → ℝ}
    (hP : IsDist P) (hD : IsDist D) (hΘ : IsDist Θ)
    (hac1 : AbsCont P D) (hac2 : AbsCont D Θ) :
    maxDiv P Θ ≤ maxDiv P D + maxDiv D Θ := by
  have ⟨_, hrb1⟩ := ratioBound_maxRatio hP.nonneg hD.nonneg hac1
  have ⟨_, hrb2⟩ := ratioBound_maxRatio hD.nonneg hΘ.nonneg hac2
  have ⟨hm1, _⟩ := one_le_maxRatio_of_isDist hP hD hac1
  have ⟨hm2, _⟩ := one_le_maxRatio_of_isDist hD hΘ hac2
  have hac12 : AbsCont P Θ := fun a ha => hac1 a (hac2 a ha)
  rw [maxDiv_le_iff_ratioBound hP hΘ hac12, Real.rpow_add (by norm_num)]
  unfold maxDiv
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  exact hrb1.trans hrb2 (by linarith)

/-- Product of ratio bounds: `pairDist P Q ≤ (M₁ * M₂) * pairDist ΘX ΘY`. -/
theorem ratioBound_pairDist {X Y : Type} [Fintype X] [Fintype Y]
    {P : X → ℝ} {Q : Y → ℝ} {ΘX : X → ℝ} {ΘY : Y → ℝ}
    {M₁ M₂ : ℝ} (h1 : RatioBound P ΘX M₁) (h2 : RatioBound Q ΘY M₂)
    (hM1 : 0 ≤ M₁) :
    RatioBound (pairDist P Q) (pairDist ΘX ΘY) (M₁ * M₂) := by
  refine ⟨fun xy => mul_nonneg (h1.1 xy.1) (h2.1 xy.2),
    fun xy => mul_nonneg (h1.2.1 xy.1) (h2.2.1 xy.2), fun xy => ?_⟩
  unfold pairDist
  calc P xy.1 * Q xy.2 ≤ (M₁ * ΘX xy.1) * Q xy.2 :=
        mul_le_mul_of_nonneg_right (h1.2.2 xy.1) (h2.1 xy.2)
    _ ≤ (M₁ * ΘX xy.1) * (M₂ * ΘY xy.2) :=
        mul_le_mul_of_nonneg_left (h2.2.2 xy.2) (mul_nonneg hM1 (h1.2.1 xy.1))
    _ = (M₁ * M₂) * (ΘX xy.1 * ΘY xy.2) := by ring

end DiscrepancyAndMaxDiv

/-! ## Section 2: `Lemma 5.9` & Interactive `DetCommProtocol` Leaf Typicality (`[GMRSW25-E1]`) -/

section LeafTypicality

/-- First marginal `P_X(x) = ∑_z J(x, z)` of a finite joint distribution `J`. -/
noncomputable def margFst {X Z : Type} [Fintype Z] (J : X × Z → ℝ) : X → ℝ :=
  fun x => ∑ z : Z, J (x, z)

/-- Second marginal `P_Z(z) = ∑_x J(x, z)` of a finite joint distribution `J`. -/
noncomputable def margSnd {X Z : Type} [Fintype X] (J : X × Z → ℝ) : Z → ℝ :=
  fun z => ∑ x : X, J (x, z)

/-- Conditional distribution `P_{X | Z=z}` (`0` when `margSnd J z ≤ 0`). -/
noncomputable def condFst {X Z : Type} [Fintype X] (J : X × Z → ℝ) (z : Z) : X → ℝ :=
  fun x => if 0 < margSnd J z then J (x, z) / margSnd J z else 0

/-- Marginals of a finite joint distribution are valid distributions. -/
theorem isDist_margFst {X Z : Type} [Fintype X] [Fintype Z] {J : X × Z → ℝ} (hJ : IsDist J) :
    IsDist (margFst J) := by
  refine ⟨fun x => Finset.sum_nonneg fun z _ => hJ.nonneg (x, z), ?_⟩
  unfold margFst
  rw [← Fintype.sum_prod_type']
  exact hJ.sum_eq_one

/-- Second marginal of a finite joint distribution is a valid distribution. -/
theorem isDist_margSnd {X Z : Type} [Fintype X] [Fintype Z] {J : X × Z → ℝ} (hJ : IsDist J) :
    IsDist (margSnd J) := by
  refine ⟨fun z => Finset.sum_nonneg fun x _ => hJ.nonneg (x, z), ?_⟩
  unfold margSnd
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact hJ.sum_eq_one

/-- For any `z` with `0 < margSnd J z`, `condFst J z` is a valid distribution and has
`RatioBound (condFst J z) (margFst J) (1 / margSnd J z)`. -/
theorem condFst_isDist_and_ratioBound {X Z : Type} [Fintype X] [Fintype Z]
    {J : X × Z → ℝ} (hJ : IsDist J) {z : Z} (hz : 0 < margSnd J z) :
    IsDist (condFst J z) ∧ RatioBound (condFst J z) (margFst J) (1 / margSnd J z) := by
  refine ⟨⟨fun x => by unfold condFst; simp only [hz, ↓reduceIte]; exact div_nonneg (hJ.nonneg _) hz.le,
    ?_⟩, ?_⟩
  · unfold condFst
    simp only [hz, ↓reduceIte, ← Finset.sum_div]
    change margSnd J z / margSnd J z = 1
    exact div_self hz.ne'
  · refine ⟨fun x => by unfold condFst; simp only [hz, ↓reduceIte]; exact div_nonneg (hJ.nonneg _) hz.le,
      (isDist_margFst hJ).nonneg, fun x => ?_⟩
    unfold condFst margFst
    simp only [hz, ↓reduceIte]
    have hle : J (x, z) ≤ ∑ z' : Z, J (x, z') :=
      Finset.single_le_sum (fun z' _ => hJ.nonneg (x, z')) (Finset.mem_univ z)
    rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hz.le)

/-- **Lemma 5.9 (`lem5_9_typical_maxDiv`, `GMRSW25` §5.2):**
For any joint distribution `J` on `X × Z` and any `C : ℝ`, with probability at least `1 - 2 ^ (-C)`
over `z ∼ margSnd J`, we have `0 < margSnd J z` and `D_∞(P_{X|Z=z} ‖ P_X) ≤ log₂ |Z| + C`. -/
theorem lem5_9_typical_maxDiv {X Z : Type} [Fintype X] [Fintype Z] [Nonempty X] [Nonempty Z]
    {J : X × Z → ℝ} (hJ : IsDist J) (C : ℝ) :
    1 - (2 : ℝ) ^ (-C) ≤ ∑ z : Z,
      if 0 < margSnd J z ∧ maxDiv (condFst J z) (margFst J) ≤ Real.logb 2 (Fintype.card Z) + C
      then margSnd J z else 0 := by
  classical
  have hZ_pos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2C_pos : (0 : ℝ) < (2 : ℝ) ^ C := by positivity
  have hth_pos : 0 < (Fintype.card Z : ℝ) * (2 : ℝ) ^ C := mul_pos hZ_pos h2C_pos
  have hexp : ∑ z : Z, (if 0 < margSnd J z then
      margSnd J z * maxRatio (condFst J z) (margFst J) else 0) ≤ (Fintype.card Z : ℝ) := by
    calc ∑ z : Z, (if 0 < margSnd J z then margSnd J z * maxRatio (condFst J z) (margFst J) else 0)
        ≤ ∑ _z : Z, (1 : ℝ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          by_cases hz : 0 < margSnd J z
          · simp only [hz, ↓reduceIte]
            have ⟨_, hrb⟩ := condFst_isDist_and_ratioBound hJ hz
            have hmr : maxRatio (condFst J z) (margFst J) ≤ 1 / margSnd J z :=
              hrb.maxRatio_le (div_nonneg zero_le_one hz.le)
            calc margSnd J z * maxRatio (condFst J z) (margFst J)
                ≤ margSnd J z * (1 / margSnd J z) := mul_le_mul_of_nonneg_left hmr hz.le
              _ = 1 := mul_one_div_cancel hz.ne'
          · simp [hz]
      _ = (Fintype.card Z : ℝ) := by simp
  have hbad : ∑ z : Z, (if ¬(0 < margSnd J z ∧
      maxDiv (condFst J z) (margFst J) ≤ Real.logb 2 (Fintype.card Z) + C)
      then margSnd J z else 0) ≤ (2 : ℝ) ^ (-C) := by
    have hpt : ∀ z : Z, (if ¬(0 < margSnd J z ∧
        maxDiv (condFst J z) (margFst J) ≤ Real.logb 2 (Fintype.card Z) + C)
        then margSnd J z else 0) ≤
        (if 0 < margSnd J z then margSnd J z * maxRatio (condFst J z) (margFst J) else 0) /
          ((Fintype.card Z : ℝ) * (2 : ℝ) ^ C) := fun z => by
      by_cases hz : 0 < margSnd J z
      · have ⟨hc, hrb⟩ := condFst_isDist_and_ratioBound hJ hz
        have hiff := maxDiv_le_iff_maxRatio_le hc (isDist_margFst hJ) hrb.absCont
          (Real.logb 2 (Fintype.card Z) + C)
        have hrpow : (2 : ℝ) ^ (Real.logb 2 (Fintype.card Z) + C) =
            (Fintype.card Z : ℝ) * (2 : ℝ) ^ C := by
          rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hZ_pos]
        by_cases hdiv : maxDiv (condFst J z) (margFst J) ≤ Real.logb 2 (Fintype.card Z) + C
        · simp only [hz, hdiv, and_self, not_true_eq_false, ↓reduceIte]
          have hm_nn := (ratioBound_maxRatio hc.nonneg (isDist_margFst hJ).nonneg hrb.absCont).1
          positivity
        · simp only [hz, hdiv, and_false, not_false_eq_true, ↓reduceIte]
          have hgt : (Fintype.card Z : ℝ) * (2 : ℝ) ^ C < maxRatio (condFst J z) (margFst J) := by
            rw [← hrpow]
            exact not_le.mp (fun h => hdiv (hiff.mpr h))
          rw [le_div_iff₀ hth_pos]
          exact mul_le_mul_of_nonneg_left hgt.le hz.le
      · have h0 : margSnd J z = 0 :=
          le_antisymm (not_lt.mp hz) ((isDist_margSnd hJ).nonneg z)
        simp [h0]
    calc ∑ z : Z, (if ¬(0 < margSnd J z ∧
          maxDiv (condFst J z) (margFst J) ≤ Real.logb 2 (Fintype.card Z) + C)
          then margSnd J z else 0)
        ≤ ∑ z : Z, (if 0 < margSnd J z then
            margSnd J z * maxRatio (condFst J z) (margFst J) else 0) /
            ((Fintype.card Z : ℝ) * (2 : ℝ) ^ C) := Finset.sum_le_sum fun z _ => hpt z
      _ = (∑ z : Z, (if 0 < margSnd J z then
            margSnd J z * maxRatio (condFst J z) (margFst J) else 0)) /
            ((Fintype.card Z : ℝ) * (2 : ℝ) ^ C) := (Finset.sum_div _ _ _).symm
      _ ≤ (Fintype.card Z : ℝ) / ((Fintype.card Z : ℝ) * (2 : ℝ) ^ C) :=
          div_le_div_of_nonneg_right hexp hth_pos.le
      _ = (2 : ℝ) ^ (-C) := by
          rw [Real.rpow_neg (by norm_num), div_eq_inv_mul, mul_inv]
          field_simp [hZ_pos.ne']
  have hsum := (isDist_margSnd hJ).sum_eq_one
  have hsplit : ∑ z : Z, margSnd J z =
      (∑ z : Z, if 0 < margSnd J z ∧
          maxDiv (condFst J z) (margFst J) ≤ Real.logb 2 (Fintype.card Z) + C
        then margSnd J z else 0) +
      (∑ z : Z, if ¬(0 < margSnd J z ∧
          maxDiv (condFst J z) (margFst J) ≤ Real.logb 2 (Fintype.card Z) + C)
        then margSnd J z else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  linarith

/-- Alice-side communication depth along a `DetCommProtocol` tree (number of Alice queries). -/
def aliceCost {X Y α : Type} : DetCommProtocol X Y α → Nat
  | .leaf _ => 0
  | .alice _ l r => 1 + max (aliceCost l) (aliceCost r)
  | .bob _ l r => max (aliceCost l) (aliceCost r)

/-- Bob-side communication depth along a `DetCommProtocol` tree (number of Bob queries). -/
def bobCost {X Y α : Type} : DetCommProtocol X Y α → Nat
  | .leaf _ => 0
  | .alice _ l r => max (bobCost l) (bobCost r)
  | .bob _ l r => 1 + max (bobCost l) (bobCost r)

/-- Alice depth is always bounded by total tree cost `ccCost`. -/
theorem aliceCost_le_ccCost {X Y α : Type} :
    ∀ π : DetCommProtocol X Y α, aliceCost π ≤ π.ccCost
  | .leaf _ => Nat.le_refl 0
  | .alice _ l r => by
      dsimp only [aliceCost, DetCommProtocol.ccCost]
      rw [Nat.add_comm 1 _]
      exact Nat.succ_le_succ (max_le_max (aliceCost_le_ccCost l) (aliceCost_le_ccCost r))
  | .bob _ l r => by
      dsimp only [aliceCost, DetCommProtocol.ccCost]
      exact le_trans (max_le_max (aliceCost_le_ccCost l) (aliceCost_le_ccCost r)) (Nat.le_succ _)

/-- Bob depth is always bounded by total tree cost `ccCost`. -/
theorem bobCost_le_ccCost {X Y α : Type} :
    ∀ π : DetCommProtocol X Y α, bobCost π ≤ π.ccCost
  | .leaf _ => Nat.le_refl 0
  | .alice _ l r => by
      dsimp only [bobCost, DetCommProtocol.ccCost]
      exact le_trans (max_le_max (bobCost_le_ccCost l) (bobCost_le_ccCost r)) (Nat.le_succ _)
  | .bob _ l r => by
      dsimp only [bobCost, DetCommProtocol.ccCost]
      rw [Nat.add_comm 1 _]
      exact Nat.succ_le_succ (max_le_max (bobCost_le_ccCost l) (bobCost_le_ccCost r))

/-- Full transcript branch path (`Bool` list) followed by `π` on `(x, y)`. -/
def leafPath {X Y α : Type} : DetCommProtocol X Y α → X → Y → List Bool
  | .leaf _, _, _ => []
  | .alice f l r, x, y => if f x then true :: leafPath r x y else false :: leafPath l x y
  | .bob g l r, x, y => if g y then true :: leafPath r x y else false :: leafPath l x y

/-- Output label reached at transcript path `p : List Bool` (totalized default at invalid paths). -/
def leafVal {X Y α : Type} : DetCommProtocol X Y α → List Bool → α
  | .leaf a, _ => a
  | .alice _ l r, b :: bs => if b then leafVal r bs else leafVal l bs
  | .alice _ l _, [] => leafVal l []
  | .bob _ l r, b :: bs => if b then leafVal r bs else leafVal l bs
  | .bob _ l _, [] => leafVal l []

/-- On any `(x, y)`, `π.eval x y` equals `leafVal π (leafPath π x y)`. -/
theorem eval_eq_leafVal_leafPath {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (x : X) (y : Y), π.eval x y = leafVal π (leafPath π x y)
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
      dsimp only [DetCommProtocol.eval, leafPath]
      cases hx : f x <;> simp [leafVal, eval_eq_leafVal_leafPath]
  | .bob g l r, x, y => by
      dsimp only [DetCommProtocol.eval, leafPath]
      cases hy : g y <;> simp [leafVal, eval_eq_leafVal_leafPath]

/-- Alice-side consistency predicate for transcript path `p : List Bool` (`Bool`). -/
def aliceMatches {X Y α : Type} : DetCommProtocol X Y α → List Bool → X → Bool
  | .leaf _, [], _ => true
  | .leaf _, _ :: _, _ => false
  | .alice _ _ _, [], _ => false
  | .alice f l r, b :: bs, x => if b then f x && aliceMatches r bs x else !(f x) && aliceMatches l bs x
  | .bob _ _ _, [], _ => false
  | .bob _ l r, b :: bs, x => if b then aliceMatches r bs x else aliceMatches l bs x

/-- Bob-side consistency predicate for transcript path `p : List Bool` (`Bool`). -/
def bobMatches {X Y α : Type} : DetCommProtocol X Y α → List Bool → Y → Bool
  | .leaf _, [], _ => true
  | .leaf _, _ :: _, _ => false
  | .alice _ _ _, [], _ => false
  | .alice _ l r, b :: bs, y => if b then bobMatches r bs y else bobMatches l bs y
  | .bob _ _ _, [], _ => false
  | .bob g l r, b :: bs, y => if b then g y && bobMatches r bs y else !(g y) && bobMatches l bs y

/-- Combinatorial rectangle factorization: `leafPath π x y = p` iff both players match `p`. -/
theorem leafPath_eq_iff {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (p : List Bool) (x : X) (y : Y),
      leafPath π x y = p ↔ aliceMatches π p x = true ∧ bobMatches π p y = true
  | .leaf _, [], _, _ => by simp [leafPath, aliceMatches, bobMatches]
  | .leaf _, _ :: _, _, _ => by simp [leafPath, aliceMatches, bobMatches]
  | .alice f l r, [], x, y => by
      dsimp only [leafPath, aliceMatches, bobMatches]
      cases f x <;> simp
  | .alice f l r, b :: bs, x, y => by
      dsimp only [leafPath, aliceMatches, bobMatches]
      cases b <;> cases hx : f x <;> simp [leafPath_eq_iff]
  | .bob g l r, [], x, y => by
      dsimp only [leafPath, aliceMatches, bobMatches]
      cases g y <;> simp
  | .bob g l r, b :: bs, x, y => by
      dsimp only [leafPath, aliceMatches, bobMatches]
      cases b <;> cases hy : g y <;> simp [leafPath_eq_iff]

/-- If `aliceMatches π p x = true` and `bobMatches π p y = true`, then `π.eval x y = leafVal π p`. -/
theorem eval_eq_leafVal_of_matches {X Y α : Type} (π : DetCommProtocol X Y α) (p : List Bool)
    {x : X} {y : Y} (hx : aliceMatches π p x = true) (hy : bobMatches π p y = true) :
    π.eval x y = leafVal π p := by
  have hp := (leafPath_eq_iff π p x y).mpr ⟨hx, hy⟩
  rw [eval_eq_leafVal_leafPath, hp]

/-- Finite set of transcript paths compatible with a fixed Bob input `y`. -/
def aliceCompatiblePaths {X Y α : Type} : DetCommProtocol X Y α → Y → Finset (List Bool)
  | .leaf _, _ => {[]}
  | .alice _ l r, y =>
      (aliceCompatiblePaths l y).image (false :: ·) ∪
      (aliceCompatiblePaths r y).image (true :: ·)
  | .bob g l r, y =>
      if g y then (aliceCompatiblePaths r y).image (true :: ·)
      else (aliceCompatiblePaths l y).image (false :: ·)

/-- Finite set of transcript paths compatible with a fixed Alice input `x`. -/
def bobCompatiblePaths {X Y α : Type} : DetCommProtocol X Y α → X → Finset (List Bool)
  | .leaf _, _ => {[]}
  | .alice f l r, x =>
      if f x then (bobCompatiblePaths r x).image (true :: ·)
      else (bobCompatiblePaths l x).image (false :: ·)
  | .bob _ l r, x =>
      (bobCompatiblePaths l x).image (false :: ·) ∪
      (bobCompatiblePaths r x).image (true :: ·)

/-- Every realized path `leafPath π x y` lies in `aliceCompatiblePaths π y`. -/
theorem leafPath_mem_aliceCompatiblePaths {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (x : X) (y : Y),
      leafPath π x y ∈ aliceCompatiblePaths π y
  | .leaf _, _, _ => by simp [leafPath, aliceCompatiblePaths]
  | .alice f l r, x, y => by
      dsimp only [leafPath, aliceCompatiblePaths]
      cases hx : f x
      · simp [Finset.mem_image, leafPath_mem_aliceCompatiblePaths l x y]
      · simp [Finset.mem_image, leafPath_mem_aliceCompatiblePaths r x y]
  | .bob g l r, x, y => by
      dsimp only [leafPath, aliceCompatiblePaths]
      cases hy : g y
      · simp [Finset.mem_image, leafPath_mem_aliceCompatiblePaths l x y]
      · simp [Finset.mem_image, leafPath_mem_aliceCompatiblePaths r x y]

/-- Every realized path `leafPath π x y` lies in `bobCompatiblePaths π x`. -/
theorem leafPath_mem_bobCompatiblePaths {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (x : X) (y : Y),
      leafPath π x y ∈ bobCompatiblePaths π x
  | .leaf _, _, _ => by simp [leafPath, bobCompatiblePaths]
  | .alice f l r, x, y => by
      dsimp only [leafPath, bobCompatiblePaths]
      cases hx : f x
      · simp [Finset.mem_image, leafPath_mem_bobCompatiblePaths l x y]
      · simp [Finset.mem_image, leafPath_mem_bobCompatiblePaths r x y]
  | .bob g l r, x, y => by
      dsimp only [leafPath, bobCompatiblePaths]
      cases hy : g y
      · simp [Finset.mem_image, leafPath_mem_bobCompatiblePaths l x y]
      · simp [Finset.mem_image, leafPath_mem_bobCompatiblePaths r x y]

/-- For every fixed `y`, `aliceCompatiblePaths π y` has size at most `2 ^ aliceCost π`. -/
theorem card_aliceCompatiblePaths_le {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (y : Y), (aliceCompatiblePaths π y).card ≤ 2 ^ aliceCost π
  | .leaf _, _ => by simp [aliceCompatiblePaths, aliceCost]
  | .alice _ l r, y => by
      dsimp only [aliceCompatiblePaths, aliceCost]
      have hl : ((aliceCompatiblePaths l y).image (false :: ·)).card ≤ 2 ^ max (aliceCost l) (aliceCost r) :=
        le_trans Finset.card_image_le (le_trans (card_aliceCompatiblePaths_le l y)
          (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      have hr : ((aliceCompatiblePaths r y).image (true :: ·)).card ≤ 2 ^ max (aliceCost l) (aliceCost r) :=
        le_trans Finset.card_image_le (le_trans (card_aliceCompatiblePaths_le r y)
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
      calc _ ≤ ((aliceCompatiblePaths l y).image (false :: ·)).card +
            ((aliceCompatiblePaths r y).image (true :: ·)).card := Finset.card_union_le _ _
        _ ≤ 2 ^ max (aliceCost l) (aliceCost r) + 2 ^ max (aliceCost l) (aliceCost r) :=
            Nat.add_le_add hl hr
        _ = 2 ^ (1 + max (aliceCost l) (aliceCost r)) := by
            rw [Nat.add_comm 1 _, Nat.pow_succ, Nat.mul_two]
  | .bob g l r, y => by
      dsimp only [aliceCompatiblePaths, aliceCost]
      by_cases hy : g y = true
      · simp only [hy, ↓reduceIte]
        exact le_trans Finset.card_image_le (le_trans (card_aliceCompatiblePaths_le r y)
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]
        exact le_trans Finset.card_image_le (le_trans (card_aliceCompatiblePaths_le l y)
          (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))

/-- For every fixed `x`, `bobCompatiblePaths π x` has size at most `2 ^ bobCost π`. -/
theorem card_bobCompatiblePaths_le {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (x : X), (bobCompatiblePaths π x).card ≤ 2 ^ bobCost π
  | .leaf _, _ => by simp [bobCompatiblePaths, bobCost]
  | .alice f l r, x => by
      dsimp only [bobCompatiblePaths, bobCost]
      by_cases hx : f x = true
      · simp only [hx, ↓reduceIte]
        exact le_trans Finset.card_image_le (le_trans (card_bobCompatiblePaths_le r x)
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
      · simp only [hx, Bool.false_eq_true, ↓reduceIte]
        exact le_trans Finset.card_image_le (le_trans (card_bobCompatiblePaths_le l x)
          (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
  | .bob _ l r, x => by
      dsimp only [bobCompatiblePaths, bobCost]
      have hl : ((bobCompatiblePaths l x).image (false :: ·)).card ≤ 2 ^ max (bobCost l) (bobCost r) :=
        le_trans Finset.card_image_le (le_trans (card_bobCompatiblePaths_le l x)
          (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      have hr : ((bobCompatiblePaths r x).image (true :: ·)).card ≤ 2 ^ max (bobCost l) (bobCost r) :=
        le_trans Finset.card_image_le (le_trans (card_bobCompatiblePaths_le r x)
          (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
      calc _ ≤ ((bobCompatiblePaths l x).image (false :: ·)).card +
            ((bobCompatiblePaths r x).image (true :: ·)).card := Finset.card_union_le _ _
        _ ≤ 2 ^ max (bobCost l) (bobCost r) + 2 ^ max (bobCost l) (bobCost r) :=
            Nat.add_le_add hl hr
        _ = 2 ^ (1 + max (bobCost l) (bobCost r)) := by
            rw [Nat.add_comm 1 _, Nat.pow_succ, Nat.mul_two]

/-- Alice marginal mass `∑_{x : aliceMatches π p x} D_A x` reaching path `p`. -/
noncomputable def leafAWeight {X Y α : Type} [Fintype X]
    (π : DetCommProtocol X Y α) (DA : X → ℝ) (p : List Bool) : ℝ :=
  ∑ x : X, if aliceMatches π p x = true then DA x else 0

/-- Bob marginal mass `∑_{y : bobMatches π p y} D_B y` reaching path `p`. -/
noncomputable def leafBWeight {X Y α : Type} [Fintype Y]
    (π : DetCommProtocol X Y α) (DB : Y → ℝ) (p : List Bool) : ℝ :=
  ∑ y : Y, if bobMatches π p y = true then DB y else 0

/-- Conditional Alice distribution on `p` (`D_A | aliceMatches π p`). -/
noncomputable def condALeaf {X Y α : Type} [Fintype X]
    (π : DetCommProtocol X Y α) (DA : X → ℝ) (p : List Bool) : X → ℝ :=
  fun x => if 0 < leafAWeight π DA p ∧ aliceMatches π p x = true then
    DA x / leafAWeight π DA p else 0

/-- Conditional Bob distribution on `p` (`D_B | bobMatches π p`). -/
noncomputable def condBLeaf {X Y α : Type} [Fintype Y]
    (π : DetCommProtocol X Y α) (DB : Y → ℝ) (p : List Bool) : Y → ℝ :=
  fun y => if 0 < leafBWeight π DB p ∧ bobMatches π p y = true then
    DB y / leafBWeight π DB p else 0

/-- Conditioning on leaf `p` with `0 < leafAWeight` yields a valid `IsDist` with
`RatioBound (condALeaf π DA p) DA (1 / leafAWeight π DA p)`. -/
theorem condALeaf_isDist_and_ratioBound {X Y α : Type} [Fintype X]
    (π : DetCommProtocol X Y α) {DA : X → ℝ} (hA : IsDist DA) {p : List Bool}
    (hp : 0 < leafAWeight π DA p) :
    IsDist (condALeaf π DA p) ∧ RatioBound (condALeaf π DA p) DA (1 / leafAWeight π DA p) := by
  refine ⟨⟨fun x => by
      unfold condALeaf
      split_ifs
      · exact div_nonneg (hA.nonneg x) hp.le
      · exact le_refl 0,
    ?_⟩, fun x => by
      unfold condALeaf
      split_ifs
      · exact div_nonneg (hA.nonneg x) hp.le
      · exact le_refl 0,
    hA.nonneg, fun x => ?_⟩
  · unfold condALeaf
    have hsum : ∑ x : X, (if 0 < leafAWeight π DA p ∧ aliceMatches π p x = true then
        DA x / leafAWeight π DA p else 0) =
        (∑ x : X, if aliceMatches π p x = true then DA x else 0) / leafAWeight π DA p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hm : aliceMatches π p x = true <;> simp [hp, hm]
    rw [hsum]
    change leafAWeight π DA p / leafAWeight π DA p = 1
    exact div_self hp.ne'
  · by_cases hm : aliceMatches π p x = true
    · unfold condALeaf
      simp only [hp, hm, and_self, ↓reduceIte]
      rw [one_div, div_eq_inv_mul]
    · have hcond : condALeaf π DA p x = 0 := by unfold condALeaf; simp [hm]
      rw [hcond]
      exact mul_nonneg (div_nonneg zero_le_one hp.le) (hA.nonneg x)

/-- Conditioning on leaf `p` with `0 < leafBWeight` yields a valid `IsDist` with
`RatioBound (condBLeaf π DB p) DB (1 / leafBWeight π DB p)`. -/
theorem condBLeaf_isDist_and_ratioBound {X Y α : Type} [Fintype Y]
    (π : DetCommProtocol X Y α) {DB : Y → ℝ} (hB : IsDist DB) {p : List Bool}
    (hp : 0 < leafBWeight π DB p) :
    IsDist (condBLeaf π DB p) ∧ RatioBound (condBLeaf π DB p) DB (1 / leafBWeight π DB p) := by
  refine ⟨⟨fun y => by
      unfold condBLeaf
      split_ifs
      · exact div_nonneg (hB.nonneg y) hp.le
      · exact le_refl 0,
    ?_⟩, fun y => by
      unfold condBLeaf
      split_ifs
      · exact div_nonneg (hB.nonneg y) hp.le
      · exact le_refl 0,
    hB.nonneg, fun y => ?_⟩
  · unfold condBLeaf
    have hsum : ∑ y : Y, (if 0 < leafBWeight π DB p ∧ bobMatches π p y = true then
        DB y / leafBWeight π DB p else 0) =
        (∑ y : Y, if bobMatches π p y = true then DB y else 0) / leafBWeight π DB p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hm : bobMatches π p y = true <;> simp [hp, hm]
    rw [hsum]
    change leafBWeight π DB p / leafBWeight π DB p = 1
    exact div_self hp.ne'
  · by_cases hm : bobMatches π p y = true
    · unfold condBLeaf
      simp only [hp, hm, and_self, ↓reduceIte]
      rw [one_div, div_eq_inv_mul]
    · have hcond : condBLeaf π DB p y = 0 := by unfold condBLeaf; simp [hm]
      rw [hcond]
      exact mul_nonneg (div_nonneg zero_le_one hp.le) (hB.nonneg y)

/-- **`[GMRSW25-E1]` Interactive Leaf Typicality (`detComm_interactive_typical_maxDiv`):**
For ANY interactive deterministic protocol `π : DetCommProtocol X Y α` run on independent
distributions `D_A × D_B`, with probability at least `3 / 4` (`1 - 2 * 2^(-3)`) over `(x, y)`
reaching path `p = leafPath π x y`, both conditioned leaf distributions `D'_A = condALeaf π D_A p`
and `D'_B = condBLeaf π D_B p` are valid distributions with constant output `leafVal π p` on their
entire support and satisfy `D_∞(D'_A ‖ D_A) ≤ π.aliceCost + 3` and `D_∞(D'_B ‖ D_B) ≤ π.bobCost + 3`. -/
theorem detComm_interactive_typical_maxDiv {X Y α : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (π : DetCommProtocol X Y α) {DA : X → ℝ} {DB : Y → ℝ}
    (hA : IsDist DA) (hB : IsDist DB) :
    let good (x : X) (y : Y) : Prop :=
      let p := leafPath π x y
      0 < leafAWeight π DA p ∧ 0 < leafBWeight π DB p ∧
      maxDiv (condALeaf π DA p) DA ≤ (aliceCost π : ℝ) + 3 ∧
      maxDiv (condBLeaf π DB p) DB ≤ (bobCost π : ℝ) + 3
    (3 : ℝ) / 4 ≤ ∑ x : X, ∑ y : Y,
      if good x y then DA x * DB y else 0 := by
  classical
  intro good
  have hexpA : ∑ y : Y, DB y * ∑ x : X,
      (if 0 < leafAWeight π DA (leafPath π x y) then
        DA x / leafAWeight π DA (leafPath π x y) else 0) ≤ (2 : ℝ) ^ (aliceCost π : ℝ) := by
    have hpt : ∀ y : Y, ∑ x : X, (if 0 < leafAWeight π DA (leafPath π x y) then
        DA x / leafAWeight π DA (leafPath π x y) else 0) ≤ (2 : ℝ) ^ aliceCost π := by
      intro y
      have hfib : (∑ x : X, if 0 < leafAWeight π DA (leafPath π x y) then
            DA x / leafAWeight π DA (leafPath π x y) else 0) =
          ∑ p ∈ aliceCompatiblePaths π y,
            ∑ x ∈ (Finset.univ : Finset X).filter (fun x => leafPath π x y = p),
              if 0 < leafAWeight π DA (leafPath π x y) then
                DA x / leafAWeight π DA (leafPath π x y) else 0 := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun x _ => leafPath_mem_aliceCompatiblePaths π x y) _
      rw [hfib]
      have hp_le1 : ∀ p ∈ aliceCompatiblePaths π y,
          ∑ x ∈ (Finset.univ : Finset X).filter (fun x => leafPath π x y = p),
            (if 0 < leafAWeight π DA (leafPath π x y) then
              DA x / leafAWeight π DA (leafPath π x y) else 0) ≤ 1 := by
        intro p _
        by_cases hwp : 0 < leafAWeight π DA p
        · have hsub : ∑ x ∈ (Finset.univ : Finset X).filter (fun x => leafPath π x y = p),
              (if 0 < leafAWeight π DA (leafPath π x y) then
                DA x / leafAWeight π DA (leafPath π x y) else 0) =
              (∑ x ∈ (Finset.univ : Finset X).filter (fun x => leafPath π x y = p), DA x) /
                leafAWeight π DA p := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx_p : leafPath π x y = p := (Finset.mem_filter.mp hx).2
            simp only [hx_p, hwp, ↓reduceIte]
          rw [hsub, div_le_one hwp]
          calc ∑ x ∈ (Finset.univ : Finset X).filter (fun x => leafPath π x y = p), DA x
              ≤ ∑ x ∈ (Finset.univ : Finset X).filter (fun x => aliceMatches π p x = true),
                  DA x := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
                  fun x _ _ => hA.nonneg x
                have hx_p : leafPath π x y = p := (Finset.mem_filter.mp hx).2
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ x, ((leafPath_eq_iff π p x y).mp hx_p).1⟩
            _ = leafAWeight π DA p := by unfold leafAWeight; rw [Finset.sum_filter]
        · have h0 : ∀ x ∈ (Finset.univ : Finset X).filter (fun x => leafPath π x y = p),
              (if 0 < leafAWeight π DA (leafPath π x y) then
                DA x / leafAWeight π DA (leafPath π x y) else 0) = 0 := fun x hx => by
            simp only [(Finset.mem_filter.mp hx).2, hwp, ↓reduceIte]
          rw [Finset.sum_eq_zero h0]
          norm_num
      calc _ ≤ ∑ _p ∈ aliceCompatiblePaths π y, (1 : ℝ) := Finset.sum_le_sum hp_le1
        _ = ((aliceCompatiblePaths π y).card : ℝ) := by simp
        _ ≤ ((2 ^ aliceCost π : Nat) : ℝ) := by exact_mod_cast card_aliceCompatiblePaths_le π y
        _ = (2 : ℝ) ^ aliceCost π := by norm_cast
    calc ∑ y : Y, DB y * ∑ x : X, (if 0 < leafAWeight π DA (leafPath π x y) then
          DA x / leafAWeight π DA (leafPath π x y) else 0)
        ≤ ∑ y : Y, DB y * (2 : ℝ) ^ aliceCost π :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpt y) (hB.nonneg y)
      _ = (∑ y : Y, DB y) * (2 : ℝ) ^ aliceCost π := (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ (aliceCost π : ℝ) := by rw [hB.sum_eq_one, one_mul, Real.rpow_natCast]
  have hexpB : ∑ x : X, DA x * ∑ y : Y,
      (if 0 < leafBWeight π DB (leafPath π x y) then
        DB y / leafBWeight π DB (leafPath π x y) else 0) ≤ (2 : ℝ) ^ (bobCost π : ℝ) := by
    have hpt : ∀ x : X, ∑ y : Y, (if 0 < leafBWeight π DB (leafPath π x y) then
        DB y / leafBWeight π DB (leafPath π x y) else 0) ≤ (2 : ℝ) ^ bobCost π := by
      intro x
      have hfib : (∑ y : Y, if 0 < leafBWeight π DB (leafPath π x y) then
            DB y / leafBWeight π DB (leafPath π x y) else 0) =
          ∑ p ∈ bobCompatiblePaths π x,
            ∑ y ∈ (Finset.univ : Finset Y).filter (fun y => leafPath π x y = p),
              if 0 < leafBWeight π DB (leafPath π x y) then
                DB y / leafBWeight π DB (leafPath π x y) else 0 := by
        symm
        exact Finset.sum_fiberwise_of_maps_to
          (fun y _ => leafPath_mem_bobCompatiblePaths π x y) _
      rw [hfib]
      have hp_le1 : ∀ p ∈ bobCompatiblePaths π x,
          ∑ y ∈ (Finset.univ : Finset Y).filter (fun y => leafPath π x y = p),
            (if 0 < leafBWeight π DB (leafPath π x y) then
              DB y / leafBWeight π DB (leafPath π x y) else 0) ≤ 1 := by
        intro p _
        by_cases hwp : 0 < leafBWeight π DB p
        · have hsub : ∑ y ∈ (Finset.univ : Finset Y).filter (fun y => leafPath π x y = p),
              (if 0 < leafBWeight π DB (leafPath π x y) then
                DB y / leafBWeight π DB (leafPath π x y) else 0) =
              (∑ y ∈ (Finset.univ : Finset Y).filter (fun y => leafPath π x y = p), DB y) /
                leafBWeight π DB p := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hy_p : leafPath π x y = p := (Finset.mem_filter.mp hy).2
            simp only [hy_p, hwp, ↓reduceIte]
          rw [hsub, div_le_one hwp]
          calc ∑ y ∈ (Finset.univ : Finset Y).filter (fun y => leafPath π x y = p), DB y
              ≤ ∑ y ∈ (Finset.univ : Finset Y).filter (fun y => bobMatches π p y = true),
                  DB y := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_)
                  fun y _ _ => hB.nonneg y
                have hy_p : leafPath π x y = p := (Finset.mem_filter.mp hy).2
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ y, ((leafPath_eq_iff π p x y).mp hy_p).2⟩
            _ = leafBWeight π DB p := by unfold leafBWeight; rw [Finset.sum_filter]
        · have h0 : ∀ y ∈ (Finset.univ : Finset Y).filter (fun y => leafPath π x y = p),
              (if 0 < leafBWeight π DB (leafPath π x y) then
                DB y / leafBWeight π DB (leafPath π x y) else 0) = 0 := fun y hy => by
            simp only [(Finset.mem_filter.mp hy).2, hwp, ↓reduceIte]
          rw [Finset.sum_eq_zero h0]
          norm_num
      calc _ ≤ ∑ _p ∈ bobCompatiblePaths π x, (1 : ℝ) := Finset.sum_le_sum hp_le1
        _ = ((bobCompatiblePaths π x).card : ℝ) := by simp
        _ ≤ ((2 ^ bobCost π : Nat) : ℝ) := by exact_mod_cast card_bobCompatiblePaths_le π x
        _ = (2 : ℝ) ^ bobCost π := by norm_cast
    calc ∑ x : X, DA x * ∑ y : Y, (if 0 < leafBWeight π DB (leafPath π x y) then
          DB y / leafBWeight π DB (leafPath π x y) else 0)
        ≤ ∑ x : X, DA x * (2 : ℝ) ^ bobCost π :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hA.nonneg x)
      _ = (∑ x : X, DA x) * (2 : ℝ) ^ bobCost π := (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ (bobCost π : ℝ) := by rw [hA.sum_eq_one, one_mul, Real.rpow_natCast]
  have hbadA : ∑ x : X, ∑ y : Y, (if ¬(0 < leafAWeight π DA (leafPath π x y) ∧
      maxDiv (condALeaf π DA (leafPath π x y)) DA ≤ (aliceCost π : ℝ) + 3)
      then DA x * DB y else 0) ≤ 1 / 8 := by
    have hthresh_pos : (0 : ℝ) < (2 : ℝ) ^ ((aliceCost π : ℝ) + 3) := by positivity
    have hpt : ∀ y : Y, ∀ x : X, (if ¬(0 < leafAWeight π DA (leafPath π x y) ∧
        maxDiv (condALeaf π DA (leafPath π x y)) DA ≤ (aliceCost π : ℝ) + 3)
        then DA x * DB y else 0) ≤
        DB y * ((if 0 < leafAWeight π DA (leafPath π x y) then
          DA x / leafAWeight π DA (leafPath π x y) else 0) /
            (2 : ℝ) ^ ((aliceCost π : ℝ) + 3)) := fun y x => by
      by_cases hDA0 : DA x = 0
      · simp [hDA0]
      · have hDA_pos : 0 < DA x := lt_of_le_of_ne (hA.nonneg x) (Ne.symm hDA0)
        have hmx : aliceMatches π (leafPath π x y) x = true :=
          ((leafPath_eq_iff π _ x y).mp rfl).1
        have hw_pos : 0 < leafAWeight π DA (leafPath π x y) := by
          unfold leafAWeight
          have hle : DA x ≤ ∑ x' : X, if aliceMatches π (leafPath π x y) x' = true
              then DA x' else 0 := by
            have := Finset.single_le_sum (f := fun x' => if aliceMatches π (leafPath π x y) x' = true
                then DA x' else 0) (fun _ _ => by split_ifs <;> [exact hA.nonneg _; exact le_refl 0])
              (Finset.mem_univ x)
            simpa [hmx] using this
          linarith
        have ⟨hcA, hrbA⟩ := condALeaf_isDist_and_ratioBound π hA hw_pos
        have hiff := maxDiv_le_iff_ratioBound hcA hA hrbA.absCont ((aliceCost π : ℝ) + 3)
        by_cases hdiv : maxDiv (condALeaf π DA (leafPath π x y)) DA ≤ (aliceCost π : ℝ) + 3
        · simp only [hw_pos, hdiv, and_self, not_true_eq_false, ↓reduceIte]
          exact mul_nonneg (hB.nonneg y)
            (div_nonneg (div_nonneg hDA_pos.le hw_pos.le) hthresh_pos.le)
        · simp only [hw_pos, hdiv, and_false, not_false_eq_true, ↓reduceIte]
          have hnot_rb : ¬RatioBound (condALeaf π DA (leafPath π x y)) DA
              ((2 : ℝ) ^ ((aliceCost π : ℝ) + 3)) := fun h => hdiv (hiff.mpr h)
          have hlt_w : (2 : ℝ) ^ ((aliceCost π : ℝ) + 3) < 1 / leafAWeight π DA (leafPath π x y) :=
            not_le.mp fun hle => hnot_rb (hrbA.mono hle)
          have hw_lt : leafAWeight π DA (leafPath π x y) * (2 : ℝ) ^ ((aliceCost π : ℝ) + 3) < 1 := by
            rw [mul_comm]
            exact (lt_div_iff₀ hw_pos).mp hlt_w
          rw [mul_div_assoc', le_div_iff₀ hthresh_pos]
          calc DA x * DB y * (2 : ℝ) ^ ((aliceCost π : ℝ) + 3)
              = DB y * (DA x * (2 : ℝ) ^ ((aliceCost π : ℝ) + 3)) := by ring
            _ = DB y * ((DA x / leafAWeight π DA (leafPath π x y)) *
                (leafAWeight π DA (leafPath π x y) * (2 : ℝ) ^ ((aliceCost π : ℝ) + 3))) := by
                  field_simp [hw_pos.ne']
            _ ≤ DB y * ((DA x / leafAWeight π DA (leafPath π x y)) * 1) := by
                refine mul_le_mul_of_nonneg_left ?_ (hB.nonneg y)
                exact mul_le_mul_of_nonneg_left hw_lt.le (div_nonneg hDA_pos.le hw_pos.le)
            _ = DB y * (DA x / leafAWeight π DA (leafPath π x y)) := by ring
    calc ∑ x : X, ∑ y : Y, (if ¬(0 < leafAWeight π DA (leafPath π x y) ∧
          maxDiv (condALeaf π DA (leafPath π x y)) DA ≤ (aliceCost π : ℝ) + 3)
          then DA x * DB y else 0)
        = ∑ y : Y, ∑ x : X, (if ¬(0 < leafAWeight π DA (leafPath π x y) ∧
            maxDiv (condALeaf π DA (leafPath π x y)) DA ≤ (aliceCost π : ℝ) + 3)
            then DA x * DB y else 0) := Finset.sum_comm
      _ ≤ ∑ y : Y, ∑ x : X, DB y * ((if 0 < leafAWeight π DA (leafPath π x y) then
            DA x / leafAWeight π DA (leafPath π x y) else 0) /
              (2 : ℝ) ^ ((aliceCost π : ℝ) + 3)) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => hpt y x
      _ = (∑ y : Y, DB y * ∑ x : X, if 0 < leafAWeight π DA (leafPath π x y) then
            DA x / leafAWeight π DA (leafPath π x y) else 0) /
            (2 : ℝ) ^ ((aliceCost π : ℝ) + 3) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (2 : ℝ) ^ (aliceCost π : ℝ) / (2 : ℝ) ^ ((aliceCost π : ℝ) + 3) :=
          div_le_div_of_nonneg_right hexpA hthresh_pos.le
      _ = 1 / 8 := by
          rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
          have hne : (2 : ℝ) ^ (aliceCost π : ℝ) ≠ 0 := by positivity
          field_simp [hne]
  have hbadB : ∑ x : X, ∑ y : Y, (if ¬(0 < leafBWeight π DB (leafPath π x y) ∧
      maxDiv (condBLeaf π DB (leafPath π x y)) DB ≤ (bobCost π : ℝ) + 3)
      then DA x * DB y else 0) ≤ 1 / 8 := by
    have hthresh_pos : (0 : ℝ) < (2 : ℝ) ^ ((bobCost π : ℝ) + 3) := by positivity
    have hpt : ∀ x : X, ∀ y : Y, (if ¬(0 < leafBWeight π DB (leafPath π x y) ∧
        maxDiv (condBLeaf π DB (leafPath π x y)) DB ≤ (bobCost π : ℝ) + 3)
        then DA x * DB y else 0) ≤
        DA x * ((if 0 < leafBWeight π DB (leafPath π x y) then
          DB y / leafBWeight π DB (leafPath π x y) else 0) /
            (2 : ℝ) ^ ((bobCost π : ℝ) + 3)) := fun x y => by
      by_cases hDB0 : DB y = 0
      · simp [hDB0]
      · have hDB_pos : 0 < DB y := lt_of_le_of_ne (hB.nonneg y) (Ne.symm hDB0)
        have hmy : bobMatches π (leafPath π x y) y = true :=
          ((leafPath_eq_iff π _ x y).mp rfl).2
        have hw_pos : 0 < leafBWeight π DB (leafPath π x y) := by
          unfold leafBWeight
          have hle : DB y ≤ ∑ y' : Y, if bobMatches π (leafPath π x y) y' = true
              then DB y' else 0 := by
            have := Finset.single_le_sum (f := fun y' => if bobMatches π (leafPath π x y) y' = true
                then DB y' else 0) (fun _ _ => by split_ifs <;> [exact hB.nonneg _; exact le_refl 0])
              (Finset.mem_univ y)
            simpa [hmy] using this
          linarith
        have ⟨hcB, hrbB⟩ := condBLeaf_isDist_and_ratioBound π hB hw_pos
        have hiff := maxDiv_le_iff_ratioBound hcB hB hrbB.absCont ((bobCost π : ℝ) + 3)
        by_cases hdiv : maxDiv (condBLeaf π DB (leafPath π x y)) DB ≤ (bobCost π : ℝ) + 3
        · simp only [hw_pos, hdiv, and_self, not_true_eq_false, ↓reduceIte]
          exact mul_nonneg (hA.nonneg x)
            (div_nonneg (div_nonneg hDB_pos.le hw_pos.le) hthresh_pos.le)
        · simp only [hw_pos, hdiv, and_false, not_false_eq_true, ↓reduceIte]
          have hnot_rb : ¬RatioBound (condBLeaf π DB (leafPath π x y)) DB
              ((2 : ℝ) ^ ((bobCost π : ℝ) + 3)) := fun h => hdiv (hiff.mpr h)
          have hlt_w : (2 : ℝ) ^ ((bobCost π : ℝ) + 3) < 1 / leafBWeight π DB (leafPath π x y) :=
            not_le.mp fun hle => hnot_rb (hrbB.mono hle)
          have hw_lt : leafBWeight π DB (leafPath π x y) * (2 : ℝ) ^ ((bobCost π : ℝ) + 3) < 1 := by
            rw [mul_comm]
            exact (lt_div_iff₀ hw_pos).mp hlt_w
          rw [mul_div_assoc', le_div_iff₀ hthresh_pos]
          calc DA x * DB y * (2 : ℝ) ^ ((bobCost π : ℝ) + 3)
              = DA x * (DB y * (2 : ℝ) ^ ((bobCost π : ℝ) + 3)) := by ring
            _ = DA x * ((DB y / leafBWeight π DB (leafPath π x y)) *
                (leafBWeight π DB (leafPath π x y) * (2 : ℝ) ^ ((bobCost π : ℝ) + 3))) := by
                  field_simp [hw_pos.ne']
            _ ≤ DA x * ((DB y / leafBWeight π DB (leafPath π x y)) * 1) := by
                refine mul_le_mul_of_nonneg_left ?_ (hA.nonneg x)
                exact mul_le_mul_of_nonneg_left hw_lt.le (div_nonneg hDB_pos.le hw_pos.le)
            _ = DA x * (DB y / leafBWeight π DB (leafPath π x y)) := by ring
    calc ∑ x : X, ∑ y : Y, (if ¬(0 < leafBWeight π DB (leafPath π x y) ∧
          maxDiv (condBLeaf π DB (leafPath π x y)) DB ≤ (bobCost π : ℝ) + 3)
          then DA x * DB y else 0)
        ≤ ∑ x : X, ∑ y : Y, DA x * ((if 0 < leafBWeight π DB (leafPath π x y) then
            DB y / leafBWeight π DB (leafPath π x y) else 0) /
              (2 : ℝ) ^ ((bobCost π : ℝ) + 3)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
      _ = (∑ x : X, DA x * ∑ y : Y, if 0 < leafBWeight π DB (leafPath π x y) then
            DB y / leafBWeight π DB (leafPath π x y) else 0) /
            (2 : ℝ) ^ ((bobCost π : ℝ) + 3) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ (2 : ℝ) ^ (bobCost π : ℝ) / (2 : ℝ) ^ ((bobCost π : ℝ) + 3) :=
          div_le_div_of_nonneg_right hexpB hthresh_pos.le
      _ = 1 / 8 := by
          rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
          have hne : (2 : ℝ) ^ (bobCost π : ℝ) ≠ 0 := by positivity
          field_simp [hne]
  have htot : ∑ x : X, ∑ y : Y, DA x * DB y = 1 := by
    simp_rw [← Finset.mul_sum, hB.sum_eq_one, mul_one]
    exact hA.sum_eq_one
  have hunion : ∑ x : X, ∑ y : Y, (if ¬good x y then DA x * DB y else 0) ≤
      (∑ x : X, ∑ y : Y, if ¬(0 < leafAWeight π DA (leafPath π x y) ∧
          maxDiv (condALeaf π DA (leafPath π x y)) DA ≤ (aliceCost π : ℝ) + 3)
        then DA x * DB y else 0) +
      (∑ x : X, ∑ y : Y, if ¬(0 < leafBWeight π DB (leafPath π x y) ∧
          maxDiv (condBLeaf π DB (leafPath π x y)) DB ≤ (bobCost π : ℝ) + 3)
        then DA x * DB y else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    dsimp only [good]
    have hnn : 0 ≤ DA x * DB y := mul_nonneg (hA.nonneg x) (hB.nonneg y)
    by_cases hA1 : 0 < leafAWeight π DA (leafPath π x y) <;>
      by_cases hA2 : maxDiv (condALeaf π DA (leafPath π x y)) DA ≤ (aliceCost π : ℝ) + 3 <;>
      by_cases hB1 : 0 < leafBWeight π DB (leafPath π x y) <;>
      by_cases hB2 : maxDiv (condBLeaf π DB (leafPath π x y)) DB ≤ (bobCost π : ℝ) + 3 <;>
      simp only [hA1, hA2, hB1, hB2, and_self, and_true, and_false,
        not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero, zero_add] <;>
      linarith
  have hsplit : ∑ x : X, ∑ y : Y, DA x * DB y =
      (∑ x : X, ∑ y : Y, if good x y then DA x * DB y else 0) +
      (∑ x : X, ∑ y : Y, if ¬good x y then DA x * DB y else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hg : good x y <;> simp [hg]
  linarith

end LeafTypicality

/-! ## Section 3: Finite Abel Summation Discrepancy Bound (`Lemma 5.11`, `[GMRSW25-E5]`) -/

section AbelSummationLemma511

open Classical

private theorem card_pos_image_sub_lt {X : Type} [Fintype X]
    (r : X → ℝ) {w : ℝ} (hw : 0 < w)
    (hw_mem : w ∈ (Finset.univ.filter fun x => 0 < r x).image r)
    (hw_min : ∀ y ∈ (Finset.univ.filter fun x => 0 < r x).image r, w ≤ y) :
    let r' := fun x => if w ≤ r x then r x - w else r x
    ((Finset.univ.filter fun x => 0 < r' x).image r').card <
      ((Finset.univ.filter fun x => 0 < r x).image r).card := by
  intro r'
  let K := (Finset.univ.filter fun x => 0 < r x).image r
  let K' := (Finset.univ.filter fun x => 0 < r' x).image r'
  have hsub : K' ⊆ (K.erase w).image (· - w) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hx' : 0 < r' x := (Finset.mem_filter.mp hx).2
    have hx_pos : 0 < r x := by
      dsimp only [r'] at hx'
      split_ifs at hx' with h
      · exact lt_trans hw (sub_pos.mp hx')
      · exact hx'
    have hrx_mem : r x ∈ K := Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_pos⟩, rfl⟩
    have hrx_ge : w ≤ r x := hw_min (r x) hrx_mem
    have hrx_ne : r x ≠ w := by
      intro heq
      have h0 : r' x = 0 := by
        dsimp only [r']
        simp [heq]
      rw [h0] at hx'
      exact lt_irrefl (0 : ℝ) hx'
    refine Finset.mem_image.mpr ⟨r x, Finset.mem_erase.mpr ⟨hrx_ne, hrx_mem⟩, ?_⟩
    dsimp only [r']
    simp only [hrx_ge, ↓reduceIte]
  calc K'.card ≤ ((K.erase w).image (· - w)).card := Finset.card_le_card hsub
    _ ≤ (K.erase w).card := Finset.card_image_le
    _ < K.card := Finset.card_erase_lt_of_mem hw_mem

/-- **Finite Abel Summation Layer Decomposition (`finite_abel_decomp`, `[GMRSW25-E5]`):**
Any function `r : X → ℝ` bounded in `[0, M]` can be decomposed as a finite nonnegative linear
combination `∑ (w, A) ∈ ds, w · 1_A` of indicator functions of finite subsets `A ⊆ X`, with
`0 < w` and total weight `∑ w ≤ M` (`0` `MeasureTheory`). -/
theorem finite_abel_decomp_aux {X : Type} [Fintype X] :
    ∀ (n : Nat) (r : X → ℝ) (M : ℝ),
      (∀ x, 0 ≤ r x) → (∀ x, r x ≤ M) → 0 ≤ M →
      ((Finset.univ.filter fun x => 0 < r x).image r).card = n →
      ∃ ds : List (ℝ × Finset X),
        (∀ p ∈ ds, 0 < p.1) ∧
        (ds.map Prod.fst).sum ≤ M ∧
        ∀ x, r x = (ds.map fun p => if x ∈ p.2 then p.1 else 0).sum
  | 0, r, M, hr0, _, hM0, hcard => by
      refine ⟨[], fun _ h => False.elim (List.not_mem_nil h), by simpa using hM0, fun x => ?_⟩
      simp only [List.map_nil, List.sum_nil]
      have hK : (Finset.univ.filter fun y => 0 < r y).image r = ∅ :=
        Finset.card_eq_zero.mp hcard
      by_contra hne
      have hpos : 0 < r x := lt_of_le_of_ne (hr0 x) (Ne.symm hne)
      have hm : r x ∈ (Finset.univ.filter fun y => 0 < r y).image r :=
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos⟩, rfl⟩
      rw [hK] at hm
      exact Finset.notMem_empty _ hm
  | n + 1, r, M, hr0, hrM, _, hcard => by
      let K := (Finset.univ.filter fun x => 0 < r x).image r
      have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos n)
      let w := K.min' hKne
      have hw_mem : w ∈ K := Finset.min'_mem K hKne
      have hw_min : ∀ y ∈ K, w ≤ y := fun y hy => Finset.min'_le K y hy
      obtain ⟨x0, hx0, hx0_eq⟩ := Finset.mem_image.mp hw_mem
      have hw_pos : 0 < w := by rw [← hx0_eq]; exact (Finset.mem_filter.mp hx0).2
      have hw_leM : w ≤ M := by rw [← hx0_eq]; exact hrM x0
      let A : Finset X := Finset.univ.filter fun x => w ≤ r x
      let r' : X → ℝ := fun x => if w ≤ r x then r x - w else r x
      have hr'0 : ∀ x, 0 ≤ r' x := fun x => by
        dsimp only [r']
        split_ifs with h
        · linarith
        · exact hr0 x
      have hr'M : ∀ x, r' x ≤ M - w := fun x => by
        dsimp only [r']
        split_ifs with h
        · linarith [hrM x]
        · by_contra hgt
          push Not at hgt
          have hrx_pos : 0 < r x := by linarith
          have hmem : r x ∈ K := Finset.mem_image.mpr
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hrx_pos⟩, rfl⟩
          exact h (hw_min (r x) hmem)
      have hcard_lt := card_pos_image_sub_lt r hw_pos hw_mem hw_min
      let m := ((Finset.univ.filter fun x => 0 < r' x).image r').card
      have hm_le : m ≤ n := by
        have h1 : m < ((Finset.univ.filter fun x => 0 < r x).image r).card := hcard_lt
        rw [hcard] at h1
        exact Nat.lt_succ_iff.mp h1
      obtain ⟨ds', hds_pos, hds_sum, hds_eq⟩ :=
        finite_abel_decomp_aux m r' (M - w) hr'0 hr'M (sub_nonneg.mpr hw_leM) rfl
      refine ⟨(w, A) :: ds', fun p hp => ?_, ?_, fun x => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · exact hw_pos
        · exact hds_pos p hp'
      · simp only [List.map_cons, List.sum_cons]
        linarith
      · simp only [List.map_cons, List.sum_cons]
        rw [← hds_eq x]
        dsimp only [r', A]
        by_cases hw_le : w ≤ r x
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw_le, ↓reduceIte]; ring
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw_le, ↓reduceIte]; ring
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le hm_le

/-- Wrapper calling `finite_abel_decomp_aux` without tracking cardinality `n`. -/
theorem finite_abel_decomp {X : Type} [Fintype X] (r : X → ℝ) {M : ℝ}
    (hr0 : ∀ x, 0 ≤ r x) (hrM : ∀ x, r x ≤ M) (hM0 : 0 ≤ M) :
    ∃ ds : List (ℝ × Finset X),
      (∀ p ∈ ds, 0 < p.1) ∧
      (ds.map Prod.fst).sum ≤ M ∧
      ∀ x, r x = (ds.map fun p => if x ∈ p.2 then p.1 else 0).sum :=
  finite_abel_decomp_aux _ r M hr0 hrM hM0 rfl

private theorem sum_list_map_ite_mul {X Y : Type} [Fintype X] [Fintype Y]
    (dsX : List (ℝ × Finset X)) (dsY : List (ℝ × Finset Y))
    (ΘX : X → ℝ) (ΘY : Y → ℝ) (f : X → Y → ℝ) :
    (∑ x : X, ∑ y : Y,
      ((dsX.map fun p => if x ∈ p.2 then p.1 else 0).sum *
        (dsY.map fun q => if y ∈ q.2 then q.1 else 0).sum) * ΘX x * ΘY y * f x y) =
      (dsX.map fun p => (dsY.map fun q =>
        (p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum).sum := by
  induction dsX with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhead : (∑ x : X, ∑ y : Y,
          ((if x ∈ p.2 then p.1 else 0) * (dsY.map fun q => if y ∈ q.2 then q.1 else 0).sum) *
            ΘX x * ΘY y * f x y) =
          (dsY.map fun q => (p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum := by
        clear ih
        induction dsY with
        | nil => simp
        | cons q qs ihY =>
            simp only [List.map_cons, List.sum_cons]
            have hterm : (∑ x : X, ∑ y : Y,
                ((if x ∈ p.2 then p.1 else 0) * (if y ∈ q.2 then q.1 else 0)) *
                  ΘX x * ΘY y * f x y) =
                (p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y := by
              rw [← Finset.sum_subset (Finset.subset_univ p.2) (fun x _ hx =>
                Finset.sum_eq_zero fun y _ => by simp [hx])]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [← Finset.sum_subset (Finset.subset_univ q.2) (fun y _ hy => by simp [hy])]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y hy => ?_
              simp only [hx, hy, ↓reduceIte]
              ring
            have hadd : (∑ x : X, ∑ y : Y,
                ((if x ∈ p.2 then p.1 else 0) * ((if y ∈ q.2 then q.1 else 0) +
                  (qs.map fun r => if y ∈ r.2 then r.1 else 0).sum)) * ΘX x * ΘY y * f x y) =
                (∑ x : X, ∑ y : Y, ((if x ∈ p.2 then p.1 else 0) *
                  (if y ∈ q.2 then q.1 else 0)) * ΘX x * ΘY y * f x y) +
                (∑ x : X, ∑ y : Y, ((if x ∈ p.2 then p.1 else 0) *
                  (qs.map fun r => if y ∈ r.2 then r.1 else 0).sum) * ΘX x * ΘY y * f x y) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun y _ => by ring
            rw [hadd, hterm, ihY]
      have hsplit : (∑ x : X, ∑ y : Y,
          (((if x ∈ p.2 then p.1 else 0) +
            (ps.map fun r => if x ∈ r.2 then r.1 else 0).sum) *
            (dsY.map fun q => if y ∈ q.2 then q.1 else 0).sum) * ΘX x * ΘY y * f x y) =
          (∑ x : X, ∑ y : Y, ((if x ∈ p.2 then p.1 else 0) *
            (dsY.map fun q => if y ∈ q.2 then q.1 else 0).sum) * ΘX x * ΘY y * f x y) +
          (∑ x : X, ∑ y : Y, ((ps.map fun r => if x ∈ r.2 then r.1 else 0).sum *
            (dsY.map fun q => if y ∈ q.2 then q.1 else 0).sum) * ΘX x * ΘY y * f x y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hsplit, hhead, ih]

/-- **`[GMRSW25-E5]` `Lemma 5.11` (`lem5_11_discrepancy_of_maxDiv`):**
For any finite distributions `P_X, Q_Y` satisfying `RatioBound P_X Θ_X M_X` and
`RatioBound Q_Y Θ_Y M_Y` (`0 ≤ M_X, M_Y`), `|𝔼_{P_X × Q_Y}[f]| ≤ M_X * M_Y * Disc_Θ(f)`.
Proven by finite Abel level-set summation (`finite_abel_decomp`, `0` `MeasureTheory`). -/
theorem lem5_11_ratioBound_discrepancy {X Y : Type} [Fintype X] [Fintype Y]
    {PX ΘX : X → ℝ} {QY ΘY : Y → ℝ} {MX MY : ℝ}
    (hX : RatioBound PX ΘX MX) (hY : RatioBound QY ΘY MY) (hMX : 0 ≤ MX) (hMY : 0 ≤ MY)
    (f : X → Y → ℝ) :
    |∑ x : X, ∑ y : Y, PX x * QY y * f x y| ≤ MX * MY * rectDisc ΘX ΘY f := by
  let rX : X → ℝ := fun x => if ΘX x = 0 then 0 else PX x / ΘX x
  let rY : Y → ℝ := fun y => if ΘY y = 0 then 0 else QY y / ΘY y
  have hrX0 : ∀ x, 0 ≤ rX x := fun x => by
    dsimp only [rX]
    split_ifs
    · exact le_refl 0
    · exact div_nonneg (hX.1 x) (hX.2.1 x)
  have hrXM : ∀ x, rX x ≤ MX := fun x => by
    dsimp only [rX]
    split_ifs with h0
    · exact hMX
    · exact (div_le_iff₀ (lt_of_le_of_ne (hX.2.1 x) (Ne.symm h0))).mpr (hX.2.2 x)
  have hrY0 : ∀ y, 0 ≤ rY y := fun y => by
    dsimp only [rY]
    split_ifs
    · exact le_refl 0
    · exact div_nonneg (hY.1 y) (hY.2.1 y)
  have hrYM : ∀ y, rY y ≤ MY := fun y => by
    dsimp only [rY]
    split_ifs with h0
    · exact hMY
    · exact (div_le_iff₀ (lt_of_le_of_ne (hY.2.1 y) (Ne.symm h0))).mpr (hY.2.2 y)
  obtain ⟨dsX, hdsX_pos, hdsX_sum, hdsX_eq⟩ := finite_abel_decomp rX hrX0 hrXM hMX
  obtain ⟨dsY, hdsY_pos, hdsY_sum, hdsY_eq⟩ := finite_abel_decomp rY hrY0 hrYM hMY
  have hsum_eq : (∑ x : X, ∑ y : Y, PX x * QY y * f x y) =
      (dsX.map fun p => (dsY.map fun q =>
        (p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum).sum := by
    rw [← sum_list_map_ite_mul dsX dsY ΘX ΘY f]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← hdsX_eq x, ← hdsY_eq y]
    have hx_eq : rX x * ΘX x = PX x := by
      dsimp only [rX]
      split_ifs with h0
      · rw [zero_mul, hX.absCont x h0]
      · exact div_mul_cancel₀ _ h0
    have hy_eq : rY y * ΘY y = QY y := by
      dsimp only [rY]
      split_ifs with h0
      · rw [zero_mul, hY.absCont y h0]
      · exact div_mul_cancel₀ _ h0
    calc PX x * QY y * f x y = (rX x * ΘX x) * (rY y * ΘY y) * f x y := by rw [hx_eq, hy_eq]
      _ = (rX x * rY y) * ΘX x * ΘY y * f x y := by ring
  rw [hsum_eq]
  have hdisc_nn : 0 ≤ rectDisc ΘX ΘY f := rectDisc_nonneg ΘX ΘY f
  have hlist_bd : ∀ (lX : List (ℝ × Finset X)),
      (∀ p ∈ lX, 0 < p.1) →
      |(lX.map fun p => (dsY.map fun q =>
        (p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum).sum| ≤
        (lX.map Prod.fst).sum * ((dsY.map Prod.fst).sum * rectDisc ΘX ΘY f) := by
    intro lX hlX
    induction lX with
    | nil => simp
    | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        have hp_pos := hlX p (List.mem_cons_self)
        have hY_bd : ∀ (lY : List (ℝ × Finset Y)),
            (∀ q ∈ lY, 0 < q.1) →
            |(lY.map fun q => (p.1 * q.1) *
                ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum| ≤
              p.1 * ((lY.map Prod.fst).sum * rectDisc ΘX ΘY f) := by
          intro lY hlY
          induction lY with
          | nil => simp only [List.map_nil, List.sum_nil, abs_zero, zero_mul, mul_zero, le_refl]
          | cons q qs ihY =>
              simp only [List.map_cons, List.sum_cons]
              have hq_pos := hlY q (List.mem_cons_self)
              have hterm : |(p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y| ≤
                  (p.1 * q.1) * rectDisc ΘX ΘY f := by
                rw [abs_mul, abs_of_pos (mul_pos hp_pos hq_pos)]
                exact mul_le_mul_of_nonneg_left (abs_sum_rect_le_rectDisc ΘX ΘY f p.2 q.2)
                  (mul_pos hp_pos hq_pos).le
              have ihY' := ihY fun q' hq' => hlY q' (List.mem_cons_of_mem q hq')
              calc |((p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y) +
                    (qs.map fun q' => (p.1 * q'.1) *
                      ∑ x ∈ p.2, ∑ y ∈ q'.2, ΘX x * ΘY y * f x y).sum|
                  ≤ |(p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y| +
                    |(qs.map fun q' => (p.1 * q'.1) *
                      ∑ x ∈ p.2, ∑ y ∈ q'.2, ΘX x * ΘY y * f x y).sum| := abs_add_le _ _
                _ ≤ (p.1 * q.1) * rectDisc ΘX ΘY f +
                      p.1 * ((qs.map Prod.fst).sum * rectDisc ΘX ΘY f) := add_le_add hterm ihY'
                _ = p.1 * ((q.1 + (qs.map Prod.fst).sum) * rectDisc ΘX ΘY f) := by ring
        have hhead := hY_bd dsY hdsY_pos
        have ih' := ih fun p' hp' => hlX p' (List.mem_cons_of_mem p hp')
        calc |((dsY.map fun q => (p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum) +
              (ps.map fun p' => (dsY.map fun q =>
                (p'.1 * q.1) * ∑ x ∈ p'.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum).sum|
            ≤ |(dsY.map fun q => (p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum| +
              |(ps.map fun p' => (dsY.map fun q =>
                (p'.1 * q.1) * ∑ x ∈ p'.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum).sum| :=
              abs_add_le _ _
          _ ≤ p.1 * ((dsY.map Prod.fst).sum * rectDisc ΘX ΘY f) +
                (ps.map Prod.fst).sum * ((dsY.map Prod.fst).sum * rectDisc ΘX ΘY f) :=
              add_le_add hhead ih'
          _ = (p.1 + (ps.map Prod.fst).sum) * ((dsY.map Prod.fst).sum * rectDisc ΘX ΘY f) := by ring
  have hdsY_nn : 0 ≤ (dsY.map Prod.fst).sum :=
    List.sum_nonneg fun w hw => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
      exact (hdsY_pos p hp).le
  calc |(dsX.map fun p => (dsY.map fun q =>
        (p.1 * q.1) * ∑ x ∈ p.2, ∑ y ∈ q.2, ΘX x * ΘY y * f x y).sum).sum|
      ≤ (dsX.map Prod.fst).sum * ((dsY.map Prod.fst).sum * rectDisc ΘX ΘY f) :=
        hlist_bd dsX hdsX_pos
    _ ≤ MX * (MY * rectDisc ΘX ΘY f) := by
        exact mul_le_mul hdsX_sum (mul_le_mul_of_nonneg_right hdsY_sum hdisc_nn)
          (mul_nonneg hdsY_nn hdisc_nn) hMX
    _ = MX * MY * rectDisc ΘX ΘY f := by ring

/-- **`Lemma 5.11` (`lem5_11_discrepancy_of_maxDiv`):**
For finite distributions `P_X, Q_Y` with `D_∞(P_X ‖ Θ_X) ≤ C_X` and `D_∞(Q_Y ‖ Θ_Y) ≤ C_Y`,
`|𝔼_{P_X × Q_Y}[f]| ≤ 2^(C_X + C_Y) * Disc_Θ(f)`. -/
theorem lem5_11_discrepancy_of_maxDiv {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {PX ΘX : X → ℝ} {QY ΘY : Y → ℝ}
    (hPX : IsDist PX) (hΘX : IsDist ΘX) (hacX : AbsCont PX ΘX)
    (hQY : IsDist QY) (hΘY : IsDist ΘY) (hacY : AbsCont QY ΘY)
    {CX CY : ℝ} (hCX : maxDiv PX ΘX ≤ CX) (hCY : maxDiv QY ΘY ≤ CY) (f : X → Y → ℝ) :
    |∑ x : X, ∑ y : Y, PX x * QY y * f x y| ≤ (2 : ℝ) ^ (CX + CY) * rectDisc ΘX ΘY f := by
  have hrbX := (maxDiv_le_iff_ratioBound hPX hΘX hacX CX).mp hCX
  have hrbY := (maxDiv_le_iff_ratioBound hQY hΘY hacY CY).mp hCY
  have hbd := lem5_11_ratioBound_discrepancy hrbX hrbY (by positivity) (by positivity) f
  rwa [← Real.rpow_add (by norm_num)] at hbd

end AbelSummationLemma511

/-! ## Section 4: Conjunctive Blockwise-Dense Decomposition (`Def 5.12`, `Lem 5.13`, `[E4]`) -/

section CBDDecomposition

open Classical

/-- Event mass `D(E) = ∑_{x ∈ E} D(x)` on a finite space. -/
noncomputable def distMass {α : Type} [Fintype α] (D : α → ℝ) (E : Finset α) : ℝ :=
  ∑ x ∈ E, D x

/-- Conditioned distribution `D | E` on `α` (`0` outside `E` or when `distMass D E ≤ 0`). -/
noncomputable def condDistOn {α : Type} [Fintype α] (D : α → ℝ) (E : Finset α) : α → ℝ :=
  fun x => if x ∈ E ∧ 0 < distMass D E then D x / distMass D E else 0

private theorem ite_eq_then {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : P) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private theorem ite_eq_else {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : ¬P) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

private theorem condDistOn_of_mem {α : Type} [Fintype α] (D : α → ℝ) (E : Finset α) {x : α}
    (hx : x ∈ E) (hE : 0 < distMass D E) : condDistOn D E x = D x / distMass D E := by
  unfold condDistOn
  exact ite_eq_then _ _ ⟨hx, hE⟩

private theorem condDistOn_of_notMem {α : Type} [Fintype α] (D : α → ℝ) (E : Finset α) {x : α}
    (hx : x ∉ E) : condDistOn D E x = 0 := by
  unfold condDistOn
  exact ite_eq_else _ _ (fun h => hx h.1)

/-- If `IsDist D` and `0 < distMass D E`, then `condDistOn D E` is a valid `IsDist` with
`RatioBound (condDistOn D E) D (1 / distMass D E)`. -/
theorem condDistOn_isDist_and_ratioBound {α : Type} [Fintype α]
    {D : α → ℝ} (hD : IsDist D) {E : Finset α} (hE : 0 < distMass D E) :
    IsDist (condDistOn D E) ∧ RatioBound (condDistOn D E) D (1 / distMass D E) := by
  refine ⟨⟨fun x => by
      unfold condDistOn
      split_ifs
      · exact div_nonneg (hD.nonneg x) hE.le
      · exact le_refl 0,
    ?_⟩, fun x => by
      unfold condDistOn
      split_ifs
      · exact div_nonneg (hD.nonneg x) hE.le
      · exact le_refl 0,
    hD.nonneg, fun x => ?_⟩
  · unfold condDistOn
    rw [← Finset.sum_subset (Finset.subset_univ E) (fun x _ hx => by simp [hx])]
    have hnum : (∑ x ∈ E, if x ∈ E ∧ 0 < distMass D E then D x / distMass D E else 0) =
        ∑ x ∈ E, D x / distMass D E :=
      Finset.sum_congr rfl fun x hx => by simp [hx, hE]
    rw [hnum, ← Finset.sum_div]
    change distMass D E / distMass D E = 1
    exact div_self hE.ne'
  · unfold condDistOn
    split_ifs
    · rw [one_div, div_eq_inv_mul]
    · exact mul_nonneg (div_nonneg zero_le_one hE.le) (hD.nonneg x)

/-- Marginal distribution of `D` on coordinate subset `S : Finset (Fin t)` over `(S → Q)`. -/
noncomputable def coordMarginal {Q : Type} [Fintype Q] {t : Nat}
    (D : (Fin t → Q) → ℝ) (S : Finset (Fin t)) (α : S → Q) : ℝ :=
  ∑ x : Fin t → Q, if (∀ j : S, x j.1 = α j) then D x else 0

/-- Restriction of the product distribution `Θ^t` to coordinates `S : Finset (Fin t)`. -/
noncomputable def prodSubDist {Q : Type} {t : Nat}
    (Θ : Q → ℝ) (S : Finset (Fin t)) (α : S → Q) : ℝ :=
  ∏ j : S, Θ (α j)

/-- Marginal of any `IsDist D` on `Fin t → Q` onto `S` is a valid distribution on `S → Q`. -/
theorem isDist_coordMarginal {Q : Type} [Fintype Q] {t : Nat}
    {D : (Fin t → Q) → ℝ} (hD : IsDist D) (S : Finset (Fin t)) :
    IsDist (coordMarginal D S) := by
  refine ⟨fun α => Finset.sum_nonneg fun x _ => by
      split_ifs <;> [exact hD.nonneg x; exact le_refl 0],
    ?_⟩
  have hpt : ∀ x : Fin t → Q,
      (∑ α : S → Q, if ∀ j : S, x j.1 = α j then D x else 0) = D x := by
    intro x
    let αx : S → Q := fun j => x j.1
    have huniq : (Finset.univ : Finset (S → Q)).filter (fun α => ∀ j : S, x j.1 = α j) =
        {αx} := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext fun j => (h j).symm, fun h j => h ▸ rfl⟩
    rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
  unfold coordMarginal
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun x _ => hpt x).trans hD.sum_eq_one

/-- `prodSubDist Θ S` is a valid distribution on `S → Q` when `IsDist Θ`. -/
theorem isDist_prodSubDist {Q : Type} [Fintype Q] {t : Nat}
    {Θ : Q → ℝ} (hΘ : IsDist Θ) (S : Finset (Fin t)) :
    IsDist (prodSubDist Θ S) := by
  classical
  refine ⟨fun α => Finset.prod_nonneg fun j _ => hΘ.nonneg (α j), ?_⟩
  unfold prodSubDist
  rw [← Fintype.prod_sum (fun (_ : S) (q : Q) => Θ q)]
  simp [hΘ.sum_eq_one]

/-- Exact marginal factorization: `coordMarginal (prodDist Θ t) S = prodSubDist Θ S`. -/
theorem coordMarginal_prodDist {Q : Type} [Fintype Q] {t : Nat}
    {Θ : Q → ℝ} (hΘ : IsDist Θ) (S : Finset (Fin t)) (α : S → Q) :
    coordMarginal (prodDist Θ t) S α = prodSubDist Θ S α := by
  let s : Fin t → Finset Q := fun i => if h : i ∈ S then {α ⟨i, h⟩} else Finset.univ
  have hpi : (∏ i : Fin t, ∑ q ∈ s i, Θ q) =
      ∑ x : ((i : Fin t) → s i), ∏ i : Fin t, Θ (x i).1 := by
    have hcoe : (∏ i : Fin t, ∑ q ∈ s i, Θ q) = ∏ i : Fin t, ∑ q : s i, Θ q.1 :=
      Finset.prod_congr rfl fun i _ => (Finset.sum_coe_sort (s i) Θ).symm
    rw [hcoe, Fintype.prod_sum (fun i (q : s i) => Θ q.1)]
  have hlhs : (∏ i : Fin t, ∑ q ∈ s i, Θ q) = prodSubDist Θ S α := by
    have hsplit : (∏ i : Fin t, ∑ q ∈ s i, Θ q) =
        ∏ i : Fin t, if h : i ∈ S then Θ (α ⟨i, h⟩) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [s]
      split_ifs with h
      · simp
      · exact hΘ.sum_eq_one
    rw [hsplit]
    calc (∏ i : Fin t, if h : i ∈ S then Θ (α ⟨i, h⟩) else 1)
        = (∏ i ∈ Finset.univ.filter (· ∈ S), if h : i ∈ S then Θ (α ⟨i, h⟩) else 1) *
          (∏ i ∈ Finset.univ.filter (· ∉ S), if h : i ∈ S then Θ (α ⟨i, h⟩) else 1) := by
            rw [Finset.prod_filter_mul_prod_filter_not]
      _ = (∏ i ∈ S, if h : i ∈ S then Θ (α ⟨i, h⟩) else 1) * 1 := by
            congr 1
            · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            · refine Finset.prod_eq_one fun i hi => ?_
              have hi' : i ∉ S := (Finset.mem_filter.mp hi).2
              simp [hi']
      _ = ∏ i ∈ S.attach, Θ (α i) := by
            rw [mul_one, ← Finset.prod_attach S fun i => if h : i ∈ S then Θ (α ⟨i, h⟩) else 1]
            refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [hi]
      _ = prodSubDist Θ S α := by
            unfold prodSubDist
            rw [show S.attach = Finset.univ from by ext j; simp]
  have hrhs : (∑ x : ((i : Fin t) → s i), ∏ i : Fin t, Θ (x i).1) =
      coordMarginal (prodDist Θ t) S α := by
    unfold coordMarginal prodDist
    have hrhs_filt :
        (∑ x : Fin t → Q, if ∀ j : S, x j.1 = α j then ∏ i : Fin t, Θ (x i) else 0) =
          ∑ x ∈ (Finset.univ : Finset (Fin t → Q)).filter (fun x => ∀ j : S, x j.1 = α j),
            ∏ i : Fin t, Θ (x i) := by
      rw [Finset.sum_filter]
    rw [hrhs_filt]
    refine Finset.sum_bij (fun x _ i => (x i).1) (fun x _ => ?_) (fun x₁ x₂ _ _ heq => ?_)
      (fun y hy => ?_) (fun _ _ => rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j
      have hx := (x j.1).2
      dsimp only [s] at hx
      simp only [j.2, ↓reduceDIte, Finset.mem_singleton] at hx
      exact hx
    · funext i
      exact Subtype.ext (congrFun heq i)
    · have hy_cond : ∀ j : S, y j.1 = α j := (Finset.mem_filter.mp hy).2
      refine ⟨fun i => ⟨y i, by
        dsimp only [s]
        split_ifs with hi
        · exact Finset.mem_singleton.mpr (hy_cond ⟨i, hi⟩)
        · exact Finset.mem_univ _⟩, Finset.mem_univ _, rfl⟩
  rw [← hlhs, hpi, hrhs]

/-- Fact `(F1)` Marginal monotonicity: `RatioBound D (prodDist Θ t) M` transfers to every
coordinate marginal `coordMarginal D S` against `prodSubDist Θ S`. -/
theorem ratioBound_coordMarginal {Q : Type} [Fintype Q] {t : Nat}
    {D : (Fin t → Q) → ℝ} {Θ : Q → ℝ} {M : ℝ}
    (hΘ : IsDist Θ) (hRB : RatioBound D (prodDist Θ t) M) (_hM : 0 ≤ M)
    (S : Finset (Fin t)) :
    RatioBound (coordMarginal D S) (prodSubDist Θ S) M := by
  refine ⟨fun α => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hRB.1 x; exact le_refl 0],
    (isDist_prodSubDist hΘ S).nonneg, fun α => ?_⟩
  have h1 : coordMarginal D S α ≤ ∑ x : Fin t → Q,
      if (∀ j : S, x j.1 = α j) then M * prodDist Θ t x else 0 := by
    unfold coordMarginal
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact hRB.2.2 x
    · exact le_refl 0
  have h2 : (∑ x : Fin t → Q, if (∀ j : S, x j.1 = α j) then M * prodDist Θ t x else 0) =
      M * coordMarginal (prodDist Θ t) S α := by
    unfold coordMarginal
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · exact (mul_zero M).symm
  rw [h2, coordMarginal_prodDist hΘ S α] at h1
  exact h1

/-- Concatenating disjoint coordinate assignments `α : I → Q` and `β : U → Q` on `I ∪ U`. -/
noncomputable def unionAssign {Q : Type} {t : Nat}
    {I U : Finset (Fin t)} (α : I → Q) (β : U → Q) : ↥(I ∪ U) → Q :=
  fun j => if h : j.1 ∈ I then α ⟨j.1, h⟩ else
    β ⟨j.1, (Finset.mem_union.mp j.2).resolve_left h⟩

/-- Factorization `prodSubDist Θ (I ∪ U) (unionAssign α β) = prodSubDist Θ I α * prodSubDist Θ U β`
for disjoint coordinate sets `I` and `U`. -/
theorem prodSubDist_union {Q : Type} {t : Nat} (Θ : Q → ℝ)
    {I U : Finset (Fin t)} (hdisj : Disjoint I U) (α : I → Q) (β : U → Q) :
    prodSubDist Θ (I ∪ U) (unionAssign α β) = prodSubDist Θ I α * prodSubDist Θ U β := by
  unfold prodSubDist
  let g : Fin t → ℝ := fun i =>
    if hI : i ∈ I then Θ (α ⟨i, hI⟩) else if hU : i ∈ U then Θ (β ⟨i, hU⟩) else 1
  have hIU : (∏ j : ↥(I ∪ U), Θ (unionAssign α β j)) = ∏ i ∈ I ∪ U, g i := by
    rw [← Finset.prod_attach (I ∪ U) g]
    refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
    dsimp only [unionAssign, g]
    by_cases hI : i ∈ I
    · simp [hI]
    · have hU : i ∈ U := (Finset.mem_union.mp hi).resolve_left hI
      simp [hI, hU]
  have hI_eq : (∏ j : I, Θ (α j)) = ∏ i ∈ I, g i := by
    rw [← Finset.prod_attach I g]
    exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [g, hi]
  have hU_eq : (∏ j : U, Θ (β j)) = ∏ i ∈ U, g i := by
    rw [← Finset.prod_attach U g]
    refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
    have hnotI : i ∉ I := Finset.disjoint_right.mp hdisj hi
    simp [g, hi, hnotI]
  rw [hIU, Finset.prod_union hdisj, ← hI_eq, ← hU_eq]

/-- Fact `(F2)` Conditioning inequality: for `I` disjoint from `U` and `0 < coordMarginal mu I α`,
the unfixed `U`-marginal of `mu | (X_I = α)` matches `coordMarginal mu (I ∪ U)` divided by
`coordMarginal mu I α`. -/
theorem condDistOn_coordMarginal_union {Q : Type} [Fintype Q] {t : Nat}
    {mu : (Fin t → Q) → ℝ} (I : Finset (Fin t)) (α : I → Q) (U : Finset (Fin t))
    (hdisj : Disjoint I U) (hpos : 0 < coordMarginal mu I α) (β : U → Q) :
    coordMarginal (condDistOn mu (Finset.univ.filter fun x => ∀ i : I, x i.1 = α i)) U β =
      coordMarginal mu (I ∪ U) (unionAssign α β) / coordMarginal mu I α := by
  let E : Finset (Fin t → Q) := Finset.univ.filter fun x => ∀ i : I, x i.1 = α i
  have hmass : distMass mu E = coordMarginal mu I α := by
    unfold distMass coordMarginal E
    rw [Finset.sum_filter]
  unfold coordMarginal
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hE_iff : x ∈ E ↔ ∀ i : I, x i.1 = α i := by simp [E]
  have hIU_iff : (∀ j : ↥(I ∪ U), x j.1 = unionAssign α β j) ↔
      (∀ i : I, x i.1 = α i) ∧ (∀ u : U, x u.1 = β u) := by
    constructor
    · intro h
      refine ⟨fun i => ?_, fun u => ?_⟩
      · have h1 := h ⟨i.1, Finset.mem_union_left U i.2⟩
        dsimp only [unionAssign] at h1
        simpa [i.2] using h1
      · have h1 := h ⟨u.1, Finset.mem_union_right I u.2⟩
        have hnot : u.1 ∉ I := Finset.disjoint_right.mp hdisj u.2
        dsimp only [unionAssign] at h1
        simpa [hnot] using h1
    · rintro ⟨hI, hU⟩ ⟨j, hj⟩
      dsimp only [unionAssign]
      split_ifs with hji
      · exact hI ⟨j, hji⟩
      · exact hU ⟨j, (Finset.mem_union.mp hj).resolve_left hji⟩
  by_cases hxIU : ∀ j : ↥(I ∪ U), x j.1 = unionAssign α β j
  · have hxIU' := hIU_iff.mp hxIU
    have hxE : x ∈ E := hE_iff.mpr hxIU'.1
    have hxU : ∀ u : U, x u.1 = β u := hxIU'.2
    have hcd : condDistOn mu E x = mu x / coordMarginal mu I α := by
      rw [← hmass]
      exact condDistOn_of_mem mu E hxE (by rw [hmass]; exact hpos)
    change (if ∀ u : U, x u.1 = β u then condDistOn mu E x else 0) =
      (if ∀ j : ↥(I ∪ U), x j.1 = unionAssign α β j then mu x else 0) / coordMarginal mu I α
    rw [hcd, ite_eq_then _ _ hxU, ite_eq_then _ _ hxIU]
  · rw [ite_eq_else _ _ hxIU, zero_div]
    by_cases hxE : x ∈ E
    · have hnotU : ¬∀ u : U, x u.1 = β u := fun hu => hxIU (hIU_iff.mpr ⟨hE_iff.mp hxE, hu⟩)
      exact ite_eq_else _ _ hnotU
    · have hcd : condDistOn mu E x = 0 := condDistOn_of_notMem mu E hxE
      change (if ∀ u : U, x u.1 = β u then condDistOn mu E x else 0) = 0
      rw [hcd]
      split_ifs <;> rfl

/-- Explicit witness data for a `k`-conjunctive blockwise-dense (`k`-CBD) distribution. -/
structure CBDWitness {Q : Type} [Fintype Q] [Nonempty Q] {t : Nat}
    (Θ : Q → ℝ) (k : ℝ) (D : (Fin t → Q) → ℝ) : Type where
  dist : IsDist D
  fixed : Finset (Fin t)
  fixed_card_le : fixed.card ≤ t / 10
  val : fixed → Q
  support_fixed : ∀ x : Fin t → Q, 0 < D x → ∀ j : fixed, x j.1 = val j
  dense : ∀ S : Finset (Fin t), Disjoint S fixed →
    RatioBound (coordMarginal D S) (prodSubDist Θ S) ((2 : ℝ) ^ (k * (S.card : ℝ)))

/-- **`Def 5.12` Conjunctive Blockwise-Dense Distribution (`IsCBD`):**
`D` on `Fin t → Q` is `k`-CBD with respect to `Θ : Q → ℝ` if there is a fixed coordinate subset
`J` of size `|J| ≤ t / 10` and a fixed tuple `α : J → Q` on which `D` is concentrated, while every
unfixed coordinate subset `S ⊆ Jᶜ` satisfies `D_∞(D_S ‖ Θ^S) ≤ k * |S|`. -/
def IsCBD {Q : Type} [Fintype Q] [Nonempty Q] {t : Nat}
    (Θ : Q → ℝ) (k : ℝ) (D : (Fin t → Q) → ℝ) : Prop :=
  Nonempty (CBDWitness Θ k D)

/-- A `ρ`-heavy nonempty coordinate pair `(I, α)` for `mu` relative to `Θ` (`Def` in `Lem 5.13`). -/
def IsRhoHeavy {Q : Type} [Fintype Q] {t : Nat} (Θ : Q → ℝ) (mu : (Fin t → Q) → ℝ)
    (ρ : ℝ) (I : Finset (Fin t)) (α : I → Q) : Prop :=
  0 < coordMarginal mu I α ∧
  (2 : ℝ) ^ (ρ * (I.card : ℝ)) * prodSubDist Θ I α ≤ coordMarginal mu I α

/-- Fact `(F3)` Extraction of an inclusion-maximal nonempty `ρ`-heavy pair `(I, α)` yields a
`ρ`-dense piece `mu | (X_I = α)` on the remaining coordinates `Disjoint U I`. -/
theorem lem5_13_f3_max_heavy_cbd {Q : Type} [Fintype Q] [Nonempty Q] {t : Nat}
    {Θ : Q → ℝ} (hΘ : IsDist Θ) {mu : (Fin t → Q) → ℝ} (hmu : IsDist mu)
    {ρ : ℝ} (I : Finset (Fin t)) (α : I → Q)
    (hheavy : IsRhoHeavy Θ mu ρ I α)
    (hmax : ∀ (I' : Finset (Fin t)) (α' : I' → Q), I ⊂ I' → ¬IsRhoHeavy Θ mu ρ I' α')
    (hI_card : I.card ≤ t / 10) :
    IsCBD Θ ρ (condDistOn mu (Finset.univ.filter fun x => ∀ i : I, x i.1 = α i)) := by
  let E : Finset (Fin t → Q) := Finset.univ.filter fun x => ∀ i : I, x i.1 = α i
  have hmass : distMass mu E = coordMarginal mu I α := by
    unfold distMass coordMarginal E; rw [Finset.sum_filter]
  have hE_pos : 0 < distMass mu E := by rw [hmass]; exact hheavy.1
  have ⟨hmu'_dist, _⟩ := condDistOn_isDist_and_ratioBound hmu hE_pos
  refine ⟨⟨hmu'_dist, I, hI_card, α, fun x hx j => ?_, fun U hdisj => ?_⟩⟩
  · unfold condDistOn at hx
    split_ifs at hx with hxE
    · exact (Finset.mem_filter.mp hxE.1).2 j
    · exact absurd hx (lt_irrefl 0)
  · refine ⟨(isDist_coordMarginal hmu'_dist U).nonneg, (isDist_prodSubDist hΘ U).nonneg, fun β => ?_⟩
    rw [condDistOn_coordMarginal_union I α U hdisj.symm hheavy.1 β]
    by_cases hU_empty : U = ∅
    · subst hU_empty
      have h1 : prodSubDist Θ ∅ β = 1 := by unfold prodSubDist; simp
      have h2 : coordMarginal mu (I ∪ ∅) (unionAssign α β) = coordMarginal mu I α := by
        unfold coordMarginal
        refine Finset.sum_congr rfl fun x _ => ?_
        have hiff : (∀ j : ↥(I ∪ ∅), x j.1 = unionAssign α β j) ↔ ∀ i : I, x i.1 = α i := by
          constructor
          · intro h i
            have hi := h ⟨i.1, Finset.mem_union_left ∅ i.2⟩
            dsimp only [unionAssign] at hi
            simpa [i.2] using hi
          · intro h ⟨j, hj⟩
            dsimp only [unionAssign]
            have hjI : j ∈ I := by simpa using hj
            simp only [hjI, ↓reduceDIte]
            exact h ⟨j, hjI⟩
        by_cases hL : ∀ j : ↥(I ∪ ∅), x j.1 = unionAssign α β j
        · have hR : ∀ i : I, x i.1 = α i := hiff.mp hL
          rw [ite_eq_then _ _ hL, ite_eq_then _ _ hR]
        · have hR : ¬∀ i : I, x i.1 = α i := fun h => hL (hiff.mpr h)
          rw [ite_eq_else _ _ hL, ite_eq_else _ _ hR]
      rw [h2, div_self hheavy.1.ne', Finset.card_empty, Nat.cast_zero, mul_zero,
        Real.rpow_zero, one_mul, h1]
    · have hU_ne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU_empty
      have hss : I ⊂ I ∪ U := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, by
        intro heq
        obtain ⟨u, hu⟩ := hU_ne
        have : u ∈ I := by rw [heq]; exact Finset.mem_union_right I hu
        exact Finset.disjoint_left.mp hdisj hu this⟩
      have hnot_heavy := hmax (I ∪ U) (unionAssign α β) hss
      rw [div_le_iff₀ hheavy.1]
      by_cases h0 : coordMarginal mu (I ∪ U) (unionAssign α β) = 0
      · rw [h0]
        exact mul_nonneg (mul_nonneg (by positivity) ((isDist_prodSubDist hΘ U).nonneg β))
          hheavy.1.le
      · have hpos_IU : 0 < coordMarginal mu (I ∪ U) (unionAssign α β) :=
          lt_of_le_of_ne ((isDist_coordMarginal hmu (I ∪ U)).nonneg _) (Ne.symm h0)
        have hlt_IU : coordMarginal mu (I ∪ U) (unionAssign α β) <
            (2 : ℝ) ^ (ρ * ((I ∪ U).card : ℝ)) * prodSubDist Θ (I ∪ U) (unionAssign α β) :=
          lt_of_not_ge fun hge => hnot_heavy ⟨hpos_IU, hge⟩
        have hcard_IU : ((I ∪ U).card : ℝ) = (I.card : ℝ) + (U.card : ℝ) := by
          rw [Finset.card_union_of_disjoint hdisj.symm, Nat.cast_add]
        calc coordMarginal mu (I ∪ U) (unionAssign α β)
            ≤ (2 : ℝ) ^ (ρ * ((I ∪ U).card : ℝ)) * prodSubDist Θ (I ∪ U) (unionAssign α β) :=
              hlt_IU.le
          _ = ((2 : ℝ) ^ (ρ * (U.card : ℝ)) * prodSubDist Θ U β) *
              ((2 : ℝ) ^ (ρ * (I.card : ℝ)) * prodSubDist Θ I α) := by
              rw [prodSubDist_union Θ hdisj.symm α β, hcard_IU, mul_add, Real.rpow_add (by norm_num)]
              ring
          _ ≤ ((2 : ℝ) ^ (ρ * (U.card : ℝ)) * prodSubDist Θ U β) * coordMarginal mu I α :=
              mul_le_mul_of_nonneg_left hheavy.2
                (mul_nonneg (by positivity) ((isDist_prodSubDist hΘ U).nonneg β))

private theorem cbd_decomp_loop {Q : Type} [Fintype Q] [Nonempty Q] {t : Nat}
    {Θ : Q → ℝ} (hΘ : IsDist Θ) {D : (Fin t → Q) → ℝ} (hD : IsDist D)
    {k : ℝ} (hk : 0 ≤ k) (ht : 0 < t) (hkt : 7 ≤ k * (t : ℝ))
    (hD_div : RatioBound D (prodDist Θ t) ((2 : ℝ) ^ (k * (t : ℝ)))) :
    ∀ (n : Nat) (R : Finset (Fin t → Q)), R.card = n →
      ∃ (good : List (Finset (Fin t → Q))) (err : Finset (Fin t → Q)),
        (∀ S ∈ good, S.Nonempty ∧ S ⊆ R ∧ 0 < distMass D S ∧
          IsCBD Θ (20 * k) (condDistOn D S)) ∧
        good.Pairwise Disjoint ∧
        (∀ S ∈ good, Disjoint S err) ∧
        err ⊆ R ∧
        distMass D err ≤ 1 / 100 ∧
        ∀ x ∈ R, x ∈ err ∨ ∃ S ∈ good, x ∈ S
  | n, R, hRcard => by
      by_cases hRsmall : distMass D R ≤ 1 / 100
      · refine ⟨[], R, fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil,
          fun _ h => False.elim (List.not_mem_nil h), Finset.Subset.rfl, hRsmall,
          fun x hx => Or.inl hx⟩
      · push Not at hRsmall
        have hRpos : 0 < distMass D R := lt_trans (by norm_num) hRsmall
        let mu := condDistOn D R
        have ⟨hmu_dist, hmu_rbD⟩ := condDistOn_isDist_and_ratioBound hD hRpos
        let ρ : ℝ := 10 * k + 10 * Real.logb 2 100 / (t : ℝ)
        have hlog100_lt7 : Real.logb 2 100 < 7 := by
          have h100 : (100 : ℝ) < (2 : ℝ) ^ (7 : ℝ) := by norm_num
          exact (Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)).mpr h100
        have hρ_le_20k : ρ ≤ 20 * k := by
          dsimp only [ρ]
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
          have hdiv : Real.logb 2 100 / (t : ℝ) ≤ k :=
            (div_le_iff₀ ht_pos).mpr (le_trans hlog100_lt7.le hkt)
          rw [mul_div_assoc]
          linarith
        have hρ_pos : 0 < ρ := by
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
          have hlog_pos : 0 < Real.logb 2 100 := Real.logb_pos (by norm_num) (by norm_num)
          positivity
        have hmu_rbΘ : RatioBound mu (prodDist Θ t) ((2 : ℝ) ^ (k * (t : ℝ) + Real.logb 2 100)) := by
          have hrb := hmu_rbD.trans hD_div (div_nonneg zero_le_one hRpos.le)
          have hle : (1 / distMass D R) * (2 : ℝ) ^ (k * (t : ℝ)) ≤
              (2 : ℝ) ^ (k * (t : ℝ) + Real.logb 2 100) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
              mul_comm ((2 : ℝ) ^ (k * (t : ℝ))) 100]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [one_div_le hRpos (by norm_num)]
            linarith
          exact hrb.mono hle
        let heavySet : Finset (Finset (Fin t)) :=
          Finset.univ.filter fun I => I.Nonempty ∧ ∃ α : I → Q, IsRhoHeavy Θ mu ρ I α
        by_cases hHasHeavy : heavySet.Nonempty
        · obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image heavySet Finset.card hHasHeavy
          obtain ⟨_, hI_ne, α, hheavy⟩ := Finset.mem_filter.mp hI_mem
          have hI_max' : ∀ (I' : Finset (Fin t)) (α' : I' → Q), I ⊂ I' → ¬IsRhoHeavy Θ mu ρ I' α' := by
            intro I' α' hss hheavy'
            have hI'ne : I'.Nonempty := hI_ne.mono hss.subset
            have hI'_mem : I' ∈ heavySet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI'ne, α', hheavy'⟩
            have hle := hI_max I' hI'_mem
            exact absurd (Finset.card_lt_card hss) (not_lt.mpr hle)
          have hI_card_le : I.card ≤ t / 10 := by
            have hm_rb := ratioBound_coordMarginal hΘ hmu_rbΘ (by positivity) I
            have hprod_le : (2 : ℝ) ^ (ρ * (I.card : ℝ)) * prodSubDist Θ I α ≤
                (2 : ℝ) ^ (k * (t : ℝ) + Real.logb 2 100) * prodSubDist Θ I α :=
              le_trans hheavy.2 (hm_rb.2.2 α)
            have hprod_pos : 0 < prodSubDist Θ I α := by
              by_contra hle
              have h0 : prodSubDist Θ I α = 0 :=
                le_antisymm (not_lt.mp hle) ((isDist_prodSubDist hΘ I).nonneg α)
              have hcm0 : coordMarginal mu I α = 0 := by
                have h2 := hm_rb.2.2 α
                rw [h0, mul_zero] at h2
                exact le_antisymm h2 ((isDist_coordMarginal hmu_dist I).nonneg α)
              linarith [hheavy.1]
            have hpow_le : (2 : ℝ) ^ (ρ * (I.card : ℝ)) ≤ (2 : ℝ) ^ (k * (t : ℝ) + Real.logb 2 100) :=
              le_of_mul_le_mul_right hprod_le hprod_pos
            have hexp_le : ρ * (I.card : ℝ) ≤ k * (t : ℝ) + Real.logb 2 100 :=
              (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_le
            have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
            have hmul10 : (I.card : ℝ) * 10 ≤ (t : ℝ) := by
              have hkt_eq : k * (t : ℝ) + Real.logb 2 100 = ρ * ((t : ℝ) / 10) := by
                dsimp only [ρ]
                field_simp [ht_pos.ne']
              rw [hkt_eq] at hexp_le
              have hdiv10 : (I.card : ℝ) ≤ (t : ℝ) / 10 := le_of_mul_le_mul_left hexp_le hρ_pos
              linarith
            have hnat10 : I.card * 10 ≤ t := by exact_mod_cast hmul10
            exact (Nat.le_div_iff_mul_le (by decide)).mpr hnat10
          have hcbd_ρ := lem5_13_f3_max_heavy_cbd hΘ hmu_dist I α hheavy hI_max' hI_card_le
          let C : Finset (Fin t → Q) := R.filter fun x => ∀ i : I, x i.1 = α i
          have hC_sub_R : C ⊆ R := Finset.filter_subset _ _
          let F : Finset (Fin t → Q) := Finset.univ.filter fun x => ∀ i : I, x i.1 = α i
          have hC_mass : distMass mu F = distMass D C / distMass D R := by
            unfold distMass F
            rw [Finset.sum_filter]
            have hC_eq : (∑ x ∈ C, D x) = ∑ x : Fin t → Q,
                if x ∈ R then (if ∀ i : I, x i.1 = α i then D x else 0) else 0 := by
              unfold C
              rw [Finset.sum_filter]
              rw [← Finset.sum_filter (p := (· ∈ R))]
              exact Finset.sum_congr (by ext x; simp) fun x _ => rfl
            rw [hC_eq, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hxI : ∀ i : I, x i.1 = α i
            · change (if ∀ i : I, x i.1 = α i then condDistOn D R x else 0) =
                (if x ∈ R then (if ∀ i : I, x i.1 = α i then D x else 0) else 0) / distMass D R
              rw [ite_eq_then _ _ hxI, ite_eq_then _ _ hxI]
              by_cases hxR : x ∈ R
              · rw [ite_eq_then _ _ hxR]
                exact condDistOn_of_mem D R hxR hRpos
              · rw [ite_eq_else _ _ hxR, zero_div]
                exact condDistOn_of_notMem D R hxR
            · change (if ∀ i : I, x i.1 = α i then condDistOn D R x else 0) =
                (if x ∈ R then (if ∀ i : I, x i.1 = α i then D x else 0) else 0) / distMass D R
              rw [ite_eq_else _ _ hxI, ite_eq_else _ _ hxI]
              split_ifs <;> simp [zero_div]
          have hC_pos : 0 < distMass D C := by
            have hm1 : distMass mu F = coordMarginal mu I α := by
              unfold distMass coordMarginal F; rw [Finset.sum_filter]
            rw [hm1] at hC_mass
            have hpos_div : 0 < distMass D C / distMass D R := hC_mass ▸ hheavy.1
            exact (div_pos_iff_of_pos_right hRpos).mp hpos_div
          have hC_ne : C.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [distMass, hemp] at hC_pos
          have hcond_eq : condDistOn D C = condDistOn mu F := by
            funext x
            have hdiv_pos : 0 < distMass mu F := hC_mass ▸ div_pos hC_pos hRpos
            by_cases hxR : x ∈ R
            · by_cases hxI : ∀ i : I, x i.1 = α i
              · have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hxR, hxI⟩
                have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI⟩
                rw [condDistOn_of_mem D C hxC hC_pos, condDistOn_of_mem mu F hxF hdiv_pos, hC_mass]
                change D x / distMass D C = condDistOn D R x / (distMass D C / distMass D R)
                rw [condDistOn_of_mem D R hxR hRpos]
                field_simp [hRpos.ne', hC_pos.ne']
              · have hxC : x ∉ C := fun hc => hxI (Finset.mem_filter.mp hc).2
                have hxF : x ∉ F := fun hf => hxI (Finset.mem_filter.mp hf).2
                rw [condDistOn_of_notMem D C hxC, condDistOn_of_notMem mu F hxF]
            · have hxC : x ∉ C := fun hc => hxR (Finset.mem_filter.mp hc).1
              rw [condDistOn_of_notMem D C hxC]
              by_cases hxF : x ∈ F
              · rw [condDistOn_of_mem mu F hxF hdiv_pos]
                change 0 = condDistOn D R x / distMass mu F
                rw [condDistOn_of_notMem D R hxR, zero_div]
              · rw [condDistOn_of_notMem mu F hxF]
          have hcbd_20k : IsCBD Θ (20 * k) (condDistOn D C) := by
            obtain ⟨wcbd⟩ := hcbd_ρ
            rw [hcond_eq]
            refine ⟨⟨wcbd.dist, wcbd.fixed, wcbd.fixed_card_le, wcbd.val,
              wcbd.support_fixed, fun S hdisj => ?_⟩⟩
            exact (wcbd.dense S hdisj).mono
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_right hρ_le_20k (Nat.cast_nonneg _)))
          let R' := R \ C
          have hR'_lt : R'.card < n := by
            rw [← hRcard]
            exact Finset.card_lt_card (Finset.sdiff_ssubset hC_sub_R hC_ne)
          obtain ⟨good', err, hgood', hpair', herr_disj', herr_sub', herr_mass, hcov'⟩ :=
            cbd_decomp_loop hΘ hD hk ht hkt hD_div R'.card R' rfl
          refine ⟨C :: good', err, fun S hS => ?_, ?_, fun S hS => ?_,
            Finset.Subset.trans herr_sub' Finset.sdiff_subset, herr_mass, fun x hxR => ?_⟩
          · rcases List.mem_cons.mp hS with rfl | hS'
            · exact ⟨hC_ne, hC_sub_R, hC_pos, hcbd_20k⟩
            · obtain ⟨hne, hsub, hpos, hcbd⟩ := hgood' S hS'
              exact ⟨hne, Finset.Subset.trans hsub Finset.sdiff_subset, hpos, hcbd⟩
          · refine List.pairwise_cons.mpr ⟨fun S hS => ?_, hpair'⟩
            have hsub := (hgood' S hS).2.1
            exact Finset.disjoint_left.mpr fun x hxC hxS => (Finset.mem_sdiff.mp (hsub hxS)).2 hxC
          · rcases List.mem_cons.mp hS with rfl | hS'
            · exact Finset.disjoint_left.mpr fun x hxC hxerr =>
                (Finset.mem_sdiff.mp (herr_sub' hxerr)).2 hxC
            · exact herr_disj' S hS'
          · by_cases hxC : x ∈ C
            · exact Or.inr ⟨C, List.mem_cons_self, hxC⟩
            · rcases hcov' x (Finset.mem_sdiff.mpr ⟨hxR, hxC⟩) with hxerr | ⟨S, hS', hxS⟩
              · exact Or.inl hxerr
              · exact Or.inr ⟨S, List.mem_cons_of_mem C hS', hxS⟩
        · have hcbd_20k : IsCBD Θ (20 * k) mu := by
            refine ⟨⟨hmu_dist, ∅, Nat.zero_le _, fun _ => Classical.arbitrary Q,
              fun _ _ j => False.elim (Finset.notMem_empty j.1 j.2), fun S _ => ?_⟩⟩
            by_cases hS0 : S = ∅
            · subst hS0
              refine ⟨(isDist_coordMarginal hmu_dist ∅).nonneg, (isDist_prodSubDist hΘ ∅).nonneg,
                fun α => ?_⟩
              have hc1 : coordMarginal mu ∅ α = 1 := by
                have heq : (∑ x : Fin t → Q, if ∀ j : (∅ : Finset (Fin t)), x j.1 = α j
                    then mu x else 0) = ∑ x : Fin t → Q, mu x :=
                  Finset.sum_congr rfl fun x _ => by
                    split_ifs with h
                    · rfl
                    · exact False.elim (h fun j => False.elim (Finset.notMem_empty _ j.2))
                unfold coordMarginal
                exact heq.trans hmu_dist.sum_eq_one
              have hp1 : prodSubDist Θ ∅ α = 1 := by unfold prodSubDist; simp
              rw [hc1, hp1, Finset.card_empty, Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
            · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
              have hnot_mem : S ∉ heavySet := fun hm => hHasHeavy ⟨S, hm⟩
              have hnot_h : ∀ α : S → Q, ¬IsRhoHeavy Θ mu ρ S α := fun α hh =>
                hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, α, hh⟩)
              refine ⟨(isDist_coordMarginal hmu_dist S).nonneg, (isDist_prodSubDist hΘ S).nonneg,
                fun α => ?_⟩
              by_cases hc0 : coordMarginal mu S α = 0
              · rw [hc0]
                exact mul_nonneg (by positivity) ((isDist_prodSubDist hΘ S).nonneg α)
              · have hc_pos := lt_of_le_of_ne ((isDist_coordMarginal hmu_dist S).nonneg α)
                  (Ne.symm hc0)
                have hlt : coordMarginal mu S α <
                    (2 : ℝ) ^ (ρ * (S.card : ℝ)) * prodSubDist Θ S α :=
                  lt_of_not_ge fun hge => hnot_h α ⟨hc_pos, hge⟩
                exact le_trans hlt.le (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (mul_le_mul_of_nonneg_right hρ_le_20k (Nat.cast_nonneg _)))
                  ((isDist_prodSubDist hΘ S).nonneg α))
          have hcondR : condDistOn D R = mu := rfl
          have hR_ne : R.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            simp [distMass, hemp] at hRpos
          refine ⟨[R], ∅, fun S hS => ?_, List.pairwise_singleton _ _,
            fun _ _ => Finset.disjoint_empty_right _,
            Finset.empty_subset _, by simp [distMass], fun x hxR => Or.inr ⟨R, List.mem_cons_self, hxR⟩⟩
          obtain rfl := List.mem_singleton.mp hS
          exact ⟨hR_ne, Finset.Subset.rfl, hRpos, hcondR ▸ hcbd_20k⟩
termination_by n => n
decreasing_by exact hR'_lt

/-- **`Lemma 5.13` (RatioBound variant, `lem5_13_cbd_decomposition_of_ratioBound`):**
Direct `RatioBound` entry point for Lemma 5.13 (`GMRSW25` §5.3, `[GMRSW25-E4]`): partitions
`Fin t → Q` into `(20k)`-CBD good pieces plus a residual error set of mass `≤ 1 / 100`. -/
theorem lem5_13_cbd_decomposition_of_ratioBound {Q : Type} [Fintype Q] [Nonempty Q]
    {t : Nat} {Θ : Q → ℝ} (hΘ : IsDist Θ) {D : (Fin t → Q) → ℝ} (hD : IsDist D)
    {k : ℝ} (hk : 0 ≤ k) (ht : 0 < t) (hkt : 7 ≤ k * (t : ℝ))
    (hD_rb : RatioBound D (prodDist Θ t) ((2 : ℝ) ^ (k * (t : ℝ)))) :
    ∃ (good : List (Finset (Fin t → Q))) (err : Finset (Fin t → Q)),
      (∀ S ∈ good, S.Nonempty ∧ 0 < distMass D S ∧ IsCBD Θ (20 * k) (condDistOn D S)) ∧
      good.Pairwise Disjoint ∧
      (∀ S ∈ good, Disjoint S err) ∧
      distMass D err ≤ 1 / 100 ∧
      ∀ x : Fin t → Q, x ∈ err ∨ ∃ S ∈ good, x ∈ S := by
  obtain ⟨good, err, hgood, hpair, herr_disj, _, herr_mass, hcov⟩ :=
    cbd_decomp_loop hΘ hD hk ht hkt hD_rb Finset.univ.card Finset.univ rfl
  refine ⟨good, err, fun S hS => ?_, hpair, herr_disj, herr_mass, fun x => hcov x (Finset.mem_univ x)⟩
  obtain ⟨hne, _, hpos, hcbd⟩ := hgood S hS
  exact ⟨hne, hpos, hcbd⟩

/-- **`Lemma 5.13` (`lem5_13_cbd_decomposition`, `GMRSW25` §5.3, `[GMRSW25-E4]`):**
For any `Θ` on `Q`, `t > 0`, `k ≥ 0` with `7 ≤ k * t` (`[E4]`), and `D` on `Fin t → Q` with
`AbsCont D (prodDist Θ t)` and `D_∞(D ‖ Θ^t) ≤ k * t`, there exists a finite partition of
`(Fin t → Q)` into nonempty disjoint good pieces `good` (`0 < D(S_i)`, `D | S_i` is `(20k)`-CBD)
plus a single error set `S_err` with `D(S_err) ≤ 1 / 100`. -/
theorem lem5_13_cbd_decomposition {Q : Type} [Fintype Q] [Nonempty Q] {t : Nat}
    {Θ : Q → ℝ} (hΘ : IsDist Θ) {D : (Fin t → Q) → ℝ} (hD : IsDist D)
    (hac : AbsCont D (prodDist Θ t))
    {k : ℝ} (hk : 0 ≤ k) (ht : 0 < t) (hkt : 7 ≤ k * (t : ℝ))
    (hD_div : maxDiv D (prodDist Θ t) ≤ k * (t : ℝ)) :
    ∃ (good : List (Finset (Fin t → Q))) (err : Finset (Fin t → Q)),
      (∀ S ∈ good, S.Nonempty ∧ 0 < distMass D S ∧ IsCBD Θ (20 * k) (condDistOn D S)) ∧
      good.Pairwise Disjoint ∧
      (∀ S ∈ good, Disjoint S err) ∧
      distMass D err ≤ 1 / 100 ∧
      ∀ x : Fin t → Q, x ∈ err ∨ ∃ S ∈ good, x ∈ S :=
  lem5_13_cbd_decomposition_of_ratioBound hΘ hD hk ht hkt
    ((maxDiv_le_iff_ratioBound hD (isDist_prodDist hΘ t) hac (k * (t : ℝ))).mp hD_div)

end CBDDecomposition

/-! ## Section 5: Leaf-Variance Conditioning, Law of Total Variance & Real Helpers -/

section VarianceAndAtlasHelpers

open Classical

/-- Product expectation `𝔼_{P_X × P_Y}[g]` on finite domains. -/
noncomputable def prodExpect {X Y : Type} [Fintype X] [Fintype Y]
    (PX : X → ℝ) (PY : Y → ℝ) (g : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, PX x * PY y * g x y

/-- Product variance `Var_{P_X × P_Y}(g)` on finite domains. -/
noncomputable def prodVar {X Y : Type} [Fintype X] [Fintype Y]
    (PX : X → ℝ) (PY : Y → ℝ) (g : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, PX x * PY y * (g x y - prodExpect PX PY g) ^ 2

/-- Product variance is always nonnegative when `P_X` and `P_Y` are nonnegative. -/
theorem prodVar_nonneg {X Y : Type} [Fintype X] [Fintype Y]
    {PX : X → ℝ} {PY : Y → ℝ} (hPX : IsDist PX) (hPY : IsDist PY) (g : X → Y → ℝ) :
    0 ≤ prodVar PX PY g :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hPX.nonneg x) (hPY.nonneg y)) (sq_nonneg _)

/-- Shifting a function on the support of `P_X × P_Y` by a constant preserves `prodVar`. -/
theorem prodVar_congr_add_const {X Y : Type} [Fintype X] [Fintype Y]
    {PX : X → ℝ} {PY : Y → ℝ} (hPX : IsDist PX) (hPY : IsDist PY)
    (g₁ g₂ : X → Y → ℝ) (c : ℝ)
    (h : ∀ x y, 0 < PX x → 0 < PY y → g₁ x y = g₂ x y + c) :
    prodVar PX PY g₁ = prodVar PX PY g₂ := by
  have hsum1 : ∑ x : X, ∑ y : Y, PX x * PY y = 1 := by
    simp_rw [← Finset.mul_sum, hPY.sum_eq_one, mul_one]
    exact hPX.sum_eq_one
  have hexp : prodExpect PX PY g₁ = prodExpect PX PY g₂ + c := by
    unfold prodExpect
    calc ∑ x : X, ∑ y : Y, PX x * PY y * g₁ x y
        = ∑ x : X, ∑ y : Y, (PX x * PY y * g₂ x y + c * (PX x * PY y)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hx0 : PX x = 0
          · simp [hx0]
          · by_cases hy0 : PY y = 0
            · simp [hy0]
            · have hx := lt_of_le_of_ne (hPX.nonneg x) (Ne.symm hx0)
              have hy := lt_of_le_of_ne (hPY.nonneg y) (Ne.symm hy0)
              rw [h x y hx hy]
              ring
      _ = (∑ x : X, ∑ y : Y, PX x * PY y * g₂ x y) + c * ∑ x : X, ∑ y : Y, PX x * PY y := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ x : X, ∑ y : Y, PX x * PY y * g₂ x y) + c := by rw [hsum1, mul_one]
  unfold prodVar
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx0 : PX x = 0
  · simp [hx0]
  · by_cases hy0 : PY y = 0
    · simp [hy0]
    · have hx := lt_of_le_of_ne (hPX.nonneg x) (Ne.symm hx0)
      have hy := lt_of_le_of_ne (hPY.nonneg y) (Ne.symm hy0)
      rw [h x y hx hy, hexp]
      ring_nf

/-- Second-moment optimality: `Var(g) ≤ 𝔼[(g - c)^2]` for every constant `c : ℝ`. -/
theorem prodVar_le_const_sq {X Y : Type} [Fintype X] [Fintype Y]
    {PX : X → ℝ} {PY : Y → ℝ} (hPX : IsDist PX) (hPY : IsDist PY)
    (g : X → Y → ℝ) (c : ℝ) :
    prodVar PX PY g ≤ ∑ x : X, ∑ y : Y, PX x * PY y * (g x y - c) ^ 2 := by
  let μ := prodExpect PX PY g
  have hsum1 : ∑ x : X, ∑ y : Y, PX x * PY y = 1 := by
    simp_rw [← Finset.mul_sum, hPY.sum_eq_one, mul_one]
    exact hPX.sum_eq_one
  have hzero : ∑ x : X, ∑ y : Y, PX x * PY y * (2 * (μ - c) * (g x y - μ)) = 0 := by
    have h1 : ∀ x y, PX x * PY y * (2 * (μ - c) * (g x y - μ)) =
        2 * (μ - c) * (PX x * PY y * g x y - μ * (PX x * PY y)) := fun _ _ => by ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change 2 * (μ - c) * ((∑ x : X, ∑ y : Y, PX x * PY y * g x y) -
      μ * ∑ x : X, (PX x * ∑ y : Y, PY y)) = 0
    have hfactor2 : ∑ x : X, (PX x * ∑ y : Y, PY y) = 1 := by
      simp_rw [hPY.sum_eq_one, mul_one]
      exact hPX.sum_eq_one
    rw [hfactor2, mul_one]
    change 2 * (μ - c) * (prodExpect PX PY g - μ) = 0
    simp [μ]
  have hexpand : ∑ x : X, ∑ y : Y, PX x * PY y * (g x y - c) ^ 2 =
      prodVar PX PY g +
      (∑ x : X, ∑ y : Y, PX x * PY y * (2 * (μ - c) * (g x y - μ))) +
      (∑ x : X, ∑ y : Y, PX x * PY y * (μ - c) ^ 2) := by
    unfold prodVar
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      dsimp only [μ]
      ring
  have hsq : 0 ≤ ∑ x : X, ∑ y : Y, PX x * PY y * (μ - c) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hPX.nonneg x) (hPY.nonneg y)) (sq_nonneg _)
  linarith

/-- Grouping leaf-weight and squared error sums on a `DetCommProtocol` path `p`. -/
private theorem sum_if_leafPath_eq {X Y α : Type} [Fintype X] [Fintype Y]
    (π : DetCommProtocol X Y α) {DA : X → ℝ} {DB : Y → ℝ}
    (p : List Bool) (hpA : 0 < leafAWeight π DA p) (hpB : 0 < leafBWeight π DB p)
    (g : X → Y → ℝ) :
    (∑ x : X, ∑ y : Y, if leafPath π x y = p then DA x * DB y * g x y else 0) =
      leafAWeight π DA p * leafBWeight π DB p *
        ∑ x : X, ∑ y : Y, condALeaf π DA p x * condBLeaf π DB p y * g x y := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hiff := leafPath_eq_iff π p x y
  unfold condALeaf condBLeaf
  by_cases hp : leafPath π x y = p
  · have hxy := hiff.mp hp
    simp only [hp, ↓reduceIte, hpA, hxy.1, and_self, hpB, hxy.2]
    field_simp [hpA.ne', hpB.ne']
  · have hn : ¬(aliceMatches π p x = true ∧ bobMatches π p y = true) := fun h => hp (hiff.mpr h)
    by_cases hx : aliceMatches π p x = true <;> by_cases hy : bobMatches π p y = true
    · exact False.elim (hn ⟨hx, hy⟩)
    · simp [hp, hx, hy]
    · simp [hp, hx, hy]
    · simp [hp, hx, hy]

/-- **Interactive Leaf Conditioning + Markov Averaging (`detComm_exists_good_leaf_var_le`, `[E1]`):**
For any deterministic interactive protocol `π : DetCommProtocol X Y ℝ` with squared estimation error
`𝔼_{DA × DB}[(π(x,y) - f(x,y))^2] ≤ E` (`0 ≤ E`), there exists a transcript path `p` with positive
weights such that `(condALeaf π DA p)` and `(condBLeaf π DB p)` satisfy `D_∞ ≤ aliceCost + 3` and
`D_∞ ≤ bobCost + 3` AND `Var_{condA × condB}(f) ≤ (4 / 3) * E`. -/
theorem detComm_exists_good_leaf_var_le {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    (π : DetCommProtocol X Y ℝ) {DA : X → ℝ} {DB : Y → ℝ}
    (hA : IsDist DA) (hB : IsDist DB) (f : X → Y → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (herr : ∑ x : X, ∑ y : Y, DA x * DB y * (π.eval x y - f x y) ^ 2 ≤ E) :
    ∃ p : List Bool,
      0 < leafAWeight π DA p ∧ 0 < leafBWeight π DB p ∧
      IsDist (condALeaf π DA p) ∧ IsDist (condBLeaf π DB p) ∧
      RatioBound (condALeaf π DA p) DA ((2 : ℝ) ^ ((aliceCost π : ℝ) + 3)) ∧
      RatioBound (condBLeaf π DB p) DB ((2 : ℝ) ^ ((bobCost π : ℝ) + 3)) ∧
      maxDiv (condALeaf π DA p) DA ≤ (aliceCost π : ℝ) + 3 ∧
      maxDiv (condBLeaf π DB p) DB ≤ (bobCost π : ℝ) + 3 ∧
      prodVar (condALeaf π DA p) (condBLeaf π DB p) f ≤ (4 / 3 : ℝ) * E := by
  classical
  let goodLeaf : List Bool → Prop := fun p =>
    0 < leafAWeight π DA p ∧ 0 < leafBWeight π DB p ∧
    maxDiv (condALeaf π DA p) DA ≤ (aliceCost π : ℝ) + 3 ∧
    maxDiv (condBLeaf π DB p) DB ≤ (bobCost π : ℝ) + 3
  let P_all : Finset (List Bool) := Finset.univ.image fun xy : X × Y => leafPath π xy.1 xy.2
  let G : Finset (List Bool) := P_all.filter goodLeaf
  have htyp := detComm_interactive_typical_maxDiv π hA hB
  dsimp only at htyp
  have hfib_mass :
      (∑ x : X, ∑ y : Y, if goodLeaf (leafPath π x y) then DA x * DB y else 0) =
      ∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p := by
    have h1 : (∑ x : X, ∑ y : Y, if goodLeaf (leafPath π x y) then DA x * DB y else 0) =
        ∑ xy : X × Y, if goodLeaf (leafPath π xy.1 xy.2) then DA xy.1 * DB xy.2 else 0 := by
      rw [← Fintype.sum_prod_type']
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (X × Y)))
      (t := P_all) (g := fun xy => leafPath π xy.1 xy.2)
      (fun xy _ => Finset.mem_image.mpr ⟨xy, Finset.mem_univ xy, rfl⟩)
      (fun xy => if goodLeaf (leafPath π xy.1 xy.2) then DA xy.1 * DB xy.2 else 0)
    rw [← hfib]
    have hG_split : ∑ p ∈ P_all, (∑ xy ∈ Finset.univ.filter (fun xy : X × Y => leafPath π xy.1 xy.2 = p),
          if goodLeaf (leafPath π xy.1 xy.2) then DA xy.1 * DB xy.2 else 0) =
        ∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p := by
      have h0 : ∑ p ∈ P_all, (∑ xy ∈ Finset.univ.filter (fun xy : X × Y => leafPath π xy.1 xy.2 = p),
            if goodLeaf (leafPath π xy.1 xy.2) then DA xy.1 * DB xy.2 else 0) =
          ∑ p ∈ P_all, if goodLeaf p then leafAWeight π DA p * leafBWeight π DB p else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hgp : goodLeaf p
        · simp only [hgp, ↓reduceIte]
          have hxy_sum : (∑ xy ∈ Finset.univ.filter (fun xy : X × Y => leafPath π xy.1 xy.2 = p),
              if goodLeaf (leafPath π xy.1 xy.2) then DA xy.1 * DB xy.2 else 0) =
              ∑ x : X, ∑ y : Y, if leafPath π x y = p then DA x * DB y else 0 := by
            rw [← Fintype.sum_prod_type', Finset.sum_filter]
            refine Finset.sum_congr rfl fun xy _ => ?_
            by_cases hlp : leafPath π xy.1 xy.2 = p
            · simp [hlp, hgp]
            · simp [hlp]
          rw [hxy_sum]
          have hs := sum_if_leafPath_eq π p hgp.1 hgp.2.1 (fun _ _ => 1)
          have hone : ∑ x : X, ∑ y : Y, condALeaf π DA p x * condBLeaf π DB p y * 1 = 1 := by
            have ⟨hcA, _⟩ := condALeaf_isDist_and_ratioBound π hA hgp.1
            have ⟨hcB, _⟩ := condBLeaf_isDist_and_ratioBound π hB hgp.2.1
            simp_rw [mul_one, ← Finset.mul_sum, hcB.sum_eq_one, mul_one]
            exact hcA.sum_eq_one
          have hmul1 : (∑ x : X, ∑ y : Y, if leafPath π x y = p then DA x * DB y else 0) =
              ∑ x : X, ∑ y : Y, if leafPath π x y = p then DA x * DB y * 1 else 0 := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> simp
          rw [hmul1, hs, hone, mul_one]
        · simp only [hgp, ↓reduceIte]
          refine Finset.sum_eq_zero fun xy hxy => ?_
          have hlp : leafPath π xy.1 xy.2 = p := (Finset.mem_filter.mp hxy).2
          simp [hlp, hgp]
      rw [h0, ← Finset.sum_filter]
    exact hG_split
  have hG_mass : (3 : ℝ) / 4 ≤ ∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p := by
    simpa [hfib_mass, goodLeaf] using htyp
  have hfib_err :
      ∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p *
        (∑ x : X, ∑ y : Y, condALeaf π DA p x * condBLeaf π DB p y * (f x y - leafVal π p) ^ 2) ≤ E := by
    have hsum_good : (∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p *
        (∑ x : X, ∑ y : Y, condALeaf π DA p x * condBLeaf π DB p y * (f x y - leafVal π p) ^ 2)) =
        ∑ p ∈ P_all, ∑ xy ∈ Finset.univ.filter (fun xy : X × Y => leafPath π xy.1 xy.2 = p),
          if goodLeaf (leafPath π xy.1 xy.2) then
            DA xy.1 * DB xy.2 * (π.eval xy.1 xy.2 - f xy.1 xy.2) ^ 2 else 0 := by
      have hsub_eq :
          (∑ p ∈ P_all, ∑ xy ∈ Finset.univ.filter (fun xy : X × Y => leafPath π xy.1 xy.2 = p),
            if goodLeaf (leafPath π xy.1 xy.2) then
              DA xy.1 * DB xy.2 * (π.eval xy.1 xy.2 - f xy.1 xy.2) ^ 2 else 0) =
          ∑ p ∈ P_all, if goodLeaf p then leafAWeight π DA p * leafBWeight π DB p *
            (∑ x : X, ∑ y : Y, condALeaf π DA p x * condBLeaf π DB p y *
              (f x y - leafVal π p) ^ 2) else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hgp : goodLeaf p
        · simp only [hgp, ↓reduceIte]
          have hs := sum_if_leafPath_eq π p hgp.1 hgp.2.1 (fun x y => (f x y - leafVal π p) ^ 2)
          rw [← hs, ← Fintype.sum_prod_type', Finset.sum_filter]
          refine Finset.sum_congr rfl fun xy _ => ?_
          by_cases hlp : leafPath π xy.1 xy.2 = p
          · simp only [hlp, ↓reduceIte, hgp]
            rw [eval_eq_leafVal_leafPath, hlp]
            ring_nf
          · simp [hlp]
        · simp only [hgp, ↓reduceIte]
          refine Finset.sum_eq_zero fun xy hxy => ?_
          have hlp : leafPath π xy.1 xy.2 = p := (Finset.mem_filter.mp hxy).2
          simp [hlp, hgp]
      rw [hsub_eq, ← Finset.sum_filter]
    rw [hsum_good]
    have hfib2 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (X × Y)))
      (t := P_all) (g := fun xy => leafPath π xy.1 xy.2)
      (fun xy _ => Finset.mem_image.mpr ⟨xy, Finset.mem_univ xy, rfl⟩)
      (fun xy => if goodLeaf (leafPath π xy.1 xy.2) then
        DA xy.1 * DB xy.2 * (π.eval xy.1 xy.2 - f xy.1 xy.2) ^ 2 else 0)
    rw [hfib2]
    calc ∑ xy : X × Y, (if goodLeaf (leafPath π xy.1 xy.2) then
            DA xy.1 * DB xy.2 * (π.eval xy.1 xy.2 - f xy.1 xy.2) ^ 2 else 0)
        ≤ ∑ xy : X × Y, DA xy.1 * DB xy.2 * (π.eval xy.1 xy.2 - f xy.1 xy.2) ^ 2 := by
          refine Finset.sum_le_sum fun xy _ => ?_
          split_ifs
          · exact le_refl _
          · exact mul_nonneg (mul_nonneg (hA.nonneg _) (hB.nonneg _)) (sq_nonneg _)
      _ = ∑ x : X, ∑ y : Y, DA x * DB y * (π.eval x y - f x y) ^ 2 :=
          Fintype.sum_prod_type' (fun x y => DA x * DB y * (π.eval x y - f x y) ^ 2)
      _ ≤ E := herr
  have hex : ∃ p ∈ G,
      ∑ x : X, ∑ y : Y, condALeaf π DA p x * condBLeaf π DB p y * (f x y - leafVal π p) ^ 2 ≤
        (4 / 3 : ℝ) * E := by
    by_contra hnot
    push Not at hnot
    have hlt_all : ∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p * ((4 / 3 : ℝ) * E) <
        ∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p *
          (∑ x : X, ∑ y : Y, condALeaf π DA p x * condBLeaf π DB p y * (f x y - leafVal π p) ^ 2) := by
      have hG_pos : ∃ p0 ∈ G, 0 < leafAWeight π DA p0 * leafBWeight π DB p0 := by
        by_contra hn0
        push Not at hn0
        have hzero : ∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p ≤ 0 :=
          Finset.sum_nonpos fun p hp => hn0 p hp
        linarith
      obtain ⟨p0, hp0, hw0⟩ := hG_pos
      refine Finset.sum_lt_sum (fun p hp => ?_) ⟨p0, hp0, ?_⟩
      · have hgp := (Finset.mem_filter.mp hp).2
        exact mul_le_mul_of_nonneg_left (hnot p hp).le (mul_nonneg hgp.1.le hgp.2.1.le)
      · exact mul_lt_mul_of_pos_left (hnot p0 hp0) hw0
    have hlow : E ≤ ∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p * ((4 / 3 : ℝ) * E) := by
      rw [← Finset.sum_mul]
      calc E = (3 / 4 : ℝ) * ((4 / 3 : ℝ) * E) := by ring
        _ ≤ (∑ p ∈ G, leafAWeight π DA p * leafBWeight π DB p) * ((4 / 3 : ℝ) * E) :=
            mul_le_mul_of_nonneg_right hG_mass (by positivity)
    linarith
  obtain ⟨p, hpG, hp_err⟩ := hex
  have hgp := (Finset.mem_filter.mp hpG).2
  have ⟨hcA, hrbA_D⟩ := condALeaf_isDist_and_ratioBound π hA hgp.1
  have ⟨hcB, hrbB_D⟩ := condBLeaf_isDist_and_ratioBound π hB hgp.2.1
  have hrbA := (maxDiv_le_iff_ratioBound hcA hA hrbA_D.absCont ((aliceCost π : ℝ) + 3)).mp hgp.2.2.1
  have hrbB := (maxDiv_le_iff_ratioBound hcB hB hrbB_D.absCont ((bobCost π : ℝ) + 3)).mp hgp.2.2.2
  exact ⟨p, hgp.1, hgp.2.1, hcA, hcB, hrbA, hrbB, hgp.2.2.1, hgp.2.2.2,
    le_trans (prodVar_le_const_sq hcA hcB f (leafVal π p)) hp_err⟩

/-- Finite Law of Total Variance lower bound over disjoint rectangle pieces (`[E4]`-safe). -/
theorem prodVar_partition_ge {X Y : Type} [Fintype X] [Fintype Y]
    {DA : X → ℝ} {DB : Y → ℝ} (hA : IsDist DA) (hB : IsDist DB)
    (goodA : List (Finset X)) (hpairA : goodA.Pairwise Disjoint)
    (hmassA : ∀ S ∈ goodA, 0 < distMass DA S)
    (goodB : List (Finset Y)) (hpairB : goodB.Pairwise Disjoint)
    (hmassB : ∀ T ∈ goodB, 0 < distMass DB T) (g : X → Y → ℝ) :
    (∑ S ∈ goodA.toFinset, ∑ T ∈ goodB.toFinset,
        distMass DA S * distMass DB T * prodVar (condDistOn DA S) (condDistOn DB T) g) ≤
      prodVar DA DB g := by
  classical
  let μ := prodExpect DA DB g
  have hterm : ∀ S ∈ goodA.toFinset, ∀ T ∈ goodB.toFinset,
      distMass DA S * distMass DB T * prodVar (condDistOn DA S) (condDistOn DB T) g ≤
        ∑ x ∈ S, ∑ y ∈ T, DA x * DB y * (g x y - μ) ^ 2 := by
    intro S hS T hT
    have hSA := hmassA S (List.mem_toFinset.mp hS)
    have hTB := hmassB T (List.mem_toFinset.mp hT)
    have ⟨hcA, _⟩ := condDistOn_isDist_and_ratioBound hA hSA
    have ⟨hcB, _⟩ := condDistOn_isDist_and_ratioBound hB hTB
    have hvar := prodVar_le_const_sq hcA hcB g μ
    calc distMass DA S * distMass DB T * prodVar (condDistOn DA S) (condDistOn DB T) g
        ≤ distMass DA S * distMass DB T *
            (∑ x : X, ∑ y : Y, condDistOn DA S x * condDistOn DB T y * (g x y - μ) ^ 2) :=
          mul_le_mul_of_nonneg_left hvar (mul_nonneg hSA.le hTB.le)
      _ = ∑ x ∈ S, ∑ y ∈ T, DA x * DB y * (g x y - μ) ^ 2 := by
          have hc0_x : ∀ x, x ∉ S →
              distMass DA S * distMass DB T *
                ∑ y : Y, condDistOn DA S x * condDistOn DB T y * (g x y - μ) ^ 2 = 0 :=
            fun x hx => by
              have h0 : condDistOn DA S x = 0 := by unfold condDistOn; simp [hx]
              simp_rw [h0, zero_mul, Finset.sum_const_zero, mul_zero]
          have hc0_y : ∀ x y, y ∉ T →
              distMass DA S * distMass DB T *
                (condDistOn DA S x * condDistOn DB T y * (g x y - μ) ^ 2) = 0 :=
            fun x y hy => by
              have h0 : condDistOn DB T y = 0 := by unfold condDistOn; simp [hy]
              rw [h0]
              ring
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => hc0_x x hx]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ T) fun y _ hy => hc0_y x y hy]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hc1 : condDistOn DA S x = DA x / distMass DA S := by
            unfold condDistOn; split_ifs with h <;> first | rfl | exact False.elim (h ⟨hx, hSA⟩)
          have hc2 : condDistOn DB T y = DB y / distMass DB T := by
            unfold condDistOn; split_ifs with h <;> first | rfl | exact False.elim (h ⟨hy, hTB⟩)
          rw [hc1, hc2]
          field_simp [hSA.ne', hTB.ne']
  have hdisj_mem : ∀ {α : Type} {l : List (Finset α)}, l.Pairwise Disjoint →
      ∀ {A B : Finset α}, A ∈ l → B ∈ l → A ≠ B → Disjoint A B := by
    intro α l hl
    induction l with
    | nil => intro _ _ h; simp at h
    | cons R rs ih =>
        intro A B hA hB hne
        have ⟨hR, hrs⟩ := List.pairwise_cons.mp hl
        rcases List.mem_cons.mp hA with rfl | hA'
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact False.elim (hne rfl)
          · exact hR B hB'
        · rcases List.mem_cons.mp hB with rfl | hB'
          · exact (hR A hA').symm
          · exact ih hrs hA' hB' hne
  have hlist_sum : ∀ {α : Type} [Fintype α] (l : List (Finset α)) (hl : l.Pairwise Disjoint)
      (w : α → ℝ) (hw : ∀ a, 0 ≤ w a),
      (∑ S ∈ l.toFinset, ∑ a ∈ S, w a) ≤ ∑ a : α, w a := by
    intro α _ l hl w hw
    induction l with
    | nil => simp; exact Finset.sum_nonneg fun a _ => hw a
    | cons S ls ih =>
        have ⟨hSdisj, hl'⟩ := List.pairwise_cons.mp hl
        have hdisj_un : Disjoint S (ls.toFinset.biUnion id) :=
          Finset.disjoint_left.mpr fun a ha hmem => by
            rcases Finset.mem_biUnion.mp hmem with ⟨T, hT, haT⟩
            exact Finset.disjoint_left.mp (hSdisj T (List.mem_toFinset.mp hT)) ha haT
        by_cases hmem : S ∈ ls
        · have hsub : (S :: ls).toFinset = ls.toFinset := by
            ext T; simp [hmem]
          rw [hsub]
          exact ih hl'
        · have hnot : S ∉ ls.toFinset := fun h => hmem (List.mem_toFinset.mp h)
          rw [List.toFinset_cons, Finset.sum_insert hnot]
          have hsub_sum : (∑ T ∈ ls.toFinset, ∑ a ∈ T, w a) = ∑ a ∈ ls.toFinset.biUnion id, w a := by
            symm
            exact Finset.sum_biUnion fun T1 hT1 T2 hT2 hne =>
              hdisj_mem hl' (List.mem_toFinset.mp hT1) (List.mem_toFinset.mp hT2) hne
          have hincl : ∑ a ∈ S, w a + ∑ a ∈ ls.toFinset.biUnion id, w a ≤ ∑ a : α, w a := by
            rw [← Finset.sum_union hdisj_un]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hw a
          linarith [hsub_sum]
  calc ∑ S ∈ goodA.toFinset, ∑ T ∈ goodB.toFinset,
          distMass DA S * distMass DB T * prodVar (condDistOn DA S) (condDistOn DB T) g
      ≤ ∑ S ∈ goodA.toFinset, ∑ T ∈ goodB.toFinset, ∑ x ∈ S, ∑ y ∈ T,
          DA x * DB y * (g x y - μ) ^ 2 :=
        Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => hterm S hS T hT
    _ = ∑ S ∈ goodA.toFinset, ∑ x ∈ S, ∑ T ∈ goodB.toFinset, ∑ y ∈ T,
          DA x * DB y * (g x y - μ) ^ 2 := by
        refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ ≤ ∑ S ∈ goodA.toFinset, ∑ x ∈ S, ∑ y : Y, DA x * DB y * (g x y - μ) ^ 2 :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun x _ =>
          hlist_sum goodB hpairB _ fun y =>
            mul_nonneg (mul_nonneg (hA.nonneg x) (hB.nonneg y)) (sq_nonneg _)
    _ ≤ ∑ x : X, ∑ y : Y, DA x * DB y * (g x y - μ) ^ 2 :=
        hlist_sum goodA hpairA _ fun x => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hA.nonneg x) (hB.nonneg y)) (sq_nonneg _)
    _ = prodVar DA DB g := rfl

/-- Total mass of good pieces in a Lemma 5.13 partition equals `1 - distMass D err`. -/
theorem sum_distMass_good_eq {α : Type} [Fintype α]
    {D : α → ℝ} (hD : IsDist D) (good : List (Finset α)) (err : Finset α)
    (_hne : ∀ S ∈ good, S.Nonempty)
    (hpair : good.Pairwise Disjoint) (herr_disj : ∀ S ∈ good, Disjoint S err)
    (hcov : ∀ a : α, a ∈ err ∨ ∃ S ∈ good, a ∈ S) :
    (∑ S ∈ good.toFinset, distMass D S) = 1 - distMass D err := by
  have huniv : Finset.univ = err ∪ good.toFinset.biUnion id := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, id_eq,
      true_iff]
    exact hcov a
  have hdisj_err : Disjoint err (good.toFinset.biUnion id) :=
    Finset.disjoint_left.mpr fun a ha hmem => by
      rcases Finset.mem_biUnion.mp hmem with ⟨S, hS, haS⟩
      exact Finset.disjoint_left.mp (herr_disj S (List.mem_toFinset.mp hS)) haS ha
  have hbi_eq : (∑ S ∈ good.toFinset, distMass D S) = ∑ a ∈ good.toFinset.biUnion id, D a := by
    have hdisj_mem : ∀ {l : List (Finset α)}, l.Pairwise Disjoint →
        ∀ {A B : Finset α}, A ∈ l → B ∈ l → A ≠ B → Disjoint A B := by
      intro l hl
      induction l with
      | nil => intro _ _ h; simp at h
      | cons R rs ih =>
          intro A B hA hB hne_ab
          have ⟨hR, hrs⟩ := List.pairwise_cons.mp hl
          rcases List.mem_cons.mp hA with rfl | hA'
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact False.elim (hne_ab rfl)
            · exact hR B hB'
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact (hR A hA').symm
            · exact ih hrs hA' hB' hne_ab
    symm
    exact Finset.sum_biUnion fun S1 hS1 S2 hS2 hne_set =>
      hdisj_mem hpair (List.mem_toFinset.mp hS1) (List.mem_toFinset.mp hS2) hne_set
  have htot : (1 : ℝ) = distMass D err + ∑ a ∈ good.toFinset.biUnion id, D a := by
    rw [← hD.sum_eq_one, huniv, Finset.sum_union hdisj_err]
    rfl
  linarith [hbi_eq, htot]

/-- `CBDWitness` density inequality restated using `maxDiv` on disjoint coordinate subsets. -/
theorem CBDWitness.maxDiv_le {Q : Type} [Fintype Q] [Nonempty Q] {t : Nat}
    {Θ : Q → ℝ} (hΘ : IsDist Θ) {k : ℝ} {D : (Fin t → Q) → ℝ}
    (wcbd : CBDWitness Θ k D) (S : Finset (Fin t)) (hdisj : Disjoint S wcbd.fixed) :
    maxDiv (coordMarginal D S) (prodSubDist Θ S) ≤ k * (S.card : ℝ) :=
  (maxDiv_le_iff_ratioBound (isDist_coordMarginal wcbd.dist S) (isDist_prodSubDist hΘ S)
    (wcbd.dense S hdisj).absCont _).mpr (wcbd.dense S hdisj)

end VarianceAndAtlasHelpers

/-! ## Section 6: Pairwise Product Discrepancy (`Lem 5.19`, `Lem 5.17`, `Lem 5.18`) -/

section PairwiseProductDiscrepancy

open Classical

/-- Symmetry of combinatorial rectangle discrepancy under argument swap. -/
theorem rectDisc_swap {X Y : Type} [Fintype X] [Fintype Y]
    (ΘX : X → ℝ) (ΘY : Y → ℝ) (f : X → Y → ℝ) :
    rectDisc ΘY ΘX (fun y x => f x y) = rectDisc ΘX ΘY f := by
  refine le_antisymm
    (rectDisc_le_of_all _ _ _ fun B A => ?_) (rectDisc_le_of_all _ _ _ fun A B => ?_)
  · have h : (∑ y ∈ B, ∑ x ∈ A, ΘY y * ΘX x * f x y) =
        ∑ x ∈ A, ∑ y ∈ B, ΘX x * ΘY y * f x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h]
    exact abs_sum_rect_le_rectDisc ΘX ΘY f A B
  · have h : (∑ x ∈ A, ∑ y ∈ B, ΘX x * ΘY y * f x y) =
        ∑ y ∈ B, ∑ x ∈ A, ΘY y * ΘX x * f x y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    rw [h]
    exact abs_sum_rect_le_rectDisc ΘY ΘX (fun y x => f x y) B A

/-- **`Lemma 5.19` (`lem5_19_typical_cond`, RatioBound version):**
For a joint distribution `J` on `X × Y` satisfying `RatioBound J (pairDist Θ₁ Θ₂) (2 ^ C₀)` and
any real `C`, the set `good := {y | 0 < margSnd J y ∧ 2^(-C) * Θ₂ y ≤ margSnd J y}` leaves bad
`margSnd J`-mass at most `2^(-C)`, and every `y ∈ good` induces `RatioBound (condFst J y) Θ₁ (2^(C₀ + C))`. -/
theorem lem5_19_typical_cond {X Y : Type} [Fintype X] [Fintype Y]
    {J : X × Y → ℝ} {Θ₁ : X → ℝ} {Θ₂ : Y → ℝ}
    (hJ : IsDist J) (h1 : IsDist Θ₁) (h2 : IsDist Θ₂) {C₀ : ℝ}
    (hRB : RatioBound J (pairDist Θ₁ Θ₂) ((2 : ℝ) ^ C₀)) (C : ℝ) :
    let good : Finset Y := Finset.univ.filter fun y =>
      0 < margSnd J y ∧ (2 : ℝ) ^ (-C) * Θ₂ y ≤ margSnd J y
    (∑ y ∈ Finset.univ \ good, margSnd J y ≤ (2 : ℝ) ^ (-C)) ∧
    (1 - (2 : ℝ) ^ (-C) ≤ ∑ y ∈ good, margSnd J y) ∧
    ∀ y ∈ good, 0 < margSnd J y ∧ IsDist (condFst J y) ∧
      RatioBound (condFst J y) Θ₁ ((2 : ℝ) ^ (C₀ + C)) := by
  intro good
  have hbad : ∑ y ∈ Finset.univ \ good, margSnd J y ≤ (2 : ℝ) ^ (-C) := by
    have hpt : ∀ y ∈ Finset.univ \ good, margSnd J y ≤ (2 : ℝ) ^ (-C) * Θ₂ y := by
      intro y hy
      have hnot : ¬(0 < margSnd J y ∧ (2 : ℝ) ^ (-C) * Θ₂ y ≤ margSnd J y) :=
        fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hm_nn : 0 ≤ margSnd J y := (isDist_margSnd hJ).nonneg y
      rcases hm_nn.eq_or_lt with hm0 | hmpos
      · rw [← hm0]
        exact mul_nonneg (by positivity) (h2.nonneg y)
      · exact le_of_not_ge fun hge => hnot ⟨hmpos, hge⟩
    calc ∑ y ∈ Finset.univ \ good, margSnd J y
        ≤ ∑ y ∈ Finset.univ \ good, (2 : ℝ) ^ (-C) * Θ₂ y := Finset.sum_le_sum hpt
      _ ≤ ∑ y : Y, (2 : ℝ) ^ (-C) * Θ₂ y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
            mul_nonneg (by positivity) (h2.nonneg y)
      _ = (2 : ℝ) ^ (-C) * ∑ y : Y, Θ₂ y := (Finset.mul_sum _ _ _).symm
      _ = (2 : ℝ) ^ (-C) := by rw [h2.sum_eq_one, mul_one]
  have hgood : 1 - (2 : ℝ) ^ (-C) ≤ ∑ y ∈ good, margSnd J y := by
    have hsplit : (∑ y ∈ good, margSnd J y) + (∑ y ∈ Finset.univ \ good, margSnd J y) =
        ∑ y : Y, margSnd J y :=
      Finset.sum_add_sum_compl good (margSnd J)
    rw [(isDist_margSnd hJ).sum_eq_one] at hsplit
    linarith
  refine ⟨hbad, hgood, fun y hy => ?_⟩
  have hy_pos : 0 < margSnd J y := (Finset.mem_filter.mp hy).2.1
  have hy_ge : (2 : ℝ) ^ (-C) * Θ₂ y ≤ margSnd J y := (Finset.mem_filter.mp hy).2.2
  have ⟨hc, _⟩ := condFst_isDist_and_ratioBound hJ hy_pos
  refine ⟨hy_pos, hc, hc.nonneg, h1.nonneg, fun x => ?_⟩
  rcases (h2.nonneg y).eq_or_lt with h0 | hΘ₂_pos
  · have hJ_le := hRB.2.2 (x, y)
    unfold pairDist at hJ_le
    rw [← h0, mul_zero, mul_zero] at hJ_le
    have hJ0 : J (x, y) = 0 := le_antisymm hJ_le (hJ.nonneg (x, y))
    have hcf0 : condFst J y x = 0 := by
      unfold condFst
      simp [hy_pos, hJ0]
    rw [hcf0]
    exact mul_nonneg (by positivity) (h1.nonneg x)
  · have hpow_eq : (2 : ℝ) ^ C₀ / (2 : ℝ) ^ (-C) = (2 : ℝ) ^ (C₀ + C) := by
      rw [Real.rpow_neg (by norm_num), div_inv_eq_mul, ← Real.rpow_add (by norm_num)]
    have hcf_eq : condFst J y x = J (x, y) / margSnd J y := by
      unfold condFst; simp [hy_pos]
    rw [hcf_eq]
    have hJ_le : J (x, y) ≤ (2 : ℝ) ^ C₀ * (Θ₁ x * Θ₂ y) := hRB.2.2 (x, y)
    have hden_pos : 0 < (2 : ℝ) ^ (-C) * Θ₂ y := mul_pos (by positivity) hΘ₂_pos
    calc J (x, y) / margSnd J y
        ≤ ((2 : ℝ) ^ C₀ * (Θ₁ x * Θ₂ y)) / margSnd J y :=
          div_le_div_of_nonneg_right hJ_le hy_pos.le
      _ ≤ ((2 : ℝ) ^ C₀ * (Θ₁ x * Θ₂ y)) / ((2 : ℝ) ^ (-C) * Θ₂ y) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (by positivity) (mul_nonneg (h1.nonneg x) hΘ₂_pos.le))
            hden_pos hy_ge
      _ = ((2 : ℝ) ^ C₀ / (2 : ℝ) ^ (-C)) * Θ₁ x := by
          field_simp [hΘ₂_pos.ne']
      _ = (2 : ℝ) ^ (C₀ + C) * Θ₁ x := by rw [hpow_eq]

/-- **`Lemma 5.19` (`lem5_19_typical_cond_maxDiv`, `D_∞` statement):**
If `D_∞(J ‖ Θ₁ × Θ₂) ≤ C₀`, then with `margSnd J`-probability at least `1 - 2^(-C)`,
`D_∞(J_{X | Y=y} ‖ Θ₁) ≤ C₀ + C`. -/
theorem lem5_19_typical_cond_maxDiv {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {J : X × Y → ℝ} {Θ₁ : X → ℝ} {Θ₂ : Y → ℝ}
    (hJ : IsDist J) (h1 : IsDist Θ₁) (h2 : IsDist Θ₂) (hac : AbsCont J (pairDist Θ₁ Θ₂))
    {C₀ : ℝ} (hdiv : maxDiv J (pairDist Θ₁ Θ₂) ≤ C₀) (C : ℝ) :
    1 - (2 : ℝ) ^ (-C) ≤ ∑ y : Y,
      if 0 < margSnd J y ∧ maxDiv (condFst J y) Θ₁ ≤ C₀ + C then margSnd J y else 0 := by
  have hRB := (maxDiv_le_iff_ratioBound hJ (isDist_pairDist h1 h2) hac C₀).mp hdiv
  obtain ⟨_, hgood, hcond⟩ := lem5_19_typical_cond hJ h1 h2 hRB C
  refine le_trans hgood ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ =>
    (isDist_margSnd hJ).nonneg y
  obtain ⟨hy_pos, hc, hrb_y⟩ := hcond y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_pos,
    (maxDiv_le_iff_ratioBound hc h1 hrb_y.absCont (C₀ + C)).mpr hrb_y⟩

-- Shared helper expressing `J (x₁, x₂)` via `margSnd J x₂ * condFst J x₂ x₁`.
private theorem joint_eq_margSnd_mul_condFst {X Z : Type} [Fintype X] [Fintype Z]
    {J : X × Z → ℝ} (hJ : IsDist J) (x : X) (z : Z) :
    J (x, z) = margSnd J z * condFst J z x := by
  by_cases hz : 0 < margSnd J z
  · unfold condFst
    simp only [hz, ↓reduceIte]
    exact (mul_div_cancel₀ _ hz.ne').symm
  · have hm_nn := (isDist_margSnd hJ).nonneg z
    have hm0 : margSnd J z = 0 := le_antisymm (not_lt.mp hz) hm_nn
    have hle : J (x, z) ≤ margSnd J z := by
      unfold margSnd
      exact Finset.single_le_sum (fun x' _ => hJ.nonneg (x', z)) (Finset.mem_univ x)
    have hJ0 : J (x, z) = 0 := le_antisymm (hm0 ▸ hle) (hJ.nonneg (x, z))
    rw [hJ0, hm0, zero_mul]

/-- **`Lemma 5.17` (`lem5_17_decoupled_pairwise_product`):**
For independent distributions `J_X` on `X × X` (`RatioBound` `2^C_X` vs `Θ_X ⊗ Θ_X`) and
`J_Y` on `Y × Y` (`RatioBound` `2^C_Y` vs `Θ_Y ⊗ Θ_Y`), bounded `|f| ≤ 1`, and any real `C`:
`|𝔼[f(X₁, Y₁) f(X₂, Y₂)]| ≤ 2^(C_X + C_Y + 2C) * Disc_Θ(f) + 2 * 2^(-C)`. -/
theorem lem5_17_decoupled_pairwise_product {X Y : Type} [Fintype X] [Fintype Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} {JX : X × X → ℝ} {JY : Y × Y → ℝ}
    (hΘX : IsDist ΘX) (hΘY : IsDist ΘY) (hJX : IsDist JX) (hJY : IsDist JY)
    {CX CY : ℝ}
    (hRBX : RatioBound JX (pairDist ΘX ΘX) ((2 : ℝ) ^ CX))
    (hRBY : RatioBound JY (pairDist ΘY ΘY) ((2 : ℝ) ^ CY))
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) (C : ℝ) :
    |∑ x12 : X × X, ∑ y12 : Y × Y, JX x12 * JY y12 * (f x12.1 y12.1 * f x12.2 y12.2)| ≤
      (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C) := by
  obtain ⟨hbadX, _, hgoodX⟩ := lem5_19_typical_cond hJX hΘX hΘX hRBX C
  obtain ⟨hbadY, _, hgoodY⟩ := lem5_19_typical_cond hJY hΘY hΘY hRBY C
  let GX : Finset X :=
    Finset.univ.filter fun x => 0 < margSnd JX x ∧ (2 : ℝ) ^ (-C) * ΘX x ≤ margSnd JX x
  let GY : Finset Y :=
    Finset.univ.filter fun y => 0 < margSnd JY y ∧ (2 : ℝ) ^ (-C) * ΘY y ≤ margSnd JY y
  have hsum_eq :
      (∑ x12 : X × X, ∑ y12 : Y × Y, JX x12 * JY y12 * (f x12.1 y12.1 * f x12.2 y12.2)) =
      ∑ x2 : X, ∑ y2 : Y,
        ∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2 := by
    have hp : (∑ x12 : X × X, ∑ y12 : Y × Y,
          JX x12 * JY y12 * (f x12.1 y12.1 * f x12.2 y12.2)) =
        ∑ x1 : X, ∑ x2 : X, ∑ y1 : Y, ∑ y2 : Y,
          JX (x1, x2) * JY (y1, y2) * (f x1 y1 * f x2 y2) := by
      calc (∑ x12 : X × X, ∑ y12 : Y × Y, JX x12 * JY y12 * (f x12.1 y12.1 * f x12.2 y12.2))
          = ∑ x1 : X, ∑ x2 : X, ∑ y12 : Y × Y,
              JX (x1, x2) * JY y12 * (f x1 y12.1 * f x2 y12.2) := by
            rw [Fintype.sum_prod_type]
        _ = ∑ x1 : X, ∑ x2 : X, ∑ y1 : Y, ∑ y2 : Y,
              JX (x1, x2) * JY (y1, y2) * (f x1 y1 * f x2 y2) := by
            refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
            exact Fintype.sum_prod_type (f := fun y12 : Y × Y =>
              JX (x1, x2) * JY y12 * (f x1 y12.1 * f x2 y12.2))
    rw [hp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x2 _ => ?_
    have hsw : ∀ x1 : X, (∑ y1 : Y, ∑ y2 : Y, JX (x1, x2) * JY (y1, y2) *
        (f x1 y1 * f x2 y2)) =
        ∑ y2 : Y, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * (f x1 y1 * f x2 y2) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x1 _ =>
      Finset.sum_congr rfl fun y1 _ => by ring
  rw [hsum_eq]
  have hpt : ∀ (x2 : X) (y2 : Y),
      |∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2| ≤
        (if x2 ∈ GX ∧ y2 ∈ GY then
          margSnd JX x2 * margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f)
        else 0) +
        (if x2 ∉ GX then margSnd JX x2 * margSnd JY y2 else 0) +
        (if y2 ∉ GY then margSnd JX x2 * margSnd JY y2 else 0) := by
    intro x2 y2
    have h12_nn : 0 ≤ margSnd JX x2 * margSnd JY y2 :=
      mul_nonneg ((isDist_margSnd hJX).nonneg x2) ((isDist_margSnd hJY).nonneg y2)
    by_cases hxG : x2 ∈ GX <;> by_cases hyG : y2 ∈ GY
    · have ⟨_, _, hrb1⟩ := hgoodX x2 hxG
      have ⟨_, _, hrb2⟩ := hgoodY y2 hyG
      have hfac : (∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2) =
          margSnd JX x2 * margSnd JY y2 * f x2 y2 *
            (∑ x1 : X, ∑ y1 : Y, condFst JX x2 x1 * condFst JY y2 y1 * f x1 y1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [joint_eq_margSnd_mul_condFst hJX x1 x2, joint_eq_margSnd_mul_condFst hJY y1 y2]
        ring
      have hdisc := lem5_11_ratioBound_discrepancy hrb1 hrb2 (by positivity) (by positivity) f
      have hpow : (2 : ℝ) ^ (CX + C) * (2 : ℝ) ^ (CY + C) = (2 : ℝ) ^ (CX + CY + 2 * C) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hbd : |∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2| ≤
          margSnd JX x2 * margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f) := by
        rw [hfac, abs_mul, abs_mul, abs_of_nonneg h12_nn]
        calc margSnd JX x2 * margSnd JY y2 * |f x2 y2| *
              |∑ x1 : X, ∑ y1 : Y, condFst JX x2 x1 * condFst JY y2 y1 * f x1 y1|
            ≤ margSnd JX x2 * margSnd JY y2 * 1 *
                ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hf x2 y2) h12_nn)
                (hpow ▸ hdisc) (abs_nonneg _) (mul_nonneg h12_nn (by norm_num))
          _ = _ := by ring
      simpa [hxG, hyG] using hbd
    all_goals
      have htriv : |∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2| ≤
          margSnd JX x2 * margSnd JY y2 := by
        calc |∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2|
            ≤ ∑ x1 : X, |∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x1 : X, ∑ y1 : Y, |JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2| :=
              Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) := by
              refine Finset.sum_le_sum fun x1 _ => Finset.sum_le_sum fun y1 _ => ?_
              have hnn : 0 ≤ JX (x1, x2) * JY (y1, y2) :=
                mul_nonneg (hJX.nonneg _) (hJY.nonneg _)
              rw [abs_mul, abs_mul, abs_of_nonneg hnn]
              calc JX (x1, x2) * JY (y1, y2) * |f x1 y1| * |f x2 y2|
                  ≤ JX (x1, x2) * JY (y1, y2) * 1 * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (hf x1 y1) hnn) (hf x2 y2)
                      (abs_nonneg _) (mul_nonneg hnn (by norm_num))
                _ = JX (x1, x2) * JY (y1, y2) := by ring
          _ = margSnd JX x2 * margSnd JY y2 := by
              unfold margSnd
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x1 _ => (Finset.mul_sum _ _ _).symm
      simp [hxG, hyG]
      linarith
  have h1 : |∑ x2 : X, ∑ y2 : Y, ∑ x1 : X, ∑ y1 : Y,
      JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2| ≤
      ∑ x2 : X, ∑ y2 : Y,
        |∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2| :=
    le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  have h2 : ∑ x2 : X, ∑ y2 : Y,
      |∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2| ≤
      (∑ x2 : X, ∑ y2 : Y, if x2 ∈ GX ∧ y2 ∈ GY then
          margSnd JX x2 * margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f)
        else 0) +
      (∑ x2 : X, ∑ y2 : Y, if x2 ∉ GX then margSnd JX x2 * margSnd JY y2 else 0) +
      (∑ x2 : X, ∑ y2 : Y, if y2 ∉ GY then margSnd JX x2 * margSnd JY y2 else 0) := by
    calc ∑ x2 : X, ∑ y2 : Y, |∑ x1 : X, ∑ y1 : Y, JX (x1, x2) * JY (y1, y2) * f x1 y1 * f x2 y2|
        ≤ ∑ x2 : X, ∑ y2 : Y, ((if x2 ∈ GX ∧ y2 ∈ GY then
            margSnd JX x2 * margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f)
          else 0) +
          (if x2 ∉ GX then margSnd JX x2 * margSnd JY y2 else 0) +
          (if y2 ∉ GY then margSnd JX x2 * margSnd JY y2 else 0)) :=
          Finset.sum_le_sum fun x2 _ => Finset.sum_le_sum fun y2 _ => hpt x2 y2
      _ = _ := by simp_rw [Finset.sum_add_distrib]
  have hm1 : (∑ x2 : X, ∑ y2 : Y, if x2 ∈ GX ∧ y2 ∈ GY then
      margSnd JX x2 * margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f) else 0) ≤
      (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f := by
    have hdisc_nn : 0 ≤ (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f :=
      mul_nonneg (by positivity) (rectDisc_nonneg ΘX ΘY f)
    calc (∑ x2 : X, ∑ y2 : Y, if x2 ∈ GX ∧ y2 ∈ GY then
          margSnd JX x2 * margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f) else 0)
        ≤ ∑ x2 : X, ∑ y2 : Y,
            margSnd JX x2 * margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f) := by
          refine Finset.sum_le_sum fun x2 _ => Finset.sum_le_sum fun y2 _ => ?_
          split_ifs
          · exact le_refl _
          · exact mul_nonneg
              (mul_nonneg ((isDist_margSnd hJX).nonneg x2) ((isDist_margSnd hJY).nonneg y2))
              hdisc_nn
      _ = (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, (isDist_margSnd hJY).sum_eq_one, mul_one,
            (isDist_margSnd hJX).sum_eq_one, one_mul]
  have hm2 : (∑ x2 : X, ∑ y2 : Y, if x2 ∉ GX then margSnd JX x2 * margSnd JY y2 else 0) ≤
      (2 : ℝ) ^ (-C) := by
    have hsplit : ∀ x2 : X, (∑ y2 : Y, if x2 ∉ GX then margSnd JX x2 * margSnd JY y2 else 0) =
        if x2 ∉ GX then margSnd JX x2 else 0 := fun x2 => by
      by_cases hx : x2 ∉ GX
      · simp [hx, ← Finset.mul_sum, (isDist_margSnd hJY).sum_eq_one]
      · simp [hx]
    simp_rw [hsplit]
    rw [← Finset.sum_filter]
    have hf_eq : Finset.univ.filter (fun x2 : X => x2 ∉ GX) = Finset.univ \ GX := by
      ext x; simp
    rw [hf_eq]
    exact hbadX
  have hm3 : (∑ x2 : X, ∑ y2 : Y, if y2 ∉ GY then margSnd JX x2 * margSnd JY y2 else 0) ≤
      (2 : ℝ) ^ (-C) := by
    rw [Finset.sum_comm]
    have hsplit : ∀ y2 : Y, (∑ x2 : X, if y2 ∉ GY then margSnd JX x2 * margSnd JY y2 else 0) =
        if y2 ∉ GY then margSnd JY y2 else 0 := fun y2 => by
      by_cases hy : y2 ∉ GY
      · simp [hy, ← Finset.sum_mul, (isDist_margSnd hJX).sum_eq_one]
      · simp [hy]
    simp_rw [hsplit]
    rw [← Finset.sum_filter]
    have hf_eq : Finset.univ.filter (fun y2 : Y => y2 ∉ GY) = Finset.univ \ GY := by
      ext y; simp
    rw [hf_eq]
    exact hbadY
  linarith

/-- **`Lemma 5.17` (`D_∞` version):** restates `lem5_17_decoupled_pairwise_product` using `maxDiv`. -/
theorem lem5_17_decoupled_pairwise_product_maxDiv {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} {JX : X × X → ℝ} {JY : Y × Y → ℝ}
    (hΘX : IsDist ΘX) (hΘY : IsDist ΘY) (hJX : IsDist JX) (hJY : IsDist JY)
    (hacX : AbsCont JX (pairDist ΘX ΘX)) (hacY : AbsCont JY (pairDist ΘY ΘY))
    {CX CY : ℝ}
    (hdivX : maxDiv JX (pairDist ΘX ΘX) ≤ CX) (hdivY : maxDiv JY (pairDist ΘY ΘY) ≤ CY)
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) (C : ℝ) :
    |∑ x12 : X × X, ∑ y12 : Y × Y, JX x12 * JY y12 * (f x12.1 y12.1 * f x12.2 y12.2)| ≤
      (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C) :=
  lem5_17_decoupled_pairwise_product hΘX hΘY hJX hJY
    ((maxDiv_le_iff_ratioBound hJX (isDist_pairDist hΘX hΘX) hacX CX).mp hdivX)
    ((maxDiv_le_iff_ratioBound hJY (isDist_pairDist hΘY hΘY) hacY CY).mp hdivY)
    f hf C

-- Uniform 1-bin helper for `lem5_18_mixed_pair_product`: here `QY` is already `condFst JY y2`,
-- whose `RatioBound` exponent is `CY_cond = CY + C`, yielding `CX + CY_cond + C` identically.
private theorem mixed_pair_bin_bound {X Y : Type} [Fintype X] [Fintype Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} {PX : X → ℝ} {QY : Y → ℝ}
    (hPX : IsDist PX) (hQY : IsDist QY) {CX CY_cond C : ℝ}
    (hRBX : RatioBound PX ΘX ((2 : ℝ) ^ CX)) (hRBY : RatioBound QY ΘY ((2 : ℝ) ^ CY_cond))
    (f : X → Y → ℝ) (hf : ∀ x y, |f x y| ≤ 1) (y2 : Y) (S : Finset X) (σ : ℝ) (hσ : |σ| = 1)
    (hS : ∀ x ∈ S, f x y2 = σ) :
    |∑ x ∈ S, ∑ y1 : Y, PX x * QY y1 * f x y1 * f x y2| ≤
      distMass PX S * ((2 : ℝ) ^ (CX + CY_cond + C) * rectDisc ΘX ΘY f) + (2 : ℝ) ^ (-C) := by
  have hm_nn : 0 ≤ distMass PX S := Finset.sum_nonneg fun x _ => hPX.nonneg x
  by_cases hlt : distMass PX S < (2 : ℝ) ^ (-C)
  · have hdisc_nn : 0 ≤ (2 : ℝ) ^ (CX + CY_cond + C) * rectDisc ΘX ΘY f :=
      mul_nonneg (by positivity) (rectDisc_nonneg ΘX ΘY f)
    calc |∑ x ∈ S, ∑ y1 : Y, PX x * QY y1 * f x y1 * f x y2|
        ≤ ∑ x ∈ S, |∑ y1 : Y, PX x * QY y1 * f x y1 * f x y2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ S, ∑ y1 : Y, |PX x * QY y1 * f x y1 * f x y2| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ S, ∑ y1 : Y, PX x * QY y1 := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y1 _ => ?_
          have hnn : 0 ≤ PX x * QY y1 := mul_nonneg (hPX.nonneg x) (hQY.nonneg y1)
          rw [abs_mul, abs_mul, abs_of_nonneg hnn, hS x hx, hσ, mul_one]
          exact mul_le_of_le_one_right hnn (hf x y1)
      _ = distMass PX S := by
          unfold distMass
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, hQY.sum_eq_one, mul_one]
      _ ≤ (2 : ℝ) ^ (-C) := hlt.le
      _ ≤ distMass PX S * ((2 : ℝ) ^ (CX + CY_cond + C) * rectDisc ΘX ΘY f) + (2 : ℝ) ^ (-C) :=
          le_add_of_nonneg_left (mul_nonneg hm_nn hdisc_nn)
  · push Not at hlt
    have hm_pos : 0 < distMass PX S := lt_of_lt_of_le (by positivity) hlt
    have ⟨hcS, hrbS⟩ := condDistOn_isDist_and_ratioBound hPX hm_pos
    have hrb_X : RatioBound (condDistOn PX S) ΘX ((2 : ℝ) ^ (CX + C)) := by
      refine ⟨hcS.nonneg, hRBX.2.1, fun x => ?_⟩
      have hpow : ((2 : ℝ) ^ CX) / (2 : ℝ) ^ (-C) = (2 : ℝ) ^ (CX + C) := by
        rw [Real.rpow_neg (by norm_num), div_inv_eq_mul, ← Real.rpow_add (by norm_num)]
      have h1 : condDistOn PX S x ≤ (1 / distMass PX S) * PX x := hrbS.2.2 x
      have h2 : PX x ≤ (2 : ℝ) ^ CX * ΘX x := hRBX.2.2 x
      have h3 : (1 / distMass PX S) * ((2 : ℝ) ^ CX * ΘX x) ≤
          (1 / (2 : ℝ) ^ (-C)) * ((2 : ℝ) ^ CX * ΘX x) :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hlt)
          (mul_nonneg (by positivity) (hRBX.2.1 x))
      calc condDistOn PX S x ≤ (1 / distMass PX S) * PX x := h1
        _ ≤ (1 / distMass PX S) * ((2 : ℝ) ^ CX * ΘX x) :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one hm_pos.le)
        _ ≤ (1 / (2 : ℝ) ^ (-C)) * ((2 : ℝ) ^ CX * ΘX x) := h3
        _ = (2 : ℝ) ^ (CX + C) * ΘX x := by rw [← hpow]; ring
    have hfac : (∑ x ∈ S, ∑ y1 : Y, PX x * QY y1 * f x y1 * f x y2) =
        distMass PX S * σ * ∑ x : X, ∑ y1 : Y, condDistOn PX S x * QY y1 * f x y1 := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by
        have h0 : condDistOn PX S x = 0 := by unfold condDistOn; simp [hx]
        simp_rw [h0, zero_mul, Finset.sum_const_zero, mul_zero])]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y1 _ => ?_
      have hc_eq : condDistOn PX S x = PX x / distMass PX S := by
        unfold condDistOn; simp [hx, hm_pos]
      rw [hc_eq, hS x hx]
      field_simp [hm_pos.ne']
    have hdisc := lem5_11_ratioBound_discrepancy hrb_X hRBY (by positivity) (by positivity) f
    have hpow2 : (2 : ℝ) ^ (CX + C) * (2 : ℝ) ^ CY_cond = (2 : ℝ) ^ (CX + CY_cond + C) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hbd : |∑ x ∈ S, ∑ y1 : Y, PX x * QY y1 * f x y1 * f x y2| ≤
        distMass PX S * ((2 : ℝ) ^ (CX + CY_cond + C) * rectDisc ΘX ΘY f) := by
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg hm_nn, hσ, mul_one]
      exact mul_le_mul_of_nonneg_left (hpow2 ▸ hdisc) hm_nn
    exact le_add_of_le_of_nonneg hbd (by positivity)

/-- **`Lemma 5.18` (`lem5_18_mixed_pair_product`, `[GMRSW25-E6]`):**
For independent `P_X` (`RatioBound` `2^C_X` vs `Θ_X`) and `J_Y` on `Y × Y` (`RatioBound` `2^C_Y`
vs `Θ_Y ⊗ Θ_Y`), `f : X → Y → {-1, 1}`, and any real `C`:
`|𝔼[f(X, Y₁) f(X, Y₂)]| ≤ 2^(C_X + C_Y + 2C) * Disc_Θ(f) + 3 * 2^(-C)`
(holds unconditionally even when `C < 1`, with zero `2^(3k+3C+1)` typo). -/
theorem lem5_18_mixed_pair_product {X Y : Type} [Fintype X] [Fintype Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} {PX : X → ℝ} {JY : Y × Y → ℝ}
    (_hΘX : IsDist ΘX) (hΘY : IsDist ΘY) (hPX : IsDist PX) (hJY : IsDist JY)
    {CX CY : ℝ}
    (hRBX : RatioBound PX ΘX ((2 : ℝ) ^ CX))
    (hRBY : RatioBound JY (pairDist ΘY ΘY) ((2 : ℝ) ^ CY))
    (f : X → Y → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (C : ℝ) :
    |∑ x : X, ∑ y12 : Y × Y, PX x * JY y12 * (f x y12.1 * f x y12.2)| ≤
      (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 3 * (2 : ℝ) ^ (-C) := by
  have hf_abs : ∀ x y, |f x y| ≤ 1 := fun x y => by
    rcases hf x y with h | h <;> rw [h] <;> norm_num
  obtain ⟨hbadY, _, hgoodY⟩ := lem5_19_typical_cond hJY hΘY hΘY hRBY C
  let GY : Finset Y :=
    Finset.univ.filter fun y => 0 < margSnd JY y ∧ (2 : ℝ) ^ (-C) * ΘY y ≤ margSnd JY y
  have hsum_eq : (∑ x : X, ∑ y12 : Y × Y, PX x * JY y12 * (f x y12.1 * f x y12.2)) =
      ∑ y2 : Y, ∑ x : X, ∑ y1 : Y, PX x * JY (y1, y2) * f x y1 * f x y2 := by
    simp_rw [Fintype.sum_prod_type]
    have hsw : ∀ x : X, (∑ y1 : Y, ∑ y2 : Y, PX x * JY (y1, y2) * (f x y1 * f x y2)) =
        ∑ y2 : Y, ∑ y1 : Y, PX x * JY (y1, y2) * (f x y1 * f x y2) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y1 _ => by ring
  rw [hsum_eq]
  have hpt : ∀ y2 : Y,
      |∑ x : X, ∑ y1 : Y, PX x * JY (y1, y2) * f x y1 * f x y2| ≤
        (if y2 ∈ GY then
          margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C))
        else margSnd JY y2) := by
    intro y2
    by_cases hyG : y2 ∈ GY
    · simp only [hyG, ↓reduceIte]
      have ⟨_, hcY, hrbY_c⟩ := hgoodY y2 hyG
      have hfac : (∑ x : X, ∑ y1 : Y, PX x * JY (y1, y2) * f x y1 * f x y2) =
          margSnd JY y2 * ∑ x : X, ∑ y1 : Y, PX x * condFst JY y2 y1 * f x y1 * f x y2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [joint_eq_margSnd_mul_condFst hJY y1 y2]
        ring
      let Spos := (Finset.univ : Finset X).filter fun x => f x y2 = 1
      let Sneg := (Finset.univ : Finset X).filter fun x => ¬(f x y2 = 1)
      have hbin_split : (∑ x : X, ∑ y1 : Y, PX x * condFst JY y2 y1 * f x y1 * f x y2) =
          (∑ x ∈ Spos, ∑ y1 : Y, PX x * condFst JY y2 y1 * f x y1 * f x y2) +
          (∑ x ∈ Sneg, ∑ y1 : Y, PX x * condFst JY y2 y1 * f x y1 * f x y2) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => f x y2 = 1)
          (fun x => ∑ y1 : Y, PX x * condFst JY y2 y1 * f x y1 * f x y2)).symm
      have hb1 := mixed_pair_bin_bound hPX hcY hRBX hrbY_c f hf_abs y2 Spos 1 (by norm_num)
        (C := C) fun x hx => (Finset.mem_filter.mp hx).2
      have hb2 := mixed_pair_bin_bound hPX hcY hRBX hrbY_c f hf_abs y2 Sneg (-1) (by norm_num)
        (C := C) fun x hx => (hf x y2).resolve_left (Finset.mem_filter.mp hx).2
      have hmass_sum : distMass PX Spos + distMass PX Sneg = 1 := by
        unfold distMass Spos Sneg
        rw [Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => f x y2 = 1) PX]
        exact hPX.sum_eq_one
      have hexp : CX + (CY + C) + C = CX + CY + 2 * C := by ring
      have hsum_bd : |∑ x : X, ∑ y1 : Y, PX x * condFst JY y2 y1 * f x y1 * f x y2| ≤
          (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C) := by
        rw [hbin_split]
        calc |(∑ x ∈ Spos, _) + (∑ x ∈ Sneg, _)|
            ≤ |∑ x ∈ Spos, _| + |∑ x ∈ Sneg, _| := abs_add_le _ _
          _ ≤ (distMass PX Spos * ((2 : ℝ) ^ (CX + (CY + C) + C) * rectDisc ΘX ΘY f) +
                (2 : ℝ) ^ (-C)) +
              (distMass PX Sneg * ((2 : ℝ) ^ (CX + (CY + C) + C) * rectDisc ΘX ΘY f) +
                (2 : ℝ) ^ (-C)) := add_le_add hb1 hb2
          _ = (distMass PX Spos + distMass PX Sneg) *
                ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f) + 2 * (2 : ℝ) ^ (-C) := by
              rw [hexp]; ring
          _ = (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C) := by
              rw [hmass_sum, one_mul]
      rw [hfac, abs_mul, abs_of_nonneg ((isDist_margSnd hJY).nonneg y2)]
      exact mul_le_mul_of_nonneg_left hsum_bd ((isDist_margSnd hJY).nonneg y2)
    · simp only [hyG, ↓reduceIte]
      calc |∑ x : X, ∑ y1 : Y, PX x * JY (y1, y2) * f x y1 * f x y2|
          ≤ ∑ x : X, |∑ y1 : Y, PX x * JY (y1, y2) * f x y1 * f x y2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : X, ∑ y1 : Y, |PX x * JY (y1, y2) * f x y1 * f x y2| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : X, ∑ y1 : Y, PX x * JY (y1, y2) := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y1 _ => ?_
            have hnn : 0 ≤ PX x * JY (y1, y2) := mul_nonneg (hPX.nonneg x) (hJY.nonneg _)
            rw [abs_mul, abs_mul, abs_of_nonneg hnn]
            calc PX x * JY (y1, y2) * |f x y1| * |f x y2|
                ≤ PX x * JY (y1, y2) * 1 * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hf_abs x y1) hnn) (hf_abs x y2)
                    (abs_nonneg _) (mul_nonneg hnn (by norm_num))
              _ = PX x * JY (y1, y2) := by ring
        _ = margSnd JY y2 := by
            unfold margSnd
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul, hPX.sum_eq_one, one_mul]
  have htot_g : ∑ y2 ∈ GY, margSnd JY y2 ≤ 1 := by
    rw [← (isDist_margSnd hJY).sum_eq_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
      (isDist_margSnd hJY).nonneg y
  have hb_nn : 0 ≤ (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C) := by
    have := rectDisc_nonneg ΘX ΘY f
    positivity
  calc |∑ y2 : Y, ∑ x : X, ∑ y1 : Y, PX x * JY (y1, y2) * f x y1 * f x y2|
      ≤ ∑ y2 : Y, |∑ x : X, ∑ y1 : Y, PX x * JY (y1, y2) * f x y1 * f x y2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y2 : Y, (if y2 ∈ GY then
          margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C))
        else margSnd JY y2) := Finset.sum_le_sum fun y2 _ => hpt y2
    _ = (∑ y2 ∈ GY, margSnd JY y2) *
          ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C)) +
        (∑ y2 ∈ Finset.univ \ GY, margSnd JY y2) := by
        rw [← Finset.sum_add_sum_compl GY (fun y2 =>
          if y2 ∈ GY then
            margSnd JY y2 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C))
          else margSnd JY y2)]
        congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y2 hy2 => by simp [hy2]
        · refine Finset.sum_congr rfl fun y2 hy2 => ?_
          have hnot : y2 ∉ GY := (Finset.mem_sdiff.mp hy2).2
          simp [hnot]
    _ ≤ 1 * ((2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C)) +
          (2 : ℝ) ^ (-C) :=
        add_le_add (mul_le_mul_of_nonneg_right htot_g hb_nn) hbadY
    _ = (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 3 * (2 : ℝ) ^ (-C) := by ring

/-- **`Lemma 5.18` (`3k + 2C` CBD specialization):**
Specializes `lem5_18_mixed_pair_product` to `C_X = k`, `C_Y = 2k`, giving
`2^(3k + 2C) * Disc_Θ(f) + 3 * 2^(-C)`. -/
theorem lem5_18_mixed_pair_product_cbd {X Y : Type} [Fintype X] [Fintype Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} {PX : X → ℝ} {JY : Y × Y → ℝ}
    (hΘX : IsDist ΘX) (hΘY : IsDist ΘY) (hPX : IsDist PX) (hJY : IsDist JY)
    {k : ℝ} (hRBX : RatioBound PX ΘX ((2 : ℝ) ^ k))
    (hRBY : RatioBound JY (pairDist ΘY ΘY) ((2 : ℝ) ^ (2 * k)))
    (f : X → Y → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (C : ℝ) :
    |∑ x : X, ∑ y12 : Y × Y, PX x * JY y12 * (f x y12.1 * f x y12.2)| ≤
      (2 : ℝ) ^ (3 * k + 2 * C) * rectDisc ΘX ΘY f + 3 * (2 : ℝ) ^ (-C) := by
  simpa [show k + 2 * k + 2 * C = 3 * k + 2 * C by ring] using
    lem5_18_mixed_pair_product hΘX hΘY hPX hJY hRBX hRBY f hf C

/-- **`Lemma 5.18` (`D_∞` version):** restates `lem5_18_mixed_pair_product` using `maxDiv`. -/
theorem lem5_18_mixed_pair_product_maxDiv {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} {PX : X → ℝ} {JY : Y × Y → ℝ}
    (hΘX : IsDist ΘX) (hΘY : IsDist ΘY) (hPX : IsDist PX) (hJY : IsDist JY)
    (hacX : AbsCont PX ΘX) (hacY : AbsCont JY (pairDist ΘY ΘY))
    {CX CY : ℝ} (hdivX : maxDiv PX ΘX ≤ CX) (hdivY : maxDiv JY (pairDist ΘY ΘY) ≤ CY)
    (f : X → Y → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (C : ℝ) :
    |∑ x : X, ∑ y12 : Y × Y, PX x * JY y12 * (f x y12.1 * f x y12.2)| ≤
      (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 3 * (2 : ℝ) ^ (-C) :=
  lem5_18_mixed_pair_product hΘX hΘY hPX hJY
    ((maxDiv_le_iff_ratioBound hPX hΘX hacX CX).mp hdivX)
    ((maxDiv_le_iff_ratioBound hJY (isDist_pairDist hΘY hΘY) hacY CY).mp hdivY)
    f hf C

end PairwiseProductDiscrepancy

end PNP.GMRSWDivergenceAndCBDDecomp
