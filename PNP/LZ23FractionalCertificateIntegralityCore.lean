/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.LZ23SmoothCoverAndBlockMarkovCore

/-!
# LZ '23 Module 2: Integrality Gap of Block Sensitivity & Low-Degree Fractional Certificates

This module proves the integrality-gap upper bound for block sensitivity of `[0, 1]`-bounded
functions and the resulting `poly(d, 1 / ε, log n)` fractional certificate complexity upper bound
for `[0, 1]`-bounded low-degree polynomials from Shachar Lovett and Jiapeng Zhang,
*"Fractional Certificates for Bounded Functions"*, *14th Innovations in Theoretical Computer
Science Conference (ITCS 2023)*, LIPIcs Vol. 251, Art. 84, pp. 84:1–84:13,
`https://doi.org/10.4230/LIPIcs.ITCS.2023.84` (Sections 2.1 and 3.2), incorporating all three
verified Section 3.2 errata repairs and concrete counterexample witnesses:

1. **Disjoint Residual Blocks & Coordinate-Independent Pairwise Intersections (`Section 1`):**
   - `residualBlock y i` (`z_i = y_i \ e`), pairwise disjointness `blocksDisjoint_residualBlock`,
     auxiliary overlap set `otherPairwiseInter y i` (`e_i = ⋃_{a ≠ b, a, b ≠ i} (y_a ∩ y_b) \ y_i`),
     exact symmetric-difference flip identity `(x ⊕ y_i) ⊕ e_i = (x ⊕ e) ⊕ z_i`, and conditioned
     `(p k)² / q` membership bound via product coordinate independence.
2. **Repaired Lemma 24 & `[LZ23-E3]` Witness (`Section 2`):**
   - Fixes the printed `|f(w) - f(w ⊕ z_i)| ≥ 2ε` threshold on L435 to the exact triangle-inequality
     conclusion `|f(w) - f(w ⊕ z_i)| > ε` (accompanied by the concrete `[LZ23-E3]` witness
     `lz23_e3_two_eps_threshold_counterexample` where `|f(w) - f(w ⊕ z_1)| = 7 / 20 ∈ (ε, 2ε)` at
     `ε = 1 / 4`), establishing the sharp ratio constant `6`:
     `FBS_{3ε}(f) / √(FBS_ε(f)) ≤ 6 · max(BS_ε(f), 1)`.
3. **Repaired Claim 25 & `[LZ23-E1]` / `[LZ23-P2-E2]` Witnesses (`Section 3`):**
   - Fixes the off-by-one multiplier `t = 3^{m+1}` vs printed `t = 3^m` (`[LZ23-E1]`, witnessed on
     `n = 2, m = 0` where `t = 1` fails `2 ≤ 0` while `t = 3` succeeds) and repairs the scale upper
     bound from `t ≤ (log_2 n)^4` (refuted at `n = 64, m = 6` where `(4/3)^6 ≤ 6 = log_2 64` yet
     `3^7 = 2187 > 1296 = 6^4`, `[LZ23-P2-E2]`) to `1 ≤ t ≤ 3 · max(log_2 n, 1)^4`.
4. **Repaired Lemma 23, Theorem 15, & Theorem 13 (`Section 4`):**
   - **`Lemma 23`:** `∃ t ∈ [1, 3 max(log_2 n, 1)^4], FBS_ε(f) ≤ FBS_{ε/t}(f) ≤ 1296 · B_{ε/t}(f)^4`.
   - **`Theorem 15`:** `FBS_ε(f) = FC_ε(f) ≤ 104976 · max(BS(f), 1)^4 · max(log_2 n, 1)^{16} / ε^4`.
   - **`Theorem 13`:** for `[0, 1]`-bounded degree-`≤ d` polynomials,
     `FBS_ε(f) = FC_ε(f) ≤ 1679616 · d^8 · max(log_2 n, 1)^{16} / ε^4`.
-/

set_option autoImplicit false

namespace PNP.LZ23FractionalCertificateIntegralityCore

open Finset
open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.BBCMWQuantumQueryPolyCore (bitVal bitVal_true bitVal_false DegLe degLe_bit degLe_const)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_empty flipBlock_of_mem
  flipBlock_of_not_mem BlocksDisjoint)
open PNP.DruckerStatisticalConcealingCore (IsDist)
open PNP.LZ23SmoothCoverAndBlockMarkovCore

/-! ## Section 1: Residual Disjoint Blocks & Coordinate-Independent Pairwise Intersections -/

section ResidualBlocks

variable {n k : ℕ}

/-- The residual block `z_i = y_i \ ⋃_{a ≠ b} (y_a ∩ y_b)` obtained by removing all coordinates
covered at least twice across `(y_1, …, y_k)` (Lovett–Zhang Lemma 24). -/
def residualBlock (y : Fin k → Finset (Fin n)) (i : Fin k) : Finset (Fin n) :=
  y i \ pairwiseInterUnion y

/-- The residual blocks `z_1, …, z_k` are always pairwise disjoint. -/
theorem blocksDisjoint_residualBlock (y : Fin k → Finset (Fin n)) :
    BlocksDisjoint (residualBlock y) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun ℓ h₁ h₂ => ?_
  obtain ⟨hyi, hnot⟩ := Finset.mem_sdiff.mp h₁
  obtain ⟨hyj, _⟩ := Finset.mem_sdiff.mp h₂
  exact hnot (mem_pairwiseInterUnion.mpr ⟨i, j, hij, hyi, hyj⟩)

/-- Pairwise-intersection union over all index pairs `(a, b)` excluding coordinate `i`:
`⋃_{a ≠ b, a ≠ i, b ≠ i} (y_a ∩ y_b)` (manifestly independent of `y_i`). -/
def rawOtherInter (y : Fin k → Finset (Fin n)) (i : Fin k) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin k)).offDiag.filter fun ab => ab.1 ≠ i ∧ ab.2 ≠ i).biUnion
    fun ab => y ab.1 ∩ y ab.2

/-- Membership characterization for `rawOtherInter y i`. -/
theorem mem_rawOtherInter {y : Fin k → Finset (Fin n)} {i : Fin k} {ℓ : Fin n} :
    ℓ ∈ rawOtherInter y i ↔ ∃ a b : Fin k, a ≠ b ∧ a ≠ i ∧ b ≠ i ∧ ℓ ∈ y a ∧ ℓ ∈ y b := by
  simp only [rawOtherInter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_offDiag,
    Finset.mem_univ, true_and, Finset.mem_inter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, hai, hbi⟩, ha, hb⟩
    exact ⟨a, b, hab, hai, hbi, ha, hb⟩
  · rintro ⟨a, b, hab, hai, hbi, ha, hb⟩
    exact ⟨a, b, ⟨hab, hai, hbi⟩, ha, hb⟩

/-- `rawOtherInter y i` is invariant under replacing `y_i` by any block `C`. -/
theorem rawOtherInter_update_self (y : Fin k → Finset (Fin n)) (i : Fin k) (C : Finset (Fin n)) :
    rawOtherInter (Function.update y i C) i = rawOtherInter y i := by
  ext ℓ
  simp only [mem_rawOtherInter]
  constructor
  · rintro ⟨a, b, hab, hai, hbi, ha, hb⟩
    rw [Function.update_of_ne hai] at ha
    rw [Function.update_of_ne hbi] at hb
    exact ⟨a, b, hab, hai, hbi, ha, hb⟩
  · rintro ⟨a, b, hab, hai, hbi, ha, hb⟩
    refine ⟨a, b, hab, hai, hbi, ?_, ?_⟩
    · rwa [Function.update_of_ne hai]
    · rwa [Function.update_of_ne hbi]

/-- `rawOtherInter y i` is always a subset of `pairwiseInterUnion y`. -/
theorem rawOtherInter_subset_pairwiseInterUnion (y : Fin k → Finset (Fin n)) (i : Fin k) :
    rawOtherInter y i ⊆ pairwiseInterUnion y := by
  intro ℓ hℓ
  obtain ⟨a, b, hab, -, -, ha, hb⟩ := mem_rawOtherInter.mp hℓ
  exact mem_pairwiseInterUnion.mpr ⟨a, b, hab, ha, hb⟩

/-- The auxiliary error block `e_i = (⋃_{a ≠ b, a, b ≠ i} (y_a ∩ y_b)) \ y_i`
(Lovett–Zhang Lemma 24). -/
def otherPairwiseInter (y : Fin k → Finset (Fin n)) (i : Fin k) : Finset (Fin n) :=
  rawOtherInter y i \ y i

/-- **Key Set Identity (`y_i ∆ e_i = e ∆ z_i`, Lovett–Zhang Lemma 24 L422):**
`symmDiff (y_i) (e_i) = symmDiff e (z_i)` where `e = pairwiseInterUnion y` and
`z_i = residualBlock y i`. -/
theorem symmDiff_otherPairwiseInter_eq (y : Fin k → Finset (Fin n)) (i : Fin k) :
    symmDiff (y i) (otherPairwiseInter y i) =
      symmDiff (pairwiseInterUnion y) (residualBlock y i) := by
  ext ℓ
  by_cases hyi : ℓ ∈ y i
  · have hnot_ei : ℓ ∉ otherPairwiseInter y i := fun h => (Finset.mem_sdiff.mp h).2 hyi
    by_cases he : ℓ ∈ pairwiseInterUnion y
    · have hnot_zi : ℓ ∉ residualBlock y i := fun h => (Finset.mem_sdiff.mp h).2 he
      simp [Finset.mem_symmDiff, hyi, hnot_ei, he, hnot_zi]
    · have hzi : ℓ ∈ residualBlock y i := Finset.mem_sdiff.mpr ⟨hyi, he⟩
      simp [Finset.mem_symmDiff, hyi, hnot_ei, he, hzi]
  · have hnot_zi : ℓ ∉ residualBlock y i := fun h => hyi (Finset.mem_sdiff.mp h).1
    have hiff : ℓ ∈ otherPairwiseInter y i ↔ ℓ ∈ pairwiseInterUnion y := by
      rw [otherPairwiseInter, Finset.mem_sdiff]
      constructor
      · intro h
        exact rawOtherInter_subset_pairwiseInterUnion y i h.1
      · intro he
        obtain ⟨a, b, hab, ha, hb⟩ := mem_pairwiseInterUnion.mp he
        have hai : a ≠ i := fun h => hyi (h ▸ ha)
        have hbi : b ≠ i := fun h => hyi (h ▸ hb)
        exact ⟨mem_rawOtherInter.mpr ⟨a, b, hab, hai, hbi, ha, hb⟩, hyi⟩
    simp [Finset.mem_symmDiff, hyi, hnot_zi, hiff]

/-- **Block-Flip Identity (`(x ⊕ y_i) ⊕ e_i = (x ⊕ e) ⊕ z_i`):**
flipping `y_i` then `e_i` lands on the exact same input as flipping `e` (`w = x ⊕ e`) then `z_i`. -/
theorem flipBlock_otherPairwiseInter_eq (x : Assignment n) (y : Fin k → Finset (Fin n))
    (i : Fin k) :
    flipBlock (flipBlock x (y i)) (otherPairwiseInter y i) =
      flipBlock (flipBlock x (pairwiseInterUnion y)) (residualBlock y i) := by
  rw [flipBlock_symmDiff, flipBlock_symmDiff, symmDiff_otherPairwiseInter_eq]

/-- Pushforward distribution `pushBlockDist μ G` of a tuple distribution `μ` under a block-valued
random variable `G`. -/
noncomputable def pushBlockDist {α : Type*} [Fintype α] (μ : α → ℝ)
    (G : α → Finset (Fin n)) (B : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ a : α, if G a = B then μ a else 0

/-- Pushforward of a distribution is a distribution. -/
theorem isDist_pushBlockDist {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : IsDist μ)
    (G : α → Finset (Fin n)) : IsDist (pushBlockDist μ G) := by
  classical
  refine IsDist.mk (fun B => Finset.sum_nonneg fun a _ => by
    split_ifs <;> [exact hμ.nonneg a; exact le_rfl]) ?_
  unfold pushBlockDist
  rw [Finset.sum_comm]
  have h1 : ∀ a : α, (∑ B : Finset (Fin n), if G a = B then μ a else 0) = μ a := by
    intro a
    rw [Finset.sum_eq_single (G a)]
    · simp
    · intro B _ hB; exact ite_eq_right (Ne.symm hB)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1]
  exact hμ.sum_eq_one

/-- Event probability under `pushBlockDist μ G` equals the preimage probability under `μ`. -/
theorem sum_pushBlockDist_mem {α : Type*} [Fintype α] (μ : α → ℝ)
    (G : α → Finset (Fin n)) (S : Finset (Finset (Fin n))) :
    (∑ B ∈ S, pushBlockDist μ G B) = ∑ a : α, if G a ∈ S then μ a else 0 := by
  classical
  unfold pushBlockDist
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : G a ∈ S
  · rw [ite_eq_left ha, Finset.sum_eq_single (G a)]
    · simp
    · intro B _ hB; exact ite_eq_right (Ne.symm hB)
    · intro h; exact absurd ha h
  · rw [ite_eq_right ha]
    exact Finset.sum_eq_zero fun B hB => ite_eq_right fun h : G a = B => ha (h ▸ hB)

/-- Coordinate marginal of `pushBlockDist μ G` at `ℓ`. -/
theorem coordProb_pushBlockDist {α : Type*} [Fintype α] (μ : α → ℝ)
    (G : α → Finset (Fin n)) (ℓ : Fin n) :
    coordProb (pushBlockDist μ G) ℓ = ∑ a : α, if ℓ ∈ G a then μ a else 0 := by
  classical
  have h1 : ∀ (B : Finset (Fin n)),
      (if ℓ ∈ B then ∑ a : α, (if G a = B then μ a else 0) else 0) =
        ∑ a : α, if ℓ ∈ B ∧ G a = B then μ a else 0 := by
    intro B
    by_cases hℓ : ℓ ∈ B
    · rw [ite_eq_left hℓ]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hG : G a = B <;> simp [hℓ, hG]
    · rw [ite_eq_right hℓ]
      symm
      exact Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hℓ h.1
  unfold coordProb pushBlockDist
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hℓ : ℓ ∈ G a
  · rw [ite_eq_left hℓ, Finset.sum_eq_single (G a)]
    · simp [hℓ]
    · intro B _ hB; exact ite_eq_right fun h => hB h.2.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hℓ]
    exact Finset.sum_eq_zero fun B _ => ite_eq_right fun ⟨h1, h2⟩ => hℓ (h2 ▸ h1)

/-- **Product Coordinate Independence:** under `y ∼ D^k`, any predicate `P` invariant under updating
coordinate `i` factors independently of the event `y i = B₀`. -/
theorem sum_prodBlockDist_eq_coord_indep {D : Finset (Fin n) → ℝ} (hD : IsDist D)
    (i : Fin k) (B₀ : Finset (Fin n))
    (P : (Fin k → Finset (Fin n)) → Prop) [DecidablePred P]
    (hP : ∀ (y : Fin k → Finset (Fin n)) (C : Finset (Fin n)),
      P (Function.update y i C) ↔ P y) :
    (∑ y : Fin k → Finset (Fin n),
      if y i = B₀ ∧ P y then prodBlockDist D k y else 0) =
      D B₀ * (∑ y : Fin k → Finset (Fin n), if P y then prodBlockDist D k y else 0) := by
  classical
  have hlhs : (∑ y : Fin k → Finset (Fin n),
        if y i = B₀ ∧ P y then prodBlockDist D k y else 0) =
      ∑ C : Finset (Fin n), ∑ y : Fin k → Finset (Fin n),
        if y i = B₀ ∧ P y then D C * prodBlockDist D k y else 0 := by
    conv_lhs =>
      rw [← one_mul (∑ y : Fin k → Finset (Fin n),
        if y i = B₀ ∧ P y then prodBlockDist D k y else 0), ← hD.sum_eq_one, Finset.sum_mul]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have hrhs : D B₀ * (∑ y : Fin k → Finset (Fin n), if P y then prodBlockDist D k y else 0) =
      ∑ C : Finset (Fin n), ∑ z : Fin k → Finset (Fin n),
        if z i = C ∧ P z then D B₀ * prodBlockDist D k z else 0 := by
    have hpart : (∑ z : Fin k → Finset (Fin n), if P z then prodBlockDist D k z else 0) =
        ∑ C : Finset (Fin n), ∑ z : Fin k → Finset (Fin n),
          if z i = C ∧ P z then prodBlockDist D k z else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : P z
      · rw [ite_eq_left hz, Finset.sum_eq_single (z i)]
        · simp [hz]
        · intro C _ hC; exact ite_eq_right fun h => hC h.1.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hz]
        symm
        exact Finset.sum_eq_zero fun C _ => ite_eq_right fun h => hz h.2
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun C _ => ?_
  refine Finset.sum_bij_ne_zero
    (fun y _ _ => Function.update y i C)
    (fun _ _ _ => Finset.mem_univ _)
    (fun y₁ _ hy₁ y₂ _ hy₂ hup => ?_)
    (fun z _ hz => ?_)
    (fun y _ hy => ?_)
  · have h₁ : y₁ i = B₀ := by
      by_contra hnot
      simp [hnot] at hy₁
    have h₂ : y₂ i = B₀ := by
      by_contra hnot
      simp [hnot] at hy₂
    funext r
    rcases eq_or_ne r i with rfl | hri
    · rw [h₁, h₂]
    · have hr := congrFun hup r
      simpa [Function.update_of_ne hri] using hr
  · have hzi : z i = C ∧ P z := by
      by_contra hnot
      simp [hnot] at hz
    let y : Fin k → Finset (Fin n) := Function.update z i B₀
    have hy_cond : y i = B₀ ∧ P y := ⟨Function.update_self i B₀ z, (hP z B₀).mpr hzi.2⟩
    have hup : Function.update y i C = z := by
      dsimp only [y]
      rw [Function.update_idem, ← hzi.1, Function.update_eq_self]
    have hw_eq : D C * prodBlockDist D k y = D B₀ * prodBlockDist D k z := by
      unfold prodBlockDist
      rw [← Finset.mul_prod_erase Finset.univ (fun r => D (y r)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun r => D (z r)) (Finset.mem_univ i)]
      have herase : (∏ r ∈ Finset.univ.erase i, D (y r)) =
          ∏ r ∈ Finset.univ.erase i, D (z r) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hri : r ≠ i := Finset.ne_of_mem_erase hr
        simp [y, Function.update_of_ne hri]
      rw [herase, hy_cond.1, hzi.1]
      ring
    have hy_ne : (if y i = B₀ ∧ P y then D C * prodBlockDist D k y else 0) ≠ 0 := by
      rw [ite_eq_left hy_cond, hw_eq]
      simpa [ite_eq_left hzi] using hz
    exact ⟨y, Finset.mem_univ y, hy_ne, hup⟩
  · have hy_cond : y i = B₀ ∧ P y := by
      by_contra hnot
      simp [hnot] at hy
    have hz_cond : Function.update y i C i = C ∧ P (Function.update y i C) :=
      ⟨Function.update_self i C y, (hP y C).mpr hy_cond.2⟩
    rw [ite_eq_left hy_cond, ite_eq_left hz_cond]
    unfold prodBlockDist
    rw [← Finset.mul_prod_erase Finset.univ (fun r => D (y r)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun r => D (Function.update y i C r)) (Finset.mem_univ i)]
    have herase : (∏ r ∈ Finset.univ.erase i, D (y r)) =
        ∏ r ∈ Finset.univ.erase i, D (Function.update y i C r) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [herase, hy_cond.1, Function.update_self]
    ring

end ResidualBlocks

/-! ## Section 2: Repaired Lemma 24 (`[LZ23-E3]`, `> ε` Threshold & Sharp Ratio Constant `6`) -/

section RepairedLemma24

variable {n : ℕ}

/-- **Strict Triangle Inequality Step (Lovett–Zhang Lemma 24 L427–435, `[LZ23-E3]`):**
if `|f(x) - f(x ⊕ y_i)| ≥ 3ε`, `|f(x) - f(w)| < ε`, and `|f(x ⊕ y_i) - f(w ⊕ z_i)| < ε`, then
`|f(w) - f(w ⊕ z_i)| > ε` (and in particular `z_i ∈ S_ε(f, w)`). -/
theorem lemma24_strict_eps_of_good_events {f : Assignment n → ℝ} {x w : Assignment n}
    {yi zi : Finset (Fin n)} {ε : ℝ}
    (h3 : 3 * ε ≤ |f x - f (flipBlock x yi)|)
    (he0 : |f x - f w| < ε)
    (he1 : |f (flipBlock x yi) - f (flipBlock w zi)| < ε) :
    ε < |f w - f (flipBlock w zi)| := by
  have htri : |f x - f (flipBlock x yi)| ≤
      |f x - f w| + |f w - f (flipBlock w zi)| +
        |f (flipBlock w zi) - f (flipBlock x yi)| := by
    have h1 := abs_sub_le (f x) (f w) (f (flipBlock x yi))
    have h2 := abs_sub_le (f w) (f (flipBlock w zi)) (f (flipBlock x yi))
    linarith
  rw [abs_sub_comm (f (flipBlock w zi)) (f (flipBlock x yi))] at htri
  linarith

/-- **Concrete `[LZ23-E3]` Witness (`lz23_e3_two_eps_threshold_counterexample`):**
Explicit `[0, 1]`-bounded function `f : {0, 1}^2 → [0, 1]` at `x = (0, 0)`, `ε = 1 / 4`,
`y_1 = {0}`, `e = {1}`, `z_1 = {0}`, `w = x ⊕ e = (0, 1)` where:
1. `|f(x) - f(x ⊕ y_1)| = 3 / 4 = 3ε` (so `y_1 ∈ S_{3ε}(f, x)`);
2. `|f(x) - f(w)| = 1 / 5 < 1 / 4 = ε` and `|f(x ⊕ y_1) - f(w ⊕ z_1)| = 1 / 5 < 1 / 4 = ε`
   (both good events hold);
3. `|f(w) - f(w ⊕ z_1)| = 7 / 20 > 1 / 4 = ε` (satisfying repaired `> ε`), YET
   `|f(w) - f(w ⊕ z_1)| = 7 / 20 < 1 / 2 = 2ε` (refuting the printed `≥ 2ε` threshold on L435). -/
theorem lz23_e3_two_eps_threshold_counterexample :
    ∃ (f : Assignment 2 → ℝ), IsUnitBounded f ∧
      let x : Assignment 2 := fun _ => false
      let ε : ℝ := 1 / 4
      let y1 : Finset (Fin 2) := {0}
      let e : Finset (Fin 2) := {1}
      let z1 : Finset (Fin 2) := {0}
      let w : Assignment 2 := flipBlock x e
      3 * ε ≤ |f x - f (flipBlock x y1)| ∧
        |f x - f w| < ε ∧
        |f (flipBlock x y1) - f (flipBlock w z1)| < ε ∧
        ε < |f w - f (flipBlock w z1)| ∧
        |f w - f (flipBlock w z1)| < 2 * ε := by
  let f : Assignment 2 → ℝ := fun z =>
    match z 0, z 1 with
    | false, false => 0
    | true, false => 3 / 4
    | false, true => 1 / 5
    | true, true => 11 / 20
  refine ⟨f, fun z => by
    cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp [f, hz0, hz1] <;> norm_num, ?_⟩
  dsimp only
  let x : Assignment 2 := fun _ => false
  let y1 : Finset (Fin 2) := {0}
  let e : Finset (Fin 2) := {1}
  let z1 : Finset (Fin 2) := {0}
  let w : Assignment 2 := flipBlock x e
  have hx : f x = 0 := rfl
  have hxy1 : f (flipBlock x y1) = 3 / 4 := by
    have h0 : flipBlock x y1 0 = true := by decide
    have h1 : flipBlock x y1 1 = false := by decide
    dsimp [f]; rw [h0, h1]
  have hw : f w = 1 / 5 := by
    have h0 : w 0 = false := by decide
    have h1 : w 1 = true := by decide
    dsimp [f]; rw [h0, h1]
  have hwz1 : f (flipBlock w z1) = 11 / 20 := by
    have h0 : flipBlock w z1 0 = true := by decide
    have h1 : flipBlock w z1 1 = true := by decide
    dsimp [f]; rw [h0, h1]
  rw [hx, hxy1, hw, hwz1]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Core `k`-sample averaging bound inside Lemma 24: if `FBS_{3ε}(f) > 0` (`p = 1 / FBS_{3ε}(f)`
and `q = 1 / FBS_ε(f)`), then for every integer `k ≥ 1`,
`(1 - 2 · (p · k)² / q) · k ≤ BS_ε(f)`. -/
theorem lemma24_sample_averaging_bound (f : Assignment n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hpos3 : 0 < fbsEps f (3 * ε)) {k : ℕ} (_hk : 1 ≤ k) :
    (1 - 2 * (((1 / fbsEps f (3 * ε)) * (k : ℝ)) ^ 2 / (1 / fbsEps f ε))) * (k : ℝ) ≤
      (bsEps f ε : ℝ) := by
  classical
  have h3ε : 0 < 3 * ε := by linarith
  have hpos1 : 0 < fbsEps f ε :=
    lt_of_lt_of_le hpos3 (fbsEps_anti_eps f hε (by linarith))
  set p : ℝ := 1 / fbsEps f (3 * ε)
  set q : ℝ := 1 / fbsEps f ε
  have hp : 0 < p := one_div_pos.mpr hpos3
  have hq : 0 < q := one_div_pos.mpr hpos1
  obtain ⟨x, hx_eq⟩ := exists_fbsEpsAt_eq_fbsEps f (3 * ε)
  have hx_pos : 0 < fbsEpsAt f x (3 * ε) := by rwa [hx_eq]
  obtain ⟨hS3_ne, -, D, hD_supp, hD_sm⟩ := exists_smooth_dist_for_fbsEpsAt h3ε hx_pos
  rw [hx_eq] at hD_sm
  -- `hD_sm : IsPSmooth D p` and `hD_supp : SupportedOn D (sensBlocks f x (3 * ε))`.
  let μ : (Fin k → Finset (Fin n)) → ℝ := prodBlockDist D k
  have hμ : IsDist μ := isDist_prodBlockDist hD_sm.1 k
  set δ : ℝ := (p * (k : ℝ)) ^ 2 / q
  -- Lower-bound `pSmooth (sensBlocks f z ε) ≥ q` whenever `sensBlocks f z ε` is nonempty.
  have hq_le_pSmooth : ∀ z : Assignment n, (sensBlocks f z ε).Nonempty →
      q ≤ pSmooth (sensBlocks f z ε) := by
    intro z hz_ne
    have hle := fbsEpsAt_le_fbsEps f z ε
    obtain ⟨hn, hinv⟩ := claim20_pSmooth_ge_inv_n hz_ne (empty_notMem_sensBlocks hε)
    have hpz_pos : 0 < pSmooth (sensBlocks f z ε) :=
      lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hn)) hinv
    unfold fbsEpsAt at hle
    rw [ite_eq_left hz_ne] at hle
    dsimp only [q]
    have h1 := one_div_le_one_div_of_le (one_div_pos.mpr hpz_pos) hle
    rwa [one_div_one_div] at h1
  -- Equation (1): `Pr_{y ∼ μ}[e(y) ∈ S_ε(f, x)] ≤ δ`.
  have herr0 : (∑ y : Fin k → Finset (Fin n),
      if pairwiseInterUnion y ∈ sensBlocks f x ε then μ y else 0) ≤ δ := by
    have hS0_ne : (sensBlocks f x ε).Nonempty :=
      hS3_ne.mono (sensBlocks_anti f x (by linarith))
    have hpush_sm : IsPSmooth (pushBlockDist μ pairwiseInterUnion) ((p * (k : ℝ)) ^ 2) := by
      refine ⟨isDist_pushBlockDist hμ pairwiseInterUnion, fun ℓ => ?_⟩
      rw [coordProb_pushBlockDist]
      exact claim22_pairwiseInter_smooth hp.le hD_sm k ℓ
    rw [← sum_pushBlockDist_mem]
    exact claim21_prob_mem_le_div hq (hq_le_pSmooth x hS0_ne) (sq_nonneg _) hpush_sm
  -- Equation (2): for each `i : Fin k`, `Pr_{y ∼ μ}[e_i(y) ∈ S_ε(f, x ⊕ y_i)] ≤ δ`.
  have herri : ∀ i : Fin k, (∑ y : Fin k → Finset (Fin n),
      if otherPairwiseInter y i ∈ sensBlocks f (flipBlock x (y i)) ε then μ y else 0) ≤ δ := by
    intro i
    -- Partition over `B₀ ∈ sensBlocks f x (3 * ε)` (since `D(y i) = 0` for `y i ∉ S_{3ε}`).
    have hpart : (∑ y : Fin k → Finset (Fin n),
          if otherPairwiseInter y i ∈ sensBlocks f (flipBlock x (y i)) ε then μ y else 0) =
        ∑ B₀ ∈ sensBlocks f x (3 * ε), ∑ y : Fin k → Finset (Fin n),
          if y i = B₀ ∧ rawOtherInter y i \ B₀ ∈ sensBlocks f (flipBlock x B₀) ε
            then μ y else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hyi : y i ∈ sensBlocks f x (3 * ε)
      · rw [Finset.sum_eq_single (y i)]
        · simp [otherPairwiseInter]
        · intro B₀ _ hne
          exact ite_eq_right fun h => hne h.1.symm
        · intro h; exact absurd hyi h
      · have hμ0 : μ y = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (hD_supp (y i) hyi)
        simp [hμ0]
    rw [hpart]
    have hB₀_bound : ∀ B₀ ∈ sensBlocks f x (3 * ε),
        (∑ y : Fin k → Finset (Fin n),
          if y i = B₀ ∧ rawOtherInter y i \ B₀ ∈ sensBlocks f (flipBlock x B₀) ε
            then μ y else 0) ≤ D B₀ * δ := by
      intro B₀ hB₀
      let G : (Fin k → Finset (Fin n)) → Finset (Fin n) := fun y => rawOtherInter y i \ B₀
      let S_B₀ : Finset (Finset (Fin n)) := sensBlocks f (flipBlock x B₀) ε
      have hindep : ∀ (y : Fin k → Finset (Fin n)) (C : Finset (Fin n)),
          G (Function.update y i C) ∈ S_B₀ ↔ G y ∈ S_B₀ := by
        intro y C
        dsimp only [G]
        rw [rawOtherInter_update_self]
      rw [sum_prodBlockDist_eq_coord_indep hD_sm.1 i B₀ (fun y => G y ∈ S_B₀) hindep]
      refine mul_le_mul_of_nonneg_left ?_ (hD_sm.1.nonneg B₀)
      have hSB₀_ne : S_B₀.Nonempty := by
        refine ⟨B₀, ?_⟩
        dsimp only [S_B₀]
        rw [mem_sensBlocks_flipBlock_iff]
        exact sensBlocks_anti f x (by linarith) hB₀
      have hG_sm : IsPSmooth (pushBlockDist μ G) ((p * (k : ℝ)) ^ 2) := by
        refine ⟨isDist_pushBlockDist hμ G, fun ℓ => ?_⟩
        rw [coordProb_pushBlockDist]
        refine le_trans (Finset.sum_le_sum fun y _ => ?_)
          (claim22_pairwiseInter_smooth hp.le hD_sm k ℓ)
        by_cases hℓ : ℓ ∈ G y
        · have hℓ' : ℓ ∈ pairwiseInterUnion y :=
            rawOtherInter_subset_pairwiseInterUnion y i (Finset.mem_sdiff.mp hℓ).1
          rw [ite_eq_left hℓ, ite_eq_left hℓ']
        · rw [ite_eq_right hℓ]
          split_ifs <;> [exact hμ.nonneg y; exact le_rfl]
      rw [← sum_pushBlockDist_mem]
      exact claim21_prob_mem_le_div hq (hq_le_pSmooth (flipBlock x B₀) hSB₀_ne)
        (sq_nonneg _) hG_sm
    calc (∑ B₀ ∈ sensBlocks f x (3 * ε), ∑ y : Fin k → Finset (Fin n),
          if y i = B₀ ∧ rawOtherInter y i \ B₀ ∈ sensBlocks f (flipBlock x B₀) ε
            then μ y else 0)
        ≤ ∑ B₀ ∈ sensBlocks f x (3 * ε), D B₀ * δ :=
          Finset.sum_le_sum hB₀_bound
      _ = (∑ B₀ ∈ sensBlocks f x (3 * ε), D B₀) * δ := (Finset.sum_mul _ _ _).symm
      _ = δ := by rw [sum_supportedOn_eq_one hD_sm.1 hD_supp, one_mul]
  -- Define `I(y) = {i : Fin k | ε < |f(w) - f(w ⊕ z_i)|}` where `w = x ⊕ e(y)` (`[LZ23-E3]`).
  let goodIdx (y : Fin k → Finset (Fin n)) : Finset (Fin k) :=
    Finset.univ.filter fun i =>
      ε < |f (flipBlock x (pairwiseInterUnion y)) -
        f (flipBlock (flipBlock x (pairwiseInterUnion y)) (residualBlock y i))|
  -- For every `i : Fin k`, `Pr_{y ∼ μ}[i ∈ goodIdx y] ≥ 1 - 2 * δ`.
  have hprob_good : ∀ i : Fin k,
      1 - 2 * δ ≤ ∑ y : Fin k → Finset (Fin n), if i ∈ goodIdx y then μ y else 0 := by
    intro i
    have hpt : ∀ y : Fin k → Finset (Fin n),
        μ y ≤ (if i ∈ goodIdx y then μ y else 0) +
          (if pairwiseInterUnion y ∈ sensBlocks f x ε then μ y else 0) +
          (if otherPairwiseInter y i ∈ sensBlocks f (flipBlock x (y i)) ε then μ y else 0) := by
      intro y
      have hμy : 0 ≤ μ y := hμ.nonneg y
      by_cases hsupp_yi : y i ∈ sensBlocks f x (3 * ε)
      · by_cases he0 : pairwiseInterUnion y ∈ sensBlocks f x ε
        · rw [ite_eq_left he0]
          split_ifs <;> linarith
        · by_cases he1 : otherPairwiseInter y i ∈ sensBlocks f (flipBlock x (y i)) ε
          · rw [ite_eq_left he1]
            split_ifs <;> linarith
          · have h3 : 3 * ε ≤ |f x - f (flipBlock x (y i))| := by
              rw [abs_sub_comm]
              exact mem_sensBlocks.mp hsupp_yi
            have hlt0 : |f x - f (flipBlock x (pairwiseInterUnion y))| < ε := by
              rw [abs_sub_comm]
              exact lt_of_not_ge (mt mem_sensBlocks.mpr he0)
            have hlt1 : |f (flipBlock x (y i)) -
                f (flipBlock (flipBlock x (pairwiseInterUnion y)) (residualBlock y i))| < ε := by
              rw [← flipBlock_otherPairwiseInter_eq, abs_sub_comm]
              exact lt_of_not_ge (mt mem_sensBlocks.mpr he1)
            have hgt := lemma24_strict_eps_of_good_events h3 hlt0 hlt1
            have hgood : i ∈ goodIdx y :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
            rw [ite_eq_left hgood, ite_eq_right he0, ite_eq_right he1]
            linarith
      · have hμ0 : μ y = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (hD_supp (y i) hsupp_yi)
        simp [hμ0]
    have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun y _ => hpt y
    rw [hμ.sum_eq_one, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_pt
    have h0 := herr0
    have h1 := herri i
    linarith
  -- Expectation of `|goodIdx y|` is at least `(1 - 2 * δ) * k`.
  have hexp : (1 - 2 * δ) * (k : ℝ) ≤
      ∑ y : Fin k → Finset (Fin n), μ y * ((goodIdx y).card : ℝ) := by
    calc (1 - 2 * δ) * (k : ℝ)
        = ∑ _i : Fin k, (1 - 2 * δ) := by simp; ring
      _ ≤ ∑ i : Fin k, ∑ y : Fin k → Finset (Fin n), if i ∈ goodIdx y then μ y else 0 :=
          Finset.sum_le_sum fun i _ => hprob_good i
      _ = ∑ y : Fin k → Finset (Fin n), ∑ i : Fin k, if i ∈ goodIdx y then μ y else 0 :=
          Finset.sum_comm
      _ = ∑ y : Fin k → Finset (Fin n), μ y * ((goodIdx y).card : ℝ) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Every realization `y` satisfies `(goodIdx y).card ≤ bsEps f ε`!
  have hcard_le_bs : ∀ y : Fin k → Finset (Fin n), (goodIdx y).card ≤ bsEps f ε := by
    intro y
    let eI : Fin (goodIdx y).card ≃ ↥(goodIdx y) := (goodIdx y).equivFin.symm
    let B_sub : Fin (goodIdx y).card → Finset (Fin n) := fun u => residualBlock y (eI u).1
    have hdisj : BlocksDisjoint B_sub := fun u v huv =>
      blocksDisjoint_residualBlock y _ _ fun h => huv (eI.injective (Subtype.ext h))
    have hsens : ∀ u : Fin (goodIdx y).card,
        B_sub u ∈ sensBlocks f (flipBlock x (pairwiseInterUnion y)) ε := by
      intro u
      rw [mem_sensBlocks, abs_sub_comm]
      exact ((Finset.mem_filter.mp (eI u).2).2).le
    exact le_bsEps hε ⟨B_sub, hdisj, hsens⟩
  calc (1 - 2 * δ) * (k : ℝ)
      ≤ ∑ y : Fin k → Finset (Fin n), μ y * ((goodIdx y).card : ℝ) := hexp
    _ ≤ ∑ y : Fin k → Finset (Fin n), μ y * (bsEps f ε : ℝ) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcard_le_bs y)) (hμ.nonneg y)
    _ = (bsEps f ε : ℝ) := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  -- Note `hk` was available if needed; keep `_ := hk` unused-free by using `hk` or `have _ := hk`.

/-- **Repaired Lemma 24 (product form, Lovett–Zhang Section 3.2, `[LZ23-E3]`):**
for every `f : {0, 1}^n → ℝ` and every `ε > 0`,
`FBS_{3ε}(f) ≤ 6 · max(BS_ε(f), 1) · √(FBS_ε(f))`. -/
theorem lemma24_fbs_three_eps_le_six_mul_sqrt (f : Assignment n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    fbsEps f (3 * ε) ≤ 6 * (max (bsEps f ε) 1 : ℝ) * Real.sqrt (fbsEps f ε) := by
  set B : ℕ := max (bsEps f ε) 1
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by
    have : 1 ≤ B := le_max_right _ _
    exact_mod_cast this
  by_cases hpos3 : 0 < fbsEps f (3 * ε)
  · have hpos1 : 0 < fbsEps f ε :=
      lt_of_lt_of_le hpos3 (fbsEps_anti_eps f hε (by linarith))
    have hsqrt_pos : 0 < Real.sqrt (fbsEps f ε) := Real.sqrt_pos.mpr hpos1
    set X : ℝ := fbsEps f (3 * ε) / Real.sqrt (fbsEps f ε) with hXdef
    suffices hX_le : X ≤ 6 * (B : ℝ) by
      rw [hXdef, div_le_iff₀ hsqrt_pos] at hX_le
      simpa [B] using hX_le
    by_cases hX6 : X < 6
    · linarith
    · have h6_le_X : 6 ≤ X := le_of_not_gt hX6
      let k : ℕ := Nat.floor (X / 2)
      have hk_ge3 : 3 ≤ k := by
        refine (Nat.le_floor_iff (by linarith)).mpr ?_
        linarith
      have hk1 : 1 ≤ k := by omega
      have hk_le_half : (k : ℝ) ≤ X / 2 := Nat.floor_le (by linarith)
      have hhalf_lt : X / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (X / 2)
      have havg := lemma24_sample_averaging_bound f hε hpos3 hk1
      -- Rewrite `((1 / fbsEps f (3 * ε)) * k)^2 / (1 / fbsEps f ε) = (k / X)^2`.
      have hdelta_eq :
          ((1 / fbsEps f (3 * ε)) * (k : ℝ)) ^ 2 / (1 / fbsEps f ε) = ((k : ℝ) / X) ^ 2 := by
        rw [hXdef]
        have hsq : Real.sqrt (fbsEps f ε) ^ 2 = fbsEps f ε := Real.sq_sqrt hpos1.le
        field_simp [hpos3.ne', hpos1.ne', hsqrt_pos.ne']
        rw [hsq]
      rw [hdelta_eq] at havg
      have hkX : (k : ℝ) / X ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith : 0 < X)]
        linarith
      have hsq_le : ((k : ℝ) / X) ^ 2 ≤ 1 / 4 := by
        have h0 : 0 ≤ (k : ℝ) / X := div_nonneg (Nat.cast_nonneg k) (by linarith)
        nlinarith
      have khalf_le_bs : (k : ℝ) / 2 ≤ (bsEps f ε : ℝ) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have h1 : (k : ℝ) / 2 ≤ (1 - 2 * ((k : ℝ) / X) ^ 2) * (k : ℝ) := by nlinarith
        exact le_trans h1 havg
      have hk_nat_le : k ≤ 2 * bsEps f ε := by
        have h2 : (k : ℝ) ≤ ((2 * bsEps f ε : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h2
      have hbs_ge2 : 2 ≤ bsEps f ε := by omega
      have h2k1_le_6B : 2 * (k + 1) ≤ 6 * B := by
        have hbs_le_B : bsEps f ε ≤ B := le_max_left _ _
        omega
      have h2k1_real : (2 * ((k : ℝ) + 1)) ≤ 6 * (B : ℝ) := by
        have hcast : ((2 * (k + 1) : ℕ) : ℝ) ≤ ((6 * B : ℕ) : ℝ) :=
          Nat.cast_le.mpr h2k1_le_6B
        push_cast at hcast
        linarith
      linarith
  · have h0 : fbsEps f (3 * ε) = 0 :=
      le_antisymm (le_of_not_gt hpos3) (fbsEps_nonneg f (3 * ε))
    rw [h0]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)

/-- **Repaired Lemma 24 (ratio form, Lovett–Zhang Section 3.2, `[LZ23-E3]`):**
for every `f : {0, 1}^n → ℝ` and every `ε > 0`,
`FBS_{3ε}(f) / √(FBS_ε(f)) ≤ 6 · max(BS_ε(f), 1)`. -/
theorem lemma24_fbs_three_eps_ratio_le_six (f : Assignment n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    fbsEps f (3 * ε) / Real.sqrt (fbsEps f ε) ≤ 6 * (max (bsEps f ε) 1 : ℝ) := by
  by_cases hpos1 : 0 < fbsEps f ε
  · have hsqrt_pos : 0 < Real.sqrt (fbsEps f ε) := Real.sqrt_pos.mpr hpos1
    rw [div_le_iff₀ hsqrt_pos]
    exact lemma24_fbs_three_eps_le_six_mul_sqrt f hε
  · have h0 : fbsEps f ε = 0 := le_antisymm (le_of_not_gt hpos1) (fbsEps_nonneg f ε)
    rw [h0, Real.sqrt_zero, div_zero]
    positivity

end RepairedLemma24

/-! ## Section 3: Repaired Claim 25 (`[LZ23-E1]` `t = 3^{m+1}` & `[LZ23-P2-E2]` `n = 64` Fix) -/

section RepairedClaim25

variable {n : ℕ}

/-- **Concrete `[LZ23-E1]` Witness (`lz23_e1_claim25_three_pow_m_counterexample`):**
On `n = 2`, `f(x) = (1 / 4) · OR_2(x)` (`IsUnitBounded f`) and `ε = 1 / 4 ∈ (0, 1 / 3)`:
1. `FBS_ε(f) = 2 ≥ 2` and `m = 0` (no `i ≥ 1` has `h(i) > h(i - 1)^{4/3}` since `h(1) = h(0) = 2`),
   so the printed multiplier `t = 3^m = 1` gives `FBS_{ε/1}(f) = 2` while
   `(FBS_{3ε/1}(f))^{4/3} = 0^{4/3} = 0`, **violating** `FBS_{ε/t}(f) ≤ (FBS_{3ε/t}(f))^{4/3}`;
2. The repaired multiplier `t = 3^{m+1} = 3` gives `FBS_{ε/3}(f) = 2 ≤ 2^{4/3} = (FBS_ε(f))^{4/3}`. -/
theorem lz23_e1_claim25_three_pow_m_counterexample :
    ∃ (f : Assignment 2 → ℝ), IsUnitBounded f ∧
      let ε : ℝ := 1 / 4
      2 ≤ fbsEps f ε ∧
        ¬ (fbsEps f (ε / (3 ^ 0 : ℝ)) ≤ (fbsEps f (3 * ε / (3 ^ 0 : ℝ))) ^ ((4 : ℝ) / 3)) ∧
        (fbsEps f (ε / (3 ^ (0 + 1) : ℝ)) ≤
          (fbsEps f (3 * ε / (3 ^ (0 + 1) : ℝ))) ^ ((4 : ℝ) / 3)) := by
  classical
  let f : Assignment 2 → ℝ := fun x => (1 / 4 : ℝ) * bitVal ℝ (x 0 || x 1)
  have hf_bnd : IsUnitBounded f := by
    intro x
    dsimp [f]
    cases x 0 <;> cases x 1 <;> simp <;> norm_num
  have h_zero_34 : fbsEps f (3 / 4) = 0 := by
    refine le_antisymm ?_ (fbsEps_nonneg f (3 / 4))
    refine Finset.sup'_le _ _ fun x _ => ?_
    have hemp : sensBlocks f x (3 / 4) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro B hB
      rw [mem_sensBlocks] at hB
      have h1 : 0 ≤ f (flipBlock x B) ∧ f (flipBlock x B) ≤ 1 / 4 := by
        cases h0 : flipBlock x B 0 <;> cases h1' : flipBlock x B 1 <;>
          norm_num [f, h0, h1', bitVal]
      have h2 : 0 ≤ f x ∧ f x ≤ 1 / 4 := by
        cases h0 : x 0 <;> cases h1' : x 1 <;> norm_num [f, h0, h1', bitVal]
      have : |f (flipBlock x B) - f x| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    rw [fbsEpsAt_of_sensBlocks_empty hemp]
  have h_eq_two : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → fbsEps f δ = 2 := by
    intro δ hδ0 hδ1
    refine le_antisymm ?_ ?_
    · simpa using fbsEps_le_n (f := f) hδ0
    · let x0 : Assignment 2 := fun _ => false
      refine le_trans ?_ (fbsEpsAt_le_fbsEps f x0 δ)
      have hB0 : ({0} : Finset (Fin 2)) ∈ sensBlocks f x0 δ := by
        rw [mem_sensBlocks]
        have h1 : flipBlock x0 ({0} : Finset (Fin 2)) 0 = true := by decide
        have h0 : x0 0 = false ∧ x0 1 = false := ⟨rfl, rfl⟩
        simp only [f, h1, Bool.true_or, bitVal_true, mul_one, h0.1, h0.2, Bool.false_or,
          bitVal_false, mul_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        exact hδ1
      have hB1 : ({1} : Finset (Fin 2)) ∈ sensBlocks f x0 δ := by
        rw [mem_sensBlocks]
        have h1 : flipBlock x0 ({1} : Finset (Fin 2)) 1 = true := by decide
        have h0 : x0 0 = false ∧ x0 1 = false := ⟨rfl, rfl⟩
        simp only [f, h1, Bool.or_true, bitVal_true, mul_one, h0.1, h0.2, Bool.false_or,
          bitVal_false, mul_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        exact hδ1
      let B : Fin 2 → Finset (Fin 2) := fun i => {i}
      have hdisj : BlocksDisjoint B := by
        intro i j hij
        simp [B, hij]
      have hsens : ∀ i : Fin 2, B i ∈ sensBlocks f x0 δ := by
        intro i
        fin_cases i
        · exact hB0
        · exact hB1
      have hbs : 2 ≤ bsEpsAt f x0 δ := le_bsEpsAt hδ0 ⟨B, hdisj, hsens⟩
      have hbs_real : (2 : ℝ) ≤ (bsEpsAt f x0 δ : ℝ) := by exact_mod_cast hbs
      exact le_trans hbs_real (lemma10_chain_at f x0 hδ0).1
  refine ⟨f, hf_bnd, ?_⟩
  dsimp only
  have h14 : fbsEps f (1 / 4) = 2 := h_eq_two (1 / 4) (by norm_num) le_rfl
  have h112 : fbsEps f (1 / 12) = 2 := h_eq_two (1 / 12) (by norm_num) (by norm_num)
  refine ⟨by linarith, ?_, ?_⟩
  · norm_num [h14, h_zero_34]
  · rw [show (1 / 4 : ℝ) / (3 ^ (0 + 1) : ℝ) = 1 / 12 by norm_num,
      show 3 * (1 / 4 : ℝ) / (3 ^ (0 + 1) : ℝ) = 1 / 4 by norm_num, h112, h14]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- **Cold-P2 `[LZ23-P2-E2]` Counterexample Witness (`lz23_p2_e2_n64_m6_log4_counterexample`):**
At `n = 64` (`log_2 64 = 6`) and `m = 6`:
1. `(4 / 3)^6 = 4096 / 729 ≤ 6 = log_2 64` (`4^6 = 4096 ≤ 4374 = 6 · 3^6`), so `m = 6` satisfies
   `2^{(4/3)^m} ≤ n = 64`;
2. Yet `t = 3^{m+1} = 3^7 = 2187 > 1296 = 6^4 = (log_2 64)^4`, refuting the printed bound
   `t ≤ (log_2 n)^4` whenever `m = 6` occurs on `n = 64`;
3. Meanwhile `t = 2187 ≤ 3888 = 3 · 6^4 = 3 · max(log_2 64, 1)^4`, confirming the repaired bound
   `1 ≤ t ≤ 3 · max(log_2 n, 1)^4`. -/
theorem lz23_p2_e2_n64_m6_log4_counterexample :
    (4 ^ 6 ≤ 6 * 3 ^ 6) ∧
    (((4 : ℝ) / 3) ^ 6 ≤ Real.logb 2 64) ∧
    ((2 : ℝ) ^ (((4 : ℝ) / 3) ^ 6) ≤ 64) ∧
    ((Nat.log 2 64) ^ 4 < 3 ^ (6 + 1)) ∧
    ((Real.logb 2 64) ^ 4 < ((3 ^ (6 + 1) : ℕ) : ℝ)) ∧
    (3 ^ (6 + 1) ≤ 3 * (Nat.log 2 64) ^ 4) := by
  have hlog64 : Real.logb 2 64 = 6 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  refine ⟨by decide, ?_, ?_, by decide, ?_, by decide⟩
  · rw [hlog64]
    norm_num
  · have hexp : ((4 : ℝ) / 3) ^ 6 ≤ (6 : ℝ) := by norm_num
    calc (2 : ℝ) ^ (((4 : ℝ) / 3) ^ 6)
        ≤ (2 : ℝ) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 64 := by norm_num
  · rw [hlog64]
    norm_num

/-- **Repaired Claim 25 (Lovett–Zhang Section 3.2, `[LZ23-E1]` & `[LZ23-P2-E2]`):**
for every `f : {0, 1}^n → ℝ` and `ε > 0` with `FBS_ε(f) ≥ 2`, there exists `m : ℕ` such that
`t = 3^{m+1}` satisfies:
1. `1 ≤ t` and `(t : ℝ) ≤ 3 · max(log_2 n, 1)^4`;
2. `FBS_{ε / t}(f) ≤ (FBS_{3ε / t}(f))^{4 / 3}`. -/
theorem claim25_exists_scale_three_pow (f : Assignment n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfbs : 2 ≤ fbsEps f ε) :
    ∃ m : ℕ,
      let t : ℕ := 3 ^ (m + 1)
      1 ≤ t ∧
        (t : ℝ) ≤ 3 * max (Real.logb 2 (n : ℝ)) 1 ^ 4 ∧
        fbsEps f (ε / (t : ℝ)) ≤ (fbsEps f (3 * ε / (t : ℝ))) ^ ((4 : ℝ) / 3) := by
  classical
  have hn_ge2_real : (2 : ℝ) ≤ (n : ℝ) := le_trans hfbs (fbsEps_le_n hε)
  have hn_ge2 : 2 ≤ n := by exact_mod_cast hn_ge2_real
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let h : ℕ → ℝ := fun i => fbsEps f (ε / (3 : ℝ) ^ i)
  have hh_le_n : ∀ i : ℕ, h i ≤ (n : ℝ) := fun i =>
    fbsEps_le_n (div_pos hε (pow_pos (by norm_num) i))
  let P : ℕ → Prop := fun m => ∀ i : ℕ, 1 ≤ i → i ≤ m → (h (i - 1)) ^ ((4 : ℝ) / 3) < h i
  -- Whenever `P m` holds, `2^{(4/3)^m} ≤ h m ≤ n`.
  have hP_growth : ∀ m : ℕ, P m → (2 : ℝ) ^ (((4 : ℝ) / 3) ^ m) ≤ h m := by
    intro m
    induction m with
    | zero =>
        intro _
        dsimp [h]
        simpa using hfbs
    | succ k ih =>
        intro hPk
        have hk : (2 : ℝ) ^ (((4 : ℝ) / 3) ^ k) ≤ h k :=
          ih fun i hi1 hik => hPk i hi1 (Nat.le_succ_of_le hik)
        have hstep : (h k) ^ ((4 : ℝ) / 3) < h (k + 1) :=
          hPk (k + 1) (by omega) le_rfl
        have hbase_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (((4 : ℝ) / 3) ^ k) :=
          Real.rpow_nonneg (by norm_num) _
        calc (2 : ℝ) ^ (((4 : ℝ) / 3) ^ (k + 1))
            = ((2 : ℝ) ^ (((4 : ℝ) / 3) ^ k)) ^ ((4 : ℝ) / 3) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), pow_succ]
          _ ≤ (h k) ^ ((4 : ℝ) / 3) :=
              Real.rpow_le_rpow hbase_nn hk (by norm_num)
          _ ≤ h (k + 1) := hstep.le
  -- `P (3 * n)` cannot hold since `(4/3)^{3n} = (64/27)^n ≥ 2^n ≥ n` and `2^n > n`.
  have hnot_P3n : ¬ P (3 * n) := by
    intro hP3
    have h1 : (2 : ℝ) ^ (((4 : ℝ) / 3) ^ (3 * n)) ≤ (n : ℝ) :=
      le_trans (hP_growth (3 * n) hP3) (hh_le_n (3 * n))
    have hexp_ge_n : (n : ℝ) ≤ ((4 : ℝ) / 3) ^ (3 * n) := by
      have h64 : (2 : ℝ) ^ n ≤ (((4 : ℝ) / 3) ^ 3) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      rw [← pow_mul] at h64
      have hn_lt_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have hnat : n ≤ 2 ^ n := Nat.le_of_lt n.lt_two_pow_self
        exact_mod_cast hnat
      exact le_trans hn_lt_2n h64
    have h2n_le_n : (2 : ℝ) ^ n ≤ (n : ℝ) := by
      calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
        _ ≤ (2 : ℝ) ^ (((4 : ℝ) / 3) ^ (3 * n)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge_n
        _ ≤ (n : ℝ) := h1
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self
    linarith
  have hex_fail : ∃ m : ℕ, ¬ P (m + 1) := by
    refine ⟨3 * n - 1, ?_⟩
    rw [show 3 * n - 1 + 1 = 3 * n by omega]
    exact hnot_P3n
  let m : ℕ := Nat.find hex_fail
  have hnot_succ : ¬ P (m + 1) := Nat.find_spec hex_fail
  have hPm : P m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0]
      intro i hi1 hi0
      omega
    · have hprev : ¬ ¬ P ((m - 1) + 1) := Nat.find_min hex_fail (by omega : m - 1 < m)
      rw [show m - 1 + 1 = m by omega] at hprev
      exact not_not.mp hprev
  -- Since `P m` holds for `1 ≤ i ≤ m`, `¬ P (m + 1)` forces `h (m + 1) ≤ (h m)^{4/3}`!
  have hstop : h (m + 1) ≤ (h m) ^ ((4 : ℝ) / 3) := by
    by_contra hgt
    have hlt : (h m) ^ ((4 : ℝ) / 3) < h (m + 1) := lt_of_not_ge hgt
    refine hnot_succ fun i hi1 him1 => ?_
    rcases Nat.lt_or_eq_of_le him1 with hilt | rfl
    · exact hPm i hi1 (by omega)
    · simpa using hlt
  -- Bound `(4/3)^m ≤ log_2 n ≤ max(log_2 n, 1)` and raise to the 4th power (`3 ≤ 256/81`)!
  have h3m_le : (3 : ℝ) ^ m ≤ max (Real.logb 2 (n : ℝ)) 1 ^ 4 := by
    have h2_le_n : (2 : ℝ) ^ (((4 : ℝ) / 3) ^ m) ≤ (n : ℝ) :=
      le_trans (hP_growth m hPm) (hh_le_n m)
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (((4 : ℝ) / 3) ^ m) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hlog := Real.log_le_log h2pow_pos h2_le_n
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have h43_le_logb : ((4 : ℝ) / 3) ^ m ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      exact hlog
    have h43_le_max : ((4 : ℝ) / 3) ^ m ≤ max (Real.logb 2 (n : ℝ)) 1 :=
      le_trans h43_le_logb (le_max_left _ _)
    calc (3 : ℝ) ^ m
        ≤ (((4 : ℝ) / 3) ^ 4) ^ m :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ = (((4 : ℝ) / 3) ^ m) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ max (Real.logb 2 (n : ℝ)) 1 ^ 4 :=
          pow_le_pow_left₀ (by positivity) h43_le_max 4
  refine ⟨m, ?_⟩
  dsimp only
  have ht_pos : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow (m + 1) 3 (by decide)
  have ht_cast : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * (3 : ℝ) ^ m := by
    push_cast
    rw [pow_succ, mul_comm]
  have ht_ub : ((3 ^ (m + 1) : ℕ) : ℝ) ≤ 3 * max (Real.logb 2 (n : ℝ)) 1 ^ 4 := by
    rw [ht_cast]
    exact mul_le_mul_of_nonneg_left h3m_le (by norm_num)
  have hdiv1 : ε / ((3 ^ (m + 1) : ℕ) : ℝ) = ε / (3 : ℝ) ^ (m + 1) := by push_cast; rfl
  have hdiv3 : 3 * ε / ((3 ^ (m + 1) : ℕ) : ℝ) = ε / (3 : ℝ) ^ m := by
    rw [ht_cast]
    field_simp
  refine ⟨ht_pos, ht_ub, ?_⟩
  rw [hdiv1, hdiv3]
  exact hstop

end RepairedClaim25

/-! ## Section 4: Repaired Lemma 23, Theorem 15, & Theorem 13 -/

section MainIntegralityTheorems

variable {n : ℕ}

/-- **Repaired Lemma 23 (Lovett–Zhang Section 3.2, `[LZ23-E1]`, `[LZ23-P2-E2]`, `[LZ23-E3]`):**
for every `f : {0, 1}^n → ℝ` and every `ε > 0`, there exists an integer `t` with
`1 ≤ t` and `(t : ℝ) ≤ 3 · max(log_2 n, 1)^4` such that
`FBS_ε(f) ≤ FBS_{ε / t}(f) ≤ 1296 · max(BS_{ε / t}(f), 1)^4`. -/
theorem lemma23_fbsEps_integrality_at_scale (f : Assignment n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ,
      1 ≤ t ∧
        (t : ℝ) ≤ 3 * max (Real.logb 2 (n : ℝ)) 1 ^ 4 ∧
        fbsEps f ε ≤ fbsEps f (ε / (t : ℝ)) ∧
        fbsEps f (ε / (t : ℝ)) ≤ 1296 * (max (bsEps f (ε / (t : ℝ))) 1 : ℝ) ^ 4 := by
  by_cases hfbs : 2 ≤ fbsEps f ε
  · obtain ⟨m, ht1, ht_ub, hclaim25⟩ := claim25_exists_scale_three_pow f hε hfbs
    set t : ℕ := 3 ^ (m + 1)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht1)
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    set ε' : ℝ := ε / (t : ℝ)
    have hε'_pos : 0 < ε' := div_pos hε ht_pos
    have hε'_le : ε' ≤ ε := div_le_self hε.le ht_ge1
    have hmono : fbsEps f ε ≤ fbsEps f ε' := fbsEps_anti_eps f hε'_pos hε'_le
    have h2_le : 2 ≤ fbsEps f ε' := le_trans hfbs hmono
    -- Note `3 * ε / t = 3 * ε'`.
    have h3eq : 3 * ε / (t : ℝ) = 3 * ε' := mul_div_assoc 3 ε (t : ℝ)
    rw [h3eq] at hclaim25
    set H : ℝ := fbsEps f ε'
    set G : ℝ := fbsEps f (3 * ε')
    set B' : ℝ := (max (bsEps f ε') 1 : ℝ)
    have hH_pos : 0 < H := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) h2_le
    have hG_nn : 0 ≤ G := fbsEps_nonneg f (3 * ε')
    have hB'_nn : 0 ≤ B' := by positivity
    -- Raise `H ≤ G^{4/3}` to the 3rd power: `H^3 ≤ G^4`.
    have hH3_le_G4 : H ^ 3 ≤ G ^ 4 := by
      calc H ^ 3 ≤ (G ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ hH_pos.le hclaim25 3
        _ = (G ^ ((4 : ℝ) / 3)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
        _ = G ^ (((4 : ℝ) / 3) * 3) := (Real.rpow_mul hG_nn _ _).symm
        _ = G ^ (4 : ℝ) := by norm_num
        _ = G ^ 4 := Real.rpow_natCast G 4
    -- Raise Repaired Lemma 24 `G ≤ 6 * B' * √H` to the 4th power: `G^4 ≤ 1296 * B'^4 * H^2`.
    have hlem24 : G ≤ 6 * B' * Real.sqrt H := lemma24_fbs_three_eps_le_six_mul_sqrt f hε'_pos
    have hG4_le : G ^ 4 ≤ 1296 * B' ^ 4 * H ^ 2 := by
      have hsq : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH_pos.le
      calc G ^ 4 ≤ (6 * B' * Real.sqrt H) ^ 4 := pow_le_pow_left₀ hG_nn hlem24 4
        _ = 1296 * B' ^ 4 * (Real.sqrt H ^ 2) ^ 2 := by ring
        _ = 1296 * B' ^ 4 * H ^ 2 := by rw [hsq]
    have hH_ub : H ≤ 1296 * B' ^ 4 := by
      have hH2_pos : 0 < H ^ 2 := pow_pos hH_pos 2
      have hcomb : H * H ^ 2 ≤ (1296 * B' ^ 4) * H ^ 2 := by
        calc H * H ^ 2 = H ^ 3 := by ring
          _ ≤ G ^ 4 := hH3_le_G4
          _ ≤ 1296 * B' ^ 4 * H ^ 2 := hG4_le
      exact le_of_mul_le_mul_right hcomb hH2_pos
    exact ⟨t, ht1, ht_ub, hmono, hH_ub⟩
  · have hlt2 : fbsEps f ε < 2 := lt_of_not_ge hfbs
    refine ⟨1, le_rfl, ?_, ?_, ?_⟩
    · have hmax1 : (1 : ℝ) ≤ max (Real.logb 2 (n : ℝ)) 1 := le_max_right _ _
      have hpow1 : (1 : ℝ) ≤ max (Real.logb 2 (n : ℝ)) 1 ^ 4 := by
        calc (1 : ℝ) = 1 ^ 4 := by norm_num
          _ ≤ max (Real.logb 2 (n : ℝ)) 1 ^ 4 := pow_le_pow_left₀ zero_le_one hmax1 4
      push_cast
      linarith
    · simp
    · simp only [Nat.cast_one, div_one]
      have hB1 : (1 : ℝ) ≤ (max (bsEps f ε) 1 : ℝ) := by
        have : 1 ≤ max (bsEps f ε) 1 := le_max_right _ _
        exact_mod_cast this
      have hB4 : (1 : ℝ) ≤ (max (bsEps f ε) 1 : ℝ) ^ 4 := by
        calc (1 : ℝ) = 1 ^ 4 := by norm_num
          _ ≤ (max (bsEps f ε) 1 : ℝ) ^ 4 := pow_le_pow_left₀ zero_le_one hB1 4
      linarith

/-- **Theorem 15 (Integrality Gap Upper Bound for Block Sensitivity, Lovett–Zhang Section 2.1):**
for every `[0, 1]`-bounded function `f : {0, 1}^n → [0, 1]` and every `ε > 0`, setting
`B = max(BS(f), 1)`:
`FBS_ε(f) = FC_ε(f) ≤ 104976 · B^4 · max(log_2 n, 1)^{16} / ε^4`
(`104976 = 18^4 = O(B^4 log^{16} n / ε^4)`). -/
theorem theorem15_fbsEps_integrality_gap {f : Assignment n → ℝ} (hbnd : IsUnitBounded f)
    {ε : ℝ} (hε : 0 < ε) :
    fbsEps f ε = fcEps f ε ∧
      fbsEps f ε ≤ 104976 * max (totalBS f) 1 ^ 4 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4 := by
  refine ⟨fbsEps_eq_fcEps f ε, ?_⟩
  by_cases hε1 : ε ≤ 1
  · obtain ⟨t, ht1, ht_ub, hmono, hlem23⟩ := lemma23_fbsEps_integrality_at_scale f hε
    set B : ℝ := max (totalBS f) 1
    set L : ℝ := max (Real.logb 2 (n : ℝ)) 1
    have hB1 : 1 ≤ B := le_max_right _ _
    have hL1 : 1 ≤ L := le_max_right _ _
    have ht_real1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht_real1
    have hεt_pos : 0 < ε / (t : ℝ) := div_pos hε ht_pos
    -- By Claim 12: `bsEps f (ε / t) ≤ totalBS f / (ε / t) ≤ t * B / ε`.
    have hbs_le : (bsEps f (ε / (t : ℝ)) : ℝ) ≤ (3 * L ^ 4 * B) / ε := by
      calc (bsEps f (ε / (t : ℝ)) : ℝ)
          ≤ totalBS f / (ε / (t : ℝ)) := claim12_bsEps_le_div f hεt_pos
        _ = ((t : ℝ) * totalBS f) / ε := by field_simp
        _ ≤ ((3 * L ^ 4) * B) / ε := by
            refine div_le_div_of_nonneg_right ?_ hε.le
            exact mul_le_mul ht_ub (le_max_left _ _) (totalBS_nonneg f) (by positivity)
        _ = (3 * L ^ 4 * B) / ε := by ring
    have hone_le : (1 : ℝ) ≤ (3 * L ^ 4 * B) / ε := by
      rw [le_div_iff₀ hε]
      have hL4 : 1 ≤ L ^ 4 := by
        calc (1 : ℝ) = 1 ^ 4 := by norm_num
          _ ≤ L ^ 4 := pow_le_pow_left₀ zero_le_one hL1 4
      have hprod : 1 ≤ 3 * L ^ 4 * B := by nlinarith
      linarith
    have hmax_le : (max (bsEps f (ε / (t : ℝ))) 1 : ℝ) ≤ (3 * L ^ 4 * B) / ε :=
      max_le hbs_le hone_le
    calc fbsEps f ε
        ≤ fbsEps f (ε / (t : ℝ)) := hmono
      _ ≤ 1296 * (max (bsEps f (ε / (t : ℝ))) 1 : ℝ) ^ 4 := hlem23
      _ ≤ 1296 * ((3 * L ^ 4 * B) / ε) ^ 4 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact pow_le_pow_left₀ (by positivity) hmax_le 4
      _ = 104976 * B ^ 4 * L ^ 16 / ε ^ 4 := by ring
  · rw [fbsEps_eq_zero_of_gt_one hbnd (lt_of_not_ge hε1)]
    positivity

/-- **Theorem 13 (Fractional Certificate Complexity of Bounded Low-Degree Polynomials,
Lovett–Zhang Section 2.1):**
for every `[0, 1]`-bounded function `f : {0, 1}^n → [0, 1]` computed by a real polynomial of
degree at most `d` and every `ε > 0`:
`FBS_ε(f) = FC_ε(f) ≤ 1679616 · d^8 · max(log_2 n, 1)^{16} / ε^4`
(`1679616 = 36^4 = O(d^8 log^{16} n / ε^4)`). -/
theorem theorem13_bounded_poly_fcEps_ub {f : Assignment n → ℝ} {d : ℕ}
    (hbnd : IsUnitBounded f) (hdeg : DegLe ℝ f d) {ε : ℝ} (hε : 0 < ε) :
    fbsEps f ε = fcEps f ε ∧
      fcEps f ε ≤ 1679616 * (d : ℝ) ^ 8 * max (Real.logb 2 (n : ℝ)) 1 ^ 16 / ε ^ 4 := by
  refine ⟨fbsEps_eq_fcEps f ε, ?_⟩
  rw [← fbsEps_eq_fcEps]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [fbsEps_eq_zero_of_degLe_zero hdeg hε]
    positivity
  · have hthm15 := (theorem15_fbsEps_integrality_gap hbnd hε).2
    have hlem14 : totalBS f ≤ 2 * (d : ℝ) ^ 2 := lemma14_totalBS_le_two_deg_sq hbnd hdeg
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have h2d2_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
    have hB_le : max (totalBS f) 1 ≤ 2 * (d : ℝ) ^ 2 := max_le hlem14 h2d2_ge1
    have hB4_le : max (totalBS f) 1 ^ 4 ≤ 16 * (d : ℝ) ^ 8 := by
      calc max (totalBS f) 1 ^ 4
          ≤ (2 * (d : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hB_le 4
        _ = 16 * (d : ℝ) ^ 8 := by ring
    set L16 : ℝ := max (Real.logb 2 (n : ℝ)) 1 ^ 16
    have hL16_nn : 0 ≤ L16 := by positivity
    calc fbsEps f ε
        ≤ 104976 * max (totalBS f) 1 ^ 4 * L16 / ε ^ 4 := hthm15
      _ ≤ 104976 * (16 * (d : ℝ) ^ 8) * L16 / ε ^ 4 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hB4_le (by norm_num)) hL16_nn
      _ = 1679616 * (d : ℝ) ^ 8 * L16 / ε ^ 4 := by ring

end MainIntegralityTheorems

end PNP.LZ23FractionalCertificateIntegralityCore
