/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DashG09MixingRankAndMIRProofCore
import PNP.DashG09MixingSeparationAndBasisCore
import PNP.DashG09MixingViolationAndMIRProofsCore

/-!
# Mixing Inequality Violation Bounds, Separation MIPs, & Quadratic MIR Proofs (Dash & Günlük 2009)

This module formalizes Sections 3 and 5 of Sanjeeb Dash and Oktay Günlük,
*"On Mixing Inequalities: Rank, Closure, and Cutting-Plane Proofs"*, *SIAM J. Optim.*
**20**(2):1090–1109 (2009), `doi:10.1137/080735473` (Optimization Online `2008/09/2084`), strictly
over `ℚ`, `ℤ`, and `ℕ`:

1. **Maximum Violation Caps & Quadratic Separation (`Section 3`):**
   - `lemma3_1_mix1_violation_le` and `lemma3_1_mix2_violation_le` establish the sharp bounds
     `(1 / 2) * (1 - 1 / (t + 1))` and `(1 / 2) * (1 - 1 / t)` for `t`-term Type I and Type II
     mixing inequalities over `mixingSetLP` / `mixingSetLP_relaxed`, together with exact equality
     witnesses `lemma3_1_mix1_tight` and `lemma3_1_mix2_tight` for every `t ≥ 1`.
   - `corollary3_2_mix1_violation_le`, `corollary3_2_mix2_violation_le`, and
     `corollary3_2_t1_bounds` transfer these caps (including `≤ 1 / 4` and `≤ 0` at `t = 1`) to
     general mixed-integer sets via `mixingSurrogate`.
   - `MixSepSol`, `IsMixSepFeas`, `lemma3_3_mixSepI_equiv`, and `lemma3_4_mixSepII_equiv`
     formalize the exact correspondence between feasible solutions of `Mix-Sep-I` / `Mix-Sep-II`
     and mixing matrices with at most `t` rows, including the cyclic shift when `β₀ = 0`.
2. **Section 5 Foundations (`CuttingPlaneProofs`):**
   - `IsMIRStep`, `IsMIRProof`, `IsMIRWeakStep`, `IsMIRWeakProof`, `IsMIRStep.toWeak`,
     `isMIRWeakStep_valid`, `isMIRWeakProof_valid`, `isMIRProof_valid`, `mixTailSub`,
     `mixTailSub_card`, `mixSubGenIneq`, `liftSurrogateGeIneq`, `lift_mirIneq_surrogate`,
     `pairList*`, `tailEmb*`, and `mixSub_mixingMat_eq` (the full `Theorem 5.1` and
     `Corollary 5.2` cutting-plane simulation theorems are in
     `PNP.DashG09MixingProofLengthTheorem`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.DashD21LatticeSplitClosuresCore
open PNP.DashG09MixingRankAndMIRProofCore
open PNP.DashG09MixingSeparationAndBasisCore
open PNP.DashG09MixingViolationAndMIRProofsCore

namespace PNP.DashG09MixingBoundsAndProofLengthCore

/-! ## Section 3.1: Maximum Violation Bounds & Tightness Witnesses -/

section ViolationBounds

private theorem sum_sq_add_two_sum_gt {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℚ) :
    (∑ j ∈ S, f j) ^ 2 =
      (∑ j ∈ S, (f j) ^ 2) + 2 * ∑ j ∈ S, f j * (∑ r ∈ S.filter (j < ·), f r) := by
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · let m := S.max' hSne
      have hm : m ∈ S := Finset.max'_mem S hSne
      let S0 := S.erase m
      have hcard0 : S0.card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem hm
      have ih0 := ih S0.card hcard0 S0 rfl
      have hS_eq : S = insert m S0 := (Finset.insert_erase hm).symm
      have hm_not : m ∉ S0 := Finset.notMem_erase m S
      have hsum_split : ∑ j ∈ S, f j = f m + ∑ j ∈ S0, f j := by
        rw [hS_eq, Finset.sum_insert hm_not]
      have hsq_split : ∑ j ∈ S, (f j) ^ 2 = (f m) ^ 2 + ∑ j ∈ S0, (f j) ^ 2 := by
        rw [hS_eq, Finset.sum_insert hm_not]
      have hm_fil : (insert m S0).filter (m < ·) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false,
          not_and]
        rintro (rfl | hq) hlt
        · exact lt_irrefl _ hlt
        · exact not_lt_of_ge (Finset.le_max' S q (Finset.erase_subset _ _ hq)) hlt
      have hj_fil : ∀ j ∈ S0, (insert m S0).filter (j < ·) = insert m (S0.filter (j < ·)) := by
        intro j hj
        have hjS : j ∈ S := Finset.erase_subset _ _ hj
        have hjlt : j < m := lt_of_le_of_ne (Finset.le_max' S j hjS) (Finset.mem_erase.mp hj).1
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hq, hjq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq, hjq⟩
        · rintro (rfl | ⟨hq, hjq⟩)
          · exact ⟨Or.inl rfl, hjlt⟩
          · exact ⟨Or.inr hq, hjq⟩
      have hm_not_fil : ∀ j : Fin n, m ∉ S0.filter (j < ·) := by
        intro j hmem; exact hm_not (Finset.mem_filter.mp hmem).1
      have hcross : (∑ j ∈ S, f j * ∑ r ∈ S.filter (j < ·), f r) =
          (∑ j ∈ S0, f j) * f m + ∑ j ∈ S0, f j * ∑ r ∈ S0.filter (j < ·), f r := by
        conv_lhs => rw [hS_eq, Finset.sum_insert hm_not, hm_fil, Finset.sum_empty, mul_zero, zero_add]
        have hcongr : (∑ j ∈ S0, f j * ∑ r ∈ (insert m S0).filter (j < ·), f r) =
            ∑ j ∈ S0, (f j * f m + f j * ∑ r ∈ S0.filter (j < ·), f r) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hj_fil j hj, Finset.sum_insert (hm_not_fil j), mul_add]
        rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hsum_split, hsq_split, hcross]
      linarith [ih0]

private theorem one_div_card_le_sum_sq {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (d : α → ℚ) (hsum : ∑ x ∈ S, d x = 1) :
    1 / (S.card : ℚ) ≤ ∑ x ∈ S, (d x) ^ 2 := by
  let q : ℚ := (S.card : ℚ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr hS.card_pos
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hnn : 0 ≤ ∑ x ∈ S, (d x - 1 / q) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hexp : (∑ x ∈ S, (d x - 1 / q) ^ 2) =
      (∑ x ∈ S, (d x) ^ 2) - 2 * (1 / q) * (∑ x ∈ S, d x) + q * (1 / q) ^ 2 := by
    have hpt : ∀ x ∈ S, (d x - 1 / q) ^ 2 = (d x) ^ 2 - 2 * (1 / q) * d x + (1 / q) ^ 2 := by
      intro x _; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexp, hsum] at hnn
  have hid : -2 * (1 / q) * 1 + q * (1 / q) ^ 2 = -(1 / q) := by field_simp [hq_ne]; ring
  linarith

/-- **Lemma 3.1 (Type I, `DashG09` §3.1):** On `mixingSetLP b` with `0 < b₀ < ... < b_{n-1} ≤ 1`,
every `t`-term Type I mixing inequality has violation at most `(1 / 2) * (1 - 1 / (t + 1))`. -/
theorem lemma3_1_mix1_violation_le {n : ℕ} {b : Fin n → ℚ} (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) (I' : Finset (Fin n)) (hI' : I'.Nonempty)
    {x : Fin (n + 1) → ℚ} (hx : x ∈ mixingSetLP b) :
    violGeIneq (mix1SetIneq b I' hI') x ≤ (1 / 2 : ℚ) * (1 - 1 / ((I'.card : ℚ) + 1)) := by
  let β : ℚ := b (I'.max' hI')
  let δ : Fin n → ℚ := mix1SetZCoeff b I'
  let s : ℚ := x 0
  let z : Fin n → ℚ := fun j => x j.succ
  have hβ1 : β ≤ 1 := hb_le1 (I'.max' hI')
  have hδ_nn : ∀ j, 0 ≤ δ j := mix1SetZCoeff_nonneg hb_pos hb_mono I'
  have hδ_zero : ∀ j ∉ I', δ j = 0 := fun j hj => by simp [δ, mix1SetZCoeff, hj]
  have hsum_δ_univ : ∑ j : Fin n, δ j = β := sum_mix1SetZCoeff b I' hI'
  have hsum_δ : ∑ j ∈ I', δ j = β := by
    rw [← hsum_δ_univ]
    exact Finset.sum_subset (Finset.subset_univ I') fun j _ hj => hδ_zero j hj
  have hslack_nn : 0 ≤ ∑ j ∈ I', δ j * (s + z j - b j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hδ_nn j) (by linarith [hx.2 j])
  have hslack_exp : ∑ j ∈ I', δ j * (s + z j - b j) =
      β * s + (∑ j ∈ I', δ j * z j) - ∑ j ∈ I', δ j * b j := by
    have hpt : ∀ j ∈ I', δ j * (s + z j - b j) = δ j * s + δ j * z j - δ j * b j :=
      fun j _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hsum_δ]
  have hviol_eq : violGeIneq (mix1SetIneq b I' hI') x = β - s - ∑ j ∈ I', δ j * z j := by
    simp only [violGeIneq, mix1SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, one_mul]
    have hsub : ∑ j ∈ I', δ j * z j = ∑ j : Fin n, δ j * z j :=
      Finset.sum_subset (Finset.subset_univ I') fun j _ hj => by rw [hδ_zero j hj, zero_mul]
    change β - (s + ∑ j : Fin n, δ j * x j.succ) = β - s - ∑ j ∈ I', δ j * z j
    rw [hsub]; dsimp only [z]; ring
  have hs_term : 0 ≤ (1 - β) * s := mul_nonneg (by linarith) hx.1
  have hviol_le_sum : violGeIneq (mix1SetIneq b I' hI') x ≤ ∑ j ∈ I', δ j * (1 - b j) := by
    have hpt : ∀ j ∈ I', δ j * (1 - b j) = δ j - δ j * b j := fun j _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, hsum_δ]
    linarith
  have hgt_eq : ∀ j ∈ I', 1 - b j = (1 - β) + ∑ r ∈ I'.filter (j < ·), δ r := by
    intro j hj
    have h1 := sum_mix1SetZCoeff_gt b I' hI' hj
    have hfil_sub : I'.filter (j < ·) ⊆ Finset.univ.filter (j < ·) :=
      fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    have hsum_gt : ∑ r ∈ I'.filter (j < ·), δ r = ∑ r ∈ Finset.univ.filter (j < ·), δ r := by
      refine Finset.sum_subset hfil_sub fun r hr hrnot => ?_
      have hrI : r ∉ I' := fun h => hrnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hr).2⟩)
      exact hδ_zero r hrI
    rw [hsum_gt]; linarith [h1]
  have hsum_prod : 2 * ∑ j ∈ I', δ j * (1 - b j) =
      1 - ((1 - β) ^ 2 + ∑ j ∈ I', (δ j) ^ 2) := by
    have hpt : ∀ j ∈ I', δ j * (1 - b j) =
        (1 - β) * δ j + δ j * ∑ r ∈ I'.filter (j < ·), δ r := fun j hj => by
      rw [hgt_eq j hj]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_δ]
    have hsq := sum_sq_add_two_sum_gt I' δ
    rw [hsum_δ] at hsq
    linarith
  let S_opt : Finset (Option (Fin n)) := insert none (I'.image some)
  let d_opt : Option (Fin n) → ℚ := fun o => match o with | none => 1 - β | some j => δ j
  have hnone_not : none ∉ I'.image some := by simp
  have hcard_opt : (S_opt.card : ℚ) = (I'.card : ℚ) + 1 := by
    have hc : S_opt.card = I'.card + 1 := by
      dsimp only [S_opt]
      rw [Finset.card_insert_of_notMem hnone_not,
        Finset.card_image_of_injective _ (Option.some_injective (Fin n))]
    exact_mod_cast hc
  have hsum_opt : ∑ o ∈ S_opt, d_opt o = 1 := by
    dsimp only [S_opt]
    rw [Finset.sum_insert hnone_not, Finset.sum_image (fun a _ b _ h => Option.some_injective _ h)]
    change (1 - β) + ∑ j ∈ I', δ j = 1
    rw [hsum_δ]; ring
  have hsq_opt : ∑ o ∈ S_opt, (d_opt o) ^ 2 = (1 - β) ^ 2 + ∑ j ∈ I', (δ j) ^ 2 := by
    dsimp only [S_opt]
    rw [Finset.sum_insert hnone_not, Finset.sum_image (fun a _ b _ h => Option.some_injective _ h)]
  have hlb := one_div_card_le_sum_sq S_opt ⟨none, Finset.mem_insert_self _ _⟩ d_opt hsum_opt
  rw [hcard_opt, hsq_opt] at hlb
  linarith

/-- **Lemma 3.1 (Type II, `DashG09` §3.1):** On `mixingSetLP_relaxed b` with
`0 < b₀ < ... < b_{n-1} ≤ 1`, every `t`-term Type II mixing inequality has violation at most
`(1 / 2) * (1 - 1 / t)`. -/
theorem lemma3_1_mix2_violation_le {n : ℕ} {b : Fin n → ℚ} (hb_pos : ∀ j, 0 < b j)
    (hb_le1 : ∀ j, b j ≤ 1) (hb_mono : StrictMono b) (I' : Finset (Fin n)) (hI' : I'.Nonempty)
    {x : Fin (n + 1) → ℚ} (hx : x ∈ mixingSetLP_relaxed b) :
    violGeIneq (mix2SetIneq b I' hI') x ≤ (1 / 2 : ℚ) * (1 - 1 / (I'.card : ℚ)) := by
  let β : ℚ := b (I'.max' hI')
  let δ : Fin n → ℚ := mix2SetZCoeff b I' hI'
  let s : ℚ := x 0
  let z : Fin n → ℚ := fun j => x j.succ
  have hδ_nn : ∀ j, 0 ≤ δ j := mix2SetZCoeff_nonneg hb_pos hb_le1 hb_mono I' hI'
  have hδ_zero : ∀ j ∉ I', δ j = 0 := fun j hj => by simp [δ, mix2SetZCoeff, hj]
  have hsum_δ_univ : ∑ j : Fin n, δ j = 1 := sum_mix2SetZCoeff b I' hI'
  have hsum_δ : ∑ j ∈ I', δ j = 1 := by
    rw [← hsum_δ_univ]
    exact Finset.sum_subset (Finset.subset_univ I') fun j _ hj => hδ_zero j hj
  have hslack_nn : 0 ≤ ∑ j ∈ I', δ j * (s + z j - b j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hδ_nn j) (by linarith [hx j])
  have hslack_exp : ∑ j ∈ I', δ j * (s + z j - b j) =
      s + (∑ j ∈ I', δ j * z j) - ∑ j ∈ I', δ j * b j := by
    have hpt : ∀ j ∈ I', δ j * (s + z j - b j) = δ j * s + δ j * z j - δ j * b j :=
      fun j _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hsum_δ, one_mul]
  have hviol_eq : violGeIneq (mix2SetIneq b I' hI') x = β - s - ∑ j ∈ I', δ j * z j := by
    simp only [violGeIneq, mix2SetIneq, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, one_mul]
    have hsub : ∑ j ∈ I', δ j * z j = ∑ j : Fin n, δ j * z j :=
      Finset.sum_subset (Finset.subset_univ I') fun j _ hj => by rw [hδ_zero j hj, zero_mul]
    change β - (s + ∑ j : Fin n, δ j * x j.succ) = β - s - ∑ j ∈ I', δ j * z j
    rw [hsub]; dsimp only [z]; ring
  have hviol_le_sum : violGeIneq (mix2SetIneq b I' hI') x ≤ ∑ j ∈ I', δ j * (β - b j) := by
    have hpt : ∀ j ∈ I', δ j * (β - b j) = δ j * β - δ j * b j := fun j _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_δ, one_mul]
    linarith
  have hgt_eq : ∀ j ∈ I', β - b j = ∑ r ∈ I'.filter (j < ·), δ r := by
    intro j hj
    have h1 := sum_mix1SetZCoeff_gt b I' hI' hj
    have hfil_sub : I'.filter (j < ·) ⊆ Finset.univ.filter (j < ·) :=
      fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    have hsum_gt : ∑ r ∈ I'.filter (j < ·), δ r = ∑ r ∈ Finset.univ.filter (j < ·),
        mix1SetZCoeff b I' r := by
      calc ∑ r ∈ I'.filter (j < ·), δ r
          = ∑ r ∈ I'.filter (j < ·), mix1SetZCoeff b I' r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            exact mix2SetZCoeff_eq_mix1_of_lt b I' hI' hj (Finset.mem_filter.mp hr).2
        _ = ∑ r ∈ Finset.univ.filter (j < ·), mix1SetZCoeff b I' r := by
            refine Finset.sum_subset hfil_sub fun r hr hrnot => ?_
            have hrI : r ∉ I' := fun h => hrnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hr).2⟩)
            simp [mix1SetZCoeff, hrI]
    rw [hsum_gt]; exact h1.symm
  have hsum_prod : 2 * ∑ j ∈ I', δ j * (β - b j) = 1 - ∑ j ∈ I', (δ j) ^ 2 := by
    have hpt : ∀ j ∈ I', δ j * (β - b j) = δ j * ∑ r ∈ I'.filter (j < ·), δ r :=
      fun j hj => by rw [hgt_eq j hj]
    rw [Finset.sum_congr rfl hpt]
    have hsq := sum_sq_add_two_sum_gt I' δ
    rw [hsum_δ, one_pow] at hsq
    linarith
  have hlb := one_div_card_le_sum_sq I' hI' δ hsum_δ
  linarith

private lemma fin_univ_max_last {t : ℕ} (ht : 1 ≤ t) :
    (Finset.univ : Finset (Fin t)).max' ⟨⟨0, ht⟩, Finset.mem_univ _⟩ = ⟨t - 1, by omega⟩ := by
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun q _ => show q.val ≤ t - 1 by have := q.isLt; omega
  · exact Finset.le_max' _ _ (Finset.mem_univ _)

private lemma fin_univ_filter_lt_eq {t : ℕ} (k : Fin t) :
    ((Finset.univ : Finset (Fin t)).filter (· < k)).Nonempty →
      ∃ hne : ((Finset.univ : Finset (Fin t)).filter (· < k)).Nonempty,
        ((Finset.univ : Finset (Fin t)).filter (· < k)).max' hne = ⟨k.val - 1, by omega⟩ := by
  intro hne
  have hkpos : 0 < k.val := by
    rcases hne with ⟨q, hq⟩
    have hlt : q.val < k.val := (Finset.mem_filter.mp hq).2
    omega
  have hmem : (⟨k.val - 1, by omega⟩ : Fin t) ∈ (Finset.univ : Finset (Fin t)).filter (· < k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by change k.val - 1 < k.val; omega)⟩
  refine ⟨hne, le_antisymm ?_ (Finset.le_max' _ _ hmem)⟩
  refine Finset.max'_le _ _ _ fun q hq => ?_
  have hlt : q.val < k.val := (Finset.mem_filter.mp hq).2
  change q.val ≤ k.val - 1; omega

private lemma sum_fin_nat_val_succ (t : ℕ) :
    (∑ k : Fin t, ((k.val + 1 : ℕ) : ℚ)) = ((t * (t + 1) : ℕ) : ℚ) / 2 := by
  have hnat : ∑ k ∈ Finset.range t, (k + 1) = t * (t + 1) / 2 := by
    induction t with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      rcases (Nat.even_mul_succ_self m).two_dvd with ⟨q, hq⟩
      have hdiv : (m + 1) * (m + 2) = 2 * (q + m + 1) := by linarith
      rw [hq, hdiv, Nat.mul_div_right q (by decide), Nat.mul_div_right _ (by decide)]
      ring
  have hdiv : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
  have hq : ((t * (t + 1) / 2 : ℕ) : ℚ) = ((t * (t + 1) : ℕ) : ℚ) / 2 := by
    rcases hdiv with ⟨q, hq⟩
    rw [hq, Nat.mul_div_right q (by decide), Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbij : (∑ k : Fin t, ((k.val + 1 : ℕ) : ℚ)) = ∑ k ∈ Finset.range t, ((k + 1 : ℕ) : ℚ) :=
    Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  rw [hbij, ← Nat.cast_sum, hnat, hq]

/-- **Lemma 3.1 Tightness (Type I, `DashG09` §3.1):** For every `t ≥ 1`, taking `b k = (k + 1) / (t + 1)`
and `x = (0, b₀, ..., b_{t-1}) ∈ mixingSetLP b` achieves exact equality `(1 / 2) * (1 - 1 / (t + 1))`. -/
theorem lemma3_1_mix1_tight (t : ℕ) (ht : 1 ≤ t) :
    let b : Fin t → ℚ := fun k => ((k.val + 1 : ℕ) : ℚ) / ((t + 1 : ℕ) : ℚ)
    let x : Fin (t + 1) → ℚ := Fin.cons 0 b
    (∀ k, 0 < b k) ∧ (∀ k, b k ≤ 1) ∧ StrictMono b ∧ x ∈ mixingSetLP b ∧
    violGeIneq (mix1SetIneq b Finset.univ ⟨⟨0, ht⟩, Finset.mem_univ _⟩) x =
      (1 / 2 : ℚ) * (1 - 1 / ((t : ℚ) + 1)) := by
  intro b x
  have ht1_pos : (0 : ℚ) < ((t + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : ∀ k, 0 < b k := fun k =>
    div_pos (Nat.cast_pos.mpr (by omega)) ht1_pos
  have hb_le1 : ∀ k, b k ≤ 1 := fun k =>
    (div_le_one ht1_pos).mpr (Nat.cast_le.mpr (by have := k.isLt; omega))
  have hb_mono : StrictMono b := fun j k hjk => by
    apply div_lt_div_of_pos_right _ ht1_pos
    exact Nat.cast_lt.mpr (Nat.add_lt_add_right hjk 1)
  have hx : x ∈ mixingSetLP b := ⟨le_refl 0, fun k => by simp [x]⟩
  refine ⟨hb_pos, hb_le1, hb_mono, hx, ?_⟩
  have hcoeff : ∀ k : Fin t, mix1SetZCoeff b Finset.univ k = 1 / ((t + 1 : ℕ) : ℚ) := by
    intro k
    by_cases hne : ((Finset.univ : Finset (Fin t)).filter (· < k)).Nonempty
    · obtain ⟨hne', hmx⟩ := fin_univ_filter_lt_eq k hne
      have hkpos : 0 < k.val := by
        rcases hne with ⟨q, hq⟩
        have hlt : q.val < k.val := (Finset.mem_filter.mp hq).2
        omega
      simp only [mix1SetZCoeff, Finset.mem_univ, ↓reduceIte, hne', ↓reduceDIte, hmx, b]
      have hcast : (((k.val - 1 + 1 : ℕ) : ℚ)) = ((k.val : ℕ) : ℚ) := by
        exact_mod_cast (by omega : k.val - 1 + 1 = k.val)
      simp only [hcast]
      push_cast; field_simp [ht1_pos.ne']; ring
    · have hk0 : k.val = 0 := by
        by_contra hne0
        exact hne ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (by change 0 < k.val; omega)⟩⟩
      simp only [mix1SetZCoeff, Finset.mem_univ, ↓reduceIte, hne, ↓reduceDIte, b, hk0]
      norm_num
  have hmax := fin_univ_max_last ht
  have hbl : b ⟨t - 1, by omega⟩ = (t : ℚ) / ((t : ℚ) + 1) := by
    simp only [b]
    have h1 : t - 1 + 1 = t := by omega
    rw [h1]; push_cast; rfl
  simp only [violGeIneq, mix1SetIneq, hmax, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, x]
  have hsum_b : ∑ i : Fin t, b i = ((t * (t + 1) : ℕ) : ℚ) / 2 * (1 / ((t : ℚ) + 1)) := by
    calc ∑ i : Fin t, b i
        = ∑ i : Fin t, ((i.val + 1 : ℕ) : ℚ) * (1 / ((t : ℚ) + 1)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [b]; push_cast; rw [div_eq_mul_inv, one_div]
      _ = (∑ i : Fin t, ((i.val + 1 : ℕ) : ℚ)) * (1 / ((t : ℚ) + 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [sum_fin_nat_val_succ]
  simp_rw [hcoeff]
  rw [hbl, ← Finset.mul_sum, hsum_b]
  have ht1_ne : (t : ℚ) + 1 ≠ 0 := by linarith [(show (0 : ℚ) ≤ t by positivity)]
  push_cast; field_simp [ht1_ne]; ring

/-- **Lemma 3.1 Tightness (Type II, `DashG09` §3.1):** For every `t ≥ 1`, taking `b k = (k + 1) / t`
and `x = (0, b₀, ..., b_{t-1}) ∈ mixingSetLP b` achieves exact equality `(1 / 2) * (1 - 1 / t)`. -/
theorem lemma3_1_mix2_tight (t : ℕ) (ht : 1 ≤ t) :
    let b : Fin t → ℚ := fun k => ((k.val + 1 : ℕ) : ℚ) / (t : ℚ)
    let x : Fin (t + 1) → ℚ := Fin.cons 0 b
    (∀ k, 0 < b k) ∧ (∀ k, b k ≤ 1) ∧ StrictMono b ∧ x ∈ mixingSetLP b ∧
    violGeIneq (mix2SetIneq b Finset.univ ⟨⟨0, ht⟩, Finset.mem_univ _⟩) x =
      (1 / 2 : ℚ) * (1 - 1 / (t : ℚ)) := by
  intro b x
  have ht_pos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
  have hb_pos : ∀ k, 0 < b k := fun k =>
    div_pos (Nat.cast_pos.mpr (by omega)) ht_pos
  have hb_le1 : ∀ k, b k ≤ 1 := fun k =>
    (div_le_one ht_pos).mpr (Nat.cast_le.mpr (by have := k.isLt; omega))
  have hb_mono : StrictMono b := fun j k hjk => by
    apply div_lt_div_of_pos_right _ ht_pos
    exact Nat.cast_lt.mpr (Nat.add_lt_add_right hjk 1)
  have hx : x ∈ mixingSetLP b := ⟨le_refl 0, fun k => by simp [x]⟩
  refine ⟨hb_pos, hb_le1, hb_mono, hx, ?_⟩
  have hmax := fin_univ_max_last ht
  have hbl : b ⟨t - 1, by omega⟩ = 1 := by
    simp only [b]
    have h1 : t - 1 + 1 = t := by omega
    rw [h1, div_self ht_pos.ne']
  have hcoeff : ∀ k : Fin t,
      mix2SetZCoeff b Finset.univ ⟨⟨0, ht⟩, Finset.mem_univ _⟩ k = 1 / (t : ℚ) := by
    intro k
    by_cases hne : ((Finset.univ : Finset (Fin t)).filter (· < k)).Nonempty
    · obtain ⟨hne', hmx⟩ := fin_univ_filter_lt_eq k hne
      have hkpos : 0 < k.val := by
        rcases hne with ⟨q, hq⟩
        have hlt : q.val < k.val := (Finset.mem_filter.mp hq).2
        omega
      simp only [mix2SetZCoeff, Finset.mem_univ, ↓reduceIte, hne', ↓reduceDIte, hmx, b]
      have hcast : (((k.val - 1 + 1 : ℕ) : ℚ)) = ((k.val : ℕ) : ℚ) := by
        exact_mod_cast (by omega : k.val - 1 + 1 = k.val)
      simp only [hcast]
      push_cast; field_simp [ht_pos.ne']; ring
    · have hk0 : k.val = 0 := by
        by_contra hne0
        exact hne ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (by change 0 < k.val; omega)⟩⟩
      simp only [mix2SetZCoeff, Finset.mem_univ, ↓reduceIte, hne, ↓reduceDIte, hmax, hbl]
      simp only [b, hk0]; norm_num
  simp only [violGeIneq, mix2SetIneq, hmax, dotProduct, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, x]
  have hsum_b : ∑ i : Fin t, b i = ((t * (t + 1) : ℕ) : ℚ) / 2 * (1 / (t : ℚ)) := by
    calc ∑ i : Fin t, b i
        = ∑ i : Fin t, ((i.val + 1 : ℕ) : ℚ) * (1 / (t : ℚ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [b]; rw [div_eq_mul_inv, one_div]
      _ = (∑ i : Fin t, ((i.val + 1 : ℕ) : ℚ)) * (1 / (t : ℚ)) :=
          (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [sum_fin_nat_val_succ]
  simp_rw [hcoeff]
  rw [hbl, ← Finset.mul_sum, hsum_b]
  push_cast; field_simp [ht_pos.ne']; ring

/-- **Corollary 3.2 (Type I, `DashG09` §3.1):** On `gePoly A b`, the violation of any `t`-term
Type I general mixing inequality `mix1GenIneq` is at most `(1 / 2) * (1 - 1 / (t + 1))`. -/
theorem corollary3_2_mix1_violation_le {m n t : ℕ} {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {Λ : Fin t → Fin m → ℚ}
    (hΛ : IsMixingMatrix I A b Λ) {x : Fin n → ℚ} (hx : x ∈ gePoly A b) :
    violGeIneq (mix1GenIneq hΛ.1 A b Λ) x ≤ (1 / 2 : ℚ) * (1 - 1 / ((t : ℚ) + 1)) := by
  let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ b)
  let hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, hΛ.1⟩, Finset.mem_univ _⟩
  have hmem := mixingSurrogate_mem_LP hΛ.1 A b Λ hx
  have hle := lemma3_1_mix1_violation_le (fun k => mirBeta_pos _) (fun k => mirBeta_le_one _)
    hΛ.2.2 Finset.univ hne hmem
  have heval := mix1GenIneq_eval_eq_surrogate hΛ.1 A b Λ x
  have hcard : ((Finset.univ : Finset (Fin t)).card : ℚ) = (t : ℚ) := by simp
  rw [hcard] at hle
  have hveq : violGeIneq (mix1GenIneq hΛ.1 A b Λ) x =
      violGeIneq (mix1SetIneq β Finset.univ hne) (mixingSurrogate hΛ.1 A b Λ x) := by
    simp only [violGeIneq]; linarith
  rw [hveq]; exact hle

/-- **Corollary 3.2 (Type II, `DashG09` §3.1):** On `gePoly A b`, the violation of any `t`-term
Type II general mixing inequality `mix2GenIneq` is at most `(1 / 2) * (1 - 1 / t)`. -/
theorem corollary3_2_mix2_violation_le {m n t : ℕ} {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {Λ : Fin t → Fin m → ℚ}
    (hΛ : IsMixingMatrix I A b Λ) {x : Fin n → ℚ} (hx : x ∈ gePoly A b) :
    violGeIneq (mix2GenIneq hΛ.1 A b Λ) x ≤ (1 / 2 : ℚ) * (1 - 1 / (t : ℚ)) := by
  let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ b)
  let hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, hΛ.1⟩, Finset.mem_univ _⟩
  have hmem := mixingSurrogate_mem_LP hΛ.1 A b Λ hx
  have hle := lemma3_1_mix2_violation_le (fun k => mirBeta_pos _) (fun k => mirBeta_le_one _)
    hΛ.2.2 Finset.univ hne hmem.2
  have heval := mix2GenIneq_eval_eq_surrogate hΛ.1 A b Λ x
  have hcard : ((Finset.univ : Finset (Fin t)).card : ℚ) = (t : ℚ) := by simp
  rw [hcard] at hle
  have hveq : violGeIneq (mix2GenIneq hΛ.1 A b Λ) x =
      violGeIneq (mix2SetIneq β Finset.univ hne) (mixingSurrogate hΛ.1 A b Λ x) := by
    simp only [violGeIneq]; linarith
  rw [hveq]; exact hle

/-- **Corollary 3.2 (`t = 1` specialization):** A `1`-term Type I mixing cut has violation at most
`1 / 4` on `gePoly A b`, and a `1`-term Type II mixing cut has violation at most `0`. -/
theorem corollary3_2_t1_bounds {m n : ℕ} {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {Λ : Fin 1 → Fin m → ℚ}
    (hΛ : IsMixingMatrix I A b Λ) {x : Fin n → ℚ} (hx : x ∈ gePoly A b) :
    violGeIneq (mix1GenIneq hΛ.1 A b Λ) x ≤ 1 / 4 ∧
    violGeIneq (mix2GenIneq hΛ.1 A b Λ) x ≤ 0 := by
  refine ⟨?_, ?_⟩
  · have h := corollary3_2_mix1_violation_le A b hΛ hx
    norm_num at h; exact h
  · have h := corollary3_2_mix2_violation_le A b hΛ hx
    norm_num at h; exact h

end ViolationBounds

/-! ## Section 3.2: Quadratic Separation MIPs (`Mix-Sep-I` & `Mix-Sep-II`) -/

section MixSep

/-- Decision variables `(λ, α, θ, z, β, δ)` of the quadratic separation MIPs `Mix-Sep-I` and
`Mix-Sep-II` with up to `t` mixing rows. -/
structure MixSepSol (m n t : ℕ) where
  lam : Fin t → Fin m → ℚ
  alpha : Fin t → Fin n → ℤ
  theta : Fin t → ℤ
  z : Fin t → ℚ
  beta : Fin t → ℚ
  delta : Fin m → ℚ

/-- Feasibility constraints of `Mix-Sep-I` and `Mix-Sep-II` at point `x̂` for `(I, A, b)`. -/
def IsMixSepFeas {m n t : ℕ} (I : Finset (Fin n)) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (xhat : Fin n → ℚ) (sol : MixSepSol m n t) : Prop :=
  (∀ k i, (Aᵀ *ᵥ sol.lam k) i = (sol.alpha k i : ℚ)) ∧
  (∀ k, ∀ i ∉ I, sol.alpha k i = 0) ∧
  (∀ k, sol.z k = (Aᵀ *ᵥ sol.lam k) ⬝ᵥ xhat - (sol.theta k : ℚ)) ∧
  (∀ k, sol.beta k = sol.lam k ⬝ᵥ b - (sol.theta k : ℚ)) ∧
  Monotone sol.beta ∧
  (∀ k, 0 ≤ sol.beta k ∧ sol.beta k ≤ 1) ∧
  (∀ j, 0 ≤ sol.delta j) ∧
  (∀ k j, -sol.lam k j ≤ sol.delta j)

/-- Objective function of `Mix-Sep-I` (`(1.9)` violation at `x̂`) for `0 < t`. -/
def MixSepSol.mix1Obj {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (xhat : Fin n → ℚ) (sol : MixSepSol m n t) : ℚ :=
  let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  let vhat : Fin m → ℚ := A *ᵥ xhat - b
  let k0 : Fin t := ⟨0, ht⟩
  sol.beta tLast - sol.delta ⬝ᵥ vhat - sol.beta k0 * sol.z k0 -
    ∑ k : Fin t, if k.val = 0 then 0 else (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k

/-- Objective function of `Mix-Sep-II` (`(1.10)` violation at `x̂`) for `0 < t`. -/
def MixSepSol.mix2Obj {m n t : ℕ} (ht : 0 < t) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (xhat : Fin n → ℚ) (sol : MixSepSol m n t) : ℚ :=
  let tLast : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  let vhat : Fin m → ℚ := A *ᵥ xhat - b
  let k0 : Fin t := ⟨0, ht⟩
  sol.beta tLast - sol.delta ⬝ᵥ vhat - (sol.beta k0 + 1 - sol.beta tLast) * sol.z k0 -
    ∑ k : Fin t, if k.val = 0 then 0 else (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k

private theorem isMirMultiplier_of_alpha {m n : ℕ} {I : Finset (Fin n)}
    {A : Matrix (Fin m) (Fin n) ℚ} {lam : Fin m → ℚ} {α : Fin n → ℤ}
    (h1 : ∀ i, (Aᵀ *ᵥ lam) i = (α i : ℚ)) (h2 : ∀ i ∉ I, α i = 0) :
    IsMirMultiplier I A lam :=
  ⟨fun i _ => ⟨α i, h1 i⟩, fun i hi => by rw [h1 i, h2 i hi, Int.cast_zero]⟩

private noncomputable def mixSepSolOfMatrix {m n t₀ t : ℕ} (ht₀ : 0 < t₀) (_hle : t₀ ≤ t)
    {I : Finset (Fin n)} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ} (xhat : Fin n → ℚ)
    {Λ₀ : Fin t₀ → Fin m → ℚ} (hΛ₀ : IsMixingMatrix I A b Λ₀) :
    MixSepSol m n t :=
  let clamp : Fin t → Fin t₀ := fun k =>
    if h : k.val < t₀ then ⟨k.val, h⟩ else ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩
  let Λ : Fin t → Fin m → ℚ := fun k => Λ₀ (clamp k)
  let α : Fin t → Fin n → ℤ := fun k i =>
    if hi : i ∈ I then Classical.choose ((hΛ₀.2.1 (clamp k)).1 i hi) else 0
  let θ : Fin t → ℤ := fun k => ⌈Λ k ⬝ᵥ b⌉ - 1
  { lam := Λ
    alpha := α
    theta := θ
    z := fun k => (Aᵀ *ᵥ Λ k) ⬝ᵥ xhat - (θ k : ℚ)
    beta := fun k => mirBeta (Λ k ⬝ᵥ b)
    delta := mixingDelta ht₀ Λ₀ }

private theorem mixGen_eval_split {m n t₀ : ℕ} (ht₀ : 0 < t₀) (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (Λ₀ : Fin t₀ → Fin m → ℚ) (xhat : Fin n → ℚ) (c0 : ℚ)
    (g : Fin t₀ → ℚ) (hg : ∀ k : Fin t₀, k.val = 0 → g k = c0) :
    let δ := mixingDelta ht₀ Λ₀
    let β := fun k : Fin t₀ => mirBeta (Λ₀ k ⬝ᵥ b)
    let z := fun k : Fin t₀ => (Aᵀ *ᵥ Λ₀ k) ⬝ᵥ xhat - ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)
    let tLast : Fin t₀ := ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩
    let ineq : GeIneq n :=
      { coeff := Aᵀ *ᵥ δ + ∑ k : Fin t₀, g k • (Aᵀ *ᵥ Λ₀ k)
        rhs := β tLast + δ ⬝ᵥ b + ∑ k : Fin t₀, g k * ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) }
    violGeIneq ineq xhat =
      β tLast - δ ⬝ᵥ (A *ᵥ xhat - b) - c0 * z ⟨0, ht₀⟩ -
        ∑ k : Fin t₀, if k.val = 0 then 0 else g k * z k := by
  intro δ β z tLast ineq
  simp only [violGeIneq, ineq, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul,
    transpose_mulVec_dot]
  have hδ_diff : δ ⬝ᵥ (A *ᵥ xhat) - δ ⬝ᵥ b = δ ⬝ᵥ (A *ᵥ xhat - b) := by
    simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hcomb : (∑ k : Fin t₀, g k * (Λ₀ k ⬝ᵥ (A *ᵥ xhat))) -
      (∑ k : Fin t₀, g k * ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) = ∑ k : Fin t₀, g k * z k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      dsimp only [z]; rw [← transpose_mulVec_dot]; ring
  have hsplit : ∑ k : Fin t₀, g k * z k =
      c0 * z ⟨0, ht₀⟩ + ∑ k : Fin t₀, if k.val = 0 then 0 else g k * z k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, ht₀⟩ : Fin t₀)),
      hg ⟨0, ht₀⟩ rfl]
    congr 1
    have h0_val : (if (⟨0, ht₀⟩ : Fin t₀).val = 0 then (0 : ℚ) else g ⟨0, ht₀⟩ * z ⟨0, ht₀⟩) = 0 := rfl
    rw [← Finset.add_sum_erase Finset.univ (fun k : Fin t₀ => if k.val = 0 then 0 else g k * z k)
      (Finset.mem_univ ⟨0, ht₀⟩), h0_val, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
    simp [hk0]
  linarith

private theorem mixSepSolOfMatrix_spec {m n t₀ t : ℕ} (ht₀ : 0 < t₀) (hle : t₀ ≤ t)
    {I : Finset (Fin n)} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (xhat : Fin n → ℚ)
    {Λ₀ : Fin t₀ → Fin m → ℚ} (hΛ₀ : IsMixingMatrix I A b Λ₀) :
    let ht : 0 < t := lt_of_lt_of_le ht₀ hle
    let sol := mixSepSolOfMatrix ht₀ hle xhat hΛ₀
    IsMixSepFeas I A b xhat sol ∧
    sol.mix1Obj ht A b xhat = violGeIneq (mix1GenIneq ht₀ A b Λ₀) xhat ∧
    sol.mix2Obj ht A b xhat = violGeIneq (mix2GenIneq ht₀ A b Λ₀) xhat := by
  intro ht sol
  let clamp : Fin t → Fin t₀ := fun k =>
    if h : k.val < t₀ then ⟨k.val, h⟩ else ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩
  have hclamp_mono : Monotone clamp := fun a c hac => by
    change a.val ≤ c.val at hac
    dsimp only [clamp]
    split_ifs <;> exact Fin.mk_le_mk.mpr (by omega)
  have hα1 : ∀ k i, (Aᵀ *ᵥ sol.lam k) i = (sol.alpha k i : ℚ) := fun k i => by
    dsimp only [sol, mixSepSolOfMatrix]
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceDIte]
      exact Classical.choose_spec ((hΛ₀.2.1 _).1 i hi)
    · simp only [hi, ↓reduceDIte, Int.cast_zero]
      exact (hΛ₀.2.1 _).2 i hi
  have hα2 : ∀ k, ∀ i ∉ I, sol.alpha k i = 0 := fun k i hi => by
    simp [sol, mixSepSolOfMatrix, hi]
  have hβ_eq : ∀ k, sol.beta k = sol.lam k ⬝ᵥ b - (sol.theta k : ℚ) := fun k => by
    dsimp only [sol, mixSepSolOfMatrix, mirBeta]
  have hfeas : IsMixSepFeas I A b xhat sol :=
    ⟨hα1, hα2, fun _ => rfl, hβ_eq, fun _ _ h => hΛ₀.2.2.monotone (hclamp_mono h),
      fun _ => ⟨(mirBeta_pos _).le, mirBeta_le_one _⟩,
      fun j => le_trans (DashG09MixingRankAndMIRProofCore.posPart_nonneg _)
        (Finset.le_sup' (fun r => DashG09MixingRankAndMIRProofCore.posPart (-Λ₀ r j))
          (Finset.mem_univ ⟨0, ht₀⟩)),
      fun k j => le_trans (DashG09MixingRankAndMIRProofCore.le_posPart _)
        (Finset.le_sup' (fun r => DashG09MixingRankAndMIRProofCore.posPart (-Λ₀ r j))
          (Finset.mem_univ _))⟩
  have hclamp_zero : clamp ⟨0, ht⟩ = ⟨0, ht₀⟩ := by simp [clamp, ht₀]
  have hclamp_last : clamp ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ =
      ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩ := by
    dsimp only [clamp]
    split_ifs with h
    · ext; change t - 1 = t₀ - 1; omega
    · rfl
  have hsum_eq : (∑ k : Fin t, if k.val = 0 then 0 else
        (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) =
      ∑ k : Fin t₀, if k.val = 0 then 0 else
        (mirBeta (Λ₀ k ⬝ᵥ b) - mirBeta (Λ₀ ⟨k.val - 1, by omega⟩ ⬝ᵥ b)) *
          ((Aᵀ *ᵥ Λ₀ k) ⬝ᵥ xhat - ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) := by
    let f : ℕ → ℚ := fun i =>
      if hi : i < t₀ then
        if i = 0 then 0 else
          (mirBeta (Λ₀ ⟨i, hi⟩ ⬝ᵥ b) - mirBeta (Λ₀ ⟨i - 1, by omega⟩ ⬝ᵥ b)) *
            ((Aᵀ *ᵥ Λ₀ ⟨i, hi⟩) ⬝ᵥ xhat - ((⌈Λ₀ ⟨i, hi⟩ ⬝ᵥ b⌉ - 1 : ℤ) : ℚ))
      else 0
    have hlhs : (∑ k : Fin t, if k.val = 0 then 0 else
        (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) = ∑ i ∈ Finset.range t, f i := by
      have h1 : ∀ k : Fin t, (if k.val = 0 then 0 else
          (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) = f k.val := fun k => by
        by_cases hk0 : k.val = 0
        · simp [f, hk0]
        · by_cases hkt : k.val < t₀
          · have hkm1 : k.val - 1 < t₀ := by omega
            simp only [f, hkt, hk0, ↓reduceDIte, ↓reduceIte, sol, mixSepSolOfMatrix, hkm1]
          · have hcl1 : clamp k = ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩ := by simp [clamp, hkt]
            have hcl2 : clamp ⟨k.val - 1, by omega⟩ = ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩ := by
              dsimp only [clamp]
              split_ifs with h
              · ext; change k.val - 1 = t₀ - 1; omega
              · rfl
            dsimp only [sol, mixSepSolOfMatrix]
            change (if k.val = 0 then 0 else
              (mirBeta (Λ₀ (clamp k) ⬝ᵥ b) - mirBeta (Λ₀ (clamp ⟨k.val - 1, _⟩) ⬝ᵥ b)) * _) = _
            rw [hcl1, hcl2]
            simp [f, hkt, hk0]
      simp_rw [h1]
      exact Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun i hi => ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    have hrhs : (∑ k : Fin t₀, if k.val = 0 then 0 else
        (mirBeta (Λ₀ k ⬝ᵥ b) - mirBeta (Λ₀ ⟨k.val - 1, by omega⟩ ⬝ᵥ b)) *
          ((Aᵀ *ᵥ Λ₀ k) ⬝ᵥ xhat - ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ))) =
        ∑ i ∈ Finset.range t₀, f i := by
      have h1 : ∀ k : Fin t₀, (if k.val = 0 then 0 else
          (mirBeta (Λ₀ k ⬝ᵥ b) - mirBeta (Λ₀ ⟨k.val - 1, by omega⟩ ⬝ᵥ b)) *
            ((Aᵀ *ᵥ Λ₀ k) ⬝ᵥ xhat - ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ))) = f k.val := fun k => by
        by_cases hk0 : k.val = 0 <;> simp [f, k.isLt, hk0]
      simp_rw [h1]
      exact Finset.sum_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun i hi => ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hlhs, hrhs, show t = t₀ + (t - t₀) by omega, Finset.sum_range_add]
    simp [f]
  have hev1 := mixGen_eval_split ht₀ A b Λ₀ xhat (mirBeta (Λ₀ ⟨0, ht₀⟩ ⬝ᵥ b))
    (fun k => if k.val = 0 then mirBeta (Λ₀ k ⬝ᵥ b)
      else mirBeta (Λ₀ k ⬝ᵥ b) - mirBeta (Λ₀ ⟨k.val - 1, by omega⟩ ⬝ᵥ b))
    (fun k hk => by simp [show k = ⟨0, ht₀⟩ from Fin.ext hk])
  have hev2 := mixGen_eval_split ht₀ A b Λ₀ xhat
    (mirBeta (Λ₀ ⟨0, ht₀⟩ ⬝ᵥ b) + 1 - mirBeta (Λ₀ ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩ ⬝ᵥ b))
    (fun k => if k.val = 0 then mirBeta (Λ₀ k ⬝ᵥ b) + 1 -
        mirBeta (Λ₀ ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩ ⬝ᵥ b)
      else mirBeta (Λ₀ k ⬝ᵥ b) - mirBeta (Λ₀ ⟨k.val - 1, by omega⟩ ⬝ᵥ b))
    (fun k hk => by simp [show k = ⟨0, ht₀⟩ from Fin.ext hk])
  have hlam0 : sol.lam ⟨0, ht⟩ = Λ₀ ⟨0, ht₀⟩ := by
    change Λ₀ (clamp ⟨0, ht⟩) = _; rw [hclamp_zero]
  have hlamLast : sol.lam ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ =
      Λ₀ ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩ := by
    change Λ₀ (clamp ⟨t - 1, _⟩) = _; rw [hclamp_last]
  have hβ0 : sol.beta ⟨0, ht⟩ = mirBeta (Λ₀ ⟨0, ht₀⟩ ⬝ᵥ b) := by
    dsimp only [sol, mixSepSolOfMatrix]; rw [← hlam0]; rfl
  have hβLast : sol.beta ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ =
      mirBeta (Λ₀ ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩ ⬝ᵥ b) := by
    dsimp only [sol, mixSepSolOfMatrix]; rw [← hlamLast]; rfl
  have hz0 : sol.z ⟨0, ht⟩ =
      (Aᵀ *ᵥ Λ₀ ⟨0, ht₀⟩) ⬝ᵥ xhat - ((⌈Λ₀ ⟨0, ht₀⟩ ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) := by
    dsimp only [sol, mixSepSolOfMatrix]; rw [← hlam0]; rfl
  have hδs : sol.delta = mixingDelta ht₀ Λ₀ := rfl
  have hif1 : (∑ k : Fin t₀, if k.val = 0 then 0 else
      (if k.val = 0 then mirBeta (Λ₀ k ⬝ᵥ b) else
        mirBeta (Λ₀ k ⬝ᵥ b) - mirBeta (Λ₀ ⟨k.val - 1, by omega⟩ ⬝ᵥ b)) *
        ((Aᵀ *ᵥ Λ₀ k) ⬝ᵥ xhat - ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ))) =
      ∑ k : Fin t₀, if k.val = 0 then 0 else
        (mirBeta (Λ₀ k ⬝ᵥ b) - mirBeta (Λ₀ ⟨k.val - 1, by omega⟩ ⬝ᵥ b)) *
          ((Aᵀ *ᵥ Λ₀ k) ⬝ᵥ xhat - ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) :=
    Finset.sum_congr rfl fun k _ => by by_cases hk : k.val = 0 <;> simp [hk]
  have hif2 : (∑ k : Fin t₀, if k.val = 0 then 0 else
      (if k.val = 0 then mirBeta (Λ₀ k ⬝ᵥ b) + 1 -
          mirBeta (Λ₀ ⟨t₀ - 1, Nat.sub_lt ht₀ Nat.zero_lt_one⟩ ⬝ᵥ b) else
        mirBeta (Λ₀ k ⬝ᵥ b) - mirBeta (Λ₀ ⟨k.val - 1, by omega⟩ ⬝ᵥ b)) *
        ((Aᵀ *ᵥ Λ₀ k) ⬝ᵥ xhat - ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ))) =
      ∑ k : Fin t₀, if k.val = 0 then 0 else
        (mirBeta (Λ₀ k ⬝ᵥ b) - mirBeta (Λ₀ ⟨k.val - 1, by omega⟩ ⬝ᵥ b)) *
          ((Aᵀ *ᵥ Λ₀ k) ⬝ᵥ xhat - ((⌈Λ₀ k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ)) :=
    Finset.sum_congr rfl fun k _ => by by_cases hk : k.val = 0 <;> simp [hk]
  refine ⟨hfeas, ?_, ?_⟩
  · have hev1' : violGeIneq (mix1GenIneq ht₀ A b Λ₀) xhat = _ := hev1
    simp only [MixSepSol.mix1Obj]
    rw [hev1', hβ0, hβLast, hz0, hδs, hsum_eq, hif1]
  · have hev2' : violGeIneq (mix2GenIneq ht₀ A b Λ₀) xhat = _ := hev2
    simp only [MixSepSol.mix2Obj]
    rw [hev2', hβ0, hβLast, hz0, hδs, hsum_eq, hif2]

private theorem trivial_zero_mixingMatrix {m n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (xhat : Fin n → ℚ) :
    let Λ : Fin 1 → Fin m → ℚ := fun _ _ => 0
    ∃ hΛ : IsMixingMatrix I A b Λ,
      violGeIneq (mix1GenIneq hΛ.1 A b Λ) xhat = 0 ∧
      violGeIneq (mix2GenIneq hΛ.1 A b Λ) xhat = 0 := by
  let Λ : Fin 1 → Fin m → ℚ := fun _ _ => 0
  have hΛ : IsMixingMatrix I A b Λ :=
    ⟨Nat.one_pos, fun _ => isMirMultiplier_zero I A, fun i j hij => by omega⟩
  have hδ : mixingDelta hΛ.1 Λ = 0 := by
    ext j; simp [mixingDelta, Λ, DashG09MixingRankAndMIRProofCore.posPart]
  have hβ0 : mirBeta (0 : ℚ) = 1 := (mirBeta_eq_one_iff 0).mpr ⟨0, rfl⟩
  have hMz : Aᵀ *ᵥ (0 : Fin m → ℚ) = 0 := Matrix.mulVec_zero _
  refine ⟨hΛ, ?_, ?_⟩
  · have hΛ0 : Λ ⟨0, Nat.one_pos⟩ = 0 := rfl
    simp [violGeIneq, mix1GenIneq, hδ, Λ, hΛ0, hβ0, hMz]
  · have hΛ0 : Λ ⟨0, Nat.one_pos⟩ = 0 := rfl
    simp [violGeIneq, mix2GenIneq, hδ, Λ, hΛ0, hβ0, hMz]

private theorem sum_jumps_telescope {t : ℕ} (ht : 0 < t) (β : Fin t → ℚ) (hmono : Monotone β)
    (z : Fin t → ℚ) (S : Finset (Fin t)) (hS_ne : S.Nonempty)
    (hS_spec : ∀ k : Fin t, k ∈ S ↔ (k.val = 0 ∨ β ⟨k.val - 1, by omega⟩ < β k)) :
    let m := S.card
    let emb : Fin m ↪ Fin t := (S.orderEmbOfFin rfl).toEmbedding
    β ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ =
      β (emb ⟨m - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩) ∧
    (β ⟨0, ht⟩ * z ⟨0, ht⟩ +
      ∑ k : Fin t, if k.val = 0 then 0 else (β k - β ⟨k.val - 1, by omega⟩) * z k) =
    β (emb ⟨0, hS_ne.card_pos⟩) * z (emb ⟨0, hS_ne.card_pos⟩) +
      ∑ r : Fin m, if r.val = 0 then 0 else
        (β (emb r) - β (emb ⟨r.val - 1, by omega⟩)) * z (emb r) := by
  intro m emb
  have hS0 : (⟨0, ht⟩ : Fin t) ∈ S := (hS_spec _).mpr (Or.inl rfl)
  have hemb_strict : StrictMono emb := (S.orderEmbOfFin rfl).strictMono
  have hemb_range : Set.range emb = (S : Set (Fin t)) := S.range_orderEmbOfFin rfl
  have hemb0 : emb ⟨0, hS_ne.card_pos⟩ = ⟨0, ht⟩ := by
    apply le_antisymm
    · have h0_rng : (⟨0, ht⟩ : Fin t) ∈ Set.range emb := hemb_range ▸ (Finset.mem_coe.mpr hS0)
      rcases h0_rng with ⟨r, hr⟩
      rw [← hr]; exact hemb_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    · exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hemb_eq_prev : ∀ (k : Fin t), k ∉ S → k.val ≠ 0 ∧ β k = β ⟨k.val - 1, by omega⟩ := by
    intro k hk
    have hnot := (hS_spec k).not.mp hk
    push Not at hnot
    exact ⟨hnot.1, le_antisymm hnot.2 (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k.val 1)))⟩
  have hconst_between : ∀ (a b : Fin t), a ≤ b →
      (∀ c : Fin t, a < c → c ≤ b → c ∉ S) → β b = β a := by
    intro a b hab hno
    have hb_lt : b.val < t := b.isLt
    have hstep : ∀ (d : ℕ) (hd : a.val + d ≤ b.val),
        (∀ c : Fin t, a.val < c.val → c.val ≤ a.val + d → c ∉ S) →
        β ⟨a.val + d, by omega⟩ = β a := by
      intro d hd hno'
      induction d with
      | zero => simp [Fin.eta]
      | succ d' ih =>
        have hc_not : (⟨a.val + d' + 1, by omega⟩ : Fin t) ∉ S :=
          hno' ⟨a.val + d' + 1, by omega⟩ (by change a.val < a.val + d' + 1; omega)
            (by change a.val + d' + 1 ≤ a.val + (d' + 1); omega)
        have heq := (hemb_eq_prev ⟨a.val + d' + 1, by omega⟩ hc_not).2
        have hp_eq : (⟨a.val + d' + 1 - 1, by omega⟩ : Fin t) = ⟨a.val + d', by omega⟩ := by
          ext; change a.val + d' + 1 - 1 = a.val + d'; omega
        have hass : (⟨a.val + (d' + 1), by omega⟩ : Fin t) = ⟨a.val + d' + 1, by omega⟩ :=
          Fin.ext (Nat.add_assoc _ _ _).symm
        rw [hp_eq] at heq
        rw [hass, heq, ih (by omega) fun c hc1 hc2 => hno' c hc1 (by omega)]
    have hdiff := hstep (b.val - a.val) (by omega) fun c hc1 hc2 =>
      hno c (Fin.lt_def.mpr hc1) (Fin.le_def.mpr (by omega))
    have hba : (⟨a.val + (b.val - a.val), by omega⟩ : Fin t) = b := by
      ext; change a.val + (b.val - a.val) = b.val; omega
    rwa [hba] at hdiff
  have hlast_eq : β ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ =
      β (emb ⟨m - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩) := by
    refine hconst_between _ _ (Fin.mk_le_mk.mpr (by
      have := (emb ⟨m - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩).isLt
      change _ ≤ t - 1; omega)) ?_
    intro c hlt _ hcS
    have hc_rng : c ∈ Set.range emb := hemb_range ▸ (Finset.mem_coe.mpr hcS)
    rcases hc_rng with ⟨r, rfl⟩
    have hr_lt := r.isLt
    have hm_pos := hS_ne.card_pos
    have hle : r ≤ ⟨m - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩ :=
      Fin.mk_le_mk.mpr (by omega)
    exact not_lt_of_ge (hemb_strict.monotone hle) hlt
  refine ⟨hlast_eq, ?_⟩
  rw [hemb0]
  congr 1
  have hsplit : (∑ k : Fin t, if k.val = 0 then 0 else
        (β k - β ⟨k.val - 1, by omega⟩) * z k) =
      ∑ k ∈ S, if k.val = 0 then 0 else (β k - β ⟨k.val - 1, by omega⟩) * z k := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_).symm
    obtain ⟨hk0, hbeq⟩ := hemb_eq_prev k hk
    simp [hk0, hbeq]
  have hS_img_sum : (∑ k ∈ S, if k.val = 0 then 0 else (β k - β ⟨k.val - 1, by omega⟩) * z k) =
      ∑ r : Fin m, if (emb r).val = 0 then 0 else
        (β (emb r) - β ⟨(emb r).val - 1, by omega⟩) * z (emb r) := by
    refine (Finset.sum_bij (fun (r : Fin m) _ => emb r)
      (fun r _ => S.orderEmbOfFin_mem rfl r)
      (fun _ _ _ _ h => hemb_strict.injective h)
      (fun k hk => by
        have hk_rng : k ∈ Set.range emb := hemb_range ▸ (Finset.mem_coe.mpr hk)
        rcases hk_rng with ⟨r, rfl⟩
        exact ⟨r, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  rw [hsplit, hS_img_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr0 : r.val = 0
  · have hr_eq : r = ⟨0, hS_ne.card_pos⟩ := Fin.ext hr0
    have he0 : (emb r).val = 0 := by rw [hr_eq, hemb0]
    simp only [hr0, he0, ↓reduceIte]
  · have hemb_ne0 : (emb r).val ≠ 0 := by
      intro h0
      have he0 : emb r = ⟨0, ht⟩ := Fin.ext h0
      rw [← hemb0] at he0
      exact absurd (hemb_strict.injective he0) (by simp [Fin.ext_iff, hr0])
    simp only [hr0, hemb_ne0, ↓reduceIte]
    have h_lt := (emb r).isLt
    have hprev_lt : emb ⟨r.val - 1, by omega⟩ ≤ ⟨(emb r).val - 1, by omega⟩ := by
      have hlt : (emb ⟨r.val - 1, by omega⟩).val < (emb r).val :=
        hemb_strict (Fin.mk_lt_mk.mpr (by omega))
      exact Fin.mk_le_mk.mpr (by change (emb ⟨r.val - 1, by omega⟩).val ≤ (emb r).val - 1; omega)
    have hprev_eq : β ⟨(emb r).val - 1, by omega⟩ = β (emb ⟨r.val - 1, by omega⟩) := by
      refine hconst_between _ _ hprev_lt fun c hc1 hc2 hcS => ?_
      have hc_rng : c ∈ Set.range emb := hemb_range ▸ (Finset.mem_coe.mpr hcS)
      rcases hc_rng with ⟨s, rfl⟩
      have hs_gt : r.val - 1 < s.val := by
        by_contra hle
        exact not_lt_of_ge (hemb_strict.monotone (Fin.mk_le_mk.mpr (not_lt.mp hle))) hc1
      have hs_lt : s.val < r.val := by
        by_contra hle
        have h1 : (emb r).val ≤ (emb s).val := hemb_strict.monotone (Fin.mk_le_mk.mpr (not_lt.mp hle))
        have h2 : (emb s).val ≤ (emb r).val - 1 := hc2
        omega
      omega
    rw [hprev_eq]

private theorem mixSep_eval_lift {m n t' : ℕ} (ht' : 0 < t') {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (xhat : Fin n → ℚ) (sol : MixSepSol m n t')
    (h1 : ∀ k i, (Aᵀ *ᵥ sol.lam k) i = (sol.alpha k i : ℚ))
    (h2 : ∀ k, ∀ i ∉ I, sol.alpha k i = 0)
    (hz : ∀ k, sol.z k = (Aᵀ *ᵥ sol.lam k) ⬝ᵥ xhat - (sol.theta k : ℚ))
    (hβ_eq : ∀ k, sol.beta k = sol.lam k ⬝ᵥ b - (sol.theta k : ℚ))
    (hβ_pos : ∀ k, 0 < sol.beta k) (hβ_le1 : ∀ k, sol.beta k ≤ 1)
    (hβ_strict : StrictMono sol.beta) :
    ∃ hΛ' : IsMixingMatrix I A b sol.lam,
      (let tLast : Fin t' := ⟨t' - 1, Nat.sub_lt ht' Nat.zero_lt_one⟩
       let k0 : Fin t' := ⟨0, ht'⟩
       violGeIneq (mix1GenIneq hΛ'.1 A b sol.lam) xhat =
         sol.beta tLast - mixingDelta hΛ'.1 sol.lam ⬝ᵥ (A *ᵥ xhat - b) -
           sol.beta k0 * sol.z k0 -
           ∑ k : Fin t', if k.val = 0 then 0 else
             (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) ∧
      (let tLast : Fin t' := ⟨t' - 1, Nat.sub_lt ht' Nat.zero_lt_one⟩
       let k0 : Fin t' := ⟨0, ht'⟩
       violGeIneq (mix2GenIneq hΛ'.1 A b sol.lam) xhat =
         sol.beta tLast - mixingDelta hΛ'.1 sol.lam ⬝ᵥ (A *ᵥ xhat - b) -
           (sol.beta k0 + 1 - sol.beta tLast) * sol.z k0 -
           ∑ k : Fin t', if k.val = 0 then 0 else
             (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) := by
  have hmir : ∀ k : Fin t', ⌈sol.lam k ⬝ᵥ b⌉ = sol.theta k + 1 ∧ mirBeta (sol.lam k ⬝ᵥ b) = sol.beta k :=
    fun k => mirBeta_eq_of_sub_int (hβ_pos k) (hβ_le1 k) (hβ_eq k).symm
  have hΛ' : IsMixingMatrix I A b sol.lam :=
    ⟨ht', fun k => isMirMultiplier_of_alpha (h1 k) (h2 k), fun a c hac => by
      dsimp only; rw [(hmir a).2, (hmir c).2]; exact hβ_strict hac⟩
  refine ⟨hΛ', ?_, ?_⟩
  · have hev := mixGen_eval_split ht' A b sol.lam xhat (mirBeta (sol.lam ⟨0, ht'⟩ ⬝ᵥ b))
      (fun k => if k.val = 0 then mirBeta (sol.lam k ⬝ᵥ b)
        else mirBeta (sol.lam k ⬝ᵥ b) - mirBeta (sol.lam ⟨k.val - 1, by omega⟩ ⬝ᵥ b))
      (fun k hk => by simp [show k = ⟨0, ht'⟩ from Fin.ext hk])
    change violGeIneq (mix1GenIneq hΛ'.1 A b sol.lam) xhat = _
    dsimp only [mix1GenIneq]
    rw [hev]
    have hz_eq : ∀ k, (Aᵀ *ᵥ sol.lam k) ⬝ᵥ xhat - ((⌈sol.lam k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) = sol.z k :=
      fun k => by rw [(hmir k).1]; simp [hz k]
    simp_rw [fun k => (hmir k).2, hz_eq]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : k.val = 0 <;> simp [hk]
  · have hev := mixGen_eval_split ht' A b sol.lam xhat
      (mirBeta (sol.lam ⟨0, ht'⟩ ⬝ᵥ b) + 1 - mirBeta (sol.lam ⟨t' - 1, Nat.sub_lt ht' Nat.zero_lt_one⟩ ⬝ᵥ b))
      (fun k => if k.val = 0 then mirBeta (sol.lam k ⬝ᵥ b) + 1 -
          mirBeta (sol.lam ⟨t' - 1, Nat.sub_lt ht' Nat.zero_lt_one⟩ ⬝ᵥ b)
        else mirBeta (sol.lam k ⬝ᵥ b) - mirBeta (sol.lam ⟨k.val - 1, by omega⟩ ⬝ᵥ b))
      (fun k hk => by simp [show k = ⟨0, ht'⟩ from Fin.ext hk])
    change violGeIneq (mix2GenIneq hΛ'.1 A b sol.lam) xhat = _
    dsimp only [mix2GenIneq]
    rw [hev]
    have hz_eq : ∀ k, (Aᵀ *ᵥ sol.lam k) ⬝ᵥ xhat - ((⌈sol.lam k ⬝ᵥ b⌉ - 1 : ℤ) : ℚ) = sol.z k :=
      fun k => by rw [(hmir k).1]; simp [hz k]
    simp_rw [fun k => (hmir k).2, hz_eq]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : k.val = 0 <;> simp [hk]

private theorem mixSepI_matrix_of_sol {m n t : ℕ} (ht : 0 < t) {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {xhat : Fin n → ℚ} (hx : xhat ∈ gePoly A b)
    {sol : MixSepSol m n t} (hfeas : IsMixSepFeas I A b xhat sol) :
    ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ) (hΛ' : IsMixingMatrix I A b Λ'),
      t' ≤ t ∧ sol.mix1Obj ht A b xhat ≤ violGeIneq (mix1GenIneq hΛ'.1 A b Λ') xhat := by
  let vhat : Fin m → ℚ := A *ᵥ xhat - b
  have hv_nn : ∀ j, 0 ≤ vhat j := fun j => sub_nonneg.mpr (hx j)
  by_cases hall0 : sol.beta ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ = 0
  · have hβ0 : ∀ k : Fin t, sol.beta k = 0 := fun k =>
      le_antisymm (hall0 ▸ hfeas.2.2.2.2.1 (Fin.mk_le_mk.mpr (by have := k.isLt; change k.val ≤ t - 1; omega)))
        (hfeas.2.2.2.2.2.1 k).1
    obtain ⟨hΛ, hviol, _⟩ := trivial_zero_mixingMatrix I A b xhat
    refine ⟨1, fun _ _ => 0, hΛ, ht, ?_⟩
    have hδv : 0 ≤ sol.delta ⬝ᵥ vhat :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hfeas.2.2.2.2.2.2.1 j) (hv_nn j)
    have hsum0 : (∑ k : Fin t, if k.val = 0 then 0 else
        (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) = 0 :=
      Finset.sum_eq_zero fun k _ => by split_ifs <;> simp [hβ0]
    simp only [MixSepSol.mix1Obj, hsum0]
    simp only [hβ0, zero_mul, sub_zero, hviol]; linarith
  · have hlast_pos : 0 < sol.beta ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ :=
      lt_of_le_of_ne (hfeas.2.2.2.2.2.1 _).1 (Ne.symm hall0)
    let S : Finset (Fin t) := Finset.univ.filter fun k =>
      k.val = 0 ∨ sol.beta ⟨k.val - 1, by omega⟩ < sol.beta k
    have hS_ne : S.Nonempty := ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
    obtain ⟨hlast_t, hsum_t⟩ := sum_jumps_telescope ht sol.beta hfeas.2.2.2.2.1 sol.z S hS_ne
      (fun k => by simp [S])
    let m' := S.card
    let emb : Fin m' ↪ Fin t := (S.orderEmbOfFin rfl).toEmbedding
    have hemb_strict : StrictMono emb := (S.orderEmbOfFin rfl).strictMono
    have hemb_mem : ∀ r : Fin m', emb r ∈ S := fun r => S.orderEmbOfFin_mem rfl r
    have hβ_emb_strict : StrictMono (fun r : Fin m' => sol.beta (emb r)) := by
      intro r₁ r₂ hr
      have hr2_mem := (Finset.mem_filter.mp (hemb_mem r₂)).2
      have hemb_ne0 : (emb r₂).val ≠ 0 := by
        intro h0; have hlt : (emb r₁).val < (emb r₂).val := hemb_strict hr; omega
      have hle : (emb r₁).val ≤ (emb r₂).val - 1 := by
        have hlt : (emb r₁).val < (emb r₂).val := hemb_strict hr; omega
      exact lt_of_le_of_lt (hfeas.2.2.2.2.1 (Fin.mk_le_mk.mpr hle)) (hr2_mem.resolve_left hemb_ne0)
    by_cases h0_pos : 0 < sol.beta (emb ⟨0, hS_ne.card_pos⟩)
    · let sol' : MixSepSol m n m' :=
        ⟨fun r => sol.lam (emb r), fun r => sol.alpha (emb r), fun r => sol.theta (emb r),
         fun r => sol.z (emb r), fun r => sol.beta (emb r), sol.delta⟩
      obtain ⟨hΛ', hev1, _⟩ := mixSep_eval_lift hS_ne.card_pos A b xhat sol'
        (fun r => hfeas.1 (emb r)) (fun r => hfeas.2.1 (emb r)) (fun r => hfeas.2.2.1 (emb r))
        (fun r => hfeas.2.2.2.1 (emb r))
        (fun r => lt_of_lt_of_le h0_pos (hβ_emb_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
        (fun r => (hfeas.2.2.2.2.2.1 (emb r)).2) hβ_emb_strict
      have hδ_le : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat ≤ sol.delta ⬝ᵥ vhat :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (Finset.sup'_le _ _ fun r _ =>
            DashG09MixingRankAndMIRProofCore.posPart_le_of_le (hfeas.2.2.2.2.2.2.2 (emb r) j)
              (hfeas.2.2.2.2.2.2.1 j)) (hv_nn j)
      refine ⟨m', sol'.lam, hΛ', by simpa [m'] using Finset.card_le_univ S, ?_⟩
      simp only [MixSepSol.mix1Obj]
      have hlast_t' : sol.beta ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ =
          sol.beta (emb ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩) := hlast_t
      have hsum_t' : (sol.beta ⟨0, ht⟩ * sol.z ⟨0, ht⟩ +
          ∑ k : Fin t, if k.val = 0 then 0 else
            (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) =
          sol.beta (emb ⟨0, hS_ne.card_pos⟩) * sol.z (emb ⟨0, hS_ne.card_pos⟩) +
          ∑ r : Fin m', if r.val = 0 then 0 else
            (sol.beta (emb r) - sol.beta (emb ⟨r.val - 1, by omega⟩)) * sol.z (emb r) := hsum_t
      have hv_eq : sol.delta ⬝ᵥ (A *ᵥ xhat - b) = sol.delta ⬝ᵥ vhat := rfl
      have hv_eq' : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ (A *ᵥ xhat - b) =
          mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat := rfl
      rw [hv_eq]
      rw [hv_eq'] at hev1
      linarith [hev1, hlast_t', hsum_t', hδ_le]
    · have h0_eq : sol.beta (emb ⟨0, hS_ne.card_pos⟩) = 0 :=
        le_antisymm (not_lt.mp h0_pos) (hfeas.2.2.2.2.2.1 _).1
      have hm'_ge2 : 2 ≤ m' := by
        by_contra hm1
        have hm1' : m' = 1 := by have := hS_ne.card_pos; omega
        have h1 : (⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩ : Fin m') =
            ⟨0, hS_ne.card_pos⟩ := by ext; omega
        rw [h1, h0_eq] at hlast_t; linarith
      obtain ⟨m'', hm''⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m' ≠ 0)
      have hm''_pos : 0 < m'' := by omega
      let emb' : Fin m'' ↪ Fin t := ⟨fun u => emb ⟨u.val + 1, by omega⟩, fun a c h => by
        have := hemb_strict.injective h; ext; exact Nat.succ.inj (congrArg Fin.val this)⟩
      let sol' : MixSepSol m n m'' :=
        ⟨fun u => sol.lam (emb' u), fun u => sol.alpha (emb' u), fun u => sol.theta (emb' u),
         fun u => sol.z (emb' u), fun u => sol.beta (emb' u), sol.delta⟩
      have hβ'_strict : StrictMono sol'.beta := fun a c hac =>
        hβ_emb_strict (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hac 1))
      have hβ'_pos : ∀ u : Fin m'', 0 < sol'.beta u := fun u => by
        rw [← h0_eq]; exact hβ_emb_strict (Fin.mk_lt_mk.mpr (by omega))
      obtain ⟨hΛ', hev1, _⟩ := mixSep_eval_lift hm''_pos A b xhat sol'
        (fun u => hfeas.1 (emb' u)) (fun u => hfeas.2.1 (emb' u)) (fun u => hfeas.2.2.1 (emb' u))
        (fun u => hfeas.2.2.2.1 (emb' u)) hβ'_pos
        (fun u => (hfeas.2.2.2.2.2.1 (emb' u)).2) hβ'_strict
      have hδ_le : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat ≤ sol.delta ⬝ᵥ vhat :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (Finset.sup'_le _ _ fun u _ =>
            DashG09MixingRankAndMIRProofCore.posPart_le_of_le (hfeas.2.2.2.2.2.2.2 (emb' u) j)
              (hfeas.2.2.2.2.2.2.1 j)) (hv_nn j)
      have hlast_shift : emb ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩ =
          emb' ⟨m'' - 1, Nat.sub_lt hm''_pos Nat.zero_lt_one⟩ := by
        dsimp only [emb']
        exact congrArg emb (Fin.ext (by dsimp; omega))
      have hsum_shift : (sol.beta (emb ⟨0, hS_ne.card_pos⟩) * sol.z (emb ⟨0, hS_ne.card_pos⟩) +
          ∑ r : Fin m', if r.val = 0 then 0 else
            (sol.beta (emb r) - sol.beta (emb ⟨r.val - 1, by omega⟩)) * sol.z (emb r)) =
          sol'.beta ⟨0, hm''_pos⟩ * sol'.z ⟨0, hm''_pos⟩ +
          ∑ u : Fin m'', if u.val = 0 then 0 else
            (sol'.beta u - sol'.beta ⟨u.val - 1, by omega⟩) * sol'.z u := by
        rw [h0_eq, zero_mul, zero_add]
        let f : Fin (m'' + 1) → ℚ := fun r =>
          if r.val = 0 then 0 else
            (sol.beta (emb ⟨r.val, by omega⟩) - sol.beta (emb ⟨r.val - 1, by omega⟩)) *
              sol.z (emb ⟨r.val, by omega⟩)
        have hl : (∑ r : Fin m', if r.val = 0 then 0 else
            (sol.beta (emb r) - sol.beta (emb ⟨r.val - 1, by omega⟩)) * sol.z (emb r)) =
            ∑ r : Fin (m'' + 1), f r :=
          Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using h))
            (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun r _ => rfl)
        have hf0 : f 0 = 0 := rfl
        rw [hl, Fin.sum_univ_succ, hf0, zero_add,
          ← Finset.add_sum_erase Finset.univ (fun k : Fin m'' => f k.succ)
            (Finset.mem_univ ⟨0, hm''_pos⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase Finset.univ
            (fun u : Fin m'' => if u.val = 0 then 0 else (sol'.beta u - sol'.beta ⟨u.val - 1, by omega⟩) * sol'.z u)
            (Finset.mem_univ ⟨0, hm''_pos⟩)]
        have hemb'_apply : ∀ u : Fin m'', emb' u = emb ⟨u.val + 1, by omega⟩ := fun _ => rfl
        have hhead : f (Fin.succ ⟨0, hm''_pos⟩) = sol'.beta ⟨0, hm''_pos⟩ * sol'.z ⟨0, hm''_pos⟩ := by
          dsimp only [f, sol']
          rw [hemb'_apply]
          simp [h0_eq]
        have hzero : (if (⟨0, hm''_pos⟩ : Fin m'').val = 0 then (0 : ℚ) else
            (sol'.beta ⟨0, hm''_pos⟩ - sol'.beta ⟨0 - 1, by omega⟩) * sol'.z ⟨0, hm''_pos⟩) = 0 := rfl
        rw [hhead, hzero, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu0 : u.val ≠ 0 := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
        have hu1 : u.val + 1 ≠ 0 := Nat.succ_ne_zero _
        dsimp only [f, sol']
        rw [hemb'_apply, hemb'_apply]
        simp only [Fin.val_succ, hu1, hu0, ↓reduceIte, Nat.add_sub_cancel]
        have hsub1 : (⟨u.val, by omega⟩ : Fin m') = ⟨u.val - 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hsub1]
      have hm''_le : m'' ≤ t := by
        have : m' ≤ t := by simpa [m'] using Finset.card_le_univ S
        omega
      refine ⟨m'', sol'.lam, hΛ', hm''_le, ?_⟩
      simp only [MixSepSol.mix1Obj]
      have hlast_full : sol.beta ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ =
          sol'.beta ⟨m'' - 1, Nat.sub_lt hm''_pos Nat.zero_lt_one⟩ := by
        rw [hlast_t, hlast_shift]
      have hsum_t' : (sol.beta ⟨0, ht⟩ * sol.z ⟨0, ht⟩ +
          ∑ k : Fin t, if k.val = 0 then 0 else
            (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) =
          sol.beta (emb ⟨0, hS_ne.card_pos⟩) * sol.z (emb ⟨0, hS_ne.card_pos⟩) +
          ∑ r : Fin m', if r.val = 0 then 0 else
            (sol.beta (emb r) - sol.beta (emb ⟨r.val - 1, by omega⟩)) * sol.z (emb r) := hsum_t
      have hsum_full := hsum_t'.trans hsum_shift
      have hv_eq : sol.delta ⬝ᵥ (A *ᵥ xhat - b) = sol.delta ⬝ᵥ vhat := rfl
      have hv_eq' : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ (A *ᵥ xhat - b) =
          mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat := rfl
      rw [hv_eq]
      rw [hv_eq'] at hev1
      linarith [hev1, hlast_full, hsum_full, hδ_le]

private theorem mixSepII_matrix_of_sol {m n t : ℕ} (ht : 0 < t) {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {xhat : Fin n → ℚ} (hx : xhat ∈ gePoly A b)
    {sol : MixSepSol m n t} (hfeas : IsMixSepFeas I A b xhat sol) :
    ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ) (hΛ' : IsMixingMatrix I A b Λ'),
      t' ≤ t ∧ sol.mix2Obj ht A b xhat ≤ violGeIneq (mix2GenIneq hΛ'.1 A b Λ') xhat := by
  let vhat : Fin m → ℚ := A *ᵥ xhat - b
  have hv_nn : ∀ j, 0 ≤ vhat j := fun j => sub_nonneg.mpr (hx j)
  by_cases hconst : sol.beta ⟨0, ht⟩ = sol.beta ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩
  · have hβ_eq : ∀ k : Fin t, sol.beta k = sol.beta ⟨0, ht⟩ := fun k =>
      le_antisymm (hconst ▸ hfeas.2.2.2.2.1 (Fin.mk_le_mk.mpr (by have := k.isLt; change k.val ≤ t - 1; omega)))
        (hfeas.2.2.2.2.1 (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    obtain ⟨hΛ, _, hviol⟩ := trivial_zero_mixingMatrix I A b xhat
    refine ⟨1, fun _ _ => 0, hΛ, ht, ?_⟩
    have hsum0 : (∑ k : Fin t, if k.val = 0 then 0 else
        (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) = 0 :=
      Finset.sum_eq_zero fun k _ => by split_ifs <;> simp [hβ_eq]
    have hdiff_z : sol.beta ⟨0, ht⟩ - sol.z ⟨0, ht⟩ = -(sol.lam ⟨0, ht⟩ ⬝ᵥ vhat) := by
      rw [hfeas.2.2.2.1 ⟨0, ht⟩, hfeas.2.2.1 ⟨0, ht⟩, transpose_mulVec_dot]
      have hl : sol.lam ⟨0, ht⟩ ⬝ᵥ b - sol.lam ⟨0, ht⟩ ⬝ᵥ (A *ᵥ xhat) =
          -(sol.lam ⟨0, ht⟩ ⬝ᵥ vhat) := by
        simp only [vhat, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
      linarith [hl]
    have hnn : 0 ≤ (sol.delta + sol.lam ⟨0, ht⟩) ⬝ᵥ vhat :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (by
          change 0 ≤ sol.delta j + sol.lam ⟨0, ht⟩ j
          linarith [hfeas.2.2.2.2.2.2.2 ⟨0, ht⟩ j]) (hv_nn j)
    have hdot_split : (sol.delta + sol.lam ⟨0, ht⟩) ⬝ᵥ vhat =
        sol.delta ⬝ᵥ vhat + sol.lam ⟨0, ht⟩ ⬝ᵥ vhat := by
      simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [MixSepSol.mix2Obj, ← hconst, hsum0, sub_zero, add_sub_cancel_left, one_mul, hviol]
    have hv_eq : sol.delta ⬝ᵥ (A *ᵥ xhat - b) = sol.delta ⬝ᵥ vhat := rfl
    rw [hv_eq]
    linarith [hdiff_z, hnn, hdot_split]
  · let S : Finset (Fin t) := Finset.univ.filter fun k =>
      k.val = 0 ∨ sol.beta ⟨k.val - 1, by omega⟩ < sol.beta k
    have hS_ne : S.Nonempty := ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
    obtain ⟨hlast_t, hsum_t⟩ := sum_jumps_telescope ht sol.beta hfeas.2.2.2.2.1 sol.z S hS_ne
      (fun k => by simp [S])
    let m' := S.card
    let emb : Fin m' ↪ Fin t := (S.orderEmbOfFin rfl).toEmbedding
    have hemb_strict : StrictMono emb := (S.orderEmbOfFin rfl).strictMono
    have hemb_mem : ∀ r : Fin m', emb r ∈ S := fun r => S.orderEmbOfFin_mem rfl r
    have hβ_emb_strict : StrictMono (fun r : Fin m' => sol.beta (emb r)) := by
      intro r₁ r₂ hr
      have hr2_mem := (Finset.mem_filter.mp (hemb_mem r₂)).2
      have hemb_ne0 : (emb r₂).val ≠ 0 := by
        intro h0; have hlt : (emb r₁).val < (emb r₂).val := hemb_strict hr; omega
      have hle : (emb r₁).val ≤ (emb r₂).val - 1 := by
        have hlt : (emb r₁).val < (emb r₂).val := hemb_strict hr; omega
      exact lt_of_le_of_lt (hfeas.2.2.2.2.1 (Fin.mk_le_mk.mpr hle)) (hr2_mem.resolve_left hemb_ne0)
    have hemb0 : emb ⟨0, hS_ne.card_pos⟩ = ⟨0, ht⟩ := by
      apply le_antisymm
      · have h0_mem : (⟨0, ht⟩ : Fin t) ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [S.range_orderEmbOfFin rfl]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        rcases h0_mem with ⟨r, hr⟩
        change (S.orderEmbOfFin rfl) ⟨0, hS_ne.card_pos⟩ ≤ ⟨0, ht⟩
        rw [← hr]; exact (S.orderEmbOfFin rfl).strictMono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      · exact Fin.mk_le_mk.mpr (Nat.zero_le _)
    have hm'_ge2 : 2 ≤ m' := by
      by_contra hm1
      have hm1' : m' = 1 := by have := hS_ne.card_pos; omega
      have h1 : (⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩ : Fin m') =
          ⟨0, hS_ne.card_pos⟩ := Fin.ext (by change m' - 1 = 0; omega)
      rw [h1, hemb0] at hlast_t; exact hconst hlast_t.symm
    have hm'_le_t : m' ≤ t := by simpa [m'] using Finset.card_le_univ S
    by_cases h0_pos : 0 < sol.beta (emb ⟨0, hS_ne.card_pos⟩)
    · let sol' : MixSepSol m n m' :=
        ⟨fun r => sol.lam (emb r), fun r => sol.alpha (emb r), fun r => sol.theta (emb r),
         fun r => sol.z (emb r), fun r => sol.beta (emb r), sol.delta⟩
      obtain ⟨hΛ', _, hev2⟩ := mixSep_eval_lift hS_ne.card_pos A b xhat sol'
        (fun r => hfeas.1 (emb r)) (fun r => hfeas.2.1 (emb r)) (fun r => hfeas.2.2.1 (emb r))
        (fun r => hfeas.2.2.2.1 (emb r))
        (fun r => lt_of_lt_of_le h0_pos (hβ_emb_strict.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))))
        (fun r => (hfeas.2.2.2.2.2.1 (emb r)).2) hβ_emb_strict
      have hδ_le : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat ≤ sol.delta ⬝ᵥ vhat :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
          (Finset.sup'_le _ _ fun r _ =>
            DashG09MixingRankAndMIRProofCore.posPart_le_of_le (hfeas.2.2.2.2.2.2.2 (emb r) j)
              (hfeas.2.2.2.2.2.2.1 j)) (hv_nn j)
      refine ⟨m', sol'.lam, hΛ', hm'_le_t, ?_⟩
      simp only [MixSepSol.mix2Obj]
      have hlast_t' : sol.beta ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ =
          sol.beta (emb ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩) := hlast_t
      have hsum_t' : (sol.beta ⟨0, ht⟩ * sol.z ⟨0, ht⟩ +
          ∑ k : Fin t, if k.val = 0 then 0 else
            (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) =
          sol.beta (emb ⟨0, hS_ne.card_pos⟩) * sol.z (emb ⟨0, hS_ne.card_pos⟩) +
          ∑ r : Fin m', if r.val = 0 then 0 else
            (sol.beta (emb r) - sol.beta (emb ⟨r.val - 1, by omega⟩)) * sol.z (emb r) := hsum_t
      have hsum_k : (∑ k : Fin t, if k.val = 0 then 0 else
          (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) =
          ∑ r : Fin m', if r.val = 0 then 0 else
            (sol.beta (emb r) - sol.beta (emb ⟨r.val - 1, by omega⟩)) * sol.z (emb r) := by
        rw [← hemb0] at hsum_t'; linarith [hsum_t']
      have hv_eq : sol.delta ⬝ᵥ (A *ᵥ xhat - b) = sol.delta ⬝ᵥ vhat := rfl
      have hv_eq' : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ (A *ᵥ xhat - b) =
          mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat := rfl
      rw [hlast_t', ← hemb0, hsum_k, hv_eq]
      rw [hv_eq'] at hev2
      linarith [hev2, hδ_le]
    · have h0_eq : sol.beta (emb ⟨0, hS_ne.card_pos⟩) = 0 :=
        le_antisymm (not_lt.mp h0_pos) (hfeas.2.2.2.2.2.1 _).1
      obtain ⟨m'', hm''⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m' ≠ 0)
      have hm''_pos : 0 < m'' := by omega
      have hsum_m'' : (∑ k : Fin t, if k.val = 0 then 0 else
          (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) =
          sol.beta (emb ⟨1, by omega⟩) * sol.z (emb ⟨1, by omega⟩) +
          ∑ u : Fin m'', if u.val = 0 then 0 else
            (sol.beta (emb ⟨u.val + 1, by omega⟩) - sol.beta (emb ⟨u.val, by omega⟩)) *
              sol.z (emb ⟨u.val + 1, by omega⟩) := by
        have hsum_t' : (sol.beta ⟨0, ht⟩ * sol.z ⟨0, ht⟩ +
            ∑ k : Fin t, if k.val = 0 then 0 else
              (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) =
            sol.beta (emb ⟨0, hS_ne.card_pos⟩) * sol.z (emb ⟨0, hS_ne.card_pos⟩) +
            ∑ r : Fin m', if r.val = 0 then 0 else
              (sol.beta (emb r) - sol.beta (emb ⟨r.val - 1, by omega⟩)) * sol.z (emb r) := hsum_t
        have ht1 : (∑ k : Fin t, if k.val = 0 then 0 else
            (sol.beta k - sol.beta ⟨k.val - 1, by omega⟩) * sol.z k) =
            ∑ r : Fin m', if r.val = 0 then 0 else
              (sol.beta (emb r) - sol.beta (emb ⟨r.val - 1, by omega⟩)) * sol.z (emb r) := by
          rw [← hemb0] at hsum_t'; linarith [hsum_t']
        rw [ht1]
        let f : Fin (m'' + 1) → ℚ := fun r =>
          if r.val = 0 then 0 else
            (sol.beta (emb ⟨r.val, by omega⟩) - sol.beta (emb ⟨r.val - 1, by omega⟩)) *
              sol.z (emb ⟨r.val, by omega⟩)
        have hl : (∑ r : Fin m', if r.val = 0 then 0 else
            (sol.beta (emb r) - sol.beta (emb ⟨r.val - 1, by omega⟩)) * sol.z (emb r)) =
            ∑ r : Fin (m'' + 1), f r :=
          Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using h))
            (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun r _ => rfl)
        have hf0 : f 0 = 0 := rfl
        rw [hl, Fin.sum_univ_succ, hf0, zero_add,
          ← Finset.add_sum_erase Finset.univ (fun k : Fin m'' => f k.succ)
            (Finset.mem_univ ⟨0, hm''_pos⟩)]
        conv_rhs =>
          rw [← Finset.add_sum_erase Finset.univ
            (fun u : Fin m'' => if u.val = 0 then 0 else
              (sol.beta (emb ⟨u.val + 1, by omega⟩) - sol.beta (emb ⟨u.val, by omega⟩)) *
                sol.z (emb ⟨u.val + 1, by omega⟩))
            (Finset.mem_univ ⟨0, hm''_pos⟩)]
        have hf1 : f (Fin.succ ⟨0, hm''_pos⟩) =
            sol.beta (emb ⟨1, by omega⟩) * sol.z (emb ⟨1, by omega⟩) := by
          simp [f, h0_eq]
        have hzero : (if (⟨0, hm''_pos⟩ : Fin m'').val = 0 then (0 : ℚ) else
            (sol.beta (emb ⟨0 + 1, by omega⟩) - sol.beta (emb ⟨0, by omega⟩)) *
              sol.z (emb ⟨0 + 1, by omega⟩)) = 0 := rfl
        rw [hf1, hzero, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu0 : u.val ≠ 0 := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
        have hu1 : u.val + 1 ≠ 0 := Nat.succ_ne_zero _
        dsimp only [f]
        simp only [Fin.val_succ, hu1, hu0, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hlast1 : sol.beta (emb ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩) = 1
      · -- Drop row `0`: keep `emb 1 .. emb m''` (`m''` rows).
        let emb' : Fin m'' ↪ Fin t := ⟨fun u => emb ⟨u.val + 1, by omega⟩, fun a c h => by
          have := hemb_strict.injective h; ext; exact Nat.succ.inj (congrArg Fin.val this)⟩
        let sol' : MixSepSol m n m'' :=
          ⟨fun u => sol.lam (emb' u), fun u => sol.alpha (emb' u), fun u => sol.theta (emb' u),
           fun u => sol.z (emb' u), fun u => sol.beta (emb' u), sol.delta⟩
        have hβ'_strict : StrictMono sol'.beta := fun a c hac =>
          hβ_emb_strict (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hac 1))
        have hβ'_pos : ∀ u : Fin m'', 0 < sol'.beta u := fun u => by
          rw [← h0_eq]; exact hβ_emb_strict (Fin.mk_lt_mk.mpr (by omega))
        obtain ⟨hΛ', _, hev2⟩ := mixSep_eval_lift hm''_pos A b xhat sol'
          (fun u => hfeas.1 (emb' u)) (fun u => hfeas.2.1 (emb' u)) (fun u => hfeas.2.2.1 (emb' u))
          (fun u => hfeas.2.2.2.1 (emb' u)) hβ'_pos
          (fun u => (hfeas.2.2.2.2.2.1 (emb' u)).2) hβ'_strict
        have hδ_le : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat ≤ sol.delta ⬝ᵥ vhat :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (Finset.sup'_le _ _ fun u _ =>
              DashG09MixingRankAndMIRProofCore.posPart_le_of_le (hfeas.2.2.2.2.2.2.2 (emb' u) j)
                (hfeas.2.2.2.2.2.2.1 j)) (hv_nn j)
        have hlast_shift : emb ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩ =
            emb' ⟨m'' - 1, Nat.sub_lt hm''_pos Nat.zero_lt_one⟩ := by
          dsimp only [emb']; exact congrArg emb (Fin.ext (by dsimp; omega))
        refine ⟨m'', sol'.lam, hΛ', by omega, ?_⟩
        simp only [MixSepSol.mix2Obj]
        rw [hlast_t, hlast1, ← hemb0, h0_eq, hsum_m'']
        have hlast' : sol'.beta ⟨m'' - 1, Nat.sub_lt hm''_pos Nat.zero_lt_one⟩ = 1 := by
          simpa [sol', ← hlast_shift] using hlast1
        have hev2' : violGeIneq (mix2GenIneq hΛ'.1 A b sol'.lam) xhat = _ := hev2
        rw [hlast'] at hev2'
        have hsum_drop : (∑ u : Fin m'', if u.val = 0 then 0 else
            (sol'.beta u - sol'.beta ⟨u.val - 1, by omega⟩) * sol'.z u) =
            ∑ u : Fin m'', if u.val = 0 then 0 else
              (sol.beta (emb ⟨u.val + 1, by omega⟩) - sol.beta (emb ⟨u.val, by omega⟩)) *
                sol.z (emb ⟨u.val + 1, by omega⟩) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu0 : u.val = 0
          · simp [hu0]
          · have hemb'_apply : ∀ v : Fin m'', emb' v = emb ⟨v.val + 1, by omega⟩ := fun _ => rfl
            dsimp only [sol']
            simp only [hu0, ↓reduceIte]
            rw [hemb'_apply, hemb'_apply]
            have heq_idx : (⟨u.val - 1 + 1, by omega⟩ : Fin m') = ⟨u.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq_idx]
        rw [hev2', hsum_drop]
        have hz0' : sol'.z ⟨0, hm''_pos⟩ = sol.z (emb ⟨1, by omega⟩) := rfl
        have hβ0' : sol'.beta ⟨0, hm''_pos⟩ = sol.beta (emb ⟨1, by omega⟩) := rfl
        rw [hz0', hβ0']
        have hv_eq : sol.delta ⬝ᵥ (A *ᵥ xhat - b) = sol.delta ⬝ᵥ vhat := rfl
        have hv_eq' : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ (A *ᵥ xhat - b) =
            mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat := rfl
        rw [hv_eq, hv_eq']
        linarith
      · -- Cyclic shift: `(emb 1 .. emb m'', emb 0)` with `θ'_last = θ₀ - 1` (`β'_last = 1`).
        have hlast_lt1 : sol.beta (emb ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩) < 1 :=
          lt_of_le_of_ne (hfeas.2.2.2.2.2.1 _).2 hlast1
        let shiftIdx : Fin m' → Fin m' := fun r =>
          if hr : r.val + 1 < m' then ⟨r.val + 1, hr⟩ else ⟨0, hS_ne.card_pos⟩
        let sol' : MixSepSol m n m' :=
          { lam := fun r => sol.lam (emb (shiftIdx r))
            alpha := fun r => sol.alpha (emb (shiftIdx r))
            theta := fun r => if r.val + 1 < m' then sol.theta (emb (shiftIdx r))
              else sol.theta (emb ⟨0, hS_ne.card_pos⟩) - 1
            z := fun r => if r.val + 1 < m' then sol.z (emb (shiftIdx r))
              else sol.z (emb ⟨0, hS_ne.card_pos⟩) + 1
            beta := fun r => if r.val + 1 < m' then sol.beta (emb (shiftIdx r)) else 1
            delta := sol.delta }
        have hβ'_eq : ∀ r, sol'.beta r = sol'.lam r ⬝ᵥ b - (sol'.theta r : ℚ) := fun r => by
          dsimp only [sol']
          split_ifs with hr
          · exact hfeas.2.2.2.1 _
          · have h0 := hfeas.2.2.2.1 (emb ⟨0, hS_ne.card_pos⟩)
            simp only [shiftIdx, hr, ↓reduceDIte]
            rw [h0_eq] at h0; push_cast; linarith
        have hz'_eq : ∀ r, sol'.z r = (Aᵀ *ᵥ sol'.lam r) ⬝ᵥ xhat - (sol'.theta r : ℚ) := fun r => by
          dsimp only [sol']
          split_ifs with hr
          · exact hfeas.2.2.1 _
          · simp only [shiftIdx, hr, ↓reduceDIte]
            rw [hfeas.2.2.1 (emb ⟨0, hS_ne.card_pos⟩)]; push_cast; ring
        have hβ'_pos : ∀ r, 0 < sol'.beta r := fun r => by
          dsimp only [sol']
          split_ifs with hr
          · have hs_eq : shiftIdx r = ⟨r.val + 1, hr⟩ := by simp [shiftIdx, hr]
            rw [hs_eq, ← h0_eq]
            exact hβ_emb_strict (Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _))
          · exact one_pos
        have hβ'_le1 : ∀ r, sol'.beta r ≤ 1 := fun r => by
          dsimp only [sol']; split_ifs; exact (hfeas.2.2.2.2.2.1 _).2; exact le_refl 1
        have hβ'_strict : StrictMono sol'.beta := fun r₁ r₂ hr => by
          dsimp only [sol']
          by_cases h2 : r₂.val + 1 < m'
          · have h1 : r₁.val + 1 < m' := lt_trans (Nat.add_lt_add_right hr 1) h2
            simp only [h1, h2, ↓reduceIte, shiftIdx, ↓reduceDIte]
            exact hβ_emb_strict (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hr 1))
          · have h1 : r₁.val + 1 < m' := by have := r₂.isLt; change r₁.val < r₂.val at hr; omega
            simp only [h1, h2, ↓reduceIte, shiftIdx, ↓reduceDIte]
            exact lt_of_le_of_lt (hβ_emb_strict.monotone
              (Fin.mk_le_mk.mpr (by omega : r₁.val + 1 ≤ m' - 1))) hlast_lt1
        obtain ⟨hΛ', _, hev2⟩ := mixSep_eval_lift hS_ne.card_pos A b xhat sol'
          (fun r => hfeas.1 _) (fun r => hfeas.2.1 _) hz'_eq hβ'_eq hβ'_pos hβ'_le1 hβ'_strict
        have hδ_le : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat ≤ sol.delta ⬝ᵥ vhat :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            (Finset.sup'_le _ _ fun r _ =>
              DashG09MixingRankAndMIRProofCore.posPart_le_of_le (hfeas.2.2.2.2.2.2.2 _ j)
                (hfeas.2.2.2.2.2.2.1 j)) (hv_nn j)
        have hβ'_0 : sol'.beta ⟨0, hS_ne.card_pos⟩ = sol.beta (emb ⟨1, by omega⟩) := by
          simp [sol', shiftIdx, show 0 + 1 < m' by omega]
        have hz'_0 : sol'.z ⟨0, hS_ne.card_pos⟩ = sol.z (emb ⟨1, by omega⟩) := by
          simp [sol', shiftIdx, show 0 + 1 < m' by omega]
        have hβ'_last : sol'.beta ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩ = 1 := by
          simp [sol', show ¬ (m' - 1 + 1 < m') by omega]
        have hsum_rot : (∑ r : Fin m', if r.val = 0 then 0 else
            (sol'.beta r - sol'.beta ⟨r.val - 1, by omega⟩) * sol'.z r) =
            (∑ u : Fin m'', if u.val = 0 then 0 else
              (sol.beta (emb ⟨u.val + 1, by omega⟩) - sol.beta (emb ⟨u.val, by omega⟩)) *
                sol.z (emb ⟨u.val + 1, by omega⟩)) +
            (1 - sol.beta (emb ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩)) *
              (sol.z (emb ⟨0, hS_ne.card_pos⟩) + 1) := by
          let g : Fin (m'' + 1) → ℚ := fun r =>
            if r.val = 0 then 0 else
              (sol'.beta ⟨r.val, by omega⟩ - sol'.beta ⟨r.val - 1, by omega⟩) *
                sol'.z ⟨r.val, by omega⟩
          have hl : (∑ r : Fin m', if r.val = 0 then 0 else
              (sol'.beta r - sol'.beta ⟨r.val - 1, by omega⟩) * sol'.z r) =
              ∑ r : Fin (m'' + 1), g r :=
            Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using h))
              (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun r _ => rfl)
          rw [hl, Fin.sum_univ_castSucc]
          have hlast_g : g (Fin.last m'') =
              (1 - sol.beta (emb ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩)) *
                (sol.z (emb ⟨0, hS_ne.card_pos⟩) + 1) := by
            have hm''_ne0 : m'' ≠ 0 := hm''_pos.ne'
            have hn : ¬ (m'' + 1 < m') := by omega
            have hp : m'' - 1 + 1 < m' := by omega
            simp only [g, Fin.val_last, hm''_ne0, ↓reduceIte]
            have h1 : sol'.beta ⟨m'', by omega⟩ = 1 := by simp [sol', hn]
            have h2 : sol'.z ⟨m'', by omega⟩ = sol.z (emb ⟨0, hS_ne.card_pos⟩) + 1 := by
              simp [sol', hn]
            have h3 : sol'.beta ⟨m'' - 1, by omega⟩ =
                sol.beta (emb ⟨m' - 1, Nat.sub_lt hS_ne.card_pos Nat.zero_lt_one⟩) := by
              simp only [sol', hp, ↓reduceIte, shiftIdx]
              congr 2; exact Fin.ext (by change m'' - 1 + 1 = m' - 1; omega)
            rw [h1, h2, h3]
          rw [hlast_g]
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu0 : u.val = 0
          · simp [g, hu0]
          · have hlt : u.val + 1 < m' := by have := u.isLt; omega
            have hplt : u.val - 1 + 1 < m' := by omega
            simp only [g, Fin.val_castSucc, hu0, ↓reduceIte, sol', hlt, hplt, shiftIdx, ↓reduceDIte]
            have he1 : (⟨u.val - 1 + 1, hplt⟩ : Fin m') = ⟨u.val, by omega⟩ :=
              Fin.ext (by change u.val - 1 + 1 = u.val; omega)
            rw [he1]
        refine ⟨m', sol'.lam, hΛ', hm'_le_t, ?_⟩
        simp only [MixSepSol.mix2Obj]
        rw [hlast_t, ← hemb0, h0_eq, hsum_m'']
        have hev2' : violGeIneq (mix2GenIneq hΛ'.1 A b sol'.lam) xhat = _ := hev2
        rw [hβ'_last, hβ'_0, hz'_0, hsum_rot] at hev2'
        have hv_eq : sol.delta ⬝ᵥ (A *ᵥ xhat - b) = sol.delta ⬝ᵥ vhat := rfl
        have hv_eq' : mixingDelta hΛ'.1 sol'.lam ⬝ᵥ (A *ᵥ xhat - b) =
            mixingDelta hΛ'.1 sol'.lam ⬝ᵥ vhat := rfl
        rw [hv_eq]
        rw [hv_eq'] at hev2'
        linarith

/-- **Lemma 3.3 (`DashG09`, §3.2):** For any `x̂ ∈ gePoly A b` and `0 < t`, feasible solutions of
`Mix-Sep-I` correspond bi-directionally (preserving maximum violation) to Type I mixing
inequalities generated by mixing matrices with at most `t` rows. -/
theorem lemma3_3_mixSepI_equiv {m n t : ℕ} (ht : 0 < t) {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {xhat : Fin n → ℚ} (hx : xhat ∈ gePoly A b) :
    (∀ (t₀ : ℕ) (ht₀ : 0 < t₀) (_hle : t₀ ≤ t) (Λ₀ : Fin t₀ → Fin m → ℚ),
      IsMixingMatrix I A b Λ₀ →
      ∃ sol : MixSepSol m n t, IsMixSepFeas I A b xhat sol ∧
        sol.mix1Obj ht A b xhat = violGeIneq (mix1GenIneq ht₀ A b Λ₀) xhat) ∧
    (∀ sol : MixSepSol m n t, IsMixSepFeas I A b xhat sol →
      ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ) (hΛ' : IsMixingMatrix I A b Λ'),
        t' ≤ t ∧ sol.mix1Obj ht A b xhat ≤ violGeIneq (mix1GenIneq hΛ'.1 A b Λ') xhat) := by
  refine ⟨fun t₀ ht₀ hle Λ₀ hΛ₀ => ?_, fun sol hfeas => mixSepI_matrix_of_sol ht A b hx hfeas⟩
  obtain ⟨hfeas, hobj, _⟩ := mixSepSolOfMatrix_spec ht₀ hle A b xhat hΛ₀
  exact ⟨mixSepSolOfMatrix ht₀ hle xhat hΛ₀, hfeas, hobj⟩

/-- **Lemma 3.4 (`DashG09`, §3.2):** For any `x̂ ∈ gePoly A b` and `0 < t`, feasible solutions of
`Mix-Sep-II` correspond bi-directionally (preserving maximum violation) to Type II mixing
inequalities generated by mixing matrices with at most `t` rows (using cyclic shifting / row
deletion when `β₀ = 0`). -/
theorem lemma3_4_mixSepII_equiv {m n t : ℕ} (ht : 0 < t) {I : Finset (Fin n)}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {xhat : Fin n → ℚ} (hx : xhat ∈ gePoly A b) :
    (∀ (t₀ : ℕ) (ht₀ : 0 < t₀) (_hle : t₀ ≤ t) (Λ₀ : Fin t₀ → Fin m → ℚ),
      IsMixingMatrix I A b Λ₀ →
      ∃ sol : MixSepSol m n t, IsMixSepFeas I A b xhat sol ∧
        sol.mix2Obj ht A b xhat = violGeIneq (mix2GenIneq ht₀ A b Λ₀) xhat) ∧
    (∀ sol : MixSepSol m n t, IsMixSepFeas I A b xhat sol →
      ∃ (t' : ℕ) (Λ' : Fin t' → Fin m → ℚ) (hΛ' : IsMixingMatrix I A b Λ'),
        t' ≤ t ∧ sol.mix2Obj ht A b xhat ≤ violGeIneq (mix2GenIneq hΛ'.1 A b Λ') xhat) := by
  refine ⟨fun t₀ ht₀ hle Λ₀ hΛ₀ => ?_, fun sol hfeas => mixSepII_matrix_of_sol ht A b hx hfeas⟩
  obtain ⟨hfeas, _, hobj⟩ := mixSepSolOfMatrix_spec ht₀ hle A b xhat hΛ₀
  exact ⟨mixSepSolOfMatrix ht₀ hle xhat hΛ₀, hfeas, hobj⟩

end MixSep

/-! ## Section 5: Quadratic MIR Cutting-Plane Proofs (`Theorem 5.1` & `Corollary 5.2`) -/

section CuttingPlaneProofs

/-- A single pure MIR cutting-plane step deriving `ineq` (up to positive scaling `0 < c`) from
the current inequality list `avail`. -/
def IsMIRStep {n : ℕ} (I : Finset (Fin n)) (avail : List (GeIneq n)) (ineq : GeIneq n) : Prop :=
  ∃ (c : ℚ) (lam : Fin avail.length → ℚ),
    0 < c ∧ IsMirMultiplier I (geIneqListMat avail) lam ∧
    ineq = scaleGeIneq c (mirIneq (geIneqListMat avail) (geIneqListRhs avail) lam)

/-- An MIR cutting-plane proof `proof` from `base`: every step `proof[k]` is an `IsMIRStep` from
`base ++ proof.take k`. -/
def IsMIRProof {n : ℕ} (I : Finset (Fin n)) (base proof : List (GeIneq n)) : Prop :=
  ∀ (k : ℕ) (hk : k < proof.length), IsMIRStep I (base ++ proof.take k) proof[k]

/-- A weakened MIR cutting-plane step allowing nonnegative conic slack `u ≥ 0` on `avail` plus a
positively scaled MIR cut `c • mirIneq`. -/
def IsMIRWeakStep {n : ℕ} (I : Finset (Fin n)) (avail : List (GeIneq n))
    (ineq : GeIneq n) : Prop :=
  ∃ (u : Fin avail.length → ℚ) (c : ℚ) (lam : Fin avail.length → ℚ),
    (∀ j, 0 ≤ u j) ∧ 0 < c ∧ IsMirMultiplier I (geIneqListMat avail) lam ∧
    ineq.coeff = (geIneqListMat avail)ᵀ *ᵥ u +
      c • (mirIneq (geIneqListMat avail) (geIneqListRhs avail) lam).coeff ∧
    ineq.rhs ≤ u ⬝ᵥ geIneqListRhs avail +
      c * (mirIneq (geIneqListMat avail) (geIneqListRhs avail) lam).rhs

/-- A weakened MIR cutting-plane proof `proof` from `base`. -/
def IsMIRWeakProof {n : ℕ} (I : Finset (Fin n)) (base proof : List (GeIneq n)) : Prop :=
  ∀ (k : ℕ) (hk : k < proof.length), IsMIRWeakStep I (base ++ proof.take k) proof[k]

/-- Every pure MIR step is a weakened MIR step (`u = 0`). -/
theorem IsMIRStep.toWeak {n : ℕ} {I : Finset (Fin n)} {avail : List (GeIneq n)}
    {ineq : GeIneq n} (h : IsMIRStep I avail ineq) : IsMIRWeakStep I avail ineq := by
  rcases h with ⟨c, lam, hc, hlam, rfl⟩
  refine ⟨0, c, lam, fun _ => le_refl 0, hc, hlam, ?_, ?_⟩
  · simp [scaleGeIneq]
  · simp [scaleGeIneq]

/-- Soundness of `IsMIRWeakStep`: every `ineq` derived by `IsMIRWeakStep` from `avail` holds on
`mixedIntSet I (gePoly (geIneqListMat avail) (geIneqListRhs avail))`. -/
theorem isMIRWeakStep_valid {n : ℕ} {I : Finset (Fin n)} {avail : List (GeIneq n)}
    {ineq : GeIneq n} (hstep : IsMIRWeakStep I avail ineq) {x : Fin n → ℚ}
    (hxI : x ∈ mixedIntPoints I) (hxL : ∀ g ∈ avail, g.Satisfies x) :
    ineq.Satisfies x := by
  rcases hstep with ⟨u, c, lam, hu_nn, hc, hlam, hcoeff, hrhs⟩
  have hxP : x ∈ gePoly (geIneqListMat avail) (geIneqListRhs avail) := fun j =>
    hxL avail[j.val] (List.getElem_mem _)
  have hmir := mirIneq_valid (geIneqListMat avail) (geIneqListRhs avail) hlam ⟨hxP, hxI⟩
  change (mirIneq _ _ lam).rhs ≤ (mirIneq _ _ lam).coeff ⬝ᵥ x at hmir
  have hu_le : u ⬝ᵥ geIneqListRhs avail ≤ ((geIneqListMat avail)ᵀ *ᵥ u) ⬝ᵥ x := by
    rw [transpose_mulVec_dot]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxP j) (hu_nn j)
  have hcmir : c * (mirIneq (geIneqListMat avail) (geIneqListRhs avail) lam).rhs ≤
      (c • (mirIneq (geIneqListMat avail) (geIneqListRhs avail) lam).coeff) ⬝ᵥ x := by
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hmir hc.le
  change ineq.rhs ≤ ineq.coeff ⬝ᵥ x
  rw [hcoeff, add_dotProduct]
  linarith

/-- Soundness of `IsMIRWeakProof`: every inequality in `base ++ proof` is valid on
`mixedIntSet I (gePoly (geIneqListMat base) (geIneqListRhs base))`. -/
theorem isMIRWeakProof_valid {n : ℕ} {I : Finset (Fin n)} {base proof : List (GeIneq n)}
    (hproof : IsMIRWeakProof I base proof) {x : Fin n → ℚ} (hxI : x ∈ mixedIntPoints I)
    (hxB : ∀ g ∈ base, g.Satisfies x) :
    ∀ g ∈ base ++ proof, g.Satisfies x := by
  have htake : ∀ m : ℕ, m ≤ proof.length → ∀ g ∈ base ++ proof.take m, g.Satisfies x := by
    intro m
    induction m with
    | zero => intro _ g hg; simp only [List.take_zero, List.append_nil] at hg; exact hxB g hg
    | succ k ih =>
      intro hk g hg
      have hk_lt : k < proof.length := by omega
      have ihk := ih (by omega)
      have htake_eq : proof.take (k + 1) = proof.take k ++ [proof[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
      rw [htake_eq, ← List.append_assoc, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact ihk g hg
      · exact isMIRWeakStep_valid (hproof k hk_lt) hxI ihk
  intro g hg
  have hmem : g ∈ base ++ proof.take proof.length := by simpa [List.take_length] using hg
  exact htake proof.length (le_refl _) g hmem

/-- Soundness of `IsMIRProof`. -/
theorem isMIRProof_valid {n : ℕ} {I : Finset (Fin n)} {base proof : List (GeIneq n)}
    (hproof : IsMIRProof I base proof) {x : Fin n → ℚ} (hxI : x ∈ mixedIntPoints I)
    (hxB : ∀ g ∈ base, g.Satisfies x) :
    ∀ g ∈ base ++ proof, g.Satisfies x :=
  isMIRWeakProof_valid (fun k hk => (hproof k hk).toWeak) hxI hxB

/-- Subset `{i, j, j + 1, ..., n - 1}` of `Fin n` (0-indexed) appearing in `Theorem 5.1`. -/
def mixTailSub (n i j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n => k.val = i ∨ j ≤ k.val

/-- Exact term count of `mixTailSub n i j`: `n - j + 1` for 0-indexed `i < j < n` (equivalently
`n - (j + 1) + 2` for 1-indexed `j₁ = j + 1`). -/
theorem mixTailSub_card {n i j : ℕ} (hi : i < j) (hj : j < n) :
    (mixTailSub n i j).card = n - j + 1 := by
  have hi_mem : (⟨i, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n => j ≤ k.val) := by
    intro h; have h2 := (Finset.mem_filter.mp h).2; change j ≤ i at h2; omega
  have heq : mixTailSub n i j =
      insert ⟨i, by omega⟩ (Finset.univ.filter fun k : Fin n => j ≤ k.val) := by
    ext k; simp only [mixTailSub, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ,
      true_and, Fin.ext_iff]
  rw [heq, Finset.card_insert_of_notMem hi_mem]
  have hbij : (Finset.univ.filter fun k : Fin n => j ≤ k.val).card = (Finset.range (n - j)).card :=
    Finset.card_bij
      (fun (k : Fin n) _ => k.val - j)
      (fun k hk => Finset.mem_range.mpr (by
        have h2 := (Finset.mem_filter.mp hk).2; have hlt := k.isLt; omega))
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega))
      (fun d hd => ⟨⟨j + d, by have hlt := Finset.mem_range.mp hd; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j ≤ j + d; omega⟩,
        by change j + d - j = d; omega⟩)
  rw [hbij, Finset.card_range, add_comm]

/-- Sub-inequality generated from `(M, rhs, Λ)` restricted to `S ⊆ Fin t` with global `δ`. -/
def mixSubGenIneq {m n t : ℕ} (ht : 0 < t) (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ)
    (Λ : Fin t → Fin m → ℚ) (isType2 : Bool) (S : Finset (Fin t)) (hS : S.Nonempty) :
    GeIneq n :=
  let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ rhs)
  let δ : Fin m → ℚ := mixingDelta ht Λ
  let θ : Fin t → ℤ := fun k => ⌈Λ k ⬝ᵥ rhs⌉ - 1
  let coeffOf (k : Fin t) : ℚ :=
    if k ∈ S then
      let below := S.filter (· < k)
      if hne : below.Nonempty then β k - β (below.max' hne)
      else if isType2 then β k + 1 - β (S.max' hS) else β k
    else 0
  { coeff := Mᵀ *ᵥ δ + ∑ k : Fin t, coeffOf k • (Mᵀ *ᵥ Λ k)
    rhs := β (S.max' hS) + δ ⬝ᵥ rhs + ∑ k : Fin t, coeffOf k * (θ k : ℚ) }

/-- Lifting a surrogate `GeIneq (m' + 1)` into `GeIneq n` along `emb : Fin m' ↪ Fin t`. -/
def liftSurrogateGeIneq {m n t m' : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ)
    (Λ : Fin t → Fin m → ℚ) (δ : Fin m → ℚ) (emb : Fin m' ↪ Fin t)
    (ineq' : GeIneq (m' + 1)) : GeIneq n :=
  let θ : Fin t → ℤ := fun k => ⌈Λ k ⬝ᵥ rhs⌉ - 1
  { coeff := ineq'.coeff 0 • (Mᵀ *ᵥ δ) + ∑ u : Fin m', ineq'.coeff u.succ • (Mᵀ *ᵥ Λ (emb u))
    rhs := ineq'.rhs + ineq'.coeff 0 * (δ ⬝ᵥ rhs) +
      ∑ u : Fin m', ineq'.coeff u.succ * (θ (emb u) : ℚ) }

private theorem liftSurrogate_scale {m n t m' : ℕ} (M : Matrix (Fin m) (Fin n) ℚ)
    (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ) (δ : Fin m → ℚ) (emb : Fin m' ↪ Fin t)
    (c : ℚ) (ineq' : GeIneq (m' + 1)) :
    liftSurrogateGeIneq M rhs Λ δ emb (scaleGeIneq c ineq') =
      scaleGeIneq c (liftSurrogateGeIneq M rhs Λ δ emb ineq') := by
  dsimp only [liftSurrogateGeIneq, scaleGeIneq]
  rw [GeIneq.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun u _ => by ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_add, mul_add, Finset.mul_sum]
    congr 1
    · congr 1; ring
    · exact Finset.sum_congr rfl fun u _ => by ring

private theorem liftSurrogate_mixSetIneq {m n t m' : ℕ} (ht : 0 < t) (hm' : 0 < m')
    (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ) (Λ : Fin t → Fin m → ℚ)
    (emb : Fin m' ↪ Fin t) (hemb : StrictMono emb) (isType2 : Bool) :
    let β : Fin t → ℚ := fun k => mirBeta (Λ k ⬝ᵥ rhs)
    let b' : Fin m' → ℚ := fun u => β (emb u)
    let huniv : (Finset.univ : Finset (Fin m')).Nonempty := ⟨⟨0, hm'⟩, Finset.mem_univ _⟩
    let S : Finset (Fin t) := Finset.univ.image emb
    let hS : S.Nonempty := ⟨emb ⟨0, hm'⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb
        (if isType2 then mix2SetIneq b' Finset.univ huniv else mix1SetIneq b' Finset.univ huniv) =
      mixSubGenIneq ht M rhs Λ isType2 S hS := by
  intro β b' huniv S hS
  have hmax_S : S.max' hS = emb (Finset.univ.max' huniv) := by
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun k hk => ?_
      rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩
      exact hemb.monotone (Finset.le_max' _ u (Finset.mem_univ u))
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.max'_mem _ huniv))
  have hinj : Function.Injective emb := hemb.injective
  have hcoeff_eq : ∀ u : Fin m',
      (if isType2 then mix2SetZCoeff b' Finset.univ huniv u else mix1SetZCoeff b' Finset.univ u) =
      (let below := S.filter (· < emb u)
       if hne : below.Nonempty then β (emb u) - β (below.max' hne)
       else if isType2 then β (emb u) + 1 - β (S.max' hS) else β (emb u)) := by
    intro u
    have huS : emb u ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ u)
    have hfil_img : S.filter (· < emb u) = (Finset.univ.filter (· < u)).image emb := by
      ext k; simp only [Finset.mem_filter, S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨v, hv⟩, h⟩; exact ⟨v, hemb.lt_iff_lt.mp (hv ▸ h), hv⟩
      · rintro ⟨v, h, rfl⟩; exact ⟨⟨v, rfl⟩, hemb h⟩
    by_cases hne : (Finset.univ.filter (· < u)).Nonempty
    · have hneS : (S.filter (· < emb u)).Nonempty := by rw [hfil_img]; exact Finset.Nonempty.image hne emb
      have hmax_below : (S.filter (· < emb u)).max' hneS =
          emb ((Finset.univ.filter (· < u)).max' hne) := by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun k hk => ?_
          rw [hfil_img, Finset.mem_image] at hk; rcases hk with ⟨v, hv, rfl⟩
          exact hemb.monotone (Finset.le_max' _ v hv)
        · exact Finset.le_max' _ _ (by
            rw [hfil_img]; exact Finset.mem_image_of_mem _ (Finset.max'_mem _ hne))
      cases isType2 <;> simp [mix1SetZCoeff, mix2SetZCoeff, hne, hneS, hmax_below, b']
    · have hneS : ¬ (S.filter (· < emb u)).Nonempty := by
        rw [hfil_img]; exact fun h => hne (Finset.Nonempty.of_image h)
      cases isType2 <;> simp [mix1SetZCoeff, mix2SetZCoeff, hne, hneS, hmax_S, b']
  have hsum_lift_vec : ∀ (c : Fin m' → ℚ) (g : Fin t → ℚ) (hg : ∀ u, c u = g (emb u)),
      (∑ u : Fin m', c u • (Mᵀ *ᵥ Λ (emb u))) =
        ∑ k : Fin t, (if k ∈ S then g k else 0) • (Mᵀ *ᵥ Λ k) := by
    intro c g hg
    have hs1 : (∑ k ∈ S, g k • (Mᵀ *ᵥ Λ k)) =
        ∑ k : Fin t, (if k ∈ S then g k else 0) • (Mᵀ *ᵥ Λ k) := by
      have heq := Finset.sum_subset (Finset.subset_univ S)
        (fun k _ hk => show (if k ∈ S then g k else 0) • (Mᵀ *ᵥ Λ k) = 0 by simp [hk])
      rw [← heq]
      exact Finset.sum_congr rfl fun k hk => by simp [hk]
    rw [← hs1, show S = Finset.univ.image emb from rfl,
      Finset.sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_congr rfl fun u _ => by rw [hg u]
  have hsum_lift_rat : ∀ (c : Fin m' → ℚ) (g : Fin t → ℚ) (hg : ∀ u, c u = g (emb u)),
      (∑ u : Fin m', c u * ((⌈Λ (emb u) ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ)) =
        ∑ k : Fin t, (if k ∈ S then g k else 0) * ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ) := by
    intro c g hg
    have hs1 : (∑ k ∈ S, g k * ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ)) =
        ∑ k : Fin t, (if k ∈ S then g k else 0) * ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ) := by
      have heq : (∑ k ∈ S, (if k ∈ S then g k else 0) * ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ)) =
          ∑ k : Fin t, (if k ∈ S then g k else 0) * ((⌈Λ k ⬝ᵥ rhs⌉ - 1 : ℤ) : ℚ) :=
        Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by simp [hk]
      rw [← heq]
      exact Finset.sum_congr rfl fun k hk => by simp [hk]
    rw [← hs1, show S = Finset.univ.image emb from rfl,
      Finset.sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_congr rfl fun u _ => by rw [hg u]
  cases isType2
  · dsimp only [liftSurrogateGeIneq, mixSubGenIneq, mix1SetIneq]
    rw [GeIneq.mk.injEq]
    simp only [Fin.cons_zero, Fin.cons_succ, one_smul, one_mul, Bool.false_eq_true, ↓reduceIte]
    refine ⟨congrArg _ (hsum_lift_vec _ _ fun u => by
        simpa [Finset.mem_image_of_mem _ (Finset.mem_univ u)] using hcoeff_eq u),
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (by simp only [b', β, hmax_S]) rfl)
        (hsum_lift_rat _ _ fun u => by
          simpa [Finset.mem_image_of_mem _ (Finset.mem_univ u)] using hcoeff_eq u)⟩
  · dsimp only [liftSurrogateGeIneq, mixSubGenIneq, mix2SetIneq]
    rw [GeIneq.mk.injEq]
    simp only [Fin.cons_zero, Fin.cons_succ, one_smul, one_mul, ↓reduceIte]
    refine ⟨congrArg _ (hsum_lift_vec _ _ fun u => by
        simpa [Finset.mem_image_of_mem _ (Finset.mem_univ u)] using hcoeff_eq u),
      congrArg₂ (· + ·) (congrArg₂ (· + ·) (by simp only [b', β, hmax_S]) rfl)
        (hsum_lift_rat _ _ fun u => by
          simpa [Finset.mem_image_of_mem _ (Finset.mem_univ u)] using hcoeff_eq u)⟩

private theorem sum_pair_eq {k : ℕ} {M : Type*} [AddCommMonoid M]
    (a b : Fin k) (hab : a ≠ b) (f : Fin k → M)
    (hf : ∀ u : Fin k, u ≠ a → u ≠ b → f u = 0) :
    ∑ u : Fin k, f u = f a + f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f
      (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.sum_eq_zero (fun u hu => hf u (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      (Finset.mem_erase.mp hu).1),
    add_zero]

/-- Core surrogate lifting theorem: any MIR derivation (`mix1_appendix_mir_derivation` or
`mix2_mir_derivation`) over `Fin m'` (`2 ≤ m'`) lifts to a single pure `IsMIRStep` over any list
`L` whose prefix `0 .. m - 1` encodes `(M, rhs)` and whose suffix contains the `R - 1` lifted
sub-inequalities at distinct indices `idx : Fin (R - 1) ↪ Fin L.length`. -/
theorem lift_mirIneq_surrogate {m n t m' R : ℕ} (ht : 0 < t) (hm' : 2 ≤ m') (hR : 2 ≤ R)
    {I : Finset (Fin n)} (M : Matrix (Fin m) (Fin n) ℚ) (rhs : Fin m → ℚ)
    (Λ : Fin t → Fin m → ℚ) (hΛ : IsMixingMatrix I M rhs Λ)
    (emb : Fin m' ↪ Fin t) (ineqs : Fin R → GeIneq (m' + 1)) (μ : Fin R → ℚ) (d : ℚ)
    (hd_pos : 0 < d)
    (h0_eq : ineqs ⟨0, by omega⟩ =
      ⟨Fin.cons 1 (fun u => if u = ⟨0, by omega⟩ then 1 else 0), mirBeta (Λ (emb ⟨0, by omega⟩) ⬝ᵥ rhs)⟩)
    (_hc0 : ∀ r : Fin R, (ineqs r).coeff 0 = 1)
    (hmu0_nn : 0 ≤ μ ⟨0, by omega⟩)
    (hcol : (Matrix.of fun r => (ineqs r).coeff)ᵀ *ᵥ (fun r => μ r / d) =
      Fin.cons 0 (fun u : Fin m' =>
        if u = ⟨0, by omega⟩ then 1 else if u = ⟨1, by omega⟩ then -1 else 0))
    (L : List (GeIneq n)) (hmL : m ≤ L.length)
    (hL_base : ∀ j : Fin m, L[j.val] = ⟨M j, rhs j⟩)
    (idx : Fin (R - 1) ↪ Fin L.length) (hidx_ge : ∀ r : Fin (R - 1), m ≤ (idx r).val)
    (hidx_eq : ∀ r : Fin (R - 1),
      L[(idx r).val] = liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb (ineqs ⟨r.val + 1, by omega⟩)) :
    let M_sub : Matrix (Fin R) (Fin (m' + 1)) ℚ := Matrix.of fun r => (ineqs r).coeff
    let rhs_sub : Fin R → ℚ := fun r => (ineqs r).rhs
    let lam_sub : Fin R → ℚ := fun r => μ r / d
    IsMIRStep I L (liftSurrogateGeIneq M rhs Λ (mixingDelta ht Λ) emb
      (scaleGeIneq d (mirIneq M_sub rhs_sub lam_sub))) := by
  classical
  intro M_sub rhs_sub lam_sub
  let δ := mixingDelta ht Λ
  let θ : Fin t → ℤ := fun k => ⌈Λ k ⬝ᵥ rhs⌉ - 1
  let w : Fin L.length → ℚ := fun k =>
    if hk : k.val < m then lam_sub ⟨0, by omega⟩ * (δ ⟨k.val, hk⟩ + Λ (emb ⟨0, by omega⟩) ⟨k.val, hk⟩)
    else if hr : ∃ r : Fin (R - 1), idx r = k then
      lam_sub ⟨(Classical.choose hr).val + 1, by omega⟩
    else 0
  have hsum_L : ∀ {α : Type} [AddCommMonoid α] [Module ℚ α] (F : Fin L.length → α),
      (∑ k : Fin L.length, w k • F k) =
        (∑ j : Fin m, (lam_sub ⟨0, by omega⟩ * (δ j + Λ (emb ⟨0, by omega⟩) j)) • F ⟨j.val, by omega⟩) +
        ∑ r : Fin (R - 1), lam_sub ⟨r.val + 1, by omega⟩ • F (idx r) := by
    intro α _ _ F
    let S_base : Finset (Fin L.length) := Finset.univ.filter fun k => k.val < m
    let S_idx : Finset (Fin L.length) := Finset.univ.image idx
    have hdisj : Disjoint S_base S_idx := Finset.disjoint_left.mpr fun k hkb hki => by
      rcases Finset.mem_image.mp hki with ⟨r, _, rfl⟩
      have h1 := (Finset.mem_filter.mp hkb).2
      have h2 := hidx_ge r
      omega
    have hrest : ∀ k ∈ Finset.univ, k ∉ S_base ∪ S_idx → w k • F k = 0 := by
      intro k _ hk
      rw [Finset.mem_union, not_or] at hk
      have h1 : ¬ k.val < m := fun h => hk.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 : ¬ ∃ r : Fin (R - 1), idx r = k := fun ⟨r, hr⟩ =>
        hk.2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
      simp [w, h1, h2]
    rw [← Finset.sum_subset (Finset.subset_univ (S_base ∪ S_idx)) hrest, Finset.sum_union hdisj]
    congr 1
    · refine (Finset.sum_bij (fun (j : Fin m) _ => (⟨j.val, by omega⟩ : Fin L.length))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun a _ b _ h => Fin.ext (by simpa using h))
        (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by simp [w, j.isLt])).symm
    · rw [Finset.sum_image (fun a _ b _ h => idx.injective h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hnot : ¬ (idx r).val < m := not_lt_of_ge (hidx_ge r)
      have hw_idx : w (idx r) = lam_sub ⟨r.val + 1, by omega⟩ := by
        have hex : ∃ r', idx r' = idx r := ⟨r, rfl⟩
        have hch : Classical.choose hex = r := idx.injective (Classical.choose_spec hex)
        dsimp only [w]
        simp only [hnot, ↓reduceDIte, hex]
        exact congrArg (fun x => lam_sub ⟨x.val + 1, by omega⟩) hch
      rw [hw_idx]
  have hlam0_nn : 0 ≤ lam_sub ⟨0, by omega⟩ := div_nonneg hmu0_nn hd_pos.le
  have hw_base_nn : ∀ j : Fin m, 0 ≤ lam_sub ⟨0, by omega⟩ * (δ j + Λ (emb ⟨0, by omega⟩) j) := by
    intro j
    refine mul_nonneg hlam0_nn ?_
    have hδ : DashG09MixingRankAndMIRProofCore.posPart (-Λ (emb ⟨0, by omega⟩) j) ≤ δ j :=
      Finset.le_sup' (fun k => DashG09MixingRankAndMIRProofCore.posPart (-Λ k j))
        (Finset.mem_univ _)
    linarith [DashG09MixingRankAndMIRProofCore.le_posPart (-Λ (emb ⟨0, by omega⟩) j)]
  have hnegPos_L : ∀ {α : Type} [AddCommMonoid α] [Module ℚ α] (F : Fin L.length → α),
      (∑ k : Fin L.length, DashG09MixingRankAndMIRProofCore.posPart (-w k) • F k) =
        ∑ r : Fin (R - 1),
          DashG09MixingRankAndMIRProofCore.posPart (-lam_sub ⟨r.val + 1, by omega⟩) • F (idx r) := by
    intro α _ _ F
    let S_idx : Finset (Fin L.length) := Finset.univ.image idx
    have hrest : ∀ k ∈ Finset.univ, k ∉ S_idx →
        DashG09MixingRankAndMIRProofCore.posPart (-w k) • F k = 0 := by
      intro k _ hk
      by_cases hkm : k.val < m
      · have hnn : 0 ≤ w k := by simp [w, hkm]; exact hw_base_nn ⟨k.val, hkm⟩
        simp [DashG09MixingRankAndMIRProofCore.posPart, max_eq_right (by linarith : -w k ≤ 0)]
      · have hno : ¬ ∃ r : Fin (R - 1), idx r = k := fun ⟨r, hr⟩ =>
          hk (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩)
        simp [w, hkm, hno, DashG09MixingRankAndMIRProofCore.posPart]
    rw [← Finset.sum_subset (Finset.subset_univ S_idx) hrest,
      Finset.sum_image (fun a _ b _ h => idx.injective h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hnot : ¬ (idx r).val < m := not_lt_of_ge (hidx_ge r)
    have hw_idx : w (idx r) = lam_sub ⟨r.val + 1, by omega⟩ := by
      have hex : ∃ r', idx r' = idx r := ⟨r, rfl⟩
      have hch : Classical.choose hex = r := idx.injective (Classical.choose_spec hex)
      dsimp only [w]
      simp only [hnot, ↓reduceDIte, hex]
      exact congrArg (fun x => lam_sub ⟨x.val + 1, by omega⟩) hch
    rw [hw_idx]
  have hlift0_coeff : (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨0, by omega⟩)).coeff =
      Mᵀ *ᵥ (δ + Λ (emb ⟨0, by omega⟩)) := by
    dsimp only [liftSurrogateGeIneq]
    rw [h0_eq]
    simp only [Fin.cons_zero, one_smul, Fin.cons_succ]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [Matrix.mulVec_add]
    · intro u _ hu; simp [hu]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hlift0_rhs : (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨0, by omega⟩)).rhs =
      (δ + Λ (emb ⟨0, by omega⟩)) ⬝ᵥ rhs := by
    dsimp only [liftSurrogateGeIneq]
    rw [h0_eq]
    simp only [Fin.cons_zero, one_mul, Fin.cons_succ]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte, one_mul]
      have hdot_add : (δ + Λ (emb ⟨0, by omega⟩)) ⬝ᵥ rhs = δ ⬝ᵥ rhs + Λ (emb ⟨0, by omega⟩) ⬝ᵥ rhs := by
        simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      unfold mirBeta; push_cast; linarith [hdot_add]
    · intro u _ hu; simp [hu]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hbase_dot : ∀ (v : Fin m → ℚ) (f : Fin L.length → ℚ),
      (∀ j : Fin m, f ⟨j.val, by omega⟩ = rhs j) →
      (∑ j : Fin m, v j * f ⟨j.val, by omega⟩) = v ⬝ᵥ rhs := by
    intro v f hf; simp only [dotProduct]; exact Finset.sum_congr rfl fun j _ => by rw [hf j]
  have hbase_vec : (∑ j : Fin m, (lam_sub ⟨0, by omega⟩ * (δ j + Λ (emb ⟨0, by omega⟩) j)) •
      L[j.val].coeff) = lam_sub ⟨0, by omega⟩ • (Mᵀ *ᵥ (δ + Λ (emb ⟨0, by omega⟩))) := by
    have h1 : ∀ j : Fin m, (lam_sub ⟨0, by omega⟩ * (δ j + Λ (emb ⟨0, by omega⟩) j)) •
        L[j.val].coeff = lam_sub ⟨0, by omega⟩ • ((δ j + Λ (emb ⟨0, by omega⟩) j) • M j) := by
      intro j; rw [hL_base j, smul_smul]
    simp_rw [h1, ← Finset.smul_sum]
    congr 1; ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hbase_rhs_sum : (∑ j : Fin m, (lam_sub ⟨0, by omega⟩ * (δ j + Λ (emb ⟨0, by omega⟩) j)) *
      L[j.val].rhs) = lam_sub ⟨0, by omega⟩ * ((δ + Λ (emb ⟨0, by omega⟩)) ⬝ᵥ rhs) := by
    have h1 : ∀ j : Fin m, L[j.val].rhs = rhs j := fun j => by rw [hL_base j]
    simp_rw [h1, mul_assoc, ← Finset.mul_sum]
    simp only [dotProduct, Pi.add_apply]
  have hcol_lift : ∀ (c : Fin R → ℚ),
      (∑ r : Fin R, c r • (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).coeff) =
        ((M_subᵀ *ᵥ c) 0) • (Mᵀ *ᵥ δ) +
          ∑ u : Fin m', ((M_subᵀ *ᵥ c) u.succ) • (Mᵀ *ᵥ Λ (emb u)) := by
    intro c
    have h1 : ∀ r : Fin R, c r • (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).coeff =
        (c r * (ineqs r).coeff 0) • (Mᵀ *ᵥ δ) +
          ∑ u : Fin m', (c r * (ineqs r).coeff u.succ) • (Mᵀ *ᵥ Λ (emb u)) := by
      intro r
      dsimp only [liftSurrogateGeIneq]
      rw [smul_add, smul_smul, Finset.smul_sum]
      congr 1
      exact Finset.sum_congr rfl fun u _ => by rw [smul_smul]
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_smul]
    congr 1
    · congr 1
      simp only [M_sub, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_smul]
      congr 1
      simp only [M_sub, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hrhs_lift : ∀ (c : Fin R → ℚ),
      (∑ r : Fin R, c r * (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).rhs) =
        c ⬝ᵥ rhs_sub + ((M_subᵀ *ᵥ c) 0) * (δ ⬝ᵥ rhs) +
          ∑ u : Fin m', ((M_subᵀ *ᵥ c) u.succ) * (θ (emb u) : ℚ) := by
    intro c
    have h1 : ∀ r : Fin R, c r * (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).rhs =
        (c r * (ineqs r).rhs) + (c r * (ineqs r).coeff 0) * (δ ⬝ᵥ rhs) +
          ∑ u : Fin m', (c r * (ineqs r).coeff u.succ) * (θ (emb u) : ℚ) := by
      intro r
      dsimp only [liftSurrogateGeIneq, θ]
      rw [mul_add, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (by ring)) ?_
      exact Finset.sum_congr rfl fun u _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · simp [dotProduct, rhs_sub]
    · congr 1
      simp only [M_sub, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      simp only [M_sub, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hML_w : (geIneqListMat L)ᵀ *ᵥ w = Mᵀ *ᵥ (Λ (emb ⟨0, by omega⟩) - Λ (emb ⟨1, by omega⟩)) := by
    have hsum_coeff : (geIneqListMat L)ᵀ *ᵥ w = ∑ k : Fin L.length, w k • L[k.val].coeff := by
      ext i
      simp only [geIneqListMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsum_coeff, hsum_L (fun k => L[k.val].coeff), hbase_vec, ← hlift0_coeff]
    have hidx_c : ∀ r : Fin (R - 1), L[(idx r).val].coeff =
        (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨r.val + 1, by omega⟩)).coeff :=
      fun r => by rw [hidx_eq r]
    simp_rw [hidx_c]
    have hR_split : ∀ (F : Fin R → (Fin n → ℚ)),
        F ⟨0, by omega⟩ + (∑ r : Fin (R - 1), F ⟨r.val + 1, by omega⟩) = ∑ r : Fin R, F r := by
      intro F
      have heq : R = (R - 1) + 1 := by omega
      have hb : (∑ r : Fin R, F r) = ∑ r : Fin ((R - 1) + 1), F ⟨r.val, by omega⟩ := by
        exact Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using h))
          (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [hb, Fin.sum_univ_succ]
      rfl
    rw [hR_split (fun r => lam_sub r • (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).coeff),
      hcol_lift lam_sub, hcol]
    simp only [Fin.cons_zero, zero_smul, zero_add, Fin.cons_succ]
    rw [sum_pair_eq ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _
      (fun u hu0 hu1 => by simp [hu0, hu1])]
    simp only [↓reduceIte, one_smul, show (⟨1, by omega⟩ : Fin m') ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff],
      neg_smul, Matrix.mulVec_sub]
    abel
  have hmult : IsMirMultiplier I (geIneqListMat L) w := by
    have hsub := isMirMultiplier_sub (hΛ.2.1 (emb ⟨0, by omega⟩)) (hΛ.2.1 (emb ⟨1, by omega⟩))
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hML_w]; exact hsub.1 i hi
    · rw [hML_w]; exact hsub.2 i hi
  have hw_rhs : w ⬝ᵥ geIneqListRhs L =
      lam_sub ⬝ᵥ rhs_sub + ((θ (emb ⟨0, by omega⟩) - θ (emb ⟨1, by omega⟩) : ℤ) : ℚ) := by
    have hdot_L : w ⬝ᵥ geIneqListRhs L = ∑ k : Fin L.length, w k * L[k.val].rhs := by
      simp [geIneqListRhs, dotProduct]
    change (∑ k : Fin L.length, w k * geIneqListRhs L k) = _
    have hdot_L' : (∑ k : Fin L.length, w k * geIneqListRhs L k) =
        ∑ k : Fin L.length, w k • L[k.val].rhs := by
      refine Finset.sum_congr rfl fun k _ => rfl
    have hbase_rhs' : (∑ j : Fin m, (lam_sub ⟨0, by omega⟩ * (δ j + Λ (emb ⟨0, by omega⟩) j)) •
        L[(⟨j.val, by omega⟩ : Fin L.length).val].rhs) =
        lam_sub ⟨0, by omega⟩ * ((δ + Λ (emb ⟨0, by omega⟩)) ⬝ᵥ rhs) := by
      simpa [smul_eq_mul] using hbase_rhs_sum
    rw [hdot_L', hsum_L (fun k => L[k.val].rhs), hbase_rhs', ← hlift0_rhs]
    have hidx_r : ∀ r : Fin (R - 1), L[(idx r).val].rhs =
        (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨r.val + 1, by omega⟩)).rhs :=
      fun r => by rw [hidx_eq r]
    simp only [smul_eq_mul, hidx_r]
    have hR_split : ∀ (F : Fin R → ℚ),
        F ⟨0, by omega⟩ + (∑ r : Fin (R - 1), F ⟨r.val + 1, by omega⟩) = ∑ r : Fin R, F r := by
      intro F
      have hb : (∑ r : Fin R, F r) = ∑ r : Fin ((R - 1) + 1), F ⟨r.val, by omega⟩ :=
        Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using h))
          (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [hb, Fin.sum_univ_succ]; rfl
    rw [hR_split (fun r => lam_sub r * (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).rhs),
      hrhs_lift lam_sub, hcol]
    simp only [Fin.cons_zero, zero_mul, add_zero, Fin.cons_succ]
    rw [sum_pair_eq ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _
      (fun u hu0 hu1 => by simp [hu0, hu1])]
    simp only [↓reduceIte, one_mul, show (⟨1, by omega⟩ : Fin m') ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff],
      neg_one_mul]
    push_cast; ring
  have hβ_w : mirBeta (w ⬝ᵥ geIneqListRhs L) = mirBeta (lam_sub ⬝ᵥ rhs_sub) := by
    rw [hw_rhs, mirBeta_add_int]
  have hceil_w : ⌈w ⬝ᵥ geIneqListRhs L⌉ = ⌈lam_sub ⬝ᵥ rhs_sub⌉ + (θ (emb ⟨0, by omega⟩) - θ (emb ⟨1, by omega⟩)) := by
    rw [hw_rhs, Int.ceil_add_intCast]
  let negPosW : Fin L.length → ℚ := fun k => DashG09MixingRankAndMIRProofCore.posPart (-w k)
  let negPosSub : Fin R → ℚ := fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam_sub r)
  have hnegPos0 : negPosSub ⟨0, by omega⟩ = 0 := by
    simp [negPosSub, DashG09MixingRankAndMIRProofCore.posPart,
      max_eq_right (neg_nonpos.mpr hlam0_nn)]
  have hML_negPos : (geIneqListMat L)ᵀ *ᵥ negPosW =
      ((M_subᵀ *ᵥ negPosSub) 0) • (Mᵀ *ᵥ δ) +
        ∑ u : Fin m', ((M_subᵀ *ᵥ negPosSub) u.succ) • (Mᵀ *ᵥ Λ (emb u)) := by
    have h1 : (geIneqListMat L)ᵀ *ᵥ negPosW =
        ∑ k : Fin L.length, DashG09MixingRankAndMIRProofCore.posPart (-w k) • L[k.val].coeff := by
      ext i
      simp only [negPosW, geIneqListMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h1, hnegPos_L (fun k => L[k.val].coeff)]
    have hidx_c : ∀ r : Fin (R - 1), L[(idx r).val].coeff =
        (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨r.val + 1, by omega⟩)).coeff :=
      fun r => by rw [hidx_eq r]
    simp_rw [hidx_c]
    have hR_split : (∑ r : Fin (R - 1),
          DashG09MixingRankAndMIRProofCore.posPart (-lam_sub ⟨r.val + 1, by omega⟩) •
          (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨r.val + 1, by omega⟩)).coeff) =
        ∑ r : Fin R, negPosSub r • (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).coeff := by
      have hb : (∑ r : Fin R, negPosSub r • (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).coeff) =
          ∑ r : Fin ((R - 1) + 1), negPosSub ⟨r.val, by omega⟩ •
            (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨r.val, by omega⟩)).coeff :=
        Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using h))
          (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [hb, Fin.sum_univ_succ]
      simp only [Fin.val_zero, hnegPos0, zero_smul, zero_add]
      rfl
    rw [hR_split, hcol_lift negPosSub]
  have hnegPos_dot : negPosW ⬝ᵥ geIneqListRhs L =
      negPosSub ⬝ᵥ rhs_sub + ((M_subᵀ *ᵥ negPosSub) 0) * (δ ⬝ᵥ rhs) +
        ∑ u : Fin m', ((M_subᵀ *ᵥ negPosSub) u.succ) * (θ (emb u) : ℚ) := by
    have h1 : negPosW ⬝ᵥ geIneqListRhs L =
        ∑ k : Fin L.length, DashG09MixingRankAndMIRProofCore.posPart (-w k) • L[k.val].rhs := by
      simp [negPosW, geIneqListRhs, dotProduct]
    rw [h1, hnegPos_L (fun k => L[k.val].rhs)]
    have hidx_r : ∀ r : Fin (R - 1), L[(idx r).val].rhs =
        (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨r.val + 1, by omega⟩)).rhs :=
      fun r => by rw [hidx_eq r]
    simp only [smul_eq_mul, hidx_r]
    have hR_split : (∑ r : Fin (R - 1),
          DashG09MixingRankAndMIRProofCore.posPart (-lam_sub ⟨r.val + 1, by omega⟩) *
          (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨r.val + 1, by omega⟩)).rhs) =
        ∑ r : Fin R, negPosSub r * (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).rhs := by
      have hb : (∑ r : Fin R, negPosSub r * (liftSurrogateGeIneq M rhs Λ δ emb (ineqs r)).rhs) =
          ∑ r : Fin ((R - 1) + 1), negPosSub ⟨r.val, by omega⟩ *
            (liftSurrogateGeIneq M rhs Λ δ emb (ineqs ⟨r.val, by omega⟩)).rhs :=
        Finset.sum_bij (fun r _ => ⟨r.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using h))
          (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
      rw [hb, Fin.sum_univ_succ]
      simp only [Fin.val_zero, hnegPos0, zero_mul, zero_add]
      rfl
    rw [hR_split, hrhs_lift negPosSub]
  have hmir_eq : mirIneq (geIneqListMat L) (geIneqListRhs L) w =
      liftSurrogateGeIneq M rhs Λ δ emb (mirIneq M_sub rhs_sub lam_sub) := by
    dsimp only [mirIneq, liftSurrogateGeIneq]
    rw [GeIneq.mk.injEq]
    refine ⟨?_, ?_⟩
    · change (geIneqListMat L)ᵀ *ᵥ negPosW + mirBeta (w ⬝ᵥ geIneqListRhs L) • ((geIneqListMat L)ᵀ *ᵥ w) = _
      rw [hML_negPos, hβ_w, hML_w]
      have hsmul : mirBeta (lam_sub ⬝ᵥ rhs_sub) •
          (Mᵀ *ᵥ (Λ (emb ⟨0, by omega⟩) - Λ (emb ⟨1, by omega⟩))) =
          ∑ u : Fin m', (mirBeta (lam_sub ⬝ᵥ rhs_sub) * (M_subᵀ *ᵥ lam_sub) u.succ) •
            (Mᵀ *ᵥ Λ (emb u)) := by
        rw [hcol]
        simp only [Fin.cons_succ]
        rw [sum_pair_eq ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _
          (fun u hu0 hu1 => by simp [hu0, hu1])]
        simp only [↓reduceIte, mul_one, show (⟨1, by omega⟩ : Fin m') ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff],
          mul_neg, neg_smul, Matrix.mulVec_sub, smul_sub]
        abel
      have h0_c : (M_subᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam_sub r)) +
            mirBeta (lam_sub ⬝ᵥ rhs_sub) • (M_subᵀ *ᵥ lam_sub)) 0 =
          (M_subᵀ *ᵥ negPosSub) 0 := by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcol]; simp [negPosSub]
      have hu_c : ∀ u : Fin m',
          (M_subᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam_sub r)) +
            mirBeta (lam_sub ⬝ᵥ rhs_sub) • (M_subᵀ *ᵥ lam_sub)) u.succ =
          (M_subᵀ *ᵥ negPosSub) u.succ + mirBeta (lam_sub ⬝ᵥ rhs_sub) * (M_subᵀ *ᵥ lam_sub) u.succ :=
        fun _ => rfl
      simp_rw [h0_c, hu_c, add_smul, Finset.sum_add_distrib]
      rw [hsmul, add_assoc]
    · change mirBeta (w ⬝ᵥ geIneqListRhs L) * (⌈w ⬝ᵥ geIneqListRhs L⌉ : ℚ) +
          negPosW ⬝ᵥ geIneqListRhs L = _
      rw [hβ_w, hceil_w, hnegPos_dot]
      have h0_c : (M_subᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam_sub r)) +
            mirBeta (lam_sub ⬝ᵥ rhs_sub) • (M_subᵀ *ᵥ lam_sub)) 0 =
          (M_subᵀ *ᵥ negPosSub) 0 := by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcol]; simp [negPosSub]
      have hu_c : ∀ u : Fin m',
          (M_subᵀ *ᵥ (fun r => DashG09MixingRankAndMIRProofCore.posPart (-lam_sub r)) +
            mirBeta (lam_sub ⬝ᵥ rhs_sub) • (M_subᵀ *ᵥ lam_sub)) u.succ =
          (M_subᵀ *ᵥ negPosSub) u.succ + mirBeta (lam_sub ⬝ᵥ rhs_sub) * (M_subᵀ *ᵥ lam_sub) u.succ :=
        fun _ => rfl
      simp_rw [h0_c, hu_c, add_mul, Finset.sum_add_distrib]
      have hsmul : ∑ u : Fin m', mirBeta (lam_sub ⬝ᵥ rhs_sub) * (M_subᵀ *ᵥ lam_sub) u.succ *
            (θ (emb u) : ℚ) =
          mirBeta (lam_sub ⬝ᵥ rhs_sub) * ((θ (emb ⟨0, by omega⟩) - θ (emb ⟨1, by omega⟩) : ℤ) : ℚ) := by
        rw [hcol]; simp only [Fin.cons_succ]
        rw [sum_pair_eq ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) _
          (fun u hu0 hu1 => by simp [hu0, hu1])]
        simp only [↓reduceIte, mul_one, show (⟨1, by omega⟩ : Fin m') ≠ ⟨0, by omega⟩ by simp [Fin.ext_iff],
          mul_neg]
        push_cast; ring
      dsimp only [θ] at hsmul ⊢
      push_cast at hsmul ⊢
      have hnp : (fun j => DashG09MixingRankAndMIRProofCore.posPart (-lam_sub j)) = negPosSub := rfl
      rw [hnp]
      linarith [hsmul]
  refine ⟨d, w, hd_pos, hmult, ?_⟩
  rw [liftSurrogate_scale, hmir_eq]

/-- Ordered list of index pairs `(i, j)` with `i < j < n` sorted by descending `j` (`n - 1` down
to `1`), ensuring all larger-tail inequalities precede smaller-tail ones in `Theorem 5.1`. -/
def pairList (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 1)).flatMap fun d =>
    let len := d + 2
    (List.range (n + 1 - len)).map fun i => (i, n + 1 - len)

private theorem list_map_range_sum (k : ℕ) (f : ℕ → ℕ) :
    (List.map f (List.range k)).sum = ∑ d ∈ Finset.range k, f d := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sum_range_sub_self (k : ℕ) :
    ∑ d ∈ Finset.range k, (k - d) = (k + 1) * k / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hshift : (∑ x ∈ Finset.range k, (k + 1 - (x + 1))) = ∑ x ∈ Finset.range k, (k - x) :=
      Finset.sum_congr rfl fun x _ => by omega
    rw [Nat.sub_zero, hshift, ih]
    rcases (Nat.even_mul_succ_self k).two_dvd with ⟨q, hq⟩
    have h1 : (k + 1) * k = 2 * q := by linarith
    have h2 : (k + 2) * (k + 1) = 2 * (q + k + 1) := by linarith
    rw [h1, h2, Nat.mul_div_right q (by decide), Nat.mul_div_right _ (by decide)]
    ring

/-- Exact length of `pairList n`: `n * (n - 1) / 2`. -/
theorem pairList_length (n : ℕ) : (pairList n).length = n * (n - 1) / 2 := by
  dsimp only [pairList]
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range, list_map_range_sum]
  have hsum : ∑ d ∈ Finset.range (n - 1), (n + 1 - (d + 2)) =
      ∑ d ∈ Finset.range (n - 1), (n - 1 - d) :=
    Finset.sum_congr rfl fun d _ => by omega
  rw [hsum, sum_range_sub_self]
  cases n with | zero => simp | succ m => simp [mul_comm]

private theorem list_getElem_congr {α : Type*} {l₁ l₂ : List α} (heq : l₁ = l₂) (k : ℕ)
    (h1 : k < l₁.length) (h2 : k < l₂.length) : l₁[k]'h1 = l₂[k]'h2 := by
  subst heq; rfl

/-- For `2 ≤ n`, `pairList n` is nonempty. -/
theorem pairList_length_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (pairList n).length := by
  rw [pairList_length]
  refine Nat.div_pos ?_ (by decide)
  have h1 : 1 ≤ n - 1 := by omega
  have h2 : 2 ≤ n * 1 := by omega
  exact le_trans h2 (Nat.mul_le_mul_left n h1)

/-- Specification of `pairList n`: every pair `(i, j)` satisfies `i < j < n`, and every valid
pair `(i', j')` with `j' > j` appears at an earlier index `k' < k`. -/
theorem pairList_spec {n k : ℕ} (hk : k < (pairList n).length) :
    let p := (pairList n)[k]
    p.1 < p.2 ∧ p.2 < n ∧
    (∀ (i' j' : ℕ), i' < j' → j' < n → j' > p.2 →
      ∃ (k' : ℕ) (hk' : k' < k), (pairList n)[k']'(lt_trans hk' hk) = (i', j')) := by
  have hmem := List.getElem_mem hk
  dsimp only [pairList] at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨d, hd, hp_mem⟩
  rw [List.mem_range] at hd
  rw [List.mem_map] at hp_mem
  rcases hp_mem with ⟨i, hi, hp_eq⟩
  rw [List.mem_range] at hi
  have hp_eq' : (pairList n)[k] = (i, n + 1 - (d + 2)) := hp_eq.symm
  refine ⟨by rw [hp_eq']; dsimp; omega, by rw [hp_eq']; dsimp; omega, ?_⟩
  intro i' j' hi' hj' hjgt
  have hdp : (pairList n)[k].2 = n + 1 - (d + 2) := by rw [hp_eq']
  let d' := n - 1 - j'
  have hd'_lt : d' < d := by omega
  have hj'_eq : n + 1 - (d' + 2) = j' := by omega
  have hi'_mem : (i', j') ∈ ((List.range (n + 1 - (d' + 2))).map fun q => (q, n + 1 - (d' + 2))) :=
    List.mem_map.mpr ⟨i', List.mem_range.mpr (by omega), by simp [hj'_eq]⟩
  have hin_prefix : (i', j') ∈ (pairList n).take k := by
    let g : ℕ → List (ℕ × ℕ) := fun x =>
      (List.range (n + 1 - (x + 2))).map fun q => (q, n + 1 - (x + 2))
    have hsplit : pairList n =
        ((List.range d).flatMap g) ++ g d ++ ((List.range (n - 1 - (d + 1))).map (· + (d + 1))).flatMap g := by
      have hr : List.range (n - 1) = List.range d ++ [d] ++
          (List.range (n - 1 - (d + 1))).map (· + (d + 1)) := by
        have h1 : n - 1 = d + (1 + (n - 1 - (d + 1))) := by omega
        rw [h1, List.range_add, List.range_add, List.range_one]
        simp only [List.map_append, List.map_singleton, List.map_map, Function.comp_def, add_zero,
          ← List.append_assoc]
        refine congrArg (fun l => List.range d ++ [d] ++ l) ?_
        rw [show d + (1 + (n - 1 - (d + 1))) - (d + 1) = n - 1 - (d + 1) by omega]
        exact List.map_congr_left fun x _ => by omega
      dsimp only [pairList]
      rw [hr, List.flatMap_append, List.flatMap_append]
      simp [g]
    have hnot_in_pref : (pairList n)[k] ∉ (List.range d).flatMap g := by
      intro hcon
      rw [List.mem_flatMap] at hcon
      rcases hcon with ⟨x, hx, hxp⟩
      rw [List.mem_range] at hx
      rw [List.mem_map] at hxp
      rcases hxp with ⟨_, _, heq⟩
      have : (pairList n)[k].2 = n + 1 - (x + 2) := by rw [← heq]
      omega
    have hk_ge : ((List.range d).flatMap g).length ≤ k := by
      by_contra hlt
      have hk' : k < ((List.range d).flatMap g).length := not_le.mp hlt
      have heq_el : (pairList n)[k] = ((List.range d).flatMap g)[k] := by
        have hlist : pairList n = ((List.range d).flatMap g) ++
            (g d ++ ((List.range (n - 1 - (d + 1))).map (· + (d + 1))).flatMap g) := by
          rw [hsplit, List.append_assoc]
        have hlen : k < (((List.range d).flatMap g) ++
            (g d ++ ((List.range (n - 1 - (d + 1))).map (· + (d + 1))).flatMap g)).length := by
          rw [← hlist]; exact hk
        exact (list_getElem_congr hlist k hk hlen).trans (List.getElem_append_left hk')
      exact hnot_in_pref (heq_el ▸ List.getElem_mem hk')
    have hmem_pref : (i', j') ∈ (List.range d).flatMap g := by
      rw [List.mem_flatMap]
      exact ⟨d', List.mem_range.mpr hd'_lt, by simpa [g] using hi'_mem⟩
    have htake_pref : (List.range d).flatMap g =
        ((pairList n).take k).take ((List.range d).flatMap g).length := by
      rw [List.take_take, min_eq_left hk_ge, hsplit, List.append_assoc, List.take_left' rfl]
    exact List.mem_of_mem_take (htake_pref ▸ hmem_pref)
  rw [List.mem_take_iff_getElem] at hin_prefix
  rcases hin_prefix with ⟨k', hk'lt, hk'_eq⟩
  exact ⟨k', (lt_min_iff.mp hk'lt).1, hk'_eq⟩

/-- For `2 ≤ n`, the final element of `pairList n` is `(0, 1)`. -/
theorem pairList_last {n : ℕ} (hn : 2 ≤ n) :
    (pairList n)[(pairList n).length - 1]'(Nat.sub_lt (pairList_length_pos hn) Nat.zero_lt_one) =
      (0, 1) := by
  let g : ℕ → List (ℕ × ℕ) := fun x =>
    (List.range (n + 1 - (x + 2))).map fun q => (q, n + 1 - (x + 2))
  have hr : List.range (n - 1) = List.range (n - 2) ++ [n - 2] := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [h1, List.range_add, List.range_one, List.map_singleton, Nat.add_zero]
  have h1 : n + 1 - (n - 2 + 2) = 1 := by omega
  have hgd : g (n - 2) = [(0, 1)] := by
    dsimp only [g]; rw [h1, List.range_one, List.map_singleton]
  have hsplit : pairList n = (List.range (n - 2)).flatMap g ++ [(0, 1)] := by
    dsimp only [pairList]
    rw [hr, List.flatMap_append]
    change List.flatMap g (List.range (n - 2)) ++ (g (n - 2) ++ []) = _
    rw [List.append_nil, hgd]
  have hlen : (pairList n).length - 1 = ((List.range (n - 2)).flatMap g).length := by
    rw [hsplit, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have hlen' : ((List.range (n - 2)).flatMap g ++ [(0, 1)]).length = (pairList n).length := by
    rw [hsplit]
  have h_app : ((List.range (n - 2)).flatMap g ++ [(0, 1)])[(pairList n).length - 1]'(by
      rw [hlen']; exact Nat.sub_lt (pairList_length_pos hn) Nat.zero_lt_one) = (0, 1) := by
    have hidx : (pairList n).length - 1 = ((List.range (n - 2)).flatMap g).length := hlen
    simp_rw [hidx]
    rw [List.getElem_append_right (le_refl _)]
    simp
  exact (list_getElem_congr hsplit ((pairList n).length - 1)
    (Nat.sub_lt (pairList_length_pos hn) Nat.zero_lt_one)
    (by rw [hlen']; exact Nat.sub_lt (pairList_length_pos hn) Nat.zero_lt_one)).trans h_app

/-- Strictly monotone embedding `Fin (n - j + 1) ↪ Fin n` sending `0 ↦ i` and `u ≥ 1 ↦ j + u - 1`
onto `mixTailSub n i j`. -/
def tailEmb (n i j : ℕ) (hi : i < j) (hj : j < n) :
    Fin (n - j + 1) ↪ Fin n :=
  ⟨fun u => if u.val = 0 then ⟨i, by omega⟩ else ⟨j + u.val - 1, by omega⟩,
   fun a b hab => by
     by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
     · ext; omega
     · simp [ha, hb, Fin.ext_iff] at hab; omega
     · simp [ha, hb, Fin.ext_iff] at hab; omega
     · simp [ha, hb, Fin.ext_iff] at hab; ext; omega⟩

/-- Pointwise formula for `tailEmb`. -/
theorem tailEmb_apply {n i j : ℕ} (hi : i < j) (hj : j < n) (u : Fin (n - j + 1)) :
    tailEmb n i j hi hj u =
      if u.val = 0 then ⟨i, by omega⟩ else ⟨j + u.val - 1, by omega⟩ := rfl

/-- `tailEmb` is strictly monotone. -/
theorem tailEmb_strictMono {n i j : ℕ} (hi : i < j) (hj : j < n) :
    StrictMono (tailEmb n i j hi hj) := by
  intro a b hab
  change a.val < b.val at hab
  rw [Fin.lt_def, tailEmb_apply, tailEmb_apply]
  by_cases ha : a.val = 0
  · have hb : b.val ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]; omega
  · have hb : b.val ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]; omega

/-- The range of `tailEmb n i j` is `mixTailSub n i j`. -/
theorem tailEmb_image {n i j : ℕ} (hi : i < j) (hj : j < n) :
    Finset.univ.image (tailEmb n i j hi hj) = mixTailSub n i j := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mixTailSub, Finset.mem_filter]
  constructor
  · rintro ⟨u, rfl⟩
    rw [tailEmb_apply]
    by_cases hu : u.val = 0
    · simp [hu]
    · simp [hu]; omega
  · rintro (hki | hkj)
    · refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
      rw [tailEmb_apply]; simp [hki]
    · have hk_lt := k.isLt
      refine ⟨⟨k.val - j + 1, by omega⟩, Fin.ext ?_⟩
      rw [tailEmb_apply]
      have hne : k.val - j + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]; omega

/-- Specialization of `mixSubGenIneq` to the canonical mixing matrix on `mixingMat n` and
`mixingRhs b` equals `mix1SetIneq` / `mix2SetIneq`. -/
theorem mixSub_mixingMat_eq {n : ℕ} (hn : 0 < n) {b : Fin n → ℚ}
    (hb_pos : ∀ j, 0 < b j) (hb_le1 : ∀ j, b j ≤ 1)
    (S : Finset (Fin n)) (hS : S.Nonempty) (isType2 : Bool) :
    let Λ_mix : Fin n → Fin (n + 1) → ℚ := fun k => Fin.cons (-1) (fun j => if j = k then 1 else 0)
    mixSubGenIneq hn (mixingMat n) (mixingRhs b) Λ_mix isType2 S hS =
      if isType2 then mix2SetIneq b S hS else mix1SetIneq b S hS := by
  intro Λ_mix
  have hδ : mixingDelta hn Λ_mix = Fin.cons 1 (fun _ => 0) := by
    ext r
    cases r using Fin.cases with
    | zero =>
      dsimp only [mixingDelta, Λ_mix]
      refine le_antisymm (Finset.sup'_le _ _ fun k _ => by
        simp [DashG09MixingRankAndMIRProofCore.posPart]) ?_
      exact le_trans (by simp [DashG09MixingRankAndMIRProofCore.posPart])
        (Finset.le_sup' _ (Finset.mem_univ ⟨0, hn⟩))
    | succ j =>
      dsimp only [mixingDelta, Λ_mix]
      refine le_antisymm (Finset.sup'_le _ _ fun k _ => by
        by_cases h : j = k <;> simp [DashG09MixingRankAndMIRProofCore.posPart, h]) ?_
      simp only [Fin.cons_succ]
      exact le_trans (DashG09MixingRankAndMIRProofCore.posPart_nonneg _)
        (Finset.le_sup' (fun k => DashG09MixingRankAndMIRProofCore.posPart (-if j = k then 1 else 0))
          (Finset.mem_univ j))
  have hMδ : (mixingMat n)ᵀ *ᵥ (Fin.cons 1 (fun _ => (0 : ℚ))) = Fin.cons 1 (fun _ => 0) := by
    ext d; cases d using Fin.cases with
    | zero => simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Fin.sum_univ_succ]
    | succ j => simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Fin.sum_univ_succ,
        Fin.succ_ne_zero]
  have hMΛ : ∀ k : Fin n, (mixingMat n)ᵀ *ᵥ Λ_mix k = Fin.cons 0 (fun j => if j = k then 1 else 0) := by
    intro k; ext d; cases d using Fin.cases with
    | zero => simp [Λ_mix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Fin.sum_univ_succ]
    | succ j =>
      simp [Λ_mix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mixingMat, Fin.sum_univ_succ,
        Fin.succ_ne_zero, Fin.succ_inj]
  have hΛb : ∀ k : Fin n, Λ_mix k ⬝ᵥ mixingRhs b = b k := fun k => by
    simp [Λ_mix, mixingRhs, dotProduct, Fin.sum_univ_succ]
  have hβ : ∀ k : Fin n, mirBeta (Λ_mix k ⬝ᵥ mixingRhs b) = b k := fun k => by
    rw [hΛb k]
    exact (mirBeta_eq_of_sub_int (hb_pos k) (hb_le1 k) (sub_zero (b k))).2
  have hθ : ∀ k : Fin n, ⌈Λ_mix k ⬝ᵥ mixingRhs b⌉ - 1 = 0 := fun k => by
    rw [hΛb k]
    have hc := (mirBeta_eq_of_sub_int (hb_pos k) (hb_le1 k) (sub_zero (b k))).1
    rw [hc]; norm_num
  have hδb : mixingDelta hn Λ_mix ⬝ᵥ mixingRhs b = 0 := by
    rw [hδ]; simp [mixingRhs, dotProduct, Fin.sum_univ_succ]
  have hsum_coeff : ∀ (c : Fin n → ℚ),
      (mixingMat n)ᵀ *ᵥ mixingDelta hn Λ_mix + ∑ k : Fin n, c k • ((mixingMat n)ᵀ *ᵥ Λ_mix k) =
        Fin.cons 1 c := by
    intro c
    rw [hδ, hMδ]
    simp_rw [hMΛ]
    ext d; cases d using Fin.cases with
    | zero => simp [Finset.sum_apply]
    | succ j => simp [Finset.sum_apply]
  dsimp only [mixSubGenIneq]
  simp_rw [hβ, hθ, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero, hδb]
  cases isType2
  · simp only [Bool.false_eq_true, ↓reduceIte, mix1SetIneq]
    rw [GeIneq.mk.injEq]
    refine ⟨?_, add_zero _⟩
    rw [hsum_coeff _]
    congr 1
  · simp only [↓reduceIte, mix2SetIneq]
    rw [GeIneq.mk.injEq]
    refine ⟨?_, add_zero _⟩
    rw [hsum_coeff _]
    congr 1

end CuttingPlaneProofs

end PNP.DashG09MixingBoundsAndProofLengthCore
