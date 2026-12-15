/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KaibelKukharenko24RockBaseCore

/-!
# Kaibel–Kukharenko (2024) Two-Dimensional Logarithmic Diameter Rock Extensions (Section 3B)

This module formalizes Section 3B of Kaibel & Kukharenko (2024, *Rock Extensions with Linear
Diameters*, *SIAM J. Discrete Math.* 38(4)):

- Cyclic angular sorting of tight inequalities in `ℚ²` and bounded-simplex / non-adjacent
  separation geometry (continued from `PNP.KaibelKukharenko24RockBaseCore`).
- Cyclic halving round combinatorics (`inArc`, `cycPairs`, `pair_inArc_sep`,
  `batch_halve_round`) partitioning remaining facet directions into pairwise-disjoint batches
  while halving the maximum cyclic gap per batch step.
- **Theorem 3.1 (`theorem3_1`)** and **Corollary 3.2 (`corollary3_2`):** Every bounded
  simplex-containing or totally non-degenerate rational system `Ax ≤ b` in dimension `d = 2`
  with `sqBall ϵ o ⊆ P` (`0 < ϵ`) admits a simple `ϵ`-concentrated rock extension `Q` of
  graph diameter at most `2 * Nat.log 2 (m - 2) + 4`.

Strictly over `ℚ` (zero `Real`, zero external axioms beyond `propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace PNP.KaibelKukharenko24RockGeometryCore

open Matrix PNP.KaibelKukharenko24RockBaseCore
open scoped Matrix

/-! ## Section 3B: Two-Dimensional Logarithmic Diameter Bound (Theorem 3.1 & Corollary 3.2) -/

section TwoDimLogDiam

open PNP.KaibelKukharenko24RockBaseCore

-- Two-dimensional determinant / cross product `u₀ v₁ - u₁ v₀`.
private def cross2 (u v : Fin 2 → ℚ) : ℚ := u 0 * v 1 - u 1 * v 0

private theorem cross2_antisymm (u v : Fin 2 → ℚ) : cross2 u v = -cross2 v u := by
  dsimp only [cross2]; ring

private theorem cross2_self (u : Fin 2 → ℚ) : cross2 u u = 0 := by
  dsimp only [cross2]; ring

private theorem cross2_cramer (u v w : Fin 2 → ℚ) :
    cross2 u v • w = cross2 w v • u + cross2 u w • v := by
  ext i; fin_cases i <;> simp [cross2] <;> ring

private theorem cross2_smul_left (c : ℚ) (u v : Fin 2 → ℚ) : cross2 (c • u) v = c * cross2 u v := by
  dsimp only [cross2, Pi.smul_apply, smul_eq_mul]; ring

private theorem cross2_smul_right (c : ℚ) (u v : Fin 2 → ℚ) : cross2 u (c • v) = c * cross2 u v := by
  dsimp only [cross2, Pi.smul_apply, smul_eq_mul]; ring

private theorem cross2_pos_mul (u v : Fin 2 → ℚ) (hu : u ≠ 0) (hv : v ≠ 0) (h0 : cross2 u v = 0) :
    ∃ c : ℚ, c ≠ 0 ∧ v = c • u := by
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := fun h => hu (funext fun i => by fin_cases i <;> assumption)
    have hv0 : v 0 = 0 := by
      have hcr : u 0 * v 1 - u 1 * v 0 = 0 := h0
      rw [hu0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hcr; exact hcr.resolve_left hu1
    have hv1 : v 1 ≠ 0 := fun h => hv (funext fun i => by fin_cases i <;> assumption)
    exact ⟨v 1 / u 1, div_ne_zero hv1 hu1, funext fun i => by
      fin_cases i <;> simp [hu0, hv0, div_mul_cancel₀ _ hu1]⟩
  · refine ⟨v 0 / u 0, div_ne_zero (fun hv0 => ?_) hu0, funext fun i => by
      fin_cases i
      · simp [div_mul_cancel₀ _ hu0]
      · have hcr : u 0 * v 1 - u 1 * v 0 = 0 := h0
        change v 1 = (v 0 / u 0) * u 1; field_simp [hu0]; linarith⟩
    have hv1 : v 1 = 0 := by
      have hcr : u 0 * v 1 - u 1 * v 0 = 0 := h0
      rw [hv0, mul_zero, sub_zero, mul_eq_zero] at hcr; exact hcr.resolve_left hu0
    exact hv (funext fun i => by fin_cases i <;> assumption)

-- Open-closed upper half-plane indicator for cyclic sorting in `ℚ²`.
private def semi (u : Fin 2 → ℚ) : Bool := decide (0 < u 1 ∨ (u 1 = 0 ∧ 0 < u 0))

-- Strict cyclic order predicate on `ℚ² \ {0}`.
private def angLt (u v : Fin 2 → ℚ) : Bool :=
  (semi u && !semi v) || (semi u == semi v && decide (0 < cross2 u v))

private theorem semi_true_iff {u : Fin 2 → ℚ} : semi u = true ↔ 0 < u 1 ∨ (u 1 = 0 ∧ 0 < u 0) :=
  decide_eq_true_iff

private theorem semi_false_iff {u : Fin 2 → ℚ} (hu : u ≠ 0) :
    semi u = false ↔ u 1 < 0 ∨ (u 1 = 0 ∧ u 0 < 0) := by
  rw [semi, decide_eq_false_iff_not]; constructor
  · intro h; by_contra hbad
    have hy : 0 ≤ u 1 := by by_contra hy0; exact hbad (Or.inl (not_le.mp hy0))
    rcases eq_or_lt_of_le hy with hy0 | hy0
    · have hx : u 0 = 0 := by
        have hx0 : ¬ 0 < u 0 := fun hp => h (Or.inr ⟨hy0.symm, hp⟩)
        have hx1 : ¬ u 0 < 0 := fun hn => hbad (Or.inr ⟨hy0.symm, hn⟩)
        linarith
      exact hu (funext fun i => by fin_cases i <;> [exact hx; exact hy0.symm])
    · exact h (Or.inl hy0)
  · rintro (h | ⟨h1, h0⟩) <;> rintro (g | ⟨g1, g0⟩) <;> linarith

private theorem semi_true_y_nonneg {u : Fin 2 → ℚ} (h : semi u = true) : 0 ≤ u 1 := by
  rcases semi_true_iff.mp h with h1 | ⟨h1, _⟩ <;> linarith

private theorem semi_false_y_nonpos {u : Fin 2 → ℚ} (hu : u ≠ 0) (h : semi u = false) : u 1 ≤ 0 := by
  rcases (semi_false_iff hu).mp h with h1 | ⟨h1, _⟩ <;> linarith

private theorem cross2_pos_semi_true {u v : Fin 2 → ℚ} (hu : semi u = true) (hv : semi v = true)
    (hcr : 0 < cross2 u v) : 0 < v 1 := by
  by_contra hv1; have hv0 : v 1 = 0 := le_antisymm (not_lt.mp hv1) (semi_true_y_nonneg hv)
  rcases semi_true_iff.mp hv with h | ⟨_, hvx⟩
  · linarith
  · have h1 : cross2 u v = -u 1 * v 0 := by dsimp only [cross2]; rw [hv0]; ring
    have := mul_nonneg (semi_true_y_nonneg hu) hvx.le; linarith

private theorem cross2_pos_semi_false {u v : Fin 2 → ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hs1 : semi u = false) (hs2 : semi v = false) (hcr : 0 < cross2 u v) : v 1 < 0 := by
  by_contra hv1; have hv0 : v 1 = 0 := le_antisymm (semi_false_y_nonpos hv hs2) (not_lt.mp hv1)
  rcases (semi_false_iff hv).mp hs2 with h | ⟨_, hvx⟩
  · linarith
  · have h1 : cross2 u v = (-u 1) * v 0 := by dsimp only [cross2]; rw [hv0]; ring
    have := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (semi_false_y_nonpos hu hs1)) hvx.le; linarith

private theorem angLt_irrefl (u : Fin 2 → ℚ) : angLt u u = false := by
  simp [angLt, cross2_self]

private theorem angLt_trans {u v w : Fin 2 → ℚ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : angLt u v = true) (hvw : angLt v w = true) : angLt u w = true := by
  dsimp only [angLt] at huv hvw ⊢
  cases hsu : semi u <;> cases hsv : semi v <;> cases hsw : semi w <;>
    simp [hsu, hsv, hsw] at huv hvw ⊢
  · have hv1 := cross2_pos_semi_false hu hv hsu hsv huv
    have hw1 := cross2_pos_semi_false hv hw hsv hsw hvw
    have hu1 := semi_false_y_nonpos hu hsu
    have hy := congrFun (cross2_cramer u w v) 1
    simp only [Fin.isValue, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hy
    nlinarith
  · have hv1 := cross2_pos_semi_true hsu hsv huv
    have hw1 := cross2_pos_semi_true hsv hsw hvw
    have hu1 := semi_true_y_nonneg hsu
    have hy := congrFun (cross2_cramer u w v) 1
    simp only [Fin.isValue, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hy
    nlinarith

private theorem angLt_asymm {u v : Fin 2 → ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : angLt u v = true) : angLt v u = false := by
  by_contra hvu; have h := Bool.eq_true_of_not_eq_false hvu
  have h1 := angLt_trans hu hv hu huv h; rw [angLt_irrefl] at h1; exact Bool.false_ne_true h1

private theorem angLt_total_of_non_pos_mul {u v : Fin 2 → ℚ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hnp : ¬ ∃ c : ℚ, 0 < c ∧ v = c • u) : angLt u v = true ∨ angLt v u = true := by
  cases hsu : semi u <;> cases hsv : semi v
  · rcases lt_trichotomy (cross2 u v) 0 with hlt | heq | hgt
    · exact Or.inr (by simp [angLt, hsu, hsv]; linarith [cross2_antisymm u v])
    · exfalso; obtain ⟨c, hc0, hvc⟩ := cross2_pos_mul u v hu hv heq
      rcases (semi_false_iff hu).mp hsu with hu1 | ⟨hu1, hu0⟩
      · rcases (semi_false_iff hv).mp hsv with hv1 | ⟨hv1, _⟩
        · have hv1' : v 1 = c * u 1 := by rw [hvc]; rfl
          exact hnp ⟨c, by nlinarith, hvc⟩
        · have hv1' : v 1 = c * u 1 := by rw [hvc]; rfl
          exact hc0 ((mul_eq_zero.mp (by linarith)).resolve_right hu1.ne)
      · rcases (semi_false_iff hv).mp hsv with hv1 | ⟨_, hv0⟩
        · have hv1' : v 1 = c * u 1 := by rw [hvc]; rfl
          rw [hu1, mul_zero] at hv1'; linarith
        · have hv0' : v 0 = c * u 0 := by rw [hvc]; rfl
          exact hnp ⟨c, by nlinarith, hvc⟩
    · exact Or.inl (by simp [angLt, hsu, hsv, hgt])
  · exact Or.inr (by simp [angLt, hsu, hsv])
  · exact Or.inl (by simp [angLt, hsu, hsv])
  · rcases lt_trichotomy (cross2 u v) 0 with hlt | heq | hgt
    · exact Or.inr (by simp [angLt, hsu, hsv]; linarith [cross2_antisymm u v])
    · exfalso; obtain ⟨c, hc0, hvc⟩ := cross2_pos_mul u v hu hv heq
      rcases semi_true_iff.mp hsu with hu1 | ⟨hu1, hu0⟩
      · rcases semi_true_iff.mp hsv with hv1 | ⟨hv1, _⟩
        · have hv1' : v 1 = c * u 1 := by rw [hvc]; rfl
          exact hnp ⟨c, by nlinarith, hvc⟩
        · have hv1' : v 1 = c * u 1 := by rw [hvc]; rfl
          exact hc0 ((mul_eq_zero.mp (show c * u 1 = 0 by linarith)).resolve_right hu1.ne')
      · rcases semi_true_iff.mp hsv with hv1 | ⟨_, hv0⟩
        · have hv1' : v 1 = c * u 1 := by rw [hvc]; rfl
          rw [hu1, mul_zero] at hv1'; linarith
        · have hv0' : v 0 = c * u 0 := by rw [hvc]; rfl
          exact hnp ⟨c, by nlinarith, hvc⟩
    · exact Or.inl (by simp [angLt, hsu, hsv, hgt])

private def cycBetween (u v w : Fin 2 → ℚ) : Prop :=
  (angLt u v = true ∧ angLt v w = true) ∨
  (angLt v w = true ∧ angLt w u = true) ∨
  (angLt w u = true ∧ angLt u v = true)

private theorem cross2_of_cycBetween {u v w : Fin 2 → ℚ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hcyc : cycBetween u v w) (hcr : 0 < cross2 u w) : 0 < cross2 u v ∧ 0 < cross2 v w := by
  have h1 : ∀ a b : Fin 2 → ℚ, a ≠ 0 → b ≠ 0 → angLt a b = true →
      semi a = false → semi b = true → False := by
    intro a b _ _ hab ha hb; dsimp only [angLt] at hab; simp [ha, hb] at hab
  have hord : (semi u = true → semi w = false → angLt u v = true ∧ angLt v w = true) ∧
      (semi u = semi w → angLt u v = true ∧ angLt v w = true) ∧
      (semi u = false → semi w = true → (angLt v w = true ∧ angLt w u = true) ∨
        (angLt w u = true ∧ angLt u v = true)) := by
    refine ⟨fun hsu hsw => ?_, fun hseq => ?_, fun hsu hsw => ?_⟩
    · have huw : angLt u w = true := by dsimp only [angLt]; simp [hsu, hsw]
      rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact absurd h2 (by rw [angLt_asymm hu hw huw]; simp)
      · exact absurd h1 (by rw [angLt_asymm hu hw huw]; simp)
    · have huw : angLt u w = true := by dsimp only [angLt]; simp [hseq, hcr]
      rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact absurd h2 (by rw [angLt_asymm hu hw huw]; simp)
      · exact absurd h1 (by rw [angLt_asymm hu hw huw]; simp)
    · have hwu : angLt w u = true := by dsimp only [angLt]; simp [hsu, hsw]
      rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (angLt_trans hu hv hw h1 h2) (by rw [angLt_asymm hw hu hwu]; simp)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
  cases hsu : semi u <;> cases hsv : semi v <;> cases hsw : semi w
  · obtain ⟨huv, hvw⟩ := hord.2.1 (hsu.trans hsw.symm)
    simp [angLt, hsu, hsv, hsw] at huv hvw; exact ⟨huv, hvw⟩
  · rcases hord.2.2 hsu hsw with ⟨hvw, _⟩ | ⟨_, huv⟩
    · exfalso; exact h1 v w hv hw hvw hsv hsw
    · simp [angLt, hsu, hsv] at huv
      have hu0 : u 1 < 0 := by
        by_contra hle; have hu1 := le_antisymm (semi_false_y_nonpos hu hsu) (not_lt.mp hle)
        rcases (semi_false_iff hu).mp hsu with h | ⟨_, hux⟩
        · linarith
        · have h1' : cross2 u w = u 0 * w 1 := by dsimp only [cross2]; rw [hu1]; ring
          have := mul_nonpos_of_nonpos_of_nonneg hux.le (semi_true_y_nonneg hsw); linarith
      have hw1 := lt_or_eq_of_le (semi_true_y_nonneg hsw)
      have hv1 := cross2_pos_semi_false hu hv hsu hsv huv
      have hy := congrFun (cross2_cramer u w v) 1
      simp only [Fin.isValue, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hy
      have hvw : 0 < cross2 v w := by
        rcases hw1 with hw_p | hw0
        · nlinarith
        · rcases semi_true_iff.mp hsw with h | ⟨_, hwx⟩
          · linarith
          · have h1' : cross2 v w = -v 1 * w 0 := by dsimp only [cross2]; rw [← hw0]; ring
            nlinarith
      exact ⟨huv, hvw⟩
  · exfalso; obtain ⟨huv, hvw⟩ := hord.2.1 (hsu.trans hsw.symm); exact h1 u v hu hv huv hsu hsv
  · rcases hord.2.2 hsu hsw with ⟨hvw, _⟩ | ⟨_, huv⟩
    · simp [angLt, hsv, hsw] at hvw
      have hw1 := cross2_pos_semi_true hsv hsw hvw
      have hu0 : u 1 < 0 := by
        by_contra hle; have hu1 := le_antisymm (semi_false_y_nonpos hu hsu) (not_lt.mp hle)
        rcases (semi_false_iff hu).mp hsu with h | ⟨_, hux⟩
        · linarith
        · have hcr' : cross2 u w = u 0 * w 1 := by dsimp only [cross2]; rw [hu1]; ring
          nlinarith
      have hy := congrFun (cross2_cramer u w v) 1
      simp only [Fin.isValue, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hy
      have huv : 0 < cross2 u v := by
        have hvnn := semi_true_y_nonneg hsv
        nlinarith
      exact ⟨huv, hvw⟩
    · exfalso; exact h1 u v hu hv huv hsu hsv
  · obtain ⟨huv, hvw⟩ := hord.1 hsu hsw
    simp [angLt, hsu, hsv, hsw] at huv hvw
    have hv1 := cross2_pos_semi_false hv hw hsv hsw hvw
    have hu1 : 0 < u 1 := by
      by_contra hle; have hu0 := le_antisymm (not_lt.mp hle) (semi_true_y_nonneg hsu)
      rcases semi_true_iff.mp hsu with h | ⟨_, hux⟩
      · linarith
      · have hcr' : cross2 u w = u 0 * w 1 := by dsimp only [cross2]; rw [hu0]; ring
        have := mul_nonpos_of_nonneg_of_nonpos hux.le (semi_false_y_nonpos hw hsw); linarith
    have hy := congrFun (cross2_cramer u w v) 1
    simp only [Fin.isValue, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hy
    have hv_np := semi_false_y_nonpos hv hsv
    have h_w1 : w 1 < 0 := by
      by_contra hle; have hw0 := le_antisymm (semi_false_y_nonpos hw hsw) (not_lt.mp hle)
      rcases (semi_false_iff hw).mp hsw with h | ⟨_, hwx⟩
      · linarith
      · have h1' : cross2 v w = -v 1 * w 0 := by dsimp only [cross2]; rw [hw0]; ring
        nlinarith
    have hcr_uv : 0 < cross2 u v := by nlinarith
    exact ⟨hcr_uv, hvw⟩
  · exfalso; obtain ⟨huv, hvw⟩ := hord.2.1 (hsu.trans hsw.symm); exact h1 v w hv hw hvw hsv hsw
  · obtain ⟨huv, hvw⟩ := hord.1 hsu hsw
    simp [angLt, hsu, hsv, hsw] at huv hvw
    have hv1 := cross2_pos_semi_true hsu hsv huv
    have hw1 := semi_false_y_nonpos hw hsw
    have hu1 : 0 < u 1 := by
      by_contra hle; have hu0 := le_antisymm (not_lt.mp hle) (semi_true_y_nonneg hsu)
      rcases semi_true_iff.mp hsu with h | ⟨_, hux⟩
      · linarith
      · have hcr' : cross2 u w = u 0 * w 1 := by dsimp only [cross2]; rw [hu0]; ring
        have := mul_nonpos_of_nonneg_of_nonpos hux.le hw1; linarith
    have hy := congrFun (cross2_cramer u w v) 1
    simp only [Fin.isValue, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hy
    exact ⟨huv, by nlinarith⟩
  · obtain ⟨huv, hvw⟩ := hord.2.1 (hsu.trans hsw.symm)
    simp [angLt, hsu, hsv, hsw] at huv hvw; exact ⟨huv, hvw⟩

open Classical in
private noncomputable def tightRows {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) :
    Finset (Fin m) :=
  Finset.univ.filter fun i => ∃ x ∈ polyhedron A b, A i ⬝ᵥ x = b i

open Classical in
private theorem mem_tightRows_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ} {i : Fin m} :
    i ∈ tightRows A b ↔ ∃ x ∈ polyhedron A b, A i ⬝ᵥ x = b i := by
  simp [tightRows]

private theorem polyhedron_eq_tightRows {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    {o : Fin d → ℚ} (ho : ∀ i : Fin m, A i ⬝ᵥ o < b i) :
    {x : Fin d → ℚ | ∀ i ∈ tightRows A b, A i ⬝ᵥ x ≤ b i} = polyhedron A b ∧
    (∀ j : Fin m, j ∉ tightRows A b → ∀ x ∈ polyhedron A b, A j ⬝ᵥ x < b j) := by
  classical
  refine ⟨Set.ext fun x => ⟨fun hx => ?_, fun hx i _ => hx i⟩, fun j hj x hx => lt_of_le_of_ne (hx j)
    fun heq => hj (mem_tightRows_iff.mpr ⟨x, hx, heq⟩)⟩
  by_contra hnot
  have hbad : ∃ i0 : Fin m, b i0 < A i0 ⬝ᵥ x := by
    by_contra hle; push Not at hle; exact hnot hle
  rcases hbad with ⟨i0, hi0⟩
  let S : Finset (Fin m) := Finset.univ.filter fun i => A i ⬝ᵥ o < A i ⬝ᵥ x
  have hi0S : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (ho i0) hi0⟩
  let ratio : Fin m → ℚ := fun i => (b i - A i ⬝ᵥ o) / (A i ⬝ᵥ x - A i ⬝ᵥ o)
  obtain ⟨iStar, hiStarS, hiStarMin⟩ := Finset.exists_min_image S ratio ⟨i0, hi0S⟩
  have hden_pos : ∀ i ∈ S, 0 < A i ⬝ᵥ x - A i ⬝ᵥ o := fun i hi =>
    sub_pos.mpr (Finset.mem_filter.mp hi).2
  let t : ℚ := ratio iStar
  have ht_pos : 0 < t := div_pos (sub_pos.mpr (ho iStar)) (hden_pos iStar hiStarS)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (hiStarMin i0 hi0S)
    ((div_lt_one (hden_pos i0 hi0S)).mpr (by linarith))
  let y : Fin d → ℚ := o + t • (x - o)
  have hy_P : y ∈ polyhedron A b := fun j => by
    change A j ⬝ᵥ y ≤ b j
    rw [show y = o + t • (x - o) from rfl, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sub]
    by_cases hjS : j ∈ S
    · have htj : t ≤ ratio j := hiStarMin j hjS
      have hmul := mul_le_mul_of_nonneg_right htj (hden_pos j hjS).le
      rw [div_mul_cancel₀ _ (ne_of_gt (hden_pos j hjS))] at hmul
      linarith
    · have hj_le : A j ⬝ᵥ x - A j ⬝ᵥ o ≤ 0 := by
        have hnot_lt : ¬ A j ⬝ᵥ o < A j ⬝ᵥ x := fun h => hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        linarith
      nlinarith [ho j, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hj_le]
  have hy_eq : A iStar ⬝ᵥ y = b iStar := by
    rw [show y = o + t • (x - o) from rfl, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sub]
    dsimp only [t, ratio]; rw [div_mul_cancel₀ _ (ne_of_gt (hden_pos iStar hiStarS))]; ring
  have hiStar_tight : iStar ∈ tightRows A b := mem_tightRows_iff.mpr ⟨y, hy_P, hy_eq⟩
  have hx_iStar := hx iStar hiStar_tight
  have hiStar_gt : b iStar < A iStar ⬝ᵥ x := by
    have hmul := mul_lt_mul_of_pos_right ht_lt1 (hden_pos iStar hiStarS)
    dsimp only [t, ratio] at hmul; rw [div_mul_cancel₀ _ (ne_of_gt (hden_pos iStar hiStarS))] at hmul
    linarith
  linarith

private theorem tightRows_ne_zero {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    {o : Fin d → ℚ} (ho : ∀ i : Fin m, A i ⬝ᵥ o < b i) {i : Fin m} (hi : i ∈ tightRows A b) :
    A i ≠ 0 := fun h0 => by
  obtain ⟨x, _, hx⟩ := mem_tightRows_iff.mp hi
  have h1 := ho i; rw [h0, zero_dotProduct] at h1 hx; linarith

private theorem isBasis_pair_of_cross2_ne_zero {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ)
    {i j : Fin m} (hcr : cross2 (A i) (A j) ≠ 0) : IsBasis A {i, j} := by
  have hij : i ≠ j := fun h => hcr (by rw [h, cross2_self])
  have hcard : ({i, j} : Finset (Fin m)).card = 2 := by
    rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hij), Finset.card_singleton]
  refine isBasis_of_ker_eq_zero A {i, j} hcard fun v hv => ?_
  let e := ({i, j} : Finset (Fin m)).orderIsoOfFin hcard
  have hrow : ∀ r ∈ ({i, j} : Finset (Fin m)), A r ⬝ᵥ v = 0 := fun r hr => by
    have h1 := congrFun hv (e.symm ⟨r, hr⟩)
    change basisMatrix A {i, j} hcard (e.symm ⟨r, hr⟩) ⬝ᵥ v = 0 at h1
    rw [basisMatrix_row] at h1; simpa [e] using h1
  have hvi : A i 0 * v 0 + A i 1 * v 1 = 0 := by
    have h0 := hrow i (by simp); rwa [dotProduct, Fin.sum_univ_two] at h0
  have hvj : A j 0 * v 0 + A j 1 * v 1 = 0 := by
    have h0 := hrow j (by simp); rwa [dotProduct, Fin.sum_univ_two] at h0
  have hv0 : cross2 (A i) (A j) * v 0 = 0 := by
    calc cross2 (A i) (A j) * v 0
        = A j 1 * (A i 0 * v 0 + A i 1 * v 1) - A i 1 * (A j 0 * v 0 + A j 1 * v 1) := by
          dsimp only [cross2]; ring
      _ = 0 := by rw [hvi, hvj]; ring
  have hv1 : cross2 (A i) (A j) * v 1 = 0 := by
    calc cross2 (A i) (A j) * v 1
        = A i 0 * (A j 0 * v 0 + A j 1 * v 1) - A j 0 * (A i 0 * v 0 + A i 1 * v 1) := by
          dsimp only [cross2]; ring
      _ = 0 := by rw [hvi, hvj]; ring
  have hv0' : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_left hcr
  have hv1' : v 1 = 0 := (mul_eq_zero.mp hv1).resolve_left hcr
  exact funext fun c => by fin_cases c <;> [exact hv0'; exact hv1']

private theorem not_all_eq_of_isNonDegenerate_pair {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℚ}
    {b : Fin m → ℚ} (hnd : IsNonDegenerateSystem A b) {i j k : Fin m}
    (hcr : cross2 (A i) (A j) ≠ 0) (hk_not : k ∉ ({i, j} : Finset (Fin m)))
    {x : Fin 2 → ℚ} (hi : A i ⬝ᵥ x = b i) (hj : A j ⬝ᵥ x = b j) (hk : A k ⬝ᵥ x = b k) : False := by
  have hU := isBasis_pair_of_cross2_ne_zero A hcr
  have hx := eq_basicSol_of_forall_eq A b {i, j} hU fun r hr => by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact hi
    · rw [Finset.mem_singleton.mp hr']; exact hj
  exact hnd.2.2 {i, j} hU k hk_not (hx ▸ hk)

private theorem tightRows_no_pos_mul {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℚ} {b : Fin m → ℚ}
    {o : Fin 2 → ℚ} (ho : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (hbnd : IsBoundedPoly (polyhedron A b)) (hnd : IsNonDegenerateSystem A b)
    {i j : Fin m} (hi : i ∈ tightRows A b) (hj : j ∈ tightRows A b) (hne : i ≠ j) :
    ¬ ∃ c : ℚ, 0 < c ∧ A j = c • A i := by
  classical
  rintro ⟨c, hc0, hj_eq⟩
  obtain ⟨xi, hxiP, hxi_eq⟩ := mem_tightRows_iff.mp hi
  obtain ⟨xj, hxjP, hxj_eq⟩ := mem_tightRows_iff.mp hj
  have hcb_le : c * b i ≤ b j := by
    have h1 := hxiP j; change A j ⬝ᵥ xi ≤ b j at h1
    rw [hj_eq, smul_dotProduct, smul_eq_mul, hxi_eq] at h1; exact h1
  have hcb_ge : b j ≤ c * b i := by
    have h1 := hxjP i; change A i ⬝ᵥ xj ≤ b i at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    rw [← smul_eq_mul, ← smul_dotProduct, ← hj_eq, hxj_eq] at h2; exact h2
  have hbj_eq : b j = c * b i := le_antisymm hcb_ge hcb_le
  have hxi_j : A j ⬝ᵥ xi = b j := by rw [hj_eq, smul_dotProduct, smul_eq_mul, hxi_eq, hbj_eq]
  let dir : Fin 2 → ℚ := ![-(A i 1), A i 0]
  have hdir_ne : dir ≠ 0 := fun hd0 => tightRows_ne_zero ho hi (funext fun r => by
    fin_cases r
    · exact congrFun hd0 1
    · have := congrFun hd0 0; dsimp only [dir] at this; simp at this; exact this)
  have hdi : A i ⬝ᵥ dir = 0 := by rw [dotProduct, Fin.sum_univ_two]; dsimp only [dir]; simp; ring
  have hdj : A j ⬝ᵥ dir = 0 := by rw [hj_eq, smul_dotProduct, smul_eq_mul, hdi, mul_zero]
  have hpos_exit : ∃ k : Fin m, 0 < A k ⬝ᵥ dir := by
    by_contra hle; push Not at hle
    exact hdir_ne (ker_eq_zero_of_bounded hbnd hxiP fun k => hle k)
  rcases hpos_exit with ⟨k, hkd⟩
  have hcr_ik : cross2 (A i) (A k) ≠ 0 := by
    have h1 : A k ⬝ᵥ dir = cross2 (A i) (A k) := by
      rw [dotProduct, Fin.sum_univ_two]; dsimp only [dir, cross2]; simp; ring
    linarith
  have hkj : k ≠ j := fun h => by rw [h] at hkd; linarith
  have hki : k ≠ i := fun h => by rw [h] at hkd; linarith
  let t : ℚ := (b k - A k ⬝ᵥ xi) / (A k ⬝ᵥ dir)
  let x' : Fin 2 → ℚ := xi + t • dir
  have hxi' : A i ⬝ᵥ x' = b i := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdi, mul_zero, add_zero]; exact hxi_eq
  have hxj' : A j ⬝ᵥ x' = b j := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hdj, mul_zero, add_zero]; exact hxi_j
  have hxk' : A k ⬝ᵥ x' = b k := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    dsimp only [t]; rw [div_mul_cancel₀ _ (ne_of_gt hkd)]; ring
  exact not_all_eq_of_isNonDegenerate_pair hnd hcr_ik
    (fun hm => by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hne rfl
      · exact hkj.symm (Finset.mem_singleton.mp hm'))
    hxi' hxk' hxj'

private theorem exists_sorted_cyclic_list {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ)
    (S : Finset (Fin m)) (hne : ∀ i ∈ S, A i ≠ 0)
    (hnp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ ∃ c : ℚ, 0 < c ∧ A j = c • A i) :
    ∃ L : List (Fin m), L.Nodup ∧ L.Pairwise (fun i j => angLt (A i) (A j) = true) ∧
      ∀ i, i ∈ L ↔ i ∈ S := by
  classical
  have hins : ∀ (a : Fin m) (L : List (Fin m)), a ∉ L → A a ≠ 0 →
      (∀ x ∈ L, A x ≠ 0 ∧ ¬ ∃ c : ℚ, 0 < c ∧ A x = c • A a) →
      L.Pairwise (fun i j => angLt (A i) (A j) = true) →
      ∃ L' : List (Fin m), L'.Pairwise (fun i j => angLt (A i) (A j) = true) ∧
        ∀ i, i ∈ L' ↔ i = a ∨ i ∈ L := by
    intro a L; induction L with
    | nil => intro _ _ _ _; exact ⟨[a], List.pairwise_singleton _ _, fun i => by simp⟩
    | cons x xs ih =>
      intro ha_not ha_nz hprop hpw
      have hx_prop := hprop x List.mem_cons_self
      have hpw_x : ∀ y ∈ xs, angLt (A x) (A y) = true := (List.pairwise_cons.mp hpw).1
      have hpw_xs : xs.Pairwise (fun i j => angLt (A i) (A j) = true) := (List.pairwise_cons.mp hpw).2
      rcases angLt_total_of_non_pos_mul ha_nz hx_prop.1 hx_prop.2 with hax | hxa
      · refine ⟨a :: x :: xs, List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩, fun i => by simp⟩
        rcases List.mem_cons.mp hy with rfl | hy_xs
        · exact hax
        · exact angLt_trans ha_nz hx_prop.1 (hprop y (List.mem_cons_of_mem x hy_xs)).1 hax (hpw_x y hy_xs)
      · obtain ⟨L', hpw', hmem'⟩ := ih (fun h => ha_not (List.mem_cons_of_mem x h)) ha_nz
          (fun y hy => hprop y (List.mem_cons_of_mem x hy)) hpw_xs
        refine ⟨x :: L', List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw'⟩,
          fun i => by simp only [List.mem_cons, hmem']; tauto⟩
        rcases (hmem' y).mp hy with rfl | hys
        · exact hxa
        · exact hpw_x y hys
  suffices h : ∃ L : List (Fin m), L.Pairwise (fun i j => angLt (A i) (A j) = true) ∧
      ∀ i, i ∈ L ↔ i ∈ S by
    rcases h with ⟨L, hpw, hmem⟩
    refine ⟨L, List.nodup_iff_pairwise_ne.mpr (hpw.imp fun h he => by
      rw [he, angLt_irrefl] at h; exact Bool.false_ne_true h), hpw, hmem⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨[], List.Pairwise.nil, fun i => by simp⟩
  | insert a S' ha ih =>
    obtain ⟨L, hpw, hmem⟩ := ih (fun i hi => hne i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => hnp i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    have ha_not : a ∉ L := fun h => ha ((hmem a).mp h)
    have ha_nz : A a ≠ 0 := hne a (Finset.mem_insert_self a S')
    have hprop : ∀ x ∈ L, A x ≠ 0 ∧ ¬ ∃ c : ℚ, 0 < c ∧ A x = c • A a := fun x hx =>
      have hxS : x ∈ S' := (hmem x).mp hx
      ⟨hne x (Finset.mem_insert_of_mem hxS),
        hnp a (Finset.mem_insert_self a S') x (Finset.mem_insert_of_mem hxS) (fun h => ha (h ▸ hxS))⟩
    obtain ⟨L', hpw', hmem'⟩ := hins a L ha_not ha_nz hprop hpw
    exact ⟨L', hpw', fun i => by rw [hmem', hmem, Finset.mem_insert]⟩

private theorem opp_disjoint {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℚ} {b : Fin m → ℚ}
    {o : Fin 2 → ℚ} (ho : ∀ i : Fin m, A i ⬝ᵥ o < b i) {i j : Fin m} {c : ℚ}
    (hc : 0 < c) (heq : A j = (-c) • A i) (x : Fin 2 → ℚ) :
    ¬ (b i ≤ A i ⬝ᵥ x ∧ b j ≤ A j ⬝ᵥ x) := fun ⟨hi, hj⟩ => by
  have h1 : A j ⬝ᵥ x = (-c) * (A i ⬝ᵥ x) := by rw [heq, smul_dotProduct, smul_eq_mul]
  have h2 : A j ⬝ᵥ o = (-c) * (A i ⬝ᵥ o) := by rw [heq, smul_dotProduct, smul_eq_mul]
  have h3 := mul_lt_mul_of_pos_left (ho i) hc
  have h4 := mul_le_mul_of_nonneg_left hi hc.le
  linarith [ho j]

private theorem nonadj_disjoint_of_witness {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℚ} {b : Fin m → ℚ}
    (hnd : IsNonDegenerateSystem A b) {i j k : Fin m} (hik : i ≠ k) (hjk : j ≠ k)
    (hcr_ij : 0 < cross2 (A i) (A j)) (hcr_ik : 0 < cross2 (A i) (A k))
    (hcr_kj : 0 < cross2 (A k) (A j))
    (xk : Fin 2 → ℚ) (hxkP : xk ∈ polyhedron A b) (hxk_eq : A k ⬝ᵥ xk = b k)
    {x : Fin 2 → ℚ} (hxk_le : A k ⬝ᵥ x ≤ b k) :
    ¬ (b i ≤ A i ⬝ᵥ x ∧ b j ≤ A j ⬝ᵥ x) := fun ⟨hix, hjx⟩ => by
  have hcr := cross2_cramer (A i) (A j) (A k)
  have hdx := congrArg (· ⬝ᵥ x) hcr
  have hdxk := congrArg (· ⬝ᵥ xk) hcr
  simp only [smul_dotProduct, add_dotProduct, smul_eq_mul] at hdx hdxk
  have hxki : A i ⬝ᵥ xk ≤ b i := hxkP i
  have hxkj : A j ⬝ᵥ xk ≤ b j := hxkP j
  have hle_i : cross2 (A k) (A j) * (A i ⬝ᵥ xk) ≤ cross2 (A k) (A j) * b i :=
    mul_le_mul_of_nonneg_left hxki hcr_kj.le
  have hle_j : cross2 (A i) (A k) * (A j ⬝ᵥ xk) ≤ cross2 (A i) (A k) * b j :=
    mul_le_mul_of_nonneg_left hxkj hcr_ik.le
  have hge_i : cross2 (A k) (A j) * b i ≤ cross2 (A k) (A j) * (A i ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_left hix hcr_kj.le
  have hge_j : cross2 (A i) (A k) * b j ≤ cross2 (A i) (A k) * (A j ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_left hjx hcr_ik.le
  have hle_k : cross2 (A i) (A j) * (A k ⬝ᵥ x) ≤ cross2 (A i) (A j) * b k :=
    mul_le_mul_of_nonneg_left hxk_le hcr_ij.le
  have heq_k : cross2 (A i) (A j) * (A k ⬝ᵥ xk) = cross2 (A i) (A j) * b k := by rw [hxk_eq]
  have hi_eq : A i ⬝ᵥ xk = b i := by
    by_contra hne
    have hlt : cross2 (A k) (A j) * (A i ⬝ᵥ xk) < cross2 (A k) (A j) * b i :=
      mul_lt_mul_of_pos_left (lt_of_le_of_ne hxki hne) hcr_kj
    linarith
  have hj_eq : A j ⬝ᵥ xk = b j := by
    by_contra hne
    have hlt : cross2 (A i) (A k) * (A j ⬝ᵥ xk) < cross2 (A i) (A k) * b j :=
      mul_lt_mul_of_pos_left (lt_of_le_of_ne hxkj hne) hcr_ik
    linarith
  exact not_all_eq_of_isNonDegenerate_pair hnd hcr_ij.ne' (fun hm => by
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact hik rfl
    · exact hjk (Finset.mem_singleton.mp hm').symm) hi_eq hj_eq hxk_eq

private theorem L_sort_ge3_and_cyc_pos {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℚ} {b : Fin m → ℚ}
    {o : Fin 2 → ℚ} (L : List (Fin m)) (hpw : L.Pairwise (fun i j => angLt (A i) (A j) = true))
    (hne : ∀ i ∈ L, A i ≠ 0) (ho : ∀ i ∈ L, A i ⬝ᵥ o ≤ b i)
    (hbnd : IsBoundedPoly {x : Fin 2 → ℚ | ∀ i ∈ L, A i ⬝ᵥ x ≤ b i}) :
    3 ≤ L.length ∧ ∀ p : Fin L.length,
      0 < cross2 (A L[p.1]) (A (L[(p.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.2)))) := by
  let A_L : Matrix (Fin L.length) (Fin 2) ℚ := Matrix.of fun p => A L[p.1]
  let b_L : Fin L.length → ℚ := fun p => b L[p.1]
  have hP_eq : polyhedron A_L b_L = {x : Fin 2 → ℚ | ∀ i ∈ L, A i ⬝ᵥ x ≤ b i} := Set.ext fun x =>
    ⟨fun hx i hi => by
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hi
      exact hx ⟨p, hp⟩,
     fun hx p => hx L[p.1] (List.getElem_mem p.2)⟩
  have hbnd_L : IsBoundedPoly (polyhedron A_L b_L) := hP_eq ▸ hbnd
  have ho_L : o ∈ polyhedron A_L b_L := fun p => ho L[p.1] (List.getElem_mem p.2)
  have hno_dir : ∀ dir : Fin 2 → ℚ, dir ≠ 0 → (∀ q : Fin L.length, A L[q.1] ⬝ᵥ dir ≤ 0) → False :=
    fun dir hdnz hle => hdnz (ker_eq_zero_of_bounded hbnd_L ho_L fun q => hle q)
  have hge3 : 3 ≤ L.length := by
    by_contra hlt3; push Not at hlt3
    have hlen : L.length = 0 ∨ L.length = 1 ∨ L.length = 2 := by omega
    rcases hlen with h0 | h1 | h2
    · exact hno_dir ![1, 0] (fun h => by have := congrFun h 0; simp at this)
        fun q => absurd (by rw [← h0]; exact q.2) (Nat.not_lt_zero _)
    · let u := A L[0]
      let dir : Fin 2 → ℚ := ![-(u 1), u 0]
      have hu : u ≠ 0 := hne _ (List.getElem_mem (by omega))
      have hdnz : dir ≠ 0 := fun h => hu (funext fun c => by
        fin_cases c
        · exact congrFun h 1
        · have := congrFun h 0; dsimp only [dir] at this; simp at this; exact this)
      exact hno_dir dir hdnz fun q => by
        have hq : q.1 = 0 := by omega
        have hdot : A L[q.1] ⬝ᵥ dir = 0 := by
          have hLq : L[q.1] = L[0] := by simp [hq]
          rw [hLq]; change u ⬝ᵥ dir = 0
          rw [dotProduct, Fin.sum_univ_two]; dsimp only [dir]; simp; ring
        exact hdot.le
    · let u0 := A L[0]; let u1 := A L[1]
      rcases eq_or_ne (cross2 u0 u1) 0 with hcr0 | hcr_ne
      · let dir : Fin 2 → ℚ := ![-(u0 1), u0 0]
        have hu0 : u0 ≠ 0 := hne _ (List.getElem_mem (by omega))
        have hu1 : u1 ≠ 0 := hne _ (List.getElem_mem (by omega))
        have hdnz : dir ≠ 0 := fun h => hu0 (funext fun c => by
          fin_cases c
          · exact congrFun h 1
          · have := congrFun h 0; dsimp only [dir] at this; simp at this; exact this)
        obtain ⟨c, _, hc⟩ := cross2_pos_mul u0 u1 hu0 hu1 hcr0
        exact hno_dir dir hdnz fun q => by
          have h0 : u0 ⬝ᵥ dir = 0 := by
            rw [dotProduct, Fin.sum_univ_two]; dsimp only [dir]; simp; ring
          have h1' : u1 ⬝ᵥ dir = 0 := by rw [hc, smul_dotProduct, smul_eq_mul, h0, mul_zero]
          have hq : q.1 = 0 ∨ q.1 = 1 := by omega
          rcases hq with hq0 | hq1
          · have hLq : L[q.1] = L[0] := by simp [hq0]
            rw [hLq]; change u0 ⬝ᵥ dir ≤ 0; exact h0.le
          · have hLq : L[q.1] = L[1] := by simp [hq1]
            rw [hLq]; change u1 ⬝ᵥ dir ≤ 0; exact h1'.le
      · let sgn : ℚ := if 0 < cross2 u0 u1 then -1 else 1
        let dir : Fin 2 → ℚ := sgn • (![-(u0 1), u0 0] + ![u1 1, -(u1 0)])
        have hdnz : dir ≠ 0 := fun h => by
          have hs0 : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
          have hsum0 := (smul_eq_zero.mp h).resolve_left hs0
          have hx0 := congrFun hsum0 0; have hy0 := congrFun hsum0 1
          simp at hx0 hy0
          have heq : u0 = u1 := funext fun c => by fin_cases c <;> dsimp <;> linarith
          exact hcr_ne (by rw [heq, cross2_self])
        have hd0 : u0 ⬝ᵥ dir = sgn * cross2 u0 u1 := by
          rw [dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct, Fin.sum_univ_two,
            dotProduct, Fin.sum_univ_two]
          dsimp only [cross2]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have hd1 : u1 ⬝ᵥ dir = sgn * cross2 u0 u1 := by
          rw [dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct, Fin.sum_univ_two,
            dotProduct, Fin.sum_univ_two]
          dsimp only [cross2]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have hle_s : sgn * cross2 u0 u1 ≤ 0 := by
          dsimp only [sgn]; split_ifs with hp <;> nlinarith
        exact hno_dir dir hdnz fun q => by
          have hq : q.1 = 0 ∨ q.1 = 1 := by omega
          rcases hq with hq0 | hq1
          · have hLq : L[q.1] = L[0] := by simp [hq0]
            rw [hLq]; change u0 ⬝ᵥ dir ≤ 0; exact hd0.symm ▸ hle_s
          · have hLq : L[q.1] = L[1] := by simp [hq1]
            rw [hLq]; change u1 ⬝ᵥ dir ≤ 0; exact hd1.symm ▸ hle_s
  refine ⟨hge3, fun p => ?_⟩
  let q_idx : ℕ := (p.1 + 1) % L.length
  have hq_lt : q_idx < L.length := Nat.mod_lt _ (by omega)
  let u := A L[p.1]; let v := A L[q_idx]
  have hu : u ≠ 0 := hne _ (List.getElem_mem p.2)
  have hv : v ≠ 0 := hne _ (List.getElem_mem hq_lt)
  by_contra hcr_le; push Not at hcr_le
  rcases eq_or_lt_of_le hcr_le with hcr0 | hcr_lt
  · change cross2 u v = 0 at hcr0
    let dir : Fin 2 → ℚ := ![-(u 1), u 0]
    have hdnz : dir ≠ 0 := fun h => hu (funext fun c => by
      fin_cases c
      · exact congrFun h 1
      · have := congrFun h 0; dsimp only [dir] at this; simp at this; exact this)
    have h_dot_cross : ∀ w : Fin 2 → ℚ, w ⬝ᵥ dir = cross2 u w := fun w => by
      rw [dotProduct, Fin.sum_univ_two]; dsimp only [dir, cross2]; simp; ring
    have hpw_rel : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a < b →
        angLt (A L[a]) (A L[b]) = true := fun ha hb hab => (List.pairwise_iff_getElem.mp hpw) _ _ ha hb hab
    have huv_ang : (p.1 + 1 < L.length → angLt u v = true) ∧ (p.1 + 1 = L.length → angLt v u = true) :=
      ⟨fun hp1 => hpw_rel p.2 hq_lt (by dsimp only [q_idx]; rw [Nat.mod_eq_of_lt hp1]; omega),
       fun hp1 => hpw_rel hq_lt p.2 (by dsimp only [q_idx]; rw [hp1, Nat.mod_self]; omega)⟩
    exact hno_dir dir hdnz fun r => by
      rw [h_dot_cross]
      let w := A L[r.1]
      change cross2 u w ≤ 0
      have hw : w ≠ 0 := hne _ (List.getElem_mem r.2)
      by_cases hrp : r.1 = p.1
      · have hLrp : L[r.1] = L[p.1] := by simp [hrp]
        change cross2 u (A L[r.1]) ≤ 0; rw [hLrp]; change cross2 u u ≤ 0; rw [cross2_self]
      · by_cases hrq : r.1 = q_idx
        · have hLrq : L[r.1] = L[q_idx] := by simp [hrq]
          change cross2 u (A L[r.1]) ≤ 0; rw [hLrq]; exact hcr0.le
        · by_cases hp1 : p.1 + 1 < L.length
          · have hq_eq : q_idx = p.1 + 1 := Nat.mod_eq_of_lt hp1
            have huv := huv_ang.1 hp1
            have hsu : semi u = true := by
              by_contra hsf; have hsf' : semi u = false := Bool.eq_false_iff.mpr hsf
              cases hsv : semi v <;> simp [angLt, hsf', hsv] at huv
              linarith [hcr0]
            have hsv : semi v = false := by
              by_contra hst; have hst' : semi v = true := Bool.eq_true_of_not_eq_false hst
              simp [angLt, hsu, hst'] at huv
              linarith [hcr0]
            obtain ⟨c, hc0, hvc⟩ := cross2_pos_mul u v hu hv hcr0
            have hc_neg : c < 0 := by
              rcases semi_true_iff.mp hsu with hu1 | ⟨hu1, hu0⟩
              · have hv1 := semi_false_y_nonpos hv hsv
                rcases lt_or_eq_of_le hv1 with hv1_lt | hv1_eq
                · have : v 1 = c * u 1 := by rw [hvc]; rfl
                  nlinarith
                · have h1' : v 1 = c * u 1 := by rw [hvc]; rfl
                  exfalso; exact hc0 ((mul_eq_zero.mp (show c * u 1 = 0 by linarith)).resolve_right hu1.ne')
              · rcases (semi_false_iff hv).mp hsv with hv1 | ⟨_, hv0⟩
                · have : v 1 = c * u 1 := by rw [hvc]; rfl
                  rw [hu1, mul_zero] at this; linarith
                · have : v 0 = c * u 0 := by rw [hvc]; rfl
                  nlinarith
            rcases lt_trichotomy r.1 p.1 with hr_lt | hr_eq | hr_gt
            · have hwu : angLt w u = true := hpw_rel r.2 p.2 hr_lt
              have hsw : semi w = true := by
                by_contra hsf; have hsf' : semi w = false := Bool.eq_false_iff.mpr hsf
                simp [angLt, hsf', hsu] at hwu
              simp [angLt, hsw, hsu] at hwu
              linarith [cross2_antisymm u w]
            · exact absurd hr_eq hrp
            · have hq_lt_r : q_idx < r.1 := by omega
              have hvw : angLt v w = true := hpw_rel hq_lt r.2 hq_lt_r
              have hsw : semi w = false := by
                by_contra hst; have hst' : semi w = true := Bool.eq_true_of_not_eq_false hst
                simp [angLt, hsv, hst'] at hvw
              simp [angLt, hsv, hsw] at hvw
              have hvw' : cross2 v w = (-c) * (-cross2 u w) := by rw [hvc, cross2_smul_left]; ring
              nlinarith
          · have hp1' : p.1 + 1 = L.length := by omega
            have hq0 : q_idx = 0 := by dsimp only [q_idx]; rw [hp1', Nat.mod_self]
            have hvu := huv_ang.2 hp1'
            have hcr0' : cross2 v u = 0 := by rw [cross2_antisymm v u]; linarith
            have hsv : semi v = true := by
              by_contra hsf; have hsf' : semi v = false := Bool.eq_false_iff.mpr hsf
              cases hsu : semi u <;> simp [angLt, hsf', hsu] at hvu
              linarith [hcr0']
            have hsu : semi u = false := by
              by_contra hst; have hst' : semi u = true := Bool.eq_true_of_not_eq_false hst
              simp [angLt, hsv, hst'] at hvu
              linarith [hcr0']
            obtain ⟨c, hc0, huc⟩ := cross2_pos_mul v u hv hu hcr0'
            have hc_neg : c < 0 := by
              rcases semi_true_iff.mp hsv with hv1 | ⟨hv1, hv0⟩
              · rcases (semi_false_iff hu).mp hsu with hu1 | ⟨hu1, _⟩
                · have : u 1 = c * v 1 := by rw [huc]; rfl
                  nlinarith
                · have : u 1 = c * v 1 := by rw [huc]; rfl
                  exfalso; exact hc0 ((mul_eq_zero.mp (show c * v 1 = 0 by linarith)).resolve_right hv1.ne')
              · rcases (semi_false_iff hu).mp hsu with hu1 | ⟨_, hu0⟩
                · have : u 1 = c * v 1 := by rw [huc]; rfl
                  rw [hv1, mul_zero] at this; linarith
                · have : u 0 = c * v 0 := by rw [huc]; rfl
                  nlinarith
            have hr_gt0 : 0 < r.1 := by omega
            have hr_ltp : r.1 < p.1 := by omega
            have hvw : angLt v w = true := hpw_rel hq_lt r.2 (by rw [hq0]; exact hr_gt0)
            have hwu : angLt w u = true := hpw_rel r.2 p.2 hr_ltp
            cases hsw : semi w
            · simp [angLt, hsw, hsu] at hwu; linarith [cross2_antisymm u w]
            · simp [angLt, hsv, hsw] at hvw
              have h1 : cross2 u w = c * cross2 v w := by rw [huc, cross2_smul_left]
              nlinarith
  · change cross2 u v < 0 at hcr_lt
    let dir : Fin 2 → ℚ := ![-(u 1), u 0] + ![v 1, -(v 0)]
    have hdnz : dir ≠ 0 := fun h => by
      have hx := congrFun h 0; have hy := congrFun h 1
      simp only [dir, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply] at hx hy
      have heq : u = v := funext fun c => by fin_cases c <;> dsimp <;> linarith
      rw [heq, cross2_self] at hcr_lt; linarith
    have h_dot_cross : ∀ w : Fin 2 → ℚ, w ⬝ᵥ dir = cross2 u w + cross2 w v := fun w => by
      rw [dotProduct_add, dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
      dsimp only [dir, cross2]; simp; ring
    have hpw_rel : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a < b →
        angLt (A L[a]) (A L[b]) = true := fun ha hb hab => (List.pairwise_iff_getElem.mp hpw) _ _ ha hb hab
    exact hno_dir dir hdnz fun r => by
      rw [h_dot_cross]
      let w := A L[r.1]
      have hw : w ≠ 0 := hne _ (List.getElem_mem r.2)
      by_cases hrp : r.1 = p.1
      · have hLrp : L[r.1] = L[p.1] := by simp [hrp]
        change cross2 u (A L[r.1]) + cross2 (A L[r.1]) v ≤ 0
        rw [hLrp]; change cross2 u u + cross2 u v ≤ 0; rw [cross2_self, zero_add]; exact hcr_lt.le
      · by_cases hrq : r.1 = q_idx
        · have hLrq : L[r.1] = L[q_idx] := by simp [hrq]
          change cross2 u (A L[r.1]) + cross2 (A L[r.1]) v ≤ 0
          rw [hLrq]; change cross2 u v + cross2 v v ≤ 0; rw [cross2_self, add_zero]; exact hcr_lt.le
        · have hcyc : cycBetween v w u := by
            by_cases hp1 : p.1 + 1 < L.length
            · have hq_eq : q_idx = p.1 + 1 := Nat.mod_eq_of_lt hp1
              have huv := hpw_rel p.2 hq_lt (by rw [hq_eq]; omega)
              rcases lt_trichotomy r.1 p.1 with hr_lt | hr_eq | hr_gt
              · exact Or.inr (Or.inl ⟨hpw_rel r.2 p.2 hr_lt, huv⟩)
              · exact absurd hr_eq hrp
              · have hq_lt_r : q_idx < r.1 := by omega
                exact Or.inr (Or.inr ⟨huv, hpw_rel hq_lt r.2 hq_lt_r⟩)
            · have hp1' : p.1 + 1 = L.length := by omega
              have hq0 : q_idx = 0 := by dsimp only [q_idx]; rw [hp1', Nat.mod_self]
              have hr_gt0 : 0 < r.1 := by omega
              have hr_ltp : r.1 < p.1 := by omega
              exact Or.inl ⟨hpw_rel hq_lt r.2 (by rw [hq0]; exact hr_gt0), hpw_rel r.2 p.2 hr_ltp⟩
          have hcr_vu : 0 < cross2 v u := by rw [cross2_antisymm v u]; linarith
          obtain ⟨hvw, hwu⟩ := cross2_of_cycBetween hv hw hu hcyc hcr_vu
          rw [cross2_antisymm u w, cross2_antisymm w v]; linarith

private theorem bounded_of_cyc_pos3 {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℚ} {b : Fin m → ℚ}
    {i0 i1 i2 : Fin m}
    (h01 : 0 < cross2 (A i0) (A i1)) (h12 : 0 < cross2 (A i1) (A i2))
    (h20 : 0 < cross2 (A i2) (A i0)) :
    IsBoundedPoly {x : Fin 2 → ℚ | A i0 ⬝ᵥ x ≤ b i0 ∧ A i1 ⬝ᵥ x ≤ b i1 ∧ A i2 ⬝ᵥ x ≤ b i2} := by
  let A3 : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![A i0, A i1, A i2]
  let b3 : Fin 3 → ℚ := ![b i0, b i1, b i2]
  have hP3 : polyhedron A3 b3 =
      {x : Fin 2 → ℚ | A i0 ⬝ᵥ x ≤ b i0 ∧ A i1 ⬝ᵥ x ≤ b i1 ∧ A i2 ⬝ᵥ x ≤ b i2} := by
    ext x; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hx => ⟨hx 0, hx 1, hx 2⟩, fun ⟨h0, h1, h2⟩ r => by fin_cases r <;> assumption⟩
  rw [← hP3]
  refine isBoundedPoly_of_recession_zero (by omega : 0 < 3) fun dir hdir => ?_
  have d0 : A i0 ⬝ᵥ dir ≤ 0 := hdir 0
  have d1 : A i1 ⬝ᵥ dir ≤ 0 := hdir 1
  have d2 : A i2 ⬝ᵥ dir ≤ 0 := hdir 2
  have hcr := congrArg (· ⬝ᵥ dir) (cross2_cramer (A i0) (A i1) (A i2))
  simp only [smul_dotProduct, add_dotProduct, smul_eq_mul] at hcr
  have heq0 : A i0 ⬝ᵥ dir = 0 := by
    by_contra hne
    have hlt : A i0 ⬝ᵥ dir < 0 := lt_of_le_of_ne d0 hne
    nlinarith [cross2_antisymm (A i2) (A i1), cross2_antisymm (A i0) (A i2)]
  have heq1 : A i1 ⬝ᵥ dir = 0 := by
    by_contra hne
    have hlt : A i1 ⬝ᵥ dir < 0 := lt_of_le_of_ne d1 hne
    nlinarith [cross2_antisymm (A i2) (A i1), cross2_antisymm (A i0) (A i2)]
  have hv0 : cross2 (A i0) (A i1) * dir 0 = 0 := by
    calc cross2 (A i0) (A i1) * dir 0
        = A i1 1 * (A i0 ⬝ᵥ dir) - A i0 1 * (A i1 ⬝ᵥ dir) := by
          rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]; dsimp only [cross2]; ring
      _ = 0 := by rw [heq0, heq1]; ring
  have hv1 : cross2 (A i0) (A i1) * dir 1 = 0 := by
    calc cross2 (A i0) (A i1) * dir 1
        = A i0 0 * (A i1 ⬝ᵥ dir) - A i1 0 * (A i0 ⬝ᵥ dir) := by
          rw [dotProduct, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]; dsimp only [cross2]; ring
      _ = 0 := by rw [heq0, heq1]; ring
  exact funext fun c => by
    fin_cases c
    · exact (mul_eq_zero.mp hv0).resolve_left h01.ne'
    · exact (mul_eq_zero.mp hv1).resolve_left h01.ne'

private theorem exists_simplex3_of_ge5 {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℚ} (L : List (Fin m))
    (h5 : 5 ≤ L.length) (hpw : L.Pairwise (fun i j => angLt (A i) (A j) = true))
    (hne : ∀ i ∈ L, A i ≠ 0)
    (hcyc : ∀ p : Fin L.length,
      0 < cross2 (A L[p.1]) (A (L[(p.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.2))))) :
    ∃ (p0 p1 p2 : ℕ), ∃ (hp0 : p0 < L.length) (hp1 : p1 < L.length) (hp2 : p2 < L.length),
      p0 < p1 ∧ p1 < p2 ∧
      0 < cross2 (A L[p0]) (A L[p1]) ∧ 0 < cross2 (A L[p1]) (A L[p2]) ∧
      0 < cross2 (A L[p2]) (A L[p0]) := by
  let t := L.length
  let u (p : ℕ) (hp : p < t) : Fin 2 → ℚ := A L[p]
  have hpw_rel : ∀ {a b : ℕ} (ha : a < t) (hb : b < t), a < b → angLt (u a ha) (u b hb) = true :=
    fun ha hb hab => (List.pairwise_iff_getElem.mp hpw) _ _ ha hb hab
  have h01 : 0 < cross2 (u 0 (by omega)) (u 1 (by omega)) := by
    have h0 := hcyc ⟨0, by omega⟩
    have hm : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by dsimp [t]; omega)
    simpa [u, hm] using h0
  have hlast : cross2 (u 0 (by omega)) (u (t - 1) (by omega)) < 0 := by
    have h1 := hcyc ⟨t - 1, by omega⟩
    have hm : (t - 1 + 1) % L.length = 0 := by
      have : t - 1 + 1 = L.length := by dsimp [t]; omega
      rw [this, Nat.mod_self]
    have h1' : 0 < cross2 (u (t - 1) (by omega)) (u 0 (by omega)) := by simpa [u, hm] using h1
    rw [cross2_antisymm] at h1'; linarith
  let Sneg : Finset ℕ := (Finset.range t).filter fun k =>
    ∃ hk : k < t, 0 < k ∧ cross2 (u 0 (by omega)) (u k hk) < 0
  have hSneg_ne : Sneg.Nonempty := ⟨t - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by omega, by omega, hlast⟩⟩
  let k := Sneg.min' hSneg_ne
  have hk_mem := Finset.min'_mem Sneg hSneg_ne
  have hk_lt : k < t := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_prop : 0 < k ∧ cross2 (u 0 (by omega)) (u k hk_lt) < 0 := by
    obtain ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hk_mem).2; exact ⟨h1, h2⟩
  have hk_ne1 : k ≠ 1 := fun h => by
    have heq : u 1 (by omega) = u k hk_lt := by simp [u, h]
    have hk' := hk_prop.2
    rw [← heq] at hk'
    linarith
  have hk_ge2 : 2 ≤ k := by omega
  let j := k - 1
  have hj_lt : j < t := by omega
  have hj_pos : 0 < j := by omega
  have hj_nonneg : 0 ≤ cross2 (u 0 (by omega)) (u j hj_lt) := by
    by_contra hlt; push Not at hlt
    have hjS : j ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, hj_lt, hj_pos, hlt⟩
    have := Finset.min'_le Sneg j hjS; omega
  have hjk_cr : 0 < cross2 (u j hj_lt) (u k hk_lt) := by
    have h1 := hcyc ⟨j, hj_lt⟩
    have hm : (j + 1) % L.length = k := by
      rw [Nat.mod_eq_of_lt (show j + 1 < L.length by dsimp [t, j] at *; omega)]
      dsimp [j]; omega
    simpa [u, hm] using h1
  have hk0_cr : 0 < cross2 (u k hk_lt) (u 0 (by omega)) := by
    rw [cross2_antisymm]; linarith [hk_prop.2]
  rcases lt_or_eq_of_le hj_nonneg with hj_pos_cr | hj_zero_cr
  · exact ⟨0, j, k, by omega, hj_lt, hk_lt, hj_pos, by omega, hj_pos_cr, hjk_cr, hk0_cr⟩
  · have hcr_0j : cross2 (u 0 (by omega)) (u j hj_lt) = 0 := hj_zero_cr.symm
    have h0j_ang := hpw_rel (by omega) hj_lt hj_pos
    have hu0 : u 0 (by omega) ≠ 0 := hne _ (List.getElem_mem (by omega))
    have huj : u j hj_lt ≠ 0 := hne _ (List.getElem_mem hj_lt)
    have hsu0 : semi (u 0 (by omega)) = true := by
      by_contra hsf; have hsf' : semi (u 0 (by omega)) = false := Bool.eq_false_iff.mpr hsf
      cases hsj : semi (u j hj_lt) <;> simp [angLt, hsf', hsj] at h0j_ang
      linarith [hcr_0j]
    have hsuj : semi (u j hj_lt) = false := by
      by_contra hst; have hst' : semi (u j hj_lt) = true := Bool.eq_true_of_not_eq_false hst
      simp [angLt, hsu0, hst'] at h0j_ang
      linarith [hcr_0j]
    obtain ⟨c, hc0, huc_j⟩ := cross2_pos_mul (u 0 (by omega)) (u j hj_lt) hu0 huj hcr_0j
    have hc_neg : c < 0 := by
      rcases semi_true_iff.mp hsu0 with hu1 | ⟨hu1, hu0x⟩
      · rcases (semi_false_iff huj).mp hsuj with hj1 | ⟨hj1, _⟩
        · have : u j hj_lt 1 = c * u 0 (by omega) 1 := by rw [huc_j]; rfl
          nlinarith
        · have : u j hj_lt 1 = c * u 0 (by omega) 1 := by rw [huc_j]; rfl
          exfalso; exact hc0 ((mul_eq_zero.mp (show c * u 0 (by omega) 1 = 0 by linarith)).resolve_right hu1.ne')
      · rcases (semi_false_iff huj).mp hsuj with hj1 | ⟨_, hj0x⟩
        · have : u j hj_lt 1 = c * u 0 (by omega) 1 := by rw [huc_j]; rfl
          rw [hu1, mul_zero] at this; linarith
        · have : u j hj_lt 0 = c * u 0 (by omega) 0 := by rw [huc_j]; rfl
          nlinarith
    have hj_ne1 : j ≠ 1 := fun h => by
      have heq : u 1 (by omega) = u j hj_lt := by simp [u, h]
      rw [← heq] at hcr_0j; linarith
    have hj_ge2 : 2 ≤ j := by omega
    have h1j_cr : 0 < cross2 (u 1 (by omega)) (u j hj_lt) := by
      rw [huc_j, cross2_smul_right, cross2_antisymm (u 1 (by omega)) (u 0 (by omega))]; nlinarith
    rcases lt_trichotomy (cross2 (u k hk_lt) (u 1 (by omega))) 0 with hk1_neg | hk1_zero | hk1_pos
    · exact ⟨0, 1, k, by omega, by omega, hk_lt, by omega, by omega, h01, by rw [cross2_antisymm]; linarith, hk0_cr⟩
    · have hjk_ang := hpw_rel hj_lt hk_lt (by omega)
      have huk : u k hk_lt ≠ 0 := hne _ (List.getElem_mem hk_lt)
      have hsuk : semi (u k hk_lt) = false := by
        by_contra hst; have hst' : semi (u k hk_lt) = true := Bool.eq_true_of_not_eq_false hst
        simp [angLt, hsuj, hst'] at hjk_ang
      have h0p_pos : ∀ p (hp : p < j), 0 < p → 0 < cross2 (u 0 (by omega)) (u p (by omega)) := fun p hp hp0 => by
        by_contra hle; push Not at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hpS : p ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hp0, hlt⟩
          have := Finset.min'_le Sneg p hpS; omega
        · have hup : u p (by omega) ≠ 0 := hne _ (List.getElem_mem (by omega))
          have h0p := hpw_rel (by omega) (by omega : p < t) hp0
          have hpj := hpw_rel (by omega : p < t) hj_lt hp
          have hsp : semi (u p (by omega)) = false := by
            by_contra hst; have hst' : semi (u p (by omega)) = true := Bool.eq_true_of_not_eq_false hst
            simp [angLt, hsu0, hst'] at h0p
            linarith [heq]
          simp [angLt, hsp, hsuj] at hpj
          have hcr_pj : cross2 (u p (by omega)) (u j hj_lt) = c * cross2 (u p (by omega)) (u 0 (by omega)) := by
            rw [huc_j, cross2_smul_right]
          have hcr_p0 : cross2 (u p (by omega)) (u 0 (by omega)) = 0 := by
            rw [cross2_antisymm]; linarith [heq]
          rw [hcr_p0, mul_zero] at hcr_pj
          linarith
      have hu1 : u 1 (by omega) ≠ 0 := hne _ (List.getElem_mem (by omega))
      obtain ⟨c1, hc1_ne, huc_k⟩ := cross2_pos_mul (u 1 (by omega)) (u k hk_lt) hu1 huk
        (by rw [cross2_antisymm]; linarith)
      have hc1_neg : c1 < 0 := by
        have h1' : cross2 (u 0 (by omega)) (u k hk_lt) = c1 * cross2 (u 0 (by omega)) (u 1 (by omega)) := by
          rw [huc_k, cross2_smul_right]
        nlinarith [hk_prop.2]
      have hcard_lt : ({0, 1, j, k} : Finset ℕ).card < (Finset.range t).card := by
        have h1 : ({0, 1, j, k} : Finset ℕ).card ≤ 4 :=
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (Finset.card_insert_le _ _))))
        rw [Finset.card_range]; omega
      obtain ⟨q, hq_ran, hq_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hq_lt : q < t := Finset.mem_range.mp hq_ran
      have hq_ne : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ j ∧ q ≠ k := by simpa using hq_not
      by_cases hqj : q < j
      · have h1q := hpw_rel (show (1 : ℕ) < t by omega) hq_lt (by omega : 1 < q)
        have h01_ang := hpw_rel (show (0 : ℕ) < t by omega) (show (1 : ℕ) < t by omega) (by omega)
        have huq : u q hq_lt ≠ 0 := hne _ (List.getElem_mem hq_lt)
        have h1q_cr := (cross2_of_cycBetween hu0 hu1 huq (Or.inl ⟨h01_ang, h1q⟩) (h0p_pos q hqj (by omega))).2
        have hqk : 0 < cross2 (u q hq_lt) (u k hk_lt) := by
          rw [huc_k, cross2_smul_right, cross2_antisymm (u q hq_lt) (u 1 (by omega))]; nlinarith
        exact ⟨0, q, k, by omega, hq_lt, hk_lt, by omega, by omega, h0p_pos q hqj (by omega), hqk, hk0_cr⟩
      · have hkq : k < q := by omega
        have hjk_q := hpw_rel hj_lt hq_lt (by omega : j < q)
        have hkq_ang := hpw_rel hk_lt hq_lt hkq
        have hsq : semi (u q hq_lt) = false := by
          by_contra hst; have hst' : semi (u q hq_lt) = true := Bool.eq_true_of_not_eq_false hst
          simp [angLt, hsuk, hst'] at hkq_ang
        simp [angLt, hsuj, hsq] at hjk_q
        simp [angLt, hsuk, hsq] at hkq_ang
        have hq1 : 0 < cross2 (u q hq_lt) (u 1 (by omega)) := by
          rw [huc_k, cross2_smul_left] at hkq_ang; nlinarith [cross2_antisymm (u 1 (by omega)) (u q hq_lt)]
        exact ⟨1, j, q, by omega, hj_lt, hq_lt, by omega, by omega, h1j_cr, hjk_q, hq1⟩
    · exact ⟨1, j, k, by omega, hj_lt, hk_lt, by omega, by omega, h1j_cr, hjk_cr, hk1_pos⟩

private theorem ite_pos' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split_ifs; rfl
private theorem ite_neg' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split_ifs; rfl
private theorem dite_pos' {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := by split_ifs; rfl
private theorem dite_neg' {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := by split_ifs; rfl
private theorem nodup_getElem_inj {α : Type*} {l : List α} (h : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j :=
  (h.getElem_inj_iff).mp heq

/-- Strict cyclic interval indicator: `inArc a b k = true` iff `k` lies strictly between
`a` and `b` in cyclic order. -/
def inArc (a b k : ℕ) : Bool :=
  if a < b then decide (a < k ∧ k < b) else decide (k < b ∨ a < k)

/-- Finset of indices `k : Fin t` lying strictly in the cyclic arc from `a` to `b`. -/
def arcSet (t a b : ℕ) : Finset (Fin t) :=
  Finset.univ.filter fun k => inArc a b k.1 = true

/-- Canonical cyclically ordered list of elements in `arcSet t a b`. -/
def arcList (t a b : ℕ) : List (Fin t) :=
  if a < b then (List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b)
  else (List.finRange t).filter (fun k => decide (a < k.1)) ++
    (List.finRange t).filter fun k => decide (k.1 < b)

/-- Adjacent cyclic pairs formed from a list `ks` of `Fin t` elements. -/
def cycPairsOf {t : ℕ} (ks : List (Fin t)) : List (Fin t × Fin t) :=
  List.ofFn fun i : Fin ks.length =>
    (ks[i.1], ks[(i.1 + 1) % ks.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))

/-- Adjacent cyclic pairs formed from sorting `K : Finset (Fin t)` in ascending order. -/
def cycPairs {t : ℕ} (K : Finset (Fin t)) : List (Fin t × Fin t) :=
  cycPairsOf (K.sort (· ≤ ·))

/-- Cyclic gap bound: every adjacent pair `(a, b) ∈ cycPairs K` has `(arcSet t a.1 b.1).card ≤ G`. -/
def ArcGapLe {t : ℕ} (K : Finset (Fin t)) (G : ℕ) : Prop :=
  ∀ p ∈ cycPairs K, (arcSet t p.1.1 p.2.1).card ≤ G

private theorem mem_arcSet_iff {t a b : ℕ} {k : Fin t} :
    k ∈ arcSet t a b ↔ inArc a b k.1 = true := by
  simp [arcSet]

private theorem mem_arcList_iff {t a b : ℕ} {k : Fin t} :
    k ∈ arcList t a b ↔ inArc a b k.1 = true := by
  dsimp only [arcList, inArc]
  split_ifs with h
  · simp [List.mem_filter, List.mem_finRange]
  · simp [List.mem_append, List.mem_filter, List.mem_finRange, or_comm]

private theorem arcList_nodup (t a b : ℕ) : (arcList t a b).Nodup := by
  dsimp only [arcList]
  split_ifs with h
  · exact (List.nodup_finRange t).filter _
  · refine List.nodup_append.mpr ⟨(List.nodup_finRange t).filter _, (List.nodup_finRange t).filter _, ?_⟩
    intro x hx y hy heq; subst heq
    have hx1 : a < x.1 := by simpa [List.mem_filter, List.mem_finRange] using hx
    have hy1 : x.1 < b := by simpa [List.mem_filter, List.mem_finRange] using hy
    omega

private theorem arcList_length_eq {t a b : ℕ} :
    (arcList t a b).length = (arcSet t a b).card := by
  have hnd : (arcList t a b).Nodup := arcList_nodup t a b
  have hset : (arcList t a b).toFinset = arcSet t a b := Finset.ext fun k => by
    rw [List.mem_toFinset, mem_arcList_iff, mem_arcSet_iff]
  rw [← hset, List.toFinset_card_of_nodup hnd]

private theorem inArc_irrefl_left {a b : ℕ} : inArc a b a = false := by
  dsimp only [inArc]; split_ifs
  · simp
  · simp; omega

private theorem inArc_irrefl_right {a b : ℕ} : inArc a b b = false := by
  dsimp only [inArc]; split_ifs
  · simp
  · simp; omega

private theorem sort_strict_lt_pw {t : ℕ} {ks : List (Fin t)}
    (hpw : ks.Pairwise (· ≤ ·)) (hnd : ks.Nodup) {i j : ℕ}
    (hi : i < ks.length) (hj : j < ks.length) (hij : i < j) : ks[i] < ks[j] := by
  have hle : ks[i] ≤ ks[j] := (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
  have hne : ks[i] ≠ ks[j] := fun h => absurd (hnd.getElem_inj_iff.mp h) (Nat.ne_of_lt hij)
  exact lt_of_le_of_ne hle hne

private theorem sort_le_pw {t : ℕ} {ks : List (Fin t)}
    (hpw : ks.Pairwise (· ≤ ·)) (hnd : ks.Nodup) {i j : ℕ}
    (hi : i < ks.length) (hj : j < ks.length) (hij : i ≤ j) : ks[i] ≤ ks[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (sort_strict_lt_pw hpw hnd hi hj hlt).le

private theorem cycPairs_props_aux {t : ℕ} {ks : List (Fin t)} (hks3 : 3 ≤ ks.length)
    (hpw : ks.Pairwise (· ≤ ·)) (hnd : ks.Nodup)
    {a b : Fin t} (hp : (a, b) ∈ cycPairsOf ks) :
    a ∈ ks ∧ b ∈ ks ∧ a ≠ b ∧ ∀ z ∈ ks, inArc a.1 b.1 z.1 = false := by
  dsimp only [cycPairsOf] at hp
  obtain ⟨i, hi_eq⟩ := List.mem_ofFn.mp hp
  let j : Fin ks.length := ⟨(i.1 + 1) % ks.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  have hij : i.1 ≠ j.1 := by
    dsimp only [j]
    by_cases h1 : i.1 + 1 < ks.length
    · rw [Nat.mod_eq_of_lt h1]; omega
    · have hi_last : i.1 + 1 = ks.length := by omega
      rw [hi_last, Nat.mod_self]; omega
  have hab_idx : ks[i.1] ≠ ks[j.1] := fun h => hij (hnd.getElem_inj_iff.mp h)
  have ha_eq : ks[i.1] = a := by simpa [Prod.ext_iff] using (congrArg Prod.fst hi_eq)
  have hb_eq : ks[j.1] = b := by simpa [Prod.ext_iff] using (congrArg Prod.snd hi_eq)
  subst ha_eq; subst hb_eq
  refine ⟨List.getElem_mem i.2, List.getElem_mem j.2, hab_idx, fun z hzK => ?_⟩
  obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp hzK
  subst hzk
  by_cases h1 : i.1 + 1 < ks.length
  · have hj_eq : j.1 = i.1 + 1 := Nat.mod_eq_of_lt h1
    have hlt : ks[i.1].1 < ks[j.1].1 := sort_strict_lt_pw hpw hnd i.2 j.2 (by omega)
    dsimp only [inArc]; rw [ite_pos' hlt, decide_eq_false_iff_not]; rintro ⟨hk1, hk2⟩
    have : ks[k].1 ≤ ks[i.1].1 ∨ ks[j.1].1 ≤ ks[k].1 := by
      rcases le_or_gt k i.1 with hki | hki
      · exact Or.inl (sort_le_pw hpw hnd hk i.2 hki)
      · exact Or.inr (sort_le_pw hpw hnd j.2 hk (by omega))
    omega
  · have hi_last : i.1 + 1 = ks.length := by omega
    have hj0 : j.1 = 0 := by dsimp only [j]; rw [hi_last, Nat.mod_self]
    have hlt : ks[j.1].1 < ks[i.1].1 := sort_strict_lt_pw hpw hnd j.2 i.2 (by rw [hj0]; omega)
    dsimp only [inArc]; rw [ite_neg' (not_lt.mpr hlt.le), decide_eq_false_iff_not]; rintro (hk2 | hk1)
    · have : ks[j.1].1 ≤ ks[k].1 := sort_le_pw hpw hnd j.2 hk (by rw [hj0]; omega)
      omega
    · have : ks[k].1 ≤ ks[i.1].1 := sort_le_pw hpw hnd hk i.2 (by omega)
      omega

private theorem cycPairs_props {t : ℕ} {K : Finset (Fin t)} (hK3 : 3 ≤ K.card)
    {a b : Fin t} (hp : (a, b) ∈ cycPairs K) :
    a ∈ K ∧ b ∈ K ∧ a ≠ b ∧ ∀ z ∈ K, inArc a.1 b.1 z.1 = false := by
  have h := cycPairs_props_aux ((K.length_sort (· ≤ ·)).symm ▸ hK3) (K.pairwise_sort (· ≤ ·)) (K.sort_nodup (· ≤ ·)) hp
  exact ⟨(K.mem_sort (· ≤ ·)).mp h.1, (K.mem_sort (· ≤ ·)).mp h.2.1, h.2.2.1,
    fun z hz => h.2.2.2 z ((K.mem_sort (· ≤ ·)).mpr hz)⟩

private theorem getElem_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ hi) := by
  subst h; rfl

private theorem list_pairwise_mem_filterMap {α β : Type*} (l : List α) (hnd : l.Nodup)
    (f : α → Option β) (S : β → β → Prop)
    (hf : ∀ {a₁ a₂ b₁ b₂}, a₁ ∈ l → a₂ ∈ l → a₁ ≠ a₂ →
      f a₁ = some b₁ → f a₂ = some b₂ → S b₁ b₂) :
    (l.filterMap f).Pairwise S := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have iht := ih ht fun hx hy hne h1 h2 =>
      hf (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) hne h1 h2
    cases hfa : f a with
    | none => simpa [List.filterMap_cons, hfa] using iht
    | some b =>
      rw [List.filterMap_cons, hfa]
      refine List.pairwise_cons.mpr ⟨fun b' hb' => ?_, iht⟩
      obtain ⟨a', ha't, hfa'⟩ := List.mem_filterMap.mp hb'
      exact hf List.mem_cons_self (List.mem_cons_of_mem _ ha't)
        (fun h => ha (h ▸ ha't)) hfa hfa'

private theorem cycPairsOf_nodup {t : ℕ} {ks : List (Fin t)} (hnd : ks.Nodup) :
    (cycPairsOf ks).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  dsimp only [cycPairsOf] at hi hj heq
  have hi' : i < ks.length := by simpa using hi
  have hj' : j < ks.length := by simpa using hj
  rw [List.getElem_ofFn, List.getElem_ofFn] at heq
  exact absurd (hnd.getElem_inj_iff.mp (congrArg Prod.fst heq)) (Nat.ne_of_lt hij)

private theorem cycPairs_nodup {t : ℕ} (K : Finset (Fin t)) : (cycPairs K).Nodup :=
  cycPairsOf_nodup (K.sort_nodup (· ≤ ·))

private theorem inArc_lt_iff {a b k : ℕ} (h : a < b) : inArc a b k = true ↔ a < k ∧ k < b := by
  dsimp only [inArc]; rw [ite_pos' h, decide_eq_true_eq]

private theorem inArc_ge_iff {a b k : ℕ} (h : ¬ a < b) : inArc a b k = true ↔ k < b ∨ a < k := by
  dsimp only [inArc]; rw [ite_neg' h, decide_eq_true_eq]

private theorem pair_inArc_sep_step {t : ℕ} {ks : List (Fin t)}
    (hpw : ks.Pairwise (· ≤ ·)) (hnd : ks.Nodup)
    {j₁ n₁ j₂ n₂ : ℕ} (hj1 : j₁ < ks.length) (hn1 : n₁ < ks.length)
    (hj2 : j₂ < ks.length) (hn2 : n₂ < ks.length) (hjne : j₁ ≠ j₂)
    (hn1_def : (j₁ + 1 < ks.length ∧ n₁ = j₁ + 1) ∨ (j₁ + 1 = ks.length ∧ n₁ = 0))
    (hn2_def : (j₂ + 1 < ks.length ∧ n₂ = j₂ + 1) ∨ (j₂ + 1 = ks.length ∧ n₂ = 0))
    {x₁ x₂ : Fin t}
    (hx1 : inArc ks[j₁].1 ks[n₁].1 x₁.1 = true)
    (hx2 : inArc ks[j₂].1 ks[n₂].1 x₂.1 = true) :
    x₁ ≠ x₂ ∧ inArc x₁.1 x₂.1 ks[n₁].1 = true := by
  have hlt_ks : ∀ {u v : ℕ} (hu : u < ks.length) (hv : v < ks.length), u < v → ks[u].1 < ks[v].1 :=
    fun hu hv huv => sort_strict_lt_pw hpw hnd hu hv huv
  have hle_ks : ∀ {u v : ℕ} (hu : u < ks.length) (hv : v < ks.length), u ≤ v → ks[u].1 ≤ ks[v].1 :=
    fun hu hv huv => sort_le_pw hpw hnd hu hv huv
  rcases hn1_def with ⟨hw1, h1eq⟩ | ⟨hw1, h1eq⟩ <;> rcases hn2_def with ⟨hw2, h2eq⟩ | ⟨hw2, h2eq⟩
  · have h1_lt : ks[j₁].1 < ks[n₁].1 := hlt_ks hj1 hn1 (by omega)
    have h2_lt : ks[j₂].1 < ks[n₂].1 := hlt_ks hj2 hn2 (by omega)
    rw [inArc_lt_iff h1_lt] at hx1; rw [inArc_lt_iff h2_lt] at hx2
    rcases lt_or_gt_of_ne hjne with hj12 | hj21
    · have hle : ks[n₁].1 ≤ ks[j₂].1 := hle_ks hn1 hj2 (by omega)
      refine ⟨fun h => by rw [h] at hx1; omega, (inArc_lt_iff (by omega)).mpr (by omega)⟩
    · have hle : ks[n₂].1 ≤ ks[j₁].1 := hle_ks hn2 hj1 (by omega)
      refine ⟨fun h => by rw [h] at hx1; omega, (inArc_ge_iff (by omega)).mpr (Or.inr hx1.2)⟩
  · have h1_lt : ks[j₁].1 < ks[n₁].1 := hlt_ks hj1 hn1 (by omega)
    have h2_gt : ks[n₂].1 < ks[j₂].1 := hlt_ks hn2 hj2 (by omega)
    have hle_low : ks[n₂].1 ≤ ks[j₁].1 := hle_ks hn2 hj1 (by omega)
    have hle_high : ks[n₁].1 ≤ ks[j₂].1 := hle_ks hn1 hj2 (by omega)
    rw [inArc_lt_iff h1_lt] at hx1; rw [inArc_ge_iff (not_lt.mpr h2_gt.le)] at hx2
    refine ⟨fun h => by rw [h] at hx1; rcases hx2 with hx2a | hx2b <;> omega, ?_⟩
    rcases hx2 with hx2a | hx2b
    · exact (inArc_ge_iff (by omega)).mpr (Or.inr hx1.2)
    · exact (inArc_lt_iff (by omega)).mpr (by omega)
  · have h1_gt : ks[n₁].1 < ks[j₁].1 := hlt_ks hn1 hj1 (by omega)
    have h2_lt : ks[j₂].1 < ks[n₂].1 := hlt_ks hj2 hn2 (by omega)
    have hle_low : ks[n₁].1 ≤ ks[j₂].1 := hle_ks hn1 hj2 (by omega)
    have hle_high : ks[n₂].1 ≤ ks[j₁].1 := hle_ks hn2 hj1 (by omega)
    rw [inArc_ge_iff (not_lt.mpr h1_gt.le)] at hx1; rw [inArc_lt_iff h2_lt] at hx2
    refine ⟨fun h => by rw [← h] at hx2; rcases hx1 with hx1a | hx1b <;> omega, ?_⟩
    rcases hx1 with hx1a | hx1b
    · exact (inArc_lt_iff (by omega)).mpr (by omega)
    · exact (inArc_ge_iff (by omega)).mpr (Or.inl (by omega))
  · omega

private theorem pair_inArc_sep_aux {t : ℕ} {ks : List (Fin t)} (hks3 : 3 ≤ ks.length)
    (hpw : ks.Pairwise (· ≤ ·)) (hnd : ks.Nodup)
    {p₁ p₂ : Fin t × Fin t} (hp1 : p₁ ∈ cycPairsOf ks) (hp2 : p₂ ∈ cycPairsOf ks) (hne : p₁ ≠ p₂)
    {k₁ k₂ : Fin t} (hk1 : inArc p₁.1.1 p₁.2.1 k₁.1 = true)
    (hk2 : inArc p₂.1.1 p₂.2.1 k₂.1 = true) :
    k₁ ≠ k₂ ∧ inArc k₁.1 k₂.1 p₁.2.1 = true ∧ inArc k₂.1 k₁.1 p₂.2.1 = true := by
  have hks_pos : 0 < ks.length := by omega
  dsimp only [cycPairsOf] at hp1 hp2
  obtain ⟨i₁, hi1_eq⟩ := List.mem_ofFn.mp hp1
  obtain ⟨i₂, hi2_eq⟩ := List.mem_ofFn.mp hp2
  have hi_ne : i₁.1 ≠ i₂.1 := fun h => hne (by
    rw [← hi1_eq, ← hi2_eq]; have heq : i₁ = i₂ := Fin.ext h; subst heq; rfl)
  have hdef : ∀ j : Fin ks.length,
      (j.1 + 1 < ks.length ∧ (j.1 + 1) % ks.length = j.1 + 1) ∨
      (j.1 + 1 = ks.length ∧ (j.1 + 1) % ks.length = 0) := fun j => by
    by_cases hw : j.1 + 1 < ks.length
    · exact Or.inl ⟨hw, Nat.mod_eq_of_lt hw⟩
    · have hlast : j.1 + 1 = ks.length := by omega
      exact Or.inr ⟨hlast, by rw [hlast, Nat.mod_self]⟩
  rw [← hi1_eq] at hk1
  rw [← hi2_eq] at hk2
  rw [← hi1_eq, ← hi2_eq]
  obtain ⟨hne12, hs1⟩ := pair_inArc_sep_step hpw hnd i₁.2 (Nat.mod_lt _ hks_pos)
    i₂.2 (Nat.mod_lt _ hks_pos) hi_ne (hdef i₁) (hdef i₂) hk1 hk2
  obtain ⟨_, hs2⟩ := pair_inArc_sep_step hpw hnd i₂.2 (Nat.mod_lt _ hks_pos)
    i₁.2 (Nat.mod_lt _ hks_pos) hi_ne.symm (hdef i₂) (hdef i₁) hk2 hk1
  exact ⟨hne12, hs1, hs2⟩

/-- Cyclic separation lemma: for two distinct adjacent pairs `p₁ ≠ p₂ ∈ cycPairs K` with
`k₁ ∈ arcSet t p₁.1 p₁.2` and `k₂ ∈ arcSet t p₂.1 p₂.2`, we have `k₁ ≠ k₂`,
`p₁.2` lies strictly between `k₁` and `k₂`, and `p₂.2` lies strictly between `k₂` and `k₁`. -/
theorem pair_inArc_sep {t : ℕ} {K : Finset (Fin t)} (hK3 : 3 ≤ K.card)
    {p₁ p₂ : Fin t × Fin t} (hp1 : p₁ ∈ cycPairs K) (hp2 : p₂ ∈ cycPairs K) (hne : p₁ ≠ p₂)
    {k₁ k₂ : Fin t} (hk1 : inArc p₁.1.1 p₁.2.1 k₁.1 = true)
    (hk2 : inArc p₂.1.1 p₂.2.1 k₂.1 = true) :
    k₁ ≠ k₂ ∧ inArc k₁.1 k₂.1 p₁.2.1 = true ∧ inArc k₂.1 k₁.1 p₂.2.1 = true :=
  pair_inArc_sep_aux ((K.length_sort (· ≤ ·)).symm ▸ hK3) (K.pairwise_sort (· ≤ ·)) (K.sort_nodup (· ≤ ·))
    hp1 hp2 hne hk1 hk2

/-- Lifting cyclic arc membership to `cycBetween` for a cyclically sorted list `L`. -/
theorem cycBetween_of_inArc {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℚ} {L : List (Fin m)}
    (hL_pw : L.Pairwise (fun i j => angLt (A i) (A j) = true))
    {a b k : Fin L.length} (hab : a ≠ b) (hin : inArc a.1 b.1 k.1 = true) :
    cycBetween (A L[a.1]) (A L[k.1]) (A L[b.1]) := by
  have hpw := List.pairwise_iff_getElem.mp hL_pw
  dsimp only [inArc] at hin
  by_cases hlt : a.1 < b.1
  · rw [ite_pos' hlt, decide_eq_true_eq] at hin
    exact Or.inl ⟨hpw _ _ a.2 k.2 hin.1, hpw _ _ k.2 b.2 hin.2⟩
  · have hba : b.1 < a.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hab (Fin.ext h.symm))
    rw [ite_neg' hlt, decide_eq_true_eq] at hin
    rcases hin with hkb | hak
    · exact Or.inr (Or.inl ⟨hpw _ _ k.2 b.2 hkb, hpw _ _ b.2 a.2 hba⟩)
    · exact Or.inr (Or.inr ⟨hpw _ _ b.2 a.2 hba, hpw _ _ a.2 k.2 hak⟩)

private theorem inArc_not_of_outside_aux {t : ℕ} {ks : List (Fin t)} (hks3 : 3 ≤ ks.length)
    (hpw : ks.Pairwise (· ≤ ·)) (hnd : ks.Nodup)
    {u v : Fin t} (huv : u ≠ v) (hnoK : ∀ z ∈ ks, inArc u.1 v.1 z.1 = false) :
    ((u ∈ ks ∧ v ∈ ks) → (u, v) ∈ cycPairsOf ks) ∧
    (∀ p ∈ cycPairsOf ks, inArc p.1.1 p.2.1 u.1 = true → v ∈ ks → v = p.2) ∧
    (∀ p ∈ cycPairsOf ks, inArc p.1.1 p.2.1 v.1 = true → u ∈ ks → u = p.1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨huK, hvK⟩
    obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp huK
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hvK
    subst hiu; subst hjv
    let n : Fin ks.length := ⟨(i + 1) % ks.length, Nat.mod_lt _ (by omega)⟩
    have hn_eq : j = n.1 := by
      by_contra hjn
      have hne_kn : ks[n.1] ≠ ks[i] := fun h => by
        have hidx := hnd.getElem_inj_iff.mp h
        dsimp only [n] at hidx
        by_cases h1 : i + 1 < ks.length
        · rw [Nat.mod_eq_of_lt h1] at hidx; omega
        · have : i + 1 = ks.length := by omega
          rw [this, Nat.mod_self] at hidx; omega
      have hknK : ks[n.1] ∈ ks := List.getElem_mem n.2
      have hfalse := hnoK ks[n.1] hknK
      by_cases hlt : i < j
      · have h1 : i + 1 < ks.length := by omega
        have hn1 : n.1 = i + 1 := Nat.mod_eq_of_lt h1
        have hlt_ij : ks[i].1 < ks[j].1 := sort_strict_lt_pw hpw hnd hi hj hlt
        have hlt_in : ks[i].1 < ks[n.1].1 := sort_strict_lt_pw hpw hnd hi n.2 (by omega)
        have hlt_nj : ks[n.1].1 < ks[j].1 := sort_strict_lt_pw hpw hnd n.2 hj (by omega)
        dsimp only [inArc] at hfalse; rw [ite_pos' hlt_ij, decide_eq_false_iff_not] at hfalse
        exact hfalse ⟨hlt_in, hlt_nj⟩
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (fun h => huv (by simp [h]))
        have hlt_ji : ks[j].1 < ks[i].1 := sort_strict_lt_pw hpw hnd hj hi hgt
        dsimp only [inArc] at hfalse; rw [ite_neg' (not_lt.mpr hlt_ji.le), decide_eq_false_iff_not] at hfalse
        by_cases h1 : i + 1 < ks.length
        · have hn1 : n.1 = i + 1 := Nat.mod_eq_of_lt h1
          have hlt_in : ks[i].1 < ks[n.1].1 := sort_strict_lt_pw hpw hnd hi n.2 (by omega)
          exact hfalse (Or.inr hlt_in)
        · have hi_last : i + 1 = ks.length := by omega
          have hn0 : n.1 = 0 := by dsimp only [n]; rw [hi_last, Nat.mod_self]
          have hlt_nj : ks[n.1].1 < ks[j].1 := sort_strict_lt_pw hpw hnd n.2 hj (by rw [hn0]; omega)
          exact hfalse (Or.inl hlt_nj)
    have hkj : (⟨j, hj⟩ : Fin ks.length) = ⟨(i + 1) % ks.length, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext hn_eq
    have hks_j : ks[j] = ks[(i + 1) % ks.length]'(Nat.mod_lt _ (by omega)) :=
      congrArg (fun k : Fin ks.length => ks[k.1]) hkj
    rw [show (ks[i], ks[j]) = (ks[i], ks[(i + 1) % ks.length]'(Nat.mod_lt _ (by omega))) from
      Prod.ext rfl hks_j]
    dsimp only [cycPairsOf]
    exact List.mem_ofFn.mpr ⟨⟨i, hi⟩, rfl⟩
  · intro p hp hu_arc hvK
    by_contra hvb
    have hprops := cycPairs_props_aux hks3 hpw hnd hp
    have hno_p := hprops.2.2.2 v hvK
    have hab := hprops.2.2.1
    have hbK := hprops.2.1
    have hfalse := hnoK p.2 hbK
    dsimp only [inArc] at hu_arc hno_p hfalse
    by_cases hlt : p.1.1 < p.2.1
    · rw [ite_pos' hlt, decide_eq_true_eq] at hu_arc
      rw [ite_pos' hlt, decide_eq_false_iff_not] at hno_p
      have hv_not : v.1 ≤ p.1.1 ∨ p.2.1 < v.1 := by
        have hvb' : v.1 ≠ p.2.1 := fun h => hvb (Fin.ext h); omega
      rcases hv_not with hva | hbv
      · rw [ite_neg' (by omega), decide_eq_false_iff_not] at hfalse; exact hfalse (Or.inr hu_arc.2)
      · rw [ite_pos' (by omega), decide_eq_false_iff_not] at hfalse; exact hfalse ⟨hu_arc.2, hbv⟩
    · have hba : p.2.1 < p.1.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hab (Fin.ext h.symm))
      rw [ite_neg' hlt, decide_eq_true_eq] at hu_arc
      rw [ite_neg' hlt, decide_eq_false_iff_not] at hno_p
      have hbv : p.2.1 < v.1 ∧ v.1 ≤ p.1.1 := by
        have hvb' : v.1 ≠ p.2.1 := fun h => hvb (Fin.ext h); omega
      rcases hu_arc with hub | hau
      · rw [ite_pos' (by omega), decide_eq_false_iff_not] at hfalse; exact hfalse ⟨hub, hbv.1⟩
      · rw [ite_neg' (by omega), decide_eq_false_iff_not] at hfalse; exact hfalse (Or.inl hbv.1)
  · intro p hp hv_arc huK
    by_contra hua
    have hprops := cycPairs_props_aux hks3 hpw hnd hp
    have hno_p := hprops.2.2.2 u huK
    have hab := hprops.2.2.1
    have haK := hprops.1
    have hfalse := hnoK p.1 haK
    dsimp only [inArc] at hv_arc hno_p hfalse
    by_cases hlt : p.1.1 < p.2.1
    · rw [ite_pos' hlt, decide_eq_true_eq] at hv_arc
      rw [ite_pos' hlt, decide_eq_false_iff_not] at hno_p
      have hu_not : u.1 < p.1.1 ∨ p.2.1 ≤ u.1 := by
        have hua' : u.1 ≠ p.1.1 := fun h => hua (Fin.ext h); omega
      rcases hu_not with hua_lt | hbu
      · rw [ite_pos' (by omega), decide_eq_false_iff_not] at hfalse; exact hfalse ⟨hua_lt, hv_arc.1⟩
      · rw [ite_neg' (by omega), decide_eq_false_iff_not] at hfalse; exact hfalse (Or.inl hv_arc.1)
    · have hba : p.2.1 < p.1.1 := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hab (Fin.ext h.symm))
      rw [ite_neg' hlt, decide_eq_true_eq] at hv_arc
      rw [ite_neg' hlt, decide_eq_false_iff_not] at hno_p
      have hua_bnd : p.2.1 ≤ u.1 ∧ u.1 < p.1.1 := by
        have hua' : u.1 ≠ p.1.1 := fun h => hua (Fin.ext h); omega
      rcases hv_arc with hvb | hav
      · rw [ite_neg' (by omega), decide_eq_false_iff_not] at hfalse; exact hfalse (Or.inr hua_bnd.2)
      · rw [ite_pos' (by omega), decide_eq_false_iff_not] at hfalse; exact hfalse ⟨hua_bnd.2, hav⟩

private theorem inArc_not_of_outside {t : ℕ} {K : Finset (Fin t)} (hK3 : 3 ≤ K.card)
    {u v : Fin t} (huv : u ≠ v) (hnoK : ∀ z ∈ K, inArc u.1 v.1 z.1 = false) :
    ((u ∈ K ∧ v ∈ K) → (u, v) ∈ cycPairs K) ∧
    (∀ p ∈ cycPairs K, inArc p.1.1 p.2.1 u.1 = true → v ∈ K → v = p.2) ∧
    (∀ p ∈ cycPairs K, inArc p.1.1 p.2.1 v.1 = true → u ∈ K → u = p.1) := by
  have h := inArc_not_of_outside_aux ((K.length_sort (· ≤ ·)).symm ▸ hK3)
    (K.pairwise_sort (· ≤ ·)) (K.sort_nodup (· ≤ ·)) huv (fun z hz => hnoK z ((K.mem_sort (· ≤ ·)).mp hz))
  refine ⟨fun ⟨hu, hv⟩ => h.1 ⟨(K.mem_sort (· ≤ ·)).mpr hu, (K.mem_sort (· ≤ ·)).mpr hv⟩,
    fun p hp hu hv => h.2.1 p hp hu ((K.mem_sort (· ≤ ·)).mpr hv),
    fun p hp hv hu => h.2.2 p hp hv ((K.mem_sort (· ≤ ·)).mpr hu)⟩

private theorem filter_mid_idx_mono {t a b : ℕ} {L : List (Fin t)}
    (hL : L = (List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    inArc a L[j].1 L[i].1 = true ∧ inArc L[i].1 b L[j].1 = true := by
  subst hL
  have hsorted : ((List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange t).filter _
  have h_ij : ((List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b))[i] <
      ((List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b))[j] :=
    (List.pairwise_iff_getElem.mp hsorted) i j hi hj hij
  have ha_i : a < ((List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b))[i].1 ∧
      ((List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b))[i].1 < b :=
    decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hi)).2
  have ha_j : a < ((List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b))[j].1 ∧
      ((List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b))[j].1 < b :=
    decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hj)).2
  have hval_ij : ((List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b))[i].1 <
      ((List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b))[j].1 := h_ij
  exact ⟨(inArc_lt_iff ha_j.1).mpr ⟨ha_i.1, hval_ij⟩,
    (inArc_lt_iff (by omega)).mpr ⟨hval_ij, ha_j.2⟩⟩

private theorem filter_wrap_idx_mono {t a b : ℕ} (hba : b < a) {L Lhi Llo : List (Fin t)}
    (hLhi : Lhi = (List.finRange t).filter fun k => decide (a < k.1))
    (hLlo : Llo = (List.finRange t).filter fun k => decide (k.1 < b))
    (hL : L = Lhi ++ Llo)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i < j) :
    inArc a L[j].1 L[i].1 = true ∧ inArc L[i].1 b L[j].1 = true := by
  subst hL
  have hpw_hi : Lhi.Pairwise (· < ·) := by subst hLhi; exact (List.pairwise_lt_finRange t).filter _
  have hpw_lo : Llo.Pairwise (· < ·) := by subst hLlo; exact (List.pairwise_lt_finRange t).filter _
  have mem_hi : ∀ k (hk : k < Lhi.length), a < Lhi[k].1 := fun k hk => by
    have hforall : ∀ x ∈ Lhi, a < x.1 := fun x hx => by
      rw [hLhi] at hx; exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    exact hforall _ (List.getElem_mem hk)
  have mem_lo : ∀ k (hk : k < Llo.length), Llo[k].1 < b := fun k hk => by
    have hforall : ∀ x ∈ Llo, x.1 < b := fun x hx => by
      rw [hLlo] at hx; exact decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    exact hforall _ (List.getElem_mem hk)
  by_cases hi_h : i < Lhi.length <;> by_cases hj_h : j < Lhi.length
  · have hai : a < (Lhi ++ Llo)[i].1 := by rw [List.getElem_append_left hi_h]; exact mem_hi i hi_h
    have haj : a < (Lhi ++ Llo)[j].1 := by rw [List.getElem_append_left hj_h]; exact mem_hi j hj_h
    have hval_ij : (Lhi ++ Llo)[i].1 < (Lhi ++ Llo)[j].1 := by
      rw [List.getElem_append_left hi_h, List.getElem_append_left hj_h]
      exact (List.pairwise_iff_getElem.mp hpw_hi) i j hi_h hj_h hij
    exact ⟨(inArc_lt_iff haj).mpr ⟨hai, hval_ij⟩,
      (inArc_ge_iff (by omega)).mpr (Or.inr hval_ij)⟩
  · have hj_l : j - Lhi.length < Llo.length := by rw [List.length_append] at hj; omega
    have hai : a < (Lhi ++ Llo)[i].1 := by rw [List.getElem_append_left hi_h]; exact mem_hi i hi_h
    have hjb : (Lhi ++ Llo)[j].1 < b := by
      rw [List.getElem_append_right (not_lt.mp hj_h)]; exact mem_lo (j - Lhi.length) hj_l
    exact ⟨(inArc_ge_iff (by omega)).mpr (Or.inr hai),
      (inArc_ge_iff (by omega)).mpr (Or.inl hjb)⟩
  · omega
  · have hi_l : i - Lhi.length < Llo.length := by rw [List.length_append] at hi; omega
    have hj_l : j - Lhi.length < Llo.length := by rw [List.length_append] at hj; omega
    have hjb : (Lhi ++ Llo)[j].1 < b := by
      rw [List.getElem_append_right (not_lt.mp hj_h)]; exact mem_lo (j - Lhi.length) hj_l
    have hval_ij : (Lhi ++ Llo)[i].1 < (Lhi ++ Llo)[j].1 := by
      rw [List.getElem_append_right (not_lt.mp hi_h), List.getElem_append_right (not_lt.mp hj_h)]
      exact (List.pairwise_iff_getElem.mp hpw_lo) _ _ hi_l hj_l (by omega)
    exact ⟨(inArc_ge_iff (by omega)).mpr (Or.inl hval_ij),
      (inArc_lt_iff (by omega)).mpr ⟨hval_ij, hjb⟩⟩

private theorem arcList_idx_mono {t a b : ℕ} (hab : a ≠ b) {i j : ℕ}
    (hi : i < (arcList t a b).length) (hj : j < (arcList t a b).length) (hij : i < j) :
    inArc a b (arcList t a b)[i].1 = true ∧
    inArc a (arcList t a b)[j].1 (arcList t a b)[i].1 = true ∧
    inArc (arcList t a b)[i].1 b (arcList t a b)[j].1 = true := by
  have hin_i : inArc a b (arcList t a b)[i].1 = true := mem_arcList_iff.mp (List.getElem_mem hi)
  refine ⟨hin_i, ?_⟩
  by_cases hlt : a < b
  · have hal : arcList t a b = (List.finRange t).filter fun k => decide (a < k.1 ∧ k.1 < b) := by
      dsimp only [arcList]; exact ite_pos' hlt
    exact filter_mid_idx_mono hal hi hj hij
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
    have hal : arcList t a b =
        ((List.finRange t).filter fun k => decide (a < k.1)) ++
        ((List.finRange t).filter fun k => decide (k.1 < b)) := by
      dsimp only [arcList]; exact ite_neg' hlt
    exact filter_wrap_idx_mono hba rfl rfl hal hi hj hij

private theorem arcList_subarc_subset {t a b : ℕ} (hab : a ≠ b) {k : Fin t}
    (hk : inArc a b k.1 = true) :
    ∀ x : Fin t, inArc a b x.1 = true →
      (inArc a k.1 x.1 = true ↔ inArc k.1 b x.1 = false ∧ x ≠ k) := by
  intro x hx
  dsimp only [inArc] at hk hx ⊢
  by_cases hlt : a < b
  · rw [ite_pos' hlt, decide_eq_true_eq] at hk hx
    rw [ite_pos' hk.1, ite_pos' hk.2, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨_, hxk⟩; exact ⟨fun h => by omega, fun h => by subst h; omega⟩
    · rintro ⟨hn, hne⟩; have hne' : x.1 ≠ k.1 := fun h => hne (Fin.ext h); omega
  · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
    rw [ite_neg' hlt, decide_eq_true_eq] at hk hx
    rcases hk with hkb | hak
    · rw [ite_neg' (by omega), ite_pos' hkb, decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · intro hx1; rcases hx1 with hxk | hax <;> exact ⟨fun h => by omega, fun h => by subst h; omega⟩
      · rintro ⟨hn, hne⟩; have hne' : x.1 ≠ k.1 := fun h => hne (Fin.ext h)
        rcases hx with hxb | hax
        · left; omega
        · right; exact hax
    · rw [ite_pos' hak, ite_neg' (by omega), decide_eq_true_eq, decide_eq_false_iff_not]
      constructor
      · rintro ⟨hax, hxk⟩; exact ⟨fun h => by rcases h with hxb | hkx <;> omega, fun h => by subst h; omega⟩
      · rintro ⟨hn, hne⟩; have hne' : x.1 ≠ k.1 := fun h => hne (Fin.ext h)
        rcases hx with hxb | hax
        · exfalso; exact hn (Or.inl hxb)
        · exact ⟨hax, by omega⟩

private theorem arcSet_split_card {t : ℕ} {a b : Fin t} (hab : a ≠ b)
    (hne : (arcSet t a.1 b.1).Nonempty) :
    let al := arcList t a.1 b.1
    let idx := al.length / 2
    let mid := al[idx]'(Nat.div_lt_self (arcList_length_eq ▸ hne.card_pos) (by decide))
    (arcSet t a.1 mid.1).card ≤ (arcSet t a.1 b.1).card / 2 ∧
    (arcSet t mid.1 b.1).card ≤ (arcSet t a.1 b.1).card / 2 := by
  intro al idx mid
  have hlen : al.length = (arcSet t a.1 b.1).card := arcList_length_eq
  have hal_pos : 0 < al.length := hlen.symm ▸ hne.card_pos
  have hidx_lt : idx < al.length := Nat.div_lt_self hal_pos (by decide)
  have hmem_mid : inArc a.1 b.1 mid.1 = true := mem_arcList_iff.mp (List.getElem_mem hidx_lt)
  have hsub_left : arcSet t a.1 mid.1 ⊆
      Finset.image (fun j : Fin idx => al[j.1]'(lt_trans j.2 hidx_lt)) Finset.univ := by
    intro x hx; rw [mem_arcSet_iff] at hx
    have hx_in : inArc a.1 b.1 x.1 = true := by
      dsimp only [inArc] at hmem_mid hx ⊢
      by_cases hab' : a.1 < b.1
      · rw [ite_pos' hab', decide_eq_true_eq] at hmem_mid; rw [ite_pos' hab', decide_eq_true_eq]
        rw [ite_pos' hmem_mid.1, decide_eq_true_eq] at hx; omega
      · have hba' : b.1 < a.1 := lt_of_le_of_ne (not_lt.mp hab') (Fin.val_ne_of_ne hab).symm
        rw [ite_neg' hab', decide_eq_true_eq] at hmem_mid; rw [ite_neg' hab', decide_eq_true_eq]
        rcases hmem_mid with hmb | ham
        · rw [ite_neg' (by omega), decide_eq_true_eq] at hx
          rcases hx with hxm | hax <;> [left; right] <;> omega
        · rw [ite_pos' ham, decide_eq_true_eq] at hx; right; exact hx.1
    have hx_al : x ∈ al := mem_arcList_iff.mpr hx_in
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx_al
    have hj_lt : j < idx := by
      by_contra hge; rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · rw [inArc_irrefl_right] at hx; exact Bool.false_ne_true hx
      · have hspec := (arcList_idx_mono (Fin.val_ne_of_ne hab) hidx_lt hj hgt).2.2
        have hfalse := ((arcList_subarc_subset (Fin.val_ne_of_ne hab) hmem_mid _ hx_in).mp hx).1
        exact Bool.noConfusion (hspec.symm.trans hfalse)
    exact Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, rfl⟩
  have hsub_right : arcSet t mid.1 b.1 ⊆
      Finset.image (fun j : Fin (al.length - 1 - idx) => al[idx + 1 + j.1]'(by omega)) Finset.univ := by
    intro x hx; rw [mem_arcSet_iff] at hx
    have hx_in : inArc a.1 b.1 x.1 = true := by
      dsimp only [inArc] at hmem_mid hx ⊢
      by_cases hab' : a.1 < b.1
      · rw [ite_pos' hab', decide_eq_true_eq] at hmem_mid; rw [ite_pos' hab', decide_eq_true_eq]
        rw [ite_pos' hmem_mid.2, decide_eq_true_eq] at hx; omega
      · have hba' : b.1 < a.1 := lt_of_le_of_ne (not_lt.mp hab') (Fin.val_ne_of_ne hab).symm
        rw [ite_neg' hab', decide_eq_true_eq] at hmem_mid; rw [ite_neg' hab', decide_eq_true_eq]
        rcases hmem_mid with hmb | ham
        · rw [ite_pos' hmb, decide_eq_true_eq] at hx; left; omega
        · rw [ite_neg' (by omega), decide_eq_true_eq] at hx
          rcases hx with hxb | hmx <;> [left; right] <;> omega
    have hx_al : x ∈ al := mem_arcList_iff.mpr hx_in
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx_al
    have hj_gt : idx < j := by
      by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt_j
      · rw [inArc_irrefl_left] at hx; exact Bool.false_ne_true hx
      · have hspec := (arcList_idx_mono (Fin.val_ne_of_ne hab) hj hidx_lt hlt_j).2.1
        have hfalse := ((arcList_subarc_subset (Fin.val_ne_of_ne hab) hmem_mid _ hx_in).mp hspec).1
        exact Bool.noConfusion (hx.symm.trans hfalse)
    exact Finset.mem_image.mpr ⟨⟨j - (idx + 1), by omega⟩, Finset.mem_univ _,
      congrArg (fun p : Fin al.length => al[p.1])
        (Fin.ext (show idx + 1 + (j - (idx + 1)) = j by omega) :
          (⟨idx + 1 + (j - (idx + 1)), by omega⟩ : Fin al.length) = ⟨j, hj⟩)⟩
  refine ⟨?_, ?_⟩
  · have hle := le_trans (Finset.card_le_card hsub_left) Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle
    dsimp only [idx] at hle
    rw [hlen] at hle
    exact hle
  · have := le_trans (Finset.card_le_card hsub_right) Finset.card_image_le
    have hcard : (Finset.univ : Finset (Fin (al.length - 1 - idx))).card = al.length - 1 - idx := Fintype.card_fin _
    rw [hcard] at this
    have : al.length - 1 - idx ≤ al.length / 2 := by dsimp only [idx]; omega
    omega

private theorem k_eq_univ_aux {t : ℕ} {ks : List (Fin t)} (hks3 : 3 ≤ ks.length)
    (hpw : ks.Pairwise (· ≤ ·)) (hnd : ks.Nodup) (h0 : ∀ p ∈ cycPairsOf ks, (arcSet t p.1.1 p.2.1).card ≤ 0) :
    ∀ x : Fin t, x ∈ ks := by
  intro x; by_contra hxK
  have h0_mem : ks[0] ∈ ks := List.getElem_mem (by omega)
  have hlast_mem : ks[ks.length - 1] ∈ ks := List.getElem_mem (by omega)
  have hpair_wrap : (ks[ks.length - 1], ks[0]) ∈ cycPairsOf ks := by
    dsimp only [cycPairsOf]; refine List.mem_ofFn.mpr ⟨⟨ks.length - 1, by omega⟩, ?_⟩
    have hm : (ks.length - 1 + 1) % ks.length = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp [hm]
  have hemp_wrap : arcSet t ks[ks.length - 1].1 ks[0].1 = ∅ := by
    have hc : (arcSet t ks[ks.length - 1].1 ks[0].1).card ≤ 0 := h0 _ hpair_wrap
    exact Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
  have hlt_wrap : ks[0].1 < ks[ks.length - 1].1 := sort_strict_lt_pw hpw hnd (by omega) (by omega) (by omega)
  have hx_ge0 : ks[0] < x := by
    by_contra hle
    have hx_lt : x.1 < ks[0].1 := lt_of_le_of_ne (not_lt.mp hle) (fun h => hxK (by rw [Fin.ext h]; exact h0_mem))
    have hx_in : x ∈ arcSet t ks[ks.length - 1].1 ks[0].1 := by
      rw [mem_arcSet_iff]; dsimp only [inArc]; rw [ite_neg' (not_lt.mpr hlt_wrap.le), decide_eq_true_eq]
      exact Or.inl hx_lt
    rw [hemp_wrap] at hx_in; exact Finset.notMem_empty _ hx_in
  have hx_lt_last : x < ks[ks.length - 1] := by
    by_contra hle
    have hlast_lt : ks[ks.length - 1].1 < x.1 :=
      lt_of_le_of_ne (not_lt.mp hle) (fun h => hxK (by rw [← Fin.ext h]; exact hlast_mem))
    have hx_in : x ∈ arcSet t ks[ks.length - 1].1 ks[0].1 := by
      rw [mem_arcSet_iff]; dsimp only [inArc]; rw [ite_neg' (not_lt.mpr hlt_wrap.le), decide_eq_true_eq]
      exact Or.inr hlast_lt
    rw [hemp_wrap] at hx_in; exact Finset.notMem_empty _ hx_in
  let S : Finset ℕ := (Finset.range ks.length).filter fun i => ∃ hi : i < ks.length, ks[i] < x
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hx_ge0⟩
  let im := S.max' ⟨0, h0S⟩
  have him_mem := Finset.max'_mem S ⟨0, h0S⟩
  have him_lt : im < ks.length := Finset.mem_range.mp (Finset.mem_filter.mp him_mem).1
  obtain ⟨_, him_x⟩ := (Finset.mem_filter.mp him_mem).2
  have him_nlast : im < ks.length - 1 := by
    by_contra hge
    have heq : im = ks.length - 1 := by omega
    have hkill : ∀ (k : ℕ) (hk : k < ks.length), k = ks.length - 1 → ks[k] < x → False :=
      fun k hk hke hkx => by subst hke; exact absurd hx_lt_last (not_lt.mpr hkx.le)
    exact hkill im him_lt heq him_x
  have him1_notS : im + 1 ∉ S := fun hm => by
    have := Finset.le_max' S (im + 1) hm; omega
  have hx_lt_im1 : x < ks[im + 1] := by
    by_contra hle
    have hmem : ks[im + 1] ∈ ks := List.getElem_mem (by omega)
    have hlt' : ks[im + 1] < x := lt_of_le_of_ne (not_lt.mp hle) (fun h => hxK (by rw [← h]; exact hmem))
    exact him1_notS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hlt'⟩)
  have hpair_im : (ks[im], ks[im + 1]) ∈ cycPairsOf ks := by
    dsimp only [cycPairsOf]; refine List.mem_ofFn.mpr ⟨⟨im, him_lt⟩, ?_⟩
    simp [Nat.mod_eq_of_lt (show im + 1 < ks.length by omega)]
  have hlt_adj : ks[im].1 < ks[im + 1].1 := sort_strict_lt_pw hpw hnd him_lt (by omega) (by omega)
  have hx_in : x ∈ arcSet t ks[im].1 ks[im + 1].1 := by
    rw [mem_arcSet_iff]; dsimp only [inArc]; rw [ite_pos' hlt_adj, decide_eq_true_eq]; exact ⟨him_x, hx_lt_im1⟩
  have hc : (arcSet t ks[im].1 ks[im + 1].1).card ≤ 0 := h0 _ hpair_im
  have hemp := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
  rw [hemp] at hx_in; exact Finset.notMem_empty _ hx_in

private theorem k_eq_univ_of_arcGapLe_zero {t : ℕ} {K : Finset (Fin t)}
    (hK3 : 3 ≤ K.card) (h0 : ArcGapLe K 0) : K = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun x => (K.mem_sort (· ≤ ·)).mp
    (k_eq_univ_aux ((K.length_sort (· ≤ ·)).symm ▸ hK3) (K.pairwise_sort (· ≤ ·)) (K.sort_nodup (· ≤ ·)) h0 x)

private theorem iterate_div_two_eq_zero_of_lt_pow : ∀ k n : ℕ, n < 2 ^ k → (fun x => x / 2)^[k] n = 0
  | 0, _, hn => by simp at hn; exact hn
  | k + 1, n, hn => by
    rw [Function.iterate_succ_apply]
    exact iterate_div_two_eq_zero_of_lt_pow k (n / 2) (by rw [pow_succ'] at hn; omega)

private def subMat {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (sel : List (Fin m)) :
    Matrix (Fin sel.length) (Fin d) ℚ :=
  Matrix.of fun r => A sel[r.1]

private def subVec {m : ℕ} (b : Fin m → ℚ) (sel : List (Fin m)) : Fin sel.length → ℚ :=
  fun r => b sel[r.1]

private theorem rock_init_simplex_rows {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (o : Fin d → ℚ) (M₁ : ℚ) (μ0 : ℚ)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i) (hμ0_pos : 0 < μ0)
    (sel : List (Fin m)) (hsel_len : sel.length = d + 1)
    (hbnd_sel : IsBoundedPoly (polyhedron (subMat A sel) (subVec b sel)))
    (hM1_sel : ∀ x ∈ polyhedron (subMat A sel) (subVec b sel), sqDist x o ≤ M₁) :
    let a_sel : Fin sel.length → ℚ := fun r => b sel[r.1] - A sel[r.1] ⬝ᵥ o
    let Q := rockPolyhedron (subMat A sel) a_sel (subVec b sel)
    IsBoundedPoly Q ∧ IsSimpleHSystem (rockMatrix (subMat A sel) a_sel) (rockRhs (subVec b sel)) ∧
    Fin.snoc o 1 ∈ Q.extremePoints ℚ ∧
    (∀ v ∈ Q.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
    (∀ v ∈ Q.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall μ0 (Fin.snoc o 1)) ∧
    (∀ v ∈ Q.extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q v (Fin.snoc o 1) p ∧ p.length - 1 ≤ 0) ∧
    (∀ x ∈ polyhedron (subMat A sel) (subVec b sel), sqDist x o ≤ M₁) ∧
    (∀ r : Fin sel.length, 0 < a_sel r ∧ a_sel r ≤ b sel[r.1] - A sel[r.1] ⬝ᵥ o) := by
  intro a_sel Q
  let e : Fin (d + 1) ≃ Fin sel.length := finCongr hsel_len.symm
  let A0 := Matrix.of fun r : Fin (d + 1) => subMat A sel (e r)
  let b0 : Fin (d + 1) → ℚ := fun r => subVec b sel (e r)
  let a0 : Fin (d + 1) → ℚ := fun r => a_sel (e r)
  have hbnd0 : IsBoundedPoly (polyhedron A0 b0) := by
    rcases hbnd_sel with ⟨R, hR⟩
    exact ⟨R, fun x hx => hR x fun r => by
      have hxm := hx (e.symm r)
      change subMat A sel (e (e.symm r)) ⬝ᵥ x ≤ subVec b sel (e (e.symm r)) at hxm
      rwa [e.apply_symm_apply] at hxm⟩
  have ho0 : ∀ r : Fin (d + 1), A0 r ⬝ᵥ o < b0 r := fun r => ho_strict _
  obtain ⟨hbnd_q, hsimp_q, htop_q, hv_dich, hwalk_q⟩ := simplex_base_rock hd A0 b0 o ho0 hbnd0
  have hQ_rw : Q = rockPolyhedron A0 a0 b0 := (rockPolyhedron_reindex e (subMat A sel) a_sel (subVec b sel)).symm
  refine ⟨hQ_rw ▸ hbnd_q,
    isSimpleHSystem_rock_reindex e (subMat A sel) a_sel (subVec b sel) hsimp_q,
    hQ_rw ▸ htop_q,
    fun v hv hne => by rw [hv_dich v (hQ_rw ▸ hv) hne]; exact one_pos,
    fun v hv hzn => by
      have : v = Fin.snoc o 1 := by by_contra hne; exact hzn (hv_dich v (hQ_rw ▸ hv) hne)
      rw [this]; exact mem_sqBall_self hμ0_pos _,
    fun v hv hzn => let ⟨p, hp, hlen⟩ := hwalk_q v (hQ_rw ▸ hv) hzn; ⟨p, hQ_rw.symm ▸ hp, hlen⟩,
    hM1_sel, fun r => ⟨sub_pos.mpr (ho_strict sel[r.1]), le_rfl⟩⟩

private theorem rock_append_single_index {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (hnd : IsNonDegenerateSystem A b)
    (o : Fin d → ℚ) (M₁ δ_gap : ℚ) (μ_at : ℕ → ℚ) (s Lwalk : ℕ)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (hδ_pos : 0 < δ_gap)
    (hδ_gap : ∀ {k : ℕ} (f : Fin k ↪ Fin m) (u : Fin d → ℚ),
      u ∈ (polyhedron (Matrix.of fun r => A (f r)) (fun r => b (f r))).extremePoints ℚ →
      ∀ i : Fin m, (∀ r, f r ≠ i) → b i < A i ⬝ᵥ u → b i + δ_gap ≤ A i ⬝ᵥ u)
    (hμ_s_pos : 0 < μ_at s) (hμ_s1_pos : 0 < μ_at (s + 1))
    (hμ_4d : 4 * (d : ℚ) * μ_at s ≤ 1 / (4 * (d : ℚ)))
    (hμ_2d : ∀ i : Fin m,
      4 * (d : ℚ) * μ_at s < 2 * (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
    (hC_sched : ∀ i : Fin m,
      (7 * (1 + M₁) ^ 2 * sqNorm (A i) / δ_gap ^ 2 + 1) * (4 * (d : ℚ) * μ_at s) ^ 2 ≤ μ_at (s + 1) ^ 2)
    (sel : List (Fin m)) (hsel_nd : sel.Nodup) (a_sel : Fin sel.length → ℚ)
    (hbnd_sel : IsBoundedPoly (rockPolyhedron (subMat A sel) a_sel (subVec b sel)))
    (hsimp_sel : IsSimpleHSystem (rockMatrix (subMat A sel) a_sel) (rockRhs (subVec b sel)))
    (htop_sel : Fin.snoc o 1 ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ)
    (hz_sel : ∀ v ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ,
      v ≠ Fin.snoc o 1 → v (Fin.last d) < 1)
    (hconc_sel : ∀ v ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ,
      v (Fin.last d) ≠ 0 → v ∈ sqBall (μ_at s) (Fin.snoc o 1))
    (hwalk_sel : ∀ v ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ,
      v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ),
        IsZIncreasingWalk (rockPolyhedron (subMat A sel) a_sel (subVec b sel)) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ Lwalk)
    (hM1_sel : ∀ x ∈ polyhedron (subMat A sel) (subVec b sel), sqDist x o ≤ M₁)
    (ha_bnd_sel : ∀ r : Fin sel.length, 0 < a_sel r ∧ a_sel r ≤ b sel[r.1] - A sel[r.1] ⬝ᵥ o)
    (i_new : Fin m) (hi_new : i_new ∉ sel) :
    let sel' := sel ++ [i_new]
    ∃ a_sel' : Fin sel'.length → ℚ,
      let Q' := rockPolyhedron (subMat A sel') a_sel' (subVec b sel')
      IsBoundedPoly Q' ∧
      IsSimpleHSystem (rockMatrix (subMat A sel') a_sel') (rockRhs (subVec b sel')) ∧
      Fin.snoc o 1 ∈ Q'.extremePoints ℚ ∧
      (∀ v ∈ Q'.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
      (∀ v ∈ Q'.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall (μ_at (s + 1)) (Fin.snoc o 1)) ∧
      (∀ v ∈ Q'.extremePoints ℚ, v (Fin.last d) ≠ 0 →
        ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q' v (Fin.snoc o 1) p ∧ p.length - 1 ≤ Lwalk + 1) ∧
      (∀ x ∈ polyhedron (subMat A sel') (subVec b sel'), sqDist x o ≤ M₁) ∧
      (∀ r : Fin sel'.length, 0 < a_sel' r ∧ a_sel' r ≤ b sel'[r.1] - A sel'[r.1] ⬝ᵥ o) := by
  intro sel'
  have hlen' : sel'.length = sel.length + 1 := by simp [sel']
  let eCast : Fin (sel.length + 1) ≃ Fin sel'.length := finCongr hlen'.symm
  let μ_step := 4 * (d : ℚ) * μ_at s
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hμ_step_pos : 0 < μ_step := mul_pos (by positivity) hμ_s_pos
  have hnd' : IsNonDegenerateSystem (subMat A sel') (subVec b sel') := by
    refine isNonDegenerateSystem_comp hnd fun u v huv => Fin.ext ?_
    have hnd_list : sel'.Nodup := List.nodup_append.mpr ⟨hsel_nd, List.nodup_singleton _, fun x hx y hy heq => by
      subst heq; exact hi_new ((List.mem_singleton.mp hy) ▸ hx)⟩
    exact (hnd_list.getElem_inj_iff).mp huv
  let A_snoc := Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) (subMat A sel) (A i_new))
  let b_snoc := Fin.snoc (α := fun _ => ℚ) (subVec b sel) (b i_new)
  have hA_snoc : (Matrix.of fun r : Fin (sel.length + 1) => subMat A sel' (eCast r)) = A_snoc := by
    ext r c; refine Fin.lastCases ?_ ?_ r
    · have hget : sel'[(eCast (Fin.last sel.length)).1] = i_new :=
        (congrArg (fun p : Fin sel'.length => sel'[p.1]) (Fin.ext rfl :
          eCast (Fin.last sel.length) = ⟨sel.length, by dsimp only [sel']; rw [List.length_append]; simp⟩)).trans
          (by dsimp only [sel']; rw [List.getElem_append_right le_rfl]; simp)
      have hsn : A_snoc (Fin.last sel.length) c = A i_new c :=
        congrFun (Fin.snoc_last (α := fun _ => Fin d → ℚ) (A i_new) (subMat A sel)) c
      change A sel'[(eCast (Fin.last sel.length)).1] c = A_snoc (Fin.last sel.length) c
      rw [hget, hsn]
    · intro j
      have hget : sel'[(eCast j.castSucc).1] = sel[j.1] := by
        dsimp only [sel']; exact List.getElem_append_left j.2
      have hsn : A_snoc j.castSucc c = subMat A sel j c :=
        congrFun (Fin.snoc_castSucc (α := fun _ => Fin d → ℚ) (A i_new) (subMat A sel) j) c
      change A sel'[(eCast j.castSucc).1] c = A_snoc j.castSucc c
      rw [hget, hsn]; rfl
  have hb_snoc : (fun r : Fin (sel.length + 1) => subVec b sel' (eCast r)) = b_snoc := funext (Fin.lastCases
    (by have hget : sel'[(eCast (Fin.last sel.length)).1] = i_new :=
          (congrArg (fun p : Fin sel'.length => sel'[p.1]) (Fin.ext rfl :
            eCast (Fin.last sel.length) = ⟨sel.length, by dsimp only [sel']; rw [List.length_append]; simp⟩)).trans
            (by dsimp only [sel']; rw [List.getElem_append_right le_rfl]; simp)
        change b sel'[(eCast (Fin.last sel.length)).1] = b_snoc (Fin.last sel.length)
        rw [hget]; exact (Fin.snoc_last (α := fun _ => ℚ) (b i_new) (subVec b sel)).symm)
    (fun j => by
      have hget : sel'[(eCast j.castSucc).1] = sel[j.1] := by
        dsimp only [sel']; exact List.getElem_append_left j.2
      change b sel'[(eCast j.castSucc).1] = b_snoc j.castSucc
      rw [hget]; exact (Fin.snoc_castSucc (α := fun _ => ℚ) (b i_new) (subVec b sel) j).symm))
  have hnd_snoc : IsNonDegenerateSystem A_snoc b_snoc := by
    rw [← hA_snoc, ← hb_snoc]; exact isNonDegenerateSystem_comp hnd' eCast.injective
  let fEmb : Fin sel.length ↪ Fin m := ⟨fun r => sel[r.1], fun u v h => Fin.ext (hsel_nd.getElem_inj_iff.mp h)⟩
  have hδ_k : ∀ u ∈ (polyhedron (subMat A sel) (subVec b sel)).extremePoints ℚ,
      b i_new < A i_new ⬝ᵥ u → b i_new + δ_gap ≤ A i_new ⬝ᵥ u := fun u hu hlt =>
    hδ_gap fEmb u hu i_new (fun r hre => hi_new (hre ▸ List.getElem_mem r.2)) hlt
  have hres := rockExtension_insert_row hd (subMat A sel) a_sel (subVec b sel) (A i_new) (b i_new) o
    μ_step M₁ δ_gap (μ_at (s + 1)) Lwalk hbnd_sel hsimp_sel htop_sel hz_sel
    (fun v hv hzn => by
      rw [show μ_step / (4 * (d : ℚ)) = μ_at s by dsimp only [μ_step]; field_simp [ne_of_gt hd_pos]]
      exact hconc_sel v hv hzn)
    hwalk_sel hnd_snoc (sub_pos.mpr (ho_strict i_new)) hμ_step_pos hμ_4d (hμ_2d i_new)
    hM1_sel hδ_pos hδ_k hμ_s1_pos (hC_sched i_new)
  let a_snoc := Fin.snoc (α := fun _ => ℚ) a_sel (aHatRow (A i_new) (b i_new - A i_new ⬝ᵥ o) μ_step)
  let a_sel' : Fin sel'.length → ℚ := fun r => a_snoc (eCast.symm r)
  have ha_snoc : (fun r => a_sel' (eCast r)) = a_snoc := funext fun r => by
    dsimp only [a_sel']; rw [eCast.symm_apply_apply]
  have hQ_rw : rockPolyhedron (subMat A sel') a_sel' (subVec b sel') =
      rockPolyhedron A_snoc a_snoc b_snoc := by
    rw [← rockPolyhedron_reindex eCast (subMat A sel') a_sel' (subVec b sel'), hA_snoc, ha_snoc, hb_snoc]
  have hM1_sel' : ∀ x ∈ polyhedron (subMat A sel') (subVec b sel'), sqDist x o ≤ M₁ := fun x hx =>
    hM1_sel x fun r => by
      have hm := hx ⟨r.1, by rw [hlen']; exact Nat.lt_of_lt_of_le r.2 (Nat.le_add_right _ _)⟩
      change A sel'[r.1] ⬝ᵥ x ≤ b sel'[r.1] at hm
      rwa [List.getElem_append_left r.2] at hm
  have ha_ball := rockRow_ball_lt hd o (A i_new) (b i_new - A i_new ⬝ᵥ o) μ_step
    (sub_pos.mpr (ho_strict i_new)) hμ_step_pos hμ_4d (hμ_2d i_new)
  refine ⟨a_sel', hQ_rw ▸ hres.1,
    isSimpleHSystem_rock_reindex eCast _ _ _ (by rw [hA_snoc, ha_snoc, hb_snoc]; exact hres.2.1),
    hQ_rw ▸ hres.2.2.1, fun v hv hne => hres.2.2.2.1 v (hQ_rw ▸ hv) hne,
    fun v hv hzn => hres.2.2.2.2.1 v (hQ_rw ▸ hv) hzn,
    fun v hv hzn => let ⟨p, hp, hlen⟩ := hres.2.2.2.2.2 v (hQ_rw ▸ hv) hzn; ⟨p, hQ_rw.symm ▸ hp, hlen⟩,
    hM1_sel', fun r => ?_⟩
  refine (Fin.lastCases
    (motive := fun i : Fin (sel.length + 1) =>
      eCast i = r → 0 < a_sel' r ∧ a_sel' r ≤ b sel'[r.1] - A sel'[r.1] ⬝ᵥ o)
    (fun hr => by
      have hre : a_sel' r = a_snoc (Fin.last sel.length) := by rw [← hr]; dsimp only [a_sel']; simp
      have hs1 : a_snoc (Fin.last sel.length) = aHatRow (A i_new) (b i_new - A i_new ⬝ᵥ o) μ_step :=
        Fin.snoc_last (α := fun _ => ℚ) _ a_sel
      have hget : sel'[r.1] = i_new :=
        (congrArg (fun p : Fin sel'.length => sel'[p.1]) (hr.symm.trans (Fin.ext rfl :
          eCast (Fin.last sel.length) = ⟨sel.length, by dsimp only [sel']; rw [List.length_append]; simp⟩))).trans
          (by dsimp only [sel']; rw [List.getElem_append_right le_rfl]; simp)
      rw [hre, hs1, congrArg b hget, congrArg A hget]; exact ⟨ha_ball.1, ha_ball.2.1.le⟩)
    (fun j hr => by
      have hre : a_sel' r = a_snoc j.castSucc := by rw [← hr]; dsimp only [a_sel']; simp
      have hs1 : a_snoc j.castSucc = a_sel j := Fin.snoc_castSucc (α := fun _ => ℚ) _ a_sel j
      have hget : sel'[r.1] = sel[j.1] :=
        (congrArg (fun p : Fin sel'.length => sel'[p.1]) (hr.symm.trans (Fin.ext rfl :
          eCast j.castSucc = ⟨j.1, by dsimp only [sel']; rw [List.length_append]; omega⟩))).trans
          (List.getElem_append_left (bs := [i_new]) j.2)
      rw [hre, hs1, congrArg b hget, congrArg A hget]; exact ha_bnd_sel j))
    (eCast.symm r) (eCast.apply_symm_apply r)

private def RockListInv {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (o : Fin d → ℚ) (M₁ : ℚ) (μ_at : ℕ → ℚ) (sel : List (Fin m)) (s : ℕ) : Prop :=
  ∃ a_sel : Fin sel.length → ℚ,
    let Q := rockPolyhedron (subMat A sel) a_sel (subVec b sel)
    IsBoundedPoly Q ∧
    IsSimpleHSystem (rockMatrix (subMat A sel) a_sel) (rockRhs (subVec b sel)) ∧
    Fin.snoc o 1 ∈ Q.extremePoints ℚ ∧
    (∀ v ∈ Q.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
    (∀ v ∈ Q.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall (μ_at s) (Fin.snoc o 1)) ∧
    (∀ v ∈ Q.extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q v (Fin.snoc o 1) p ∧ p.length - 1 ≤ s) ∧
    (∀ x ∈ polyhedron (subMat A sel) (subVec b sel), sqDist x o ≤ M₁) ∧
    (∀ r : Fin sel.length, 0 < a_sel r ∧ a_sel r ≤ b sel[r.1] - A sel[r.1] ⬝ᵥ o)

private theorem rock_append_list_seq {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (hnd : IsNonDegenerateSystem A b)
    (o : Fin d → ℚ) (M₁ δ_gap : ℚ) (μ_at : ℕ → ℚ) (N : ℕ)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (hδ_pos : 0 < δ_gap)
    (hδ_gap : ∀ {k : ℕ} (f : Fin k ↪ Fin m) (u : Fin d → ℚ),
      u ∈ (polyhedron (Matrix.of fun r => A (f r)) (fun r => b (f r))).extremePoints ℚ →
      ∀ i : Fin m, (∀ r, f r ≠ i) → b i < A i ⬝ᵥ u → b i + δ_gap ≤ A i ⬝ᵥ u)
    (hμ_pos : ∀ s, 0 < μ_at s)
    (hstep_sched : ∀ s, 4 * (d : ℚ) * μ_at s ≤ μ_at (s + 1))
    (hμ_top_4d : ∀ s, s ≤ N → μ_at s ≤ 1 / (4 * (d : ℚ)))
    (hμ_top_2d : ∀ s, s ≤ N → ∀ i : Fin m,
      μ_at s < 2 * (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
    (hC_sched : ∀ s (i : Fin m),
      (7 * (1 + M₁) ^ 2 * sqNorm (A i) / δ_gap ^ 2 + 1) * (4 * (d : ℚ) * μ_at s) ^ 2 ≤ μ_at (s + 1) ^ 2) :
    ∀ (extra sel : List (Fin m)) (s : ℕ),
      extra.Nodup → sel.Nodup → (∀ x ∈ extra, x ∉ sel) → s + extra.length ≤ N →
      ∀ (a_sel : Fin sel.length → ℚ),
        IsBoundedPoly (rockPolyhedron (subMat A sel) a_sel (subVec b sel)) →
        IsSimpleHSystem (rockMatrix (subMat A sel) a_sel) (rockRhs (subVec b sel)) →
        Fin.snoc o 1 ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ →
        (∀ v ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ,
          v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) →
        (∀ v ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ,
          v (Fin.last d) ≠ 0 → v ∈ sqBall (μ_at s) (Fin.snoc o 1)) →
        (∀ v ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ,
          v (Fin.last d) ≠ 0 →
          ∃ p : List (Fin (d + 1) → ℚ),
            IsZIncreasingWalk (rockPolyhedron (subMat A sel) a_sel (subVec b sel)) v (Fin.snoc o 1) p ∧
            p.length - 1 ≤ s) →
        (∀ x ∈ polyhedron (subMat A sel) (subVec b sel), sqDist x o ≤ M₁) →
        (∀ r : Fin sel.length, 0 < a_sel r ∧ a_sel r ≤ b sel[r.1] - A sel[r.1] ⬝ᵥ o) →
        RockListInv A b o M₁ μ_at (sel ++ extra) (s + extra.length) := by
  intro extra; induction extra with
  | nil =>
    intro sel s _ _ _ _ a_sel hbnd hs htop hz hconc hwalk hM1 ha
    rw [List.append_nil]; exact ⟨a_sel, hbnd, hs, htop, hz, hconc, hwalk, hM1, ha⟩
  | cons x xs ih =>
    intro sel s hnd_ex hnd_sel hdisj hle a_sel hbnd hs htop hz hconc hwalk hM1 ha
    have hx_nxs : x ∉ xs := (List.nodup_cons.mp hnd_ex).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd_ex).2
    have hx_nsel : x ∉ sel := hdisj x List.mem_cons_self
    have hs1 : s + 1 ≤ N := by simp at hle; omega
    obtain ⟨a1, hbnd1, hs1', htop1, hz1, hconc1, hwalk1, hM1_1, ha1⟩ :=
      rock_append_single_index hd A b hnd o M₁ δ_gap μ_at s s ho_strict hδ_pos hδ_gap
        (hμ_pos s) (hμ_pos (s + 1)) (le_trans (hstep_sched s) (hμ_top_4d (s + 1) hs1))
        (fun i => lt_of_le_of_lt (hstep_sched s) (hμ_top_2d (s + 1) hs1 i)) (hC_sched s)
        sel hnd_sel a_sel hbnd hs htop hz hconc hwalk hM1 ha x hx_nsel
    have hnd_s1 : (sel ++ [x]).Nodup := List.nodup_append.mpr ⟨hnd_sel, List.nodup_singleton _, fun u hu v hv heq => by
      subst heq; exact hx_nsel ((List.mem_singleton.mp hv) ▸ hu)⟩
    have hdisj_xs : ∀ y ∈ xs, y ∉ sel ++ [x] := fun y hy hm => by
      rcases List.mem_append.mp hm with h1 | h1
      · exact hdisj y (List.mem_cons_of_mem x hy) h1
      · exact hx_nxs ((List.mem_singleton.mp h1) ▸ hy)
    have hle' : s + 1 + xs.length ≤ N := by simp at hle ⊢; omega
    have hih := ih (sel ++ [x]) (s + 1) hnd_xs hnd_s1 hdisj_xs hle' a1 hbnd1 hs1' htop1 hz1 hconc1 hwalk1 hM1_1 ha1
    rw [show sel ++ x :: xs = (sel ++ [x]) ++ xs from (List.append_assoc sel [x] xs).symm,
      show s + (x :: xs).length = s + 1 + xs.length by simp; omega]
    exact hih

private theorem rock_append_batch_indices {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (hnd : IsNonDegenerateSystem A b)
    (o : Fin d → ℚ) (M₁ δ_gap : ℚ) (μ_at : ℕ → ℚ) (s Lwalk : ℕ)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (hδ_pos : 0 < δ_gap)
    (hδ_gap : ∀ {k : ℕ} (f : Fin k ↪ Fin m) (u : Fin d → ℚ),
      u ∈ (polyhedron (Matrix.of fun r => A (f r)) (fun r => b (f r))).extremePoints ℚ →
      ∀ i : Fin m, (∀ r, f r ≠ i) → b i < A i ⬝ᵥ u → b i + δ_gap ≤ A i ⬝ᵥ u)
    (hμ_s_pos : 0 < μ_at s) (hμ_s1_pos : 0 < μ_at (s + 1))
    (hstep_sched : 4 * (d : ℚ) * μ_at s ≤ μ_at (s + 1))
    (hμ_4d : 4 * (d : ℚ) * μ_at s ≤ 1 / (4 * (d : ℚ)))
    (hμ_2d : ∀ i : Fin m,
      4 * (d : ℚ) * μ_at s < 2 * (d : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
    (hC_sched : ∀ i : Fin m,
      (7 * (1 + M₁) ^ 2 * sqNorm (A i) / δ_gap ^ 2 + 1) * (4 * (d : ℚ) * μ_at s) ^ 2 ≤ μ_at (s + 1) ^ 2)
    (sel batch : List (Fin m)) (hsel_nd : sel.Nodup) (hbatch_nd : batch.Nodup)
    (hdisj_mem : ∀ x ∈ batch, x ∉ sel) (a_sel : Fin sel.length → ℚ)
    (hbnd_sel : IsBoundedPoly (rockPolyhedron (subMat A sel) a_sel (subVec b sel)))
    (hsimp_sel : IsSimpleHSystem (rockMatrix (subMat A sel) a_sel) (rockRhs (subVec b sel)))
    (htop_sel : Fin.snoc o 1 ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ)
    (hz_sel : ∀ v ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ,
      v ≠ Fin.snoc o 1 → v (Fin.last d) < 1)
    (hconc_sel : ∀ v ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ,
      v (Fin.last d) ≠ 0 → v ∈ sqBall (μ_at s) (Fin.snoc o 1))
    (hwalk_sel : ∀ v ∈ (rockPolyhedron (subMat A sel) a_sel (subVec b sel)).extremePoints ℚ,
      v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ),
        IsZIncreasingWalk (rockPolyhedron (subMat A sel) a_sel (subVec b sel)) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ Lwalk)
    (hM1_sel : ∀ x ∈ polyhedron (subMat A sel) (subVec b sel), sqDist x o ≤ M₁)
    (ha_bnd_sel : ∀ r : Fin sel.length, 0 < a_sel r ∧ a_sel r ≤ b sel[r.1] - A sel[r.1] ⬝ᵥ o)
    (hfacets : PairwiseDisjointFacets (subMat A sel) (subVec b sel) (subMat A batch) (subVec b batch)) :
    let sel' := sel ++ batch
    ∃ a_sel' : Fin sel'.length → ℚ,
      let Q' := rockPolyhedron (subMat A sel') a_sel' (subVec b sel')
      IsBoundedPoly Q' ∧
      IsSimpleHSystem (rockMatrix (subMat A sel') a_sel') (rockRhs (subVec b sel')) ∧
      Fin.snoc o 1 ∈ Q'.extremePoints ℚ ∧
      (∀ v ∈ Q'.extremePoints ℚ, v ≠ Fin.snoc o 1 → v (Fin.last d) < 1) ∧
      (∀ v ∈ Q'.extremePoints ℚ, v (Fin.last d) ≠ 0 → v ∈ sqBall (μ_at (s + 1)) (Fin.snoc o 1)) ∧
      (∀ v ∈ Q'.extremePoints ℚ, v (Fin.last d) ≠ 0 →
        ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q' v (Fin.snoc o 1) p ∧ p.length - 1 ≤ Lwalk + 1) ∧
      (∀ x ∈ polyhedron (subMat A sel') (subVec b sel'), sqDist x o ≤ M₁) ∧
      (∀ r : Fin sel'.length, 0 < a_sel' r ∧ a_sel' r ≤ b sel'[r.1] - A sel'[r.1] ⬝ᵥ o) := by
  intro sel'
  have hlen' : sel'.length = sel.length + batch.length := List.length_append
  let eCast : Fin (sel.length + batch.length) ≃ Fin sel'.length := finCongr hlen'.symm
  let μ_step := 4 * (d : ℚ) * μ_at s
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hμ_step_pos : 0 < μ_step := mul_pos (by positivity) hμ_s_pos
  let rows := subMat A batch
  let rhss := subVec b batch
  let A_stack := stackMat (subMat A sel) rows
  let b_stack := stackVec (subVec b sel) rhss
  have hA_stack : (Matrix.of fun r : Fin (sel.length + batch.length) => subMat A sel' (eCast r)) = A_stack := by
    ext r c; dsimp only [A_stack]; by_cases hr : r.1 < sel.length
    · rw [stackMat_left _ _ hr]
      exact congrArg (fun idx => A idx c) (List.getElem_append_left hr)
    · rw [stackMat_right _ _ hr]
      exact congrArg (fun idx => A idx c) (List.getElem_append_right (not_lt.mp hr))
  have hb_stack : (fun r : Fin (sel.length + batch.length) => subVec b sel' (eCast r)) = b_stack := funext fun r => by
    dsimp only [b_stack]; by_cases hr : r.1 < sel.length
    · rw [stackVec_left _ _ hr]
      exact congrArg b (List.getElem_append_left hr)
    · rw [stackVec_right _ _ hr]
      exact congrArg b (List.getElem_append_right (not_lt.mp hr))
  have hnd_all : ∀ (k : ℕ) (hk : k ≤ batch.length),
      IsNonDegenerateSystem (stackMat (subMat A sel) (Matrix.of fun j : Fin k => rows ⟨j.1, by omega⟩))
        (stackVec (subVec b sel) (fun j : Fin k => rhss ⟨j.1, by omega⟩)) := fun k hk => by
    let idxFun : Fin (sel.length + k) → Fin m := fun r =>
      if h : r.1 < sel.length then sel[r.1] else batch[r.1 - sel.length]
    have hidx_inj : Function.Injective idxFun := fun u v huv => by
      dsimp only [idxFun] at huv
      by_cases hu : u.1 < sel.length <;> by_cases hv : v.1 < sel.length
      · rw [dite_pos' hu, dite_pos' hv] at huv
        exact Fin.ext (hsel_nd.getElem_inj_iff.mp huv)
      · rw [dite_pos' hu, dite_neg' hv] at huv
        exact absurd (huv ▸ List.getElem_mem hu) (hdisj_mem _ (List.getElem_mem (by omega)))
      · rw [dite_neg' hu, dite_pos' hv] at huv
        exact absurd (huv.symm ▸ List.getElem_mem hv) (hdisj_mem _ (List.getElem_mem (by omega)))
      · rw [dite_neg' hu, dite_neg' hv] at huv
        have hsub := hbatch_nd.getElem_inj_iff.mp huv
        exact Fin.ext (by omega)
    have h1 := isNonDegenerateSystem_comp hnd hidx_inj
    have hA_eq : (Matrix.of fun r : Fin (sel.length + k) => A (idxFun r)) =
        stackMat (subMat A sel) (Matrix.of fun j : Fin k => rows ⟨j.1, by omega⟩) := by
      ext r c; by_cases hr : r.1 < sel.length
      · rw [stackMat_left _ _ hr]; change A (if h : r.1 < sel.length then sel[r.1] else _) c = A sel[r.1] c
        rw [dite_pos' hr]
      · rw [stackMat_right _ _ hr]; change A (if h : r.1 < sel.length then _ else batch[r.1 - sel.length]) c = _
        rw [dite_neg' hr]; rfl
    have hb_eq : (fun r : Fin (sel.length + k) => b (idxFun r)) =
        stackVec (subVec b sel) (fun j : Fin k => rhss ⟨j.1, by omega⟩) := funext fun r => by
      by_cases hr : r.1 < sel.length
      · rw [stackVec_left _ _ hr]; change b (if h : r.1 < sel.length then sel[r.1] else _) = b sel[r.1]
        rw [dite_pos' hr]
      · rw [stackVec_right _ _ hr]; change b (if h : r.1 < sel.length then _ else batch[r.1 - sel.length]) = _
        rw [dite_neg' hr]; rfl
    rwa [hA_eq, hb_eq] at h1
  have hδ_all : ∀ (k : ℕ) (hk : k < batch.length) (u : Fin d → ℚ),
      u ∈ (polyhedron (stackMat (subMat A sel) (Matrix.of fun j : Fin k => rows ⟨j.1, by omega⟩))
        (stackVec (subVec b sel) (fun j : Fin k => rhss ⟨j.1, by omega⟩))).extremePoints ℚ →
      rhss ⟨k, hk⟩ < rows ⟨k, hk⟩ ⬝ᵥ u → rhss ⟨k, hk⟩ + δ_gap ≤ rows ⟨k, hk⟩ ⬝ᵥ u := fun k hk u hu hlt => by
    let idxFun : Fin (sel.length + k) → Fin m := fun r =>
      if h : r.1 < sel.length then sel[r.1] else batch[r.1 - sel.length]
    have hidx_inj : Function.Injective idxFun := fun u1 u2 huv => by
      dsimp only [idxFun] at huv
      by_cases hu : u1.1 < sel.length <;> by_cases hv : u2.1 < sel.length
      · rw [dite_pos' hu, dite_pos' hv] at huv
        exact Fin.ext (hsel_nd.getElem_inj_iff.mp huv)
      · rw [dite_pos' hu, dite_neg' hv] at huv
        exact absurd (huv ▸ List.getElem_mem hu) (hdisj_mem _ (List.getElem_mem (by omega)))
      · rw [dite_neg' hu, dite_pos' hv] at huv
        exact absurd (huv.symm ▸ List.getElem_mem hv) (hdisj_mem _ (List.getElem_mem (by omega)))
      · rw [dite_neg' hu, dite_neg' hv] at huv
        have hsub := hbatch_nd.getElem_inj_iff.mp huv
        exact Fin.ext (by omega)
    have hA_eq : (Matrix.of fun r : Fin (sel.length + k) => A (idxFun r)) =
        stackMat (subMat A sel) (Matrix.of fun j : Fin k => rows ⟨j.1, by omega⟩) := by
      ext r c; by_cases hr : r.1 < sel.length
      · rw [stackMat_left _ _ hr]; change A (if h : r.1 < sel.length then sel[r.1] else _) c = A sel[r.1] c
        rw [dite_pos' hr]
      · rw [stackMat_right _ _ hr]; change A (if h : r.1 < sel.length then _ else batch[r.1 - sel.length]) c = _
        rw [dite_neg' hr]; rfl
    have hb_eq : (fun r : Fin (sel.length + k) => b (idxFun r)) =
        stackVec (subVec b sel) (fun j : Fin k => rhss ⟨j.1, by omega⟩) := funext fun r => by
      by_cases hr : r.1 < sel.length
      · rw [stackVec_left _ _ hr]; change b (if h : r.1 < sel.length then sel[r.1] else _) = b sel[r.1]
        rw [dite_pos' hr]
      · rw [stackVec_right _ _ hr]; change b (if h : r.1 < sel.length then _ else batch[r.1 - sel.length]) = _
        rw [dite_neg' hr]; rfl
    have hu' : u ∈ (polyhedron (Matrix.of fun r => A (idxFun r)) (fun r => b (idxFun r))).extremePoints ℚ := by
      rwa [hA_eq, hb_eq]
    have hnot : ∀ r : Fin (sel.length + k), idxFun r ≠ batch[k] := fun r hr_eq => by
      dsimp only [idxFun] at hr_eq
      split_ifs at hr_eq with h1
      · exact hdisj_mem batch[k] (List.getElem_mem hk) (hr_eq ▸ List.getElem_mem h1)
      · have hsub := hbatch_nd.getElem_inj_iff.mp hr_eq
        omega
    exact hδ_gap ⟨idxFun, hidx_inj⟩ u hu' batch[k] hnot hlt
  have hμ_le : μ_step / (4 * (d : ℚ)) ≤ μ_at (s + 1) := by
    rw [show μ_step / (4 * (d : ℚ)) = μ_at s by dsimp only [μ_step]; field_simp [ne_of_gt hd_pos]]
    have h1d : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    exact le_trans (le_mul_of_one_le_left hμ_s_pos.le (by linarith)) hstep_sched
  have hres := batch_rock_extension hd (subMat A sel) a_sel (subVec b sel) rows rhss o
    μ_step M₁ δ_gap (μ_at (s + 1)) Lwalk hbnd_sel hsimp_sel htop_sel hz_sel
    (fun v hv hzn => by
      rw [show μ_step / (4 * (d : ℚ)) = μ_at s by dsimp only [μ_step]; field_simp [ne_of_gt hd_pos]]
      exact hconc_sel v hv hzn)
    hwalk_sel hnd_all hfacets (fun j => sub_pos.mpr (ho_strict batch[j.1])) hμ_step_pos hμ_4d
    (fun j => hμ_2d batch[j.1]) hM1_sel hδ_pos hδ_all hμ_le hμ_s1_pos (fun j => hC_sched batch[j.1])
  let a_batch : Fin batch.length → ℚ := fun j => aHatRow (rows j) (rhss j - rows j ⬝ᵥ o) μ_step
  let a_stack := stackVec a_sel a_batch
  let a_sel' : Fin sel'.length → ℚ := fun r => a_stack (eCast.symm r)
  have ha_stack : (fun r => a_sel' (eCast r)) = a_stack := funext fun r => by
    dsimp only [a_sel']; rw [eCast.symm_apply_apply]
  have hQ_rw : rockPolyhedron (subMat A sel') a_sel' (subVec b sel') =
      rockPolyhedron A_stack a_stack b_stack := by
    rw [← rockPolyhedron_reindex eCast (subMat A sel') a_sel' (subVec b sel'), hA_stack, ha_stack, hb_stack]
  have hM1_sel' : ∀ x ∈ polyhedron (subMat A sel') (subVec b sel'), sqDist x o ≤ M₁ := fun x hx =>
    hM1_sel x fun r => by
      have hm := hx ⟨r.1, by rw [hlen']; exact Nat.lt_of_lt_of_le r.2 (Nat.le_add_right _ _)⟩
      change A sel'[r.1] ⬝ᵥ x ≤ b sel'[r.1] at hm
      rwa [List.getElem_append_left r.2] at hm
  refine ⟨a_sel', hQ_rw ▸ hres.1,
    isSimpleHSystem_rock_reindex eCast _ _ _ (by rw [hA_stack, ha_stack, hb_stack]; exact hres.2.1),
    hQ_rw ▸ hres.2.2.1, fun v hv hne => hres.2.2.2.1 v (hQ_rw ▸ hv) hne,
    fun v hv hzn => hres.2.2.2.2.1 v (hQ_rw ▸ hv) hzn,
    fun v hv hzn => let ⟨p, hp, hlen⟩ := hres.2.2.2.2.2 v (hQ_rw ▸ hv) hzn; ⟨p, hQ_rw.symm ▸ hp, hlen⟩,
    hM1_sel', fun r => ?_⟩
  let k := eCast.symm r
  have hk_r : a_sel' r = stackVec a_sel a_batch k := rfl
  have hrk : r.1 = k.1 := rfl
  by_cases hkl : k.1 < sel.length
  · have hsel_eq : sel'[r.1] = sel[k.1] :=
      (fun (idx : ℕ) (hidx : idx < sel'.length) (heq : idx = k.1) => by
        subst heq; exact List.getElem_append_left hkl) r.1 r.2 hrk
    rw [hk_r, stackVec_left _ _ hkl, congrArg b hsel_eq, congrArg A hsel_eq]
    exact ha_bnd_sel ⟨k.1, hkl⟩
  · have hkj : k.1 - sel.length < batch.length := by omega
    have hsel_eq : sel'[r.1] = batch[k.1 - sel.length] :=
      (fun (idx : ℕ) (hidx : idx < sel'.length) (heq : idx = k.1) => by
        subst heq; exact List.getElem_append_right (not_lt.mp hkl)) r.1 r.2 hrk
    rw [hk_r, stackVec_right _ _ hkl, congrArg b hsel_eq, congrArg A hsel_eq]
    have ha_ball := rockRow_ball_lt hd o (rows ⟨k.1 - sel.length, hkj⟩)
      (rhss ⟨k.1 - sel.length, hkj⟩ - rows ⟨k.1 - sel.length, hkj⟩ ⬝ᵥ o) μ_step
      (sub_pos.mpr (ho_strict batch[k.1 - sel.length])) hμ_step_pos hμ_4d (hμ_2d batch[k.1 - sel.length])
    exact ⟨ha_ball.1, ha_ball.2.1.le⟩

private theorem rock_finish_with_extra {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ)
    (o : Fin 2 → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i) (μ_top : ℚ) (μ_at : ℕ → ℚ) (s Lwalk : ℕ)
    (hμ_s_pos : 0 < μ_at s) (hμ_s1_le : μ_at (s + 1) ≤ μ_top) (hμ_s_le : μ_at s ≤ μ_top)
    (hstep_sched : 4 * (2 : ℚ) * μ_at s ≤ μ_at (s + 1))
    (hμ_top_eps : μ_top ≤ ϵ) (hμ_top_4d : μ_top ≤ 1 / (4 * (2 : ℚ)))
    (hμ_top_2d : ∀ i : Fin m, μ_top < 2 * (2 : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
    (baseRows : List (Fin m)) (hbase_nd : baseRows.Nodup)
    (hcov : ∀ i : Fin m, i ∈ tightRows A b → i ∈ baseRows)
    (a_base : Fin baseRows.length → ℚ)
    (hbnd_base : IsBoundedPoly (rockPolyhedron (subMat A baseRows) a_base (subVec b baseRows)))
    (hsimp_base : IsSimpleHSystem (rockMatrix (subMat A baseRows) a_base) (rockRhs (subVec b baseRows)))
    (htop_base : Fin.snoc o 1 ∈ (rockPolyhedron (subMat A baseRows) a_base (subVec b baseRows)).extremePoints ℚ)
    (hz_base : ∀ v ∈ (rockPolyhedron (subMat A baseRows) a_base (subVec b baseRows)).extremePoints ℚ,
      v ≠ Fin.snoc o 1 → v (Fin.last 2) < 1)
    (hconc_base : ∀ v ∈ (rockPolyhedron (subMat A baseRows) a_base (subVec b baseRows)).extremePoints ℚ,
      v (Fin.last 2) ≠ 0 → v ∈ sqBall (μ_at s) (Fin.snoc o 1))
    (hwalk_base : ∀ v ∈ (rockPolyhedron (subMat A baseRows) a_base (subVec b baseRows)).extremePoints ℚ,
      v (Fin.last 2) ≠ 0 →
      ∃ p : List (Fin 3 → ℚ),
        IsZIncreasingWalk (rockPolyhedron (subMat A baseRows) a_base (subVec b baseRows)) v (Fin.snoc o 1) p ∧
        p.length - 1 ≤ Lwalk)
    (ha_bnd_base : ∀ r : Fin baseRows.length,
      0 < a_base r ∧ a_base r ≤ b baseRows[r.1] - A baseRows[r.1] ⬝ᵥ o) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧
      IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * (Lwalk + 1)) := by
  let extraRows : List (Fin m) := (List.finRange m).filter fun i => decide (i ∉ baseRows)
  have hextra_nd : extraRows.Nodup := (List.nodup_finRange m).filter _
  have hdisj : ∀ x ∈ extraRows, x ∉ baseRows := fun x hx => by
    simpa [extraRows, List.mem_filter, List.mem_finRange, decide_eq_true_eq] using hx
  let fullRows := baseRows ++ extraRows
  have hfull_nd : fullRows.Nodup := List.nodup_append.mpr ⟨hbase_nd, hextra_nd, fun x hx y hy heq =>
    absurd (heq ▸ hx) (hdisj y hy)⟩
  have hfull_mem : ∀ i : Fin m, i ∈ fullRows := fun i => by
    by_cases hi : i ∈ baseRows
    · exact List.mem_append_left _ hi
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩)
  have hfull_set : fullRows.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i =>
    List.mem_toFinset.mpr (hfull_mem i)
  have hfull_len : fullRows.length = m := by
    rw [← List.toFinset_card_of_nodup hfull_nd, hfull_set, Finset.card_univ, Fintype.card_fin]
  have hsub_P : polyhedron (subMat A baseRows) (subVec b baseRows) ⊆ polyhedron A b := fun x hx => by
    rw [← (polyhedron_eq_tightRows ho_strict).1]; intro i hi
    obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp (hcov i hi)
    rw [← hr_eq]; exact hx ⟨r, hr⟩
  have hred : ∀ (j : Fin extraRows.length) (x : Fin 2 → ℚ),
      x ∈ polyhedron (subMat A baseRows) (subVec b baseRows) →
      subMat A extraRows j ⬝ᵥ x < subVec b extraRows j := fun j x hx => by
    have hj_not_base : extraRows[j.1] ∉ baseRows := hdisj _ (List.getElem_mem j.2)
    have hj_not_tight : extraRows[j.1] ∉ tightRows A b := fun ht => hj_not_base (hcov _ ht)
    exact (polyhedron_eq_tightRows ho_strict).2 extraRows[j.1] hj_not_tight x (hsub_P hx)
  let μ_step := 4 * (2 : ℚ) * μ_at s
  have hμ_step_pos : 0 < μ_step := mul_pos (by positivity) hμ_s_pos
  have hμ_step_le : μ_step ≤ μ_top := le_trans hstep_sched hμ_s1_le
  have hμ_4d : μ_step ≤ 1 / (4 * (2 : ℚ)) := le_trans hμ_step_le hμ_top_4d
  have hμ_2d : ∀ j : Fin extraRows.length,
      μ_step < 2 * (2 : ℚ) * (subVec b extraRows j - subMat A extraRows j ⬝ᵥ o) /
        (l1Norm (subMat A extraRows j) + (subVec b extraRows j - subMat A extraRows j ⬝ᵥ o)) :=
    fun j => lt_of_le_of_lt hμ_step_le (hμ_top_2d extraRows[j.1])
  have hres := rock_add_strictly_redundant (by omega : 1 ≤ 2) (subMat A baseRows) a_base (subVec b baseRows)
    (subMat A extraRows) (subVec b extraRows) o μ_step Lwalk hbnd_base hsimp_base htop_base hz_base
    (fun v hv hzn => by
      rw [show μ_step / (4 * ((2 : ℕ) : ℚ)) = μ_at s by dsimp only [μ_step]; norm_num]
      exact hconc_base v hv hzn)
    hwalk_base hred (fun j => sub_pos.mpr (ho_strict extraRows[j.1])) hμ_step_pos hμ_4d hμ_2d
  have hlen_sum : baseRows.length + extraRows.length = m := by rwa [← List.length_append]
  let e : Fin (baseRows.length + extraRows.length) ≃ Fin m :=
    ⟨fun r => fullRows[r.1]'(by dsimp only [fullRows]; rw [List.length_append]; exact r.2),
     fun i => ⟨fullRows.idxOf i, by
       have hlt := List.idxOf_lt_length_of_mem (hfull_mem i); rw [List.length_append] at hlt; exact hlt⟩,
     fun r => Fin.ext (by dsimp only; exact List.Nodup.idxOf_getElem hfull_nd r.1 _),
     fun i => by dsimp only; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hfull_mem i))⟩
  let A_fin := stackMat (subMat A baseRows) (subMat A extraRows)
  let a_fin := stackVec a_base fun j =>
    aHatRow (subMat A extraRows j) (subVec b extraRows j - subMat A extraRows j ⬝ᵥ o) μ_step
  let b_fin := stackVec (subVec b baseRows) (subVec b extraRows)
  let a : Fin m → ℚ := fun i => a_fin (e.symm i)
  have ha_e : (fun r => a (e r)) = a_fin := funext fun r => by dsimp only [a]; rw [e.symm_apply_apply]
  have hA_e : (Matrix.of fun r => A (e r)) = A_fin := by
    ext r c; dsimp only [A_fin]; by_cases hr : r.1 < baseRows.length
    · rw [stackMat_left _ _ hr]; change A fullRows[r.1] c = A baseRows[r.1] c
      rw [List.getElem_append_left hr]
    · rw [stackMat_right _ _ hr]; change A fullRows[r.1] c = A extraRows[r.1 - baseRows.length] c
      rw [List.getElem_append_right (not_lt.mp hr)]
  have hb_e : (fun r => b (e r)) = b_fin := funext fun r => by
    dsimp only [b_fin]; by_cases hr : r.1 < baseRows.length
    · rw [stackVec_left _ _ hr]; change b fullRows[r.1] = b baseRows[r.1]
      rw [List.getElem_append_left hr]
    · rw [stackVec_right _ _ hr]; change b fullRows[r.1] = b extraRows[r.1 - baseRows.length]
      rw [List.getElem_append_right (not_lt.mp hr)]
  have hQ_eq : rockPolyhedron A a b = rockPolyhedron A_fin a_fin b_fin := by
    rw [← rockPolyhedron_reindex e A a b, hA_e, ha_e, hb_e]
  have hsimp_full : IsSimpleHSystem (rockMatrix A a) (rockRhs b) :=
    isSimpleHSystem_rock_reindex e A a b (by rw [hA_e, ha_e, hb_e]; exact hres.2.1)
  have ha_bnd : ∀ i : Fin m, 0 < a i ∧ a i ≤ b i - A i ⬝ᵥ o := fun i => by
    let k := e.symm i
    have hki : e k = i := e.apply_symm_apply i
    have hai : a i = a_fin k := rfl
    by_cases hk : k.1 < baseRows.length
    · rw [hai]; dsimp only [a_fin]; rw [stackVec_left _ _ hk]
      have hi_eq : baseRows[k.1] = i := by
        rw [← hki]; change baseRows[k.1] = fullRows[k.1]; exact (List.getElem_append_left hk).symm
      rw [← hi_eq]; exact ha_bnd_base ⟨k.1, hk⟩
    · have hkj : k.1 - baseRows.length < extraRows.length := by omega
      rw [hai]; dsimp only [a_fin]; rw [stackVec_right _ _ hk]
      have hi_eq : extraRows[k.1 - baseRows.length] = i := by
        rw [← hki]; change extraRows[k.1 - baseRows.length] = fullRows[k.1]
        exact (List.getElem_append_right (not_lt.mp hk)).symm
      have ha_ball := rockRow_ball_lt (by omega : 1 ≤ 2) o (subMat A extraRows ⟨k.1 - baseRows.length, hkj⟩)
        (subVec b extraRows ⟨k.1 - baseRows.length, hkj⟩ - subMat A extraRows ⟨k.1 - baseRows.length, hkj⟩ ⬝ᵥ o)
        μ_step (sub_pos.mpr (ho_strict _)) hμ_step_pos hμ_4d (hμ_2d ⟨k.1 - baseRows.length, hkj⟩)
      rw [← hi_eq]; exact ⟨ha_ball.1, ha_ball.2.1.le⟩
  have hstrict_rock : ∀ r : Fin (m + 1), rockMatrix A a r ⬝ᵥ Fin.snoc o (1 / 2) < rockRhs b r := Fin.lastCases
    (by rw [rockMatrix_last, dotProduct_snoc, zero_dotProduct, zero_add]; simp only [rockRhs, Fin.snoc_last]; norm_num)
    fun i => by
      rw [rockMatrix_castSucc, dotProduct_snoc]; simp only [rockRhs, Fin.snoc_castSucc]
      linarith [(ha_bnd i).1, (ha_bnd i).2, ho_strict i]
  obtain ⟨r_rock, hr_rock_pos, hball_rock⟩ :=
    sqBall_subset_polyhedron_of_strict (rockMatrix A a) (rockRhs b) (Fin.snoc o (1 / 2)) hstrict_rock
  have hbnd_full : IsBoundedPoly (rockPolyhedron A a b) := by rw [hQ_eq]; exact hres.1
  have hsimp_poly : IsSimplePolytope (rockPolyhedron A a b) :=
    isSimplePolytope_of_simpleHSystem (by omega : 1 ≤ 3) ⟨_, r_rock, hr_rock_pos, hball_rock⟩ hbnd_full hsimp_full
  have hconc_full : IsEpsConcentratedSq A b a ϵ o 1 :=
    ⟨hϵ, one_pos, hball, hQ_eq ▸ hres.2.2.1, fun v hv hne => hres.2.2.2.1 v (hQ_eq ▸ hv) hne, fun v hv hzn =>
      lt_of_lt_of_le (hres.2.2.2.2.1 v (hQ_eq ▸ hv) hzn) (show (μ_step / (4 * ((2 : ℕ) : ℚ))) ^ 2 ≤ ϵ ^ 2 by
        rw [show μ_step / (4 * ((2 : ℕ) : ℚ)) = μ_at s by dsimp only [μ_step]; norm_num, sq, sq]
        exact mul_self_le_mul_self hμ_s_pos.le (le_trans hμ_s_le hμ_top_eps))⟩
  have hdiam : PolyDiamLe (rockPolyhedron A a b) (2 * (Lwalk + 1)) :=
    polyDiamLe_z0_to_top hbnd_full hsimp_full (top := Fin.snoc o 1) (L := Lwalk) fun v hv hzn => by
      obtain ⟨p, hp, hlen⟩ := hres.2.2.2.2.2 v (hQ_eq ▸ hv) hzn
      exact ⟨p, hQ_eq.symm ▸ hp, hlen⟩
  exact ⟨a, hsimp_poly, hconc_full, hdiam⟩

private theorem disjoint_facets_by_sep {m : ℕ} {A : Matrix (Fin m) (Fin 2) ℚ} {b : Fin m → ℚ}
    (hnd : IsNonDegenerateSystem A b) (hbnd : IsBoundedPoly (polyhedron A b))
    (o : Fin 2 → ℚ) (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (L : List (Fin m)) (hL_nd : L.Nodup) (hL_pw : L.Pairwise (fun i j => angLt (A i) (A j) = true))
    (hL_mem : ∀ i, i ∈ L ↔ i ∈ tightRows A b)
    (sel : List (Fin m)) {k₁ k₂ : Fin L.length} (hne : k₁ ≠ k₂)
    (hsep1 : ∃ w₁ : Fin L.length, L[w₁.1] ∈ sel ∧ inArc k₁.1 k₂.1 w₁.1 = true)
    (hsep2 : ∃ w₂ : Fin L.length, L[w₂.1] ∈ sel ∧ inArc k₂.1 k₁.1 w₂.1 = true)
    (x : Fin 2 → ℚ) (hx : x ∈ polyhedron (subMat A sel) (subVec b sel)) :
    ¬ (b L[k₁.1] ≤ A L[k₁.1] ⬝ᵥ x ∧ b L[k₂.1] ≤ A L[k₂.1] ⬝ᵥ x) := by
  have hLk1_tight : L[k₁.1] ∈ tightRows A b := (hL_mem _).mp (List.getElem_mem k₁.2)
  have hLk2_tight : L[k₂.1] ∈ tightRows A b := (hL_mem _).mp (List.getElem_mem k₂.2)
  have hLk_ne : L[k₁.1] ≠ L[k₂.1] := fun h => hne (Fin.ext (hL_nd.getElem_inj_iff.mp h))
  have hk1_nz : A L[k₁.1] ≠ 0 := tightRows_ne_zero ho_strict hLk1_tight
  have hk2_nz : A L[k₂.1] ≠ 0 := tightRows_ne_zero ho_strict hLk2_tight
  rcases lt_trichotomy (cross2 (A L[k₁.1]) (A L[k₂.1])) 0 with hcr_neg | hcr_zero | hcr_pos
  · rcases hsep2 with ⟨w₂, hw2_sel, hw2_in⟩
    have hw2_tight : L[w₂.1] ∈ tightRows A b := (hL_mem _).mp (List.getElem_mem w₂.2)
    have hw2_nz : A L[w₂.1] ≠ 0 := tightRows_ne_zero ho_strict hw2_tight
    have hcyc := cycBetween_of_inArc hL_pw hne.symm hw2_in
    have hcr21 : 0 < cross2 (A L[k₂.1]) (A L[k₁.1]) := by rw [cross2_antisymm]; linarith
    obtain ⟨hcr_2w, hcr_w1⟩ := cross2_of_cycBetween hk2_nz hw2_nz hk1_nz hcyc hcr21
    have hnw1 : w₂ ≠ k₁ := fun h => by subst h; rw [inArc_irrefl_right] at hw2_in; exact Bool.false_ne_true hw2_in
    have hnw2 : w₂ ≠ k₂ := fun h => by subst h; rw [inArc_irrefl_left] at hw2_in; exact Bool.false_ne_true hw2_in
    have hL_nw1 : L[w₂.1] ≠ L[k₁.1] := fun h => hnw1 (Fin.ext (hL_nd.getElem_inj_iff.mp h))
    have hL_nw2 : L[w₂.1] ≠ L[k₂.1] := fun h => hnw2 (Fin.ext (hL_nd.getElem_inj_iff.mp h))
    obtain ⟨xw, hxwP, hxw_eq⟩ := mem_tightRows_iff.mp hw2_tight
    have hxw_sel : xw ∈ polyhedron (subMat A sel) (subVec b sel) := fun r => hxwP sel[r.1]
    obtain ⟨rw, hrw, hrw_eq⟩ := List.mem_iff_getElem.mp hw2_sel
    have hx_w : A L[w₂.1] ⬝ᵥ x ≤ b L[w₂.1] := by
      have hm : subMat A sel ⟨rw, hrw⟩ ⬝ᵥ x ≤ subVec b sel ⟨rw, hrw⟩ := hx ⟨rw, hrw⟩
      change A sel[rw] ⬝ᵥ x ≤ b sel[rw] at hm; rwa [hrw_eq] at hm
    intro ⟨h1, h2⟩
    exact nonadj_disjoint_of_witness (i := L[k₂.1]) (j := L[k₁.1]) (k := L[w₂.1])
      hnd hL_nw2.symm hL_nw1.symm hcr21 hcr_2w hcr_w1 xw hxwP hxw_eq hx_w ⟨h2, h1⟩
  · obtain ⟨c, hc_ne, heq⟩ := cross2_pos_mul (A L[k₁.1]) (A L[k₂.1]) hk1_nz hk2_nz hcr_zero
    have hc_neg : c < 0 := by
      rcases lt_or_gt_of_ne hc_ne with hn | hp
      · exact hn
      · exfalso; exact tightRows_no_pos_mul ho_strict hbnd hnd hLk1_tight hLk2_tight hLk_ne ⟨c, hp, heq⟩
    have heq' : A L[k₂.1] = (-(-c)) • A L[k₁.1] := by simpa using heq
    exact opp_disjoint ho_strict (neg_pos.mpr hc_neg) heq' x
  · rcases hsep1 with ⟨w₁, hw1_sel, hw1_in⟩
    have hw1_tight : L[w₁.1] ∈ tightRows A b := (hL_mem _).mp (List.getElem_mem w₁.2)
    have hw1_nz : A L[w₁.1] ≠ 0 := tightRows_ne_zero ho_strict hw1_tight
    have hcyc := cycBetween_of_inArc hL_pw hne hw1_in
    obtain ⟨hcr_1w, hcr_w2⟩ := cross2_of_cycBetween hk1_nz hw1_nz hk2_nz hcyc hcr_pos
    have hnw1 : w₁ ≠ k₁ := fun h => by subst h; rw [inArc_irrefl_left] at hw1_in; exact Bool.false_ne_true hw1_in
    have hnw2 : w₁ ≠ k₂ := fun h => by subst h; rw [inArc_irrefl_right] at hw1_in; exact Bool.false_ne_true hw1_in
    have hL_nw1 : L[w₁.1] ≠ L[k₁.1] := fun h => hnw1 (Fin.ext (hL_nd.getElem_inj_iff.mp h))
    have hL_nw2 : L[w₁.1] ≠ L[k₂.1] := fun h => hnw2 (Fin.ext (hL_nd.getElem_inj_iff.mp h))
    obtain ⟨xw, hxwP, hxw_eq⟩ := mem_tightRows_iff.mp hw1_tight
    obtain ⟨rw, hrw, hrw_eq⟩ := List.mem_iff_getElem.mp hw1_sel
    have hx_w : A L[w₁.1] ⬝ᵥ x ≤ b L[w₁.1] := by
      have hm : subMat A sel ⟨rw, hrw⟩ ⬝ᵥ x ≤ subVec b sel ⟨rw, hrw⟩ := hx ⟨rw, hrw⟩
      change A sel[rw] ⬝ᵥ x ≤ b sel[rw] at hm; rwa [hrw_eq] at hm
    exact nonadj_disjoint_of_witness (i := L[k₁.1]) (j := L[k₂.1]) (k := L[w₁.1])
      hnd hL_nw1.symm hL_nw2.symm hcr_pos hcr_1w hcr_w2 xw hxwP hxw_eq hx_w

private def idxRows {m : ℕ} (L : List (Fin m)) (selIdx : List (Fin L.length)) : List (Fin m) :=
  selIdx.map fun p => L[p.1]

private def cycMidChoice (t : ℕ) (p : Fin t × Fin t) : Option (Fin t × (Fin t × Fin t)) :=
  let al := arcList t p.1.1 p.2.1
  if h : 0 < al.length then some (al[al.length / 2]'(Nat.div_lt_self h (by decide)), p) else none

private theorem batch_row_getElem {m : ℕ} {L : List (Fin m)}
    (pws : List (Fin L.length × (Fin L.length × Fin L.length)))
    (i : ℕ) (hi : i < (idxRows L (pws.map Prod.fst)).length)
    (hp : i < pws.length) :
    (idxRows L (pws.map Prod.fst))[i] = L[pws[i].1.1] := by
  simp only [idxRows, List.getElem_map]

/-- **Single Cyclic Halving Round:** Given a cyclically sorted tight-row list `L`,
a current index selection `selIdx` with `K = selIdx.toFinset` satisfying `3 ≤ K.card` and
`ArcGapLe K G`, and a simple concentrated rock polytope over `idxRows L selIdx` at
radius `μ_at s`, adjoining the midpoint of every nonempty arc of `cycPairs K` in one batch raises
the walk bound by at most `1`, maintains all rock invariants at radius `μ_at (s + 1)`, and halves
the cyclic gap bound to `ArcGapLe K' (G / 2)`. -/
theorem batch_halve_round {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (hbnd : IsBoundedPoly (polyhedron A b))
    (o : Fin 2 → ℚ) (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (L : List (Fin m)) (hL_nd : L.Nodup)
    (hL_pw : L.Pairwise (fun i j => angLt (A i) (A j) = true))
    (hL_mem : ∀ i, i ∈ L ↔ i ∈ tightRows A b)
    (M₁ δ_gap : ℚ) (μ_at : ℕ → ℚ) (s G : ℕ)
    (hδ_pos : 0 < δ_gap)
    (hδ_gap : ∀ {k : ℕ} (f : Fin k ↪ Fin m) (u : Fin 2 → ℚ),
      u ∈ (polyhedron (Matrix.of fun r => A (f r)) (fun r => b (f r))).extremePoints ℚ →
      ∀ i : Fin m, (∀ r, f r ≠ i) → b i < A i ⬝ᵥ u → b i + δ_gap ≤ A i ⬝ᵥ u)
    (hμ_s_pos : 0 < μ_at s) (hμ_s1_pos : 0 < μ_at (s + 1))
    (hstep_sched : 4 * (2 : ℚ) * μ_at s ≤ μ_at (s + 1))
    (hμ_4d : 4 * (2 : ℚ) * μ_at s ≤ 1 / (4 * (2 : ℚ)))
    (hμ_2d : ∀ i : Fin m,
      4 * (2 : ℚ) * μ_at s < 2 * (2 : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
    (hC_sched : ∀ i : Fin m,
      (7 * (1 + M₁) ^ 2 * sqNorm (A i) / δ_gap ^ 2 + 1) * (4 * (2 : ℚ) * μ_at s) ^ 2 ≤ μ_at (s + 1) ^ 2)
    (selIdx : List (Fin L.length)) (hsel_nd : selIdx.Nodup) (hK3 : 3 ≤ selIdx.toFinset.card)
    (hgap : ArcGapLe selIdx.toFinset G)
    (a_sel : Fin (idxRows L selIdx).length → ℚ)
    (hbnd_sel : IsBoundedPoly (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
      (subVec b (idxRows L selIdx))))
    (hsimp_sel : IsSimpleHSystem (rockMatrix (subMat A (idxRows L selIdx)) a_sel)
      (rockRhs (subVec b (idxRows L selIdx))))
    (htop_sel : Fin.snoc o 1 ∈ (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
      (subVec b (idxRows L selIdx))).extremePoints ℚ)
    (hz_sel : ∀ v ∈ (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
        (subVec b (idxRows L selIdx))).extremePoints ℚ,
      v ≠ Fin.snoc o 1 → v (Fin.last 2) < 1)
    (hconc_sel : ∀ v ∈ (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
        (subVec b (idxRows L selIdx))).extremePoints ℚ,
      v (Fin.last 2) ≠ 0 → v ∈ sqBall (μ_at s) (Fin.snoc o 1))
    (hwalk_sel : ∀ v ∈ (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
        (subVec b (idxRows L selIdx))).extremePoints ℚ,
      v (Fin.last 2) ≠ 0 →
      ∃ p : List (Fin 3 → ℚ),
        IsZIncreasingWalk (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
          (subVec b (idxRows L selIdx))) v (Fin.snoc o 1) p ∧ p.length - 1 ≤ s)
    (hM1_sel : ∀ x ∈ polyhedron (subMat A (idxRows L selIdx))
      (subVec b (idxRows L selIdx)), sqDist x o ≤ M₁)
    (ha_bnd_sel : ∀ r : Fin (idxRows L selIdx).length,
      0 < a_sel r ∧ a_sel r ≤ b (idxRows L selIdx)[r.1] - A (idxRows L selIdx)[r.1] ⬝ᵥ o) :
    ∃ (selIdx' : List (Fin L.length)) (a_sel' : Fin (idxRows L selIdx').length → ℚ),
      selIdx'.Nodup ∧ selIdx.toFinset ⊆ selIdx'.toFinset ∧ 3 ≤ selIdx'.toFinset.card ∧
      ArcGapLe selIdx'.toFinset (G / 2) ∧
      IsBoundedPoly (rockPolyhedron (subMat A (idxRows L selIdx')) a_sel'
        (subVec b (idxRows L selIdx'))) ∧
      IsSimpleHSystem (rockMatrix (subMat A (idxRows L selIdx')) a_sel')
        (rockRhs (subVec b (idxRows L selIdx'))) ∧
      Fin.snoc o 1 ∈ (rockPolyhedron (subMat A (idxRows L selIdx')) a_sel'
        (subVec b (idxRows L selIdx'))).extremePoints ℚ ∧
      (∀ v ∈ (rockPolyhedron (subMat A (idxRows L selIdx')) a_sel'
          (subVec b (idxRows L selIdx'))).extremePoints ℚ,
        v ≠ Fin.snoc o 1 → v (Fin.last 2) < 1) ∧
      (∀ v ∈ (rockPolyhedron (subMat A (idxRows L selIdx')) a_sel'
          (subVec b (idxRows L selIdx'))).extremePoints ℚ,
        v (Fin.last 2) ≠ 0 → v ∈ sqBall (μ_at (s + 1)) (Fin.snoc o 1)) ∧
      (∀ v ∈ (rockPolyhedron (subMat A (idxRows L selIdx')) a_sel'
          (subVec b (idxRows L selIdx'))).extremePoints ℚ,
        v (Fin.last 2) ≠ 0 →
        ∃ p : List (Fin 3 → ℚ),
          IsZIncreasingWalk (rockPolyhedron (subMat A (idxRows L selIdx')) a_sel'
            (subVec b (idxRows L selIdx'))) v (Fin.snoc o 1) p ∧ p.length - 1 ≤ s + 1) ∧
      (∀ x ∈ polyhedron (subMat A (idxRows L selIdx'))
        (subVec b (idxRows L selIdx')), sqDist x o ≤ M₁) ∧
      (∀ r : Fin (idxRows L selIdx').length,
        0 < a_sel' r ∧
        a_sel' r ≤ b (idxRows L selIdx')[r.1] - A (idxRows L selIdx')[r.1] ⬝ᵥ o) := by
  classical
  let K := selIdx.toFinset
  let pairsWithMid := (cycPairs K).filterMap (cycMidChoice L.length)
  let batchIdx : List (Fin L.length) := pairsWithMid.map Prod.fst
  let sel := idxRows L selIdx
  let batch := idxRows L batchIdx
  have hmid_spec : ∀ {k : Fin L.length} {p : Fin L.length × Fin L.length},
      (k, p) ∈ pairsWithMid →
      p ∈ cycPairs K ∧ inArc p.1.1 p.2.1 k.1 = true ∧ k ∉ K ∧
      (arcSet L.length p.1.1 k.1).card ≤ G / 2 ∧ (arcSet L.length k.1 p.2.1).card ≤ G / 2 := by
    intro k p hmem
    obtain ⟨q, hq_mem, hq_eq⟩ := List.mem_filterMap.mp hmem
    dsimp only [cycMidChoice] at hq_eq
    by_cases hpos : 0 < (arcList L.length q.1.1 q.2.1).length
    · rw [dite_pos' hpos] at hq_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hq_eq
      rcases hq_eq with ⟨hk_eq, rfl⟩
      have hab := (cycPairs_props hK3 hq_mem).2.2.1
      have hk_in : inArc q.1.1 q.2.1 k.1 = true := by
        rw [← hk_eq]; exact mem_arcList_iff.mp (List.getElem_mem _)
      have hk_nK : k ∉ K := fun hkK => by
        have hfalse := (cycPairs_props hK3 hq_mem).2.2.2 k hkK
        exact Bool.noConfusion (hk_in.symm.trans hfalse)
      have hne_arc : (arcSet L.length q.1.1 q.2.1).Nonempty := ⟨k, mem_arcSet_iff.mpr hk_in⟩
      obtain ⟨hl, hr⟩ := arcSet_split_card hab hne_arc
      have hgap_q : (arcSet L.length q.1.1 q.2.1).card ≤ G := hgap q hq_mem
      have hk_split : (arcList L.length q.1.1 q.2.1)[(arcList L.length q.1.1 q.2.1).length / 2]'(
          Nat.div_lt_self (arcList_length_eq ▸ hne_arc.card_pos) (by decide)) = k := hk_eq
      exact ⟨hq_mem, hk_in, hk_nK,
        le_trans (hk_split ▸ hl) (Nat.div_le_div_right hgap_q),
        le_trans (hk_split ▸ hr) (Nat.div_le_div_right hgap_q)⟩
    · rw [dite_neg' hpos] at hq_eq; cases hq_eq
  have hpairs_pw : pairsWithMid.Pairwise (fun x y => x.1 ≠ y.1 ∧ x.2 ≠ y.2) := by
    refine list_pairwise_mem_filterMap (cycPairs K) (cycPairs_nodup K) (cycMidChoice L.length) _
      fun {a₁ a₂ b₁ b₂} ha1 ha2 hab hx hy => ?_
    dsimp only [cycMidChoice] at hx hy
    by_cases h1 : 0 < (arcList L.length a₁.1.1 a₁.2.1).length <;>
      by_cases h2 : 0 < (arcList L.length a₂.1.1 a₂.2.1).length
    · rw [dite_pos' h1] at hx; rw [dite_pos' h2] at hy
      simp only [Option.some.injEq] at hx hy; subst hx; subst hy
      have hx_in : inArc a₁.1.1 a₁.2.1
          ((arcList L.length a₁.1.1 a₁.2.1)[(arcList L.length a₁.1.1 a₁.2.1).length / 2]'(
            Nat.div_lt_self h1 (by decide))).1 = true := mem_arcList_iff.mp (List.getElem_mem _)
      have hy_in : inArc a₂.1.1 a₂.2.1
          ((arcList L.length a₂.1.1 a₂.2.1)[(arcList L.length a₂.1.1 a₂.2.1).length / 2]'(
            Nat.div_lt_self h2 (by decide))).1 = true := mem_arcList_iff.mp (List.getElem_mem _)
      exact ⟨(pair_inArc_sep hK3 ha1 ha2 hab hx_in hy_in).1, hab⟩
    · rw [dite_neg' h2] at hy; cases hy
    · rw [dite_neg' h1] at hx; cases hx
    · rw [dite_neg' h1] at hx; cases hx
  have hbatchIdx_nd : batchIdx.Nodup :=
    List.nodup_iff_pairwise_ne.mpr (hpairs_pw.map Prod.fst fun _ _ h => h.1)
  have hdisjIdx : ∀ k ∈ batchIdx, k ∉ selIdx := fun k hk hks => by
    obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hk
    exact (hmid_spec hkp).2.2.1 (List.mem_toFinset.mpr hks)
  have hL_inj : Function.Injective (fun p : Fin L.length => L[p.1]) := fun u v huv =>
    Fin.ext (hL_nd.getElem_inj_iff.mp huv)
  have hsel_map_nd : sel.Nodup := hsel_nd.map hL_inj
  have hbatch_map_nd : batch.Nodup := hbatchIdx_nd.map hL_inj
  have hdisj_map : ∀ x ∈ batch, x ∉ sel := fun x hx hs => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp hs
    exact hdisjIdx u hu ((hL_inj heq.symm) ▸ hv)
  have hfacets : PairwiseDisjointFacets (subMat A sel) (subVec b sel) (subMat A batch) (subVec b batch) := by
    intro j₁ j₂ hj x hx
    have hlen_b : batch.length = pairsWithMid.length := by
      dsimp only [batch, idxRows, batchIdx]; rw [List.length_map, List.length_map]
    let km1 := pairsWithMid[j₁.1]'(by omega)
    let km2 := pairsWithMid[j₂.1]'(by omega)
    have hkm1_mem : km1 ∈ pairsWithMid := List.getElem_mem (by omega)
    have hkm2_mem : km2 ∈ pairsWithMid := List.getElem_mem (by omega)
    have hj_ne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hj
    have hpw_j := (List.pairwise_iff_getElem.mp hpairs_pw)
    have hpair_ne : km1.1 ≠ km2.1 ∧ km1.2 ≠ km2.2 := by
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · exact hpw_j j₁.1 j₂.1 (by omega) (by omega) hlt
      · have hsym := hpw_j j₂.1 j₁.1 (by omega) (by omega) hgt; exact ⟨hsym.1.symm, hsym.2.symm⟩
    have h1 := hmid_spec (k := km1.1) (p := km1.2) hkm1_mem
    have h2 := hmid_spec (k := km2.1) (p := km2.2) hkm2_mem
    obtain ⟨_, hsep1, hsep2⟩ := pair_inArc_sep hK3 h1.1 h2.1 hpair_ne.2 h1.2.1 h2.2.1
    have hw1_sel : L[km1.2.2.1] ∈ sel :=
      List.mem_map.mpr ⟨km1.2.2, List.mem_toFinset.mp (cycPairs_props hK3 h1.1).2.1, rfl⟩
    have hw2_sel : L[km2.2.2.1] ∈ sel :=
      List.mem_map.mpr ⟨km2.2.2, List.mem_toFinset.mp (cycPairs_props hK3 h2.1).2.1, rfl⟩
    have hsep_disj := disjoint_facets_by_sep hnd hbnd o ho_strict L hL_nd hL_pw hL_mem sel hpair_ne.1
      ⟨km1.2.2, hw1_sel, hsep1⟩ ⟨km2.2.2, hw2_sel, hsep2⟩ x hx
    have hrow1 : subMat A batch j₁ = A L[km1.1.1] :=
      congrArg A (batch_row_getElem pairsWithMid j₁.1 j₁.2 (by omega))
    have hrow2 : subMat A batch j₂ = A L[km2.1.1] :=
      congrArg A (batch_row_getElem pairsWithMid j₂.1 j₂.2 (by omega))
    have hrhs1 : subVec b batch j₁ = b L[km1.1.1] :=
      congrArg b (batch_row_getElem pairsWithMid j₁.1 j₁.2 (by omega))
    have hrhs2 : subVec b batch j₂ = b L[km2.1.1] :=
      congrArg b (batch_row_getElem pairsWithMid j₂.1 j₂.2 (by omega))
    rw [hrow1, hrow2, hrhs1, hrhs2]; exact hsep_disj
  obtain ⟨a', hbnd', hsimp', htop', hz', hconc', hwalk', hM1', ha_bnd'⟩ :=
    rock_append_batch_indices (by omega : 1 ≤ 2) A b hnd o M₁ δ_gap μ_at s s ho_strict hδ_pos hδ_gap
      hμ_s_pos hμ_s1_pos hstep_sched hμ_4d hμ_2d hC_sched sel batch hsel_map_nd hbatch_map_nd hdisj_map
      a_sel hbnd_sel hsimp_sel htop_sel hz_sel hconc_sel hwalk_sel hM1_sel ha_bnd_sel hfacets
  let selIdx' := selIdx ++ batchIdx
  have hselIdx'_nd : selIdx'.Nodup := List.nodup_append.mpr ⟨hsel_nd, hbatchIdx_nd, fun x hx y hy heq =>
    absurd (heq ▸ hx) (hdisjIdx y hy)⟩
  have hmap_eq : idxRows L selIdx' = sel ++ batch := by
    dsimp only [idxRows, selIdx', sel, batch]; rw [List.map_append]
  have hK_sub : selIdx.toFinset ⊆ selIdx'.toFinset := fun z hz =>
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hz))
  have hK'3 : 3 ≤ selIdx'.toFinset.card := le_trans hK3 (Finset.card_le_card hK_sub)
  have hgap' : ArcGapLe selIdx'.toFinset (G / 2) := by
    intro uv huv
    obtain ⟨huK', hvK', huv_ne, hnoK'⟩ := cycPairs_props hK'3 huv
    have hnoK : ∀ z ∈ K, inArc uv.1.1 uv.2.1 z.1 = false := fun z hz => hnoK' z (hK_sub hz)
    have hmem_case : ∀ w ∈ selIdx'.toFinset, w ∈ K ∨ ∃ p ∈ cycPairs K, (w, p) ∈ pairsWithMid := fun w hw => by
      rcases List.mem_append.mp (List.mem_toFinset.mp hw) with hw1 | hw2
      · exact Or.inl (List.mem_toFinset.mpr hw1)
      · obtain ⟨kp, hkp, rfl⟩ := List.mem_map.mp hw2
        exact Or.inr ⟨kp.2, (hmid_spec hkp).1, hkp⟩
    obtain ⟨hSame, hLeft, hRight⟩ := inArc_not_of_outside hK3 huv_ne hnoK
    rcases hmem_case uv.1 huK' with huK | ⟨p1, hp1, hkp1⟩ <;>
      rcases hmem_case uv.2 hvK' with hvK | ⟨p2, hp2, hkp2⟩
    · have hp_uv := hSame ⟨huK, hvK⟩
      have hemp : arcSet L.length uv.1.1 uv.2.1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw; rw [mem_arcSet_iff] at hw
        have hpos : 0 < (arcList L.length uv.1.1 uv.2.1).length := by
          rw [arcList_length_eq]; exact Finset.card_pos.mpr ⟨w, mem_arcSet_iff.mpr hw⟩
        let mw := (arcList L.length uv.1.1 uv.2.1)[(arcList L.length uv.1.1 uv.2.1).length / 2]'(
          Nat.div_lt_self hpos (by decide))
        have hmw_mem : (mw, uv) ∈ pairsWithMid := by
          refine List.mem_filterMap.mpr ⟨uv, hp_uv, ?_⟩
          dsimp only [cycMidChoice]; rw [dite_pos' hpos]
        have hmw_K' : mw ∈ selIdx'.toFinset := List.mem_toFinset.mpr (List.mem_append_right _
          (List.mem_map.mpr ⟨(mw, uv), hmw_mem, rfl⟩))
        have hmw_arc := (hmid_spec hmw_mem).2.1
        have hfalse := hnoK' mw hmw_K'; rw [hmw_arc] at hfalse; exact Bool.noConfusion hfalse
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hu_eq := hRight p2 hp2 (hmid_spec hkp2).2.1 huK
      rw [hu_eq]; exact (hmid_spec hkp2).2.2.2.1
    · have hv_eq := hLeft p1 hp1 (hmid_spec hkp1).2.1 hvK
      rw [hv_eq]; exact (hmid_spec hkp1).2.2.2.2
    · exfalso
      by_cases hp12 : p1 = p2
      · subst hp12
        obtain ⟨q1, _, hq1⟩ := List.mem_filterMap.mp hkp1
        obtain ⟨q2, _, hq2⟩ := List.mem_filterMap.mp hkp2
        dsimp only [cycMidChoice] at hq1 hq2
        by_cases ha1 : 0 < (arcList L.length q1.1.1 q1.2.1).length <;>
          by_cases ha2 : 0 < (arcList L.length q2.1.1 q2.2.1).length
        · rw [dite_pos' ha1] at hq1; rw [dite_pos' ha2] at hq2
          simp only [Option.some.injEq, Prod.mk.injEq] at hq1 hq2
          rcases hq1 with ⟨h1', hq1p⟩
          rcases hq2 with ⟨h2', hq2p⟩
          cases hq1p; cases hq2p; exact huv_ne (h1'.symm.trans h2')
        · rw [dite_neg' ha2] at hq2; cases hq2
        · rw [dite_neg' ha1] at hq1; cases hq1
        · rw [dite_neg' ha1] at hq1; cases hq1
      · exact Bool.noConfusion
          ((pair_inArc_sep hK3 hp1 hp2 hp12 (hmid_spec hkp1).2.1 (hmid_spec hkp2).2.1).2.1.symm.trans
            (hnoK p1.2 (cycPairs_props hK3 hp1).2.1))
  let eMap : Fin (sel ++ batch).length ≃ Fin (idxRows L selIdx').length :=
    finCongr (congrArg List.length hmap_eq.symm)
  let a_out : Fin (idxRows L selIdx').length → ℚ := fun r => a' (eMap.symm r)
  have hA_out : (Matrix.of fun r => subMat A (idxRows L selIdx') (eMap r)) =
      subMat A (sel ++ batch) := by
    ext r c; exact congrArg (fun idx => A idx c) (getElem_of_list_eq hmap_eq (eMap r).2)
  have hb_out : (fun r => subVec b (idxRows L selIdx') (eMap r)) = subVec b (sel ++ batch) :=
    funext fun r => congrArg b (getElem_of_list_eq hmap_eq (eMap r).2)
  have ha_out : (fun r => a_out (eMap r)) = a' := funext fun r => by
    dsimp only [a_out]; rw [eMap.symm_apply_apply]
  have hQ_out : rockPolyhedron (subMat A (idxRows L selIdx')) a_out
      (subVec b (idxRows L selIdx')) =
      rockPolyhedron (subMat A (sel ++ batch)) a' (subVec b (sel ++ batch)) := by
    rw [← rockPolyhedron_reindex eMap _ a_out _, hA_out, ha_out, hb_out]
  refine ⟨selIdx', a_out, hselIdx'_nd, hK_sub, hK'3, hgap',
    hQ_out ▸ hbnd',
    isSimpleHSystem_rock_reindex eMap _ a_out _ (by rw [hA_out, ha_out, hb_out]; exact hsimp'),
    hQ_out ▸ htop',
    fun v hv hne => hz' v (hQ_out ▸ hv) hne,
    fun v hv hzn => hconc' v (hQ_out ▸ hv) hzn,
    fun v hv hzn => let ⟨p, hp, hlen⟩ := hwalk' v (hQ_out ▸ hv) hzn; ⟨p, hQ_out.symm ▸ hp, hlen⟩,
    fun x hx => hM1' x (fun r => by
      have hm := hx (eMap r)
      change subMat A (idxRows L selIdx') (eMap r) ⬝ᵥ x ≤
        subVec b (idxRows L selIdx') (eMap r) at hm
      have hrA : subMat A (idxRows L selIdx') (eMap r) = subMat A (sel ++ batch) r :=
        funext fun c => congrArg (fun idx => A idx c) (getElem_of_list_eq hmap_eq (eMap r).2)
      have hrb : subVec b (idxRows L selIdx') (eMap r) = subVec b (sel ++ batch) r :=
        congrArg b (getElem_of_list_eq hmap_eq (eMap r).2)
      rwa [hrA, hrb] at hm),
    fun r => by
      have hget : (idxRows L selIdx')[r.1] = (sel ++ batch)[(eMap.symm r).1] :=
        getElem_of_list_eq hmap_eq r.2
      have hraw := ha_bnd' (eMap.symm r)
      dsimp only [a_out]
      rwa [← hget] at hraw⟩

private theorem theorem3_1_eq3 {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (hm_ge3 : 3 ≤ m) (hm_pos : 0 < m)
    (o : Fin 2 → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (L : List (Fin m)) (hL_nd : L.Nodup) (hL_mem : ∀ i, i ∈ L ↔ i ∈ tightRows A b)
    (hL_cyc : ∀ i : Fin L.length,
      0 < cross2 (A L[i.1]) (A (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))))
    (ht3_eq : L.length = 3) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧
      IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * Nat.log 2 (m - 2) + 4) := by
  classical
  let I3 : Finset (Fin m) := {L[0], L[1], L[2]}
  have hbnd_I3_set : IsBoundedPoly {x : Fin 2 → ℚ | ∀ i ∈ I3, A i ⬝ᵥ x ≤ b i} := by
    have h01 := hL_cyc ⟨0, by omega⟩; have h12 := hL_cyc ⟨1, by omega⟩; have h20 := hL_cyc ⟨2, by omega⟩
    simp only [ht3_eq, Nat.mod_eq_of_lt (by omega : 0 + 1 < 3),
      Nat.mod_eq_of_lt (by omega : 1 + 1 < 3), Nat.mod_self] at h01 h12 h20
    obtain ⟨R, hR⟩ := bounded_of_cyc_pos3 h01 h12 h20
    exact ⟨R, fun x hx => hR x ⟨hx _ (by simp [I3]), hx _ (by simp [I3]), hx _ (by simp [I3])⟩⟩
  obtain ⟨M₁, δ_gap, μ_top, stepFactor, μ_at, _, hM1_I, hδ_pos, hδ_gap, _, hμ_top_eps, hμ_top_4d,
    hμ_top_2d, _, hμ_at_pos, hμ_at_le_top, hC_sched, hstep_sched⟩ :=
    rock_radius_schedule (by omega : 1 ≤ 2) hm_pos A b hnd I3 hbnd_I3_set o ϵ hϵ ho_strict (m + 1)
  let baseRows : List (Fin m) := [L[0], L[1], L[2]]
  have hbase_nd : baseRows.Nodup := by
    have h01 : L[0] ≠ L[1] := hL_nd.getElem_inj_iff.ne.mpr (by decide)
    have h02 : L[0] ≠ L[2] := hL_nd.getElem_inj_iff.ne.mpr (by decide)
    have h12 : L[1] ≠ L[2] := hL_nd.getElem_inj_iff.ne.mpr (by decide)
    exact List.nodup_cons.mpr ⟨by simp [h01, h02],
      List.nodup_cons.mpr ⟨by simp [h12], List.nodup_singleton _⟩⟩
  have hcov : ∀ i : Fin m, i ∈ tightRows A b → i ∈ baseRows := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem i).mpr hi)
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [baseRows]
  have hsub_I3 : ∀ x ∈ polyhedron (subMat A baseRows) (subVec b baseRows), ∀ i ∈ I3, A i ⬝ᵥ x ≤ b i := by
    intro x hx i hi; simp only [I3, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hx ⟨0, by simp [baseRows]⟩
    · exact hx ⟨1, by simp [baseRows]⟩
    · exact hx ⟨2, by simp [baseRows]⟩
  have hbnd0 : IsBoundedPoly (polyhedron (subMat A baseRows) (subVec b baseRows)) := by
    rcases hbnd_I3_set with ⟨R, hR⟩; exact ⟨R, fun x hx => hR x (hsub_I3 x hx)⟩
  obtain ⟨hb, hs', htop, hz, hconc, hwalk, _, ha_bnd⟩ :=
    rock_init_simplex_rows (by omega : 1 ≤ 2) A b o M₁ (μ_at 0) ho_strict (hμ_at_pos 0) baseRows rfl
      hbnd0 (fun x hx => hM1_I x (hsub_I3 x hx))
  obtain ⟨a, hsp, hcs, hd0⟩ := rock_finish_with_extra A b o ϵ hϵ hball ho_strict μ_top μ_at 0 0
    (hμ_at_pos 0) (hμ_at_le_top 1 (by omega)) (hμ_at_le_top 0 (by omega)) (hstep_sched 0)
    hμ_top_eps hμ_top_4d hμ_top_2d baseRows hbase_nd hcov _ hb hs' htop hz hconc hwalk ha_bnd
  exact ⟨a, hsp, hcs, polyDiamLe_mono (by omega : 2 * (0 + 1) ≤ 2 * Nat.log 2 (m - 2) + 4) hd0⟩

private theorem theorem3_1_ge5 {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (hbnd_P : IsBoundedPoly (polyhedron A b))
    (hm_ge3 : 3 ≤ m) (hm_pos : 0 < m)
    (o : Fin 2 → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (L : List (Fin m)) (hL_nd : L.Nodup) (hL_pw : L.Pairwise (fun i j => angLt (A i) (A j) = true))
    (hL_mem : ∀ i, i ∈ L ↔ i ∈ tightRows A b) (ht_le_m : L.length ≤ m)
    (hL_cyc : ∀ i : Fin L.length,
      0 < cross2 (A L[i.1]) (A (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)))))
    (ht5 : 5 ≤ L.length) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧
      IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * Nat.log 2 (m - 2) + 4) := by
  classical
  obtain ⟨p0, p1, p2, hp0, hp1, hp2, hp01, hp12, h01, h12, h20⟩ :=
    exists_simplex3_of_ge5 L ht5 hL_pw (fun i hi => tightRows_ne_zero ho_strict ((hL_mem i).mp hi)) hL_cyc
  let I3 : Finset (Fin m) := {L[p0], L[p1], L[p2]}
  have hbnd_I3_set : IsBoundedPoly {x : Fin 2 → ℚ | ∀ i ∈ I3, A i ⬝ᵥ x ≤ b i} := by
    obtain ⟨R, hR⟩ := bounded_of_cyc_pos3 h01 h12 h20
    exact ⟨R, fun x hx => hR x ⟨hx _ (by simp [I3]), hx _ (by simp [I3]), hx _ (by simp [I3])⟩⟩
  obtain ⟨M₁, δ_gap, μ_top, stepFactor, μ_at, _, hM1_I, hδ_pos, hδ_gap, _, hμ_top_eps, hμ_top_4d,
    hμ_top_2d, _, hμ_at_pos, hμ_at_le_top, hC_sched, hstep_sched⟩ :=
    rock_radius_schedule (by omega : 1 ≤ 2) hm_pos A b hnd I3 hbnd_I3_set o ϵ hϵ ho_strict (m + 1)
  let selIdx0 : List (Fin L.length) := [⟨p0, hp0⟩, ⟨p1, hp1⟩, ⟨p2, hp2⟩]
  have hsel0_nd : selIdx0.Nodup := by
    have e01 : (⟨p0, hp0⟩ : Fin L.length) ≠ ⟨p1, hp1⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have e02 : (⟨p0, hp0⟩ : Fin L.length) ≠ ⟨p2, hp2⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have e12 : (⟨p1, hp1⟩ : Fin L.length) ≠ ⟨p2, hp2⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    exact List.nodup_cons.mpr ⟨by simp [e01, e02],
      List.nodup_cons.mpr ⟨by simp [e12], List.nodup_singleton _⟩⟩
  have hK0_card : selIdx0.toFinset.card = 3 := by
    rw [List.toFinset_card_of_nodup hsel0_nd]; rfl
  have hgap0 : ArcGapLe selIdx0.toFinset (L.length - 3) := by
    intro q hq
    have hno := (cycPairs_props (by omega : 3 ≤ selIdx0.toFinset.card) hq).2.2.2
    have hsub : arcSet L.length q.1.1 q.2.1 ⊆ Finset.univ \ selIdx0.toFinset := fun z hz =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzK => by
        have := hno z hzK; exact Bool.noConfusion ((mem_arcSet_iff.mp hz).symm.trans this)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hK0_card] at hc
    exact hc
  let sel0 := idxRows L selIdx0
  have hsub_I3 : ∀ x ∈ polyhedron (subMat A sel0) (subVec b sel0), ∀ i ∈ I3, A i ⬝ᵥ x ≤ b i := by
    intro x hx i hi; simp only [I3, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hx ⟨0, by simp [sel0, idxRows, selIdx0]⟩
    · exact hx ⟨1, by simp [sel0, idxRows, selIdx0]⟩
    · exact hx ⟨2, by simp [sel0, idxRows, selIdx0]⟩
  have hbnd0 : IsBoundedPoly (polyhedron (subMat A sel0) (subVec b sel0)) := by
    rcases hbnd_I3_set with ⟨R, hR⟩; exact ⟨R, fun x hx => hR x (hsub_I3 x hx)⟩
  obtain ⟨hb0, hs0, htop0, hz0, hconc0, hwalk0, hM1_0, ha_bnd0⟩ :=
    rock_init_simplex_rows (by omega : 1 ≤ 2) A b o M₁ (μ_at 0) ho_strict (hμ_at_pos 0)
      sel0 (by simp [sel0, idxRows, selIdx0]) hbnd0 (fun x hx => hM1_I x (hsub_I3 x hx))
  let rounds := Nat.log 2 (L.length - 3) + 1
  have hrounds_le : rounds ≤ m := by
    have := Nat.log_le_self 2 (L.length - 3); omega
  have hloop : ∀ k : ℕ, k ≤ rounds →
      ∃ (selIdx : List (Fin L.length)) (a_sel : Fin (idxRows L selIdx).length → ℚ),
        selIdx.Nodup ∧ 3 ≤ selIdx.toFinset.card ∧
        ArcGapLe selIdx.toFinset ((fun x => x / 2)^[k] (L.length - 3)) ∧
        IsBoundedPoly (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
          (subVec b (idxRows L selIdx))) ∧
        IsSimpleHSystem (rockMatrix (subMat A (idxRows L selIdx)) a_sel)
          (rockRhs (subVec b (idxRows L selIdx))) ∧
        Fin.snoc o 1 ∈ (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
          (subVec b (idxRows L selIdx))).extremePoints ℚ ∧
        (∀ v ∈ (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
            (subVec b (idxRows L selIdx))).extremePoints ℚ,
          v ≠ Fin.snoc o 1 → v (Fin.last 2) < 1) ∧
        (∀ v ∈ (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
            (subVec b (idxRows L selIdx))).extremePoints ℚ,
          v (Fin.last 2) ≠ 0 → v ∈ sqBall (μ_at k) (Fin.snoc o 1)) ∧
        (∀ v ∈ (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
            (subVec b (idxRows L selIdx))).extremePoints ℚ,
          v (Fin.last 2) ≠ 0 →
          ∃ p : List (Fin 3 → ℚ),
            IsZIncreasingWalk (rockPolyhedron (subMat A (idxRows L selIdx)) a_sel
              (subVec b (idxRows L selIdx))) v (Fin.snoc o 1) p ∧ p.length - 1 ≤ k) ∧
        (∀ x ∈ polyhedron (subMat A (idxRows L selIdx))
          (subVec b (idxRows L selIdx)), sqDist x o ≤ M₁) ∧
        (∀ r : Fin (idxRows L selIdx).length,
          0 < a_sel r ∧ a_sel r ≤ b (idxRows L selIdx)[r.1] -
            A (idxRows L selIdx)[r.1] ⬝ᵥ o) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨selIdx0, _, hsel0_nd, by omega, hgap0, hb0, hs0, htop0, hz0, hconc0, hwalk0, hM1_0, ha_bnd0⟩
    | succ k ih =>
      intro hk1
      obtain ⟨sI, aI, hsI_nd, hK3I, hgapI, hbI, hsI, htopI, hzI, hconcI, hwalkI, hM1I, ha_bndI⟩ :=
        ih (by omega)
      have hks1 : k + 1 ≤ m + 1 := by omega
      obtain ⟨sI', aI', hsI'_nd, _, hK3I', hgapI', hbI', hsI', htopI', hzI', hconcI', hwalkI', hM1I', ha_bndI'⟩ :=
        batch_halve_round A b hnd hbnd_P o ho_strict L hL_nd hL_pw hL_mem M₁ δ_gap μ_at
          k ((fun x => x / 2)^[k] (L.length - 3)) hδ_pos hδ_gap (hμ_at_pos k) (hμ_at_pos (k + 1))
          (hstep_sched k) (le_trans (hstep_sched k) (le_trans (hμ_at_le_top (k + 1) hks1) hμ_top_4d))
          (fun i => lt_of_le_of_lt (le_trans (hstep_sched k) (hμ_at_le_top (k + 1) hks1)) (hμ_top_2d i))
          (hC_sched k) sI hsI_nd hK3I hgapI aI hbI hsI htopI hzI hconcI hwalkI hM1I ha_bndI
      refine ⟨sI', aI', hsI'_nd, hK3I', ?_, hbI', hsI', htopI', hzI', hconcI', hwalkI', hM1I', ha_bndI'⟩
      rw [Function.iterate_succ_apply']; exact hgapI'
  obtain ⟨sIf, af, hsIf_nd, hK3f, hgapf, hbf, hsf, htopf, hzf, hconcf, hwalkf, _, ha_bndf⟩ :=
    hloop rounds le_rfl
  have hzero : (fun x => x / 2)^[rounds] (L.length - 3) = 0 :=
    iterate_div_two_eq_zero_of_lt_pow rounds (L.length - 3)
      (Nat.lt_pow_succ_log_self one_lt_two (L.length - 3))
  have hKuniv : sIf.toFinset = Finset.univ := k_eq_univ_of_arcGapLe_zero hK3f (hzero ▸ hgapf)
  have hL_inj : Function.Injective (fun p : Fin L.length => L[p.1]) := fun u v huv =>
    Fin.ext (hL_nd.getElem_inj_iff.mp huv)
  have hcov : ∀ i : Fin m, i ∈ tightRows A b → i ∈ idxRows L sIf := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem i).mpr hi)
    exact List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_toFinset.mp (hKuniv ▸ Finset.mem_univ _), rfl⟩
  obtain ⟨a, hsp, hcs, hdf⟩ := rock_finish_with_extra A b o ϵ hϵ hball ho_strict μ_top μ_at rounds rounds
    (hμ_at_pos rounds) (hμ_at_le_top (rounds + 1) (by omega)) (hμ_at_le_top rounds (by omega))
    (hstep_sched rounds) hμ_top_eps hμ_top_4d hμ_top_2d (idxRows L sIf) (hsIf_nd.map hL_inj)
    hcov af hbf hsf htopf hzf hconcf hwalkf ha_bndf
  have hlog : Nat.log 2 (L.length - 3) ≤ Nat.log 2 (m - 2) := Nat.log_mono_right (by omega)
  have hdiam_le : 2 * (rounds + 1) ≤ 2 * Nat.log 2 (m - 2) + 4 := by
    dsimp only [rounds]; omega
  exact ⟨a, hsp, hcs, polyDiamLe_mono hdiam_le hdf⟩

private theorem theorem3_1_eq4_le5 {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b)
    (hm4 : 4 ≤ m) (hm5 : m ≤ 5)
    (o : Fin 2 → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (L : List (Fin m)) (hL_nd : L.Nodup) (hL_mem : ∀ i, i ∈ L ↔ i ∈ tightRows A b)
    (M₁ δ_gap μ_top : ℚ) (μ_at : ℕ → ℚ)
    (hδ_pos : 0 < δ_gap)
    (hδ_gap : ∀ {k : ℕ} (f : Fin k ↪ Fin m) (u : Fin 2 → ℚ),
      u ∈ (polyhedron (Matrix.of fun r => A (f r)) (fun r => b (f r))).extremePoints ℚ →
      ∀ i : Fin m, (∀ r, f r ≠ i) → b i < A i ⬝ᵥ u → b i + δ_gap ≤ A i ⬝ᵥ u)
    (hμ_top_eps : μ_top ≤ ϵ) (hμ_top_4d : μ_top ≤ 1 / (4 * (2 : ℚ)))
    (hμ_top_2d : ∀ i : Fin m, μ_top < 2 * (2 : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
    (hμ_at_pos : ∀ s, 0 < μ_at s) (hμ_at_le_top : ∀ s, s ≤ m + 1 → μ_at s ≤ μ_top)
    (hC_sched : ∀ s (i : Fin m),
      (7 * (1 + M₁) ^ 2 * sqNorm (A i) / δ_gap ^ 2 + 1) * (4 * (2 : ℚ) * μ_at s) ^ 2 ≤ μ_at (s + 1) ^ 2)
    (hstep_sched : ∀ s, 4 * (2 : ℚ) * μ_at s ≤ μ_at (s + 1))
    (selI : List (Fin m)) (hselI_nd : selI.Nodup) (hselI_len : selI.length = 3)
    (h_inv0 : RockListInv A b o M₁ μ_at selI 0) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧
      IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * Nat.log 2 (m - 2) + 4) := by
  classical
  obtain ⟨_, hb0, hs0, htop0, hz0, hconc0, hwalk0, hM1_0, ha_bnd0⟩ := h_inv0
  let missing : List (Fin m) := L.filter fun i => decide (i ∉ selI)
  have hmiss_nd : missing.Nodup := hL_nd.filter _
  have hdisj_m : ∀ x ∈ missing, x ∉ selI := fun x hx =>
    decide_eq_true_eq.mp (List.mem_filter.mp hx).2
  have hmiss_len : missing.length ≤ m - 3 := by
    have hdisj_set : Disjoint selI.toFinset missing.toFinset := Finset.disjoint_left.mpr fun x hx hm =>
      hdisj_m x (List.mem_toFinset.mp hm) (List.mem_toFinset.mp hx)
    have hcard_un := Finset.card_union_of_disjoint hdisj_set
    have hle_univ : (selI.toFinset ∪ missing.toFinset).card ≤ m := by
      simpa using Finset.card_le_univ (selI.toFinset ∪ missing.toFinset)
    rw [List.toFinset_card_of_nodup hselI_nd, List.toFinset_card_of_nodup hmiss_nd, hselI_len] at hcard_un
    omega
  have h_seq_inv :=
    rock_append_list_seq (by omega : 1 ≤ 2) A b hnd o M₁ δ_gap μ_at (m + 1) ho_strict hδ_pos hδ_gap
      hμ_at_pos hstep_sched (fun s hs => le_trans (hμ_at_le_top s hs) hμ_top_4d)
      (fun s hs i => lt_of_le_of_lt (hμ_at_le_top s hs) (hμ_top_2d i)) (fun s i => hC_sched s i)
      missing selI 0 hmiss_nd hselI_nd hdisj_m (by omega) _ hb0 hs0 htop0 hz0 hconc0 hwalk0 hM1_0 ha_bnd0
  dsimp only [RockListInv] at h_seq_inv
  obtain ⟨af, hbf, hsf, htopf, hzf, hconcf, hwalkf, _, ha_bndf⟩ := h_seq_inv
  have hbase_nd : (selI ++ missing).Nodup := List.nodup_append.mpr ⟨hselI_nd, hmiss_nd, fun x hx y hy heq =>
    absurd (heq ▸ hx) (hdisj_m y hy)⟩
  have hcov : ∀ i : Fin m, i ∈ tightRows A b → i ∈ selI ++ missing := fun i hi => by
    have hiL : i ∈ L := (hL_mem i).mpr hi
    by_cases his : i ∈ selI
    · exact List.mem_append_left _ his
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hiL, decide_eq_true his⟩)
  obtain ⟨a, hsp, hcs, hdf⟩ := rock_finish_with_extra A b o ϵ hϵ hball ho_strict μ_top μ_at
    (0 + missing.length) (0 + missing.length) (hμ_at_pos _)
    (hμ_at_le_top _ (by omega)) (hμ_at_le_top _ (by omega)) (hstep_sched _)
    hμ_top_eps hμ_top_4d hμ_top_2d (selI ++ missing) hbase_nd hcov af hbf hsf htopf hzf hconcf hwalkf ha_bndf
  have hlog1 : 1 ≤ Nat.log 2 (m - 2) := Nat.log_pos (by decide) (by omega)
  have hdiam_le : 2 * (0 + missing.length + 1) ≤ 2 * Nat.log 2 (m - 2) + 4 := by omega
  exact ⟨a, hsp, hcs, polyDiamLe_mono hdiam_le hdf⟩

private theorem theorem3_1_eq4_ge6 {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (hbnd_P : IsBoundedPoly (polyhedron A b))
    (hm6 : 6 ≤ m)
    (o : Fin 2 → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (L : List (Fin m)) (hL_nd : L.Nodup) (hL_pw : L.Pairwise (fun i j => angLt (A i) (A j) = true))
    (hL_mem : ∀ i, i ∈ L ↔ i ∈ tightRows A b) (ht4 : L.length = 4)
    (M₁ δ_gap μ_top : ℚ) (μ_at : ℕ → ℚ)
    (hδ_pos : 0 < δ_gap)
    (hδ_gap : ∀ {k : ℕ} (f : Fin k ↪ Fin m) (u : Fin 2 → ℚ),
      u ∈ (polyhedron (Matrix.of fun r => A (f r)) (fun r => b (f r))).extremePoints ℚ →
      ∀ i : Fin m, (∀ r, f r ≠ i) → b i < A i ⬝ᵥ u → b i + δ_gap ≤ A i ⬝ᵥ u)
    (hμ_top_eps : μ_top ≤ ϵ) (hμ_top_4d : μ_top ≤ 1 / (4 * (2 : ℚ)))
    (hμ_top_2d : ∀ i : Fin m, μ_top < 2 * (2 : ℚ) * (b i - A i ⬝ᵥ o) / (l1Norm (A i) + (b i - A i ⬝ᵥ o)))
    (hμ_at_pos : ∀ s, 0 < μ_at s) (hμ_at_le_top : ∀ s, s ≤ m + 1 → μ_at s ≤ μ_top)
    (hC_sched : ∀ s (i : Fin m),
      (7 * (1 + M₁) ^ 2 * sqNorm (A i) / δ_gap ^ 2 + 1) * (4 * (2 : ℚ) * μ_at s) ^ 2 ≤ μ_at (s + 1) ^ 2)
    (hstep_sched : ∀ s, 4 * (2 : ℚ) * μ_at s ≤ μ_at (s + 1))
    (selI : List (Fin m)) (hselI_nd : selI.Nodup)
    (h_inv0 : RockListInv A b o M₁ μ_at selI 0) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧
      IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * Nat.log 2 (m - 2) + 4) := by
  classical
  obtain ⟨_, hb0, hs0, htop0, hz0, hconc0, hwalk0, hM1_0, ha_bnd0⟩ := h_inv0
  let L0 := L[0]'(by omega)
  let L1 := L[1]'(by omega)
  let L2 := L[2]'(by omega)
  let L3 := L[3]'(by omega)
  have h13_ne : L1 ≠ L3 := hL_nd.getElem_inj_iff.ne.mpr (by decide)
  obtain ⟨midPair, hmid_nd, hdisj1, hmid_len, hmid_mem⟩ :
      ∃ midPair : List (Fin m), midPair.Nodup ∧ (∀ x ∈ midPair, x ∉ selI) ∧
        midPair.length ≤ 2 ∧ (∀ x, x ∈ midPair ↔ x ∈ ([L1, L3] : List (Fin m)) ∧ x ∉ selI) :=
    ⟨[L1, L3].filter fun i => decide (i ∉ selI),
      (List.nodup_cons.mpr ⟨fun h => h13_ne (List.mem_singleton.mp h), List.nodup_singleton _⟩).filter _,
      fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2,
      le_trans (List.length_filter_le _ _) (by simp),
      fun x => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_eq.to_iff)⟩
  have h_mid_inv :=
    rock_append_list_seq (by omega : 1 ≤ 2) A b hnd o M₁ δ_gap μ_at (m + 1) ho_strict hδ_pos hδ_gap
      hμ_at_pos hstep_sched (fun s hs => le_trans (hμ_at_le_top s hs) hμ_top_4d)
      (fun s hs i => lt_of_le_of_lt (hμ_at_le_top s hs) (hμ_top_2d i)) (fun s i => hC_sched s i)
      midPair selI 0 hmid_nd hselI_nd hdisj1 (by omega) _ hb0 hs0 htop0 hz0 hconc0 hwalk0 hM1_0 ha_bnd0
  have hsel1_nd_raw : (selI ++ midPair).Nodup :=
    List.nodup_append.mpr ⟨hselI_nd, hmid_nd, fun x hx y hy heq => absurd (heq ▸ hx) (hdisj1 y hy)⟩
  obtain ⟨sel1, hsel1_eq, hsel1_nd, h_inv1⟩ :
      ∃ sel1 : List (Fin m), sel1 = selI ++ midPair ∧ sel1.Nodup ∧
        RockListInv A b o M₁ μ_at sel1 (0 + midPair.length) :=
    ⟨selI ++ midPair, rfl, hsel1_nd_raw, h_mid_inv⟩
  dsimp only [RockListInv] at h_inv1
  obtain ⟨a1, hb1, hs1, htop1, hz1, hconc1, hwalk1, hM1_1, ha_bnd1⟩ := h_inv1
  have hL1_sel1 : L1 ∈ sel1 := by
    rw [hsel1_eq]
    by_cases h1 : L1 ∈ selI
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ ((hmid_mem L1).mpr ⟨List.mem_cons_self, h1⟩)
  have hL3_sel1 : L3 ∈ sel1 := by
    rw [hsel1_eq]
    by_cases h3 : L3 ∈ selI
    · exact List.mem_append_left _ h3
    · exact List.mem_append_right _ ((hmid_mem L3).mpr
        ⟨List.mem_cons_of_mem _ List.mem_cons_self, h3⟩)
  have h02_ne : L0 ≠ L2 := hL_nd.getElem_inj_iff.ne.mpr (by decide)
  obtain ⟨batch02, hbatch_nd, hdisj2, hbatch_mem⟩ :
      ∃ batch02 : List (Fin m), batch02.Nodup ∧ (∀ x ∈ batch02, x ∉ sel1) ∧
        (∀ x, x ∈ batch02 ↔ x ∈ ([L0, L2] : List (Fin m)) ∧ x ∉ sel1) :=
    ⟨[L0, L2].filter fun i => decide (i ∉ sel1),
      (List.nodup_cons.mpr ⟨fun h => h02_ne (List.mem_singleton.mp h), List.nodup_singleton _⟩).filter _,
      fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2,
      fun x => List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_eq.to_iff)⟩
  have hfacets02 :
      PairwiseDisjointFacets (subMat A sel1) (subVec b sel1) (subMat A batch02) (subVec b batch02) := by
    intro j₁ j₂ hj x hx
    have hj1_mem : batch02[j₁.1] = L0 ∨ batch02[j₁.1] = L2 := by
      have hm := ((hbatch_mem batch02[j₁.1]).mp (List.getElem_mem j₁.2)).1
      rcases List.mem_cons.mp hm with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)
    have hj2_mem : batch02[j₂.1] = L0 ∨ batch02[j₂.1] = L2 := by
      have hm := ((hbatch_mem batch02[j₂.1]).mp (List.getElem_mem j₂.2)).1
      rcases List.mem_cons.mp hm with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)
    have hj12_ne : batch02[j₁.1] ≠ batch02[j₂.1] := fun h => hj (Fin.ext (hbatch_nd.getElem_inj_iff.mp h))
    have hdisj_02 : ¬ (b L0 ≤ A L0 ⬝ᵥ x ∧ b L2 ≤ A L2 ⬝ᵥ x) := by
      have hne02 : (⟨0, by omega⟩ : Fin L.length) ≠ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hs1 : inArc 0 2 1 = true := by decide
      have hs2 : inArc 2 0 3 = true := by decide
      exact disjoint_facets_by_sep hnd hbnd_P o ho_strict L hL_nd hL_pw hL_mem sel1 hne02
        ⟨⟨1, by omega⟩, hL1_sel1, hs1⟩ ⟨⟨3, by omega⟩, hL3_sel1, hs2⟩ x hx
    change ¬ (b batch02[j₁.1] ≤ A batch02[j₁.1] ⬝ᵥ x ∧ b batch02[j₂.1] ≤ A batch02[j₂.1] ⬝ᵥ x)
    rcases hj1_mem with h1 | h1 <;> rcases hj2_mem with h2 | h2
    · exact absurd (h1.trans h2.symm) hj12_ne
    · rw [h1, h2]; exact hdisj_02
    · rw [h1, h2]; exact fun ⟨hb2, hb0⟩ => hdisj_02 ⟨hb0, hb2⟩
    · exact absurd (h1.trans h2.symm) hj12_ne
  let s1 := 0 + midPair.length
  have hs1_le : s1 + 1 ≤ m := by dsimp only [s1]; omega
  obtain ⟨a2, hb2, hs2, htop2, hz2, hconc2, hwalk2, _, ha_bnd2⟩ :=
    rock_append_batch_indices (by omega : 1 ≤ 2) A b hnd o M₁ δ_gap μ_at s1 s1 ho_strict hδ_pos hδ_gap
      (hμ_at_pos s1) (hμ_at_pos (s1 + 1)) (hstep_sched s1)
      (le_trans (hstep_sched s1) (le_trans (hμ_at_le_top (s1 + 1) (by omega)) hμ_top_4d))
      (fun i => lt_of_le_of_lt (le_trans (hstep_sched s1) (hμ_at_le_top (s1 + 1) (by omega))) (hμ_top_2d i))
      (hC_sched s1) sel1 batch02 hsel1_nd hbatch_nd hdisj2 a1 hb1 hs1 htop1 hz1 hconc1 hwalk1 hM1_1
      ha_bnd1 hfacets02
  have hsel2_nd : (sel1 ++ batch02).Nodup := List.nodup_append.mpr ⟨hsel1_nd, hbatch_nd, fun x hx y hy heq =>
    absurd (heq ▸ hx) (hdisj2 y hy)⟩
  have hcov : ∀ i : Fin m, i ∈ tightRows A b → i ∈ sel1 ++ batch02 := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem i).mpr hi)
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · by_cases h : L0 ∈ sel1
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ ((hbatch_mem L0).mpr ⟨List.mem_cons_self, h⟩)
    · exact List.mem_append_left _ hL1_sel1
    · by_cases h : L2 ∈ sel1
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ ((hbatch_mem L2).mpr
          ⟨List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
    · exact List.mem_append_left _ hL3_sel1
  obtain ⟨a, hsp, hcs, hdf⟩ := rock_finish_with_extra A b o ϵ hϵ hball ho_strict μ_top μ_at
    (s1 + 1) (s1 + 1) (hμ_at_pos _) (hμ_at_le_top _ (by omega)) (hμ_at_le_top _ (by omega))
    (hstep_sched _) hμ_top_eps hμ_top_4d hμ_top_2d (sel1 ++ batch02) hsel2_nd hcov
    a2 hb2 hs2 htop2 hz2 hconc2 hwalk2 ha_bnd2
  have hlog2 : 2 ≤ Nat.log 2 (m - 2) :=
    le_trans (by decide : 2 ≤ Nat.log 2 4) (Nat.log_mono_right (by omega))
  have hdiam_le : 2 * (s1 + 1 + 1) ≤ 2 * Nat.log 2 (m - 2) + 4 := by
    dsimp only [s1]; omega
  exact ⟨a, hsp, hcs, polyDiamLe_mono hdiam_le hdf⟩

private theorem theorem3_1_eq4 {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (hbnd_P : IsBoundedPoly (polyhedron A b))
    (I : Finset (Fin m)) (hI_card : I.card = 3)
    (hbnd_I : IsBoundedPoly {x : Fin 2 → ℚ | ∀ i ∈ I, A i ⬝ᵥ x ≤ b i})
    (hm4 : 4 ≤ m) (hm_pos : 0 < m)
    (o : Fin 2 → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b)
    (ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i)
    (L : List (Fin m)) (hL_nd : L.Nodup) (hL_pw : L.Pairwise (fun i j => angLt (A i) (A j) = true))
    (hL_mem : ∀ i, i ∈ L ↔ i ∈ tightRows A b) (ht4 : L.length = 4) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧
      IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * Nat.log 2 (m - 2) + 4) := by
  classical
  obtain ⟨M₁, δ_gap, μ_top, stepFactor, μ_at, _, hM1_I, hδ_pos, hδ_gap, _, hμ_top_eps, hμ_top_4d,
    hμ_top_2d, _, hμ_at_pos, hμ_at_le_top, hC_sched, hstep_sched⟩ :=
    rock_radius_schedule (by omega : 1 ≤ 2) hm_pos A b hnd I hbnd_I o ϵ hϵ ho_strict (m + 1)
  obtain ⟨selI, hselI_nd, hselI_len, hselI_mem⟩ :
      ∃ selI : List (Fin m), selI.Nodup ∧ selI.length = 3 ∧ ∀ i, i ∈ selI ↔ i ∈ I :=
    ⟨I.sort (· ≤ ·), I.sort_nodup (· ≤ ·), by rw [I.length_sort (· ≤ ·), hI_card], fun i => I.mem_sort (· ≤ ·)⟩
  have hsub_I : ∀ x ∈ polyhedron (subMat A selI) (subVec b selI), ∀ i ∈ I, A i ⬝ᵥ x ≤ b i := fun x hx i hi => by
    obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp ((hselI_mem i).mpr hi)
    rw [← hr_eq]; exact hx ⟨r, hr⟩
  have hbnd0 : IsBoundedPoly (polyhedron (subMat A selI) (subVec b selI)) := by
    rcases hbnd_I with ⟨R, hR⟩; exact ⟨R, fun x hx => hR x (hsub_I x hx)⟩
  obtain ⟨hb0, hs0, htop0, hz0, hconc0, hwalk0, hM1_0, ha_bnd0⟩ :=
    rock_init_simplex_rows (by omega : 1 ≤ 2) A b o M₁ (μ_at 0) ho_strict (hμ_at_pos 0) selI hselI_len
      hbnd0 (fun x hx => hM1_I x (hsub_I x hx))
  let h_inv0 : RockListInv A b o M₁ μ_at selI 0 :=
    ⟨_, hb0, hs0, htop0, hz0, hconc0, hwalk0, hM1_0, ha_bnd0⟩
  by_cases hm5 : m ≤ 5
  · exact theorem3_1_eq4_le5 A b hnd hm4 hm5 o ϵ hϵ hball ho_strict L hL_nd hL_mem
      M₁ δ_gap μ_top μ_at hδ_pos hδ_gap hμ_top_eps hμ_top_4d hμ_top_2d hμ_at_pos hμ_at_le_top
      hC_sched hstep_sched selI hselI_nd hselI_len h_inv0
  · exact theorem3_1_eq4_ge6 A b hnd hbnd_P (by omega) o ϵ hϵ hball ho_strict L hL_nd hL_pw
      hL_mem ht4 M₁ δ_gap μ_top μ_at hδ_pos hδ_gap hμ_top_eps hμ_top_4d hμ_top_2d hμ_at_pos hμ_at_le_top
      hC_sched hstep_sched selI hselI_nd h_inv0

/-- **Theorem 3.1 (Two-Dimensional Logarithmic Diameter):** Every bounded simplex-containing
rational system `Ax ≤ b` in dimension `d = 2` with `sqBall ϵ o ⊆ P` (`0 < ϵ`) admits a
simple `ϵ`-concentrated rock extension `Q` of graph diameter at most `2 * Nat.log 2 (m - 2) + 4`. -/
theorem theorem3_1 {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ)
    (hs : IsSimplexContaining A b) (o : Fin 2 → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ)
    (hball : sqBall ϵ o ⊆ polyhedron A b) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧
      IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * Nat.log 2 (m - 2) + 4) := by
  classical
  rcases hs with ⟨hnd, I, hI_card, hbnd_I⟩
  have ho_strict : ∀ i : Fin m, A i ⬝ᵥ o < b i := fun i =>
    (sqBall_subset_polyhedron_row_bounds hϵ hball i (hnd.2.1 i)).1
  have hm_ge3 : 3 ≤ m := by
    have := Finset.card_le_univ I; simp only [Fintype.card_fin] at this; omega
  have hm_pos : 0 < m := by omega
  have hbnd_P : IsBoundedPoly (polyhedron A b) := by
    rcases hbnd_I with ⟨RI, hRI⟩; exact ⟨RI, fun x hx => hRI x fun i _ => hx i⟩
  obtain ⟨L, hL_nd, hL_pw, hL_mem⟩ := exists_sorted_cyclic_list A (tightRows A b)
    (fun i hi => tightRows_ne_zero ho_strict hi)
    (fun i hi j hj hne => tightRows_no_pos_mul ho_strict hbnd_P hnd hi hj hne)
  have hP_eq_L : {x : Fin 2 → ℚ | ∀ i ∈ L, A i ⬝ᵥ x ≤ b i} = polyhedron A b := by
    rw [← (polyhedron_eq_tightRows ho_strict).1]
    exact Set.ext fun x => ⟨fun hx i hi => hx i ((hL_mem i).mpr hi), fun hx i hi => hx i ((hL_mem i).mp hi)⟩
  obtain ⟨ht3, hL_cyc⟩ := L_sort_ge3_and_cyc_pos L hL_pw
    (fun i hi => tightRows_ne_zero ho_strict ((hL_mem i).mp hi))
    (fun i _ => (ho_strict i).le) (hP_eq_L ▸ hbnd_P)
  have ht_le_m : L.length ≤ m := by
    rw [← List.toFinset_card_of_nodup hL_nd]; simpa using Finset.card_le_univ L.toFinset
  by_cases ht_small : L.length = 3 ∨ 5 ≤ L.length
  · rcases ht_small with ht3_eq | ht5
    · exact theorem3_1_eq3 A b hnd hm_ge3 hm_pos o ϵ hϵ hball ho_strict L hL_nd hL_mem hL_cyc ht3_eq
    · exact theorem3_1_ge5 A b hnd hbnd_P hm_ge3 hm_pos o ϵ hϵ hball ho_strict L hL_nd hL_pw hL_mem
        ht_le_m hL_cyc ht5
  · exact theorem3_1_eq4 A b hnd hbnd_P I hI_card hbnd_I (by omega) hm_pos o ϵ hϵ hball ho_strict
      L hL_nd hL_pw hL_mem (by omega)

/-- **Corollary 3.2:** Every bounded, totally non-degenerate rational system `Ax ≤ b` in dimension
`d = 2` with `sqBall ϵ o ⊆ P` (`0 < ϵ`) admits a simple `ϵ`-concentrated rock extension
`Q` of graph diameter at most `2 * Nat.log 2 (m - 2) + 4`. -/
theorem corollary3_2 {m : ℕ} (A : Matrix (Fin m) (Fin 2) ℚ) (b : Fin m → ℚ)
    (ht : IsTotallyNonDegenerateSystem A b) (hbnd : IsBoundedPoly (polyhedron A b))
    (o : Fin 2 → ℚ) (ϵ : ℚ) (hϵ : 0 < ϵ) (hball : sqBall ϵ o ⊆ polyhedron A b) :
    ∃ a : Fin m → ℚ,
      IsSimplePolytope (rockPolyhedron A a b) ∧
      IsEpsConcentratedSq A b a ϵ o 1 ∧
      PolyDiamLe (rockPolyhedron A a b) (2 * Nat.log 2 (m - 2) + 4) := by
  have hnd := isNonDegenerateSystem_of_totally ht
  have ho : ∀ i : Fin m, A i ⬝ᵥ o < b i := fun i =>
    (sqBall_subset_polyhedron_row_bounds hϵ hball i (hnd.2.1 i)).1
  exact theorem3_1 A b (prop2_4_totallyNonDegenerate_simplexContaining (by omega : 1 ≤ 2) ht hbnd ho)
    o ϵ hϵ hball

end TwoDimLogDiam

end PNP.KaibelKukharenko24RockGeometryCore
