/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rauh17GraphDegreePolytopeCore
/-!
# Vertices, Special Faces, and Inherited Faces of `P_{k;N}` (`Rauh17`)
This module formalizes `Theorem 6`, `Lemmas 19–20`, `Proposition 7`, `Lemma 8`, and `Lemma 12` of
Johannes Rauh, *"The Polytope of `k`-star Densities"*, *The Electronic Journal of
Combinatorics* **24**(1) (2017), `#P1.4`, pp. 1–21 (`doi:10.37236/4471`), over exact `ℚ` / `ℤ` /
`ℕ` with zero external black boxes:
1. **`Theorem 6` and `Lemmas 19–20` (Exact Vertices of `P_{k;N}` for Odd `N ≥ 3`):**
   `lemma19_k2_nonvertex`, `cubic_radon_5pt`, `lemma20_k3_nonvertex`, and
   `thm6_kStarPolytope_extremePoint_iff`.
2. **`Proposition 7` and `Lemma 8` (Inherited vs. Special Faces for `k ≥ 3`, Odd `N ≥ 5`):**
   `IsSimplexSet`, `IsVertexPreservingMinkowskiSum`, `IsNonTrivialVPMinkowskiSum`,
   `nonTrivialVPMinkowskiSum_parallel_edge`, `prop7_inherited_faces`, `prop7_special_faces`,
   and `lemma8_k3_special_face_simplex`.
3. **`Lemma 12` (Non-Cyclic Subset Projections `P_{I;N}` and `P̃_{I;N}`, `Section 4`):**
   `subStarCol`, `subKStarRelaxPolytope`, `subKStarPolytope`, `lemma12_part1_fewer_vertices`,
   `lemma12_concrete_I13_N4`, and `lemma12_part2_not_cyclic`.
-/
set_option autoImplicit false
open scoped Matrix Pointwise BigOperators
namespace PNP.Rauh17VerticesAndFacetsTheorem
open Polynomial
open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open PNP.Pashkovich14SymExtensionStructCore
open PNP.BogomolovFM14GaleEvennessAndCyclicCore
open PNP.Rauh17GraphDegreePolytopeCore
/-! ## Section 1: `Lemmas 19–20`, 5-Point Cubic Radon Identity, and `Theorem 6` -/
section Theorem6AndAppendixA
/-- **`Lemma 19` (`k = 2`, odd `N ≥ 5`, odd `d`, even `d'`, `|d - d'| ≠ 1`):**
`n^{d,d'}` is a strict rational convex combination of `n^{d, d-1}`, `n^{d, d+1}`, and `n^{d'}`
(hence not an extreme point of `P_{2;N}`). -/
theorem lemma19_k2_nonvertex {N : ℕ} (hN : 5 ≤ N) (hNodd : Odd N) (d d' : Fin N)
    (hdodd : Odd d.val) (hd'ev : Even d'.val)
    (hne1 : d'.val + 1 ≠ d.val) (hne2 : d.val + 1 ≠ d'.val) :
    let dm : Fin N := ⟨d.val - 1, by omega⟩
    let dp : Fin N := ⟨d.val + 1, by rcases hNodd with ⟨m, hm⟩; rcases hdodd with ⟨r, hr⟩; omega⟩
    (∃ α β γ : ℚ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      starPairPt 2 N d d' = α • starPairPt 2 N d dm + β • starPairPt 2 N d dp + γ • starCol 2 N d') ∧
    ¬ IsExtremePoint (kStarPolytope 2 N) (starPairPt 2 N d d') := by
  rcases hNodd with ⟨m, hm⟩; rcases hdodd with ⟨r, hr⟩; rcases hd'ev with ⟨s, hs⟩
  let dm : Fin N := ⟨d.val - 1, by omega⟩; let dp : Fin N := ⟨d.val + 1, by omega⟩
  set u : ℚ := (d'.val : ℚ) - (d.val : ℚ); have hu_abs : u ≤ -3 ∨ 3 ≤ u := by
    rcases (by omega : d'.val + 3 ≤ d.val ∨ d.val + 3 ≤ d'.val) with h | h
    · left; have hq : (d'.val : ℚ) + 3 ≤ (d.val : ℚ) := by exact_mod_cast h
      linarith
    · right; have hq : (d.val : ℚ) + 3 ≤ (d'.val : ℚ) := by exact_mod_cast h
      linarith
  have hu2 : 9 ≤ u ^ 2 := by rcases hu_abs with h | h <;> nlinarith
  have hNq : (5 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have hden : (0 : ℚ) < (N : ℚ) * u ^ 2 - 1 := by nlinarith
  let α : ℚ := ((N : ℚ) - 1) * (u ^ 2 - u) / (2 * ((N : ℚ) * u ^ 2 - 1))
  let β : ℚ := ((N : ℚ) - 1) * (u ^ 2 + u) / (2 * ((N : ℚ) * u ^ 2 - 1))
  let γ : ℚ := (u ^ 2 - 1) / ((N : ℚ) * u ^ 2 - 1)
  have hα : 0 < α := div_pos (mul_pos (by linarith) (by rcases hu_abs with h | h <;> nlinarith)) (by linarith)
  have hβ : 0 < β := div_pos (mul_pos (by linarith) (by rcases hu_abs with h | h <;> nlinarith)) (by linarith)
  have hγ : 0 < γ := div_pos (by linarith) hden
  have hsum : α + β + γ = 1 := by dsimp only [α, β, γ]; field_simp [ne_of_gt hden]; ring
  have hmoment : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • momentPt 2 (d.val : ℚ) + (1 / (N : ℚ)) • momentPt 2 (d'.val : ℚ) =
      α • ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • momentPt 2 (d.val : ℚ) + (1 / (N : ℚ)) • momentPt 2 (dm.val : ℚ)) +
      β • ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • momentPt 2 (d.val : ℚ) + (1 / (N : ℚ)) • momentPt 2 (dp.val : ℚ)) +
      γ • momentPt 2 (d'.val : ℚ) := by
    have hdm : (dm.val : ℚ) = (d.val : ℚ) - 1 := by dsimp [dm]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hdp : (dp.val : ℚ) = (d.val : ℚ) + 1 := by dsimp [dp]; push_cast; ring
    have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hd' : (d'.val : ℚ) = (d.val : ℚ) + u := by linarith
    ext i; fin_cases i <;> (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, momentPt,
      hdm, hdp, hN1, hd', α, β, γ]; field_simp [ne_of_gt hden, show (N : ℚ) ≠ 0 by linarith]; ring)
  have heq : starPairPt 2 N d d' = α • starPairPt 2 N d dm + β • starPairPt 2 N d dp + γ • starCol 2 N d' := by
    have hL := congrArg (stirlingLinearEquiv 2 N (by omega)) hmoment
    simp only [map_add, map_smul, stirlingLinearEquiv_momentPt] at hL; exact hL
  refine ⟨⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩, fun hext => ?_⟩; have h1mγ : 0 < 1 - γ := by linarith
  let y : Fin 2 → ℚ := (α / (1 - γ)) • starPairPt 2 N d dm + (β / (1 - γ)) • starPairPt 2 N d dp
  have hy : y ∈ kStarPolytope 2 N := kStarPolytope_eq_convexHull_gen (by omega) ⟨m, hm⟩ ▸
    convex_convexHull ℚ (kStarGenSet 2 N)
      (subset_convexHull ℚ _ (Or.inr ⟨d, dm, ⟨r, hr⟩, ⟨r, by dsimp [dm]; omega⟩, rfl⟩))
      (subset_convexHull ℚ _ (Or.inr ⟨d, dp, ⟨r, hr⟩, ⟨r + 1, by dsimp [dp]; omega⟩, rfl⟩))
      (by positivity) (by positivity) (by field_simp [ne_of_gt h1mγ]; linarith)
  have hd'_mem : starCol 2 N d' ∈ kStarPolytope 2 N :=
    kStarPolytope_eq_convexHull_gen (by omega) ⟨m, hm⟩ ▸ subset_convexHull ℚ _ (Or.inl ⟨d', ⟨s, hs⟩, rfl⟩)
  have hcomb : starPairPt 2 N d d' = γ • starCol 2 N d' + (1 - γ) • y := by
    dsimp only [y]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt h1mγ),
      mul_div_cancel₀ _ (ne_of_gt h1mγ), heq]; abel
  obtain ⟨hbad, _⟩ := hext.2 _ hd'_mem _ hy γ hγ (by linarith) hcomb
  exact starCol_ne_starPairPt (le_refl 2) (by omega) (fun h => by have := congrArg Fin.val h; omega) hbad
/-- **Exact 5-point cubic Radon/Lagrange identity:** for any `a < b < c < d < e` in `ℚ`,
the segments `[momentPt 3 b, momentPt 3 d]` and `conv{momentPt 3 a, momentPt 3 c, momentPt 3 e}`
intersect strictly in their relative interiors with explicit positive rational weights. -/
theorem cubic_radon_5pt {a b c d e : ℚ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    ∃ (p₁ p₂ p₃ q₁ q₂ : ℚ), 0 < p₁ ∧ 0 < p₂ ∧ 0 < p₃ ∧ 0 < q₁ ∧ 0 < q₂ ∧ p₁ + p₂ + p₃ = 1 ∧ q₁ + q₂ = 1 ∧
      p₁ • momentPt 3 a + p₂ • momentPt 3 c + p₃ • momentPt 3 e = q₁ • momentPt 3 b + q₂ • momentPt 3 d := by
  let wa : ℚ := ((b - a) * (c - a) * (d - a) * (e - a))⁻¹; let wb : ℚ := ((b - a) * (c - b) * (d - b) * (e - b))⁻¹
  let wc : ℚ := ((c - a) * (c - b) * (d - c) * (e - c))⁻¹; let wd : ℚ := ((d - a) * (d - b) * (d - c) * (e - d))⁻¹
  let we : ℚ := ((e - a) * (e - b) * (e - c) * (e - d))⁻¹
  have hwa : 0 < wa := inv_pos.mpr (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
  have hwb : 0 < wb := inv_pos.mpr (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
  have hwc : 0 < wc := inv_pos.mpr (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
  have hwd : 0 < wd := inv_pos.mpr (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
  have hwe : 0 < we := inv_pos.mpr (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
  have ⟨hba, hca, hda, hea, hcb, hdb, heb, hdc, hec, hed⟩ :
      b - a ≠ 0 ∧ c - a ≠ 0 ∧ d - a ≠ 0 ∧ e - a ≠ 0 ∧ c - b ≠ 0 ∧
      d - b ≠ 0 ∧ e - b ≠ 0 ∧ d - c ≠ 0 ∧ e - c ≠ 0 ∧ e - d ≠ 0 := by
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hid0 : wa + wc + we = wb + wd := by dsimp [wa, wb, wc, wd, we]; field_simp; ring
  have hid1 : wa * a + wc * c + we * e = wb * b + wd * d := by dsimp [wa, wb, wc, wd, we]; field_simp; ring
  have hid2 : wa * a ^ 2 + wc * c ^ 2 + we * e ^ 2 = wb * b ^ 2 + wd * d ^ 2 := by
    dsimp [wa, wb, wc, wd, we]; field_simp; ring
  have hid3 : wa * a ^ 3 + wc * c ^ 3 + we * e ^ 3 = wb * b ^ 3 + wd * d ^ 3 := by
    dsimp [wa, wb, wc, wd, we]; field_simp; ring
  set S : ℚ := wb + wd; have hS : 0 < S := by linarith
  refine ⟨wa / S, wc / S, we / S, wb / S, wd / S, by positivity, by positivity, by positivity,
    by positivity, by positivity, by field_simp [ne_of_gt hS]; linarith, by field_simp [ne_of_gt hS]; rfl, ?_⟩
  ext i; fin_cases i <;> (
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, momentPt]; norm_num; field_simp [ne_of_gt hS]; linarith)
private lemma starPairPt_k3_interior_of_5pt {N : ℕ} (hN : 5 ≤ N) (d d' e₁ e₂ e₃ : Fin N)
    {p₁ p₂ p₃ q₁ q₂ : ℚ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (hq₁ : 0 < q₁)
    (_hq₂ : 0 < q₂) (hp_sum : p₁ + p₂ + p₃ = 1) (hq_sum : q₁ + q₂ = 1)
    (hmom : p₁ • momentPt 3 (e₁.val : ℚ) + p₂ • momentPt 3 (e₂.val : ℚ) + p₃ • momentPt 3 (e₃.val : ℚ) =
      q₁ • momentPt 3 (d.val : ℚ) + q₂ • momentPt 3 (d'.val : ℚ)) :
    ∃ (a₁ a₂ a₃ b : ℚ), 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < b ∧ a₁ + a₂ + a₃ + b = 1 ∧ starPairPt 3 N d d' =
        a₁ • starPairPt 3 N d e₁ + a₂ • starPairPt 3 N d e₂ +
        a₃ • starPairPt 3 N d e₃ + b • starCol 3 N d' := by
  have hNq : (5 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  set D : ℚ := (N : ℚ) - 1 + q₁; have hD : 0 < D := by linarith
  let a₁ : ℚ := ((N : ℚ) - 1) * p₁ / D; let a₂ : ℚ := ((N : ℚ) - 1) * p₂ / D
  let a₃ : ℚ := ((N : ℚ) - 1) * p₃ / D; let b : ℚ := q₁ / D
  have hstar : p₁ • starCol 3 N e₁ + p₂ • starCol 3 N e₂ + p₃ • starCol 3 N e₃ =
      q₁ • starCol 3 N d + q₂ • starCol 3 N d' := by
    have hL := congrArg (stirlingLinearEquiv 3 N (by omega)) hmom
    simpa only [map_add, map_smul, stirlingLinearEquiv_momentPt] using hL
  have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨a₁, a₂, a₃, b, div_pos (mul_pos (by linarith) hp₁) hD,
    div_pos (mul_pos (by linarith) hp₂) hD, div_pos (mul_pos (by linarith) hp₃) hD, div_pos hq₁ hD,
    by dsimp only [a₁, a₂, a₃, b]; field_simp [ne_of_gt hD]; linear_combination ((N : ℚ) - 1) * hp_sum, ?_⟩
  ext i; have hi := congrFun hstar i
  simp only [starPairPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hN1, a₁, a₂, a₃, b] at hi ⊢
  field_simp [ne_of_gt hD, show (N : ℚ) ≠ 0 by linarith]
  linear_combination -((N : ℚ) - 1) * hi - ((N : ℚ) - 1) ^ 2 * (starCol 3 N d i) * hp_sum -
    ((N : ℚ) - 1) * (starCol 3 N d' i) * hq_sum
/-- **`Lemma 20` (`k = 3`, odd `N ≥ 5`, odd `d`, even `d' ∉ {0, d - 1, d + 1, N - 1}`):**
`n^{d,d'}` is a strict rational convex combination of `n^{d,e₁}`, `n^{d,e₂}`, `n^{d,e₃}`, and `n^{d'}`
for three even degrees `e₁, e₂, e₃` (hence not an extreme point of `P_{3;N}`). -/
theorem lemma20_k3_nonvertex {N : ℕ} (hN : 5 ≤ N) (hNodd : Odd N) (d d' : Fin N)
    (hdodd : Odd d.val) (hd'ev : Even d'.val)
    (hne0 : d'.val ≠ 0) (hneN : d'.val ≠ N - 1)
    (hnem : d'.val + 1 ≠ d.val) (hnep : d.val + 1 ≠ d'.val) :
    (∃ (e₁ e₂ e₃ : Fin N) (a₁ a₂ a₃ b : ℚ), Even e₁.val ∧ Even e₂.val ∧ Even e₃.val ∧
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < b ∧ a₁ + a₂ + a₃ + b = 1 ∧
      starPairPt 3 N d d' = a₁ • starPairPt 3 N d e₁ + a₂ • starPairPt 3 N d e₂ +
        a₃ • starPairPt 3 N d e₃ + b • starCol 3 N d') ∧
    ¬ IsExtremePoint (kStarPolytope 3 N) (starPairPt 3 N d d') := by
  rcases hNodd with ⟨m, hm⟩; rcases hdodd with ⟨r, hr⟩; rcases hd'ev with ⟨s, hs⟩
  have hwit : ∃ (e₁ e₂ e₃ : Fin N) (a₁ a₂ a₃ b : ℚ), Even e₁.val ∧ Even e₂.val ∧ Even e₃.val ∧
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < b ∧ a₁ + a₂ + a₃ + b = 1 ∧
      starPairPt 3 N d d' = a₁ • starPairPt 3 N d e₁ + a₂ • starPairPt 3 N d e₂ +
        a₃ • starPairPt 3 N d e₃ + b • starCol 3 N d' := by
    by_cases hlt : d'.val < d.val
    · let e₁ : Fin N := ⟨0, by omega⟩; let e₂ : Fin N := ⟨d.val - 1, by omega⟩; let e₃ : Fin N := ⟨N - 1, by omega⟩
      obtain ⟨p₁, p₂, p₃, q₁, q₂, hp₁, hp₂, hp₃, hq₁, hq₂, hp_sum, hq_sum, hmom⟩ :=
        cubic_radon_5pt (a := (e₁.val : ℚ)) (b := (d'.val : ℚ)) (c := (e₂.val : ℚ))
          (d := (d.val : ℚ)) (e := (e₃.val : ℚ))
          (Nat.cast_lt.mpr (by dsimp [e₁]; omega)) (Nat.cast_lt.mpr (by dsimp [e₂]; omega))
          (Nat.cast_lt.mpr (by dsimp [e₂]; omega)) (Nat.cast_lt.mpr (by dsimp [e₃]; omega))
      obtain ⟨a₁, a₂, a₃, b, ha₁, ha₂, ha₃, hb, hsum, heq⟩ :=
        starPairPt_k3_interior_of_5pt hN d d' e₁ e₂ e₃ hp₁ hp₂ hp₃ hq₂ hq₁ hp_sum
          (by linarith) (by rw [add_comm (q₂ • _)]; exact hmom)
      exact ⟨e₁, e₂, e₃, a₁, a₂, a₃, b, ⟨0, rfl⟩, ⟨r, by dsimp [e₂]; omega⟩,
        ⟨m, by dsimp [e₃]; omega⟩, ha₁, ha₂, ha₃, hb, hsum, heq⟩
    · let e₁ : Fin N := ⟨0, by omega⟩; let e₂ : Fin N := ⟨d.val + 1, by omega⟩; let e₃ : Fin N := ⟨N - 1, by omega⟩
      obtain ⟨p₁, p₂, p₃, q₁, q₂, hp₁, hp₂, hp₃, hq₁, hq₂, hp_sum, hq_sum, hmom⟩ :=
        cubic_radon_5pt (a := (e₁.val : ℚ)) (b := (d.val : ℚ)) (c := (e₂.val : ℚ))
          (d := (d'.val : ℚ)) (e := (e₃.val : ℚ))
          (Nat.cast_lt.mpr (by dsimp [e₁]; omega)) (Nat.cast_lt.mpr (by dsimp [e₂]; omega))
          (Nat.cast_lt.mpr (by dsimp [e₂]; omega)) (Nat.cast_lt.mpr (by dsimp [e₃]; omega))
      obtain ⟨a₁, a₂, a₃, b, ha₁, ha₂, ha₃, hb, hsum, heq⟩ :=
        starPairPt_k3_interior_of_5pt hN d d' e₁ e₂ e₃ hp₁ hp₂ hp₃ hq₁ hq₂ hp_sum hq_sum hmom
      exact ⟨e₁, e₂, e₃, a₁, a₂, a₃, b, ⟨0, rfl⟩, ⟨r + 1, by dsimp [e₂]; omega⟩,
        ⟨m, by dsimp [e₃]; omega⟩, ha₁, ha₂, ha₃, hb, hsum, heq⟩
  refine ⟨hwit, fun hext => ?_⟩
  obtain ⟨e₁, e₂, e₃, a₁, a₂, a₃, b, he₁, he₂, he₃, ha₁, ha₂, ha₃, hb, hsum, heq⟩ := hwit
  have h1mb : 0 < 1 - b := by linarith
  have h12 : 0 < a₁ + a₂ := by linarith
  let y : Fin 3 → ℚ := (a₁ / (1 - b)) • starPairPt 3 N d e₁ +
    (a₂ / (1 - b)) • starPairPt 3 N d e₂ + (a₃ / (1 - b)) • starPairPt 3 N d e₃
  have hmemP : ∀ e : Fin N, Even e.val → starPairPt 3 N d e ∈ convexHull ℚ (kStarGenSet 3 N) := fun e he =>
    subset_convexHull ℚ _ (Or.inr ⟨d, e, ⟨r, hr⟩, he, rfl⟩)
  have hy : y ∈ kStarPolytope 3 N := by
    rw [kStarPolytope_eq_convexHull_gen (by omega) ⟨m, hm⟩]
    let u := (a₁ / (a₁ + a₂)) • starPairPt 3 N d e₁ + (a₂ / (a₁ + a₂)) • starPairPt 3 N d e₂
    have hu := convex_convexHull ℚ _ (hmemP e₁ he₁) (hmemP e₂ he₂) (by positivity) (by positivity)
      (by field_simp [ne_of_gt h12] : a₁ / (a₁ + a₂) + a₂ / (a₁ + a₂) = 1)
    have hy_eq : y = ((a₁ + a₂) / (1 - b)) • u + (a₃ / (1 - b)) • starPairPt 3 N d e₃ := funext fun i => by
      simp only [y, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [ne_of_gt h12, ne_of_gt h1mb]
    exact hy_eq.symm ▸ convex_convexHull ℚ _ hu (hmemP e₃ he₃) (by positivity) (by positivity)
      (by field_simp [ne_of_gt h1mb]; linarith)
  have hcomb : starPairPt 3 N d d' = b • starCol 3 N d' + (1 - b) • y := by
    dsimp only [y]; rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt h1mb),
      mul_div_cancel₀ _ (ne_of_gt h1mb), mul_div_cancel₀ _ (ne_of_gt h1mb), heq]; abel
  obtain ⟨hbad, _⟩ := hext.2 _ (kStarPolytope_eq_convexHull_gen (by omega) ⟨m, hm⟩ ▸
    subset_convexHull ℚ _ (Or.inl ⟨d', ⟨s, hs⟩, rfl⟩)) _ hy b hb (by linarith) hcomb
  exact starCol_ne_starPairPt (by omega) (by omega) (fun h => by have := congrArg Fin.val h; omega) hbad
/-- **Admissible `(d, d')` predicate of `Theorem 6` (`k = 2, 3, ≥ 4`).** -/
def IsThm6VertexPair (k N : ℕ) (d d' : Fin N) : Prop :=
  Odd d.val ∧ Even d'.val ∧ ((k = 2 ∧ (d'.val + 1 = d.val ∨ d.val + 1 = d'.val)) ∨
     (k = 3 ∧ (d'.val = 0 ∨ d'.val = N - 1 ∨ d'.val + 1 = d.val ∨ d.val + 1 = d'.val)) ∨
     4 ≤ k)
private lemma natDegree_X_sub_C_sq (a : ℚ) : ((X - C a) ^ 2).natDegree ≤ 2 := by
  rw [sq]; exact le_trans natDegree_mul_le (by have := natDegree_X_sub_C_le a; omega)
private lemma adj_quad_nonneg {d d' e : ℕ} (h : d' + 1 = d ∨ d + 1 = d') :
    0 ≤ ((e : ℚ) - (d : ℚ)) * ((e : ℚ) - (d' : ℚ)) := by
  by_cases he : e ≤ min d d'
  · have : (e : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr (by omega)
    have : (e : ℚ) ≤ (d' : ℚ) := Nat.cast_le.mpr (by omega); nlinarith
  · have : (d : ℚ) ≤ (e : ℚ) := Nat.cast_le.mpr (by omega)
    have : (d' : ℚ) ≤ (e : ℚ) := Nat.cast_le.mpr (by omega); nlinarith
/-- **`Theorem 6` (odd `N ≥ 3`, `2 ≤ k < N`):** complete classification of the extreme points
of `P_{k;N}` into `{n^d : Even d}` and `{n^{d,d'} : IsThm6VertexPair k N d d'}`. -/
theorem thm6_kStarPolytope_extremePoint_iff {k N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N)
    (hk2 : 2 ≤ k) (hkN : k < N) (v : Fin k → ℚ) :
    IsExtremePoint (kStarPolytope k N) v ↔ (∃ d : Fin N, Even d.val ∧ v = starCol k N d) ∨
      (∃ d d' : Fin N, IsThm6VertexPair k N d d' ∧ v = starPairPt k N d d') := by
  have hpair_ext : ∀ d d' : Fin N, IsThm6VertexPair k N d d' →
      IsExtremePoint (kStarPolytope k N) (starPairPt k N d d') := by
    intro d d' ⟨hdodd, hd'ev, hcond⟩; rcases hcond with ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | hk4
    · let p : ℚ[X] := (X - C (d.val : ℚ)) * (X - C (d'.val : ℚ))
      exact starPairPt_isExtremePoint_of_edgePoly hN hNodd (by omega) hkN d d' hdodd hd'ev p
        (le_trans natDegree_mul_le (by have := natDegree_X_sub_C_le (d.val : ℚ)
                                       have := natDegree_X_sub_C_le (d'.val : ℚ); omega))
        (fun e => by simpa [p] using adj_quad_nonneg h2 (e := e.val))
        (fun e he => by
          simp only [p, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at he
          exact he.imp (fun h => Fin.ext (Nat.cast_injective h)) (fun h => Fin.ext (Nat.cast_injective h)))
        (by simp [p]) (by simp [p])
    · rcases h3 with hd'0 | hd'N | hadj
      · let p : ℚ[X] := X * (X - C (d.val : ℚ)) ^ 2
        exact starPairPt_isExtremePoint_of_edgePoly hN hNodd (by omega) hkN d d' hdodd hd'ev p
          (le_trans natDegree_mul_le (by have := natDegree_X_le (R := ℚ)
                                         have := natDegree_X_sub_C_sq (d.val : ℚ); omega))
          (fun e => by simp only [p, eval_mul, eval_pow, eval_X, eval_sub, eval_C]
                       exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (fun e he => by
            simp only [p, eval_mul, eval_pow, eval_X, eval_sub, eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at he
            exact he.elim (fun h => Or.inr (Fin.ext (by have := Nat.cast_eq_zero.mp h; omega)))
              (fun h => Or.inl (Fin.ext (Nat.cast_injective h)))) (by simp [p]) (by simp [p, hd'0])
      · let p : ℚ[X] := (C ((N - 1 : ℕ) : ℚ) - X) * (X - C (d.val : ℚ)) ^ 2
        have hdegp : p.natDegree ≤ 3 := le_trans natDegree_mul_le (by
          have h1 : (C ((N - 1 : ℕ) : ℚ) - X).natDegree ≤ 1 :=
            le_trans (natDegree_sub_le _ _) (max_le (by simp) natDegree_X_le)
          have := natDegree_X_sub_C_sq (d.val : ℚ); omega)
        exact starPairPt_isExtremePoint_of_edgePoly hN hNodd (by omega) hkN d d' hdodd hd'ev p hdegp
          (fun e => by simp only [p, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
                       exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) (sq_nonneg _))
          (fun e he => by
            simp only [p, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at he
            exact he.elim (fun h => Or.inr (Fin.ext (by have := Nat.cast_injective h.symm; omega)))
              (fun h => Or.inl (Fin.ext (Nat.cast_injective h)))) (by simp [p]) (by simp [p, hd'N])
      · let p : ℚ[X] := (X + C 1) * ((X - C (d.val : ℚ)) * (X - C (d'.val : ℚ)))
        have hdegp : p.natDegree ≤ 3 := le_trans natDegree_mul_le (by
          have h1 : (X + C (1 : ℚ)).natDegree ≤ 1 := le_trans (natDegree_add_le _ _) (max_le natDegree_X_le (by simp))
          have h2 : ((X - C (d.val : ℚ)) * (X - C (d'.val : ℚ))).natDegree ≤ 2 :=
            le_trans natDegree_mul_le (by have := natDegree_X_sub_C_le (d.val : ℚ)
                                          have := natDegree_X_sub_C_le (d'.val : ℚ); omega)
          omega)
        exact starPairPt_isExtremePoint_of_edgePoly hN hNodd (by omega) hkN d d' hdodd hd'ev p hdegp
          (fun e => by simp only [p, eval_mul, eval_add, eval_sub, eval_X, eval_C]
                       exact mul_nonneg (by positivity) (adj_quad_nonneg hadj))
          (fun e he => by
            simp only [p, eval_mul, eval_add, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at he
            rcases he with h1 | (h1 | h1)
            · exfalso; linarith [Nat.cast_nonneg (α := ℚ) e.val]
            · exact Or.inl (Fin.ext (Nat.cast_injective h1))
            · exact Or.inr (Fin.ext (Nat.cast_injective h1))) (by simp [p]) (by simp [p])
    · let p : ℚ[X] := (X - C (d.val : ℚ)) ^ 2 * (X - C (d'.val : ℚ)) ^ 2
      have hdegp : p.natDegree ≤ k := le_trans natDegree_mul_le (by
        have := natDegree_X_sub_C_sq (d.val : ℚ); have := natDegree_X_sub_C_sq (d'.val : ℚ); omega)
      exact starPairPt_isExtremePoint_of_edgePoly hN hNodd (by omega) hkN d d' hdodd hd'ev p hdegp
        (fun e => by simp only [p, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
                     exact mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun e he => by
          simp only [p, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at he
          exact he.imp (fun h => Fin.ext (Nat.cast_injective h)) (fun h => Fin.ext (Nat.cast_injective h)))
        (by simp [p]) (by simp [p])
  constructor
  · intro hv
    rcases mem_of_isExtremePoint_convexHull (kStarPolytope_eq_convexHull_gen hN hNodd ▸ hv) with
      ⟨d, hdev, rfl⟩ | ⟨d, d', hdodd, hd'ev, rfl⟩
    · exact Or.inl ⟨d, hdev, rfl⟩
    · right; refine ⟨d, d', ⟨hdodd, hd'ev, ?_⟩, rfl⟩
      by_cases hk2' : k = 2
      · subst hk2'; left; refine ⟨rfl, ?_⟩; by_contra hno; push Not at hno
        have hN5 : 5 ≤ N := by rcases hNodd with ⟨m, hm⟩; rcases hdodd with ⟨r, hr⟩; rcases hd'ev with ⟨s, hs⟩; omega
        exact (lemma19_k2_nonvertex hN5 hNodd d d' hdodd hd'ev hno.1 hno.2).2 hv
      · by_cases hk3' : k = 3
        · subst hk3'; right; left; refine ⟨rfl, ?_⟩; by_contra hno; push Not at hno
          have hN5 : 5 ≤ N := by rcases hNodd with ⟨m, hm⟩; omega
          exact (lemma20_k3_nonvertex hN5 hNodd d d' hdodd hd'ev hno.1 hno.2.1 hno.2.2.1 hno.2.2.2).2 hv
        · exact Or.inr (Or.inr (by omega))
  · rintro (⟨d, hdev, rfl⟩ | ⟨d, d', hpair, rfl⟩)
    · exact starCol_isExtremePoint_of_even hN hNodd hk2 hkN d hdev
    · exact hpair_ext d d' hpair
end Theorem6AndAppendixA
/-! ## Section 2: `Proposition 7` and `Lemma 8` (Inherited vs. Special Faces) -/
section Proposition7AndLemma8
/-- **Simplex predicate in `ℚ^k`: convex hull of a finite affinely independent vertex family.** -/
def IsSimplexSet {k : ℕ} (F : Set (Fin k → ℚ)) : Prop :=
  ∃ (m : ℕ) (v : Fin m → Fin k → ℚ), AffineIndependent ℚ v ∧ F = convexHull ℚ (Set.range v)
/-- **Any polytope containing two parallel extreme-point segments is not a simplex.** -/
lemma not_isSimplexSet_of_trapezoid {k : ℕ} {F : Set (Fin k → ℚ)} {u₁ u₂ w₁ w₂ : Fin k → ℚ} {c : ℚ}
    (hu₁ : IsExtremePoint F u₁) (hu₂ : IsExtremePoint F u₂)
    (hw₁ : IsExtremePoint F w₁) (hw₂ : IsExtremePoint F w₂)
    (hne1 : w₂ ≠ u₁) (hne2 : w₂ ≠ u₂) (hne3 : w₂ ≠ w₁)
    (hrel : w₂ - w₁ = c • (u₂ - u₁)) : ¬ IsSimplexSet F := by
  rintro ⟨m, v, hv_indep, hF_eq⟩; obtain ⟨a₁, ha₁⟩ := mem_of_isExtremePoint_convexHull (hF_eq ▸ hu₁)
  obtain ⟨a₂, ha₂⟩ := mem_of_isExtremePoint_convexHull (hF_eq ▸ hu₂)
  obtain ⟨b₁, hb₁⟩ := mem_of_isExtremePoint_convexHull (hF_eq ▸ hw₁)
  obtain ⟨b₂, hb₂⟩ := mem_of_isExtremePoint_convexHull (hF_eq ▸ hw₂)
  have hb2a1 : b₂ ≠ a₁ := fun h => hne1 (hb₂.symm.trans (h ▸ ha₁))
  have hb2a2 : b₂ ≠ a₂ := fun h => hne2 (hb₂.symm.trans (h ▸ ha₂))
  have hb2b1 : b₂ ≠ b₁ := fun h => hne3 (hb₂.symm.trans (h ▸ hb₁))
  let w : Fin m → ℚ := fun x =>
    (if x = b₂ then 1 else 0) - (if x = b₁ then 1 else 0) - (if x = a₂ then c else 0) + (if x = a₁ then c else 0)
  have hw0 : ∑ x : Fin m, w x = 0 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hvs : Finset.univ.weightedVSub v w = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw0]; ext r
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, w, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ha₁, ha₂, hb₁, hb₂]
    have hr := congrFun hrel r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr; linarith
  have hwb2 := hv_indep Finset.univ w hw0 hvs b₂ (Finset.mem_univ b₂)
  simp only [w, ↓reduceIte, hb2b1, hb2a2, hb2a1] at hwb2; norm_num at hwb2
/-- **Vertex-preserving Minkowski sum (`Section 3`, p. 10):** `R = P + Q` where every sum of an
extreme point of `P` and an extreme point of `Q` is an extreme point of `R`. -/
def IsVertexPreservingMinkowskiSum {k : ℕ} (P Q R : Set (Fin k → ℚ)) : Prop :=
  R = P + Q ∧ ∀ v w, IsExtremePoint P v → IsExtremePoint Q w → IsExtremePoint R (v + w)
/-- **Non-trivial vertex-preserving Minkowski sum:** `R = P + Q` where `P, Q` are finite-vertex
polytopes each with at least two distinct extreme points. -/
def IsNonTrivialVPMinkowskiSum {k : ℕ} (R : Set (Fin k → ℚ)) : Prop :=
  ∃ P Q : Set (Fin k → ℚ), (∃ S : Finset (Fin k → ℚ), P = convexHull ℚ (S : Set (Fin k → ℚ))) ∧
    (∃ T : Finset (Fin k → ℚ), Q = convexHull ℚ (T : Set (Fin k → ℚ))) ∧
    (∃ v₁ v₂, v₁ ≠ v₂ ∧ IsExtremePoint P v₁ ∧ IsExtremePoint P v₂) ∧
    (∃ w₁ w₂, w₁ ≠ w₂ ∧ IsExtremePoint Q w₁ ∧ IsExtremePoint Q w₂) ∧
    IsVertexPreservingMinkowskiSum P Q R
/-- **Parallel-segment edge property (`Section 3`, p. 10):** in any non-trivial vertex-preserving
Minkowski sum `R = P + Q`, every exposed edge `[u₁, u₂]` of `R` admits a disjoint parallel
segment `[w₁, w₂]` of extreme points of `R` with `w₂ - w₁ = u₂ - u₁`. -/
theorem nonTrivialVPMinkowskiSum_parallel_edge {k : ℕ} {R : Set (Fin k → ℚ)}
    (hVP : IsNonTrivialVPMinkowskiSum R) {u₁ u₂ : Fin k → ℚ}
    (hu₁ : IsExtremePoint R u₁) (hu₂ : IsExtremePoint R u₂)
    (hedge : ∃ c : Fin k → ℚ, ∃ γ : ℚ, (∀ x ∈ R, c ⬝ᵥ x ≤ γ) ∧ c ⬝ᵥ u₁ = γ ∧ c ⬝ᵥ u₂ = γ ∧
      ∀ v, IsExtremePoint R v → c ⬝ᵥ v = γ → v = u₁ ∨ v = u₂) :
    ∃ w₁ w₂ : Fin k → ℚ, IsExtremePoint R w₁ ∧ IsExtremePoint R w₂ ∧ w₁ ≠ u₁ ∧ w₂ ≠ u₂ ∧ w₂ - w₁ = u₂ - u₁ := by
  rcases hVP with ⟨P, Q, ⟨_, _⟩, ⟨_, _⟩, ⟨p₁, p₂, hp12, hp₁, hp₂⟩, ⟨q₁, q₂, hq12, hq₁, hq₂⟩, hRsum, hRext⟩
  have hdecomp : ∀ u, IsExtremePoint R u →
      ∃ p q, IsExtremePoint P p ∧ IsExtremePoint Q q ∧ u = p + q := fun u hu => by
    rcases Set.mem_add.mp (hRsum ▸ hu.1) with ⟨p, hp, q, hq, rfl⟩
    refine ⟨p, q, ⟨hp, fun y hy z hz t ht0 ht1 hcomb => ?_⟩, ⟨hq, fun y hy z hz t ht0 ht1 hcomb => ?_⟩, rfl⟩
    · have hc : p + q = t • (y + q) + (1 - t) • (z + q) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, add_sub_cancel, one_smul, ← hcomb]
      obtain ⟨h1, h2⟩ := hu.2 _ (hRsum.symm ▸ Set.add_mem_add hy hq)
        _ (hRsum.symm ▸ Set.add_mem_add hz hq) t ht0 ht1 hc
      exact ⟨add_right_cancel h1, add_right_cancel h2⟩
    · have hc : p + q = t • (p + y) + (1 - t) • (p + z) := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, add_sub_cancel, one_smul, ← hcomb]
      obtain ⟨h1, h2⟩ := hu.2 _ (hRsum.symm ▸ Set.add_mem_add hp hy)
        _ (hRsum.symm ▸ Set.add_mem_add hp hz) t ht0 ht1 hc
      exact ⟨add_left_cancel h1, add_left_cancel h2⟩
  obtain ⟨a₁, b₁, ha₁, hb₁, hu₁eq⟩ := hdecomp u₁ hu₁; obtain ⟨a₂, b₂, ha₂, hb₂, hu₂eq⟩ := hdecomp u₂ hu₂
  obtain ⟨c, γ, hc_valid, hcu₁, hcu₂, hc_uniq⟩ := hedge
  have hmax : ∀ a b, IsExtremePoint P a → IsExtremePoint Q b → c ⬝ᵥ a + c ⬝ᵥ b ≤ γ := fun a b ha hb => by
    rw [← dotProduct_add]; exact hc_valid (a + b) (hRsum.symm ▸ Set.add_mem_add ha.1 hb.1)
  have hsum1 : c ⬝ᵥ a₁ + c ⬝ᵥ b₁ = γ := by rw [← dotProduct_add, ← hu₁eq]; exact hcu₁
  have hsum2 : c ⬝ᵥ a₂ + c ⬝ᵥ b₂ = γ := by rw [← dotProduct_add, ← hu₂eq]; exact hcu₂
  have hca_eq : c ⬝ᵥ a₁ = c ⬝ᵥ a₂ := by linarith [hmax a₁ b₂ ha₁ hb₂, hmax a₂ b₁ ha₂ hb₁]
  have hsame : a₁ = a₂ ∨ b₁ = b₂ := by
    rcases hc_uniq (a₁ + b₂) (hRext a₁ b₂ ha₁ hb₂) (by rw [dotProduct_add]; linarith) with h | h
    · right; rw [hu₁eq] at h; exact (add_left_cancel h).symm
    · left; rw [hu₂eq] at h; exact add_right_cancel h
  rcases hsame with ha_eq | hb_eq
  · subst ha_eq
    obtain ⟨p', hp', hp'ne⟩ : ∃ p', IsExtremePoint P p' ∧ p' ≠ a₁ := by
      by_cases h1 : p₁ = a₁; · exact ⟨p₂, hp₂, fun h => hp12 (h1.trans h.symm)⟩
      · exact ⟨p₁, hp₁, h1⟩
    exact ⟨p' + b₁, p' + b₂, hRext p' b₁ hp' hb₁, hRext p' b₂ hp' hb₂,
      fun h => hp'ne (add_right_cancel (h.trans hu₁eq)),
      fun h => hp'ne (add_right_cancel (h.trans hu₂eq)), by rw [hu₁eq, hu₂eq]; abel⟩
  · subst hb_eq
    obtain ⟨q', hq', hq'ne⟩ : ∃ q', IsExtremePoint Q q' ∧ q' ≠ b₁ := by
      by_cases h1 : q₁ = b₁; · exact ⟨q₂, hq₂, fun h => hq12 (h1.trans h.symm)⟩
      · exact ⟨q₁, hq₁, h1⟩
    exact ⟨a₁ + q', a₂ + q', hRext a₁ q' ha₁ hq', hRext a₂ q' ha₂ hq',
      fun h => hq'ne (add_left_cancel (h.trans hu₁eq)),
      fun h => hq'ne (add_left_cancel (h.trans hu₂eq)), by rw [hu₁eq, hu₂eq]; abel⟩
/-- **Any `≤ k + 1` distinct points on the moment curve in `ℚ^k` are affinely independent.** -/
theorem momentPt_affineIndependent {k m : ℕ} (hm : m ≤ k + 1) (t : Fin m → ℚ)
    (ht : Function.Injective t) : AffineIndependent ℚ (fun i => momentPt k (t i)) := by
  intro s w hw0 hvs i hi; rw [Finset.weightedVSub_eq_linear_combination s hw0] at hvs
  let p : ℚ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (t j)); have hdeg : p.natDegree ≤ k := by
    refine le_trans (natDegree_prod_le (Finset.univ.erase i) fun j => X - C (t j)) ?_
    calc ∑ j ∈ Finset.univ.erase i, (X - C (t j)).natDegree
        ≤ ∑ _j ∈ Finset.univ.erase i, 1 :=
          Finset.sum_le_sum (f := fun j => (X - C (t j)).natDegree) fun _ _ => natDegree_X_sub_C_le _
      _ = m - 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ k := by omega
  have hpi : p.eval (t i) ≠ 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (ht h.symm)
  have hpj : ∀ j : Fin m, j ≠ i → p.eval (t j) = 0 := fun j hji => by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (sub_self _)
  have hsum_eval : ∑ j ∈ s, w j * p.eval (t j) = 0 := by
    have hdot : ∑ j ∈ s, w j * (polyCoeffsVec k p ⬝ᵥ momentPt k (t j)) = 0 := by
      have h0 := congrArg (fun v : Fin k → ℚ => polyCoeffsVec k p ⬝ᵥ v) hvs
      simpa only [dotProduct_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] using h0
    have hev : ∀ j : Fin m, p.eval (t j) = p.coeff 0 - polyCoeffsVec k p ⬝ᵥ momentPt k (t j) := fun j => by
      rw [← polyEvalVec_momentPt (d := k) hdeg (t j)]
      simp only [polyEvalVec, polyCoeffsVec, dotProduct, neg_mul, Finset.sum_neg_distrib]; ring
    calc _ = ∑ j ∈ s, w j * (p.coeff 0 - polyCoeffsVec k p ⬝ᵥ momentPt k (t j)) :=
          Finset.sum_congr rfl fun j _ => by rw [hev j]
      _ = (∑ j ∈ s, w j) * p.coeff 0 - ∑ j ∈ s, w j * (polyCoeffsVec k p ⬝ᵥ momentPt k (t j)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hw0, zero_mul, hdot, sub_zero]
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hpj j hji, mul_zero]) (fun h => absurd hi h)] at hsum_eval
  exact (mul_eq_zero.mp hsum_eval).resolve_right hpi
/-- **Any `≤ k + 1` distinct columns `starCol k N (d i)` (`k < N`) are affinely independent.** -/
theorem starCol_affineIndependent {k N m : ℕ} (hkN : k < N) (hm : m ≤ k + 1)
    (d : Fin m → Fin N) (hd : Function.Injective d) :
    AffineIndependent ℚ (fun i => starCol k N (d i)) := by
  have hmom := momentPt_affineIndependent hm (fun i => ((d i).val : ℚ))
    (fun a b h => hd (Fin.ext (Nat.cast_injective h)))
  have hcomp : (fun i => starCol k N (d i)) =
      (stirlingLinearEquiv k N hkN).toAffineEquiv.toAffineMap ∘ (fun i => momentPt k ((d i).val : ℚ)) := by
    ext i r; exact (congrFun (stirlingLinearEquiv_momentPt hkN (d i)) r).symm
  rw [hcomp]
  exact hmom.map' (stirlingLinearEquiv k N hkN).toAffineEquiv.toAffineMap (stirlingLinearEquiv k N hkN).injective
/-- **Every nonzero linear functional on `ℚ^k` vanishes on at most `k` columns `starCol k N d`.** -/
theorem card_filter_starCol_eq_le {k N : ℕ} (hkN : k < N) (c : Fin k → ℚ) (hc : c ≠ 0) (γ : ℚ) :
    (Finset.univ.filter fun d : Fin N => c ⬝ᵥ starCol k N d = γ).card ≤ k := by
  let a : Fin k → ℚ := (stirlingScaleMat k N)ᵀ *ᵥ c; have ha0 : a ≠ 0 := fun h => hc (by
    have hinv := congrArg (fun v => (stirlingScaleMat k N)⁻¹ᵀ *ᵥ v) h
    simp only [a, Matrix.mulVec_mulVec, Matrix.mulVec_zero] at hinv; have hunit : IsUnit (stirlingScaleMat k N).det :=
      isUnit_iff_ne_zero.mpr (ne_of_gt (stirlingScaleMat_det_pos hkN))
    have hT : (stirlingScaleMat k N)⁻¹ᵀ * (stirlingScaleMat k N)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.transpose_one]
    rw [hT, Matrix.one_mulVec] at hinv; exact hinv)
  let p : ℚ[X] := C (-γ) + ∑ i : Fin k, C (a i) * X ^ (i.val + 1); have hp_deg : p.natDegree ≤ k := by
    refine le_trans (natDegree_add_le _ _) (max_le (by simp [natDegree_C]) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine le_trans (natDegree_C_mul_le _ _) ?_; rw [natDegree_X_pow]; omega
  have hp_ne : p ≠ 0 := fun hp0 => ha0 (funext fun i => by
    have hci := congrArg (fun q : ℚ[X] => q.coeff (i.val + 1)) hp0
    simp only [p, coeff_add, coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add, finsetSum_coeff,
      coeff_C_mul, coeff_X_pow, coeff_zero] at hci
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [show i.val ≠ j.val from fun h => hji (Fin.ext h.symm)])
      (fun h => absurd (Finset.mem_univ i) h)] at hci; simpa using hci)
  have hp_eval : ∀ d : Fin N, p.eval (d.val : ℚ) = c ⬝ᵥ starCol k N d - γ := fun d => by
    simp only [p, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
    have hdot : ∑ i : Fin k, a i * (d.val : ℚ) ^ (i.val + 1) = c ⬝ᵥ starCol k N d := by
      change a ⬝ᵥ momentPt k (d.val : ℚ) = c ⬝ᵥ starCol k N d
      rw [← stirlingLinearEquiv_momentPt hkN d]; change a ⬝ᵥ _ = c ⬝ᵥ (stirlingScaleMat k N *ᵥ _)
      dsimp only [a]; rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    linarith
  have hsub : (Finset.univ.filter fun d : Fin N => c ⬝ᵥ starCol k N d = γ).image
      (fun d : Fin N => (d.val : ℚ)) ⊆ p.roots.toFinset := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (by
      rw [Polynomial.IsRoot, hp_eval d, (Finset.mem_filter.mp hd).2, sub_self]))
  rw [← Finset.card_image_of_injective (Finset.univ.filter _)
    (show Function.Injective (fun d : Fin N => (d.val : ℚ)) from fun a b h => Fin.ext (Nat.cast_injective h))]
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' p) hp_deg))
private lemma galeEven_neighbor_mem {k N : ℕ} {S : Finset ℤ} (hS : IsGaleEven 0 (N - 1 : ℕ) k S) {x : ℤ} (hxS : x ∈ S)
    (hx0 : 0 < x) (hxN : x < ((N - 1 : ℕ) : ℤ)) : x - 1 ∈ S ∨ x + 1 ∈ S := by
  by_contra hboth; push Not at hboth
  have hfilt : S.filter (fun j => x - 1 ≤ j ∧ j ≤ x + 1) = {x} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun ⟨hjS, h1, h2⟩ => by
      by_contra hne
      rcases (by omega : j = x - 1 ∨ j = x + 1) with rfl | rfl
      · exact hboth.1 hjS
      · exact hboth.2 hjS, fun h => by subst h; exact ⟨hxS, by omega, by omega⟩⟩
  have hev := hS.2.2 (x - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (x + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) hboth.1 hboth.2
  rw [hfilt, Finset.card_singleton] at hev; exact Nat.not_even_one hev
/-- **A Gale-even facet set `S` of size `k ≥ 3` in `{0, ..., N - 1}` (odd `N`) contains at least
two distinct even integers and at least one odd integer.** -/
theorem galeEven_even_odd_witnesses {k N : ℕ} (hN : 5 ≤ N) (hNodd : Odd N) (hk3 : 3 ≤ k)
    (_hkN : k < N) {S : Finset ℤ} (hS : IsGaleEven 0 (N - 1 : ℕ) k S) :
    (∃ d₁ d₂ : Fin N, d₁ ≠ d₂ ∧ Even d₁.val ∧ Even d₂.val ∧ (d₁.val : ℤ) ∈ S ∧ (d₂.val : ℤ) ∈ S) ∧
    (∃ d₀ : Fin N, Odd d₀.val ∧ (d₀.val : ℤ) ∈ S) := by
  rcases hNodd with ⟨m, hm⟩
  have hmem_fin : ∀ x ∈ S, 0 ≤ x ∧ x ≤ (N - 1 : ℕ) := fun x hx => Finset.mem_Icc.mp (hS.1 hx); refine ⟨?_, ?_⟩
  · by_contra hno2
    have hle1 : (S.filter fun x => Even x.toNat).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      have hxS := (Finset.mem_filter.mp hx).1; have hyS := (Finset.mem_filter.mp hy).1
      have ⟨hx0, hx1⟩ := hmem_fin x hxS; have ⟨hy0, hy1⟩ := hmem_fin y hyS
      exact hno2 ⟨⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩,
        fun h => hxy (by have := congrArg Fin.val h; dsimp at this; omega),
        (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2,
        by simpa [Int.toNat_of_nonneg hx0] using hxS, by simpa [Int.toNat_of_nonneg hy0] using hyS⟩
    have hodd_card : 2 ≤ (S.filter fun x => ¬ Even x.toNat).card := by
      have := Finset.card_filter_add_card_filter_not (s := S) (fun x => Even x.toNat); rw [hS.2.1] at this; omega
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter fun x => ¬ Even x.toNat).card)
    wlog hlt : o₁ < o₂ generalizing o₁ o₂
    · exact this o₂ ho₂ o₁ ho₁ ho12.symm (lt_of_le_of_ne (le_of_not_gt hlt) ho12.symm)
    have ho₁S := (Finset.mem_filter.mp ho₁).1; have ho₂S := (Finset.mem_filter.mp ho₂).1
    have ⟨ho₁0, ho₁1⟩ := hmem_fin o₁ ho₁S; have ⟨ho₂0, ho₂1⟩ := hmem_fin o₂ ho₂S
    rcases Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ho₁).2 with ⟨r₁, hr₁⟩
    rcases Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ho₂).2 with ⟨r₂, hr₂⟩
    have huniq_ev : ∀ x y : ℤ, x ∈ S → y ∈ S → Even x.toNat → Even y.toNat → x = y := by
      intro x y hxS hyS hxev hyev; by_contra hne; have h2 : 2 ≤ (S.filter fun z => Even z.toNat).card := by
        calc 2 = ({x, y} : Finset ℤ).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
      omega
    have hmid : o₁ + 1 ∈ S ∧ o₂ = o₁ + 2 ∧ o₁ - 1 ∉ S ∧ o₂ + 1 ∉ S := by
      rcases galeEven_neighbor_mem hS ho₁S (by omega) (by omega) with h1 | h1 <;>
        rcases galeEven_neighbor_mem hS ho₂S (by omega) (by omega) with h2 | h2
      · have := huniq_ev _ _ h1 h2 ⟨r₁, by omega⟩ ⟨r₂, by omega⟩; omega
      · have := huniq_ev _ _ h1 h2 ⟨r₁, by omega⟩ ⟨r₂ + 1, by omega⟩; omega
      · have := huniq_ev _ _ h1 h2 ⟨r₁ + 1, by omega⟩ ⟨r₂, by omega⟩
        exact ⟨h1, by omega,
          fun hm1 => by have := huniq_ev _ _ hm1 h1 ⟨r₁, by omega⟩ ⟨r₁ + 1, by omega⟩; omega,
          fun hp2' => by have := huniq_ev _ _ hp2' h1 ⟨r₂ + 1, by omega⟩ ⟨r₁ + 1, by omega⟩; omega⟩
      · have := huniq_ev _ _ h1 h2 ⟨r₁ + 1, by omega⟩ ⟨r₂ + 1, by omega⟩; omega
    have hfilt3 : S.filter (fun j => o₁ - 1 ≤ j ∧ j ≤ o₂ + 1) = {o₁, o₁ + 1, o₂} := Finset.ext fun j => by
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hjS, h1, h2⟩ => by
          rcases (by omega : j = o₁ - 1 ∨ j = o₁ ∨ j = o₁ + 1 ∨ j = o₂ ∨ j = o₂ + 1) with
            rfl | rfl | rfl | rfl | rfl
          exact absurd hjS hmid.2.2.1; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          exact Or.inr (Or.inr rfl); exact absurd hjS hmid.2.2.2,
        fun h => h.elim (fun h => h.symm ▸ ⟨ho₁S, by omega, by omega⟩)
          (fun h => h.elim (fun h => h.symm ▸ ⟨hmid.1, by omega, by omega⟩)
            (fun h => h.symm ▸ ⟨ho₂S, by omega, by omega⟩))⟩
    have hev3 := hS.2.2 (o₁ - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (o₂ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) hmid.2.2.1 hmid.2.2.2
    rw [hfilt3, Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)] at hev3
    rcases hev3 with ⟨t, ht⟩; omega
  · by_contra hno; push Not at hno
    have hall_ev : ∀ x ∈ S, Even x.toNat := fun x hx => by
      have ⟨h0, h1⟩ := hmem_fin x hx; by_contra hnot
      exact hno ⟨x.toNat, by omega⟩ (Nat.not_even_iff_odd.mp hnot) (by simpa [Int.toNat_of_nonneg h0] using hx)
    have hex_int : ∃ x ∈ S, 0 < x ∧ x < ((N - 1 : ℕ) : ℤ) := by
      by_contra hno'; push Not at hno'
      have hle := Finset.card_le_card (show S ⊆ ({0, ((N - 1 : ℕ) : ℤ)} : Finset ℤ) from fun x hx => by
        have ⟨h0, h1⟩ := hmem_fin x hx; have := hno' x hx; simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      rw [hS.2.1] at hle; have := (Finset.card_le_two (a := (0 : ℤ)) (b := ((N - 1 : ℕ) : ℤ))); omega
    obtain ⟨x, hxS, hx0, hxN⟩ := hex_int; have ⟨h0, _⟩ := hmem_fin x hxS; rcases hall_ev x hxS with ⟨a, ha⟩
    rcases galeEven_neighbor_mem hS hxS hx0 hxN with h1 | h1 <;> (rcases hall_ev _ h1 with ⟨b, hb⟩; omega)
private noncomputable def lagrangeIndicator (S T : Finset ℤ) : ℚ[X] :=
  ∑ s ∈ T, C ((∏ r ∈ S.erase s, ((s : ℚ) - (r : ℚ)))⁻¹) * ∏ r ∈ S.erase s, (X - C (r : ℚ))
private lemma lagrangeIndicator_natDegree_le {S T : Finset ℤ} : (lagrangeIndicator S T).natDegree ≤ S.card :=
  natDegree_sum_le_of_forall_le _ _ fun s _ => le_trans (natDegree_C_mul_le _ _)
    (le_trans (le_trans (natDegree_prod_le (S.erase s) (fun r => X - C (r : ℚ))) (by
      have := Finset.sum_le_sum (s := S.erase s) (f := fun r : ℤ => (X - C (r : ℚ)).natDegree)
        (g := fun _ => 1) fun _ _ => natDegree_X_sub_C_le _; simpa using this)) Finset.card_erase_le)
private lemma lagrangeIndicator_eval {S T : Finset ℤ} {x : ℤ} (hxS : x ∈ S) :
    (lagrangeIndicator S T).eval (x : ℚ) = if x ∈ T then 1 else 0 := by
  simp only [lagrangeIndicator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  by_cases hxT : x ∈ T
  · simp only [hxT, ↓reduceIte]
    rw [Finset.sum_eq_single x (fun s _ hsx => by
        have h0 : ∏ r ∈ S.erase s, ((x : ℚ) - (r : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsx.symm, hxS⟩) (sub_self (x : ℚ))
        rw [h0, mul_zero]) (fun h => absurd hxT h)]
    exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun r hr =>
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hr).1 (by exact_mod_cast h.symm))
  · simp only [hxT, ↓reduceIte]; exact Finset.sum_eq_zero fun s hsT => by
      have h0 : ∏ r ∈ S.erase s, ((x : ℚ) - (r : ℚ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hxT (by rwa [h]), hxS⟩) (sub_self (x : ℚ))
      rw [h0, mul_zero]
/-- **`Proposition 7` (Part 1 — Inherited Faces, `k ≥ 3`, odd `N ≥ 5`, `k < N`):**
1. Every exposed face `F` of `P̃_{k;N}` intersects `P_{k;N}` in an exposed face `F ∩ P_{k;N}`.
2. Every exposed face `F'` of `P_{k;N}` containing an even vertex `n^d` equals `F ∩ P_{k;N}`
   for an exposed face `F` of `P̃_{k;N}`.
3. For every Gale-even facet `F_S` of `P̃_{k;N}`, the inherited facet `F̂_S = F_S ∩ P_{k;N}` is
   nonempty, is NOT a simplex, and is NOT a non-trivial vertex-preserving Minkowski sum. -/
theorem prop7_inherited_faces {k N : ℕ} (hN : 5 ≤ N) (hNodd : Odd N) (hk3 : 3 ≤ k) (hkN : k < N) :
    (∀ F, IsExposedFace (kStarRelaxPolytope k N) F → IsExposedFace (kStarPolytope k N) (F ∩ kStarPolytope k N)) ∧
    (∀ F', IsExposedFace (kStarPolytope k N) F' → (∃ d : Fin N, Even d.val ∧ starCol k N d ∈ F') →
      ∃ F, IsExposedFace (kStarRelaxPolytope k N) F ∧ F' = F ∩ kStarPolytope k N) ∧
    (∀ S : Finset ℤ, IsGaleEven 0 (N - 1 : ℕ) k S → let pS := galePoly 0 (N - 1 : ℕ) S
      let F := {x ∈ kStarRelaxPolytope k N | polyStarNormal k N pS ⬝ᵥ x = pS.coeff 0}
      let Fhat := F ∩ kStarPolytope k N
      IsExposedFace (kStarPolytope k N) Fhat ∧ Fhat.Nonempty ∧
      ¬ IsSimplexSet Fhat ∧ ¬ IsNonTrivialVPMinkowskiSum Fhat) := by
  have hsumN := pred_div_add_inv_eq_one (by omega : 1 ≤ N); have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have h1Npos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos (Nat.cast_pos.mpr (by omega)); refine ⟨?_, ?_, ?_⟩
  · rintro F ⟨c, γ, hc, rfl⟩
    refine ⟨c, γ, fun x hx => hc x (kStarPolytope_subset_relax (by omega) hx), Set.ext fun x => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨kStarPolytope_subset_relax (by omega) h1, h2⟩, h1⟩⟩
  · rintro F' ⟨c, γ, hc, rfl⟩ ⟨d, hdev, hdF'⟩; have hcd : c ⬝ᵥ starCol k N d = γ := hdF'.2
    have hvalid_rel : ∀ x ∈ kStarRelaxPolytope k N, c ⬝ᵥ x ≤ γ := convexHull_min (by
        rintro _ ⟨e, rfl⟩; change c ⬝ᵥ starCol k N e ≤ γ
        by_cases heev : Even e.val
        · exact hc _ (kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸ subset_convexHull ℚ _ (Or.inl ⟨e, heev, rfl⟩))
        · have hpair_le : c ⬝ᵥ starPairPt k N e d ≤ γ := hc _ (kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸
            subset_convexHull ℚ _ (Or.inr ⟨e, d, Nat.not_even_iff_odd.mp heev, hdev, rfl⟩))
          unfold starPairPt at hpair_le
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hcd] at hpair_le
          have hγ : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * γ + (1 / (N : ℚ)) * γ = γ := by rw [← add_mul, hsumN, one_mul]
          nlinarith) (convex_le_dot c γ)
    refine ⟨{x ∈ kStarRelaxPolytope k N | c ⬝ᵥ x = γ}, ⟨c, γ, hvalid_rel, rfl⟩, Set.ext fun x => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨kStarPolytope_subset_relax (by omega) h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩⟩
  · intro S hS pS F Fhat; have hdegS : pS.natDegree ≤ k := by rw [galePoly_natDegree, hS.2.1]
    have hnnS : ∀ e : Fin N, 0 ≤ pS.eval (e.val : ℚ) := fun e => by
      simpa using galePoly_eval_nonneg hS (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by omega⟩)
    have hzeroS : ∀ e : Fin N, pS.eval (e.val : ℚ) = 0 ↔ (e.val : ℤ) ∈ S := fun e => by
      have h1 := galePoly_eval_eq_prod_abs hS (i := (e.val : ℤ))
        (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by have := e.isLt; omega⟩)
      simp only [Int.cast_natCast] at h1; rw [h1, Finset.prod_eq_zero_iff]
      exact ⟨fun ⟨j, hjS, h0⟩ => (show j = (e.val : ℤ) by exact_mod_cast sub_eq_zero.mp (abs_eq_zero.mp h0)) ▸ hjS,
             fun heS => ⟨_, heS, by simp⟩⟩
    have hle_col : ∀ e : Fin N, polyStarNormal k N pS ⬝ᵥ starCol k N e ≤ pS.coeff 0 := fun e => by
      linarith [polyStarNormal_eval_starCol hkN hdegS e, hnnS e]
    have hvalidF : ∀ x ∈ kStarRelaxPolytope k N, polyStarNormal k N pS ⬝ᵥ x ≤ pS.coeff 0 :=
      convexHull_min (by rintro _ ⟨e, rfl⟩; exact hle_col e) (convex_le_dot _ _)
    have hFhat_eq : Fhat = {x ∈ kStarPolytope k N | polyStarNormal k N pS ⬝ᵥ x = pS.coeff 0} := Set.ext fun x => by
      simp only [Fhat, F, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨kStarPolytope_subset_relax (by omega) h1, h2⟩, h1⟩⟩
    have hFhat_exp : IsExposedFace (kStarPolytope k N) Fhat :=
      ⟨polyStarNormal k N pS, pS.coeff 0, fun x hx => hvalidF x (kStarPolytope_subset_relax (by omega) hx), hFhat_eq⟩
    have hgen_le : ∀ v ∈ kStarGenSet k N, polyStarNormal k N pS ⬝ᵥ v ≤ pS.coeff 0 := by
      rintro _ (⟨e, _, rfl⟩ | ⟨o, e, _, _, rfl⟩)
      · exact hle_col e
      · exact dot_starPairPt_le (by omega) (hle_col o) (hle_col e)
    let genS : Set (Fin k → ℚ) := {v | (∃ e : Fin N, Even e.val ∧ (e.val : ℤ) ∈ S ∧ v = starCol k N e) ∨
      (∃ o e : Fin N, Odd o.val ∧ Even e.val ∧ (o.val : ℤ) ∈ S ∧ (e.val : ℤ) ∈ S ∧ v = starPairPt k N o e)}
    have hFhat_hull : Fhat = convexHull ℚ genS := by
      rw [hFhat_eq, kStarPolytope_eq_convexHull_gen (by omega) hNodd, exposedFace_convexHull_eq hgen_le]
      congr 1; ext v; simp only [Set.mem_ofPred_eq, genS]; refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with ⟨⟨e, heev, rfl⟩ | ⟨o, e, ho, heev, rfl⟩, hveq⟩
        · exact Or.inl ⟨e, heev, (hzeroS e).mp (by linarith [polyStarNormal_eval_starCol hkN hdegS e]), rfl⟩
        · obtain ⟨ho_eq, he_eq⟩ := dot_starPairPt_eq_iff (by omega) (hle_col o) (hle_col e) hveq
          exact Or.inr ⟨o, e, ho, heev, (hzeroS o).mp (by linarith [polyStarNormal_eval_starCol hkN hdegS o]),
            (hzeroS e).mp (by linarith [polyStarNormal_eval_starCol hkN hdegS e]), rfl⟩
      · rcases h with ⟨e, heev, heS, rfl⟩ | ⟨o, e, ho, heev, hoS, heS, rfl⟩
        · exact ⟨Or.inl ⟨e, heev, rfl⟩, by linarith [polyStarNormal_eval_starCol hkN hdegS e, (hzeroS e).mpr heS]⟩
        · refine ⟨Or.inr ⟨o, e, ho, heev, rfl⟩, ?_⟩
          unfold starPairPt; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have h1 := polyStarNormal_eval_starCol hkN hdegS o; rw [(hzeroS o).mpr hoS] at h1
          have h2 := polyStarNormal_eval_starCol hkN hdegS e; rw [(hzeroS e).mpr heS] at h2
          linear_combination pS.coeff 0 * hsumN - (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * h1 - (1 / (N : ℚ)) * h2
    have hF_hull : F = convexHull ℚ {v | ∃ e : Fin N, (e.val : ℤ) ∈ S ∧ v = starCol k N e} := by
      change {x ∈ convexHull ℚ (Set.range (starCol k N)) | _} = _
      rw [exposedFace_convexHull_eq (by rintro _ ⟨e, rfl⟩; exact hle_col e)]
      congr 1; ext v; simp only [Set.mem_ofPred_eq, Set.mem_range]; constructor
      · rintro ⟨⟨e, rfl⟩, heq⟩; exact ⟨e, (hzeroS e).mp (by linarith [polyStarNormal_eval_starCol hkN hdegS e]), rfl⟩
      · rintro ⟨e, heS, rfl⟩
        exact ⟨⟨e, rfl⟩, by linarith [polyStarNormal_eval_starCol hkN hdegS e, (hzeroS e).mpr heS]⟩
    obtain ⟨⟨d₁, d₂, hd12, hd1ev, hd2ev, hd1S, hd2S⟩, ⟨d₀, hd0odd, hd0S⟩⟩ :=
      galeEven_even_odd_witnesses hN hNodd hk3 hkN hS
    have hext_of_P : ∀ v ∈ Fhat, IsExtremePoint (kStarPolytope k N) v → IsExtremePoint Fhat v :=
      fun v hvF hvP => ⟨hvF, fun y hy z hz t ht0 ht1 hcomb => hvP.2 y hy.2 z hz.2 t ht0 ht1 hcomb⟩
    have hd1_ext : IsExtremePoint Fhat (starCol k N d₁) := hext_of_P _
      (hFhat_hull.symm ▸ subset_convexHull ℚ _ (Or.inl ⟨d₁, hd1ev, hd1S, rfl⟩))
      (starCol_isExtremePoint_of_even (by omega) hNodd (by omega) hkN d₁ hd1ev)
    have hd2_ext : IsExtremePoint Fhat (starCol k N d₂) := hext_of_P _
      (hFhat_hull.symm ▸ subset_convexHull ℚ _ (Or.inl ⟨d₂, hd2ev, hd2S, rfl⟩))
      (starCol_isExtremePoint_of_even (by omega) hNodd (by omega) hkN d₂ hd2ev)
    have hlag_edge : ∀ (a b : Fin N), let q := lagrangeIndicator S (S \ {(a.val : ℤ), (b.val : ℤ)})
        (∀ e : Fin N, (e.val : ℤ) ∈ S → polyStarNormal k N q ⬝ᵥ starCol k N e ≤ q.coeff 0) ∧
        (∀ v ∈ genS, polyStarNormal k N q ⬝ᵥ v ≤ q.coeff 0) ∧
        (∀ e : Fin N, (e.val : ℤ) ∈ S → (polyStarNormal k N q ⬝ᵥ starCol k N e = q.coeff 0 ↔ e = a ∨ e = b)) := by
      intro a b q; have hdegq : q.natDegree ≤ k := hS.2.1 ▸ lagrangeIndicator_natDegree_le
      have hq_ev : ∀ e : Fin N, (e.val : ℤ) ∈ S →
          q.eval (e.val : ℚ) = if e ≠ a ∧ e ≠ b then 1 else 0 := fun e heS => by
        have h1 := lagrangeIndicator_eval (T := S \ {(a.val : ℤ), (b.val : ℤ)}) heS; simp only [Int.cast_natCast] at h1
        change (lagrangeIndicator S _).eval _ = _; rw [h1]
        have hiff : (e.val : ℤ) ∈ S \ {(a.val : ℤ), (b.val : ℤ)} ↔ e ≠ a ∧ e ≠ b := by
          simp only [Finset.mem_sdiff, heS, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h])⟩,
                 fun ⟨h1, h2⟩ => ⟨fun h => h1 (Fin.ext (by omega)), fun h => h2 (Fin.ext (by omega))⟩⟩
        by_cases h : e ≠ a ∧ e ≠ b
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
      have hcol_le : ∀ e : Fin N, (e.val : ℤ) ∈ S → polyStarNormal k N q ⬝ᵥ starCol k N e ≤ q.coeff 0 := fun e heS => by
        have h0 := polyStarNormal_eval_starCol hkN hdegq e; rw [hq_ev e heS] at h0; split_ifs at h0 <;> linarith
      refine ⟨hcol_le, fun _ h => ?_, fun e heS => ?_⟩
      · rcases h with ⟨e, _, heS, rfl⟩ | ⟨o, e, _, _, hoS, heS, rfl⟩
        · exact hcol_le e heS
        · exact dot_starPairPt_le (by omega) (hcol_le o hoS) (hcol_le e heS)
      · have h0 := polyStarNormal_eval_starCol hkN hdegq e; rw [hq_ev e heS] at h0; split_ifs at h0 with hne
        · exact ⟨fun _ => by linarith, fun hc => absurd hc (by tauto)⟩
        · exact ⟨fun _ => by tauto, fun _ => by linarith⟩
    have hpair_ext : ∀ e : Fin N, Even e.val → (e.val : ℤ) ∈ S →
        IsExtremePoint Fhat (starPairPt k N d₀ e) := fun e heev heS => by
      obtain ⟨hcol_le, hgen_q, hchar⟩ := hlag_edge d₀ e
      set q := lagrangeIndicator S (S \ {(d₀.val : ℤ), (e.val : ℤ)}); rw [hFhat_hull]
      refine isExtremePoint_of_exposedFace (convexHull_min hgen_q (convex_le_dot _ _)) ?_
      rw [exposedFace_convexHull_eq hgen_q]
      have h2pt : {v ∈ genS | polyStarNormal k N q ⬝ᵥ v = q.coeff 0} = {starPairPt k N d₀ e, starCol k N e} :=
        Set.ext fun v => by
          simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun ⟨hv, hveq⟩ => ?_, fun h => ?_⟩
          · rcases hv with ⟨x, hxev, hxS, rfl⟩ | ⟨o, x, ho, hxev, hoS, hxS, rfl⟩
            · rcases (hchar x hxS).mp hveq with rfl | rfl
              · exact absurd hxev (Nat.not_even_iff_odd.mpr hd0odd)
              · exact Or.inr rfl
            · obtain ⟨ho_eq, hx_eq⟩ := dot_starPairPt_eq_iff (by omega) (hcol_le o hoS) (hcol_le x hxS) hveq
              have ho' : o = d₀ := ((hchar o hoS).mp ho_eq).resolve_right
                fun h => (Nat.not_even_iff_odd.mpr (h ▸ ho)) heev
              have hx' : x = e := ((hchar x hxS).mp hx_eq).resolve_left
                fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd0odd)) hxev
              subst ho'; subst hx'; exact Or.inl rfl
          · rcases h with rfl | rfl
            · refine ⟨Or.inr ⟨d₀, e, hd0odd, heev, hd0S, heS, rfl⟩, ?_⟩
              unfold starPairPt; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
                (hchar d₀ hd0S).mpr (Or.inl rfl), (hchar e heS).mpr (Or.inr rfl)]; linear_combination q.coeff 0 * hsumN
            · exact ⟨Or.inl ⟨e, heev, heS, rfl⟩, (hchar e heS).mpr (Or.inr rfl)⟩
      rw [h2pt]; exact isExtremePoint_convexHull_pair (fun h =>
        starCol_ne_starPairPt (by omega) hkN (fun h0 => (Nat.not_even_iff_odd.mpr (h0 ▸ hd0odd)) heev) h.symm)
    refine ⟨hFhat_exp, ⟨starCol k N d₁, hd1_ext.1⟩, ?_, ?_⟩
    · have hd02 : d₀ ≠ d₂ := fun h => (Nat.not_even_iff_odd.mpr (h ▸ hd0odd)) hd2ev
      refine not_isSimplexSet_of_trapezoid (c := 1 / (N : ℚ)) hd1_ext hd2_ext (hpair_ext d₁ hd1ev hd1S)
        (hpair_ext d₂ hd2ev hd2S) (Ne.symm (starCol_ne_starPairPt (by omega) hkN hd02))
        (Ne.symm (starCol_ne_starPairPt (by omega) hkN hd02)) (fun h => ?_)
        (funext fun r => by simp only [starPairPt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      have hdiff : (1 / (N : ℚ)) • (starCol k N d₂ - starCol k N d₁) = 0 := funext fun r => by
        have hr := congrFun h r
        simp only [starPairPt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢; linarith
      exact hd12 (starCol_injective (by omega) hkN
        (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (ne_of_gt h1Npos)))).symm
    · intro hVP; obtain ⟨hcol_le, hgen_q, hchar⟩ := hlag_edge d₁ d₂
      set q := lagrangeIndicator S (S \ {(d₁.val : ℤ), (d₂.val : ℤ)})
      have hedge : ∃ c : Fin k → ℚ, ∃ γ : ℚ, (∀ x ∈ Fhat, c ⬝ᵥ x ≤ γ) ∧
          c ⬝ᵥ starCol k N d₁ = γ ∧ c ⬝ᵥ starCol k N d₂ = γ ∧
          ∀ v, IsExtremePoint Fhat v → c ⬝ᵥ v = γ → v = starCol k N d₁ ∨ v = starCol k N d₂ := by
        refine ⟨polyStarNormal k N q, q.coeff 0, hFhat_hull.symm ▸ convexHull_min hgen_q (convex_le_dot _ _),
          (hchar d₁ hd1S).mpr (Or.inl rfl), (hchar d₂ hd2S).mpr (Or.inr rfl), fun v hv hveq => ?_⟩
        have hv_mem : v ∈ convexHull ℚ {u ∈ genS | polyStarNormal k N q ⬝ᵥ u = q.coeff 0} := by
          rw [← exposedFace_convexHull_eq hgen_q]; exact ⟨hFhat_hull ▸ hv.1, hveq⟩
        have h2pt : {u ∈ genS | polyStarNormal k N q ⬝ᵥ u = q.coeff 0} = {starCol k N d₁, starCol k N d₂} :=
          Set.ext fun u => by
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨hu, hueq⟩ => ?_, fun h => h.elim
              (fun h => h ▸ ⟨Or.inl ⟨d₁, hd1ev, hd1S, rfl⟩, (hchar d₁ hd1S).mpr (Or.inl rfl)⟩)
              (fun h => h ▸ ⟨Or.inl ⟨d₂, hd2ev, hd2S, rfl⟩, (hchar d₂ hd2S).mpr (Or.inr rfl)⟩)⟩
            rcases hu with ⟨x, _, hxS, rfl⟩ | ⟨o, x, ho, _, hoS, hxS, rfl⟩
            · exact (hchar x hxS).mp hueq |>.imp (by rintro rfl; rfl) (by rintro rfl; rfl)
            · obtain ⟨ho_eq, _⟩ := dot_starPairPt_eq_iff (by omega) (hcol_le o hoS) (hcol_le x hxS) hueq
              rcases (hchar o hoS).mp ho_eq with rfl | rfl
              · exact absurd hd1ev (Nat.not_even_iff_odd.mpr ho)
              · exact absurd hd2ev (Nat.not_even_iff_odd.mpr ho)
        rw [h2pt] at hv_mem
        have hsub2 : convexHull ℚ ({starCol k N d₁, starCol k N d₂} : Set (Fin k → ℚ)) ⊆ Fhat := by
          rw [hFhat_hull]; exact convexHull_mono (by rintro _ (rfl | rfl); exact Or.inl ⟨d₁, hd1ev, hd1S, rfl⟩
                                                     exact Or.inl ⟨d₂, hd2ev, hd2S, rfl⟩)
        exact mem_of_isExtremePoint_convexHull ⟨hv_mem, fun y hy z hz t ht0 ht1 hcomb =>
          hv.2 y (hsub2 hy) z (hsub2 hz) t ht0 ht1 hcomb⟩
      obtain ⟨w₁, w₂, hw₁, hw₂, hwne1, _, hpar⟩ := nonTrivialVPMinkowskiSum_parallel_edge hVP hd1_ext hd2_ext hedge
      let L : ℚ[X] := lagrangeIndicator S {(d₁.val : ℤ)}
      have hdegL : L.natDegree ≤ k := hS.2.1 ▸ lagrangeIndicator_natDegree_le
      have hL_ev : ∀ e : Fin N, (e.val : ℤ) ∈ S →
          L.coeff 0 - polyStarNormal k N L ⬝ᵥ starCol k N e = if e = d₁ then 1 else 0 := fun e heS => by
        rw [polyStarNormal_eval_starCol hkN hdegL e]
        have h1 := lagrangeIndicator_eval (T := {(d₁.val : ℤ)}) heS; simp only [Int.cast_natCast] at h1
        change (lagrangeIndicator S _).eval _ = _; rw [h1]
        by_cases h : e = d₁; · subst h; simp
        · simp [h, show (e.val : ℤ) ≠ (d₁.val : ℤ) from fun heq => h (Fin.ext (by omega))]
      have hL_bounds : ∀ x ∈ F, 0 ≤ L.coeff 0 - polyStarNormal k N L ⬝ᵥ x ∧
          L.coeff 0 - polyStarNormal k N L ⬝ᵥ x ≤ 1 := fun x hx => by
        rw [hF_hull] at hx
        have hx1 : polyStarNormal k N L ⬝ᵥ x ≤ L.coeff 0 := convexHull_min (by
          rintro _ ⟨e, heS, rfl⟩; change polyStarNormal k N L ⬝ᵥ starCol k N e ≤ L.coeff 0
          have := hL_ev e heS; split_ifs at this <;> linarith) (convex_le_dot _ _) hx
        have hx2 : (-polyStarNormal k N L) ⬝ᵥ x ≤ 1 - L.coeff 0 := convexHull_min (by
          rintro _ ⟨e, heS, rfl⟩; change (-polyStarNormal k N L) ⬝ᵥ starCol k N e ≤ 1 - L.coeff 0
          have := hL_ev e heS; rw [neg_dotProduct]; split_ifs at this <;> linarith) (convex_le_dot _ _) hx
        rw [neg_dotProduct] at hx2; exact ⟨by linarith, by linarith⟩
      have hdiff_L : polyStarNormal k N L ⬝ᵥ (w₂ - w₁) =
          polyStarNormal k N L ⬝ᵥ (starCol k N d₂ - starCol k N d₁) := by rw [hpar]
      rw [dotProduct_sub, dotProduct_sub] at hdiff_L; have hLd1 := hL_ev d₁ hd1S; simp only [↓reduceIte] at hLd1
      have hLd2 := hL_ev d₂ hd2S; simp only [hd12.symm, ↓reduceIte] at hLd2
      have hb1 := hL_bounds w₁ hw₁.1.1; have hb2 := hL_bounds w₂ hw₂.1.1
      have hw1_eq : (-polyStarNormal k N L) ⬝ᵥ w₁ = 1 - L.coeff 0 := by rw [neg_dotProduct]; linarith
      have hF_top : {x ∈ F | (-polyStarNormal k N L) ⬝ᵥ x = 1 - L.coeff 0} = {starCol k N d₁} := by
        rw [hF_hull, exposedFace_convexHull_eq (by
          rintro _ ⟨e, heS, rfl⟩; have := hL_ev e heS; rw [neg_dotProduct]; split_ifs at this <;> linarith),
          show {v ∈ {v | ∃ e : Fin N, (e.val : ℤ) ∈ S ∧ v = starCol k N e} |
            (-polyStarNormal k N L) ⬝ᵥ v = 1 - L.coeff 0} = {starCol k N d₁} from Set.ext fun v => by
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, neg_dotProduct]
            refine ⟨fun ⟨⟨e, heS, hv⟩, heq⟩ => ?_, fun h => h ▸ ⟨⟨d₁, hd1S, rfl⟩, by linarith⟩⟩
            subst hv; have := hL_ev e heS
            by_cases h : e = d₁; exact h ▸ rfl; simp only [h, ↓reduceIte] at this; linarith,
          convexHull_singleton]
      exact hwne1 (by have : w₁ ∈ {x ∈ F | (-polyStarNormal k N L) ⬝ᵥ x = 1 - L.coeff 0} := ⟨hw₁.1.1, hw1_eq⟩
                      rwa [hF_top] at this)
private lemma scale_add_starCol_simplex {k N : ℕ} (hkN : k < N) {T : Finset (Fin N)}
    (hT : T.card ≤ k + 1) {α : ℚ} (hα : α ≠ 0) (shift : Fin k → ℚ) :
    (α • convexHull ℚ ((T : Set (Fin N)).image (starCol k N))) + {shift} =
      convexHull ℚ ((T : Set (Fin N)).image fun d => shift + α • starCol k N d) ∧
    IsSimplexSet (convexHull ℚ ((T : Set (Fin N)).image fun d => shift + α • starCol k N d)) := by
  let μ : (Fin k → ℚ) ≃ᵃ[ℚ] (Fin k → ℚ) :=
    (LinearEquiv.smulOfNeZero ℚ (Fin k → ℚ) α hα).toAffineEquiv.trans (AffineEquiv.vaddConst ℚ shift)
  have hμ : ∀ x, μ x = shift + α • x := fun x => by simp [μ, vadd_eq_add, add_comm]
  have heq : (α • convexHull ℚ ((T : Set (Fin N)).image (starCol k N))) + {shift} =
      convexHull ℚ ((T : Set (Fin N)).image fun d => shift + α • starCol k N d) := by
    have h1 : (α • convexHull ℚ ((T : Set (Fin N)).image (starCol k N))) + {shift} =
        μ.toAffineMap '' convexHull ℚ ((T : Set (Fin N)).image (starCol k N)) := by
      ext x; simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_smul_set, Set.mem_image,
        AffineEquiv.coe_toAffineMap, hμ]
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, rfl, hx⟩ => ⟨u, hu, by rw [← hx, add_comm]⟩,
             fun ⟨u, hu, hx⟩ => ⟨_, ⟨u, hu, rfl⟩, _, rfl, by rw [← hx, add_comm]⟩⟩
    rw [h1, AffineMap.image_convexHull μ.toAffineMap]; congr 1
    ext x; simp only [Set.mem_image, Finset.mem_coe, AffineEquiv.coe_toAffineMap, hμ]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hx⟩ => ⟨e, he, hx⟩, fun ⟨e, he, hx⟩ => ⟨starCol k N e, ⟨e, he, rfl⟩, hx⟩⟩
  refine ⟨heq, ?_⟩; let L := T.toList; let v : Fin T.card → Fin k → ℚ := fun i =>
    shift + α • starCol k N (L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩)
  have hv_indep : AffineIndependent ℚ v := by
    have h0 := starCol_affineIndependent hkN hT
      (fun i : Fin T.card => L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩)
      (fun a b h => Fin.ext (by
        have h' := congrArg Fin.val ((List.Nodup.get_inj_iff (Finset.nodup_toList T)).mp h); exact h'))
    have hc : v = μ.toAffineMap ∘
        (fun i : Fin T.card => starCol k N (L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩)) :=
      funext fun i => (hμ _).symm
    rw [hc]; exact h0.map' μ.toAffineMap μ.injective
  refine ⟨T.card, v, hv_indep, ?_⟩; congr 1; ext x; simp only [Set.mem_image, Set.mem_range, Finset.mem_coe, v]
  exact ⟨fun ⟨e, he, hx⟩ => let ⟨idx, hidx⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr he)
      ⟨⟨idx.val, by rw [← Finset.length_toList]; exact idx.isLt⟩, by
        rw [show (⟨idx.val, _⟩ : Fin L.length) = idx from rfl, hidx, hx]⟩,
    fun ⟨i, hi⟩ => ⟨_, Finset.mem_toList.mp (List.get_mem L _), hi⟩⟩
/-- **`Proposition 7` (Part 2 — Special Faces, `k ≥ 3`, odd `N ≥ 5`, `k < N`):**
Every nonempty proper exposed face `F'` of `P_{k;N}` containing NO even vertex `n^d` has
extreme-point set `{n^{d,d'} : d ∈ I, d' ∈ I'}` for nonempty `I ⊆ odd`, `I' ⊆ even` with
`I.card ≤ k`, `I'.card ≤ k`, equals `((N - 1)/N) • conv{n^d : d ∈ I} + (1/N) • conv{n^{d'} : d' ∈ I'}`
(a vertex-preserving Minkowski sum of two cyclic polytopes), and is either a simplex or a
non-trivial vertex-preserving Minkowski sum. -/
theorem prop7_special_faces {k N : ℕ} (hN : 5 ≤ N) (hNodd : Odd N) (hk3 : 3 ≤ k) (hkN : k < N)
    {F' : Set (Fin k → ℚ)} (hF' : IsExposedFace (kStarPolytope k N) F') (hne : F'.Nonempty)
    (hspec : ∀ d : Fin N, Even d.val → starCol k N d ∉ F') :
    ∃ (I I' : Finset (Fin N)), I.Nonempty ∧ I'.Nonempty ∧ (∀ d ∈ I, Odd d.val) ∧ (∀ d' ∈ I', Even d'.val) ∧
      I.card ≤ k ∧ I'.card ≤ k ∧
      (∀ d ∈ I, ∀ d' ∈ I', IsExtremePoint (kStarPolytope k N) (starPairPt k N d d')) ∧
      F' = ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • convexHull ℚ ((I : Set (Fin N)).image (starCol k N))) +
           ((1 / (N : ℚ)) • convexHull ℚ ((I' : Set (Fin N)).image (starCol k N))) ∧
      (IsSimplexSet F' ∨ IsNonTrivialVPMinkowskiSum F') := by
  obtain ⟨c, γ, hc_valid, rfl⟩ := hF'; have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have h1Npos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hc0 : c ≠ 0 := fun h0 => by
    subst h0; obtain ⟨_, _, hx₀⟩ := hne; simp only [zero_dotProduct] at hx₀
    exact hspec ⟨0, by omega⟩ ⟨0, rfl⟩ ⟨kStarPolytope_eq_convexHull_gen (k := k) (by omega) hNodd ▸
      subset_convexHull ℚ (kStarGenSet k N) (Or.inl ⟨⟨0, by omega⟩, ⟨0, rfl⟩, rfl⟩), by simp [hx₀]⟩
  let f : Fin N → ℚ := fun d => c ⬝ᵥ starCol k N d
  obtain ⟨d_max, hd_max_mem, hd_max⟩ := (Finset.univ.filter fun d : Fin N => Odd d.val).exists_max_image f
    ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩⟩
  obtain ⟨e_max, he_max_mem, he_max⟩ := (Finset.univ.filter fun d : Fin N => Even d.val).exists_max_image f
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩⟩
  set Mo := f d_max; set Me := f e_max
  have heven_lt : ∀ d' : Fin N, Even d'.val → f d' < γ := fun d' he =>
    have hmem : starCol k N d' ∈ kStarPolytope k N := kStarPolytope_eq_convexHull_gen (k := k) (by omega) hNodd ▸
      subset_convexHull ℚ (kStarGenSet k N) (Or.inl ⟨d', he, rfl⟩)
    lt_of_le_of_ne (hc_valid _ hmem) fun heq => hspec d' he ⟨hmem, heq⟩
  have hM_le : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * Mo + (1 / (N : ℚ)) * Me ≤ γ := by
    have hmem : starPairPt k N d_max e_max ∈ kStarPolytope k N :=
      kStarPolytope_eq_convexHull_gen (k := k) (by omega) hNodd ▸ subset_convexHull ℚ (kStarGenSet k N)
        (Or.inr ⟨d_max, e_max, (Finset.mem_filter.mp hd_max_mem).2, (Finset.mem_filter.mp he_max_mem).2, rfl⟩)
    simpa only [starPairPt, dotProduct_add, dotProduct_smul, smul_eq_mul, f] using hc_valid _ hmem
  have hM_eq : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * Mo + (1 / (N : ℚ)) * Me = γ := by
    apply le_antisymm hM_le; obtain ⟨x₀, hx₀P, hx₀eq⟩ := hne
    have hgen_le : ∀ v ∈ kStarGenSet k N,
        c ⬝ᵥ v ≤ max Me ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) * Mo + (1 / (N : ℚ)) * Me) := by
      rintro _ (⟨e, he, rfl⟩ | ⟨o, e, ho, he, rfl⟩)
      · exact le_trans (he_max e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)) (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        unfold starPairPt; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        nlinarith [hd_max o (Finset.mem_filter.mpr ⟨Finset.mem_univ o, ho⟩),
          he_max e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)]
    have hle : c ⬝ᵥ x₀ ≤ max Me ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) * Mo + (1 / (N : ℚ)) * Me) :=
      convexHull_min hgen_le (convex_le_dot c _) (kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸ hx₀P)
    rw [hx₀eq] at hle
    exact (le_max_iff.mp hle).resolve_left (not_le.mpr (heven_lt e_max (Finset.mem_filter.mp he_max_mem).2))
  let I : Finset (Fin N) := Finset.univ.filter fun d : Fin N => Odd d.val ∧ f d = Mo
  let I' : Finset (Fin N) := Finset.univ.filter fun d' : Fin N => Even d'.val ∧ f d' = Me
  have hI_ne : I.Nonempty := ⟨d_max, by simp [I, Mo, (Finset.mem_filter.mp hd_max_mem).2]⟩
  have hI'_ne : I'.Nonempty := ⟨e_max, by simp [I', Me, (Finset.mem_filter.mp he_max_mem).2]⟩
  have hI_card : I.card ≤ k := le_trans (Finset.card_le_card fun d hd =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, (Finset.mem_filter.mp hd).2.2⟩) (card_filter_starCol_eq_le hkN c hc0 Mo)
  have hI'_card : I'.card ≤ k := le_trans (Finset.card_le_card fun d' hd' =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ d', (Finset.mem_filter.mp hd').2.2⟩) (card_filter_starCol_eq_le hkN c hc0 Me)
  have hpair_ext : ∀ d ∈ I, ∀ d' ∈ I',
      IsExtremePoint (kStarPolytope k N) (starPairPt k N d d') := fun d hdI d' hd'I => by
    have hdodd := (Finset.mem_filter.mp hdI).2.1; have hd'ev := (Finset.mem_filter.mp hd'I).2.1
    rw [thm6_kStarPolytope_extremePoint_iff (by omega) hNodd (by omega) hkN]
    right; refine ⟨d, d', ⟨hdodd, hd'ev, ?_⟩, rfl⟩
    by_cases hk3' : k = 3
    · subst hk3'; right; left; refine ⟨rfl, ?_⟩; by_contra hno; push Not at hno
      obtain ⟨e₁, e₂, e₃, a₁, a₂, a₃, b, he₁, he₂, he₃, ha₁, ha₂, ha₃, hb, hsum, heq⟩ :=
        (lemma20_k3_nonvertex hN hNodd d d' hdodd hd'ev hno.1 hno.2.1 hno.2.2.1 hno.2.2.2).1
      have hdot := congrArg (fun x => c ⬝ᵥ x) heq; simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
      have hL : c ⬝ᵥ starPairPt 3 N d d' = γ := by
        simp only [starPairPt, dotProduct_add, dotProduct_smul, smul_eq_mul]
        change (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * f d + (1 / (N : ℚ)) * f d' = γ
        rw [(Finset.mem_filter.mp hdI).2.2, (Finset.mem_filter.mp hd'I).2.2, hM_eq]
      have hR : ∀ e : Fin N, Even e.val → c ⬝ᵥ starPairPt 3 N d e ≤ γ := fun e he => hc_valid _
        (kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸ subset_convexHull ℚ _ (Or.inr ⟨d, e, hdodd, he, rfl⟩))
      have hγ : a₁ * γ + a₂ * γ + a₃ * γ + b * γ = γ := by linear_combination γ * hsum
      nlinarith [mul_le_mul_of_nonneg_left (hR e₁ he₁) (le_of_lt ha₁),
        mul_le_mul_of_nonneg_left (hR e₂ he₂) (le_of_lt ha₂),
        mul_le_mul_of_nonneg_left (hR e₃ he₃) (le_of_lt ha₃), mul_lt_mul_of_pos_left (heven_lt d' hd'ev) hb]
    · exact Or.inr (Or.inr (by omega))
  let P_I := (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • convexHull ℚ ((I : Set (Fin N)).image (starCol k N))
  let Q_I' := (1 / (N : ℚ)) • convexHull ℚ ((I' : Set (Fin N)).image (starCol k N))
  have hF'_eq : {x ∈ kStarPolytope k N | c ⬝ᵥ x = γ} = P_I + Q_I' := by
    rw [kStarPolytope_eq_convexHull_gen (by omega) hNodd, exposedFace_convexHull_eq fun v hv =>
      hc_valid v (kStarPolytope_eq_convexHull_gen (by omega) hNodd ▸ subset_convexHull ℚ _ hv),
      show {v ∈ kStarGenSet k N | c ⬝ᵥ v = γ} =
        ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • ((I : Set (Fin N)).image (starCol k N))) +
        ((1 / (N : ℚ)) • ((I' : Set (Fin N)).image (starCol k N))) from Set.ext fun v => by
        simp only [Set.mem_ofPred_eq, Set.mem_add, Set.mem_smul_set, Set.mem_image, Finset.mem_coe]; constructor
        · rintro ⟨⟨e, he, rfl⟩ | ⟨o, e, ho, he, rfl⟩, hveq⟩
          · exact absurd hveq (ne_of_lt (heven_lt e he))
          · simp only [starPairPt, dotProduct_add, dotProduct_smul, smul_eq_mul] at hveq
            have h1 := hd_max o (Finset.mem_filter.mpr ⟨Finset.mem_univ o, ho⟩)
            have h2 := he_max e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
            exact ⟨_, ⟨starCol k N o, ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ o, ho, by nlinarith⟩, rfl⟩, rfl⟩,
                   _, ⟨starCol k N e, ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, by nlinarith⟩, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨o, hoI, rfl⟩, rfl⟩, _, ⟨_, ⟨e, heI, rfl⟩, rfl⟩, rfl⟩
          refine ⟨Or.inr ⟨o, e, (Finset.mem_filter.mp hoI).2.1, (Finset.mem_filter.mp heI).2.1, rfl⟩, ?_⟩
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
          change (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * f o + (1 / (N : ℚ)) * f e = γ
          rw [(Finset.mem_filter.mp hoI).2.2, (Finset.mem_filter.mp heI).2.2, hM_eq],
      convexHull_add, convexHull_smul, convexHull_smul]
  refine ⟨I, I', hI_ne, hI'_ne, fun d hd => (Finset.mem_filter.mp hd).2.1,
    fun d' hd' => (Finset.mem_filter.mp hd').2.1, hI_card, hI'_card, hpair_ext, hF'_eq, ?_⟩
  by_cases hI1 : I.card = 1
  · left; obtain ⟨d, hId⟩ := Finset.card_eq_one.mp hI1
    obtain ⟨heq1, hsimp⟩ := scale_add_starCol_simplex hkN (by omega : I'.card ≤ k + 1)
      (ne_of_gt h1Npos) ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • starCol k N d)
    have hswap : P_I + Q_I' = Q_I' + {(((N - 1 : ℕ) : ℚ) / (N : ℚ)) • starCol k N d} := by
      dsimp only [P_I, Q_I']
      rw [hId, Finset.coe_singleton, Set.image_singleton, convexHull_singleton, Set.smul_set_singleton, add_comm]
    rwa [hF'_eq, hswap, heq1]
  · by_cases hI'1 : I'.card = 1
    · left; obtain ⟨d', hI'd⟩ := Finset.card_eq_one.mp hI'1
      obtain ⟨heq1, hsimp⟩ := scale_add_starCol_simplex hkN (by omega : I.card ≤ k + 1)
        (ne_of_gt hN1pos) ((1 / (N : ℚ)) • starCol k N d')
      have hswap : P_I + Q_I' = P_I + {(1 / (N : ℚ)) • starCol k N d'} := by
        dsimp only [P_I, Q_I']
        rw [hI'd, Finset.coe_singleton, Set.image_singleton, convexHull_singleton, Set.smul_set_singleton]
      rwa [hF'_eq, hswap, heq1]
    · right
      obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := Finset.one_lt_card.mp (by have := hI_ne.card_pos; omega : 1 < I.card)
      obtain ⟨e₁, he₁, e₂, he₂, he12⟩ := Finset.one_lt_card.mp (by have := hI'_ne.card_pos; omega : 1 < I'.card)
      have hsmul_hull : ∀ (α : ℚ) (T : Finset (Fin N)), α • convexHull ℚ ((T : Set (Fin N)).image (starCol k N)) =
            convexHull ℚ ((T.image fun d => α • starCol k N d : Finset (Fin k → ℚ)) : Set (Fin k → ℚ)) := fun α T => by
        rw [← convexHull_smul]; congr 1; ext x; simp [Set.mem_smul_set]
      have hsmul_ext : ∀ (α : ℚ) (T : Finset (Fin N)) (d : Fin N), α ≠ 0 → d ∈ T →
          IsExtremePoint (α • convexHull ℚ ((T : Set (Fin N)).image (starCol k N))) (α • starCol k N d) :=
        fun α T d hα hd => ⟨⟨starCol k N d, subset_convexHull ℚ _ (Set.mem_image_of_mem _ hd), rfl⟩,
          fun y hy z hz t ht0 ht1 hcomb => by
            rcases Set.mem_smul_set.mp hy with ⟨y', hy', rfl⟩; rcases Set.mem_smul_set.mp hz with ⟨z', hz', rfl⟩
            have hsub : convexHull ℚ ((T : Set (Fin N)).image (starCol k N)) ⊆ kStarRelaxPolytope k N :=
              convexHull_mono (by rintro _ ⟨e, _, rfl⟩; exact ⟨e, rfl⟩)
            obtain ⟨hy1, hz1⟩ := (starCol_isExtremePoint_relax (by omega) hkN d).2 y' (hsub hy') z' (hsub hz') t ht0 ht1
              (smul_right_injective (Fin k → ℚ) hα (by dsimp; rw [hcomb, smul_add, smul_comm, smul_comm α (1 - t)]))
            exact ⟨by rw [hy1], by rw [hz1]⟩⟩
      refine ⟨P_I, Q_I', ⟨_, hsmul_hull _ I⟩, ⟨_, hsmul_hull _ I'⟩,
        ⟨_, _, fun h => hd12 (starCol_injective (by omega) hkN (smul_right_injective _ (ne_of_gt hN1pos) h)),
          hsmul_ext _ I d₁ (ne_of_gt hN1pos) hd₁, hsmul_ext _ I d₂ (ne_of_gt hN1pos) hd₂⟩,
        ⟨_, _, fun h => he12 (starCol_injective (by omega) hkN (smul_right_injective _ (ne_of_gt h1Npos) h)),
          hsmul_ext _ I' e₁ (ne_of_gt h1Npos) he₁, hsmul_ext _ I' e₂ (ne_of_gt h1Npos) he₂⟩,
        hF'_eq, fun v w hv hw => ?_⟩
      rw [show P_I = _ from hsmul_hull _ I] at hv; rw [show Q_I' = _ from hsmul_hull _ I'] at hw
      have hv_in := mem_of_isExtremePoint_convexHull hv; have hw_in := mem_of_isExtremePoint_convexHull hw
      simp only [Finset.mem_coe, Finset.mem_image] at hv_in hw_in
      rcases hv_in with ⟨d, hdI, rfl⟩; rcases hw_in with ⟨d', hd'I, rfl⟩
      have hvP : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • starCol k N d ∈ P_I := by
        rw [show P_I = _ from hsmul_hull _ I]; exact hv.1
      have hwQ : (1 / (N : ℚ)) • starCol k N d' ∈ Q_I' := by rw [show Q_I' = _ from hsmul_hull _ I']; exact hw.1
      exact ⟨hF'_eq.symm ▸ Set.add_mem_add hvP hwQ,
        fun y hy z hz t ht0 ht1 hcomb => (hpair_ext d hdI d' hd'I).2 y hy.1 z hz.1 t ht0 ht1 hcomb⟩
/-- **`Lemma 8` (`k = 3`, odd `N ≥ 5`):** every special exposed face of `P_{3;N}` has a unique
odd degree `d` (`I = {d}`), `I' ⊆ {0, d - 1, d + 1, N - 1}` with `|I'| ≤ 3`, and is a simplex. -/
theorem lemma8_k3_special_face_simplex {N : ℕ} (hN : 5 ≤ N) (hNodd : Odd N)
    {F' : Set (Fin 3 → ℚ)} (hF' : IsExposedFace (kStarPolytope 3 N) F') (hne : F'.Nonempty)
    (hspec : ∀ d : Fin N, Even d.val → starCol 3 N d ∉ F') :
    ∃ (d : Fin N) (I' : Finset (Fin N)), Odd d.val ∧ I'.Nonempty ∧ I'.card ≤ 3 ∧ (∀ d' ∈ I', Even d'.val ∧
        (d'.val = 0 ∨ d'.val = N - 1 ∨ d'.val + 1 = d.val ∨ d.val + 1 = d'.val)) ∧
      F' = convexHull ℚ ((I' : Set (Fin N)).image (starPairPt 3 N d)) ∧
      IsSimplexSet F' := by
  obtain ⟨I, I', hIne, hI'ne, hIodd, hI'ev, _, hI'card, hpair_ext, hF'_eq, _⟩ :=
    prop7_special_faces hN hNodd (le_refl 3) (by omega) hF' hne hspec
  obtain ⟨c, γ, hc_valid, hF'_def⟩ := hF'; have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have h1Npos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hI_card1 : I.card = 1 := by
    by_contra hne1
    obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := Finset.one_lt_card.mp (by have := hIne.card_pos; omega : 1 < I.card)
    obtain ⟨d', hd'⟩ := hI'ne
    wlog hlt : d₁.val < d₂.val generalizing d₁ d₂
    · exact this d₂ hd₂ d₁ hd₁ hd12.symm (lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hd12 (Fin.ext h.symm)))
    rcases hIodd d₁ hd₁ with ⟨r₁, hr₁⟩; rcases hIodd d₂ hd₂ with ⟨r₂, hr₂⟩; rcases hNodd with ⟨m, hm⟩
    let z0 : Fin N := ⟨0, by omega⟩; let dp1 : Fin N := ⟨d₁.val + 1, by omega⟩; let zN : Fin N := ⟨N - 1, by omega⟩
    obtain ⟨p₁, p₂, p₃, q₁, q₂, hp₁, hp₂, hp₃, hq₁, hq₂, hp_sum, hq_sum, hmom⟩ :=
      cubic_radon_5pt (a := (z0.val : ℚ)) (b := (d₁.val : ℚ)) (c := (dp1.val : ℚ))
        (d := (d₂.val : ℚ)) (e := (zN.val : ℚ))
        (Nat.cast_lt.mpr (by dsimp [z0]; omega)) (Nat.cast_lt.mpr (by dsimp [dp1]; omega))
        (Nat.cast_lt.mpr (by dsimp [dp1]; omega)) (Nat.cast_lt.mpr (by dsimp [zN]; omega))
    have hstar : p₁ • starCol 3 N z0 + p₂ • starCol 3 N dp1 + p₃ • starCol 3 N zN =
        q₁ • starCol 3 N d₁ + q₂ • starCol 3 N d₂ := by
      have hL := congrArg (stirlingLinearEquiv 3 N (by omega)) hmom
      simpa only [map_add, map_smul, stirlingLinearEquiv_momentPt] using hL
    have hm_dot : ∀ o ∈ I, c ⬝ᵥ starPairPt 3 N o d' = γ := fun o ho => (hF'_def ▸ hF'_eq.symm ▸ Set.add_mem_add
        (Set.smul_mem_smul_set (subset_convexHull ℚ _ (Set.mem_image_of_mem _ ho)))
        (Set.smul_mem_smul_set (subset_convexHull ℚ _ (Set.mem_image_of_mem _ hd')))).2
    have hm1 := hm_dot d₁ hd₁; have hm2 := hm_dot d₂ hd₂; have h3 := congrArg (fun x => c ⬝ᵥ x) hstar
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h3
    simp only [starPairPt, dotProduct_add, dotProduct_smul, smul_eq_mul] at hm1 hm2
    have hdot_eq : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) *
        (p₁ * (c ⬝ᵥ starCol 3 N z0) + p₂ * (c ⬝ᵥ starCol 3 N dp1) + p₃ * (c ⬝ᵥ starCol 3 N zN)) +
        (1 / (N : ℚ)) * (c ⬝ᵥ starCol 3 N d') = γ := by
      linear_combination q₁ * hm1 + q₂ * hm2 + (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * h3 +
        (γ - (1 / (N : ℚ)) * (c ⬝ᵥ starCol 3 N d')) * hq_sum
    have hlt_ev : ∀ e : Fin N, Even e.val → c ⬝ᵥ starCol 3 N e < γ := fun e he =>
      lt_of_le_of_ne (hc_valid _ (kStarPolytope_eq_convexHull_gen (by omega) ⟨m, hm⟩ ▸
          subset_convexHull ℚ _ (Or.inl ⟨e, he, rfl⟩)))
        fun heq => hspec e he (hF'_def ▸ ⟨kStarPolytope_eq_convexHull_gen (by omega) ⟨m, hm⟩ ▸
          subset_convexHull ℚ _ (Or.inl ⟨e, he, rfl⟩), heq⟩)
    have hlt_comb : p₁ * (c ⬝ᵥ starCol 3 N z0) + p₂ * (c ⬝ᵥ starCol 3 N dp1) + p₃ * (c ⬝ᵥ starCol 3 N zN) < γ := by
      have hγ3 : p₁ * γ + p₂ * γ + p₃ * γ = γ := by linear_combination γ * hp_sum
      linarith [mul_lt_mul_of_pos_left (hlt_ev z0 ⟨0, rfl⟩) hp₁,
        mul_lt_mul_of_pos_left (hlt_ev dp1 ⟨r₁ + 1, by dsimp [dp1]; omega⟩) hp₂,
        mul_lt_mul_of_pos_left (hlt_ev zN ⟨m, by dsimp [zN]; omega⟩) hp₃]
    have hγN : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * γ + (1 / (N : ℚ)) * γ = γ := by
      rw [← add_mul, pred_div_add_inv_eq_one (by omega : 1 ≤ N), one_mul]
    linarith [mul_lt_mul_of_pos_left hlt_comb hN1pos, mul_lt_mul_of_pos_left (hlt_ev d' (hI'ev d' hd')) h1Npos]
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hI_card1; have hdodd := hIodd d (Finset.mem_singleton_self d)
  obtain ⟨heq1, hsimp⟩ := scale_add_starCol_simplex (k := 3) (N := N) (by omega) (by omega : I'.card ≤ 4)
    (ne_of_gt h1Npos) ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • starCol 3 N d)
  have hF'_hull : F' = convexHull ℚ ((I' : Set (Fin N)).image (starPairPt 3 N d)) := by
    rw [hF'_eq, Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
      Set.smul_set_singleton, add_comm, heq1]; rfl
  refine ⟨d, I', hdodd, hI'ne, hI'card, fun d' hd' => ⟨hI'ev d' hd', ?_⟩, hF'_hull, hF'_hull.symm ▸ hsimp⟩
  by_contra hno; push Not at hno
  exact (lemma20_k3_nonvertex hN hNodd d d' hdodd (hI'ev d' hd') hno.1 hno.2.1 hno.2.2.1 hno.2.2.2).2
    (hpair_ext d (Finset.mem_singleton_self d) d' hd')
end Proposition7AndLemma8
/-! ## Section 3: `Lemma 12` (Non-Cyclic Subset Projections `P_{I;N}` and `P̃_{I;N}`) -/
section Lemma12SubPolytopes
/-- **Degree column `D^I_d` restricted to a sorted subset `I : Finset ℕ` of star sizes.** -/
def subStarCol (I : Finset ℕ) (N : ℕ) (d : Fin N) : Fin I.card → ℚ := fun idx =>
  let i := (I.sort (· ≤ ·)).get ⟨idx.val, by rw [Finset.length_sort]; exact idx.isLt⟩
  fallingFact (d.val : ℚ) i / fallingFact ((N - 1 : ℕ) : ℚ) i
/-- **Relaxed subset polytope `P̃_{I;N} = conv{D^I_d : d < N}`.** -/
def subKStarRelaxPolytope (I : Finset ℕ) (N : ℕ) : Set (Fin I.card → ℚ) := convexHull ℚ (Set.range (subStarCol I N))
/-- **Graphical subset polytope `P_{I;N} = D^I '' D_N`.** -/
def subKStarPolytope (I : Finset ℕ) (N : ℕ) : Set (Fin I.card → ℚ) :=
  (fun p : Fin N → ℚ => fun idx => ∑ d : Fin N, subStarCol I N d idx * p d) '' degPolytope N
private lemma subKStarPolytope_eq_relax_of_even {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    (I : Finset ℕ) : subKStarPolytope I N = subKStarRelaxPolytope I N := by
  unfold subKStarPolytope; rw [degPolytope_eq_probSimplex_of_even hN hNeven, probSimplex_eq_convexHull_deltaPt]
  let L : (Fin N → ℚ) →ₗ[ℚ] (Fin I.card → ℚ) :=
    { toFun := fun p idx => ∑ d : Fin N, subStarCol I N d idx * p d
      map_add' := fun _ _ => funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by
        simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  change L '' convexHull ℚ (Set.range (deltaPt N)) = subKStarRelaxPolytope I N
  rw [LinearMap.image_convexHull L]; unfold subKStarRelaxPolytope; congr 1; ext v
  have hLd : ∀ d : Fin N, L (deltaPt N d) = subStarCol I N d := fun d => funext fun idx => by
    change ∑ e : Fin N, subStarCol I N e idx * deltaPt N d e = subStarCol I N d idx
    rw [Finset.sum_eq_single d (fun _ _ h => by simp [deltaPt, h])
      (fun h => absurd (Finset.mem_univ _) h)]; simp [deltaPt]
  exact ⟨fun ⟨_, ⟨d, rfl⟩, h⟩ => ⟨d, (hLd d).symm.trans h⟩, fun ⟨d, h⟩ => ⟨deltaPt N d, ⟨d, rfl⟩, (hLd d).trans h⟩⟩
/-- **Every proper exposed face of a cyclic polytope `P̃_{d;N}` (`1 ≤ d < N`) is a simplex.** -/
theorem cyclicPoly_proper_exposedFace_isSimplex {d N : ℕ} (_hd1 : 1 ≤ d) (hdN : d < N)
    {F : Set (Fin d → ℚ)} (hF : IsExposedFace (kStarRelaxPolytope d N) F)
    (hprop : F ≠ kStarRelaxPolytope d N) : IsSimplexSet F := by
  by_cases hemp : F = ∅
  · exact ⟨0, Fin.elim0, affineIndependent_of_subsingleton ℚ _, by simp [hemp]⟩
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp; obtain ⟨c, γ, hc_valid, hFdef⟩ := hF
  have hc0 : c ≠ 0 := fun h0 => by
    subst h0; have hγ0 : γ = 0 := by have := (hFdef ▸ hx₀).2; simp at this; exact this.symm
    exact hprop (by rw [hFdef]; ext x; simp [hγ0])
  let S := Finset.univ.filter fun e : Fin N => c ⬝ᵥ starCol d N e = γ
  have hScard : S.card ≤ d := card_filter_starCol_eq_le hdN c hc0 γ; let L := S.toList
  refine ⟨S.card, fun i => starCol d N (L.get ⟨i.val, by rw [Finset.length_toList]; exact i.isLt⟩),
    starCol_affineIndependent hdN (by omega) _ (fun _ _ h => Fin.ext (by
      have h' := congrArg Fin.val ((List.Nodup.get_inj_iff (Finset.nodup_toList S)).mp h); exact h')), ?_⟩
  rw [hFdef]; change {x ∈ convexHull ℚ (Set.range (starCol d N)) | _} = _
  rw [exposedFace_convexHull_eq fun x hx => hc_valid x (subset_convexHull ℚ _ hx)]
  congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_range]; constructor
  · rintro ⟨⟨e, rfl⟩, hce⟩; have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hce⟩
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr heS)
    exact ⟨⟨idx.val, by rw [← Finset.length_toList]; exact idx.isLt⟩, by
      rw [show (⟨idx.val, _⟩ : Fin L.length) = idx from rfl, hidx]⟩
  · rintro ⟨i, rfl⟩; exact ⟨⟨_, rfl⟩, (Finset.mem_filter.mp (Finset.mem_toList.mp (List.get_mem L _))).2⟩
/-- **`Lemma 12` (Part 1, `Section 4`):** If `N ≥ 4` is even, `I ⊆ {1, ..., N - 1}`, and `2 ∉ I`,
then `P_{I;N} = P̃_{I;N}` has strictly fewer than `N` extreme points (`D^I_1` is either equal to
`D^I_0` or strictly collinear between `D^I_0` and `D^I_2`). -/
theorem lemma12_part1_fewer_vertices {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N)
    (I : Finset ℕ) (hI_pos : ∀ i ∈ I, 1 ≤ i) (h2 : 2 ∉ I) :
    subKStarPolytope I N = subKStarRelaxPolytope I N ∧
    (¬ IsExtremePoint (subKStarRelaxPolytope I N) (subStarCol I N ⟨1, by omega⟩) ∨
      subStarCol I N ⟨0, by omega⟩ = subStarCol I N ⟨1, by omega⟩) ∧
    ∃ S : Finset (Fin I.card → ℚ), S.card < N ∧ ∀ v, IsExtremePoint (subKStarPolytope I N) v → v ∈ S := by
  classical
  have hP_eq := subKStarPolytope_eq_relax_of_even (by omega) hNeven I
  have hcol : subStarCol I N ⟨0, by omega⟩ = subStarCol I N ⟨1, by omega⟩ ∨
      subStarCol I N ⟨1, by omega⟩ = ((1 : ℚ) / 2) • subStarCol I N ⟨0, by omega⟩ +
        ((1 : ℚ) / 2) • subStarCol I N ⟨2, by omega⟩ := by
    by_cases h1 : 1 ∈ I
    · right; ext idx
      let i := (I.sort (· ≤ ·)).get ⟨idx.val, by rw [Finset.length_sort]; exact idx.isLt⟩
      have hiI : i ∈ I := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _); have hi1 := hI_pos i hiI
      simp only [subStarCol, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change fallingFact ((1 : ℕ) : ℚ) i / fallingFact ((N - 1 : ℕ) : ℚ) i =
        1 / 2 * (fallingFact ((0 : ℕ) : ℚ) i / fallingFact ((N - 1 : ℕ) : ℚ) i) +
        1 / 2 * (fallingFact ((2 : ℕ) : ℚ) i / fallingFact ((N - 1 : ℕ) : ℚ) i)
      by_cases hi_eq : i = 1
      · rw [hi_eq]; simp [fallingFact]; ring
      · have hi3 : 3 ≤ i := by have : i ≠ 2 := fun h => h2 (h ▸ hiI); omega
        rw [fallingFact_eq_zero_of_lt (by omega : 1 < i), fallingFact_eq_zero_of_lt (by omega : 0 < i),
            fallingFact_eq_zero_of_lt (by omega : 2 < i)]; simp
    · left; ext idx
      let i := (I.sort (· ≤ ·)).get ⟨idx.val, by rw [Finset.length_sort]; exact idx.isLt⟩
      have hiI : i ∈ I := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
      have hi3 : 3 ≤ i := by
        have := hI_pos i hiI; have : i ≠ 1 := fun h => h1 (h ▸ hiI); have : i ≠ 2 := fun h => h2 (h ▸ hiI); omega
      change fallingFact ((0 : ℕ) : ℚ) i / fallingFact ((N - 1 : ℕ) : ℚ) i =
        fallingFact ((1 : ℕ) : ℚ) i / fallingFact ((N - 1 : ℕ) : ℚ) i
      rw [fallingFact_eq_zero_of_lt (by omega : 0 < i), fallingFact_eq_zero_of_lt (by omega : 1 < i)]
  have hmid : ¬ IsExtremePoint (subKStarRelaxPolytope I N) (subStarCol I N ⟨1, by omega⟩) ∨
      subStarCol I N ⟨0, by omega⟩ = subStarCol I N ⟨1, by omega⟩ := by
    rcases hcol with heq | hmid
    · exact Or.inr heq
    · by_cases heq01 : subStarCol I N ⟨0, by omega⟩ = subStarCol I N ⟨1, by omega⟩
      · exact Or.inr heq01
      · exact Or.inl fun hext => heq01 (hext.2 _ (subset_convexHull ℚ _ (Set.mem_range_self ⟨0, by omega⟩))
          _ (subset_convexHull ℚ _ (Set.mem_range_self ⟨2, by omega⟩)) (1 / 2)
          (by norm_num) (by norm_num) (by rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num]; exact hmid)).1
  refine ⟨hP_eq, hmid, (Finset.univ.erase (⟨1, by omega⟩ : Fin N)).image (subStarCol I N),
    lt_of_le_of_lt Finset.card_image_le (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega), fun v hv => ?_⟩
  rw [hP_eq] at hv; obtain ⟨d, rfl⟩ := mem_of_isExtremePoint_convexHull hv
  by_cases hd1 : d = ⟨1, by omega⟩
  · subst hd1; exact hmid.elim (fun h => absurd hv h) fun heq01 =>
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩, heq01⟩
  · exact Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨hd1, Finset.mem_univ d⟩, rfl⟩
/-- **Concrete `Lemma 12(1)` collinear non-cyclic witness at `I = {1, 3}, N = 4`:**
`D^I_1 = (1/2) D^I_0 + (1/2) D^I_2`, so `P_{{1,3}; 4}` has strictly fewer than `4` extreme points. -/
theorem lemma12_concrete_I13_N4 : let I : Finset ℕ := {1, 3}
    subStarCol I 4 ⟨1, by omega⟩ = ((1 : ℚ) / 2) • subStarCol I 4 ⟨0, by omega⟩ +
        ((1 : ℚ) / 2) • subStarCol I 4 ⟨2, by omega⟩ ∧
    ¬ IsExtremePoint (subKStarPolytope I 4) (subStarCol I 4 ⟨1, by omega⟩) ∧
    ∃ S : Finset (Fin I.card → ℚ), S.card < 4 ∧ ∀ v, IsExtremePoint (subKStarPolytope I 4) v → v ∈ S := by
  let I : Finset ℕ := {1, 3}
  have h12 := lemma12_part1_fewer_vertices (N := 4) (le_refl 4) ⟨2, rfl⟩ I
    (fun i hi => by simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi; omega) (by simp [I])
  have hmid : subStarCol I 4 ⟨1, by omega⟩ = ((1 : ℚ) / 2) • subStarCol I 4 ⟨0, by omega⟩ +
      ((1 : ℚ) / 2) • subStarCol I 4 ⟨2, by omega⟩ := funext fun idx => by
    have hiI : (I.sort (· ≤ ·)).get ⟨idx.val, by rw [Finset.length_sort]; exact idx.isLt⟩ ∈ I :=
      (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hiI
    simp only [subStarCol, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hiI with h | h <;> (rw [h]; simp [fallingFact, Finset.prod_range_succ]; try norm_num)
  have hne01 : subStarCol I 4 ⟨0, by omega⟩ ≠ subStarCol I 4 ⟨1, by omega⟩ := fun heq => by
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr (by simp [I] : 1 ∈ I))
    have h0 := congrFun heq ⟨idx.val, by rw [← Finset.length_sort (· ≤ ·)]; exact idx.isLt⟩
    simp only [subStarCol] at h0; rw [show (⟨idx.val, _⟩ : Fin (I.sort (· ≤ ·)).length) = idx from rfl, hidx] at h0
    simp [fallingFact] at h0
  exact ⟨hmid, h12.1.symm ▸ h12.2.1.resolve_right hne01, h12.2.2⟩
private lemma affEquivSet_preserves_nonSimplex_properFace {d : ℕ} {P Q : Set (Fin d → ℚ)}
    (h : AffEquivSet P Q) {F : Set (Fin d → ℚ)} (hF : IsExposedFace P F) (hprop : F ≠ P)
    (hns : ¬ IsSimplexSet F) : ∃ G, IsExposedFace Q G ∧ G ≠ Q ∧ ¬ IsSimplexSet G := by
  obtain ⟨κ, hκ⟩ := h; obtain ⟨c, γ, hc_valid, rfl⟩ := hF
  let Ainv : Matrix (Fin d) (Fin d) ℚ := LinearMap.toMatrix' κ.symm.linear.toLinearMap
  let c' : Fin d → ℚ := Ainvᵀ *ᵥ c; let b' : Fin d → ℚ := κ.symm 0; let γ' : ℚ := γ - c ⬝ᵥ b'
  have hdot : ∀ y : Fin d → ℚ, c' ⬝ᵥ y - γ' = c ⬝ᵥ κ.symm y - γ := fun y => by
    have hsym : κ.symm y = Ainv *ᵥ y + b' := by
      have hlin := κ.symm.map_vadd (0 : Fin d → ℚ) y; simp only [vadd_eq_add, add_zero] at hlin
      rw [hlin]; congr 1
      exact (LinearMap.congr_fun (Matrix.toLin'_toMatrix' κ.symm.linear.toLinearMap) y).symm
    rw [hsym, dotProduct_add]; dsimp only [c', γ']; rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]; ring
  let G : Set (Fin d → ℚ) := {y ∈ Q | c' ⬝ᵥ y = γ'}
  have hGeq : G = κ '' {x ∈ P | c ⬝ᵥ x = γ} := Set.ext fun y => by
    simp only [G, Set.mem_ofPred_eq, Set.mem_image, ← hκ]; constructor
    · rintro ⟨⟨x, hxP, rfl⟩, hy⟩
      exact ⟨x, ⟨hxP, by have := hdot (κ x); rw [κ.symm_apply_apply] at this; linarith⟩, rfl⟩
    · rintro ⟨x, ⟨hxP, hxe⟩, rfl⟩
      exact ⟨⟨x, hxP, rfl⟩, by have := hdot (κ x); rw [κ.symm_apply_apply] at this; linarith⟩
  refine ⟨G, ⟨c', γ', fun y hy => by
    rw [← hκ] at hy; rcases hy with ⟨x, hxP, rfl⟩
    have := hdot (κ x); rw [κ.symm_apply_apply] at this; linarith [hc_valid x hxP], rfl⟩,
    fun hGQ => hprop (Set.image_injective.mpr κ.injective (by rw [← hGeq, hGQ, hκ])),
    fun ⟨m, v, hv_indep, hGv⟩ => hns ?_⟩
  refine ⟨m, fun i => κ.symm (v i), hv_indep.map' κ.symm.toAffineMap κ.symm.injective, ?_⟩
  have h1 : κ.symm.toAffineMap '' G = {x ∈ P | c ⬝ᵥ x = γ} := by
    rw [hGeq]; ext x; simp only [Set.mem_image, AffineEquiv.coe_toAffineMap]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ => (κ.symm_apply_apply z ▸ hzx) ▸ hz,
      fun hx => ⟨κ x, ⟨x, hx, rfl⟩, κ.symm_apply_apply x⟩⟩
  rw [← h1, hGv, AffineMap.image_convexHull κ.symm.toAffineMap]; congr 1; ext x; simp [Set.mem_range, κ.symm_apply_eq]
private lemma lemma12_relax_face {N j k₀ : ℕ} (hj4 : 4 ≤ j) (hjN : j < N)
    (I : Finset ℕ) (hI_sub : ∀ i ∈ I, 1 ≤ i ∧ i ≤ N - 1)
    (hI_init : ∀ r : ℕ, 1 ≤ r → r < j → r ∈ I) (hj_not : j ∉ I)
    (hk₀_mem : k₀ ∈ I) (hk₀_gt : j < k₀) (hk₀_min : ∀ i ∈ I, j < i → k₀ ≤ i) :
    ∃ c : Fin I.card → ℚ, (∀ x ∈ subKStarRelaxPolytope I N, c ⬝ᵥ x ≤ 0) ∧
      (∀ d : Fin N, d.val < k₀ → subStarCol I N d ∈ {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0}) ∧
      subStarCol I N ⟨N - 1, by omega⟩ ∉ {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0} ∧
      (∃ π : (Fin I.card → ℚ) →ₗ[ℚ] (Fin (j - 1) → ℚ), (∀ d : Fin N, π (subStarCol I N d) = starCol (j - 1) N d) ∧
        (∀ x ∈ subKStarPolytope I N, π x ∈ kStarPolytope (j - 1) N) ∧
        (∀ x ∈ {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0},
          ∀ y ∈ {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0}, π x = π y → x = y) ∧
        ¬ IsSimplexSet {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0}) := by
  classical
  have hk₀_le : k₀ ≤ N - 1 := (hI_sub k₀ hk₀_mem).2
  let elem : Fin I.card → ℕ := fun idx => (I.sort (· ≤ ·)).get ⟨idx.val, by rw [Finset.length_sort]; exact idx.isLt⟩
  have helem_mem : ∀ idx, elem idx ∈ I := fun idx => (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
  have helem_of : ∀ i ∈ I, ∃ idx : Fin I.card, elem idx = i := fun i hi => by
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hi)
    exact ⟨⟨idx.val, by rw [← Finset.length_sort (· ≤ ·)]; exact idx.isLt⟩, hidx⟩
  have hcol_nn : ∀ (d : Fin N) (idx : Fin I.card), 0 ≤ subStarCol I N d idx := fun d idx =>
    div_nonneg (fallingFact_nonneg d.val _)
      (le_of_lt (fallingFact_pos_of_le (by have := (hI_sub (elem idx) (helem_mem idx)).2; omega)))
  let c : Fin I.card → ℚ := fun idx => if j < elem idx then -1 else 0
  have hc_valid : ∀ x ∈ subKStarRelaxPolytope I N, c ⬝ᵥ x ≤ 0 := convexHull_min (by
    rintro _ ⟨d, rfl⟩; change c ⬝ᵥ subStarCol I N d ≤ 0; simp only [dotProduct]
    exact Finset.sum_nonpos fun idx _ => by dsimp only [c]; split_ifs; linarith [hcol_nn d idx]; simp)
    (convex_le_dot c 0)
  let F_rel : Set (Fin I.card → ℚ) := {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0}
  have hcol_in : ∀ d : Fin N, d.val < k₀ → subStarCol I N d ∈ F_rel := fun d hdk =>
    ⟨subset_convexHull ℚ _ (Set.mem_range_self d), Finset.sum_eq_zero fun idx _ => by
      dsimp only [c]; split_ifs with hgt
      · have hle := hk₀_min (elem idx) (helem_mem idx) hgt
        simp only [subStarCol]; rw [fallingFact_eq_zero_of_lt (by omega : d.val < elem idx)]; simp
      · simp⟩
  have htop_out : subStarCol I N ⟨N - 1, by omega⟩ ∉ F_rel := fun ⟨_, heq⟩ => by
    obtain ⟨idx₀, hidx₀⟩ := helem_of k₀ hk₀_mem
    have hsum0 : ∑ idx : Fin I.card, (-c idx) * subStarCol I N ⟨N - 1, by omega⟩ idx = 0 := by
      have : -(c ⬝ᵥ subStarCol I N ⟨N - 1, by omega⟩) = 0 := by rw [heq, neg_zero]
      simpa [dotProduct, neg_mul, Finset.sum_neg_distrib] using this
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun idx _ =>
      mul_nonneg (by dsimp only [c]; split_ifs <;> norm_num) (hcol_nn _ idx)).mp hsum0 idx₀ (Finset.mem_univ _)
    simp only [c, hidx₀, hk₀_gt, ↓reduceIte, neg_neg, one_mul, subStarCol] at ht0
    change fallingFact ((N - 1 : ℕ) : ℚ) (elem idx₀) / fallingFact ((N - 1 : ℕ) : ℚ) (elem idx₀) = 0 at ht0
    rw [hidx₀, div_self (ne_of_gt (fallingFact_pos_of_le hk₀_le))] at ht0; norm_num at ht0
  have hidx_r : ∀ r : Fin (j - 1), ∃ idx : Fin I.card, elem idx = r.val + 1 := fun r =>
    helem_of (r.val + 1) (hI_init (r.val + 1) (by omega) (by have := r.isLt; omega))
  let idxOf : Fin (j - 1) → Fin I.card := fun r => Classical.choose (hidx_r r)
  have hidxOf : ∀ r, elem (idxOf r) = r.val + 1 := fun r => Classical.choose_spec (hidx_r r)
  let π : (Fin I.card → ℚ) →ₗ[ℚ] (Fin (j - 1) → ℚ) :=
    { toFun := fun x r => x (idxOf r), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hπ_col : ∀ d : Fin N, π (subStarCol I N d) = starCol (j - 1) N d := fun d => funext fun r => by
    change fallingFact (d.val : ℚ) (elem (idxOf r)) / fallingFact ((N - 1 : ℕ) : ℚ) (elem (idxOf r)) = _
    rw [hidxOf r]; rfl
  have hπ_relax : ∀ x ∈ subKStarRelaxPolytope I N, π x ∈ kStarRelaxPolytope (j - 1) N := fun x hx =>
    (by unfold subKStarRelaxPolytope; rw [LinearMap.image_convexHull π]
        exact convexHull_mono (by rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d, (hπ_col d).symm⟩) :
      π '' subKStarRelaxPolytope I N ⊆ kStarRelaxPolytope (j - 1) N) ⟨x, hx, rfl⟩
  have hπ_graph : ∀ x ∈ subKStarPolytope I N, π x ∈ kStarPolytope (j - 1) N := by
    rintro _ ⟨p, hp, rfl⟩; rw [kStarPolytope_eq_image_degPolytope (by omega)]
    refine ⟨p, hp, funext fun r => ?_⟩
    change ∑ d : Fin N, (fallingFact (d.val : ℚ) (r.val + 1) / fallingFact ((N - 1 : ℕ) : ℚ) (r.val + 1)) * p d =
      ∑ d : Fin N, (fallingFact (d.val : ℚ) (elem (idxOf r)) / fallingFact ((N - 1 : ℕ) : ℚ) (elem (idxOf r))) * p d
    exact Finset.sum_congr rfl fun _ _ => by rw [hidxOf r]
  have hF_zero : ∀ x ∈ F_rel, ∀ idx : Fin I.card, j < elem idx → x idx = 0 := fun x ⟨hxrel, hxeq⟩ idx hgt => by
    have hxnn : ∀ i : Fin I.card, 0 ≤ x i := convexHull_min (t := {y : Fin I.card → ℚ | ∀ i, 0 ≤ y i})
      (by rintro _ ⟨d, rfl⟩; exact hcol_nn d)
      (fun u hu v hv a b ha hb _ i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))) hxrel
    have hsum0 : ∑ i : Fin I.card, (-c i) * x i = 0 := by
      have : -(c ⬝ᵥ x) = 0 := by rw [hxeq, neg_zero]
      simpa [dotProduct, neg_mul, Finset.sum_neg_distrib] using this
    simpa [c, hgt] using (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (by dsimp only [c]; split_ifs <;> norm_num) (hxnn i)).mp hsum0 idx (Finset.mem_univ _)
  have hidx_eq : ∀ idx : Fin I.card, ¬ j < elem idx → ∃ r : Fin (j - 1), idxOf r = idx := fun idx hng => by
    have ⟨h1, _⟩ := hI_sub (elem idx) (helem_mem idx)
    have hlt : elem idx < j := by have : elem idx ≠ j := fun h => hj_not (h ▸ helem_mem idx); omega
    let r : Fin (j - 1) := ⟨elem idx - 1, by omega⟩
    have heq_e : (I.sort (· ≤ ·)).get ⟨(idxOf r).val, by rw [Finset.length_sort]; exact (idxOf r).isLt⟩ =
        (I.sort (· ≤ ·)).get ⟨idx.val, by rw [Finset.length_sort]; exact idx.isLt⟩ := by
      change elem (idxOf r) = elem idx; rw [hidxOf r]; dsimp [r]; omega
    exact ⟨r, Fin.ext (by
      have h' := congrArg Fin.val ((List.Nodup.get_inj_iff (Finset.sort_nodup I (· ≤ ·))).mp heq_e); exact h')⟩
  have hπ_inj : ∀ x ∈ F_rel, ∀ y ∈ F_rel, π x = π y → x = y := fun x hx y hy hxy => funext fun idx => by
    by_cases hgt : j < elem idx
    · rw [hF_zero x hx idx hgt, hF_zero y hy idx hgt]
    · obtain ⟨r, hr⟩ := hidx_eq idx hgt; simpa [π, hr] using congrFun hxy r
  have hF_ns : ¬ IsSimplexSet F_rel := by
    rintro ⟨m, v, hv_indep, hF_eq⟩
    have hv_mem : ∀ i : Fin m, v i ∈ F_rel := fun i => hF_eq.symm ▸ subset_convexHull ℚ _ (Set.mem_range_self i)
    have hπv_indep : AffineIndependent ℚ (fun i : Fin m => π (v i)) := fun s w hw0 hvs i hi => by
      rw [Finset.weightedVSub_eq_linear_combination s hw0] at hvs
      refine hv_indep s w hw0 (by
        rw [Finset.weightedVSub_eq_linear_combination s hw0]; ext idx
        by_cases hgt : j < elem idx
        · simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun x _ => by rw [hF_zero (v x) (hv_mem x) idx hgt, mul_zero]
        · obtain ⟨r, hr⟩ := hidx_eq idx hgt
          simpa [π, hr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hvs r) i hi
    have hm_le : m ≤ j := by
      by_cases hm0 : m = 0; · omega
      have hcard := ((affineIndependent_iff_linearIndependent_vsub ℚ (fun i : Fin m => π (v i)) ⟨0, by omega⟩).mp
        hπv_indep).fintype_card_le_finrank
      simp only [Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin, Module.finrank_fin_fun] at hcard
      omega
    have hcol_ext : ∀ d : Fin N, d.val < k₀ → IsExtremePoint F_rel (subStarCol I N d) := fun d hdk =>
      ⟨hcol_in d hdk, fun y hy z hz t ht0 ht1 hcomb => by
        obtain ⟨h1, h2⟩ := (starCol_isExtremePoint_relax (k := j - 1) (N := N) (by omega) (by omega) d).2
          (π y) (hπ_relax y hy.1) (π z) (hπ_relax z hz.1) t ht0 ht1
          (by rw [← hπ_col d, hcomb, map_add, map_smul, map_smul])
        exact ⟨hπ_inj y hy _ (hcol_in d hdk) (h1.trans (hπ_col d).symm),
               hπ_inj z hz _ (hcol_in d hdk) (h2.trans (hπ_col d).symm)⟩⟩
    have hmem_v : ∀ r : Fin (j + 1), ∃ i : Fin m, v i = subStarCol I N ⟨r.val, by have := r.isLt; omega⟩ := fun r =>
      mem_of_isExtremePoint_convexHull
        (hF_eq ▸ hcol_ext ⟨r.val, by have := r.isLt; omega⟩ (by dsimp; have := r.isLt; omega))
    let f : Fin (j + 1) → Fin m := fun r => Classical.choose (hmem_v r)
    have hf_inj : Function.Injective f := fun a b hab => by
      have hfa : v (f a) = _ := Classical.choose_spec (hmem_v a)
      have hfb : v (f b) = _ := Classical.choose_spec (hmem_v b)
      rw [hab] at hfa; have hsc := congrArg π (hfa.symm.trans hfb); rw [hπ_col, hπ_col] at hsc
      exact Fin.ext (by
        have h' := congrArg Fin.val (starCol_injective (k := j - 1) (N := N) (by omega) (by omega) hsc); exact h')
    have hcard_ge : j + 1 ≤ m := by simpa using Fintype.card_le_of_injective f hf_inj
    omega
  exact ⟨c, hc_valid, hcol_in, htop_out, π, hπ_col, hπ_graph, hπ_inj, hF_ns⟩
private lemma lemma12_graph_face {N j k₀ : ℕ} (hj4 : 4 ≤ j) (hjN : j < N) (hNodd : Odd N)
    (I : Finset ℕ) (hk₀_gt : j < k₀) {c : Fin I.card → ℚ}
    (hc_valid : ∀ x ∈ subKStarRelaxPolytope I N, c ⬝ᵥ x ≤ 0)
    (hcol_in : ∀ d : Fin N, d.val < k₀ → subStarCol I N d ∈ {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0})
    (htop_out : subStarCol I N ⟨N - 1, by omega⟩ ∉ {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0})
    (π : (Fin I.card → ℚ) →ₗ[ℚ] (Fin (j - 1) → ℚ))
    (hπ_col : ∀ d : Fin N, π (subStarCol I N d) = starCol (j - 1) N d)
    (hπ_graph : ∀ x ∈ subKStarPolytope I N, π x ∈ kStarPolytope (j - 1) N)
    (hπ_inj : ∀ x ∈ {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0},
      ∀ y ∈ {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0}, π x = π y → x = y) :
    ∃ F, IsExposedFace (subKStarPolytope I N) F ∧ F ≠ subKStarPolytope I N ∧ ¬ IsSimplexSet F := by
  have hsub_rel : subKStarPolytope I N ⊆ subKStarRelaxPolytope I N := by
    rintro _ ⟨p, hp, rfl⟩; have hpS := degPolytope_subset_probSimplex (by omega) hp
    have hcm := Finset.centerMass_mem_convexHull Finset.univ (fun d _ => hpS.1 d) (by linarith [hpS.2])
      (z := subStarCol I N) (fun d _ => Set.mem_range_self d)
    have hcm_eq : Finset.univ.centerMass p (subStarCol I N) = fun idx => ∑ d : Fin N, subStarCol I N d idx * p d :=
      funext fun idx => by
        simp only [Finset.centerMass, hpS.2, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rwa [hcm_eq] at hcm
  let Fg : Set (Fin I.card → ℚ) := {x ∈ subKStarPolytope I N | c ⬝ᵥ x = 0}
  have hFg_sub : Fg ⊆ {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0} := fun x ⟨hxP, hx0⟩ => ⟨hsub_rel hxP, hx0⟩
  have hcol_in_P : ∀ d : Fin N, Even d.val → subStarCol I N d ∈ subKStarPolytope I N := fun d hdev =>
    ⟨deltaPt N d, subset_convexHull ℚ _ (deltaPt_isGraphical (by omega) d (Or.inr hdev)), funext fun idx => by
      dsimp only
      rw [Finset.sum_eq_single d (fun _ _ h => by simp [deltaPt, h]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [deltaPt, ↓reduceIte, mul_one]⟩
  have hpair_in_P : ∀ d d' : Fin N, Odd d.val → Even d'.val →
      (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • subStarCol I N d + (1 / (N : ℚ)) • subStarCol I N d' ∈
        subKStarPolytope I N := fun d d' hdodd hd'ev =>
    ⟨deltaPairPt N d d', subset_convexHull ℚ _ (deltaPairPt_isGraphical (by omega) hNodd d d' hdodd hd'ev),
      funext fun idx => by
        simp only [deltaPairPt, deltaPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single d (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single d' (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]; simp; ring⟩
  have hFg_prop : Fg ≠ subKStarPolytope I N := fun h => by
    have htop_ev : Even (N - 1) := by rcases hNodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    exact htop_out (hFg_sub (h.symm ▸ hcol_in_P ⟨N - 1, by omega⟩ htop_ev))
  refine ⟨Fg, ⟨c, 0, fun x hx => hc_valid x (hsub_rel hx), rfl⟩, hFg_prop, ?_⟩
  let d0 : Fin N := ⟨0, by omega⟩; let d1 : Fin N := ⟨1, by omega⟩; let d2 : Fin N := ⟨2, by omega⟩
  let p10 := (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • subStarCol I N d1 + (1 / (N : ℚ)) • subStarCol I N d0
  let p12 := (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • subStarCol I N d1 + (1 / (N : ℚ)) • subStarCol I N d2
  have hlift : ∀ u ∈ Fg, IsExtremePoint (kStarPolytope (j - 1) N) (π u) → IsExtremePoint Fg u := fun u hu hπu =>
    ⟨hu, fun y hy z hz t ht0 ht1 hcomb => by
      obtain ⟨h1, h2⟩ := hπu.2 (π y) (hπ_graph y hy.1) (π z) (hπ_graph z hz.1) t ht0 ht1
        (by rw [hcomb, map_add, map_smul, map_smul])
      exact ⟨hπ_inj y (hFg_sub hy) u (hFg_sub hu) h1, hπ_inj z (hFg_sub hz) u (hFg_sub hu) h2⟩⟩
  have hπp10 : π p10 = starPairPt (j - 1) N d1 d0 := by
    dsimp [p10]; rw [map_add, map_smul, map_smul, hπ_col, hπ_col]; rfl
  have hπp12 : π p12 = starPairPt (j - 1) N d1 d2 := by
    dsimp [p12]; rw [map_add, map_smul, map_smul, hπ_col, hπ_col]; rfl
  have h1Npos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  have hd12 : d1 ≠ d2 := fun h' => by have := congrArg Fin.val h'; dsimp [d1, d2] at this; omega
  refine not_isSimplexSet_of_trapezoid (c := 1 / (N : ℚ))
    (hlift _ ⟨hcol_in_P d0 ⟨0, rfl⟩, (hcol_in d0 (by dsimp [d0]; omega)).2⟩
      (by rw [hπ_col]; exact starCol_isExtremePoint_of_even (by omega) hNodd (by omega) (by omega) d0 ⟨0, rfl⟩))
    (hlift _ ⟨hcol_in_P d2 ⟨1, rfl⟩, (hcol_in d2 (by dsimp [d2]; omega)).2⟩
      (by rw [hπ_col]; exact starCol_isExtremePoint_of_even (by omega) hNodd (by omega) (by omega) d2 ⟨1, rfl⟩))
    (hlift _ ⟨hpair_in_P d1 d0 ⟨0, rfl⟩ ⟨0, rfl⟩, by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          (hcol_in d1 (by dsimp [d1]; omega)).2, (hcol_in d0 (by dsimp [d0]; omega)).2]; ring⟩
      (by rw [hπp10, thm6_kStarPolytope_extremePoint_iff (by omega) hNodd (by omega) (by omega)]
          exact Or.inr ⟨d1, d0, ⟨⟨0, rfl⟩, ⟨0, rfl⟩, if h : j = 4 then Or.inr (Or.inl ⟨by omega, Or.inl rfl⟩)
            else Or.inr (Or.inr (by omega))⟩, rfl⟩))
    (hlift _ ⟨hpair_in_P d1 d2 ⟨0, rfl⟩ ⟨1, rfl⟩, by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          (hcol_in d1 (by dsimp [d1]; omega)).2, (hcol_in d2 (by dsimp [d2]; omega)).2]; ring⟩
      (by rw [hπp12, thm6_kStarPolytope_extremePoint_iff (by omega) hNodd (by omega) (by omega)]
          exact Or.inr ⟨d1, d2, ⟨⟨0, rfl⟩, ⟨1, rfl⟩, if h : j = 4 then
            Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr rfl))⟩) else Or.inr (Or.inr (by omega))⟩, rfl⟩))
    (fun h => starCol_ne_starPairPt (k := j - 1) (N := N) (by omega) (by omega) hd12 (by rw [← hπ_col, ← h, hπp12]))
    (fun h => starCol_ne_starPairPt (k := j - 1) (N := N) (by omega) (by omega) hd12 (by rw [← hπ_col, ← h, hπp12]))
    (fun h => by
      have heq := congrArg π h; rw [hπp12, hπp10] at heq
      have hdiff : (1 / (N : ℚ)) • (starCol (j - 1) N d2 - starCol (j - 1) N d0) = 0 := funext fun r => by
        have hr := congrFun heq r
        simp only [starPairPt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢; linarith
      have := congrArg Fin.val (starCol_injective (by omega) (by omega)
        (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (ne_of_gt h1Npos))))
      simp [d0, d2] at this)
    (funext fun idx => by simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
/-- **`Lemma 12` (Part 2, `Section 4`):** If `I ⊆ {1, ..., N - 1}` has smallest positive gap
`4 ≤ j < N` (`{1, ..., j - 1} ⊆ I`, `j ∉ I`) and contains `k₀ > j`, then BOTH `P̃_{I;N}` and
`P_{I;N}` have a non-simplex proper exposed face, so neither is affinely equivalent to any cyclic
polytope `P̃_{I.card; M}` (`I.card < M`). -/
theorem lemma12_part2_not_cyclic {N j : ℕ} (hj4 : 4 ≤ j) (hjN : j < N)
    (I : Finset ℕ) (hI_sub : ∀ i ∈ I, 1 ≤ i ∧ i ≤ N - 1)
    (hI_init : ∀ r : ℕ, 1 ≤ r → r < j → r ∈ I) (hj_not : j ∉ I) (hI_gt : ∃ k₀ ∈ I, j < k₀) :
    (∃ F, IsExposedFace (subKStarRelaxPolytope I N) F ∧ F ≠ subKStarRelaxPolytope I N ∧ ¬ IsSimplexSet F) ∧
    (∃ F, IsExposedFace (subKStarPolytope I N) F ∧ F ≠ subKStarPolytope I N ∧ ¬ IsSimplexSet F) ∧
    (∀ M : ℕ, I.card < M → ¬ AffEquivSet (subKStarRelaxPolytope I N) (kStarRelaxPolytope I.card M)) ∧
    (∀ M : ℕ, I.card < M → ¬ AffEquivSet (subKStarPolytope I N) (kStarRelaxPolytope I.card M)) := by
  classical
  have hne_gt : (I.filter fun i => j < i).Nonempty := by
    obtain ⟨a, haI, hja⟩ := hI_gt; exact ⟨a, Finset.mem_filter.mpr ⟨haI, hja⟩⟩
  let k₀ := (I.filter fun i => j < i).min' hne_gt
  have ⟨hk₀_mem, hk₀_gt⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne_gt)
  have hk₀_min : ∀ i ∈ I, j < i → k₀ ≤ i := fun i hiI hji => Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hiI, hji⟩)
  have hI_card_ge : 1 ≤ I.card := Finset.card_pos.mpr ⟨k₀, hk₀_mem⟩
  obtain ⟨c, hc_valid, hcol_in, htop_out, π, hπ_col, hπ_graph, hπ_inj, hF_ns⟩ :=
    lemma12_relax_face hj4 hjN I hI_sub hI_init hj_not hk₀_mem hk₀_gt hk₀_min
  let F_rel : Set (Fin I.card → ℚ) := {x ∈ subKStarRelaxPolytope I N | c ⬝ᵥ x = 0}
  have hF_rel_exp : IsExposedFace (subKStarRelaxPolytope I N) F_rel := ⟨c, 0, hc_valid, rfl⟩
  have hF_rel_prop : F_rel ≠ subKStarRelaxPolytope I N := fun h => htop_out
    ((Set.ext_iff.mp h _).mpr (subset_convexHull ℚ (Set.range (subStarCol I N)) ⟨⟨N - 1, by omega⟩, rfl⟩))
  have hFg : ∃ F, IsExposedFace (subKStarPolytope I N) F ∧ F ≠ subKStarPolytope I N ∧ ¬ IsSimplexSet F := by
    rcases Nat.even_or_odd N with hNeven | hNodd
    · have hP_eq := subKStarPolytope_eq_relax_of_even (by omega) hNeven I
      exact ⟨F_rel, hP_eq ▸ hF_rel_exp, hP_eq ▸ hF_rel_prop, hF_ns⟩
    · exact lemma12_graph_face hj4 hjN hNodd I hk₀_gt hc_valid hcol_in htop_out π hπ_col hπ_graph hπ_inj
  refine ⟨⟨F_rel, hF_rel_exp, hF_rel_prop, hF_ns⟩, hFg, fun M hM haff => ?_, fun M hM haff => ?_⟩
  · obtain ⟨G, hG, hGp, hGns⟩ := affEquivSet_preserves_nonSimplex_properFace haff hF_rel_exp hF_rel_prop hF_ns
    exact hGns (cyclicPoly_proper_exposedFace_isSimplex hI_card_ge hM hG hGp)
  · obtain ⟨F, hF, hFp, hFns⟩ := hFg
    obtain ⟨G, hG, hGp, hGns⟩ := affEquivSet_preserves_nonSimplex_properFace haff hF hFp hFns
    exact hGns (cyclicPoly_proper_exposedFace_isSimplex hI_card_ge hM hG hGp)
end Lemma12SubPolytopes
end PNP.Rauh17VerticesAndFacetsTheorem
