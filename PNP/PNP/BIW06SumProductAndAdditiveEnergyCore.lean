/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore

/-!
# Additive Energy, Finite-Field Fourier Orthogonality, & Prime-Field Sum-Product Core

This module builds the additive-combinatorics and prime-field (`ZMod p`) Fourier toolkit
underlying Boaz Barak, Russell Impagliazzo, and Avi Wigderson (*Extracting Randomness Using Few
Independent Sources*, *SIAM J. Comput.* 36(4):1095–1118, 2006, `doi:10.1137/s0097539705447141`;
*FOCS 2004*, `doi:10.1109/focs.2004.29`):

1. **Additive/Multiplicative Energy, Ruzsa, Plünnecke–Ruzsa, & Flat-Source Collision Bridge
   (`Section 1`):**
   - Cauchy–Schwarz energy-sumset and energy-product inequalities (`addEnergy_mul_card_add_ge`,
     `mulEnergy_mul_card_mul_ge`), multiplicative energy fiber expansion
     (`mulEnergy_eq_sum_card_inter_dilate`), Ruzsa triangle inequalities, and Plünnecke–Ruzsa
     sumset/difference bounds over `ZMod p`.
   - Flat-subset distributions `unifFinsetDist` bridging `NisanZuckermanExtractorCore.colProb`
     directly to additive and multiplicative energy (`colProb_sum_unifFinsetDist`,
     `colProb_mul_unifFinsetDist`, `card_support_inv_le_colProb`).
2. **Prime-Field Additive Characters, Parseval, Bilinear `L₂` Collision Bound, & Garaev (`2007`)
   (`Section 2`):**
   - Explicit complex additive character `zmodAddChar p x = exp(2πi · x.val / p)` on `ZMod p`
     (`Fact p.Prime`), character orthogonality (`zmodAddChar_sum_orthog`), discrete Fourier
     transform `zmodDFT`, Parseval identity (`zmodDFT_parseval`), and the sharp bilinear
     character-sum bound (`zmodDFT_bilinear_bound`).
   - **Exact Bilinear `L₂` Collision Bound (`zmod_bilinear_l2_collision_bound`):** for any
     functions `f, g, h : ZMod p → ℝ`, the convolution `w(u) = ∑_{x,y} f(x) g(y) h(u - x*y)`
     satisfies
     `∑ u, w(u)² - (∑ f · ∑ g · ∑ h)² / p ≤ (∑ f²) · (∑ g²) · (p · ∑ h² - (∑ h)²)`.
   - Corollaries: `|A * B + C| ≥ p * |A||B||C| / (|A||B||C| + p²)` (`zmod_mul_add_card_bound`),
     `A * B + C + D = 𝔽_p` when `|A||B||C||D| > p³` (`zmod_mul_add_add_eq_univ`), and Garaev's
     (`2007`) prime-field sum-product inequality
     `|A + A| · |A * A| ≥ min(p |A| / 2, |A|⁴ / (4 p))` for `0 ∉ A` (`garaev_sum_product_bound`).
3. **Quotient-Slope Pivot Dichotomy, Glibichuk–Konyagin Coverage, & Full-Range Sum-Product Theorem
   (`Section 3`):**
   - Quotient-slope set `quotientSlopeSet A = (A - A) / (A - A)*`, injectivity for pivot slopes
     `ξ ∉ quotientSlopeSet A` (`card_add_dilate_eq_sq_of_not_mem_quotientSlopeSet`), prime-field
     `+ 1` stepping (`exists_step_out_of_quotientSlopeSet`), and exact average dilate energy
     (`sum_addEnergy_dilates_le`, `exists_expanding_dilate`).
   - **Glibichuk–Konyagin Full-Field Coverage (`glibichuk_konyagin_four_products_cover_univ`):**
     whenever `p < |A|²`, `4 • (A * A) - 4 • (A * A) = 𝔽_p`.
   - **Full-Range `A * A + A * A` Growth (`glibichuk_konyagin_prod_add_prod_growth`):**
     for every `A ⊆ ZMod p` with `2 ≤ |A|`,
     `(1/4) * |A|⁵ * min(|A|², p) ≤ |A * A + A * A|⁶` (`≥ (1/4)^{1/6} |A|^{7/6}` for
     `|A| ≤ √p`).
   - **Full-Range Prime-Field Sum-Product Theorem (`biw06_prime_field_sum_product_theorem`,
     `biw06_max_sum_product_lower_bound`):**
     for every `A ⊆ ZMod p` with `0 ∉ A` and `2 ≤ |A|`,
     `min(|A|, p / |A|) ≤ 2²⁰ * (|A + A| / |A|)¹² * (|A * A| / |A|)⁸`, hence
     `max(|A + A|, |A * A|) ≥ (1/2) * |A| * min(|A|, p / |A|)^{1/20}` (`≥ (1/2) * |A|^{21/20}`
     for `|A| ≤ √p`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace PNP.BIW06SumProductAndAdditiveEnergyCore

open scoped BigOperators Pointwise Combinatorics.Additive
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Additive/Multiplicative Energy, Ruzsa, & Flat-Source Collision Bridge -/

section AdditiveToolkit

/-- Cauchy–Schwarz additive energy-sumset inequality: `|A|² · |B|² ≤ |A + B| · E[A, B]`. -/
theorem addEnergy_mul_card_add_ge {α : Type*} [Add α] [DecidableEq α] (A B : Finset α) :
    A.card ^ 2 * B.card ^ 2 ≤ (A + B).card * Finset.addEnergy A B :=
  Finset.le_card_add_mul_addEnergy A B

/-- Cauchy–Schwarz multiplicative energy-product inequality: `|A|² · |B|² ≤ |A * B| · Eₘ[A, B]`. -/
theorem mulEnergy_mul_card_mul_ge {α : Type*} [Mul α] [DecidableEq α] (A B : Finset α) :
    A.card ^ 2 * B.card ^ 2 ≤ (A * B).card * Finset.mulEnergy A B :=
  Finset.le_card_mul_mul_mulEnergy A B

/-- Ruzsa's additive triangle inequality (difference form): `|A - C| · |B| ≤ |A - B| · |B - C|`. -/
theorem ruzsa_triangle_sub {G : Type*} [AddCommGroup G] [DecidableEq G] (A B C : Finset G) :
    (A - C).card * B.card ≤ (A - B).card * (B - C).card := by
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub A B C
  have hcb : (C - B).card = (B - C).card := by
    rw [← Finset.card_neg, neg_sub]
  rwa [hcb] at h

/-- Ruzsa's additive triangle inequality (sum form): `|A + C| · |B| ≤ |A + B| · |B + C|`. -/
theorem ruzsa_triangle_add {G : Type*} [AddCommGroup G] [DecidableEq G] (A B C : Finset G) :
    (A + C).card * B.card ≤ (A + B).card * (B + C).card :=
  Finset.ruzsa_triangle_inequality_add_add_add A B C

/-- Ruzsa's additive triangle inequality (sub-add-add form): `|A - C| · |B| ≤ |A + B| · |B + C|`. -/
theorem ruzsa_triangle_sub_add_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) :
    (A - C).card * B.card ≤ (A + B).card * (B + C).card := by
  have h := Finset.ruzsa_triangle_inequality_sub_add_add A B C
  rwa [add_comm C B] at h

/-- Plünnecke–Ruzsa inequality (sumset power form over `ℝ`):
`#(n • B) ≤ (#(A + B) / #A) ^ n * #A` for nonempty `A`. -/
theorem pluennecke_ruzsa_nsmul_real {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B : Finset G) (n : ℕ) :
    ((n • B).card : ℝ) ≤ (((A + B).card : ℝ) / (A.card : ℝ)) ^ n * (A.card : ℝ) := by
  have h : (((n • B).card : ℚ≥0) : ℝ) ≤
      ((((((A + B).card : ℚ≥0) / (A.card : ℚ≥0)) ^ n * (A.card : ℚ≥0)) : ℚ≥0) : ℝ) := by
    exact_mod_cast Finset.pluennecke_ruzsa_inequality_nsmul_add hA B n
  simpa using h

/-- Plünnecke–Ruzsa inequality (sum-difference form over `ℝ`):
`#(m • B - n • B) ≤ (#(A + B) / #A) ^ (m + n) * #A` for nonempty `A`. -/
theorem pluennecke_ruzsa_nsmul_sub_real {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B : Finset G) (m n : ℕ) :
    ((m • B - n • B).card : ℝ) ≤
      (((A + B).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
  have h : (((m • B - n • B).card : ℚ≥0) : ℝ) ≤
      ((((((A + B).card : ℚ≥0) / (A.card : ℚ≥0)) ^ (m + n) * (A.card : ℚ≥0)) : ℚ≥0) : ℝ) := by
    exact_mod_cast Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B m n
  simpa using h

/-- Dilate of a finite subset `A ⊆ F` by a scalar `c : F`, defined as `A.image (c * ·)`. -/
def dilate {F : Type*} [Mul F] [DecidableEq F] (c : F) (A : Finset F) : Finset F :=
  A.image (c * ·)

/-- Membership characterization for `dilate c A`. -/
@[simp] theorem mem_dilate {F : Type*} [Mul F] [DecidableEq F] {c x : F} {A : Finset F} :
    x ∈ dilate c A ↔ ∃ a ∈ A, c * a = x :=
  Finset.mem_image

/-- Scaling by a nonzero field element preserves cardinality of `dilate c A`. -/
theorem card_dilate_of_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {c : F} (hc : c ≠ 0) (A : Finset F) :
    (dilate c A).card = A.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  exact mul_left_cancel₀ hc hab

/-- Dilate distributes over pointwise addition in a ring. -/
theorem dilate_add {F : Type*} [Ring F] [DecidableEq F] (c : F) (A B : Finset F) :
    dilate c (A + B) = dilate c A + dilate c B := by
  ext z
  simp only [dilate, Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨c * a, ⟨a, ha, rfl⟩, c * b, ⟨b, hb, rfl⟩, (mul_add c a b).symm⟩
  · rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, mul_add c a b⟩

/-- Dilate distributes over pointwise subtraction in a ring. -/
theorem dilate_sub {F : Type*} [Ring F] [DecidableEq F] (c : F) (A B : Finset F) :
    dilate c (A - B) = dilate c A - dilate c B := by
  ext z
  simp only [dilate, Finset.mem_image, Finset.mem_sub]
  constructor
  · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨c * a, ⟨a, ha, rfl⟩, c * b, ⟨b, hb, rfl⟩, (mul_sub c a b).symm⟩
  · rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, mul_sub c a b⟩

/-- Negating a dilate gives the dilate by `-c`. -/
theorem neg_dilate {F : Type*} [Ring F] [DecidableEq F] (c : F) (A : Finset F) :
    -dilate c A = dilate (-c) A := by
  ext z
  simp only [dilate, Finset.mem_neg, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, neg_mul c a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨c * a, ⟨a, ha, rfl⟩, (neg_mul c a).symm⟩

/-- For a subset `A` of a field with `0 ∉ A`, the multiplicative energy `Eₘ[A, A]` equals the
sum of pairwise dilate intersection sizes `∑ x ∈ A, ∑ y ∈ A, #(dilate x A ∩ dilate y A)`. -/
theorem mulEnergy_eq_sum_card_inter_dilate {F : Type*} [Field F] [DecidableEq F]
    (A : Finset F) (h0 : (0 : F) ∉ A) :
    Finset.mulEnergy A A = ∑ x ∈ A, ∑ y ∈ A, (dilate x A ∩ dilate y A).card := by
  unfold Finset.mulEnergy
  have h1 :
      (((A ×ˢ A) ×ˢ A ×ˢ A).filter (fun q => q.1.1 * q.2.1 = q.1.2 * q.2.2)).card =
        ∑ xy ∈ A ×ˢ A, ((A ×ˢ A).filter (fun ab => xy.1 * ab.1 = xy.2 * ab.2)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [Finset.card_filter]
  rw [h1, Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
  refine Finset.card_bij (fun ab _ => x * ab.1) ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    rw [Finset.mem_inter, mem_dilate, mem_dilate]
    exact ⟨⟨ab.1, hab.1.1, rfl⟩, ⟨ab.2, hab.1.2, hab.2.symm⟩⟩
  · intro ab₁ hab₁ ab₂ hab₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at hab₁ hab₂
    have hfst : ab₁.1 = ab₂.1 := mul_left_cancel₀ hx0 heq
    have hsnd : ab₁.2 = ab₂.2 := by
      apply mul_left_cancel₀ hy0
      rw [← hab₁.2, ← hab₂.2, hfst]
    exact Prod.ext hfst hsnd
  · intro z hz
    rw [Finset.mem_inter, mem_dilate, mem_dilate] at hz
    rcases hz with ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
    exact ⟨(a, b), by simp [ha, hb, hba.symm], rfl⟩

/-- Uniform `ℚ`-valued flat distribution supported on a nonempty finite subset `A : Finset α`. -/
def unifFinsetDist {α : Type} [Fintype α] [DecidableEq α]
    (A : Finset α) (hA : A.Nonempty) : NisanZuckermanExtractorCore.Dist α where
  p x := if x ∈ A then (1 : ℚ) / (A.card : ℚ) else 0
  nonneg x := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    have hpos : (0 : ℚ) < (A.card : ℚ) := by exact_mod_cast hA.card_pos
    calc
      ∑ x : α, (if x ∈ A then (1 : ℚ) / (A.card : ℚ) else 0)
          = ∑ _x ∈ A, (1 : ℚ) / (A.card : ℚ) := by
            rw [← Finset.sum_filter]
            congr 1
            ext x
            simp
      _ = (A.card : ℚ) * ((1 : ℚ) / (A.card : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by field_simp [ne_of_gt hpos]

/-- Collision probability of the flat distribution `unifFinsetDist A hA` is `1 / |A|`. -/
theorem colProb_unifFinsetDist {α : Type} [Fintype α] [DecidableEq α]
    (A : Finset α) (hA : A.Nonempty) :
    colProb (unifFinsetDist A hA) = (1 : ℚ) / (A.card : ℚ) := by
  have hpos : (0 : ℚ) < (A.card : ℚ) := by exact_mod_cast hA.card_pos
  unfold colProb unifFinsetDist
  dsimp only
  calc
    ∑ x : α, (if x ∈ A then (1 : ℚ) / (A.card : ℚ) else 0) ^ 2
        = ∑ x : α, (if x ∈ A then ((1 : ℚ) / (A.card : ℚ)) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
    _ = ∑ _x ∈ A, ((1 : ℚ) / (A.card : ℚ)) ^ 2 := by
          rw [← Finset.sum_filter]
          congr 1
          ext x
          simp
    _ = (A.card : ℚ) * ((1 : ℚ) / (A.card : ℚ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (1 : ℚ) / (A.card : ℚ) := by field_simp [ne_of_gt hpos]

/-- Support-size lower bound from collision probability: if `D` puts zero mass outside `S`,
then `1 ≤ #S * colProb D` (equivalently `1 / #S ≤ colProb D`). -/
theorem one_le_card_support_mul_colProb {α : Type} [Fintype α] [DecidableEq α]
    (D : NisanZuckermanExtractorCore.Dist α) (S : Finset α) (hsupp : ∀ x : α, x ∉ S → D.p x = 0) :
    (1 : ℚ) ≤ (S.card : ℚ) * colProb D := by
  have hsum : ∑ x ∈ S, D.p x = 1 := by
    rw [← D.sum_one]
    exact Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => hsupp x hx)
  have hsq : (∑ x ∈ S, D.p x) ^ 2 ≤ (S.card : ℚ) * ∑ x ∈ S, D.p x ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq (s := S) (f := fun _ => (1 : ℚ)) (g := D.p))
  have hcol : ∑ x ∈ S, D.p x ^ 2 = colProb D := by
    unfold colProb
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
    rw [hsupp x hx]
    ring
  rw [hsum, one_pow, hcol] at hsq
  exact hsq

/-- Exact bridge between collision probability of `U_A + U_B` and additive energy `E[A, B]`. -/
theorem colProb_sum_unifFinsetDist {α : Type} [Fintype α] [Add α] [DecidableEq α]
    (A B : Finset α) (hA : A.Nonempty) (hB : B.Nonempty) :
    colProb (mapDist (fun xy : α × α => xy.1 + xy.2)
        (prodDist (unifFinsetDist A hA) (unifFinsetDist B hB))) =
      (Finset.addEnergy A B : ℚ) / ((A.card : ℚ) ^ 2 * (B.card : ℚ) ^ 2) := by
  have hpt : ∀ s : α,
      (mapDist (fun xy : α × α => xy.1 + xy.2)
          (prodDist (unifFinsetDist A hA) (unifFinsetDist B hB))).p s =
        (((A ×ˢ B).filter (fun xy => xy.1 + xy.2 = s)).card : ℚ) /
          ((A.card : ℚ) * (B.card : ℚ)) := by
    intro s
    unfold mapDist prodDist unifFinsetDist
    dsimp only
    have hrewrite :
        (∑ xy : α × α,
          if xy.1 + xy.2 = s then
            (if xy.1 ∈ A then (1 : ℚ) / (A.card : ℚ) else 0) *
            (if xy.2 ∈ B then (1 : ℚ) / (B.card : ℚ) else 0)
          else 0) =
        ∑ _xy ∈ (A ×ˢ B).filter (fun xy => xy.1 + xy.2 = s),
          (1 : ℚ) / ((A.card : ℚ) * (B.card : ℚ)) := by
      have hterm : ∀ xy : α × α,
          (if xy.1 + xy.2 = s then
            (if xy.1 ∈ A then (1 : ℚ) / (A.card : ℚ) else 0) *
            (if xy.2 ∈ B then (1 : ℚ) / (B.card : ℚ) else 0)
          else 0) =
          if xy ∈ (A ×ˢ B).filter (fun xy => xy.1 + xy.2 = s) then
            (1 : ℚ) / ((A.card : ℚ) * (B.card : ℚ))
          else 0 := by
        intro xy
        by_cases h1 : xy.1 ∈ A <;> by_cases h2 : xy.2 ∈ B <;> by_cases h3 : xy.1 + xy.2 = s <;>
          simp [h1, h2, h3]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      congr 1
      ext xy
      simp
    rw [hrewrite, Finset.sum_const, nsmul_eq_mul]
    ring
  unfold colProb
  simp_rw [hpt]
  rw [Finset.addEnergy_eq_sum_sq (s := A) (t := B)]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- Exact bridge between collision probability of `U_A * U_B` and multiplicative energy `Eₘ[A, B]`. -/
theorem colProb_mul_unifFinsetDist {α : Type} [Fintype α] [Mul α] [DecidableEq α]
    (A B : Finset α) (hA : A.Nonempty) (hB : B.Nonempty) :
    colProb (mapDist (fun xy : α × α => xy.1 * xy.2)
        (prodDist (unifFinsetDist A hA) (unifFinsetDist B hB))) =
      (Finset.mulEnergy A B : ℚ) / ((A.card : ℚ) ^ 2 * (B.card : ℚ) ^ 2) := by
  have hpt : ∀ s : α,
      (mapDist (fun xy : α × α => xy.1 * xy.2)
          (prodDist (unifFinsetDist A hA) (unifFinsetDist B hB))).p s =
        (((A ×ˢ B).filter (fun xy => xy.1 * xy.2 = s)).card : ℚ) /
          ((A.card : ℚ) * (B.card : ℚ)) := by
    intro s
    unfold mapDist prodDist unifFinsetDist
    dsimp only
    have hrewrite :
        (∑ xy : α × α,
          if xy.1 * xy.2 = s then
            (if xy.1 ∈ A then (1 : ℚ) / (A.card : ℚ) else 0) *
            (if xy.2 ∈ B then (1 : ℚ) / (B.card : ℚ) else 0)
          else 0) =
        ∑ _xy ∈ (A ×ˢ B).filter (fun xy => xy.1 * xy.2 = s),
          (1 : ℚ) / ((A.card : ℚ) * (B.card : ℚ)) := by
      have hterm : ∀ xy : α × α,
          (if xy.1 * xy.2 = s then
            (if xy.1 ∈ A then (1 : ℚ) / (A.card : ℚ) else 0) *
            (if xy.2 ∈ B then (1 : ℚ) / (B.card : ℚ) else 0)
          else 0) =
          if xy ∈ (A ×ˢ B).filter (fun xy => xy.1 * xy.2 = s) then
            (1 : ℚ) / ((A.card : ℚ) * (B.card : ℚ))
          else 0 := by
        intro xy
        by_cases h1 : xy.1 ∈ A <;> by_cases h2 : xy.2 ∈ B <;> by_cases h3 : xy.1 * xy.2 = s <;>
          simp [h1, h2, h3]
        ring
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      congr 1
      ext xy
      simp
    rw [hrewrite, Finset.sum_const, nsmul_eq_mul]
    ring
  unfold colProb
  simp_rw [hpt]
  rw [Finset.mulEnergy_eq_sum_sq (s := A) (t := B)]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

end AdditiveToolkit

/-! ## Section 2: Prime-Field Additive Characters, Parseval, & Bilinear Fourier Bounds -/

section ZModFourier

/-- Canonical primitive complex additive character `ψ(x) = exp(2πi · x.val / p)` on `ZMod p`. -/
noncomputable def zmodAddChar (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

/-- `zmodAddChar p 0 = 1`. -/
@[simp] theorem zmodAddChar_zero (p : ℕ) [NeZero p] : zmodAddChar p 0 = 1 := by
  simp [zmodAddChar]

/-- Exponent periodicity: `exp(2πi · (n : ℂ) / p) = zmodAddChar p (n : ZMod p)` for `p > 0`. -/
theorem zmodAddChar_natCast {p : ℕ} [NeZero p] (n : ℕ) :
    zmodAddChar p (n : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold zmodAddChar
  rw [ZMod.val_natCast]
  have hdiv : (n : ℂ) = ((n % p : ℕ) : ℂ) + (p : ℂ) * ((n / p : ℕ) : ℂ) := by
    have hnat : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
    exact_mod_cast hnat
  conv_rhs => rw [hdiv]
  have hsplit :
      2 * Real.pi * Complex.I * (((n % p : ℕ) : ℂ) + (p : ℂ) * ((n / p : ℕ) : ℂ)) / (p : ℂ) =
        2 * Real.pi * Complex.I * ((n % p : ℕ) : ℂ) / (p : ℂ) +
          ((n / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hp0]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Additivity of `zmodAddChar`: `ψ(x + y) = ψ(x) * ψ(y)`. -/
theorem zmodAddChar_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    zmodAddChar p (x + y) = zmodAddChar p x * zmodAddChar p y := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod p) := by simp
  rw [hxy, zmodAddChar_natCast]
  unfold zmodAddChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Conjugation of `zmodAddChar`: `star (ψ x) = ψ (-x)`. -/
theorem zmodAddChar_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    zmodAddChar p (-x) = star (zmodAddChar p x) := by
  have hnorm : Complex.normSq (zmodAddChar p x) = 1 := by
    unfold zmodAddChar
    have harg :
        2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
          (((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hmul : zmodAddChar p x * zmodAddChar p (-x) = 1 := by
    rw [← zmodAddChar_add, add_neg_cancel, zmodAddChar_zero]
  have hstar : zmodAddChar p x * star (zmodAddChar p x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hnorm, Complex.ofReal_one]
  have hne : zmodAddChar p x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul.trans hstar.symm)

/-- Unit modulus: `‖zmodAddChar p x‖ = 1`. -/
theorem norm_zmodAddChar (p : ℕ) (x : ZMod p) : ‖zmodAddChar p x‖ = 1 := by
  unfold zmodAddChar
  have harg :
      2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) =
        (((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `zmodAddChar p a ≠ 1` whenever `a ≠ 0` in `ZMod p` (`p > 0`). -/
theorem zmodAddChar_ne_one_of_ne_zero {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    zmodAddChar p a ≠ 1 := by
  unfold zmodAddChar
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval_c : (a.val : ℂ) = (n : ℂ) * (p : ℂ) := by
    have h1 : 2 * Real.pi * Complex.I * (a.val : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) * (p : ℂ) := by
      have := congr_arg (· * (p : ℂ)) hn
      rw [div_mul_cancel₀ _ hp0] at this
      exact this
    have h2 : (2 * Real.pi * Complex.I) * (a.val : ℂ) =
        (2 * Real.pi * Complex.I) * ((n : ℂ) * (p : ℂ)) := by
      linear_combination h1
    have hfac : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
    exact mul_left_cancel₀ hfac h2
  have hval_z : (a.val : ℤ) = n * (p : ℤ) := by
    exact_mod_cast hval_c
  have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
  have hlt : a.val < p := a.val_lt
  have hdiv : (p : ℤ) ∣ (a.val : ℤ) := ⟨n, by linarith⟩
  have hdiv_nat : p ∣ a.val := Int.natCast_dvd_natCast.mp hdiv
  exact absurd (Nat.le_of_dvd hpos hdiv_nat) (not_le_of_gt hlt)

/-- Additive character orthogonality over `ZMod p`:
`∑ x : ZMod p, ψ(a * x) = if a = 0 then p else 0`. -/
theorem zmodAddChar_sum_orthog {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ x : ZMod p, zmodAddChar p (a * x) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · simp only [ha, ↓reduceIte]
    have hshift :
        zmodAddChar p a * (∑ x : ZMod p, zmodAddChar p (a * x)) =
          ∑ x : ZMod p, zmodAddChar p (a * x) := by
      rw [Finset.mul_sum]
      have hterm : ∀ x : ZMod p,
          zmodAddChar p a * zmodAddChar p (a * x) = zmodAddChar p (a * (x + 1)) := by
        intro x
        rw [← zmodAddChar_add, mul_add, mul_one, add_comm]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun x => zmodAddChar p (a * x))
    have hsub : (zmodAddChar p a - 1) * (∑ x : ZMod p, zmodAddChar p (a * x)) = 0 := by
      linear_combination hshift
    have hne : zmodAddChar p a - 1 ≠ 0 := sub_ne_zero.mpr (zmodAddChar_ne_one_of_ne_zero ha)
    exact (mul_eq_zero.mp hsub).resolve_left hne

/-- Discrete Fourier transform of `f : ZMod p → ℝ` at frequency `a : ZMod p`. -/
noncomputable def zmodDFT {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (a : ZMod p) : ℂ :=
  ∑ x : ZMod p, (f x : ℂ) * zmodAddChar p (a * x)

/-- Zero-frequency Fourier coefficient equals the sum of `f`. -/
theorem zmodDFT_zero {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    zmodDFT f 0 = ((∑ x : ZMod p, f x : ℝ) : ℂ) := by
  unfold zmodDFT
  simp

/-- Parseval identity over `ZMod p`: `∑ a, ‖f̂(a)‖² = p * ∑ x, (f x)²`. -/
theorem zmodDFT_parseval {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    ∑ a : ZMod p, ‖zmodDFT f a‖ ^ 2 = (p : ℝ) * ∑ x : ZMod p, (f x) ^ 2 := by
  have hC :
      ((∑ a : ZMod p, ‖zmodDFT f a‖ ^ 2 : ℝ) : ℂ) =
        (((p : ℝ) * ∑ x : ZMod p, (f x) ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ a : ZMod p,
        ((‖zmodDFT f a‖ : ℂ) ^ 2) = zmodDFT f a * star (zmodDFT f a) := by
      intro a
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    push_cast
    simp_rw [h1]
    have hstar : ∀ a : ZMod p,
        star (zmodDFT f a) = ∑ y : ZMod p, (f y : ℂ) * zmodAddChar p (-(a * y)) := by
      intro a
      unfold zmodDFT
      rw [Complex.star_def, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, zmodAddChar_neg]
    simp_rw [hstar]
    unfold zmodDFT
    calc
      ∑ a : ZMod p, (∑ x : ZMod p, (f x : ℂ) * zmodAddChar p (a * x)) *
          (∑ y : ZMod p, (f y : ℂ) * zmodAddChar p (-(a * y)))
          = ∑ a : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
              (f x : ℂ) * (f y : ℂ) * zmodAddChar p (a * (x - y)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hchar : zmodAddChar p (a * x) * zmodAddChar p (-(a * y)) =
                zmodAddChar p (a * (x - y)) := by
              rw [← zmodAddChar_add]
              congr 1
              ring
            linear_combination ((f x : ℂ) * (f y : ℂ)) * hchar
      _ = ∑ x : ZMod p, ∑ y : ZMod p,
            (f x : ℂ) * (f y : ℂ) * ∑ a : ZMod p, zmodAddChar p ((x - y) * a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mul_comm a (x - y)]
      _ = ∑ x : ZMod p, ∑ y : ZMod p,
            (f x : ℂ) * (f y : ℂ) * (if x - y = 0 then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [zmodAddChar_sum_orthog]
      _ = ∑ x : ZMod p, (f x : ℂ) * (f x : ℂ) * (p : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hyx
              have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
              simp [hne]
            · intro hx
              exact absurd (Finset.mem_univ x) hx
      _ = (p : ℂ) * ∑ x : ZMod p, (f x : ℂ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
  exact Complex.ofReal_injective hC

/-- Nonzero-frequency Parseval identity: `∑_{a ≠ 0} ‖f̂(a)‖² = p * ∑ f² - (∑ f)²`. -/
theorem zmodDFT_parseval_ne_zero {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT f a‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, (f x) ^ 2 - (∑ x : ZMod p, f x) ^ 2 := by
  have hsplit :
      ∑ a : ZMod p, ‖zmodDFT f a‖ ^ 2 =
        ‖zmodDFT f 0‖ ^ 2 + ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT f a‖ ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))).symm
  have h0 : ‖zmodDFT f 0‖ ^ 2 = (∑ x : ZMod p, f x) ^ 2 := by
    rw [zmodDFT_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  linarith [zmodDFT_parseval f, hsplit, h0]

/-- Bilinear character-sum bound over a prime field `ZMod p`: for any `a ≠ 0`,
`‖∑_{x,y} f(x) g(y) ψ(a x y)‖² ≤ p · (∑ f²) · (∑ g²)`. -/
theorem zmodDFT_bilinear_bound {p : ℕ} [Fact p.Prime] (f g : ZMod p → ℝ)
    {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ x : ZMod p, ∑ y : ZMod p, (f x : ℂ) * (g y : ℂ) * zmodAddChar p (a * (x * y))‖ ^ 2 ≤
      (p : ℝ) * (∑ x : ZMod p, (f x) ^ 2) * (∑ y : ZMod p, (g y) ^ 2) := by
  have hrewrite :
      (∑ x : ZMod p, ∑ y : ZMod p, (f x : ℂ) * (g y : ℂ) * zmodAddChar p (a * (x * y))) =
        ∑ x : ZMod p, (f x : ℂ) * zmodDFT g (a * x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold zmodDFT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring_nf
  rw [hrewrite]
  have htri :
      ‖∑ x : ZMod p, (f x : ℂ) * zmodDFT g (a * x)‖ ≤
        ∑ x : ZMod p, |f x| * ‖zmodDFT g (a * x)‖ := by
    calc
      ‖∑ x : ZMod p, (f x : ℂ) * zmodDFT g (a * x)‖
          ≤ ∑ x : ZMod p, ‖(f x : ℂ) * zmodDFT g (a * x)‖ := norm_sum_le _ _
      _ = ∑ x : ZMod p, |f x| * ‖zmodDFT g (a * x)‖ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq :
      ‖∑ x : ZMod p, (f x : ℂ) * zmodDFT g (a * x)‖ ^ 2 ≤
        (∑ x : ZMod p, |f x| * ‖zmodDFT g (a * x)‖) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs :
      (∑ x : ZMod p, |f x| * ‖zmodDFT g (a * x)‖) ^ 2 ≤
        (∑ x : ZMod p, |f x| ^ 2) * (∑ x : ZMod p, ‖zmodDFT g (a * x)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => |f x|) (fun x => ‖zmodDFT g (a * x)‖)
  have hbij :
      ∑ x : ZMod p, ‖zmodDFT g (a * x)‖ ^ 2 = ∑ u : ZMod p, ‖zmodDFT g u‖ ^ 2 := by
    let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ a ha
    exact Equiv.sum_comp e (fun u => ‖zmodDFT g u‖ ^ 2)
  have hf2 : (∑ x : ZMod p, |f x| ^ 2) = ∑ x : ZMod p, (f x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => sq_abs (f x)
  calc
    ‖∑ x : ZMod p, (f x : ℂ) * zmodDFT g (a * x)‖ ^ 2
        ≤ (∑ x : ZMod p, |f x| ^ 2) * (∑ x : ZMod p, ‖zmodDFT g (a * x)‖ ^ 2) := hsq.trans hcs
    _ = (∑ x : ZMod p, (f x) ^ 2) * ((p : ℝ) * ∑ y : ZMod p, (g y) ^ 2) := by
          rw [hf2, hbij, zmodDFT_parseval]
    _ = (p : ℝ) * (∑ x : ZMod p, (f x) ^ 2) * (∑ y : ZMod p, (g y) ^ 2) := by ring

/-- Pointwise bilinear convolution `w(u) = ∑_{x,y} f(x) g(y) h(u - x * y)` over `ZMod p`. -/
def zmodMulAddConv {p : ℕ} [NeZero p] (f g h : ZMod p → ℝ) (u : ZMod p) : ℝ :=
  ∑ x : ZMod p, ∑ y : ZMod p, f x * g y * h (u - x * y)

/-- Fourier transform factorization of `zmodMulAddConv`:
`ŵ(a) = (∑_{x,y} f(x) g(y) ψ(a x y)) · ĥ(a)`. -/
theorem zmodDFT_mulAddConv {p : ℕ} [NeZero p] (f g h : ZMod p → ℝ) (a : ZMod p) :
    zmodDFT (zmodMulAddConv f g h) a =
      (∑ x : ZMod p, ∑ y : ZMod p, (f x : ℂ) * (g y : ℂ) * zmodAddChar p (a * (x * y))) *
        zmodDFT h a := by
  unfold zmodDFT zmodMulAddConv
  calc
    ∑ u : ZMod p, ((∑ x : ZMod p, ∑ y : ZMod p, f x * g y * h (u - x * y) : ℝ) : ℂ) *
        zmodAddChar p (a * u)
        = ∑ u : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
            (f x : ℂ) * (g y : ℂ) * (h (u - x * y) : ℂ) * zmodAddChar p (a * u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ x : ZMod p, ∑ y : ZMod p,
          (f x : ℂ) * (g y : ℂ) * zmodAddChar p (a * (x * y)) *
            ∑ u : ZMod p, (h (u - x * y) : ℂ) * zmodAddChar p (a * (u - x * y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hch : zmodAddChar p (a * u) =
              zmodAddChar p (a * (x * y)) * zmodAddChar p (a * (u - x * y)) := by
            rw [← zmodAddChar_add]
            congr 1
            ring
          rw [hch]
          ring
    _ = ∑ x : ZMod p, ∑ y : ZMod p,
          (f x : ℂ) * (g y : ℂ) * zmodAddChar p (a * (x * y)) *
            ∑ z : ZMod p, (h z : ℂ) * zmodAddChar p (a * z) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          congr 1
          exact Equiv.sum_comp (Equiv.subRight (x * y))
            (fun z => (h z : ℂ) * zmodAddChar p (a * z))
    _ = (∑ x : ZMod p, ∑ y : ZMod p, (f x : ℂ) * (g y : ℂ) * zmodAddChar p (a * (x * y))) *
          ∑ z : ZMod p, (h z : ℂ) * zmodAddChar p (a * z) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]

/-- Total mass of `zmodMulAddConv`: `∑ u, w(u) = (∑ f) · (∑ g) · (∑ h)`. -/
theorem sum_zmodMulAddConv {p : ℕ} [NeZero p] (f g h : ZMod p → ℝ) :
    ∑ u : ZMod p, zmodMulAddConv f g h u =
      (∑ x : ZMod p, f x) * (∑ y : ZMod p, g y) * (∑ z : ZMod p, h z) := by
  have h0 := zmodDFT_mulAddConv f g h 0
  rw [zmodDFT_zero, zmodDFT_zero] at h0
  have hxy :
      (∑ x : ZMod p, ∑ y : ZMod p, (f x : ℂ) * (g y : ℂ) * zmodAddChar p (0 * (x * y))) =
        (((∑ x : ZMod p, f x) * (∑ y : ZMod p, g y) : ℝ) : ℂ) := by
    simp only [zero_mul, zmodAddChar_zero, mul_one]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  rw [hxy] at h0
  have hC :
      ((∑ u : ZMod p, zmodMulAddConv f g h u : ℝ) : ℂ) =
        (((∑ x : ZMod p, f x) * (∑ y : ZMod p, g y) * (∑ z : ZMod p, h z) : ℝ) : ℂ) := by
    push_cast at h0 ⊢
    exact h0
  exact Complex.ofReal_injective hC

/-- **Exact Bilinear `L₂` Fourier Collision Bound over `ZMod p`:**
For any `f, g, h : ZMod p → ℝ` (`Fact p.Prime`), letting `w = zmodMulAddConv f g h`:
`p · ∑ w² - (∑ f · ∑ g · ∑ h)² ≤ p · (∑ f²) · (∑ g²) · (p · ∑ h² - (∑ h)²)`. -/
theorem zmod_bilinear_l2_collision_bound {p : ℕ} [Fact p.Prime] (f g h : ZMod p → ℝ) :
    (p : ℝ) * ∑ u : ZMod p, (zmodMulAddConv f g h u) ^ 2 -
        ((∑ x : ZMod p, f x) * (∑ y : ZMod p, g y) * (∑ z : ZMod p, h z)) ^ 2 ≤
      (p : ℝ) * (∑ x : ZMod p, (f x) ^ 2) * (∑ y : ZMod p, (g y) ^ 2) *
        ((p : ℝ) * (∑ z : ZMod p, (h z) ^ 2) - (∑ z : ZMod p, h z) ^ 2) := by
  have hlhs :
      (p : ℝ) * ∑ u : ZMod p, (zmodMulAddConv f g h u) ^ 2 -
          ((∑ x : ZMod p, f x) * (∑ y : ZMod p, g y) * (∑ z : ZMod p, h z)) ^ 2 =
        ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT (zmodMulAddConv f g h) a‖ ^ 2 := by
    rw [zmodDFT_parseval_ne_zero, sum_zmodMulAddConv]
  rw [hlhs]
  calc
    ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT (zmodMulAddConv f g h) a‖ ^ 2
        = ∑ a ∈ Finset.univ.erase (0 : ZMod p),
            ‖∑ x : ZMod p, ∑ y : ZMod p,
              (f x : ℂ) * (g y : ℂ) * zmodAddChar p (a * (x * y))‖ ^ 2 *
            ‖zmodDFT h a‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [zmodDFT_mulAddConv, norm_mul, mul_pow]
    _ ≤ ∑ a ∈ Finset.univ.erase (0 : ZMod p),
          ((p : ℝ) * (∑ x : ZMod p, (f x) ^ 2) * (∑ y : ZMod p, (g y) ^ 2)) *
            ‖zmodDFT h a‖ ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
          exact mul_le_mul_of_nonneg_right (zmodDFT_bilinear_bound f g ha0) (sq_nonneg _)
    _ = (p : ℝ) * (∑ x : ZMod p, (f x) ^ 2) * (∑ y : ZMod p, (g y) ^ 2) *
          ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT h a‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ = (p : ℝ) * (∑ x : ZMod p, (f x) ^ 2) * (∑ y : ZMod p, (g y) ^ 2) *
          ((p : ℝ) * (∑ z : ZMod p, (h z) ^ 2) - (∑ z : ZMod p, h z) ^ 2) := by
          rw [zmodDFT_parseval_ne_zero]

/-- Indicator function `1_A : ZMod p → ℝ` of a finite subset `A ⊆ ZMod p`. -/
def indReal {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) : ℝ :=
  if x ∈ A then 1 else 0

/-- Sum of `indReal A` equals `#A`. -/
theorem sum_indReal {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    ∑ x : ZMod p, indReal A x = (A.card : ℝ) := by
  unfold indReal
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun x : ZMod p => x ∈ A) = A := by ext x; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Sum of squares of `indReal A` equals `#A`. -/
theorem sum_indReal_sq {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    ∑ x : ZMod p, (indReal A x) ^ 2 = (A.card : ℝ) := by
  have hsq : ∀ x : ZMod p, (indReal A x) ^ 2 = indReal A x := by
    intro x; unfold indReal; split_ifs <;> norm_num
  simp_rw [hsq]
  exact sum_indReal A

/-- Fourier bilinear incidence inequality for four subsets `A, B, C, D ⊆ ZMod p`:
the number `I` of quadruples `(a, b, c, d) ∈ A × B × C × D` with `a * b + c = d` satisfies
`|I - |A||B||C||D| / p| ≤ √(p · |A| · |B| · |C| · |D|)`. -/
theorem zmod_bilinear_four_set_incidence {p : ℕ} [Fact p.Prime]
    (A B C D : Finset (ZMod p)) :
    |∑ u : ZMod p, zmodMulAddConv (indReal A) (indReal B) (indReal C) u * indReal D u -
        (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) / (p : ℝ)| ≤
      Real.sqrt ((p : ℝ) * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let w : ZMod p → ℝ := zmodMulAddConv (indReal A) (indReal B) (indReal C)
  have hparseval_inner :
      (((p : ℝ) * ∑ u : ZMod p, w u * indReal D u : ℝ) : ℂ) =
        ∑ a : ZMod p, zmodDFT w a * star (zmodDFT (indReal D) a) := by
    have hstar : ∀ a : ZMod p,
        star (zmodDFT (indReal D) a) =
          ∑ v : ZMod p, (indReal D v : ℂ) * zmodAddChar p (-(a * v)) := by
      intro a
      unfold zmodDFT
      rw [Complex.star_def, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, zmodAddChar_neg]
    simp_rw [hstar]
    unfold zmodDFT
    symm
    calc
      ∑ a : ZMod p, (∑ u : ZMod p, (w u : ℂ) * zmodAddChar p (a * u)) *
          (∑ v : ZMod p, (indReal D v : ℂ) * zmodAddChar p (-(a * v)))
          = ∑ a : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
              (w u : ℂ) * (indReal D v : ℂ) * zmodAddChar p (a * (u - v)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hch : zmodAddChar p (a * u) * zmodAddChar p (-(a * v)) =
                zmodAddChar p (a * (u - v)) := by
              rw [← zmodAddChar_add]; congr 1; ring
            linear_combination ((w u : ℂ) * (indReal D v : ℂ)) * hch
      _ = ∑ u : ZMod p, ∑ v : ZMod p,
            (w u : ℂ) * (indReal D v : ℂ) * ∑ a : ZMod p, zmodAddChar p ((u - v) * a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mul_comm a (u - v)]
      _ = ∑ u : ZMod p, ∑ v : ZMod p,
            (w u : ℂ) * (indReal D v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [zmodAddChar_sum_orthog]
      _ = ∑ u : ZMod p, (w u : ℂ) * (indReal D u : ℂ) * (p : ℂ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single u]
            · simp
            · intro v _ hvu
              have hne : u - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hvu)
              simp [hne]
            · intro hu; exact absurd (Finset.mem_univ u) hu
      _ = (((p : ℝ) * ∑ u : ZMod p, w u * indReal D u : ℝ) : ℂ) := by
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            ring
  have h0term :
      zmodDFT w 0 * star (zmodDFT (indReal D) 0) =
        (((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) : ℝ) : ℂ) := by
    rw [zmodDFT_zero, zmodDFT_zero, sum_zmodMulAddConv, sum_indReal, sum_indReal,
      sum_indReal, sum_indReal, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hdiff_c :
      (((p : ℝ) * ∑ u : ZMod p, w u * indReal D u -
          (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) : ℝ) : ℂ) =
        ∑ a ∈ Finset.univ.erase (0 : ZMod p), zmodDFT w a * star (zmodDFT (indReal D) a) := by
    rw [Complex.ofReal_sub, hparseval_inner,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), h0term]
    ring
  have hnorm_diff :
      |(p : ℝ) * ∑ u : ZMod p, w u * indReal D u -
          (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ)| =
        ‖∑ a ∈ Finset.univ.erase (0 : ZMod p), zmodDFT w a * star (zmodDFT (indReal D) a)‖ := by
    rw [← hdiff_c, Complex.norm_real, Real.norm_eq_abs]
  have hbound_sq :
      ‖∑ a ∈ Finset.univ.erase (0 : ZMod p), zmodDFT w a * star (zmodDFT (indReal D) a)‖ ^ 2 ≤
        ((p : ℝ) ^ 3 * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ)) := by
    have htri :
        ‖∑ a ∈ Finset.univ.erase (0 : ZMod p), zmodDFT w a * star (zmodDFT (indReal D) a)‖ ≤
          ∑ a ∈ Finset.univ.erase (0 : ZMod p),
            Real.sqrt ((p : ℝ) * (A.card : ℝ) * (B.card : ℝ)) *
              (‖zmodDFT (indReal C) a‖ * ‖zmodDFT (indReal D) a‖) := by
      calc
        ‖∑ a ∈ Finset.univ.erase (0 : ZMod p), zmodDFT w a * star (zmodDFT (indReal D) a)‖
            ≤ ∑ a ∈ Finset.univ.erase (0 : ZMod p),
                ‖zmodDFT w a * star (zmodDFT (indReal D) a)‖ := norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.univ.erase (0 : ZMod p),
              Real.sqrt ((p : ℝ) * (A.card : ℝ) * (B.card : ℝ)) *
                (‖zmodDFT (indReal C) a‖ * ‖zmodDFT (indReal D) a‖) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
              have hbil := zmodDFT_bilinear_bound (indReal A) (indReal B) ha0
              rw [sum_indReal_sq, sum_indReal_sq] at hbil
              have hbil_sqrt :
                  ‖∑ x : ZMod p, ∑ y : ZMod p,
                    (indReal A x : ℂ) * (indReal B y : ℂ) * zmodAddChar p (a * (x * y))‖ ≤
                    Real.sqrt ((p : ℝ) * (A.card : ℝ) * (B.card : ℝ)) := by
                exact Real.le_sqrt_of_sq_le hbil
              rw [norm_mul, norm_star, zmodDFT_mulAddConv, norm_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_right hbil_sqrt (by positivity)
    rw [← Finset.mul_sum] at htri
    have hcs :
        (∑ a ∈ Finset.univ.erase (0 : ZMod p),
            ‖zmodDFT (indReal C) a‖ * ‖zmodDFT (indReal D) a‖) ^ 2 ≤
          (∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT (indReal C) a‖ ^ 2) *
            (∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT (indReal D) a‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hC_le : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT (indReal C) a‖ ^ 2 ≤
        (p : ℝ) * (C.card : ℝ) := by
      rw [zmodDFT_parseval_ne_zero, sum_indReal_sq, sum_indReal]
      nlinarith [sq_nonneg (C.card : ℝ)]
    have hD_le : ∑ a ∈ Finset.univ.erase (0 : ZMod p), ‖zmodDFT (indReal D) a‖ ^ 2 ≤
        (p : ℝ) * (D.card : ℝ) := by
      rw [zmodDFT_parseval_ne_zero, sum_indReal_sq, sum_indReal]
      nlinarith [sq_nonneg (D.card : ℝ)]
    calc
      ‖∑ a ∈ Finset.univ.erase (0 : ZMod p), zmodDFT w a * star (zmodDFT (indReal D) a)‖ ^ 2
          ≤ (Real.sqrt ((p : ℝ) * (A.card : ℝ) * (B.card : ℝ)) *
              ∑ a ∈ Finset.univ.erase (0 : ZMod p),
                ‖zmodDFT (indReal C) a‖ * ‖zmodDFT (indReal D) a‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = ((p : ℝ) * (A.card : ℝ) * (B.card : ℝ)) *
            (∑ a ∈ Finset.univ.erase (0 : ZMod p),
              ‖zmodDFT (indReal C) a‖ * ‖zmodDFT (indReal D) a‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ ((p : ℝ) * (A.card : ℝ) * (B.card : ℝ)) *
            (((p : ℝ) * (C.card : ℝ)) * ((p : ℝ) * (D.card : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hcs.trans (mul_le_mul hC_le hD_le
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      _ = (p : ℝ) ^ 3 * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) := by ring
  have hdiv :
      |∑ u : ZMod p, w u * indReal D u -
          (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) / (p : ℝ)| ^ 2 ≤
        (p : ℝ) * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) := by
    have heq :
        |∑ u : ZMod p, w u * indReal D u -
            (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) / (p : ℝ)| =
          |(p : ℝ) * ∑ u : ZMod p, w u * indReal D u -
            (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ)| / (p : ℝ) := by
      have hp_abs : |(p : ℝ)| = (p : ℝ) := abs_of_pos hp_pos
      rw [← hp_abs, ← abs_div, hp_abs]
      congr 1
      field_simp [ne_of_gt hp_pos]
    rw [heq, div_pow, hnorm_diff, div_le_iff₀ (sq_pos_of_pos hp_pos)]
    calc
      ‖∑ a ∈ Finset.univ.erase (0 : ZMod p), zmodDFT w a * star (zmodDFT (indReal D) a)‖ ^ 2
          ≤ (p : ℝ) ^ 3 * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) := hbound_sq
      _ = (p : ℝ) * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) * (p : ℝ) ^ 2 := by
            ring
  exact Real.le_sqrt_of_sq_le hdiv

/-- **Sharp `A * B + C` Bilinear Expansion Bound over `ZMod p`:**
`p * |A| * |B| * |C| ≤ (|A| * |B| * |C| + p²) * |A * B + C|`. -/
theorem zmod_mul_add_card_bound {p : ℕ} [Fact p.Prime] (A B C : Finset (ZMod p)) :
    (p : ℝ) * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ≤
      ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) + (p : ℝ) ^ 2) * ((A * B + C).card : ℝ) := by
  let w : ZMod p → ℝ := zmodMulAddConv (indReal A) (indReal B) (indReal C)
  have hsupp : ∀ u : ZMod p, u ∉ A * B + C → w u = 0 := by
    intro u hu
    unfold w zmodMulAddConv indReal
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · by_cases hz : u - x * y ∈ C
        · exfalso
          apply hu
          rw [Finset.mem_add]
          exact ⟨x * y, Finset.mul_mem_mul hx hy, u - x * y, hz, add_sub_cancel _ _⟩
        · simp [hx, hy, hz]
      · simp [hx, hy]
    · simp [hx]
  have hsum_w : ∑ u ∈ A * B + C, w u = (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
    have hsub : ∑ u ∈ A * B + C, w u = ∑ u : ZMod p, w u :=
      Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => hsupp u hu)
    rw [hsub, sum_zmodMulAddConv, sum_indReal, sum_indReal, sum_indReal]
  have hcs :
      ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2 ≤
        ((A * B + C).card : ℝ) * ∑ u : ZMod p, (w u) ^ 2 := by
    have h1 : (∑ u ∈ A * B + C, w u) ^ 2 ≤
        ((A * B + C).card : ℝ) * ∑ u ∈ A * B + C, (w u) ^ 2 := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_mul_sq_le_sq_mul_sq (s := A * B + C) (f := fun _ => (1 : ℝ)) (g := w))
    have h2 : ∑ u ∈ A * B + C, (w u) ^ 2 = ∑ u : ZMod p, (w u) ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      rw [hsupp u hu]
      ring
    rwa [hsum_w, h2] at h1
  have hbil := zmod_bilinear_l2_collision_bound (indReal A) (indReal B) (indReal C)
  rw [sum_indReal, sum_indReal, sum_indReal, sum_indReal_sq, sum_indReal_sq, sum_indReal_sq] at hbil
  have hbil' :
      (p : ℝ) * ∑ u : ZMod p, (w u) ^ 2 ≤
        ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2 +
          (p : ℝ) ^ 2 * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (p : ℝ) * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ^ 2 := by
      positivity
    change (p : ℝ) * ∑ u : ZMod p, (w u) ^ 2 -
        ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2 ≤
      (p : ℝ) * (A.card : ℝ) * (B.card : ℝ) * ((p : ℝ) * (C.card : ℝ) - (C.card : ℝ) ^ 2) at hbil
    linarith
  by_cases hzero : (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) = 0
  · rw [show (p : ℝ) * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) =
      (p : ℝ) * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) by ring, hzero, mul_zero]
    positivity
  · have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) :=
      lt_of_le_of_ne (by positivity) (Ne.symm hzero)
    have hmul :
        (p : ℝ) * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2 ≤
          ((A * B + C).card : ℝ) *
            (((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2 +
              (p : ℝ) ^ 2 * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) := by
      calc
        (p : ℝ) * ((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2
            ≤ (p : ℝ) * (((A * B + C).card : ℝ) * ∑ u : ZMod p, (w u) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((A * B + C).card : ℝ) * ((p : ℝ) * ∑ u : ZMod p, (w u) ^ 2) := by ring
        _ ≤ ((A * B + C).card : ℝ) *
              (((A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) ^ 2 +
                (p : ℝ) ^ 2 * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hbil' (by positivity)
    nlinarith

/-- Whenever `p² ≤ |A| · |B| · |C|`, the set `A * B + C` covers at least `p / 2` elements of
`ZMod p`. -/
theorem zmod_mul_add_card_ge_half_prime {p : ℕ} [Fact p.Prime]
    (A B C : Finset (ZMod p)) (h : p ^ 2 ≤ A.card * B.card * C.card) :
    (p : ℝ) / 2 ≤ ((A * B + C).card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hR : (p : ℝ) ^ 2 ≤ (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) := by exact_mod_cast h
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) :=
    lt_of_lt_of_le (sq_pos_of_pos hp_pos) hR
  have hbound := zmod_mul_add_card_bound A B C
  nlinarith

/-- **Four-Set Full Prime-Field Coverage (`A * B + C + D = 𝔽_p`):**
Whenever `p³ < |A| · |B| · |C| · |D|`, every element `t ∈ ZMod p` is representable as
`a * b + c + d` with `a ∈ A, b ∈ B, c ∈ C, d ∈ D`. -/
theorem zmod_mul_add_add_eq_univ {p : ℕ} [Fact p.Prime]
    (A B C D : Finset (ZMod p)) (h : p ^ 3 < A.card * B.card * C.card * D.card) :
    A * B + C + D = Finset.univ := by
  ext t
  simp only [Finset.mem_univ, iff_true]
  let Dt : Finset (ZMod p) := D.image (fun d => t - d)
  have hDt_card : Dt.card = D.card := by
    apply Finset.card_image_of_injective
    intro d₁ d₂ hd
    exact sub_right_injective hd
  have hinc := zmod_bilinear_four_set_incidence A B C Dt
  rw [hDt_card] at hinc
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hR : (p : ℝ) ^ 3 < (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) := by
    exact_mod_cast h
  have hprod_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) :=
    lt_trans (pow_pos hp_pos 3) hR
  have hsqrt_lt :
      Real.sqrt ((p : ℝ) * (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ)) <
        (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) * (D.card : ℝ) / (p : ℝ) := by
    rw [Real.sqrt_lt' (div_pos hprod_pos hp_pos), div_pow]
    rw [lt_div_iff₀ (sq_pos_of_pos hp_pos)]
    have hmul := mul_lt_mul_of_pos_right hR hprod_pos
    nlinarith
  have hsum_pos :
      0 < ∑ u : ZMod p,
        zmodMulAddConv (indReal A) (indReal B) (indReal C) u * indReal Dt u := by
    have hlo := (abs_le.mp hinc).1
    linarith
  have hex_u : ∃ u : ZMod p,
      0 < zmodMulAddConv (indReal A) (indReal B) (indReal C) u * indReal Dt u := by
    by_contra hnot
    push Not at hnot
    have hle : ∑ u : ZMod p,
        zmodMulAddConv (indReal A) (indReal B) (indReal C) u * indReal Dt u ≤ 0 :=
      Finset.sum_nonpos fun u _ => hnot u
    linarith
  rcases hex_u with ⟨u, hu⟩
  have hu_Dt : u ∈ Dt := by
    by_contra hnot
    simp [indReal, hnot] at hu
  have hw_pos : 0 < zmodMulAddConv (indReal A) (indReal B) (indReal C) u := by
    simp only [indReal, hu_Dt, ↓reduceIte, mul_one] at hu
    exact hu
  have hex_xy : ∃ x : ZMod p, ∃ y : ZMod p,
      0 < indReal A x * indReal B y * indReal C (u - x * y) := by
    by_contra hnot
    push Not at hnot
    have hle : zmodMulAddConv (indReal A) (indReal B) (indReal C) u ≤ 0 :=
      Finset.sum_nonpos fun x _ => Finset.sum_nonpos fun y _ => hnot x y
    linarith
  rcases hex_xy with ⟨a, b, habc⟩
  have ha : a ∈ A := by by_contra hnot; simp [indReal, hnot] at habc
  have hb : b ∈ B := by by_contra hnot; simp [indReal, hnot] at habc
  have hc : u - a * b ∈ C := by by_contra hnot; simp [indReal, hnot] at habc
  rcases Finset.mem_image.mp hu_Dt with ⟨d, hd, hdu⟩
  rw [Finset.mem_add]
  refine ⟨u, ?_, d, hd, by rw [← hdu]; ring⟩
  rw [Finset.mem_add]
  exact ⟨a * b, Finset.mul_mem_mul ha hb, u - a * b, hc, add_sub_cancel _ _⟩

/-- **Garaev (`2007`) Large-Set Prime-Field Sum-Product Theorem:**
For every prime `p` and every nonempty subset `A ⊆ ZMod p` with `0 ∉ A`:
`min (p * |A| / 2) (|A|⁴ / (4 * p)) ≤ |A + A| * |A * A|`. -/
theorem garaev_sum_product_bound {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hA : A.Nonempty) (h0 : (0 : ZMod p) ∉ A) :
    min ((p : ℝ) * (A.card : ℝ) / 2) ((A.card : ℝ) ^ 4 / (4 * (p : ℝ))) ≤
      ((A + A).card : ℝ) * ((A * A).card : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let P : Finset (ZMod p) := A * A
  let S : Finset (ZMod p) := A + A
  let Ainv : Finset (ZMod p) := A.image Inv.inv
  have hAinv_card : Ainv.card = A.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact inv_injective hxy
  -- Incidence count `I = ∑_{u} zmodMulAddConv 1_P 1_{Ainv} 1_A u * 1_S u`
  let I : ℝ := ∑ u : ZMod p, zmodMulAddConv (indReal P) (indReal Ainv) (indReal A) u * indReal S u
  -- Lower bound: `|A|³ ≤ I` via the injection `(a, b, c) ↦ (a * b, b⁻¹, c, a + c)`
  have hI_lower : (A.card : ℝ) ^ 3 ≤ I := by
    have hterm_nonneg : ∀ (u x y : ZMod p),
        0 ≤ indReal P x * indReal Ainv y * indReal A (u - x * y) * indReal S u := by
      intro u x y; unfold indReal; split_ifs <;> norm_num
    have hI_eq : I =
        ∑ q : (ZMod p × ZMod p) × (ZMod p × ZMod p),
          if q.1.1 ∈ P ∧ q.1.2 ∈ Ainv ∧ q.2.1 ∈ A ∧ q.2.2 ∈ S ∧ q.1.1 * q.1.2 + q.2.1 = q.2.2
          then (1 : ℝ) else 0 := by
      unfold I zmodMulAddConv
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      -- Swap to match `u, x, y, c`
      calc
        ∑ u : ZMod p, (∑ x : ZMod p, ∑ y : ZMod p,
            indReal P x * indReal Ainv y * indReal A (u - x * y)) * indReal S u
            = ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p,
                indReal P x * indReal Ainv y * indReal A (u - x * y) * indReal S u := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ x : ZMod p, ∑ y : ZMod p, ∑ c : ZMod p, ∑ u : ZMod p,
              if x ∈ P ∧ y ∈ Ainv ∧ c ∈ A ∧ u ∈ S ∧ x * y + c = u then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_eq_single (u - x * y)]
              · unfold indReal
                have hadd : x * y + (u - x * y) = u := add_sub_cancel _ _
                by_cases hx : x ∈ P <;> by_cases hy : y ∈ Ainv <;>
                  by_cases hc : u - x * y ∈ A <;> by_cases hu : u ∈ S <;>
                  simp [hx, hy, hc, hu, hadd]
              · intro c _ hcne
                have hne : x * y + c ≠ u := fun h => hcne (by rw [← h]; ring)
                simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
    let T : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
      Finset.univ.filter fun q =>
        q.1.1 ∈ P ∧ q.1.2 ∈ Ainv ∧ q.2.1 ∈ A ∧ q.2.2 ∈ S ∧ q.1.1 * q.1.2 + q.2.1 = q.2.2
    have hI_card : I = (T.card : ℝ) := by
      rw [hI_eq, ← Finset.sum_filter]
      simp [T]
    rw [hI_card]
    have hcard_le : A.card ^ 3 ≤ T.card := by
      have hprod_card : ((A ×ˢ A) ×ˢ A).card = A.card ^ 3 := by
        rw [Finset.card_product, Finset.card_product]
        ring
      rw [← hprod_card]
      refine Finset.card_le_card_of_injOn
        (fun t : (ZMod p × ZMod p) × ZMod p => ((t.1.1 * t.1.2, t.1.2⁻¹), (t.2, t.1.1 + t.2)))
        ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_product] at ht
        rcases ht with ⟨⟨ha, hb⟩, hc⟩
        have hb0 : t.1.2 ≠ 0 := fun h => h0 (h ▸ hb)
        simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Finset.mul_mem_mul ha hb, Finset.mem_image_of_mem _ hb, hc,
          Finset.add_mem_add ha hc, ?_⟩
        rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one]
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_product] at ht₁ ht₂
        have hb1 : t₁.1.2 ≠ 0 := fun h => h0 (h ▸ ht₁.1.2)
        have hinv : t₁.1.2⁻¹ = t₂.1.2⁻¹ := congr_arg (fun q => q.1.2) heq
        have hb_eq : t₁.1.2 = t₂.1.2 := inv_injective hinv
        have hc_eq : t₁.2 = t₂.2 := congr_arg (fun q => q.2.1) heq
        have hmul_eq : t₁.1.1 * t₁.1.2 = t₂.1.1 * t₂.1.2 := congr_arg (fun q => q.1.1) heq
        rw [hb_eq] at hmul_eq
        have hb2 : t₂.1.2 ≠ 0 := fun h => h0 (h ▸ ht₂.1.2)
        have ha_eq : t₁.1.1 = t₂.1.1 := mul_right_cancel₀ hb2 hmul_eq
        exact Prod.ext (Prod.ext ha_eq hb_eq) hc_eq
    exact_mod_cast hcard_le
  -- Upper bound from `zmod_bilinear_four_set_incidence`
  have hinc := zmod_bilinear_four_set_incidence P Ainv A S
  rw [hAinv_card] at hinc
  have hI_upper :
      I ≤ (P.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) * (S.card : ℝ) / (p : ℝ) +
        Real.sqrt ((p : ℝ) * (P.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) * (S.card : ℝ)) := by
    have hhi := (abs_le.mp hinc).2
    linarith
  have hcomb :
      (A.card : ℝ) ^ 3 ≤
        (P.card : ℝ) * (A.card : ℝ) ^ 2 * (S.card : ℝ) / (p : ℝ) +
          Real.sqrt ((p : ℝ) * (P.card : ℝ) * (A.card : ℝ) ^ 2 * (S.card : ℝ)) := by
    have h1 : (P.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) * (S.card : ℝ) =
        (P.card : ℝ) * (A.card : ℝ) ^ 2 * (S.card : ℝ) := by ring
    have h2 : (p : ℝ) * (P.card : ℝ) * (A.card : ℝ) * (A.card : ℝ) * (S.card : ℝ) =
        (p : ℝ) * (P.card : ℝ) * (A.card : ℝ) ^ 2 * (S.card : ℝ) := by ring
    rw [h1, h2] at hI_upper
    exact hI_lower.trans hI_upper
  by_cases hcase :
      (A.card : ℝ) ^ 3 / 2 ≤ (P.card : ℝ) * (A.card : ℝ) ^ 2 * (S.card : ℝ) / (p : ℝ)
  · apply le_trans (min_le_left _ _)
    rw [le_div_iff₀ hp_pos] at hcase
    have hA2 : (0 : ℝ) < (A.card : ℝ) ^ 2 := sq_pos_of_pos hApos
    nlinarith
  · push Not at hcase
    apply le_trans (min_le_right _ _)
    have hsqrt :
        (A.card : ℝ) ^ 3 / 2 ≤
          Real.sqrt ((p : ℝ) * (P.card : ℝ) * (A.card : ℝ) ^ 2 * (S.card : ℝ)) := by
      linarith
    have hsq :
        ((A.card : ℝ) ^ 3 / 2) ^ 2 ≤
          (p : ℝ) * (P.card : ℝ) * (A.card : ℝ) ^ 2 * (S.card : ℝ) := by
      have hle := pow_le_pow_left₀ (by positivity) hsqrt 2
      rwa [Real.sq_sqrt (by positivity)] at hle
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (p : ℝ))]
    have hA2 : (0 : ℝ) < (A.card : ℝ) ^ 2 := sq_pos_of_pos hApos
    nlinarith

end ZModFourier

/-! ## Section 3: Quotient-Slope Pivot Dichotomy, Glibichuk–Konyagin, & Full Sum-Product Theorem -/

section SumProductGrowth

/-- Quotient-slope set `Q(A) = {(a₁ - a₂) / (a₃ - a₄) | a₁, a₂, a₃, a₄ ∈ A, a₃ ≠ a₄}` over a
finite field `ZMod p`. -/
def quotientSlopeSet {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) : Finset (ZMod p) :=
  ((A - A) ×ˢ ((A - A).erase 0)).image (fun uv => uv.1 * uv.2⁻¹)

/-- Membership in `quotientSlopeSet A`. -/
theorem mem_quotientSlopeSet_iff {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} {ξ : ZMod p} :
    ξ ∈ quotientSlopeSet A ↔
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, a₃ ≠ a₄ ∧ ξ = (a₁ - a₂) * (a₃ - a₄)⁻¹ := by
  unfold quotientSlopeSet
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_erase, Finset.mem_sub, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, hv0, ⟨a₃, ha₃, a₄, ha₄, rfl⟩⟩, rfl⟩
    exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, sub_ne_zero.mp hv0, rfl⟩
  · rintro ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, rfl⟩
    exact ⟨a₁ - a₂, a₃ - a₄,
      ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, sub_ne_zero.mpr hne, ⟨a₃, ha₃, a₄, ha₄, rfl⟩⟩, rfl⟩

/-- If `2 ≤ #A`, then `0 ∈ quotientSlopeSet A`. -/
theorem zero_mem_quotientSlopeSet {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (hA : 2 ≤ A.card) :
    (0 : ZMod p) ∈ quotientSlopeSet A := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  rw [mem_quotientSlopeSet_iff]
  exact ⟨a, ha, a, ha, a, ha, b, hb, hab, by simp⟩

/-- Pivot injectivity: if `ξ ∉ quotientSlopeSet A`, then `(a, b) ↦ a + ξ * b` is injective on
`A × A`, so `#(A + dilate ξ A) = #A ^ 2`. -/
theorem card_add_dilate_eq_sq_of_not_mem_quotientSlopeSet {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} {ξ : ZMod p} (hξ : ξ ∉ quotientSlopeSet A) :
    (A + dilate ξ A).card = A.card ^ 2 := by
  have himg : A + dilate ξ A = (A ×ˢ A).image (fun ab => ab.1 + ξ * ab.2) := by
    ext z
    simp only [Finset.mem_add, mem_dilate, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, ha, ξ * b, ⟨b, hb, rfl⟩, rfl⟩
  rw [himg, Finset.card_image_of_injOn]
  · rw [Finset.card_product, sq]
  · intro ab₁ hab₁ ab₂ hab₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at hab₁ hab₂
    by_cases hb : ab₁.2 = ab₂.2
    · have ha : ab₁.1 = ab₂.1 := by
        dsimp only at heq
        rw [hb] at heq
        exact add_right_cancel heq
      exact Prod.ext ha hb
    · exfalso
      apply hξ
      rw [mem_quotientSlopeSet_iff]
      refine ⟨ab₁.1, hab₁.1, ab₂.1, hab₂.1, ab₂.2, hab₂.2, ab₁.2, hab₁.2, Ne.symm hb, ?_⟩
      have hsub : ab₁.1 - ab₂.1 = ξ * (ab₂.2 - ab₁.2) := by linear_combination heq
      have hne : ab₂.2 - ab₁.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      rw [hsub, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Prime-field `+ 1` stepping lemma: if `2 ≤ #A` and `quotientSlopeSet A ≠ Finset.univ`, then
there exists `ξ ∈ quotientSlopeSet A` such that `ξ + 1 ∉ quotientSlopeSet A`. -/
theorem exists_step_out_of_quotientSlopeSet {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : 2 ≤ A.card) (hne : quotientSlopeSet A ≠ Finset.univ) :
    ∃ ξ ∈ quotientSlopeSet A, ξ + 1 ∉ quotientSlopeSet A := by
  by_contra hnot
  push Not at hnot
  have hnat : ∀ k : ℕ, (k : ZMod p) ∈ quotientSlopeSet A := by
    intro k
    induction k with
    | zero =>
        simpa using zero_mem_quotientSlopeSet hA
    | succ k ih =>
        rw [Nat.cast_succ]
        exact hnot (k : ZMod p) ih
  apply hne
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hx : x = (x.val : ZMod p) := (ZMod.natCast_zmod_val x).symm
  rw [hx]
  exact hnat x.val

/-- Exact average dilate additive energy over nonzero slopes `ξ ∈ (ZMod p) \ {0}`:
`∑_{ξ ≠ 0} E[A, dilate ξ A] ≤ (p - 1) * |A|² + |A|² * (|A| - 1)²`. -/
theorem sum_addEnergy_nonzero_dilates_le {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), Finset.addEnergy A (dilate ξ A) ≤
      (p - 1) * A.card ^ 2 + A.card ^ 2 * (A.card - 1) ^ 2 := by
  have hle_quad : ∀ ξ ∈ Finset.univ.erase (0 : ZMod p),
      Finset.addEnergy A (dilate ξ A) ≤
        (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + ξ * q.2.1 = q.1.2 + ξ * q.2.2)).card := by
    intro ξ hξmem
    have hξ : ξ ≠ 0 := (Finset.mem_erase.mp hξmem).1
    unfold Finset.addEnergy
    refine Finset.card_le_card_of_injOn
      (fun q => ((q.1.1, q.1.2), (ξ⁻¹ * q.2.1, ξ⁻¹ * q.2.2))) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_dilate] at hq ⊢
      rcases hq with ⟨⟨⟨ha₁, ha₂⟩, ⟨⟨b₁, hb₁, hxb₁⟩, ⟨b₂, hb₂, hxb₂⟩⟩⟩, heq⟩
      have hb₁' : ξ⁻¹ * q.2.1 = b₁ := by
        rw [← hxb₁, ← mul_assoc, inv_mul_cancel₀ hξ, one_mul]
      have hb₂' : ξ⁻¹ * q.2.2 = b₂ := by
        rw [← hxb₂, ← mul_assoc, inv_mul_cancel₀ hξ, one_mul]
      rw [hb₁', hb₂']
      exact ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, by rw [hxb₁, hxb₂]; exact heq⟩
    · intro q₁ _ q₂ _ heq
      have h11 : q₁.1.1 = q₂.1.1 := congr_arg (fun q => q.1.1) heq
      have h12 : q₁.1.2 = q₂.1.2 := congr_arg (fun q => q.1.2) heq
      have h21 : q₁.2.1 = q₂.2.1 :=
        mul_left_cancel₀ (inv_ne_zero hξ) (congr_arg (fun q => q.2.1) heq)
      have h22 : q₁.2.2 = q₂.2.2 :=
        mul_left_cancel₀ (inv_ne_zero hξ) (congr_arg (fun q => q.2.2) heq)
      exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  have hcard_erase : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  calc
    ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), Finset.addEnergy A (dilate ξ A)
        ≤ ∑ ξ ∈ Finset.univ.erase (0 : ZMod p),
            (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
              (fun q => q.1.1 + ξ * q.2.1 = q.1.2 + ξ * q.2.2)).card :=
          Finset.sum_le_sum hle_quad
    _ = ∑ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A),
          ((Finset.univ.erase (0 : ZMod p)).filter
            (fun ξ : ZMod p => q.1.1 + ξ * q.2.1 = q.1.2 + ξ * q.2.2)).card := by
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
    _ ≤ ∑ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A),
          ((if q.1.1 = q.1.2 ∧ q.2.1 = q.2.2 then p - 1 else 0) +
           (if q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 then 1 else 0)) := by
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hdiag : q.2.1 = q.2.2
          · by_cases ha : q.1.1 = q.1.2
            · simp only [ha, hdiag, and_self, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
              calc
                ((Finset.univ.erase (0 : ZMod p)).filter _).card
                    ≤ (Finset.univ.erase (0 : ZMod p)).card := Finset.card_filter_le _ _
                _ = p - 1 := hcard_erase
            · simp only [ha, hdiag, false_and, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
                add_zero]
              have hempty : (Finset.univ.erase (0 : ZMod p)).filter
                  (fun ξ : ZMod p => q.1.1 + ξ * q.2.2 = q.1.2 + ξ * q.2.2) = ∅ := by
                ext ξ
                simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro _ h
                exact ha (add_right_cancel h)
              rw [hempty, Finset.card_empty]
          · by_cases ha : q.1.1 = q.1.2
            · simp only [ha, hdiag, and_false, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
                add_zero]
              have hempty : (Finset.univ.erase (0 : ZMod p)).filter
                  (fun ξ : ZMod p => q.1.2 + ξ * q.2.1 = q.1.2 + ξ * q.2.2) = ∅ := by
                ext ξ
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
                  Finset.notMem_empty, iff_false, not_and]
                intro hξ0 h
                have hmul : ξ * (q.2.1 - q.2.2) = 0 := by linear_combination h
                exact hdiag (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hξ0))
              rw [hempty, Finset.card_empty]
            · simp only [ha, hdiag, and_self, ne_eq, not_false_eq_true, false_and, ↓reduceIte,
                zero_add]
              have hsub_ne : q.2.1 - q.2.2 ≠ 0 := sub_ne_zero.mpr hdiag
              refine Finset.card_le_one.mpr ?_
              intro ξ₁ hξ₁ ξ₂ hξ₂
              simp only [Finset.mem_filter] at hξ₁ hξ₂
              have hdiff : (ξ₁ - ξ₂) * (q.2.1 - q.2.2) = 0 := by linear_combination hξ₁.2 - hξ₂.2
              exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsub_ne)
    _ = (∑ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), if q.1.1 = q.1.2 ∧ q.2.1 = q.2.2 then p - 1 else 0) +
          (∑ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), if q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 then 1 else 0) :=
          Finset.sum_add_distrib
    _ = (p - 1) * A.card ^ 2 + A.card ^ 2 * (A.card - 1) ^ 2 := by
          have h1 :
              (∑ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), if q.1.1 = q.1.2 ∧ q.2.1 = q.2.2 then p - 1 else 0) =
                (p - 1) * A.card ^ 2 := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            congr 1
            have hbij :
                (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 = q.1.2 ∧ q.2.1 = q.2.2)).card =
                  (A ×ˢ A).card := by
              refine Finset.card_bij (fun q _ => (q.1.1, q.2.1)) ?_ ?_ ?_
              · intro q hq
                simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
                exact ⟨hq.1.1.1, hq.1.2.1⟩
              · intro q₁ hq₁ q₂ hq₂ heq
                simp only [Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
                have h11 : q₁.1.1 = q₂.1.1 := (Prod.mk.inj heq).1
                have h21 : q₁.2.1 = q₂.2.1 := (Prod.mk.inj heq).2
                exact Prod.ext (Prod.ext h11 (by rw [← hq₁.2.1, ← hq₂.2.1, h11]))
                  (Prod.ext h21 (by rw [← hq₁.2.2, ← hq₂.2.2, h21]))
              · intro ab hab
                simp only [Finset.mem_product] at hab
                exact ⟨((ab.1, ab.1), (ab.2, ab.2)), by simp [hab.1, hab.2], rfl⟩
            rw [hbij, Finset.card_product, sq]
          have h2 :
              (∑ q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), if q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 then 1 else 0) =
                A.card ^ 2 * (A.card - 1) ^ 2 := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            have hprod :
                ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2) =
                  ((A ×ˢ A).filter (fun ab => ab.1 ≠ ab.2)) ×ˢ
                    ((A ×ˢ A).filter (fun ab => ab.1 ≠ ab.2)) := by
              ext q
              simp [and_assoc, and_left_comm]
            rw [hprod, Finset.card_product]
            have hoff : ((A ×ˢ A).filter (fun ab => ab.1 ≠ ab.2)).card =
                A.card * (A.card - 1) := by
              have hdiag_card : ((A ×ˢ A).filter (fun ab => ab.1 = ab.2)).card = A.card := by
                refine Finset.card_bij (fun ab _ => ab.1) ?_ ?_ ?_
                · intro ab hab; simp only [Finset.mem_filter, Finset.mem_product] at hab; exact hab.1.1
                · intro ab₁ hab₁ ab₂ hab₂ heq
                  simp only [Finset.mem_filter, Finset.mem_product] at hab₁ hab₂
                  exact Prod.ext heq (by rw [← hab₁.2, ← hab₂.2, heq])
                · intro a ha; exact ⟨(a, a), by simp [ha], rfl⟩
              have hsplit :
                  ((A ×ˢ A).filter (fun ab => ab.1 = ab.2)).card +
                    ((A ×ˢ A).filter (fun ab => ¬ab.1 = ab.2)).card = (A ×ˢ A).card :=
                Finset.card_filter_add_card_filter_not (s := A ×ˢ A)
                  (p := fun ab : ZMod p × ZMod p => ab.1 = ab.2)
              rw [hdiag_card, Finset.card_product] at hsplit
              have hne : ((A ×ˢ A).filter (fun ab => ¬ab.1 = ab.2)).card =
                  ((A ×ˢ A).filter (fun ab => ab.1 ≠ ab.2)).card := rfl
              rw [hne] at hsplit
              cases hAcard : A.card with
              | zero => rw [hAcard] at hsplit; omega
              | succ k =>
                  rw [hAcard] at hsplit
                  have hmul : (k + 1) * (k + 1) = (k + 1) + (k + 1) * k := by ring
                  rw [Nat.add_sub_cancel]
                  omega
            rw [hoff]
            ring
          rw [h1, h2]

/-- Existence of a nonzero expanding dilate `ξ ∈ (ZMod p) \ {0}`: for every nonempty `A ⊆ ZMod p`,
there exists `ξ ≠ 0` such that
`(1 / 2) * min (|A|²) p ≤ |A + dilate ξ A|`, and strictly `p / 2 < |A + dilate ξ A|` whenever
`p < |A|²`. -/
theorem exists_expanding_dilate {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∃ ξ : ZMod p, ξ ≠ 0 ∧
      (1 / 2 : ℝ) * min ((A.card : ℝ) ^ 2) (p : ℝ) ≤ ((A + dilate ξ A).card : ℝ) ∧
      (p < A.card ^ 2 → (p : ℝ) / 2 < ((A + dilate ξ A).card : ℝ)) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp1_pos : 0 < p - 1 := by omega
  have hcard_erase : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have herase_ne : (Finset.univ.erase (0 : ZMod p)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hcard_erase
    omega
  have havg := sum_addEnergy_nonzero_dilates_le A
  have hex : ∃ ξ ∈ Finset.univ.erase (0 : ZMod p),
      (p - 1) * Finset.addEnergy A (dilate ξ A) ≤
        (p - 1) * A.card ^ 2 + A.card ^ 2 * (A.card - 1) ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hsum_gt :
        (p - 1) * ((p - 1) * A.card ^ 2 + A.card ^ 2 * (A.card - 1) ^ 2) <
          ∑ ξ ∈ Finset.univ.erase (0 : ZMod p), (p - 1) * Finset.addEnergy A (dilate ξ A) := by
      have hconst :
          (p - 1) * ((p - 1) * A.card ^ 2 + A.card ^ 2 * (A.card - 1) ^ 2) =
            ∑ _ξ ∈ Finset.univ.erase (0 : ZMod p),
              ((p - 1) * A.card ^ 2 + A.card ^ 2 * (A.card - 1) ^ 2) := by
        rw [Finset.sum_const, hcard_erase, smul_eq_mul]
      rw [hconst]
      exact Finset.sum_lt_sum_of_nonempty herase_ne hnot
    rw [← Finset.mul_sum] at hsum_gt
    have hle := Nat.mul_le_mul_left (p - 1) havg
    omega
  rcases hex with ⟨ξ, hξmem, hξE⟩
  have hξ0 : ξ ≠ 0 := (Finset.mem_erase.mp hξmem).1
  have hcs := addEnergy_mul_card_add_ge A (dilate ξ A)
  rw [card_dilate_of_ne_zero hξ0] at hcs
  have hkey_nat :
      (p - 1) * A.card ^ 4 ≤
        (A + dilate ξ A).card * ((p - 1) * A.card ^ 2 + A.card ^ 2 * (A.card - 1) ^ 2) := by
    calc
      (p - 1) * A.card ^ 4 = (p - 1) * (A.card ^ 2 * A.card ^ 2) := by ring
      _ ≤ (p - 1) * ((A + dilate ξ A).card * Finset.addEnergy A (dilate ξ A)) :=
            Nat.mul_le_mul_left _ hcs
      _ = (A + dilate ξ A).card * ((p - 1) * Finset.addEnergy A (dilate ξ A)) := by ring
      _ ≤ (A + dilate ξ A).card *
            ((p - 1) * A.card ^ 2 + A.card ^ 2 * (A.card - 1) ^ 2) :=
            Nat.mul_le_mul_left _ hξE
  have hApos_nat : 0 < A.card := hA.card_pos
  have hkey_cancel :
      (p - 1) * A.card ^ 2 ≤ (A + dilate ξ A).card * ((p - 1) + (A.card - 1) ^ 2) := by
    have hfac :
        A.card ^ 2 * ((p - 1) * A.card ^ 2) ≤
          A.card ^ 2 * ((A + dilate ξ A).card * ((p - 1) + (A.card - 1) ^ 2)) := by
      have h1 : A.card ^ 2 * ((p - 1) * A.card ^ 2) = (p - 1) * A.card ^ 4 := by ring
      have h2 : A.card ^ 2 * ((A + dilate ξ A).card * ((p - 1) + (A.card - 1) ^ 2)) =
          (A + dilate ξ A).card * ((p - 1) * A.card ^ 2 + A.card ^ 2 * (A.card - 1) ^ 2) := by
        ring
      rw [h1, h2]
      exact hkey_nat
    exact Nat.le_of_mul_le_mul_left hfac (Nat.pow_pos hApos_nat)
  have hstrict : p < A.card ^ 2 → (p : ℝ) / 2 < ((A + dilate ξ A).card : ℝ) := by
    intro hlt
    have hA2 : 2 ≤ A.card := by
      by_contra hlt2
      have h1 : A.card = 1 := by omega
      rw [h1] at hlt
      omega
    have hgap : p * ((p - 1) + (A.card - 1) ^ 2) < 2 * ((p - 1) * A.card ^ 2) := by
      have hgap_z : (p : ℤ) * ((p - 1 : ℤ) + (A.card - 1 : ℤ) ^ 2) <
          2 * ((p - 1 : ℤ) * (A.card : ℤ) ^ 2) := by
        have hp_z : (2 : ℤ) ≤ p := by exact_mod_cast hp2
        have hlt_z : (p : ℤ) < (A.card : ℤ) ^ 2 := by exact_mod_cast hlt
        have hA2_z : (2 : ℤ) ≤ A.card := by exact_mod_cast hA2
        nlinarith
      have hcast1 : ((p * ((p - 1) + (A.card - 1) ^ 2) : ℕ) : ℤ) =
          (p : ℤ) * ((p - 1 : ℤ) + (A.card - 1 : ℤ) ^ 2) := by
        have h1 : 1 ≤ p := by omega
        have h2 : 1 ≤ A.card := by omega
        push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
        ring
      have hcast2 : ((2 * ((p - 1) * A.card ^ 2) : ℕ) : ℤ) =
          2 * ((p - 1 : ℤ) * (A.card : ℤ) ^ 2) := by
        have h1 : 1 ≤ p := by omega
        push_cast [Nat.cast_sub h1]
        ring
      exact_mod_cast (by linarith [hgap_z, hcast1, hcast2] :
        ((p * ((p - 1) + (A.card - 1) ^ 2) : ℕ) : ℤ) < ((2 * ((p - 1) * A.card ^ 2) : ℕ) : ℤ))
    have hmul_lt : p * ((p - 1) + (A.card - 1) ^ 2) <
        2 * (A + dilate ξ A).card * ((p - 1) + (A.card - 1) ^ 2) := by
      have h2 : 2 * ((p - 1) * A.card ^ 2) ≤
          2 * ((A + dilate ξ A).card * ((p - 1) + (A.card - 1) ^ 2)) :=
        Nat.mul_le_mul_left 2 hkey_cancel
      calc
        p * ((p - 1) + (A.card - 1) ^ 2) < 2 * ((p - 1) * A.card ^ 2) := hgap
        _ ≤ 2 * ((A + dilate ξ A).card * ((p - 1) + (A.card - 1) ^ 2)) := h2
        _ = 2 * (A + dilate ξ A).card * ((p - 1) + (A.card - 1) ^ 2) := by ring
    have hnat_lt : p < 2 * (A + dilate ξ A).card :=
      Nat.lt_of_mul_lt_mul_right hmul_lt
    have hreal_lt : (p : ℝ) < 2 * ((A + dilate ξ A).card : ℝ) := by exact_mod_cast hnat_lt
    linarith
  refine ⟨ξ, hξ0, ?_, hstrict⟩
  by_cases hbig : p < A.card ^ 2
  · calc
      (1 / 2 : ℝ) * min ((A.card : ℝ) ^ 2) (p : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) := by
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = (p : ℝ) / 2 := by ring
      _ ≤ ((A + dilate ξ A).card : ℝ) := le_of_lt (hstrict hbig)
  · push Not at hbig
    have hne_sq : A.card ^ 2 ≠ p := by
      intro heq
      have hdiv : A.card ∣ p := ⟨A.card, by rw [← sq]; exact heq.symm⟩
      rcases hp_prime.eq_one_or_self_of_dvd A.card hdiv with h1 | hp_eq
      · rw [h1, one_pow] at heq; omega
      · rw [hp_eq] at heq
        have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left (by omega : 1 < p) hp_prime.pos
        rw [sq] at heq; omega
    have hlt_p : A.card ^ 2 ≤ p - 1 := by omega
    have hsub_le : (A.card - 1) ^ 2 ≤ p - 1 := by
      calc
        (A.card - 1) ^ 2 ≤ A.card ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
        _ ≤ p - 1 := hlt_p
    have h2 : (p - 1) * A.card ^ 2 ≤ (A + dilate ξ A).card * (2 * (p - 1)) := by
      calc
        (p - 1) * A.card ^ 2 ≤ (A + dilate ξ A).card * ((p - 1) + (A.card - 1) ^ 2) := hkey_cancel
        _ ≤ (A + dilate ξ A).card * (2 * (p - 1)) := Nat.mul_le_mul_left _ (by omega)
    have hnat : A.card ^ 2 ≤ 2 * (A + dilate ξ A).card := by
      have hmul : (p - 1) * A.card ^ 2 ≤ (p - 1) * (2 * (A + dilate ξ A).card) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using h2
      exact Nat.le_of_mul_le_mul_left hmul hp1_pos
    have hreal : (A.card : ℝ) ^ 2 ≤ 2 * ((A + dilate ξ A).card : ℝ) := by exact_mod_cast hnat
    calc
      (1 / 2 : ℝ) * min ((A.card : ℝ) ^ 2) (p : ℝ) ≤ (1 / 2 : ℝ) * (A.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ ≤ ((A + dilate ξ A).card : ℝ) := by linarith

/-- Elementary pigeonhole sumset covering: if `S ⊆ ZMod p` satisfies `p < 2 * #S`, then
`S + S = Finset.univ`. -/
theorem add_self_eq_univ_of_two_mul_card_gt {p : ℕ} [NeZero p] (S : Finset (ZMod p))
    (hS : p < 2 * S.card) : S + S = Finset.univ := by
  ext t
  simp only [Finset.mem_univ, iff_true, Finset.mem_add]
  let T : Finset (ZMod p) := S.image (fun s => t - s)
  have hT_card : T.card = S.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    exact sub_right_injective hxy
  have hnot_disj : ¬Disjoint S T := by
    intro hdisj
    have hunion : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdisj
    have hle : (S ∪ T).card ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ (S ∪ T)
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨s₁, hs₁S, hs₁T⟩
  rcases Finset.mem_image.mp hs₁T with ⟨s₂, hs₂S, hts⟩
  exact ⟨s₁, hs₁S, s₂, hs₂S, by linear_combination -hts⟩

/-- Inclusion of a scaled dilate sum `(a₃ - a₄) · A + (a₁ - a₂) · A` into
`2 • (A * A) - 2 • (A * A)`. -/
private theorem scaled_dilate_subset_two_sub_two {p : ℕ} (A : Finset (ZMod p))
    {a₁ a₂ a₃ a₄ : ZMod p} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A) :
    dilate (a₃ - a₄) A + dilate (a₁ - a₂) A ⊆ 2 • (A * A) - 2 • (A * A) := by
  intro z hz
  rw [Finset.mem_add] at hz
  rcases hz with ⟨x, hx, y, hy, rfl⟩
  rw [mem_dilate] at hx hy
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  rw [Finset.mem_sub]
  refine ⟨a₃ * u + a₁ * v, ?_, a₄ * u + a₂ * v, ?_, by ring⟩
  · rw [two_nsmul, Finset.mem_add]
    exact ⟨a₃ * u, Finset.mul_mem_mul ha₃ hu, a₁ * v, Finset.mul_mem_mul ha₁ hv, rfl⟩
  · rw [two_nsmul, Finset.mem_add]
    exact ⟨a₄ * u, Finset.mul_mem_mul ha₄ hu, a₂ * v, Finset.mul_mem_mul ha₂ hv, rfl⟩

/-- Inclusion of a stepped scaled dilate sum `(a₃ - a₄) · A + (a₁ - a₂ + a₃ - a₄) · A` into
`3 • (A * A) - 3 • (A * A)`. -/
private theorem scaled_step_dilate_subset_three_sub_three {p : ℕ} (A : Finset (ZMod p))
    {a₁ a₂ a₃ a₄ : ZMod p} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A) (ha₄ : a₄ ∈ A) :
    dilate (a₃ - a₄) A + dilate (a₁ - a₂ + (a₃ - a₄)) A ⊆ 3 • (A * A) - 3 • (A * A) := by
  intro z hz
  rw [Finset.mem_add] at hz
  rcases hz with ⟨x, hx, y, hy, rfl⟩
  rw [mem_dilate] at hx hy
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  rw [Finset.mem_sub]
  refine ⟨(a₃ * u + a₁ * v) + a₃ * v, ?_, (a₄ * u + a₂ * v) + a₄ * v, ?_, by ring⟩
  · rw [show (3 : ℕ) • (A * A) = (A * A + A * A) + A * A by rw [succ_nsmul, two_nsmul]]
    exact Finset.add_mem_add
      (Finset.add_mem_add (Finset.mul_mem_mul ha₃ hu) (Finset.mul_mem_mul ha₁ hv))
      (Finset.mul_mem_mul ha₃ hv)
  · rw [show (3 : ℕ) • (A * A) = (A * A + A * A) + A * A by rw [succ_nsmul, two_nsmul]]
    exact Finset.add_mem_add
      (Finset.add_mem_add (Finset.mul_mem_mul ha₄ hu) (Finset.mul_mem_mul ha₂ hv))
      (Finset.mul_mem_mul ha₄ hv)

/-- **Glibichuk–Konyagin (`2006`) Full-Field Coverage Theorem:**
For every prime `p` and every subset `A ⊆ ZMod p` with `p < |A|²`:
1. `quotientSlopeSet A = Finset.univ`, and
2. `4 • (A * A) - 4 • (A * A) = Finset.univ`. -/
theorem glibichuk_konyagin_four_products_cover_univ {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (hA : p < A.card ^ 2) :
    quotientSlopeSet A = Finset.univ ∧ 4 • (A * A) - 4 • (A * A) = Finset.univ := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hA
    omega
  have hQ : quotientSlopeSet A = Finset.univ := by
    by_contra hne
    have hex : ∃ ξ : ZMod p, ξ ∉ quotientSlopeSet A := by
      by_contra hall
      push Not at hall
      apply hne
      ext x
      simp [hall x]
    rcases hex with ⟨ξ, hξ⟩
    have hcard := card_add_dilate_eq_sq_of_not_mem_quotientSlopeSet hξ
    have hle : (A + dilate ξ A).card ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ (A + dilate ξ A)
    omega
  refine ⟨hQ, ?_⟩
  rcases exists_expanding_dilate A hAne with ⟨ξ, _, _, hstrict⟩
  have hgt_real : (p : ℝ) / 2 < ((A + dilate ξ A).card : ℝ) := hstrict hA
  have hgt_nat : p < 2 * (A + dilate ξ A).card := by
    have : (p : ℝ) < 2 * ((A + dilate ξ A).card : ℝ) := by linarith
    exact_mod_cast this
  have hξQ : ξ ∈ quotientSlopeSet A := by rw [hQ]; exact Finset.mem_univ ξ
  rcases mem_quotientSlopeSet_iff.mp hξQ with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, h34, hξeq⟩
  have hu0 : a₃ - a₄ ≠ 0 := sub_ne_zero.mpr h34
  have hscaled_eq :
      dilate (a₃ - a₄) (A + dilate ξ A) = dilate (a₃ - a₄) A + dilate (a₁ - a₂) A := by
    rw [dilate_add]
    congr 1
    ext z
    simp only [mem_dilate]
    constructor
    · rintro ⟨w, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨b, hb, ?_⟩
      rw [hξeq]
      field_simp [hu0]
    · rintro ⟨b, hb, rfl⟩
      refine ⟨ξ * b, ⟨b, hb, rfl⟩, ?_⟩
      rw [hξeq]
      field_simp [hu0]
  have hsub := scaled_dilate_subset_two_sub_two A ha₁ ha₂ ha₃ ha₄
  have hcard_S : (A + dilate ξ A).card ≤ (2 • (A * A) - 2 • (A * A)).card := by
    calc
      (A + dilate ξ A).card = (dilate (a₃ - a₄) (A + dilate ξ A)).card :=
        (card_dilate_of_ne_zero hu0 _).symm
      _ = (dilate (a₃ - a₄) A + dilate (a₁ - a₂) A).card := by rw [hscaled_eq]
      _ ≤ (2 • (A * A) - 2 • (A * A)).card := Finset.card_le_card hsub
  have hcover := add_self_eq_univ_of_two_mul_card_gt (2 • (A * A) - 2 • (A * A)) (by omega)
  have hsum_sub :
      (2 • (A * A) - 2 • (A * A)) + (2 • (A * A) - 2 • (A * A)) =
        4 • (A * A) - 4 • (A * A) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_sub]
    constructor
    · rintro ⟨_, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, _, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, rfl⟩
      refine ⟨u₁ + u₂, ?_, v₁ + v₂, ?_, by ring⟩
      · rw [show (4 : ℕ) = 2 + 2 by norm_num, add_nsmul]
        exact Finset.add_mem_add hu₁ hu₂
      · rw [show (4 : ℕ) = 2 + 2 by norm_num, add_nsmul]
        exact Finset.add_mem_add hv₁ hv₂
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [show (4 : ℕ) = 2 + 2 by norm_num, add_nsmul] at hu hv
      rcases Finset.mem_add.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rcases Finset.mem_add.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      exact ⟨u₁ - v₁, ⟨u₁, hu₁, v₁, hv₁, rfl⟩, u₂ - v₂, ⟨u₂, hu₂, v₂, hv₂, rfl⟩, by ring⟩
  rw [← hsum_sub, hcover]

/-- **Glibichuk–Konyagin Full-Range `A * A + A * A` Expansion Theorem:**
For every prime `p` and every subset `A ⊆ ZMod p` with `2 ≤ |A|`,
`(1 / 4) * |A|⁵ * min(|A|², p) ≤ |A * A + A * A|⁶`.
In particular, `|A * A + A * A| ≥ (1/4)^{1/6} |A|^{7/6}` for `|A| ≤ √p` and
`|A * A + A * A| ≥ (1/4)^{1/6} p^{1/6} |A|^{5/6}` for `|A| ≥ √p`. -/
theorem glibichuk_konyagin_prod_add_prod_growth {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (hA : 2 ≤ A.card) :
    (1 / 4 : ℝ) * (A.card : ℝ) ^ 5 * min ((A.card : ℝ) ^ 2) (p : ℝ) ≤
      ((A * A + A * A).card : ℝ) ^ 6 := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  let P : Finset (ZMod p) := A * A
  have hP_ge_A : A.card ≤ P.card := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have hex0 : ∃ c ∈ A, c ≠ 0 := by
      by_cases ha0 : a = 0
      · exact ⟨b, hb, fun hb0 => hab (ha0.trans hb0.symm)⟩
      · exact ⟨a, ha, ha0⟩
    rcases hex0 with ⟨c, hc, hc0⟩
    calc
      A.card = (dilate c A).card := (card_dilate_of_ne_zero hc0 A).symm
      _ ≤ P.card := Finset.card_le_card fun z hz => by
        rcases mem_dilate.mp hz with ⟨x, hx, rfl⟩
        exact Finset.mul_mem_mul hc hx
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (by omega : 0 < P.card)
  have hP_ge_A_r : (A.card : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP_ge_A
  have hPP_ge_P : (P.card : ℝ) ≤ ((P + P).card : ℝ) := by
    rcases hPne with ⟨x₀, hx₀⟩
    have hle : P.card ≤ (P + P).card := by
      calc
        P.card = (P.image (x₀ + ·)).card :=
          (Finset.card_image_of_injective P (add_right_injective x₀)).symm
        _ ≤ (P + P).card := Finset.card_le_card fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact Finset.add_mem_add hx₀ hy
    exact_mod_cast hle
  by_cases hQ : quotientSlopeSet A = Finset.univ
  · rcases exists_expanding_dilate A hAne with ⟨ξ, _, hbig, _⟩
    have hξQ : ξ ∈ quotientSlopeSet A := by rw [hQ]; exact Finset.mem_univ ξ
    rcases mem_quotientSlopeSet_iff.mp hξQ with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, h34, hξeq⟩
    have hu0 : a₃ - a₄ ≠ 0 := sub_ne_zero.mpr h34
    have hscaled_eq :
        dilate (a₃ - a₄) (A + dilate ξ A) = dilate (a₃ - a₄) A + dilate (a₁ - a₂) A := by
      rw [dilate_add]
      congr 1
      ext z
      simp only [mem_dilate]
      constructor
      · rintro ⟨w, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨b, hb, ?_⟩
        rw [hξeq]
        field_simp [hu0]
      · rintro ⟨b, hb, rfl⟩
        refine ⟨ξ * b, ⟨b, hb, rfl⟩, ?_⟩
        rw [hξeq]
        field_simp [hu0]
    have hcard_le : (A + dilate ξ A).card ≤ (2 • P - 2 • P).card := by
      calc
        (A + dilate ξ A).card = (dilate (a₃ - a₄) (A + dilate ξ A)).card :=
          (card_dilate_of_ne_zero hu0 _).symm
        _ = (dilate (a₃ - a₄) A + dilate (a₁ - a₂) A).card := by rw [hscaled_eq]
        _ ≤ (2 • P - 2 • P).card :=
          Finset.card_le_card (scaled_dilate_subset_two_sub_two A ha₁ ha₂ ha₃ ha₄)
    have hpr := pluennecke_ruzsa_nsmul_sub_real hPne P 2 2
    have h4 :
        (1 / 2 : ℝ) * min ((A.card : ℝ) ^ 2) (p : ℝ) * (P.card : ℝ) ^ 3 ≤
          ((P + P).card : ℝ) ^ 4 := by
      have hle_r : ((A + dilate ξ A).card : ℝ) ≤ ((2 • P - 2 • P).card : ℝ) := by
        exact_mod_cast hcard_le
      have hcomb : (1 / 2 : ℝ) * min ((A.card : ℝ) ^ 2) (p : ℝ) ≤
          (((P + P).card : ℝ) / (P.card : ℝ)) ^ 4 * (P.card : ℝ) :=
        hbig.trans (hle_r.trans (by simpa using hpr))
      have hmul := mul_le_mul_of_nonneg_right hcomb (pow_nonneg (le_of_lt hPpos) 3)
      have hrhs : (((P + P).card : ℝ) / (P.card : ℝ)) ^ 4 * (P.card : ℝ) * (P.card : ℝ) ^ 3 =
          ((P + P).card : ℝ) ^ 4 := by
        field_simp [ne_of_gt hPpos]
      rwa [hrhs] at hmul
    have hP5 : (A.card : ℝ) ^ 5 ≤ (P.card : ℝ) ^ 5 :=
      pow_le_pow_left₀ (le_of_lt hApos) hP_ge_A_r 5
    have hP2_le : (P.card : ℝ) ^ 2 ≤ ((P + P).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hPpos) hPP_ge_P 2
    have hmin_nonneg : 0 ≤ min ((A.card : ℝ) ^ 2) (p : ℝ) := by positivity
    calc
      (1 / 4 : ℝ) * (A.card : ℝ) ^ 5 * min ((A.card : ℝ) ^ 2) (p : ℝ)
          ≤ (1 / 2 : ℝ) * (P.card : ℝ) ^ 5 * min ((A.card : ℝ) ^ 2) (p : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hmin_nonneg
            nlinarith [pow_nonneg (le_of_lt hApos) 5]
      _ = ((1 / 2 : ℝ) * min ((A.card : ℝ) ^ 2) (p : ℝ) * (P.card : ℝ) ^ 3) * (P.card : ℝ) ^ 2 := by
            ring
      _ ≤ ((P + P).card : ℝ) ^ 4 * ((P + P).card : ℝ) ^ 2 :=
            mul_le_mul h4 hP2_le (by positivity) (by positivity)
      _ = ((P + P).card : ℝ) ^ 6 := by ring
  · rcases exists_step_out_of_quotientSlopeSet hA hQ with ⟨ξ, hξQ, hξ1⟩
    rcases mem_quotientSlopeSet_iff.mp hξQ with ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, h34, hξeq⟩
    have hu0 : a₃ - a₄ ≠ 0 := sub_ne_zero.mpr h34
    have hsq := card_add_dilate_eq_sq_of_not_mem_quotientSlopeSet hξ1
    have hscaled_eq :
        dilate (a₃ - a₄) (A + dilate (ξ + 1) A) =
          dilate (a₃ - a₄) A + dilate (a₁ - a₂ + (a₃ - a₄)) A := by
      rw [dilate_add]
      congr 1
      ext z
      simp only [mem_dilate]
      constructor
      · rintro ⟨w, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨b, hb, ?_⟩
        rw [hξeq]
        field_simp [hu0]
      · rintro ⟨b, hb, rfl⟩
        refine ⟨(ξ + 1) * b, ⟨b, hb, rfl⟩, ?_⟩
        rw [hξeq]
        field_simp [hu0]
    have hcard_le : A.card ^ 2 ≤ (3 • P - 3 • P).card := by
      calc
        A.card ^ 2 = (A + dilate (ξ + 1) A).card := hsq.symm
        _ = (dilate (a₃ - a₄) (A + dilate (ξ + 1) A)).card :=
              (card_dilate_of_ne_zero hu0 _).symm
        _ = (dilate (a₃ - a₄) A + dilate (a₁ - a₂ + (a₃ - a₄)) A).card := by rw [hscaled_eq]
        _ ≤ (3 • P - 3 • P).card :=
              Finset.card_le_card (scaled_step_dilate_subset_three_sub_three A ha₁ ha₂ ha₃ ha₄)
    have hpr := pluennecke_ruzsa_nsmul_sub_real hPne P 3 3
    have h6 : (A.card : ℝ) ^ 2 * (P.card : ℝ) ^ 5 ≤ ((P + P).card : ℝ) ^ 6 := by
      have hle_r : (A.card : ℝ) ^ 2 ≤ ((3 • P - 3 • P).card : ℝ) := by exact_mod_cast hcard_le
      have hcomb : (A.card : ℝ) ^ 2 ≤ (((P + P).card : ℝ) / (P.card : ℝ)) ^ 6 * (P.card : ℝ) :=
        hle_r.trans (by simpa using hpr)
      have hmul := mul_le_mul_of_nonneg_right hcomb (pow_nonneg (le_of_lt hPpos) 5)
      have hrhs : (((P + P).card : ℝ) / (P.card : ℝ)) ^ 6 * (P.card : ℝ) * (P.card : ℝ) ^ 5 =
          ((P + P).card : ℝ) ^ 6 := by
        field_simp [ne_of_gt hPpos]
      rwa [hrhs] at hmul
    have hP5 : (A.card : ℝ) ^ 5 ≤ (P.card : ℝ) ^ 5 :=
      pow_le_pow_left₀ (le_of_lt hApos) hP_ge_A_r 5
    have hmin_le : min ((A.card : ℝ) ^ 2) (p : ℝ) ≤ (A.card : ℝ) ^ 2 := min_le_left _ _
    have hmin_nonneg : 0 ≤ min ((A.card : ℝ) ^ 2) (p : ℝ) := by positivity
    calc
      (1 / 4 : ℝ) * (A.card : ℝ) ^ 5 * min ((A.card : ℝ) ^ 2) (p : ℝ)
          ≤ (A.card : ℝ) ^ 5 * (A.card : ℝ) ^ 2 := by
            calc
              (1 / 4 : ℝ) * (A.card : ℝ) ^ 5 * min ((A.card : ℝ) ^ 2) (p : ℝ)
                  ≤ (1 / 4 : ℝ) * (A.card : ℝ) ^ 5 * (A.card : ℝ) ^ 2 :=
                    mul_le_mul_of_nonneg_left hmin_le (by positivity)
              _ ≤ (A.card : ℝ) ^ 5 * (A.card : ℝ) ^ 2 := by
                    nlinarith [pow_nonneg (le_of_lt hApos) 5, sq_nonneg (A.card : ℝ)]
      _ = (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 5 := by ring
      _ ≤ (A.card : ℝ) ^ 2 * (P.card : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_left hP5 (by positivity)
      _ ≤ ((P + P).card : ℝ) ^ 6 := h6

/-- **Full-Range Prime-Field Sum-Product Theorem over `ZMod p`:**
For every prime `p` and every subset `A ⊆ ZMod p` with `0 ∉ A` and `2 ≤ |A|`,
`min |A| (p / |A|) ≤ 2²⁰ * (|A + A| / |A|)¹² * (|A * A| / |A|)⁸`. -/
theorem biw06_prime_field_sum_product_theorem {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ A) (hA : 2 ≤ A.card) :
    min (A.card : ℝ) ((p : ℝ) / (A.card : ℝ)) ≤
      (2 : ℝ) ^ 20 * (((A + A).card : ℝ) / (A.card : ℝ)) ^ 12 *
        (((A * A).card : ℝ) / (A.card : ℝ)) ^ 8 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  let K : ℝ := ((A + A).card : ℝ) / (A.card : ℝ)
  let L : ℝ := ((A * A).card : ℝ) / (A.card : ℝ)
  have hK1 : 1 ≤ K := by
    rcases hAne with ⟨a₀, ha₀⟩
    have hle : A.card ≤ (A + A).card := by
      calc
        A.card = (A.image (a₀ + ·)).card :=
          (Finset.card_image_of_injective A (add_right_injective a₀)).symm
        _ ≤ (A + A).card := Finset.card_le_card fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact Finset.add_mem_add ha₀ hy
    have hle_r : (A.card : ℝ) ≤ ((A + A).card : ℝ) := by exact_mod_cast hle
    exact (one_le_div hApos).mpr hle_r
  have hL1 : 1 ≤ L := by
    rcases hAne with ⟨a₀, ha₀⟩
    have ha0 : a₀ ≠ 0 := fun h => h0 (h ▸ ha₀)
    have hle : A.card ≤ (A * A).card := by
      calc
        A.card = (dilate a₀ A).card := (card_dilate_of_ne_zero ha0 A).symm
        _ ≤ (A * A).card := Finset.card_le_card fun z hz => by
          rcases mem_dilate.mp hz with ⟨y, hy, rfl⟩
          exact Finset.mul_mem_mul ha₀ hy
    have hle_r : (A.card : ℝ) ≤ ((A * A).card : ℝ) := by exact_mod_cast hle
    exact (one_le_div hApos).mpr hle_r
  -- Step 1: Popular multiplicative fiber `y₀ ∈ A` and large subset `B ⊆ A`
  have hmulE : A.card ^ 4 ≤ (A * A).card * ∑ y ∈ A, ∑ x ∈ A, (dilate x A ∩ dilate y A).card := by
    have h1 := mulEnergy_mul_card_mul_ge A A
    rw [mulEnergy_eq_sum_card_inter_dilate A h0, Finset.sum_comm] at h1
    simpa [pow_succ, mul_assoc] using h1
  have hex_y : ∃ y₀ ∈ A,
      A.card ^ 3 ≤ (A * A).card * ∑ x ∈ A, (dilate x A ∩ dilate y₀ A).card := by
    by_contra hnot
    push Not at hnot
    have hsum_lt :
        ∑ y ∈ A, (A * A).card * ∑ x ∈ A, (dilate x A ∩ dilate y A).card <
          ∑ _y ∈ A, A.card ^ 3 :=
      Finset.sum_lt_sum_of_nonempty hAne hnot
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hsum_lt
    have : A.card * A.card ^ 3 = A.card ^ 4 := by ring
    omega
  rcases hex_y with ⟨y₀, hy₀, hy₀_sum⟩
  have hy₀_ne : y₀ ≠ 0 := fun h => h0 (h ▸ hy₀)
  let M : Finset (ZMod p) := dilate y₀ A
  have hM_card : M.card = A.card := card_dilate_of_ne_zero hy₀_ne A
  have hMne : M.Nonempty := Finset.card_pos.mp (by rw [hM_card]; omega)
  let B : Finset (ZMod p) :=
    A.filter (fun x => A.card ^ 2 ≤ 2 * (A * A).card * (dilate x A ∩ M).card)
  have hB_sub : B ⊆ A := Finset.filter_subset _ _
  have hB_card_lower : A.card ^ 2 ≤ 2 * (A * A).card * B.card := by
    have hsplit :
        (∑ x ∈ A, 2 * (A * A).card * (dilate x A ∩ M).card) =
          (∑ x ∈ B, 2 * (A * A).card * (dilate x A ∩ M).card) +
          (∑ x ∈ A.filter (fun x => ¬A.card ^ 2 ≤ 2 * (A * A).card * (dilate x A ∩ M).card),
            2 * (A * A).card * (dilate x A ∩ M).card) := by
      exact (Finset.sum_filter_add_sum_filter_not A
        (fun x => A.card ^ 2 ≤ 2 * (A * A).card * (dilate x A ∩ M).card) _).symm
    have htot : 2 * A.card ^ 3 ≤ ∑ x ∈ A, 2 * (A * A).card * (dilate x A ∩ M).card := by
      rw [← Finset.mul_sum]
      calc
        2 * A.card ^ 3 ≤ 2 * ((A * A).card * ∑ x ∈ A, (dilate x A ∩ M).card) :=
          Nat.mul_le_mul_left 2 hy₀_sum
        _ = 2 * (A * A).card * ∑ x ∈ A, (dilate x A ∩ M).card := by ring
    have hbad :
        ∑ x ∈ A.filter (fun x => ¬A.card ^ 2 ≤ 2 * (A * A).card * (dilate x A ∩ M).card),
            2 * (A * A).card * (dilate x A ∩ M).card ≤ A.card ^ 3 := by
      calc
        ∑ x ∈ A.filter (fun x => ¬A.card ^ 2 ≤ 2 * (A * A).card * (dilate x A ∩ M).card),
            2 * (A * A).card * (dilate x A ∩ M).card
            ≤ ∑ _x ∈ A.filter (fun x => ¬A.card ^ 2 ≤ 2 * (A * A).card * (dilate x A ∩ M).card),
                A.card ^ 2 := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hlt := (Finset.mem_filter.mp hx).2
              omega
        _ = (A.filter _).card * A.card ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ A.card * A.card ^ 2 := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = A.card ^ 3 := by ring
    have hgood :
        ∑ x ∈ B, 2 * (A * A).card * (dilate x A ∩ M).card ≤
          2 * (A * A).card * B.card * A.card := by
      calc
        ∑ x ∈ B, 2 * (A * A).card * (dilate x A ∩ M).card
            ≤ ∑ _x ∈ B, 2 * (A * A).card * A.card := by
              refine Finset.sum_le_sum fun x _ => ?_
              refine Nat.mul_le_mul_left _ ?_
              calc
                (dilate x A ∩ M).card ≤ M.card := Finset.card_le_card Finset.inter_subset_right
                _ = A.card := hM_card
        _ = B.card * (2 * (A * A).card * A.card) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * (A * A).card * B.card * A.card := by ring
    have hge : A.card ^ 3 ≤ 2 * (A * A).card * B.card * A.card := by omega
    have hge' : A.card ^ 2 * A.card ≤ (2 * (A * A).card * B.card) * A.card := by
      simpa [pow_succ] using hge
    exact Nat.le_of_mul_le_mul_right hge' (by omega)
  -- Early exit if `|B| < 2`: then `|A| ≤ 2 * L ≤ 2²⁰ * K¹² * L⁸` immediately!
  by_cases hB2 : B.card < 2
  · have hB1 : B.card ≤ 1 := by omega
    have hAL : A.card ^ 2 ≤ 2 * (A * A).card := by
      calc
        A.card ^ 2 ≤ 2 * (A * A).card * B.card := hB_card_lower
        _ ≤ 2 * (A * A).card * 1 := Nat.mul_le_mul_left _ hB1
        _ = 2 * (A * A).card := by ring
    have hAL_r : (A.card : ℝ) ≤ 2 * L := by
      have h1 : (A.card : ℝ) ^ 2 ≤ 2 * ((A * A).card : ℝ) := by exact_mod_cast hAL
      have h2 : (A.card : ℝ) * (A.card : ℝ) ≤ (A.card : ℝ) * (2 * L) := by
        have : (A.card : ℝ) * (2 * L) = 2 * ((A * A).card : ℝ) := by
          unfold L; field_simp [ne_of_gt hApos]
        rw [this]; nlinarith
      exact le_of_mul_le_mul_left h2 hApos
    have hKL : 1 ≤ K ^ 12 * L ^ 7 := by
      have hK12 : 1 ≤ K ^ 12 := one_le_pow₀ hK1
      have hL7 : 1 ≤ L ^ 7 := one_le_pow₀ hL1
      nlinarith
    calc
      min (A.card : ℝ) ((p : ℝ) / (A.card : ℝ)) ≤ (A.card : ℝ) := min_le_left _ _
      _ ≤ 2 * L := hAL_r
      _ ≤ (2 : ℝ) ^ 20 * K ^ 12 * L ^ 8 := by
            have hL0 : 0 ≤ L := by linarith
            have : 2 * L ≤ 2 * L * (K ^ 12 * L ^ 7) := by nlinarith
            have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
            have hKL8 : 0 ≤ K ^ 12 * L ^ 8 := by positivity
            nlinarith
  · push Not at hB2
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hB_real : (A.card : ℝ) / (2 * L) ≤ (B.card : ℝ) := by
      have h1 : (A.card : ℝ) ^ 2 ≤ 2 * ((A * A).card : ℝ) * (B.card : ℝ) := by
        exact_mod_cast hB_card_lower
      have hLpos : 0 < L := by linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L)]
      have h2 : 2 * L * (A.card : ℝ) = 2 * ((A * A).card : ℝ) := by
        unfold L; field_simp [ne_of_gt hApos]
      nlinarith
    -- Step 2: Uniform Ruzsa bound `|M + dilate (±x) A| ≤ 2 K² L |M|` for every `x ∈ B`
    have hM_dilate_pos : ∀ x ∈ B,
        ((M + dilate x A).card : ℝ) ≤ 2 * K ^ 2 * L * (M.card : ℝ) := by
      intro x hx
      have hxA : x ∈ A := hB_sub hx
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxA)
      let V : Finset (ZMod p) := dilate x A ∩ M
      have hV_lb : A.card ^ 2 ≤ 2 * (A * A).card * V.card := (Finset.mem_filter.mp hx).2
      have hV_pos_nat : 0 < V.card := by
        by_contra h0v
        have hzv : V.card = 0 := by omega
        rw [hzv, mul_zero] at hV_lb
        have : 0 < A.card ^ 2 := by positivity
        omega
      have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV_pos_nat
      have hruz := ruzsa_triangle_add M V (dilate x A)
      have hMV : (M + V).card ≤ (A + A).card := by
        calc
          (M + V).card ≤ (M + M).card :=
            Finset.card_le_card (Finset.add_subset_add_left Finset.inter_subset_right)
          _ = (dilate y₀ (A + A)).card := by rw [dilate_add]
          _ = (A + A).card := card_dilate_of_ne_zero hy₀_ne _
      have hVx : (V + dilate x A).card ≤ (A + A).card := by
        calc
          (V + dilate x A).card ≤ (dilate x A + dilate x A).card :=
            Finset.card_le_card (Finset.add_subset_add_right Finset.inter_subset_left)
          _ = (dilate x (A + A)).card := by rw [dilate_add]
          _ = (A + A).card := card_dilate_of_ne_zero hx0 _
      have hnat : (M + dilate x A).card * V.card ≤ (A + A).card ^ 2 := by
        calc
          (M + dilate x A).card * V.card ≤ (M + V).card * (V + dilate x A).card := hruz
          _ ≤ (A + A).card * (A + A).card := Nat.mul_le_mul hMV hVx
          _ = (A + A).card ^ 2 := by ring
      have hnat_r : ((M + dilate x A).card : ℝ) * (V.card : ℝ) ≤ ((A + A).card : ℝ) ^ 2 := by
        exact_mod_cast hnat
      have hV_r : (A.card : ℝ) ^ 2 ≤ 2 * ((A * A).card : ℝ) * (V.card : ℝ) := by
        exact_mod_cast hV_lb
      have hM_r : (M.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hM_card
      rw [hM_r]
      have hRHS : 2 * K ^ 2 * L * (A.card : ℝ) * (A.card : ℝ) ^ 2 =
          2 * ((A * A).card : ℝ) * ((A + A).card : ℝ) ^ 2 := by
        unfold K L
        field_simp [ne_of_gt hApos]
      have hmul_V :
          ((M + dilate x A).card : ℝ) * (A.card : ℝ) ^ 2 ≤
            (2 * K ^ 2 * L * (A.card : ℝ)) * (A.card : ℝ) ^ 2 := by
        rw [hRHS]
        calc
          ((M + dilate x A).card : ℝ) * (A.card : ℝ) ^ 2
              ≤ ((M + dilate x A).card : ℝ) * (2 * ((A * A).card : ℝ) * (V.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hV_r (by positivity)
          _ = 2 * ((A * A).card : ℝ) * (((M + dilate x A).card : ℝ) * (V.card : ℝ)) := by ring
          _ ≤ 2 * ((A * A).card : ℝ) * ((A + A).card : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hnat_r (by positivity)
      exact le_of_mul_le_mul_right hmul_V (sq_pos_of_pos hApos)
    have hM_dilate_neg : ∀ x ∈ B,
        ((M + dilate (-x) A).card : ℝ) ≤ 2 * K ^ 2 * L * (M.card : ℝ) := by
      intro x hx
      have hxA : x ∈ A := hB_sub hx
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxA)
      let V : Finset (ZMod p) := dilate x A ∩ M
      have hV_lb : A.card ^ 2 ≤ 2 * (A * A).card * V.card := (Finset.mem_filter.mp hx).2
      have hV_pos_nat : 0 < V.card := by
        by_contra h0v
        have hzv : V.card = 0 := by omega
        rw [hzv, mul_zero] at hV_lb
        have : 0 < A.card ^ 2 := by positivity
        omega
      have hruz := ruzsa_triangle_sub_add_add M V (dilate x A)
      have hsub_eq : M + dilate (-x) A = M - dilate x A := by
        rw [← neg_dilate, sub_eq_add_neg]
      rw [hsub_eq]
      have hMV : (M + V).card ≤ (A + A).card := by
        calc
          (M + V).card ≤ (M + M).card :=
            Finset.card_le_card (Finset.add_subset_add_left Finset.inter_subset_right)
          _ = (dilate y₀ (A + A)).card := by rw [dilate_add]
          _ = (A + A).card := card_dilate_of_ne_zero hy₀_ne _
      have hVx : (V + dilate x A).card ≤ (A + A).card := by
        calc
          (V + dilate x A).card ≤ (dilate x A + dilate x A).card :=
            Finset.card_le_card (Finset.add_subset_add_right Finset.inter_subset_left)
          _ = (dilate x (A + A)).card := by rw [dilate_add]
          _ = (A + A).card := card_dilate_of_ne_zero hx0 _
      have hnat : (M - dilate x A).card * V.card ≤ (A + A).card ^ 2 := by
        calc
          (M - dilate x A).card * V.card ≤ (M + V).card * (V + dilate x A).card := hruz
          _ ≤ (A + A).card * (A + A).card := Nat.mul_le_mul hMV hVx
          _ = (A + A).card ^ 2 := by ring
      have hnat_r : ((M - dilate x A).card : ℝ) * (V.card : ℝ) ≤ ((A + A).card : ℝ) ^ 2 := by
        exact_mod_cast hnat
      have hV_r : (A.card : ℝ) ^ 2 ≤ 2 * ((A * A).card : ℝ) * (V.card : ℝ) := by
        exact_mod_cast hV_lb
      have hM_r : (M.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hM_card
      rw [hM_r]
      have hRHS : 2 * K ^ 2 * L * (A.card : ℝ) * (A.card : ℝ) ^ 2 =
          2 * ((A * A).card : ℝ) * ((A + A).card : ℝ) ^ 2 := by
        unfold K L
        field_simp [ne_of_gt hApos]
      have hmul_V :
          ((M - dilate x A).card : ℝ) * (A.card : ℝ) ^ 2 ≤
            (2 * K ^ 2 * L * (A.card : ℝ)) * (A.card : ℝ) ^ 2 := by
        rw [hRHS]
        calc
          ((M - dilate x A).card : ℝ) * (A.card : ℝ) ^ 2
              ≤ ((M - dilate x A).card : ℝ) * (2 * ((A * A).card : ℝ) * (V.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hV_r (by positivity)
          _ = 2 * ((A * A).card : ℝ) * (((M - dilate x A).card : ℝ) * (V.card : ℝ)) := by ring
          _ ≤ 2 * ((A * A).card : ℝ) * ((A + A).card : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hnat_r (by positivity)
      exact le_of_mul_le_mul_right hmul_V (sq_pos_of_pos hApos)
    -- Helper: for any `b₁, b₂, b₃, b₄ ∈ B`, the union `U` of 4 signed dilates has
    -- `|M + U| ≤ 8 K² L |M|`
    have hUnion_bound : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
        let U := dilate b₃ A ∪ dilate (-b₄) A ∪ dilate b₁ A ∪ dilate (-b₂) A
        ((M + U).card : ℝ) ≤ 8 * K ^ 2 * L * (M.card : ℝ) := by
      intro b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄
      dsimp only
      have h1 :
          M + (dilate b₃ A ∪ dilate (-b₄) A ∪ dilate b₁ A ∪ dilate (-b₂) A) =
            (M + dilate b₃ A) ∪ (M + dilate (-b₄) A) ∪ (M + dilate b₁ A) ∪ (M + dilate (-b₂) A) := by
        simp only [Finset.add_union]
      rw [h1]
      have hcard_u :
          ((M + dilate b₃ A) ∪ (M + dilate (-b₄) A) ∪ (M + dilate b₁ A) ∪
              (M + dilate (-b₂) A)).card ≤
            (M + dilate b₃ A).card + (M + dilate (-b₄) A).card +
            (M + dilate b₁ A).card + (M + dilate (-b₂) A).card := by
        calc
          _ ≤ ((M + dilate b₃ A) ∪ (M + dilate (-b₄) A) ∪ (M + dilate b₁ A)).card +
                (M + dilate (-b₂) A).card := Finset.card_union_le _ _
          _ ≤ ((M + dilate b₃ A) ∪ (M + dilate (-b₄) A)).card + (M + dilate b₁ A).card +
                (M + dilate (-b₂) A).card := by
                have := Finset.card_union_le ((M + dilate b₃ A) ∪ (M + dilate (-b₄) A))
                  (M + dilate b₁ A)
                omega
          _ ≤ (M + dilate b₃ A).card + (M + dilate (-b₄) A).card +
                (M + dilate b₁ A).card + (M + dilate (-b₂) A).card := by
                have := Finset.card_union_le (M + dilate b₃ A) (M + dilate (-b₄) A)
                omega
      have hcard_r :
          (((M + dilate b₃ A) ∪ (M + dilate (-b₄) A) ∪ (M + dilate b₁ A) ∪
              (M + dilate (-b₂) A)).card : ℝ) ≤
            ((M + dilate b₃ A).card : ℝ) + ((M + dilate (-b₄) A).card : ℝ) +
            ((M + dilate b₁ A).card : ℝ) + ((M + dilate (-b₂) A).card : ℝ) := by
        exact_mod_cast hcard_u
      linarith [hM_dilate_pos b₃ hb₃, hM_dilate_neg b₄ hb₄,
        hM_dilate_pos b₁ hb₁, hM_dilate_neg b₂ hb₂]
    -- Step 3: Split on `quotientSlopeSet B = univ` vs `≠ univ`
    have hM_r : (M.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hM_card
    by_cases hQB : quotientSlopeSet B = Finset.univ
    · rcases exists_expanding_dilate B hBne with ⟨ξ, _, hbig, _⟩
      have hξQ : ξ ∈ quotientSlopeSet B := by rw [hQB]; exact Finset.mem_univ ξ
      rcases mem_quotientSlopeSet_iff.mp hξQ with ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, h34, hξeq⟩
      have hu0 : b₃ - b₄ ≠ 0 := sub_ne_zero.mpr h34
      let U : Finset (ZMod p) := dilate b₃ A ∪ dilate (-b₄) A ∪ dilate b₁ A ∪ dilate (-b₂) A
      have hsub4 : dilate (b₃ - b₄) (B + dilate ξ B) ⊆ 4 • U := by
        intro z hz
        rw [dilate_add, Finset.mem_add] at hz
        rcases hz with ⟨x, hx, y, hy, rfl⟩
        rcases mem_dilate.mp hx with ⟨u, huB, rfl⟩
        rcases mem_dilate.mp hy with ⟨w, hw, rfl⟩
        rcases mem_dilate.mp hw with ⟨v, hvB, rfl⟩
        have huA : u ∈ A := hB_sub huB
        have hvA : v ∈ A := hB_sub hvB
        have heq : (b₃ - b₄) * u + (b₃ - b₄) * (ξ * v) =
            b₃ * u + (-b₄) * u + b₁ * v + (-b₂) * v := by
          rw [hξeq]; field_simp [hu0]; ring
        rw [heq]
        have h4 : (4 : ℕ) • U = ((U + U) + U) + U := by
          rw [succ_nsmul, succ_nsmul, two_nsmul]
        rw [h4]
        have hm1 : b₃ * u ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (mem_dilate.mpr ⟨u, huA, rfl⟩)))
        have hm2 : (-b₄) * u ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_dilate.mpr ⟨u, huA, rfl⟩)))
        have hm3 : b₁ * v ∈ U := Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_dilate.mpr ⟨v, hvA, rfl⟩))
        have hm4 : (-b₂) * v ∈ U :=
          Finset.mem_union_right _ (mem_dilate.mpr ⟨v, hvA, rfl⟩)
        exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add hm1 hm2) hm3) hm4
      have hcard_le : ((B + dilate ξ B).card : ℝ) ≤ ((4 • U).card : ℝ) := by
        have h1 : (B + dilate ξ B).card ≤ (4 • U).card := by
          calc
            (B + dilate ξ B).card = (dilate (b₃ - b₄) (B + dilate ξ B)).card :=
              (card_dilate_of_ne_zero hu0 _).symm
            _ ≤ (4 • U).card := Finset.card_le_card hsub4
        exact_mod_cast h1
      have hpr := pluennecke_ruzsa_nsmul_real hMne U 4
      have hMU := hUnion_bound b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄
      have hdiv_le : ((M + U).card : ℝ) / (M.card : ℝ) ≤ 8 * K ^ 2 * L := by
        rw [div_le_iff₀ (by rw [hM_r]; exact hApos)]
        exact hMU
      have hmain :
          (1 / 2 : ℝ) * min ((B.card : ℝ) ^ 2) (p : ℝ) ≤ (8 * K ^ 2 * L) ^ 4 * (A.card : ℝ) := by
        calc
          (1 / 2 : ℝ) * min ((B.card : ℝ) ^ 2) (p : ℝ) ≤ ((B + dilate ξ B).card : ℝ) := hbig
          _ ≤ ((4 • U).card : ℝ) := hcard_le
          _ ≤ (((M + U).card : ℝ) / (M.card : ℝ)) ^ 4 * (M.card : ℝ) := hpr
          _ ≤ (8 * K ^ 2 * L) ^ 4 * (M.card : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hdiv_le 4) (by positivity)
          _ = (8 * K ^ 2 * L) ^ 4 * (A.card : ℝ) := by rw [hM_r]
      by_cases hBp : (B.card : ℝ) ^ 2 ≤ (p : ℝ)
      · rw [min_eq_left hBp] at hmain
        have hBsq : ((A.card : ℝ) / (2 * L)) ^ 2 ≤ (B.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hB_real 2
        have hA_le : (A.card : ℝ) ≤ 2 ^ 15 * K ^ 8 * L ^ 6 := by
          have hLpos : 0 < L := by linarith
          have h1 : (1 / 2 : ℝ) * ((A.card : ℝ) / (2 * L)) ^ 2 ≤
              (8 * K ^ 2 * L) ^ 4 * (A.card : ℝ) := by linarith
          have h2 : (A.card : ℝ) ^ 2 ≤ (2 ^ 15 * K ^ 8 * L ^ 6) * (A.card : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * L ^ 2)
            have hlhs : (1 / 2 : ℝ) * ((A.card : ℝ) / (2 * L)) ^ 2 * (8 * L ^ 2) =
                (A.card : ℝ) ^ 2 := by
              field_simp [ne_of_gt hLpos]; ring
            have hrhs : (8 * K ^ 2 * L) ^ 4 * (A.card : ℝ) * (8 * L ^ 2) =
                (2 ^ 15 * K ^ 8 * L ^ 6) * (A.card : ℝ) := by ring
            rwa [hlhs, hrhs] at hmul
          exact le_of_mul_le_mul_right (by rw [← sq]; exact h2) hApos
        have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK1
        have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
        have hKL_ge : 2 ^ 15 * K ^ 8 * L ^ 6 ≤ (2 : ℝ) ^ 20 * K ^ 12 * L ^ 8 := by
          have hpow : 1 ≤ K ^ 4 * L ^ 2 := by nlinarith
          have hstep1 : (2 : ℝ) ^ 15 * K ^ 8 * L ^ 6 ≤
              ((2 : ℝ) ^ 15 * K ^ 8 * L ^ 6) * (K ^ 4 * L ^ 2) :=
            le_mul_of_one_le_right (by positivity) hpow
          have hstep2 : ((2 : ℝ) ^ 15 * K ^ 8 * L ^ 6) * (K ^ 4 * L ^ 2) =
              (2 : ℝ) ^ 15 * (K ^ 12 * L ^ 8) := by ring
          have hstep3 : (2 : ℝ) ^ 15 * (K ^ 12 * L ^ 8) ≤ (2 : ℝ) ^ 20 * (K ^ 12 * L ^ 8) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          linarith
        exact (min_le_left _ _).trans (hA_le.trans hKL_ge)
      · push Not at hBp
        rw [min_eq_right (le_of_lt hBp)] at hmain
        have hpA_le : (p : ℝ) / (A.card : ℝ) ≤ 2 ^ 13 * K ^ 8 * L ^ 4 := by
          rw [div_le_iff₀ hApos]
          have h1 : (p : ℝ) ≤ 2 * ((8 * K ^ 2 * L) ^ 4 * (A.card : ℝ)) := by linarith
          have h2 : 2 * ((8 * K ^ 2 * L) ^ 4 * (A.card : ℝ)) =
              2 ^ 13 * K ^ 8 * L ^ 4 * (A.card : ℝ) := by ring
          linarith
        have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK1
        have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
        have hKL_ge : 2 ^ 13 * K ^ 8 * L ^ 4 ≤ (2 : ℝ) ^ 20 * K ^ 12 * L ^ 8 := by
          have hpow : 1 ≤ K ^ 4 * L ^ 4 := by nlinarith
          have hstep1 : (2 : ℝ) ^ 13 * K ^ 8 * L ^ 4 ≤
              ((2 : ℝ) ^ 13 * K ^ 8 * L ^ 4) * (K ^ 4 * L ^ 4) :=
            le_mul_of_one_le_right (by positivity) hpow
          have hstep2 : ((2 : ℝ) ^ 13 * K ^ 8 * L ^ 4) * (K ^ 4 * L ^ 4) =
              (2 : ℝ) ^ 13 * (K ^ 12 * L ^ 8) := by ring
          have hstep3 : (2 : ℝ) ^ 13 * (K ^ 12 * L ^ 8) ≤ (2 : ℝ) ^ 20 * (K ^ 12 * L ^ 8) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          linarith
        exact (min_le_right _ _).trans (hpA_le.trans hKL_ge)
    · rcases exists_step_out_of_quotientSlopeSet hB2 hQB with ⟨ξ, hξQ, hξ1⟩
      rcases mem_quotientSlopeSet_iff.mp hξQ with ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, h34, hξeq⟩
      have hu0 : b₃ - b₄ ≠ 0 := sub_ne_zero.mpr h34
      have hsq := card_add_dilate_eq_sq_of_not_mem_quotientSlopeSet hξ1
      let U : Finset (ZMod p) := dilate b₃ A ∪ dilate (-b₄) A ∪ dilate b₁ A ∪ dilate (-b₂) A
      have hsub6 : dilate (b₃ - b₄) (B + dilate (ξ + 1) B) ⊆ 6 • U := by
        intro z hz
        rw [dilate_add, Finset.mem_add] at hz
        rcases hz with ⟨x, hx, y, hy, rfl⟩
        rcases mem_dilate.mp hx with ⟨u, huB, rfl⟩
        rcases mem_dilate.mp hy with ⟨w, hw, rfl⟩
        rcases mem_dilate.mp hw with ⟨v, hvB, rfl⟩
        have huA : u ∈ A := hB_sub huB
        have hvA : v ∈ A := hB_sub hvB
        have heq : (b₃ - b₄) * u + (b₃ - b₄) * ((ξ + 1) * v) =
            b₃ * u + (-b₄) * u + b₁ * v + (-b₂) * v + b₃ * v + (-b₄) * v := by
          rw [hξeq]; field_simp [hu0]; ring
        rw [heq]
        have h6 : (6 : ℕ) • U = ((((U + U) + U) + U) + U) + U := by
          rw [succ_nsmul, succ_nsmul, succ_nsmul, succ_nsmul, two_nsmul]
        rw [h6]
        have hm1 : b₃ * u ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (mem_dilate.mpr ⟨u, huA, rfl⟩)))
        have hm2 : (-b₄) * u ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_dilate.mpr ⟨u, huA, rfl⟩)))
        have hm3 : b₁ * v ∈ U := Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_dilate.mpr ⟨v, hvA, rfl⟩))
        have hm4 : (-b₂) * v ∈ U :=
          Finset.mem_union_right _ (mem_dilate.mpr ⟨v, hvA, rfl⟩)
        have hm5 : b₃ * v ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (mem_dilate.mpr ⟨v, hvA, rfl⟩)))
        have hm6 : (-b₄) * v ∈ U := Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (mem_dilate.mpr ⟨v, hvA, rfl⟩)))
        exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
          (Finset.add_mem_add (Finset.add_mem_add hm1 hm2) hm3) hm4) hm5) hm6
      have hcard_le : (B.card : ℝ) ^ 2 ≤ ((6 • U).card : ℝ) := by
        have h1 : B.card ^ 2 ≤ (6 • U).card := by
          calc
            B.card ^ 2 = (B + dilate (ξ + 1) B).card := hsq.symm
            _ = (dilate (b₃ - b₄) (B + dilate (ξ + 1) B)).card :=
                  (card_dilate_of_ne_zero hu0 _).symm
            _ ≤ (6 • U).card := Finset.card_le_card hsub6
        exact_mod_cast h1
      have hpr := pluennecke_ruzsa_nsmul_real hMne U 6
      have hMU := hUnion_bound b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄
      have hdiv_le : ((M + U).card : ℝ) / (M.card : ℝ) ≤ 8 * K ^ 2 * L := by
        rw [div_le_iff₀ (by rw [hM_r]; exact hApos)]
        exact hMU
      have hmain : (B.card : ℝ) ^ 2 ≤ (8 * K ^ 2 * L) ^ 6 * (A.card : ℝ) := by
        calc
          (B.card : ℝ) ^ 2 ≤ ((6 • U).card : ℝ) := hcard_le
          _ ≤ (((M + U).card : ℝ) / (M.card : ℝ)) ^ 6 * (M.card : ℝ) := hpr
          _ ≤ (8 * K ^ 2 * L) ^ 6 * (M.card : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hdiv_le 6) (by positivity)
          _ = (8 * K ^ 2 * L) ^ 6 * (A.card : ℝ) := by rw [hM_r]
      have hBsq : ((A.card : ℝ) / (2 * L)) ^ 2 ≤ (B.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hB_real 2
      have hLpos : 0 < L := by linarith
      have h1 : ((A.card : ℝ) / (2 * L)) ^ 2 ≤ (8 * K ^ 2 * L) ^ 6 * (A.card : ℝ) :=
        hBsq.trans hmain
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * L ^ 2)
      have hlhs : ((A.card : ℝ) / (2 * L)) ^ 2 * (4 * L ^ 2) = (A.card : ℝ) ^ 2 := by
        field_simp [ne_of_gt hLpos]; ring
      have hrhs : (8 * K ^ 2 * L) ^ 6 * (A.card : ℝ) * (4 * L ^ 2) =
          ((2 : ℝ) ^ 20 * K ^ 12 * L ^ 8) * (A.card : ℝ) := by ring
      rw [hlhs, hrhs] at hmul
      have hA_le : (A.card : ℝ) ≤ (2 : ℝ) ^ 20 * K ^ 12 * L ^ 8 :=
        le_of_mul_le_mul_right (by rw [← sq]; exact hmul) hApos
      exact (min_le_left _ _).trans hA_le

/-- **Explicit `max(|A + A|, |A * A|)` Prime-Field Sum-Product Lower Bound:**
For every prime `p` and every `A ⊆ ZMod p` with `0 ∉ A` and `2 ≤ |A|`,
`|A|²⁰ * min(|A|, p / |A|) ≤ 2²⁰ * max(|A + A|, |A * A|)²⁰`, i.e.,
`max(|A + A|, |A * A|) ≥ (1 / 2) * |A| * min(|A|, p / |A|)^{1/20}`
(and `≥ (1 / 2) * |A|^{21/20}` whenever `|A| ≤ √p`). -/
theorem biw06_max_sum_product_lower_bound {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ A) (hA : 2 ≤ A.card) :
    (A.card : ℝ) ^ 20 * min (A.card : ℝ) ((p : ℝ) / (A.card : ℝ)) ≤
      (2 : ℝ) ^ 20 * (max ((A + A).card : ℝ) ((A * A).card : ℝ)) ^ 20 := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
  have hsp := biw06_prime_field_sum_product_theorem A h0 hA
  let M : ℝ := max ((A + A).card : ℝ) ((A * A).card : ℝ)
  have h1 : (((A + A).card : ℝ) / (A.card : ℝ)) ^ 12 ≤ (M / (A.card : ℝ)) ^ 12 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hApos)) 12
  have h2 : (((A * A).card : ℝ) / (A.card : ℝ)) ^ 8 ≤ (M / (A.card : ℝ)) ^ 8 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hApos)) 8
  have h3 :
      min (A.card : ℝ) ((p : ℝ) / (A.card : ℝ)) ≤ (2 : ℝ) ^ 20 * (M / (A.card : ℝ)) ^ 20 := by
    calc
      min (A.card : ℝ) ((p : ℝ) / (A.card : ℝ))
          ≤ (2 : ℝ) ^ 20 * (((A + A).card : ℝ) / (A.card : ℝ)) ^ 12 *
              (((A * A).card : ℝ) / (A.card : ℝ)) ^ 8 := hsp
      _ ≤ (2 : ℝ) ^ 20 * (M / (A.card : ℝ)) ^ 12 * (M / (A.card : ℝ)) ^ 8 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
              (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 20 * (M / (A.card : ℝ)) ^ 20 := by ring
  have hmul := mul_le_mul_of_nonneg_left h3 (pow_nonneg (le_of_lt hApos) 20)
  have hrhs : (A.card : ℝ) ^ 20 * ((2 : ℝ) ^ 20 * (M / (A.card : ℝ)) ^ 20) =
      (2 : ℝ) ^ 20 * M ^ 20 := by
    field_simp [ne_of_gt hApos]
  rwa [hrhs] at hmul

end SumProductGrowth

end PNP.BIW06SumProductAndAdditiveEnergyCore
