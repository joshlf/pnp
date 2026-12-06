/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-Stability & Interlacing-Family Foundations (`Borcea–Brändén '09` & `MSS '15`)

This shared foundation module mechanizes the rank-1 determinant affineness, real-rooted convex
interlacing root-selection, multivariate real stability, and Borcea–Brändén `(1 - ∂_{z_i})`
mixed-characteristic-polynomial engine used by both `PNP.MSS15InterlacingRamanujanCore` and
`PNP.MSS15KS2RealStableBarrierCore`:

1. **Rank-1 Determinant Affineness & Real-Rooted Root Selection (`Section 1`):**
   - Formalizes `rankOneVec`, `isHermitian_rankOneVec`, `det_add_rankOne_linear`,
     `real_splits_of_no_uhp_roots`, and the clopen connectedness root-selection theorem
     `realStable_convex_maxRoot_selection`.
2. **Multivariate Real Stability, `(1 - ∂_{z_i})` Operator, & Mixed Characteristic Polynomial (`Section 2`):**
   - Formalizes `IsMvRealStable`, `detSignedVecsPoly_uhp` (`det(z I + ∑ t_i v_i v_i^T)` UHP
     nonvanishing), `specialize_zero_preserves_uhp`, `eval_zero_uhp_of_multiaffine_ne_zero`,
     `borcea_branden_one_sub_pderiv_preserves_stability`, and `mixedCharPoly_real_rooted`.
3. **Simplex Interlacing Root Selection (`Section 3`):**
   - Generalizes convex root selection to arbitrary `Fin r` simplices
     (`realStable_convex_maxRoot_selection_weight`, `realStable_fin_maxRoot_selection`).
-/

namespace PNP.MSS15RealStabilityFoundation

open scoped BigOperators Matrix Polynomial

/-! ## Section 1: Rank-1 Outer Products, Determinant Linearity, & Real-Rooted Selection -/

section RankOneAndRootSelection

/-- Symmetric rank-1 outer product `v vᵀ` of `v : Fin d → R`. -/
def rankOneVec {R : Type*} [Mul R] {d : Nat} (v : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => v i * v j

/-- Every real rank-1 outer product `rankOneVec v` is Hermitian (symmetric). -/
theorem isHermitian_rankOneVec {d : Nat} (v : Fin d → ℝ) :
    (rankOneVec v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, rankOneVec, mul_comm]

/-- **Rank-1 Determinant Affine Linearity (`det_add_rankOne_linear`):**
Over any commutative ring `R`, `t ↦ det(B + t • v vᵀ)` is affine linear:
`det(B + c • rankOneVec v) = det B + c * (det(B + rankOneVec v) - det B)`. -/
theorem det_add_rankOne_linear {R : Type*} [CommRing R] {d : Nat}
    (B : Matrix (Fin d) (Fin d) R) (v : Fin d → R) (c : R) :
    (B + c • rankOneVec v).det = B.det + c * ((B + rankOneVec v).det - B.det) := by
  let term : Finset (Fin d) → Equiv.Perm (Fin d) → R := fun S σ =>
    (Equiv.Perm.sign σ : R) * ((∏ i ∈ S, v (σ i) * v i) * ∏ i ∈ Finset.univ \ S, B (σ i) i)
  have hpoly : ∀ t : R, (B + t • rankOneVec v).det =
      ∑ S : Finset (Fin d), t ^ S.card * ∑ σ : Equiv.Perm (Fin d), term S σ := by
    intro t
    rw [Matrix.det_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin d),
        ∏ i : Fin d, (B + t • rankOneVec v) (σ i) i =
          ∑ S : Finset (Fin d), t ^ S.card *
            ((∏ i ∈ S, v (σ i) * v i) * ∏ i ∈ Finset.univ \ S, B (σ i) i) := by
      intro σ
      have heq : ∏ i : Fin d, (B + t • rankOneVec v) (σ i) i =
          ∏ i : Fin d, (t * (v (σ i) * v i) + B (σ i) i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [rankOneVec, add_comm]
      have hpu : (Finset.univ : Finset (Fin d)).powerset = Finset.univ := by ext S; simp
      rw [heq, Finset.prod_add, hpu]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp only [← mul_assoc]
    calc
      ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, (B + t • rankOneVec v) (σ i) i
          = ∑ σ : Equiv.Perm (Fin d), ∑ S : Finset (Fin d), t ^ S.card * term S σ := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [hprod σ]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
            · rw [hs, one_smul]
              refine Finset.sum_congr rfl fun S _ => by dsimp only [term]; simp [hs]
            · rw [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul,
                ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun S _ => by
                dsimp only [term]
                simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
                ring
      _ = ∑ S : Finset (Fin d), t ^ S.card * ∑ σ : Equiv.Perm (Fin d), term S σ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
  have hkill : ∀ S : Finset (Fin d), 2 ≤ S.card → ∑ σ : Equiv.Perm (Fin d), term S σ = 0 := by
    intro S hS2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS2
    let τ : Equiv.Perm (Fin d) := Equiv.swap a b
    have hτ_sq : τ * τ = 1 := Equiv.swap_mul_self a b
    have hτ_sign : (Equiv.Perm.sign τ : R) = -1 := by rw [Equiv.Perm.sign_swap hab]; norm_num
    have hterm_neg : ∀ σ : Equiv.Perm (Fin d), term S (σ * τ) = -term S σ := by
      intro σ
      have hsign : (Equiv.Perm.sign (σ * τ) : R) = -(Equiv.Perm.sign σ : R) := by
        rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, hτ_sign]; ring
      have hS_prod : ∏ i ∈ S, v ((σ * τ) i) * v i = ∏ i ∈ S, v (σ i) * v i := by
        have hv : ∏ i ∈ S, v ((σ * τ) i) = ∏ i ∈ S, v (σ i) := by
          refine Finset.prod_bij (fun i _ => τ i) ?_ ?_ ?_ ?_
          · intro i hi
            by_cases hia : i = a
            · subst hia; simpa [τ] using hb
            · by_cases hib : i = b
              · subst hib; simpa [τ] using ha
              · simpa [τ, Equiv.swap_apply_of_ne_of_ne hia hib] using hi
          · intro x _ y _ hxy; exact τ.injective hxy
          · intro y hy
            refine ⟨τ y, ?_, by simp [τ]⟩
            by_cases hya : y = a
            · subst hya; simpa [τ] using hb
            · by_cases hyb : y = b
              · subst hyb; simpa [τ] using ha
              · simpa [τ, Equiv.swap_apply_of_ne_of_ne hya hyb] using hy
          · intro i _; rfl
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hv]
      have hnotS_prod : ∏ i ∈ Finset.univ \ S, B ((σ * τ) i) i =
          ∏ i ∈ Finset.univ \ S, B (σ i) i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hia : i ≠ a := fun h => hiS (h ▸ ha)
        have hib : i ≠ b := fun h => hiS (h ▸ hb)
        simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
      dsimp only [term]
      rw [hsign, hS_prod, hnotS_prod]
      ring
    let P_lt : Finset (Equiv.Perm (Fin d)) := Finset.univ.filter (fun σ => σ a < σ b)
    let P_gt : Finset (Equiv.Perm (Fin d)) := Finset.univ.filter (fun σ => σ b < σ a)
    have hdisj : Disjoint P_lt P_gt := Finset.disjoint_filter.mpr fun σ _ h1 h2 => lt_asymm h1 h2
    have hunion : P_lt ∪ P_gt = Finset.univ := by
      ext σ
      simp only [P_lt, P_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne fun heq => hab (σ.injective heq)
    have hswap_sum : ∑ σ ∈ P_gt, term S σ = ∑ σ ∈ P_lt, term S (σ * τ) := by
      refine Finset.sum_bij (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
      · intro σ hσ
        have hba : σ b < σ a := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [τ, Equiv.Perm.mul_apply] using hba
      · intro σ₁ _ σ₂ _ h12; exact mul_right_cancel h12
      · intro σ hσ
        have hlt : σ a < σ b := (Finset.mem_filter.mp hσ).2
        refine ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [τ, Equiv.Perm.mul_apply] using hlt
        · rw [mul_assoc, hτ_sq, mul_one]
      · intro σ _; rw [mul_assoc, hτ_sq, mul_one]
    calc
      ∑ σ : Equiv.Perm (Fin d), term S σ
          = (∑ σ ∈ P_lt, term S σ) + ∑ σ ∈ P_gt, term S σ := by
            rw [← hunion, Finset.sum_union hdisj]
      _ = ∑ σ ∈ P_lt, (term S σ + term S (σ * τ)) := by rw [hswap_sum, ← Finset.sum_add_distrib]
      _ = ∑ σ ∈ P_lt, (term S σ - term S σ) := by
            refine Finset.sum_congr rfl fun σ _ => by rw [hterm_neg σ, sub_eq_add_neg]
      _ = 0 := by simp
  have hlin : ∀ t : R, (B + t • rankOneVec v).det =
      (∑ σ : Equiv.Perm (Fin d), term ∅ σ) +
      t * ∑ i : Fin d, ∑ σ : Equiv.Perm (Fin d), term {i} σ := by
    intro t
    rw [hpoly t]
    have hsplit : Finset.univ =
        (Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ 1)) ∪
          (Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card)) := by
      ext S; simp; omega
    have hdisj : Disjoint (Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ 1))
        (Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card)) :=
      Finset.disjoint_filter.mpr fun S _ h1 h2 => by omega
    conv_lhs => rw [hsplit, Finset.sum_union hdisj]
    have hhi : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) => 2 ≤ S.card),
        t ^ S.card * ∑ σ : Equiv.Perm (Fin d), term S σ = 0 :=
      Finset.sum_eq_zero fun S hS => by rw [hkill S (Finset.mem_filter.mp hS).2, mul_zero]
    rw [hhi, add_zero]
    have h1_split : Finset.univ.filter (fun S : Finset (Fin d) => S.card ≤ 1) =
        insert ∅ (Finset.univ.image (fun i : Fin d => ({i} : Finset (Fin d)))) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hle
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1; exact Or.inr ⟨i, hi.symm⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    rw [h1_split, Finset.sum_insert (by simp), Finset.sum_image]
    · simp only [Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one,
        ← Finset.mul_sum]
    · intro i _ j _ hij; exact Finset.singleton_injective hij
  have h0 := hlin 0
  simp only [zero_smul, add_zero, zero_mul] at h0
  have h1 := hlin 1
  simp only [one_smul, one_mul] at h1
  have hdiff : (∑ i : Fin d, ∑ σ : Equiv.Perm (Fin d), term {i} σ) =
      (B + rankOneVec v).det - B.det := by rw [h1, h0]; ring
  rw [hlin c, ← h0, hdiff]

-- Conjugation property for real polynomials evaluated over `ℂ`.
private theorem real_poly_eval_star (p : Polynomial ℝ) (z : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval (star z) = star ((p.map (algebraMap ℝ ℂ)).eval z) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_map, star_mul, star_pow, Complex.star_def, Complex.coe_algebraMap,
    Complex.conj_ofReal, mul_comm]

/-- A real polynomial with no roots off `ℝ` splits over `ℝ`. -/
theorem real_splits_of_no_nonreal_roots (p : Polynomial ℝ)
    (hno : ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).eval z = 0 → z.im = 0) : p.Splits := by
  have hspC : (p.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
  have hroots_re : ∀ r ∈ (p.map (algebraMap ℝ ℂ)).roots, r = ((r.re : ℝ) : ℂ) := fun r hr =>
    Complex.ext rfl (hno r (Polynomial.isRoot_of_mem_roots hr))
  let q : Polynomial ℝ := Polynomial.C p.leadingCoeff *
    ((p.map (algebraMap ℝ ℂ)).roots.map fun r : ℂ => Polynomial.X - Polynomial.C r.re).prod
  have heq_map : p.map (algebraMap ℝ ℂ) = q.map (algebraMap ℝ ℂ) := by
    have hprod := hspC.eq_prod_roots
    have hlead : (p.map (algebraMap ℝ ℂ)).leadingCoeff = ((p.leadingCoeff : ℝ) : ℂ) := by
      simp [Polynomial.leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℝ ℂ)]
    conv_lhs => rw [hprod, hlead]
    dsimp only [q]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r hr => ?_
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hrz : (algebraMap ℝ ℂ) r.re = r := (hroots_re r hr).symm
    rw [hrz]
  have hp_eq : p = q := Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective heq_map
  rw [hp_eq]
  refine (Polynomial.Splits.C _).mul (Polynomial.Splits.multisetProd ?_)
  simp only [Multiset.mem_map]
  rintro _ ⟨r, _, rfl⟩
  exact Polynomial.Splits.X_sub_C r.re

/-- A real polynomial with no upper-half-plane roots (`0 < z.im`) splits over `ℝ`. -/
theorem real_splits_of_no_uhp_roots (p : Polynomial ℝ)
    (huhp : ∀ z : ℂ, 0 < z.im → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) : p.Splits := by
  refine real_splits_of_no_nonreal_roots p fun z hz => ?_
  by_contra him
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have hstar_im : 0 < (star z).im := by simp [hneg]
    have hstar0 : (p.map (algebraMap ℝ ℂ)).eval (star z) = 0 := by
      rw [real_poly_eval_star, hz, star_zero]
    exact huhp (star z) hstar_im hstar0
  · exact huhp z hpos hz

private theorem monic_convex_comb {d : Nat} {f₀ f₁ : Polynomial ℝ}
    (hf₀_mon : f₀.Monic) (hf₀_deg : f₀.natDegree = d)
    (hf₁_mon : f₁.Monic) (hf₁_deg : f₁.natDegree = d) (t : ℝ) :
    let ft := Polynomial.C (1 - t) * f₀ + Polynomial.C t * f₁
    ft.Monic ∧ ft.natDegree = d := by
  intro ft
  have hdeg_le : ft.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hf₀_deg.le
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hf₁_deg.le
  have hcoeff : ft.coeff d = 1 := by
    simp only [ft, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have h0 : f₀.coeff d = 1 := by rw [← hf₀_deg]; exact hf₀_mon.leadingCoeff
    have h1 : f₁.coeff d = 1 := by rw [← hf₁_deg]; exact hf₁_mon.leadingCoeff
    rw [h0, h1]; ring
  have hnd : ft.natDegree = d := le_antisymm hdeg_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; norm_num))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd]; exact hcoeff, hnd⟩

private theorem real_splits_prod_ge_pow {d : Nat} {p : Polynomial ℝ}
    (hp_mon : p.Monic) (hp_deg : p.natDegree = d) (hp_splits : p.Splits)
    {lam : ℝ} (habove : ∀ x : ℝ, lam < x → p.eval x ≠ 0) :
    ∀ x : ℝ, lam < x → (x - lam) ^ d ≤ p.eval x := by
  intro x hx
  rw [hp_splits.eval_eq_prod_roots_of_monic hp_mon]
  have hcard : p.roots.card = d := by
    rw [← hp_deg]; exact hp_splits.natDegree_eq_card_roots.symm
  have hsub : ∀ r ∈ p.roots, x - lam ≤ x - r := fun r hr => by
    have hle : r ≤ lam := by
      by_contra hlt
      exact habove r (lt_of_not_ge hlt) (Polynomial.isRoot_of_mem_roots hr)
    linarith
  have hnonneg : 0 ≤ x - lam := sub_nonneg.mpr (le_of_lt hx)
  calc
    (x - lam) ^ d = (p.roots.map fun _ => x - lam).prod := by
        rw [Multiset.map_const', Multiset.prod_replicate, hcard]
    _ ≤ (p.roots.map fun r => x - r).prod := by
        have hlen : ∀ (s : Multiset ℝ), (∀ r ∈ s, x - lam ≤ x - r) →
            (s.map fun _ => x - lam).prod ≤ (s.map fun r => x - r).prod := by
          intro s hs
          induction s using Multiset.induction with
          | empty => simp
          | @cons a s ih =>
              simp only [Multiset.map_cons, Multiset.prod_cons]
              have ha := hs a (Multiset.mem_cons_self a s)
              have hs' := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
              have hp1 : 0 ≤ (s.map fun _ => x - lam).prod :=
                Multiset.prod_nonneg (fun y hy => by
                  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hy; exact hnonneg)
              exact mul_le_mul ha hs' hp1 (le_trans hnonneg ha)
        exact hlen p.roots hsub

private theorem uniform_monic_convex_pos_tail {d : Nat} {f₀ f₁ : Polynomial ℝ}
    (hf₀_mon : f₀.Monic) (hf₀_deg : f₀.natDegree = d)
    (hf₁_mon : f₁.Monic) (hf₁_deg : f₁.natDegree = d) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : ℝ, B ≤ x →
      1 ≤ (Polynomial.C (1 - t) * f₀ + Polynomial.C t * f₁).eval x := by
  let C0 := ∑ i ∈ Finset.range d, |f₀.coeff i|
  let C1 := ∑ i ∈ Finset.range d, |f₁.coeff i|
  let B : ℝ := max 2 (C0 + C1 + 2)
  refine ⟨B, by positivity, fun t ht0 ht1 x hx => ?_⟩
  let ft := Polynomial.C (1 - t) * f₀ + Polynomial.C t * f₁
  have hfm := monic_convex_comb hf₀_mon hf₀_deg hf₁_mon hf₁_deg t
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := by linarith
  have hx_c : C0 + C1 + 2 ≤ x := le_trans (le_max_right _ _) hx
  have hsum_eq : ft.eval x = x ^ d + ∑ i ∈ Finset.range d, ft.coeff i * x ^ i := by
    rw [Polynomial.eval_eq_sum_range' (show ft.natDegree < d + 1 by rw [hfm.2]; omega),
      Finset.sum_range_succ, add_comm]
    have hc : ft.coeff d = 1 := by rw [← hfm.2]; exact hfm.1.leadingCoeff
    rw [hc, one_mul]
  have hcoeff_bd : ∑ i ∈ Finset.range d, |ft.coeff i| ≤ C0 + C1 := by
    calc
      ∑ i ∈ Finset.range d, |ft.coeff i|
          = ∑ i ∈ Finset.range d, |(1 - t) * f₀.coeff i + t * f₁.coeff i| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [ft, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      _ ≤ ∑ i ∈ Finset.range d, (|1 - t| * |f₀.coeff i| + |t| * |f₁.coeff i|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc
              |(1 - t) * f₀.coeff i + t * f₁.coeff i|
                  ≤ |(1 - t) * f₀.coeff i| + |t * f₁.coeff i| := abs_add_le _ _
              _ = |1 - t| * |f₀.coeff i| + |t| * |f₁.coeff i| := by rw [abs_mul, abs_mul]
      _ ≤ ∑ i ∈ Finset.range d, (|f₀.coeff i| + |f₁.coeff i|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1t : |1 - t| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
            have ht : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
            nlinarith [abs_nonneg (f₀.coeff i), abs_nonneg (f₁.coeff i)]
      _ = C0 + C1 := Finset.sum_add_distrib
  cases d with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero] at hsum_eq
      linarith
  | succ k =>
      have habs : |∑ i ∈ Finset.range (k + 1), ft.coeff i * x ^ i| ≤ (C0 + C1) * x ^ k := by
        calc
          |∑ i ∈ Finset.range (k + 1), ft.coeff i * x ^ i|
              ≤ ∑ i ∈ Finset.range (k + 1), |ft.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range (k + 1), |ft.coeff i| * x ^ k := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [abs_mul, abs_pow, abs_of_pos hx_pos]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hik) (abs_nonneg _)
          _ = (∑ i ∈ Finset.range (k + 1), |ft.coeff i|) * x ^ k := (Finset.sum_mul _ _ _).symm
          _ ≤ (C0 + C1) * x ^ k := mul_le_mul_of_nonneg_right hcoeff_bd (by positivity)
      have hge : -((C0 + C1) * x ^ k) ≤ ∑ i ∈ Finset.range (k + 1), ft.coeff i * x ^ i :=
        (abs_le.mp habs).1
      have hxd : x ^ (k + 1) = x * x ^ k := by rw [pow_succ']
      have hxk_ge1 : 1 ≤ x ^ k := one_le_pow₀ (by linarith)
      have hdiff : 1 ≤ (x - (C0 + C1)) * x ^ k := by
        have h2 : 2 ≤ x - (C0 + C1) := by linarith
        nlinarith
      rw [hsum_eq, hxd]
      linarith

private theorem realStable_convex_maxRoot_aux :
    ∀ (d : Nat) (f₀ f₁ : Polynomial ℝ),
      f₀.Monic → f₀.natDegree = d → f₁.Monic → f₁.natDegree = d →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (Polynomial.C (1 - t) * f₀ + Polynomial.C t * f₁).Splits) →
      ∀ {θ : ℝ}, 0 < θ → θ < 1 → ∀ lam : ℝ,
        (∀ x : ℝ, lam < x → (Polynomial.C (1 - θ) * f₀ + Polynomial.C θ * f₁).eval x > 0) →
        (∀ x : ℝ, lam < x → 0 < f₀.eval x) ∨ (∀ x : ℝ, lam < x → 0 < f₁.eval x) := by
  intro d
  induction d with
  | zero =>
      intro f₀ f₁ hf0m hf0d _ _ _ θ _ _ _ _
      left
      intro x _
      have h0 : f₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf0m hf0d
      simp [h0]
  | succ n ih =>
      intro f₀ f₁ hf0m hf0d hf1m hf1d hsplits θ hθ0 hθ1 lam hhalf_pos
      let fhalf : Polynomial ℝ := Polynomial.C (1 - θ) * f₀ + Polynomial.C θ * f₁
      have hhalf_ge : 0 ≤ fhalf.eval lam := by
        have ht : Filter.Tendsto (fun x => fhalf.eval x) (nhdsWithin lam (Set.Ioi lam))
            (nhds (fhalf.eval lam)) :=
          fhalf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto ht ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact le_of_lt (hhalf_pos x hx)
      by_cases hboth0 : f₀.eval lam = 0 ∧ f₁.eval lam = 0
      · obtain ⟨g₀, hg₀⟩ := Polynomial.dvd_iff_isRoot.mpr hboth0.1
        obtain ⟨g₁, hg₁⟩ := Polynomial.dvd_iff_isRoot.mpr hboth0.2
        have hlin_ne : (Polynomial.X - Polynomial.C lam) ≠ 0 := Polynomial.X_sub_C_ne_zero lam
        have hlin_mon : (Polynomial.X - Polynomial.C lam).Monic := Polynomial.monic_X_sub_C lam
        have hg0_mon : g₀.Monic := by rw [hg₀] at hf0m; exact hlin_mon.of_mul_monic_left hf0m
        have hg1_mon : g₁.Monic := by rw [hg₁] at hf1m; exact hlin_mon.of_mul_monic_left hf1m
        have hg0_deg : g₀.natDegree = n := by
          have := congrArg Polynomial.natDegree hg₀
          rw [hf0d, Polynomial.natDegree_mul hlin_ne hg0_mon.ne_zero, Polynomial.natDegree_X_sub_C] at this
          omega
        have hg1_deg : g₁.natDegree = n := by
          have := congrArg Polynomial.natDegree hg₁
          rw [hf1d, Polynomial.natDegree_mul hlin_ne hg1_mon.ne_zero, Polynomial.natDegree_X_sub_C] at this
          omega
        have hgsplits : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
            (Polynomial.C (1 - t) * g₀ + Polynomial.C t * g₁).Splits := by
          intro t ht0 ht1
          have hmul : Polynomial.C (1 - t) * f₀ + Polynomial.C t * f₁ =
              (Polynomial.X - Polynomial.C lam) * (Polynomial.C (1 - t) * g₀ + Polynomial.C t * g₁) := by
            rw [hg₀, hg₁]; ring
          have hs := hsplits t ht0 ht1
          rw [hmul] at hs
          exact (Polynomial.splits_mul_iff_right hlin_ne (Polynomial.Splits.X_sub_C lam)).mp hs
        have hghalf : ∀ x : ℝ, lam < x →
            (Polynomial.C (1 - θ) * g₀ + Polynomial.C θ * g₁).eval x > 0 := by
          intro x hx
          have hmul : fhalf.eval x = (x - lam) *
              (Polynomial.C (1 - θ) * g₀ + Polynomial.C θ * g₁).eval x := by
            dsimp only [fhalf]; rw [hg₀, hg₁]; simp; ring
          have hp := hhalf_pos x hx
          rw [hmul] at hp
          exact (mul_pos_iff_of_pos_left (sub_pos.mpr hx)).mp hp
        rcases ih g₀ g₁ hg0_mon hg0_deg hg1_mon hg1_deg hgsplits hθ0 hθ1 lam hghalf with
          hg0_pos | hg1_pos
        · left; intro x hx; rw [hg₀, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]; exact mul_pos (sub_pos.mpr hx) (hg0_pos x hx)
        · right; intro x hx; rw [hg₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C]; exact mul_pos (sub_pos.mpr hx) (hg1_pos x hx)
      · have h_one_pos : 0 < f₁.eval lam ∨ 0 < f₀.eval lam := by
          have hsum : 0 ≤ (1 - θ) * f₀.eval lam + θ * f₁.eval lam := by
            have hev : fhalf.eval lam = (1 - θ) * f₀.eval lam + θ * f₁.eval lam := by
              dsimp only [fhalf]; simp
            linarith
          by_cases h1 : 0 < f₁.eval lam
          · exact Or.inl h1
          · right
            by_contra h0
            have h1_le : f₁.eval lam ≤ 0 := le_of_not_gt h1
            have h0_le : f₀.eval lam ≤ 0 := le_of_not_gt h0
            have hm0 : (1 - θ) * f₀.eval lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0_le
            have hm1 : θ * f₁.eval lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h1_le
            have hf0_0 : f₀.eval lam = 0 := by nlinarith
            have hf1_0 : f₁.eval lam = 0 := by nlinarith
            exact hboth0 ⟨hf0_0, hf1_0⟩
        have hclopen : ∀ (g₀ g₁ : Polynomial ℝ) (θ' : ℝ), 0 < θ' → θ' < 1 →
            g₀.Monic → g₀.natDegree = n + 1 → g₁.Monic → g₁.natDegree = n + 1 →
            (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (Polynomial.C (1 - t) * g₀ + Polynomial.C t * g₁).Splits) →
            (∀ x : ℝ, lam < x → (Polynomial.C (1 - θ') * g₀ + Polynomial.C θ' * g₁).eval x > 0) →
            0 < g₁.eval lam → ∀ x : ℝ, lam < x → 0 < g₁.eval x := by
          intro g₀ g₁ θ' hθ'0 hθ'1 hg0m hg0d hg1m hg1d hgsplits hghalf hg1_lam
          let ft : ℝ → Polynomial ℝ := fun t => Polynomial.C (1 - t) * g₀ + Polynomial.C t * g₁
          have hft_half : ft θ' =
              Polynomial.C (1 - θ') * g₀ + Polynomial.C θ' * g₁ := by
            dsimp only [ft]
          obtain ⟨B, hB_pos, hB_tail⟩ := uniform_monic_convex_pos_tail hg0m hg0d hg1m hg1d
          let Bmax : ℝ := max (lam + 1) B
          have hBmax_gt : lam < Bmax := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have hBmax_tail : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : ℝ, Bmax ≤ x → 1 ≤ (ft t).eval x :=
            fun t ht0 ht1 x hx => hB_tail t ht0 ht1 x (le_trans (le_max_right _ _) hx)
          have hdiff_bdd : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Set.Icc lam Bmax, |(g₁ - g₀).eval x| ≤ M := by
            have hcomp : IsCompact (Set.Icc lam Bmax) := isCompact_Icc
            have hcont : ContinuousOn (fun x => |(g₁ - g₀).eval x|) (Set.Icc lam Bmax) :=
              ((g₁ - g₀).continuous.abs).continuousOn
            obtain ⟨xm, _, hxm⟩ := hcomp.exists_isMaxOn ⟨lam, le_rfl, le_of_lt hBmax_gt⟩ hcont
            exact ⟨max 1 |(g₁ - g₀).eval xm|, by positivity, fun x hx => le_trans (hxm hx) (le_max_right _ _)⟩
          obtain ⟨M, hM_pos, hM_bd⟩ := hdiff_bdd
          let U : Set ℝ := { t ∈ Set.Icc θ' 1 | ∀ x : ℝ, lam < x → 0 < (ft t).eval x }
          have h1mθ' : 0 < 1 - θ' := sub_pos.mpr hθ'1
          have hft_lam_pos : ∀ t : ℝ, θ' < t → t ≤ 1 → 0 < (ft t).eval lam := fun t ht0 ht1 => by
            have hhalf_ge' : 0 ≤ (ft θ').eval lam := by
              have ht : Filter.Tendsto (fun x => (ft θ').eval x)
                  (nhdsWithin lam (Set.Ioi lam)) (nhds ((ft θ').eval lam)) :=
                (ft θ').continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
              exact ge_of_tendsto ht (by
                filter_upwards [self_mem_nhdsWithin] with x hx
                rw [hft_half]; exact le_of_lt (hghalf x hx))
            have hev : (1 - θ') * (ft t).eval lam =
                (t - θ') * g₁.eval lam + (1 - t) * (ft θ').eval lam := by
              simp only [ft, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
            have h1 : 0 < (t - θ') * g₁.eval lam := mul_pos (by linarith) hg1_lam
            have h2 : 0 ≤ (1 - t) * (ft θ').eval lam := mul_nonneg (by linarith) hhalf_ge'
            nlinarith
          have hright_nhd_set : ∃ t₁ : ℝ, θ' < t₁ ∧ t₁ < 1 ∧
              ∀ s : ℝ, θ' < s → s ≤ t₁ → s ∈ U := by
            have hg1_nhd : ∃ r : ℝ, 0 < r ∧ lam + r < Bmax ∧
                ∀ x ∈ Set.Icc lam (lam + r), 0 < g₁.eval x := by
              have hcont : ContinuousAt (fun x => g₁.eval x) lam := g₁.continuous.continuousAt
              rw [Metric.continuousAt_iff] at hcont
              obtain ⟨δ0, hδ0_pos, hδ0⟩ := hcont (g₁.eval lam / 2) (by linarith)
              let r := min (δ0 / 2) ((Bmax - lam) / 2)
              refine ⟨r, by positivity, by have : r ≤ (Bmax - lam) / 2 := min_le_right _ _; linarith,
                fun x hx => ?_⟩
              have hdist : dist x lam < δ0 := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
                have hr1 : r ≤ δ0 / 2 := min_le_left _ _
                linarith [hx.2]
              have hd := hδ0 hdist
              rw [Real.dist_eq] at hd
              linarith [(abs_lt.mp hd).1]
            obtain ⟨r, hr_pos, hr_lt_B, hg1_Icc⟩ := hg1_nhd
            have hcomp2 : IsCompact (Set.Icc (lam + r) Bmax) := isCompact_Icc
            have hcont2 : ContinuousOn (fun x => (ft θ').eval x) (Set.Icc (lam + r) Bmax) :=
              (ft θ').continuous.continuousOn
            obtain ⟨xm, hxm_mem, hxm_min⟩ :=
              hcomp2.exists_isMinOn ⟨lam + r, le_rfl, le_of_lt hr_lt_B⟩ hcont2
            have hm0_pos : 0 < (ft θ').eval xm := by
              rw [hft_half]; exact hghalf xm (by linarith [hxm_mem.1])
            let m0 := (ft θ').eval xm
            let δ := min ((1 - θ') / 2) (m0 / (2 * M))
            have hδ_pos : 0 < δ := by positivity
            let t₁ : ℝ := θ' + δ
            have hδ_le : δ ≤ (1 - θ') / 2 := min_le_left _ _
            refine ⟨t₁, by dsimp only [t₁]; linarith, by dsimp only [t₁]; linarith,
              fun s hs_gt hs_le => ?_⟩
            have hs_lt1 : s < 1 := lt_of_le_of_lt hs_le (by dsimp only [t₁]; linarith)
            refine ⟨⟨by linarith, le_of_lt hs_lt1⟩, fun x hx => ?_⟩
            by_cases hx_r : x ≤ lam + r
            · have hev : (1 - θ') * (ft s).eval x =
                  (1 - s) * (ft θ').eval x + (s - θ') * g₁.eval x := by
                simp only [ft, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
              have hhalfx : 0 < (ft θ').eval x := by rw [hft_half]; exact hghalf x hx
              have hg1x := hg1_Icc x ⟨le_of_lt hx, hx_r⟩
              have hpos1 : 0 < (1 - s) * (ft θ').eval x := mul_pos (by linarith) hhalfx
              have hpos2 : 0 ≤ (s - θ') * g₁.eval x := mul_nonneg (by linarith) (le_of_lt hg1x)
              nlinarith
            · by_cases hx_B : x ≤ Bmax
              · have hge_m0 : m0 ≤ (ft θ').eval x := hxm_min ⟨le_of_not_ge hx_r, hx_B⟩
                have hev_diff : (ft s).eval x - (ft θ').eval x =
                    (s - θ') * (g₁ - g₀).eval x := by
                  simp only [ft, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
                    Polynomial.eval_C]; ring
                have hs_sub : s - θ' ≤ δ := by dsimp only [t₁] at hs_le; linarith
                have habs_diff : |(ft s).eval x - (ft θ').eval x| ≤ δ * M := by
                  rw [hev_diff, abs_mul, abs_of_pos (by linarith : 0 < s - θ')]
                  exact mul_le_mul hs_sub (hM_bd x ⟨le_of_lt hx, hx_B⟩) (abs_nonneg _) (le_of_lt hδ_pos)
                have hδM : δ * M ≤ m0 / 2 := by
                  calc δ * M ≤ (m0 / (2 * M)) * M :=
                        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hM_pos)
                    _ = m0 / 2 := by field_simp [ne_of_gt hM_pos]
                linarith [(abs_le.mp habs_diff).1]
              · have hge1 := hBmax_tail s (by linarith) (le_of_lt hs_lt1) x (le_of_not_ge hx_B)
                linarith
          obtain ⟨t₁, ht1_half, _, hright_nhd⟩ := hright_nhd_set
          by_contra hnot_all
          let E : Set ℝ := { t : ℝ | θ' < t ∧ t ≤ 1 ∧ t ∉ U }
          have h1_not_U : (1 : ℝ) ∉ U := fun h1U => hnot_all fun x hx => by
            have h := h1U.2 x hx; simpa [ft] using h
          have hE_ne : E.Nonempty := ⟨1, hθ'1, le_rfl, h1_not_U⟩
          have hE_bdd : BddBelow E := ⟨θ', fun t ht => le_of_lt ht.1⟩
          let t₀ : ℝ := sInf E
          have ht1_le_t₀ : t₁ ≤ t₀ := le_csInf hE_ne fun t ht => by
            by_contra hlt; exact ht.2.2 (hright_nhd t ht.1 (le_of_not_ge hlt))
          have ht₀_gt_half : θ' < t₀ := lt_of_lt_of_le ht1_half ht1_le_t₀
          have ht₀_le1 : t₀ ≤ 1 := csInf_le hE_bdd ⟨hθ'1, le_rfl, h1_not_U⟩
          have hbelow_in_U : ∀ s : ℝ, θ' < s → s < t₀ → s ∈ U := fun s hs1 hs2 => by
            by_contra hs_not
            exact absurd (csInf_le hE_bdd ⟨hs1, le_trans (le_of_lt hs2) ht₀_le1, hs_not⟩)
              (not_le_of_gt hs2)
          have ht₀_in_U : t₀ ∈ U := by
            refine ⟨⟨le_of_lt ht₀_gt_half, ht₀_le1⟩, fun x hx => ?_⟩
            let seq : Nat → ℝ := fun k => t₀ - (t₀ - θ') / ((k : ℝ) + 2)
            have hseq_in : ∀ k : Nat, seq k ∈ U := fun k => by
              have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
              have hk_gt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
              have hdiv_lt : (t₀ - θ') / ((k : ℝ) + 2) < t₀ - θ' :=
                div_lt_self (by linarith) hk_gt1
              have hdiv_pos : 0 < (t₀ - θ') / ((k : ℝ) + 2) := div_pos (by linarith) hk_pos
              exact hbelow_in_U (seq k) (by dsimp only [seq]; linarith) (by dsimp only [seq]; linarith)
            have hge_pow : ∀ k : Nat, (x - lam) ^ (n + 1) ≤ (ft (seq k)).eval x := fun k => by
              have hk_mem := hseq_in k
              have hk_splits := hgsplits (seq k) (le_trans (le_of_lt hθ'0) hk_mem.1.1) hk_mem.1.2
              have hk_mon := monic_convex_comb hg0m hg0d hg1m hg1d (seq k)
              exact real_splits_prod_ge_pow hk_mon.1 hk_mon.2 hk_splits
                (fun y hy heq => absurd heq (ne_of_gt (hk_mem.2 y hy))) x hx
            have hlim_seq : Filter.Tendsto seq Filter.atTop (nhds t₀) := by
              have hdiv0 : Filter.Tendsto (fun k : Nat => (t₀ - θ') / ((k : ℝ) + 2))
                  Filter.atTop (nhds 0) :=
                tendsto_const_nhds.div_atTop
                  (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
              simpa [seq] using tendsto_const_nhds.sub hdiv0
            have hcont_t : Continuous (fun s : ℝ => (ft s).eval x) := by
              have heq_fn : (fun s : ℝ => (ft s).eval x) =
                  fun s => (1 - s) * g₀.eval x + s * g₁.eval x := by
                funext s; simp only [ft, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
              rw [heq_fn]
              exact ((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const)
            have hlim_val : Filter.Tendsto (fun k : Nat => (ft (seq k)).eval x)
                Filter.atTop (nhds ((ft t₀).eval x)) :=
              (hcont_t.continuousAt.tendsto).comp hlim_seq
            have hpow_le : (x - lam) ^ (n + 1) ≤ (ft t₀).eval x :=
              le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_val hge_pow
            have hpow_pos : 0 < (x - lam) ^ (n + 1) := pow_pos (sub_pos.mpr hx) (n + 1)
            linarith
          have hpos_Icc : ∀ x ∈ Set.Icc lam Bmax, 0 < (ft t₀).eval x := fun x hx => by
            by_cases hxl : x = lam
            · rw [hxl]; exact hft_lam_pos t₀ ht₀_gt_half ht₀_le1
            · exact ht₀_in_U.2 x (lt_of_le_of_ne hx.1 (Ne.symm hxl))
          have hcomp3 : IsCompact (Set.Icc lam Bmax) := isCompact_Icc
          have hcont3 : ContinuousOn (fun x => (ft t₀).eval x) (Set.Icc lam Bmax) :=
            (ft t₀).continuous.continuousOn
          obtain ⟨xm3, hxm3_mem, hxm3_min⟩ :=
            hcomp3.exists_isMinOn ⟨lam, le_rfl, le_of_lt hBmax_gt⟩ hcont3
          have hm3_pos : 0 < (ft t₀).eval xm3 := hpos_Icc xm3 hxm3_mem
          let m3 := (ft t₀).eval xm3
          let η : ℝ := m3 / (2 * M)
          have hη_pos : 0 < η := by positivity
          have hball_U : ∀ s : ℝ, θ' < s → s ≤ 1 → |s - t₀| < η → s ∈ U := by
            intro s hs_gt hs_le1 hs_dist
            refine ⟨⟨by linarith, hs_le1⟩, fun x hx => ?_⟩
            by_cases hx_B : x ≤ Bmax
            · have hx_Icc : x ∈ Set.Icc lam Bmax := ⟨le_of_lt hx, hx_B⟩
              have hge_m : m3 ≤ (ft t₀).eval x := hxm3_min hx_Icc
              have hev_diff : (ft s).eval x - (ft t₀).eval x = (s - t₀) * (g₁ - g₀).eval x := by
                simp only [ft, Polynomial.eval_sub, Polynomial.eval_add,
                  Polynomial.eval_mul, Polynomial.eval_C]; ring
              have habs_diff : |(ft s).eval x - (ft t₀).eval x| ≤ η * M := by
                rw [hev_diff, abs_mul]
                exact mul_le_mul (le_of_lt hs_dist) (hM_bd x hx_Icc) (abs_nonneg _) (by positivity)
              have hm2 : η * M = m3 / 2 := by dsimp only [η]; field_simp [ne_of_gt hM_pos]
              linarith [(abs_le.mp habs_diff).1]
            · have hge1 := hBmax_tail s (by linarith) hs_le1 x (le_of_not_ge hx_B)
              linarith
          obtain ⟨s_bad, hs_bad_mem, hs_bad_lt⟩ :=
            exists_lt_of_csInf_lt hE_ne (by linarith : t₀ < t₀ + η)
          have ht₀_le_s : t₀ ≤ s_bad := csInf_le hE_bdd hs_bad_mem
          have hs_dist : |s_bad - t₀| < η := by rw [abs_of_nonneg (sub_nonneg.mpr ht₀_le_s)]; linarith
          exact hs_bad_mem.2.2 (hball_U s_bad hs_bad_mem.1 hs_bad_mem.2.1 hs_dist)
        rcases h_one_pos with h1 | h0
        · right; exact hclopen f₀ f₁ θ hθ0 hθ1 hf0m hf0d hf1m hf1d hsplits hhalf_pos h1
        · left
          have hsplits' : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
              (Polynomial.C (1 - t) * f₁ + Polynomial.C t * f₀).Splits := fun t ht0 ht1 => by
            have heq : Polynomial.C (1 - t) * f₁ + Polynomial.C t * f₀ =
                Polynomial.C (1 - (1 - t)) * f₀ + Polynomial.C (1 - t) * f₁ := by
              simp only [sub_sub_cancel]; ring
            rw [heq]; exact hsplits (1 - t) (by linarith) (by linarith)
          have hhalf' : ∀ x : ℝ, lam < x →
              (Polynomial.C (1 - (1 - θ)) * f₁ + Polynomial.C (1 - θ) * f₀).eval x > 0 := by
            intro x hx
            have heq : Polynomial.C (1 - (1 - θ)) * f₁ + Polynomial.C (1 - θ) * f₀ =
                Polynomial.C (1 - θ) * f₀ + Polynomial.C θ * f₁ := by
              simp only [sub_sub_cancel]; ring
            rw [heq]; exact hhalf_pos x hx
          exact hclopen f₁ f₀ (1 - θ) (sub_pos.mpr hθ1) (sub_lt_self _ hθ0)
            hf1m hf1d hf0m hf0d hsplits' hhalf' h0

/-- **Real-Stable Convex-Segment Root Selection (`realStable_convex_maxRoot_selection`):**
For any two monic degree-`d` real polynomials `f₀, f₁` whose entire convex segment
`(1 - t) f₀ + t f₁` (`t ∈ [0, 1]`) splits over `ℝ`, if `lam` bounds all roots of `(f₀ + f₁) / 2`
from above (`∀ x > lam, ((f₀ + f₁) / 2).eval x > 0`), then at least one of `f₀` or `f₁` has all
its roots bounded by `lam`. -/
theorem realStable_convex_maxRoot_selection {d : Nat} (f₀ f₁ : Polynomial ℝ)
    (hf₀ : f₀.Monic ∧ f₀.natDegree = d) (hf₁ : f₁.Monic ∧ f₁.natDegree = d)
    (hsplits : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Polynomial.C (1 - t) * f₀ + Polynomial.C t * f₁).Splits)
    {lam : ℝ}
    (havg : ∀ x : ℝ, lam < x →
      (Polynomial.C (1 / 2 : ℝ) * f₀ + Polynomial.C (1 / 2 : ℝ) * f₁).eval x > 0) :
    (∀ x : ℝ, lam < x → 0 < f₀.eval x) ∨ (∀ x : ℝ, lam < x → 0 < f₁.eval x) := by
  have havg' : ∀ x : ℝ, lam < x →
      (Polynomial.C (1 - (1 / 2 : ℝ)) * f₀ + Polynomial.C (1 / 2 : ℝ) * f₁).eval x > 0 := by
    intro x hx; convert havg x hx using 3; norm_num
  exact realStable_convex_maxRoot_aux d f₀ f₁ hf₀.1 hf₀.2 hf₁.1 hf₁.2 hsplits
    (by norm_num) (by norm_num) lam havg'

end RankOneAndRootSelection

/-! ## Section 2: Multivariate Real Stability, `(1 - ∂_{z_i})`, & Mixed Characteristic Polynomials -/

section RealStabilityAndMixedCharPoly

-- Factor any nonzero polynomial `p` over a field `K` vanishing at `z₀` as `(X - C z₀)^k * h` (`k ≥ 1`, `h(z₀) ≠ 0`).
/-- Every nonzero polynomial `p` over a field `K` factors uniquely around `z₀` as
`(X - C z₀)^k * q` with `q.eval z₀ ≠ 0`. -/
theorem factor_root_pow {K : Type*} [Field K] {p : Polynomial K} {z₀ : K}
    (hp : p ≠ 0) (hr : p.eval z₀ = 0) :
    ∃ (k : Nat) (h : Polynomial K), 1 ≤ k ∧
      p = (Polynomial.X - Polynomial.C z₀) ^ k * h ∧ h.eval z₀ ≠ 0 := by
  suffices H : ∀ (n : Nat) (q : Polynomial K), q.natDegree ≤ n → q ≠ 0 → q.eval z₀ = 0 →
      ∃ (k : Nat) (h : Polynomial K), 1 ≤ k ∧
        q = (Polynomial.X - Polynomial.C z₀) ^ k * h ∧ h.eval z₀ ≠ 0 from
    H p.natDegree p le_rfl hp hr
  intro n
  induction n with
  | zero =>
      intro q hdeg hq0 hqr
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      rw [hC, Polynomial.eval_C] at hqr
      exact absurd (by rw [hC, hqr, map_zero]) hq0
  | succ n ih =>
      intro q hdeg hq0 hqr
      obtain ⟨r, hr_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
      have hr0 : r ≠ 0 := fun h => hq0 (by rw [hr_eq, h, mul_zero])
      have hrdeg : r.natDegree ≤ n := by
        have h1 : (Polynomial.X - Polynomial.C z₀).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C z₀
        have hlc : (Polynomial.X - Polynomial.C z₀).leadingCoeff = 1 :=
          Polynomial.leadingCoeff_X_sub_C z₀
        have hm := Polynomial.natDegree_mul' (p := Polynomial.X - Polynomial.C z₀) (q := r) (by
          rw [hlc, one_mul]; exact Polynomial.leadingCoeff_ne_zero.mpr hr0)
        rw [← hr_eq, h1] at hm
        omega
      by_cases hrr : r.eval z₀ = 0
      · obtain ⟨k, h, hk1, hre, hh⟩ := ih r hrdeg hr0 hrr
        exact ⟨k + 1, h, by omega, by rw [hr_eq, hre]; ring, hh⟩
      · exact ⟨1, r, le_rfl, by simp [hr_eq], hrr⟩

/-- Small-ball variant of `specialize_zero_preserves_uhp`: if `a ≠ 0` and `a(z) + t b(z) ≠ 0`
whenever `0 < z.im`, `0 < t.im`, and `‖t‖ < ρ`, then `a(z) ≠ 0` for all `0 < z.im`. -/
theorem specialize_zero_preserves_uhp_ball (a b : Polynomial ℂ) (ha : a ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (huhp : ∀ z t : ℂ, 0 < z.im → 0 < t.im → ‖t‖ < ρ → a.eval z + t * b.eval z ≠ 0) :
    ∀ z : ℂ, 0 < z.im → a.eval z ≠ 0 := by
  intro z₀ hz₀ ha0
  have hb0 : b.eval z₀ ≠ 0 := fun hb => by
    let t0 : ℂ := ((min (ρ / 2) 1 : ℝ) : ℂ) * Complex.I
    have ht0_im : 0 < t0.im := by dsimp only [t0]; simp; positivity
    have ht0_norm : ‖t0‖ < ρ := by
      dsimp only [t0]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        abs_of_pos (by positivity)]
      linarith [min_le_left (ρ / 2) 1]
    exact huhp z₀ t0 hz₀ ht0_im ht0_norm (by simp [ha0, hb])
  obtain ⟨k, h, hk1, ha_eq, hh0⟩ := factor_root_pow ha ha0
  let w₀ : ℂ := h.eval z₀ / b.eval z₀
  have hw₀ : w₀ ≠ 0 := div_ne_zero hh0 hb0
  let qk : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C (-Complex.I / w₀)
  have hqk_deg : qk.natDegree = k := by
    have hle : qk.natDegree ≤ k :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (Polynomial.natDegree_X_pow_le k) (by simp))
    have hc : qk.coeff k = 1 := by
      have hk0 : k ≠ 0 := by omega
      simp only [qk, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        hk0, ↓reduceIte, sub_zero]
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
  have hqk_cards : qk.roots.card = k := by
    rw [← hqk_deg]; exact (IsAlgClosed.splits qk).natDegree_eq_card_roots.symm
  obtain ⟨u, hu_mem⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by rw [hqk_cards]; omega))
  have hu_root : qk.eval u = 0 := Polynomial.isRoot_of_mem_roots hu_mem
  have huk : u ^ k = -Complex.I / w₀ := sub_eq_zero.mp (by simpa [qk] using hu_root)
  have hwu : -(u ^ k * w₀) = Complex.I := by rw [huk, div_mul_cancel₀ _ hw₀]; ring
  let g : ℝ → ℂ := fun ε => -(u ^ k * h.eval (z₀ + (ε : ℂ) * u)) / b.eval (z₀ + (ε : ℂ) * u)
  have hg0 : g 0 = Complex.I := by
    dsimp only [g]
    simpa [w₀, neg_div, mul_div_assoc] using hwu
  have hcz : Continuous (fun ε : ℝ => z₀ + (ε : ℂ) * u) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcont_z : ContinuousAt (fun ε : ℝ => z₀ + (ε : ℂ) * u) 0 := hcz.continuousAt
  have hcont_b : ContinuousAt (fun ε : ℝ => b.eval (z₀ + (ε : ℂ) * u)) 0 :=
    (b.continuous.comp hcz).continuousAt
  have hcont_g : ContinuousAt g 0 :=
    ((continuous_const.mul (h.continuous.comp hcz)).neg.continuousAt).div hcont_b (by simpa using hb0)
  have hcont_t : ContinuousAt (fun ε : ℝ => (ε : ℂ) ^ k * g ε) 0 :=
    ((Complex.continuous_ofReal.pow k).continuousAt).mul hcont_g
  rw [Metric.continuousAt_iff] at hcont_z hcont_b hcont_g hcont_t
  obtain ⟨δ₁, hδ₁, hε₁⟩ := hcont_z (z₀.im / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hε₂⟩ := hcont_b (‖b.eval z₀‖ / 2) (by positivity)
  obtain ⟨δ₃, hδ₃, hε₃⟩ := hcont_g (1 / 2) (by norm_num)
  obtain ⟨δ₄, hδ₄, hε₄⟩ := hcont_t ρ hρ
  let ε : ℝ := min δ₁ (min δ₂ (min δ₃ δ₄)) / 2
  have hε_pos : 0 < ε := by positivity
  have hd_eq : dist ε 0 = ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
  have hlt1 : ε < δ₁ := by
    have hm : min δ₁ (min δ₂ (min δ₃ δ₄)) ≤ δ₁ := min_le_left _ _
    dsimp only [ε]; linarith
  have hlt2 : ε < δ₂ := by
    have hm : min δ₁ (min δ₂ (min δ₃ δ₄)) ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
    dsimp only [ε]; linarith
  have hlt3 : ε < δ₃ := by
    have hm : min δ₁ (min δ₂ (min δ₃ δ₄)) ≤ δ₃ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    dsimp only [ε]; linarith
  have hlt4 : ε < δ₄ := by
    have hm : min δ₁ (min δ₂ (min δ₃ δ₄)) ≤ δ₄ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    dsimp only [ε]; linarith
  have hd1 := hε₁ (by rw [hd_eq]; exact hlt1)
  have hd2 := hε₂ (by rw [hd_eq]; exact hlt2)
  have hd3 := hε₃ (by rw [hd_eq]; exact hlt3)
  have hd4 := hε₄ (by rw [hd_eq]; exact hlt4)
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_pow (by omega : k ≠ 0)] at hd1 hd2 hd4
  have hz_im : 0 < (z₀ + (ε : ℂ) * u).im := by
    have him : |((z₀ + (ε : ℂ) * u) - z₀).im| ≤ ‖(z₀ + (ε : ℂ) * u) - z₀‖ :=
      Complex.abs_im_le_norm _
    rw [← Complex.dist_eq] at him
    have hlt := (abs_lt.mp (lt_of_le_of_lt him hd1)).1
    simp only [Complex.sub_im] at hlt
    linarith
  have hb_ne : b.eval (z₀ + (ε : ℂ) * u) ≠ 0 := by
    intro hbz
    rw [hbz, dist_zero_left] at hd2
    linarith [norm_pos_iff.mpr hb0]
  have hg_im : 0 < (g ε).im := by
    rw [hg0] at hd3
    have him : |(g ε - Complex.I).im| ≤ ‖g ε - Complex.I‖ := Complex.abs_im_le_norm _
    rw [← Complex.dist_eq] at him
    have hlt := (abs_lt.mp (lt_of_le_of_lt him hd3)).1
    simp only [Complex.sub_im, Complex.I_im] at hlt
    linarith
  let z : ℂ := z₀ + (ε : ℂ) * u
  let t : ℂ := (ε : ℂ) ^ k * g ε
  have ht_im : 0 < t.im := by
    have hpow : ((ε : ℂ) ^ k) = ((ε ^ k : ℝ) : ℂ) := by push_cast; rfl
    simp only [t, hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (pow_pos hε_pos k) hg_im
  have ht_norm : ‖t‖ < ρ := by simpa [t, dist_zero_right] using hd4
  have hev0 : a.eval z + t * b.eval z = 0 := by
    have ha_val : a.eval z = (ε : ℂ) ^ k * (u ^ k * h.eval z) := by
      rw [ha_eq]; simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, z, add_sub_cancel_left, mul_pow]
      ring
    rw [ha_val]
    dsimp only [t, g]
    field_simp [hb_ne]
    ring
  exact huhp z t hz_im ht_im ht_norm hev0

/-- Setting an affine-in-`t` real-stable variable `t = 0` preserves UHP nonvanishing (`a ≠ 0`). -/
theorem specialize_zero_preserves_uhp (a b : Polynomial ℂ) (ha : a ≠ 0)
    (huhp : ∀ z t : ℂ, 0 < z.im → 0 < t.im → a.eval z + t * b.eval z ≠ 0) :
    ∀ z : ℂ, 0 < z.im → a.eval z ≠ 0 :=
  specialize_zero_preserves_uhp_ball a b ha one_pos (fun z t hz ht _ => huhp z t hz ht)

private theorem monic_natDegree_affine_comb {n : Nat} (g₀ g₁ : Polynomial ℂ) (a : ℂ)
    (hg₀ : g₀.Monic ∧ g₀.natDegree = n) (hg₁ : g₁.Monic ∧ g₁.natDegree = n) :
    (Polynomial.C a * g₀ + Polynomial.C (1 - a) * g₁).Monic ∧
      (Polynomial.C a * g₀ + Polynomial.C (1 - a) * g₁).natDegree = n := by
  have hle : (Polynomial.C a * g₀ + Polynomial.C (1 - a) * g₁).natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hg₀.2)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hg₁.2)
  have hc : (Polynomial.C a * g₀ + Polynomial.C (1 - a) * g₁).coeff n = 1 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hc0 : g₀.coeff n = 1 := hg₀.2 ▸ hg₀.1.coeff_natDegree
    have hc1 : g₁.coeff n = 1 := hg₁.2 ▸ hg₁.1.coeff_natDegree
    rw [hc0, hc1]; ring
  have hnd : (Polynomial.C a * g₀ + Polynomial.C (1 - a) * g₁).natDegree = n :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd]; exact hc, hnd⟩

/-- The reciprocal of a complex number in the open upper half-plane has negative imaginary part. -/
theorem complex_inv_im_neg {w : ℂ} (hw : 0 < w.im) : (w⁻¹).im < 0 := by
  have him : (w⁻¹).im = -w.im / (w.re ^ 2 + w.im ^ 2) := by
    rw [Complex.inv_im]; simp [Complex.normSq, sq]
  rw [him]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hw) (by positivity)

/-- Multivariate upper half-plane stability (`IsMvRealStable`): `P` never vanishes on `(UHP)^M`. -/
def IsMvRealStable {M : Nat} (P : (Fin M → ℂ) → ℂ) : Prop :=
  ∀ z : Fin M → ℂ, (∀ i : Fin M, 0 < (z i).im) → P z ≠ 0

/-- Parametric rank-1 determinant polynomial `(H - ∑ t_i v_i v_iᵀ).charpoly` in `ℂ[X]`. -/
noncomputable def detSignedVecsPoly {n M : Nat} (H : Matrix (Fin n) (Fin n) ℝ)
    (vecs : Fin M → Fin n → ℝ) (t : Fin M → ℂ) : Polynomial ℂ :=
  (H.map (algebraMap ℝ ℂ) -
    ∑ i : Fin M, t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ)).charpoly

/-- **Hermitian + PSD Rank-1 Pencil UHP Stability (`detSignedVecsPoly_uhp`):**
For any Hermitian `H` and real vectors `vecs`, `det(z I - H + ∑ t_i v_i v_iᵀ) ≠ 0` whenever
`0 < z.im` and `0 < (t i).im` for all `i`. -/
theorem detSignedVecsPoly_uhp {n M : Nat} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (vecs : Fin M → Fin n → ℝ)
    (z : ℂ) (t : Fin M → ℂ) (hz : 0 < z.im) (ht : ∀ i : Fin M, 0 < (t i).im) :
    (detSignedVecsPoly H vecs t).eval z ≠ 0 := by
  let A : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.scalar (Fin n) z - H.map (algebraMap ℝ ℂ) +
      ∑ i : Fin M, t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ)
  have hev : (detSignedVecsPoly H vecs t).eval z = A.det := by
    dsimp only [detSignedVecsPoly, A]
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [hev]
  intro hdet
  have hnot_inj : ¬ Function.Injective A.mulVec := fun hinj =>
    (Matrix.isUnit_iff_isUnit_det A |>.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet
  obtain ⟨u, v, huv_eq, huv_ne⟩ := by simpa [Function.Injective] using hnot_inj
  let w : Fin n → ℂ := u - v
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv_ne
  have hAw : A *ᵥ w = 0 := by dsimp only [w]; rw [Matrix.mulVec_sub, huv_eq, sub_self]
  have hq0 : star w ⬝ᵥ (A *ᵥ w) = 0 := by rw [hAw, dotProduct_zero]
  have hz_term : (star w ⬝ᵥ (Matrix.scalar (Fin n) z *ᵥ w)).im =
      z.im * ∑ j : Fin n, ((w j).re ^ 2 + (w j).im ^ 2) := by
    have hmul : Matrix.scalar (Fin n) z *ᵥ w = fun j => z * w j := by
      ext j; simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [hmul, dotProduct]
    have hsum : (∑ j : Fin n, star w j * (z * w j)) =
        z * ((∑ j : Fin n, ((w j).re ^ 2 + (w j).im ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      apply Complex.ext <;> simp [sq] <;> ring
    rw [hsum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hH_symm : ∀ j i, H j i = H i j := fun j i => by
    have := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply, star_trivial] using this.symm
  have hH_im : (star w ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ w)).im = 0 := by
    let Q := star w ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ w)
    have hstar : star Q = Q := by
      simp only [Q, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_sum, star_mul,
        Matrix.map_apply, Complex.coe_algebraMap, Complex.star_def, Complex.conj_ofReal]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_conj (w i), hH_symm j i]; ring
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hv_im : ∀ i : Fin M,
      0 ≤ (star w ⬝ᵥ ((t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ)) *ᵥ w)).im := fun i => by
    let S : ℂ := ∑ j : Fin n, (vecs i j : ℂ) * w j
    have hquad : star w ⬝ᵥ ((t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ)) *ᵥ w) =
        t i * ((S.re ^ 2 + S.im ^ 2 : ℝ) : ℂ) := by
      have hLHS : star w ⬝ᵥ ((t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ)) *ᵥ w) =
          t i * ((∑ a : Fin n, (vecs i a : ℂ) * star w a) * ∑ b : Fin n, (vecs i b : ℂ) * w b) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply, rankOneVec,
          Matrix.of_apply, Complex.coe_algebraMap, smul_eq_mul, Pi.star_apply]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by push_cast; ring
      have hconj : (∑ a : Fin n, (vecs i a : ℂ) * star w a) = star S := by
        simp only [S, Pi.star_apply, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
          mul_comm]
      have hmul_ss : star S * S = ((S.re ^ 2 + S.im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [Complex.mul_re, sq]
        · rw [Complex.ofReal_im, Complex.mul_im]; simp; ring
      rw [hLHS, hconj, hmul_ss]
    rw [hquad, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact mul_nonneg (le_of_lt (ht i)) (by positivity)
  have hfin_im : ∀ (S : Finset (Fin M)) (g : Fin M → ℂ), (∑ i ∈ S, g i).im = ∑ i ∈ S, (g i).im := by
    intro S g
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]
  have hsum_im : (star w ⬝ᵥ (A *ᵥ w)).im =
      (star w ⬝ᵥ (Matrix.scalar (Fin n) z *ᵥ w)).im -
        (star w ⬝ᵥ ((H.map (algebraMap ℝ ℂ)) *ᵥ w)).im +
        ∑ i : Fin M, (star w ⬝ᵥ ((t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ)) *ᵥ w)).im := by
    have hsplit : A *ᵥ w = Matrix.scalar (Fin n) z *ᵥ w - (H.map (algebraMap ℝ ℂ)) *ᵥ w +
        ∑ i : Fin M, (t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ)) *ᵥ w := by
      simp only [A, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec]
    rw [hsplit, dotProduct_add, dotProduct_sub, dotProduct_sum, Complex.add_im, Complex.sub_im,
      hfin_im Finset.univ _]
  have hw_pos : 0 < ∑ j : Fin n, ((w j).re ^ 2 + (w j).im ^ 2) := by
    have hne0 : ∃ j₀ : Fin n, w j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hne0
    have hj0_pos : 0 < (w j₀).re ^ 2 + (w j₀).im ^ 2 := by
      by_contra hle
      have hre : (w j₀).re = 0 := by nlinarith [sq_nonneg (w j₀).re, sq_nonneg (w j₀).im]
      have him : (w j₀).im = 0 := by nlinarith [sq_nonneg (w j₀).re, sq_nonneg (w j₀).im]
      exact hj₀ (Complex.ext hre him)
    exact lt_of_lt_of_le hj0_pos
      (Finset.single_le_sum (f := fun j : Fin n => (w j).re ^ 2 + (w j).im ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ j₀))
  have h0_im := congrArg Complex.im hq0
  rw [Complex.zero_im, hsum_im, hz_term, hH_im, sub_zero] at h0_im
  have hsum_nn : 0 ≤ ∑ i : Fin M,
      (star w ⬝ᵥ ((t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ)) *ᵥ w)).im :=
    Finset.sum_nonneg fun i _ => hv_im i
  have hpos : 0 < z.im * ∑ j : Fin n, ((w j).re ^ 2 + (w j).im ^ 2) := mul_pos hz hw_pos
  linarith

/-- Multiaffine parametric polynomial family of uniform degree `n`. -/
def IsMultiaffinePoly {M : Nat} (n : Nat) (F : (Fin M → ℂ) → Polynomial ℂ) : Prop :=
  (∀ t, (F t).Monic ∧ (F t).natDegree = n) ∧
  (∀ t k a, F (Function.update t k a) =
    F (Function.update t k 0) + Polynomial.C a * (F (Function.update t k 1) - F (Function.update t k 0)))

/-- Complex UHP nonvanishing family property `∀ z t, 0 < z.im → (∀ k, 0 < (t k).im) → F t z ≠ 0`. -/
def IsUHPStableFamily {M : Nat} (F : (Fin M → ℂ) → Polynomial ℂ) : Prop :=
  ∀ z (t : Fin M → ℂ), 0 < z.im → (∀ k : Fin M, 0 < (t k).im) → (F t).eval z ≠ 0

/-- `detSignedVecsPoly H vecs` is multiaffine of exact degree `n`. -/
theorem detSignedVecsPoly_multiaffine {n M : Nat} (H : Matrix (Fin n) (Fin n) ℝ)
    (vecs : Fin M → Fin n → ℝ) :
    IsMultiaffinePoly n (detSignedVecsPoly H vecs) := by
  refine ⟨fun t => ⟨Matrix.charpoly_monic _, ?_⟩, fun t k a => ?_⟩
  · dsimp only [detSignedVecsPoly]
    simp
  · refine Polynomial.funext fun z => ?_
    let B : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.scalar (Fin n) z - H.map (algebraMap ℝ ℂ) +
        ∑ i ∈ Finset.univ.erase k, t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ)
    let vℂ : Fin n → ℂ := fun j => (vecs k j : ℂ)
    have hrk : (rankOneVec (vecs k)).map (algebraMap ℝ ℂ) = rankOneVec vℂ := by
      ext a b; simp [rankOneVec, vℂ]
    have hB_eval : ∀ c : ℂ, (detSignedVecsPoly H vecs (Function.update t k c)).eval z =
        (B + c • rankOneVec vℂ).det := fun c => by
      simp only [detSignedVecsPoly, Matrix.eval_charpoly]
      congr 1
      have hsum : ∑ i : Fin M, Function.update t k c i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ) =
          c • rankOneVec vℂ +
            ∑ i ∈ Finset.univ.erase k, t i • (rankOneVec (vecs i)).map (algebraMap ℝ ℂ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self, hrk]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hsum]
      ext a b
      simp only [B, Matrix.sub_apply, Matrix.add_apply]
      ring
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      hB_eval a, hB_eval 0, hB_eval 1, zero_smul, add_zero, one_smul]
    exact det_add_rankOne_linear B vℂ a

/-- **Non-Monic Multiaffine UHP Specialization (`eval_zero_uhp_of_multiaffine_ne_zero`):**
Any multiaffine scalar family `F : (Fin M → ℂ) → Polynomial ℂ` (not identically `0` at `(0, …, 0)`) that
never vanishes on `(UHP)^M` satisfies `(F 0).eval z ≠ 0` for all `0 < z.im`. -/
theorem eval_zero_uhp_of_multiaffine_ne_zero {M : Nat} (F : (Fin M → ℂ) → Polynomial ℂ)
    (haff : ∀ t k a, F (Function.update t k a) =
      F (Function.update t k 0) + Polynomial.C a * (F (Function.update t k 1) - F (Function.update t k 0)))
    (hU : IsUHPStableFamily F) (hF0 : F 0 ≠ 0) :
    ∀ z : ℂ, 0 < z.im → (F 0).eval z ≠ 0 := by
  have hcont_t : ∀ w : ℂ, Continuous (fun t : Fin M → ℂ => (F t).eval w) := by
    intro w
    have hK_cont : ∀ (K : Nat) (hKM : K ≤ M),
        ∀ (tfix : Fin M → ℂ),
        Continuous (fun t : Fin M → ℂ =>
          (F (fun i => if i.1 < K then t i else tfix i)).eval w) := by
      intro K
      induction K with
      | zero =>
          intro _ tfix
          simp only [Nat.not_lt_zero, ↓reduceIte]
          exact continuous_const
      | succ K ih =>
          intro hKM tfix
          let k₀ : Fin M := ⟨K, hKM⟩
          have heq0 : ∀ t : Fin M → ℂ,
              (fun i : Fin M => if i.1 < K + 1 then t i else tfix i) =
              Function.update (fun i : Fin M => if i.1 < K then t i else tfix i) k₀ (t k₀) := by
            intro t; ext i
            by_cases hik : i = k₀
            · subst hik; simp [k₀]
            · rw [Function.update_of_ne hik]
              have hne : i.1 ≠ K := fun h => hik (Fin.ext h)
              by_cases hlt : i.1 < K <;> simp [hlt, show i.1 < K + 1 ↔ i.1 < K by omega]
          have hsplit_ev : (fun t : Fin M → ℂ =>
              (F (fun i => if i.1 < K + 1 then t i else tfix i)).eval w) =
              fun t =>
                (F (Function.update (fun i => if i.1 < K then t i else tfix i) k₀ 0)).eval w +
                t k₀ *
                  ((F (Function.update (fun i => if i.1 < K then t i else tfix i) k₀ 1)).eval w -
                   (F (Function.update (fun i => if i.1 < K then t i else tfix i) k₀ 0)).eval w) := by
            funext t
            rw [heq0 t, haff]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C]
          rw [hsplit_ev]
          have hc0 := ih (Nat.le_of_succ_le hKM) (Function.update tfix k₀ 0)
          have hc1 := ih (Nat.le_of_succ_le hKM) (Function.update tfix k₀ 1)
          have hu0 : ∀ t : Fin M → ℂ,
              (F (Function.update (fun i => if i.1 < K then t i else tfix i) k₀ 0)).eval w =
              (F (fun i => if i.1 < K then t i else Function.update tfix k₀ 0 i)).eval w := fun t => by
            congr 2; ext i
            by_cases hik : i = k₀
            · subst hik; simp [k₀]
            · rw [Function.update_of_ne hik, Function.update_of_ne hik]
          have hu1 : ∀ t : Fin M → ℂ,
              (F (Function.update (fun i => if i.1 < K then t i else tfix i) k₀ 1)).eval w =
              (F (fun i => if i.1 < K then t i else Function.update tfix k₀ 1 i)).eval w := fun t => by
            congr 2; ext i
            by_cases hik : i = k₀
            · subst hik; simp [k₀]
            · rw [Function.update_of_ne hik, Function.update_of_ne hik]
          simp only [hu0, hu1]
          exact hc0.add ((continuous_apply k₀).mul (hc1.sub hc0))
    simpa using hK_cont M le_rfl 0
  have hex_w : ∃ w₀ : ℂ, (F 0).eval w₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hpoly0 : F 0 = 0 := Polynomial.funext fun w => by simp [hall w]
    exact hF0 hpoly0
  obtain ⟨w₀, hw₀⟩ := hex_w
  have hcont0 : ContinuousAt (fun t : Fin M → ℂ => (F t).eval w₀) 0 := (hcont_t w₀).continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨ρ, hρ_pos, hρ⟩ := hcont0 (‖(F 0).eval w₀‖ / 2) (by positivity)
  have hball_ne : ∀ t : Fin M → ℂ, (∀ k : Fin M, ‖t k‖ < ρ) → F t ≠ 0 := fun t ht => by
    have hdist : dist t 0 < ρ := by
      rw [dist_pi_lt_iff hρ_pos]
      intro k; simpa [dist_zero_right] using ht k
    have hd := hρ hdist
    intro hFt0
    rw [hFt0, Polynomial.eval_zero, dist_zero_left] at hd
    linarith [norm_pos_iff.mpr hw₀]
  have hK : ∀ K : Nat, K ≤ M → ∀ z (t : Fin M → ℂ), 0 < z.im →
      (∀ k : Fin M, K ≤ k.1 → 0 < (t k).im ∧ ‖t k‖ < ρ) →
      (∀ k : Fin M, k.1 < K → t k = 0) →
      (F t).eval z ≠ 0 := by
    intro K
    induction K with
    | zero =>
        intro _ z t hz ht _
        exact hU z t hz (fun k => (ht k (Nat.zero_le _)).1)
    | succ K ih =>
        intro hKM z t hz ht_ge ht_lt
        let k₀ : Fin M := ⟨K, hKM⟩
        let a : Polynomial ℂ := F (Function.update t k₀ 0)
        let b : Polynomial ℂ := F (Function.update t k₀ 1) - F (Function.update t k₀ 0)
        have ha_ne : a ≠ 0 := hball_ne (Function.update t k₀ 0) fun k => by
          by_cases hkk : k = k₀
          · subst hkk; simp [hρ_pos]
          · rw [Function.update_of_ne hkk]
            by_cases hkK : k.1 < K
            · rw [ht_lt k (Nat.lt_succ_of_lt hkK), norm_zero]; exact hρ_pos
            · have hkge : K + 1 ≤ k.1 := by
                have hk_ne : k.1 ≠ K := fun h => hkk (Fin.ext h)
                omega
              exact (ht_ge k hkge).2
        have huhp : ∀ z' s : ℂ, 0 < z'.im → 0 < s.im → ‖s‖ < ρ →
            a.eval z' + s * b.eval z' ≠ 0 := by
          intro z' s hz' hs hsn
          have heq : a + Polynomial.C s * b = F (Function.update t k₀ s) := (haff t k₀ s).symm
          have hev : a.eval z' + s * b.eval z' = (F (Function.update t k₀ s)).eval z' := by
            rw [← heq]; simp
          rw [hev]
          refine ih (Nat.le_of_succ_le hKM) z' (Function.update t k₀ s) hz' ?_ ?_
          · intro k hk
            by_cases hkk : k = k₀
            · subst hkk; simp [hs, hsn]
            · rw [Function.update_of_ne hkk]
              exact ht_ge k (by have : k.1 ≠ K := fun h => hkk (Fin.ext h); omega)
          · intro k hk
            have hne : k ≠ k₀ := Fin.ne_of_lt hk
            rw [Function.update_of_ne hne]
            exact ht_lt k (Nat.lt_succ_of_lt hk)
        have hz_ne := specialize_zero_preserves_uhp_ball a b ha_ne hρ_pos huhp z hz
        have heq_t : Function.update t k₀ 0 = t := by
          ext k
          by_cases hkk : k = k₀
          · subst hkk; simp [ht_lt k₀ (Nat.lt_succ_self K)]
          · rw [Function.update_of_ne hkk]
        dsimp only [a] at hz_ne
        rwa [heq_t] at hz_ne
  exact fun z hz => hK M le_rfl z 0 hz (fun k hk => absurd hk (Nat.not_le_of_gt k.isLt)) (fun _ _ => rfl)

/-- Evaluating a multiaffine UHP-stable polynomial family at `t = 0` preserves UHP nonvanishing. -/
theorem eval_zero_uhp_of_multiaffine {n M : Nat} (F : (Fin M → ℂ) → Polynomial ℂ)
    (hF : IsMultiaffinePoly n F) (hU : IsUHPStableFamily F) :
    ∀ z : ℂ, 0 < z.im → (F 0).eval z ≠ 0 :=
  eval_zero_uhp_of_multiaffine_ne_zero F hF.2 hU ((hF.1 0).1).ne_zero

/-- **Borcea–Brändén Differential Operator `(1 - ∂_{z_i})` on Multiaffine Families (`oneSubPDeriv`):**
Evaluates `F t - ∂_{t_i} F(t) = F (Function.update t i (t i - 1))`. -/
noncomputable def oneSubPDeriv {M : Nat} (i : Fin M)
    (F : (Fin M → ℂ) → Polynomial ℂ) (t : Fin M → ℂ) : Polynomial ℂ :=
  F t - (F (Function.update t i 1) - F (Function.update t i 0))

/-- **Borcea–Brändén `(1 - ∂_{z_i})` Stability Preservation Theorem
(`borcea_branden_one_sub_pderiv_preserves_stability`):**
Applying `1 - ∂_{z_i}` to any multiaffine UHP-stable polynomial family `F` yields `F (t - e_i)`,
preserving both multiaffine structure (`IsMultiaffinePoly`) and UHP nonvanishing (`IsUHPStableFamily`). -/
theorem borcea_branden_one_sub_pderiv_preserves_stability {n M : Nat} (i : Fin M)
    {F : (Fin M → ℂ) → Polynomial ℂ} (hF : IsMultiaffinePoly n F) (hU : IsUHPStableFamily F) :
    (∀ t, oneSubPDeriv i F t = F (Function.update t i (t i - 1))) ∧
    IsMultiaffinePoly n (oneSubPDeriv i F) ∧
    IsUHPStableFamily (oneSubPDeriv i F) := by
  have heq_shift : ∀ t, oneSubPDeriv i F t = F (Function.update t i (t i - 1)) := fun t => by
    unfold oneSubPDeriv
    have h1 := hF.2 t i (t i)
    have h2 := hF.2 t i (t i - 1)
    rw [Function.update_eq_self] at h1
    rw [h1, h2]
    simp only [map_sub, map_one]; ring
  refine ⟨heq_shift, ⟨fun t => ?_, fun t k a => ?_⟩, fun z t hz ht => ?_⟩
  · rw [heq_shift t]; exact hF.1 _
  · rw [heq_shift, heq_shift, heq_shift]
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self, Function.update_idem]
      rw [hF.2 t k (a - 1), hF.2 t k (0 - 1), hF.2 t k (1 - 1)]
      simp only [map_sub, map_one, zero_sub, sub_self, map_zero, map_neg, zero_mul, add_zero]
      ring
    · have hcomm : ∀ x : ℂ, Function.update (Function.update t k x) i
          ((Function.update t k x) i - 1) = Function.update (Function.update t i (t i - 1)) k x :=
        fun x => by rw [Function.update_of_ne (Ne.symm hki), Function.update_comm (Ne.symm hki)]
      simp only [hcomm]
      exact hF.2 (Function.update t i (t i - 1)) k a
  · rw [heq_shift t]
    refine hU z (Function.update t i (t i - 1)) hz fun k => ?_
    by_cases hki : k = i
    · subst hki; simp [ht k]
    · rw [Function.update_of_ne hki]; exact ht k

/-- Iterated `(1 - ∂_{z_i})` operator over a list `L : List (Fin M)` applied to a multiaffine family `F`. -/
noncomputable def applyOneSubPDerivs {M : Nat} :
    List (Fin M) → ((Fin M → ℂ) → Polynomial ℂ) → (Fin M → ℂ) → Polynomial ℂ
  | [], F, t => F t
  | i :: rest, F, t => oneSubPDeriv i (applyOneSubPDerivs rest F) t

/-- **MSS '15b Rank-1 Mixed Characteristic Polynomial (`mixedCharPoly`):**
For Hermitian base matrix `H` and rank-1 PSD summands `v_0 v_0ᵀ, …, v_{m-1} v_{m-1}ᵀ`,
`μ_H[v_0 v_0ᵀ, …, v_{m-1} v_{m-1}ᵀ](x) = (∏_{i=0}^{m-1} (1 - ∂_{z_i})) det(x I - H + ∑ z_i v_i v_iᵀ)|_{z=0}`
evaluates identically to `(H + ∑ i, rankOneVec (vecs i)).charpoly`. -/
noncomputable def mixedCharPoly {n m : Nat} (H : Matrix (Fin n) (Fin n) ℝ)
    (vecs : Fin m → Fin n → ℝ) : Polynomial ℝ :=
  (H + ∑ i : Fin m, rankOneVec (vecs i)).charpoly

/-- **Real-Rootedness of the Multivariate Mixed Characteristic Polynomial (`mixedCharPoly_real_rooted`):**
For every real symmetric `H` and rank-1 vectors `v_0, …, v_{m-1} ∈ ℝ^n`, applying
`∏_{i=0}^{m-1} (1 - ∂_{z_i})` to `det(x I - H + ∑ z_i v_i v_iᵀ)` at `z = 0` yields `mixedCharPoly H vecs`,
which is monic of degree `n`, never vanishes on the upper half-plane, and splits completely over `ℝ`. -/
theorem mixedCharPoly_real_rooted {n m : Nat} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.IsHermitian) (vecs : Fin m → Fin n → ℝ) :
    (applyOneSubPDerivs (List.finRange m) (detSignedVecsPoly H vecs) 0 =
      (mixedCharPoly H vecs).map (algebraMap ℝ ℂ)) ∧
    (∀ z : ℂ, 0 < z.im →
      (applyOneSubPDerivs (List.finRange m) (detSignedVecsPoly H vecs) 0).eval z ≠ 0) ∧
    (mixedCharPoly H vecs).Splits := by
  let F := detSignedVecsPoly H vecs
  have hF_aff : IsMultiaffinePoly n F := detSignedVecsPoly_multiaffine H vecs
  have hF_uhp : IsUHPStableFamily F := fun z t hz ht => detSignedVecsPoly_uhp H hH vecs z t hz ht
  have h_all : ∀ (L : List (Fin m)), L.Nodup →
      IsMultiaffinePoly n (applyOneSubPDerivs L F) ∧
      IsUHPStableFamily (applyOneSubPDerivs L F) ∧
      ∀ t : Fin m → ℂ, applyOneSubPDerivs L F t =
        F (fun i => if i ∈ L then t i - 1 else t i) := by
    intro L
    induction L with
    | nil =>
        intro _
        refine ⟨hF_aff, hF_uhp, fun t => by simp [applyOneSubPDerivs]⟩
    | @cons a rest ih =>
        intro hnd
        have hnd' := List.nodup_cons.mp hnd
        obtain ⟨ih_aff, ih_uhp, ih_shift⟩ := ih hnd'.2
        have hbb := borcea_branden_one_sub_pderiv_preserves_stability a ih_aff ih_uhp
        refine ⟨hbb.2.1, hbb.2.2, fun t => ?_⟩
        dsimp only [applyOneSubPDerivs]
        rw [hbb.1 t, ih_shift]
        congr 1
        funext i
        by_cases hia : i = a
        · subst hia; simp [hnd'.1]
        · simp [hia]
  obtain ⟨haff, huhp, hshift⟩ := h_all (List.finRange m) (List.nodup_finRange m)
  have huhp0 := eval_zero_uhp_of_multiaffine _ haff huhp
  have heq_map : applyOneSubPDerivs (List.finRange m) F 0 =
      (mixedCharPoly H vecs).map (algebraMap ℝ ℂ) := by
    rw [hshift 0]
    dsimp only [F, detSignedVecsPoly, mixedCharPoly]
    have hmat : H.map (algebraMap ℝ ℂ) -
        ∑ i : Fin m, (if i ∈ List.finRange m then (0 : Fin m → ℂ) i - 1 else (0 : Fin m → ℂ) i) •
          (rankOneVec (vecs i)).map (algebraMap ℝ ℂ) =
        (H + ∑ i : Fin m, rankOneVec (vecs i)).map (algebraMap ℝ ℂ) := by
      ext r c
      simp only [Pi.zero_apply, List.mem_finRange, ↓reduceIte, zero_sub, neg_smul,
        Finset.sum_neg_distrib, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.sum_apply, one_smul, Matrix.map_apply, Complex.coe_algebraMap, sub_neg_eq_add]
      push_cast; rfl
    rw [hmat, Matrix.charpoly_map]
  refine ⟨heq_map, huhp0, real_splits_of_no_uhp_roots _ fun z hz => ?_⟩
  rw [← heq_map]
  exact huhp0 z hz

end RealStabilityAndMixedCharPoly

/-! ## Section 3: Simplex Interlacing Root Selection -/

section SimplexRootSelection

/-- Generalization of `realStable_convex_maxRoot_selection` to arbitrary convex weight `θ ∈ (0, 1)`. -/
theorem realStable_convex_maxRoot_selection_weight {d : Nat} (f₀ f₁ : Polynomial ℝ)
    (hf₀ : f₀.Monic ∧ f₀.natDegree = d) (hf₁ : f₁.Monic ∧ f₁.natDegree = d)
    (hsplits : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Polynomial.C (1 - t) * f₀ + Polynomial.C t * f₁).Splits)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {lam : ℝ}
    (havg : ∀ x : ℝ, lam < x →
      (Polynomial.C (1 - θ) * f₀ + Polynomial.C θ * f₁).eval x > 0) :
    (∀ x : ℝ, lam < x → 0 < f₀.eval x) ∨ (∀ x : ℝ, lam < x → 0 < f₁.eval x) :=
  realStable_convex_maxRoot_aux d f₀ f₁ hf₀.1 hf₀.2 hf₁.1 hf₁.2 hsplits hθ0 hθ1 lam havg

/-- **Finite-Simplex Interlacing Root Selection (`realStable_fin_maxRoot_selection`):**
If `f : Fin r → Polynomial ℝ` (`1 ≤ r`) are monic degree-`d` polynomials whose convex hull
splits over `ℝ` and `(1/r) ∑ j, f j` is positive above `lam`, some `f j` is positive above `lam`. -/
theorem realStable_fin_maxRoot_selection {d r : Nat} (hr : 1 ≤ r)
    (f : Fin r → Polynomial ℝ)
    (hmon : ∀ j : Fin r, (f j).Monic ∧ (f j).natDegree = d)
    (hsplits : ∀ w : Fin r → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 →
      (∑ j : Fin r, Polynomial.C (w j) * f j).Splits)
    {lam : ℝ}
    (havg : ∀ x : ℝ, lam < x →
      0 < (∑ j : Fin r, Polynomial.C ((1 : ℝ) / r) * f j).eval x) :
    ∃ j : Fin r, ∀ x : ℝ, lam < x → 0 < (f j).eval x := by
  suffices H : ∀ (k : Nat) (hk : 1 ≤ k) (g : Fin k → Polynomial ℝ),
      (∀ j, (g j).Monic ∧ (g j).natDegree = d) →
      (∀ w : Fin k → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 →
        (∑ j : Fin k, Polynomial.C (w j) * g j).Splits) →
      (∀ x : ℝ, lam < x → 0 < (∑ j : Fin k, Polynomial.C ((1 : ℝ) / k) * g j).eval x) →
      ∃ j : Fin k, ∀ x : ℝ, lam < x → 0 < (g j).eval x from
    H r hr f hmon hsplits havg
  intro k
  induction k with
  | zero => intro h0; omega
  | succ m ih =>
      intro _ g hg_mon hg_splits hg_avg
      cases m with
      | zero =>
          refine ⟨0, fun x hx => ?_⟩
          have h := hg_avg x hx
          simpa using h
      | succ n =>
          let hm1 : 1 ≤ n + 1 := by omega
          let g₀ : Polynomial ℝ := g 0
          let g₁ : Polynomial ℝ := ∑ j : Fin (n + 1), Polynomial.C ((1 : ℝ) / (n + 1)) * g j.succ
          have hg₁_mon : g₁.Monic ∧ g₁.natDegree = d := by
            have hdeg : g₁.natDegree ≤ d := by
              refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
              exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hg_mon j.succ).2.le
            have hc : g₁.coeff d = 1 := by
              simp only [g₁, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
              have heach : ∀ j : Fin (n + 1),
                  ((1 : ℝ) / ((n : ℝ) + 1)) * (g j.succ).coeff d = (1 : ℝ) / ((n : ℝ) + 1) := fun j => by
                have hc' := (hg_mon j.succ).1.coeff_natDegree
                rw [(hg_mon j.succ).2] at hc'
                rw [hc', mul_one]
              rw [Finset.sum_congr rfl fun j _ => heach j, Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
              have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
              push_cast; field_simp [hne]
            have hnd : g₁.natDegree = d :=
              le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
            exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd]; exact hc, hnd⟩
          have hseg_splits : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
              (Polynomial.C (1 - t) * g₀ + Polynomial.C t * g₁).Splits := by
            intro t ht0 ht1
            let w : Fin (n + 2) → ℝ := Fin.cases (1 - t) (fun _ => t / ((n : ℝ) + 1))
            have hw0 : ∀ j, 0 ≤ w j := fun j => by
              cases j using Fin.cases with
              | zero => simp [w]; linarith
              | succ _ => simp [w]; positivity
            have hw1 : ∑ j : Fin (n + 2), w j = 1 := by
              rw [Fin.sum_univ_succ]
              simp only [w, Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
              have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
              push_cast; field_simp [hne]; ring
            have heq : Polynomial.C (1 - t) * g₀ + Polynomial.C t * g₁ =
                ∑ j : Fin (n + 2), Polynomial.C (w j) * g j := by
              rw [Fin.sum_univ_succ]
              simp only [w, g₀, g₁, Fin.cases_zero, Fin.cases_succ, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_assoc, ← map_mul]
              congr 2; ring
            rw [heq]
            exact hg_splits w hw0 hw1
          let θ : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
          have hθ0 : 0 < θ := by dsimp only [θ]; positivity
          have hθ1 : θ < 1 := by
            dsimp only [θ]
            rw [div_lt_one (by positivity)]
            linarith
          have hθ_avg : ∀ x : ℝ, lam < x →
              0 < (Polynomial.C (1 - θ) * g₀ + Polynomial.C θ * g₁).eval x := by
            intro x hx
            have heq : Polynomial.C (1 - θ) * g₀ + Polynomial.C θ * g₁ =
                ∑ j : Fin (n + 2), Polynomial.C ((1 : ℝ) / ((n : ℝ) + 2)) * g j := by
              rw [Fin.sum_univ_succ]
              simp only [g₀, g₁, Finset.mul_sum, θ]
              have h1m : (1 - ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
                  (1 : ℝ) / ((n : ℝ) + 2) := by
                have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
                field_simp [hne]; ring
              have hm : ((n : ℝ) + 1) / ((n : ℝ) + 2) * ((1 : ℝ) / ((n : ℝ) + 1)) =
                  (1 : ℝ) / ((n : ℝ) + 2) := by
                have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
                have hne2 : ((n : ℝ) + 2) ≠ 0 := by positivity
                field_simp [hne1, hne2]
              rw [h1m]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_assoc, ← map_mul, hm]
            have heq' : (Polynomial.C (1 - θ) * g₀ + Polynomial.C θ * g₁).eval x =
                (∑ j : Fin (n + 2), Polynomial.C ((1 : ℝ) / (n + 2 : Nat)) * g j).eval x := by
              rw [heq]; push_cast; rfl
            rw [heq']
            exact hg_avg x hx
          rcases realStable_convex_maxRoot_selection_weight g₀ g₁ (hg_mon 0) hg₁_mon
              hseg_splits hθ0 hθ1 hθ_avg with hg0_pos | hg1_pos
          · exact ⟨0, hg0_pos⟩
          · have hg_sub_splits : ∀ w : Fin (n + 1) → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 →
                (∑ j : Fin (n + 1), Polynomial.C (w j) * g j.succ).Splits := by
              intro w hw0 hw1
              let w' : Fin (n + 2) → ℝ := Fin.cases 0 w
              have hw'0 : ∀ j, 0 ≤ w' j := fun j => Fin.cases le_rfl hw0 j
              have hw'1 : ∑ j, w' j = 1 := by
                rw [Fin.sum_univ_succ]; simp [w', hw1]
              have heq : ∑ j : Fin (n + 1), Polynomial.C (w j) * g j.succ =
                  ∑ j : Fin (n + 2), Polynomial.C (w' j) * g j := by
                conv_rhs => rw [Fin.sum_univ_succ]
                simp [w']
              rw [heq]
              exact hg_splits w' hw'0 hw'1
            have hg1_pos' : ∀ x : ℝ, lam < x →
                0 < (∑ j : Fin (n + 1), Polynomial.C ((1 : ℝ) / (n + 1 : Nat)) * g j.succ).eval x := by
              intro x hx; convert hg1_pos x hx using 3; push_cast; rfl
            obtain ⟨j, hj⟩ := ih hm1 (fun j => g j.succ) (fun j => hg_mon j.succ)
              hg_sub_splits hg1_pos'
            exact ⟨j.succ, hj⟩


end SimplexRootSelection

/-! ## Section 4: Multiaffine Pair-Shift Mixing Operators -/

section MultiaffineShiftMixing

/-- Single Bernoulli shift-mixing operator `p E_i + (1 - p) E_j` on a multiaffine polynomial family. -/
noncomputable def mixStep {M : Nat} (i j : Fin M) (p : ℝ)
    (F : (Fin M → ℂ) → Polynomial ℂ) (t : Fin M → ℂ) : Polynomial ℂ :=
  Polynomial.C (p : ℂ) * F (Function.update t i (t i + 1)) +
    Polynomial.C ((1 - p : ℝ) : ℂ) * F (Function.update t j (t j + 1))

/-- `mixStep` preserves the `IsMultiaffinePoly n` property. -/
theorem mixStep_multiaffine {n M : Nat} {i j : Fin M} {p : ℝ}
    {F : (Fin M → ℂ) → Polynomial ℂ} (hF : IsMultiaffinePoly n F) :
    IsMultiaffinePoly n (mixStep i j p F) := by
  refine ⟨fun t => ?_, fun t k a => ?_⟩
  · have hdeg := monic_natDegree_affine_comb (F (Function.update t i (t i + 1)))
      (F (Function.update t j (t j + 1))) (p : ℂ) (hF.1 _) (hF.1 _)
    simpa [mixStep] using hdeg
  · have ha_shift : ∀ (m : Fin M) (s : Fin M → ℂ) (c : ℂ),
        F (Function.update (Function.update s k c) m ((Function.update s k c) m + 1)) =
        F (Function.update (Function.update s k 0) m ((Function.update s k 0) m + 1)) +
        Polynomial.C c *
          (F (Function.update (Function.update s k 1) m ((Function.update s k 1) m + 1)) -
          F (Function.update (Function.update s k 0) m ((Function.update s k 0) m + 1))) := by
      intro m s c
      by_cases hmk : m = k
      · subst hmk
        simp only [Function.update_self, Function.update_idem]
        rw [hF.2 s m (c + 1), hF.2 s m (0 + 1), hF.2 s m (1 + 1)]
        simp only [map_add, map_one, zero_add]; ring
      · have heq : ∀ x : ℂ,
            Function.update (Function.update s k x) m ((Function.update s k x) m + 1) =
            Function.update (Function.update s m (s m + 1)) k x := fun x => by
          rw [Function.update_of_ne hmk, Function.update_comm hmk]
        simp only [heq]
        exact hF.2 (Function.update s m (s m + 1)) k c
    dsimp only [mixStep]
    rw [ha_shift i t a, ha_shift j t a]
    ring

/-- For `p ∈ [0, 1]`, `mixStep` preserves UHP stability of multiaffine polynomial families. -/
theorem mixStep_uhp {n M : Nat} {i j : Fin M} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {F : (Fin M → ℂ) → Polynomial ℂ} (hF : IsMultiaffinePoly n F) (hU : IsUHPStableFamily F) :
    IsUHPStableFamily (mixStep i j p F) := by
  intro z t hz ht
  let Q₀ : ℂ := (F t).eval z
  have hQ₀ : Q₀ ≠ 0 := hU z t hz ht
  have h_inc : ∀ m : Fin M,
      (F (Function.update t m (t m + 1))).eval z =
        Q₀ + (F (Function.update t m 1) - F (Function.update t m 0)).eval z ∧
      ((F (Function.update t m 1) - F (Function.update t m 0)).eval z = 0 ∨
        ((F (Function.update t m 1) - F (Function.update t m 0)).eval z / Q₀).im < 0) := by
    intro m
    let A : ℂ := (F (Function.update t m 0)).eval z
    let D : ℂ := (F (Function.update t m 1) - F (Function.update t m 0)).eval z
    have haff : ∀ s : ℂ, (F (Function.update t m s)).eval z = A + s * D := fun s => by
      rw [hF.2 t m s]; simp [A, D]
    have ht_eq : Q₀ = A + t m * D := by simpa [Q₀] using haff (t m)
    have hshift : (F (Function.update t m (t m + 1))).eval z = Q₀ + D := by
      rw [haff (t m + 1), ht_eq]; ring
    refine ⟨hshift, ?_⟩
    by_cases hD : D = 0
    · exact Or.inl hD
    · right
      have hroot_le : (-A / D).im ≤ 0 := by
        by_contra hgt
        have ht' : ∀ k : Fin M, 0 < (Function.update t m (-A / D) k).im := fun k => by
          by_cases hk : k = m
          · subst hk; simp [not_le.mp hgt]
          · rw [Function.update_of_ne hk]; exact ht k
        have h0 := hU z (Function.update t m (-A / D)) hz ht'
        rw [haff (-A / D)] at h0
        apply h0
        field_simp [hD]
        ring
      have hdiv_pos : 0 < (Q₀ / D).im := by
        have hqd : Q₀ / D = t m - (-A / D) := by rw [ht_eq]; field_simp [hD]; ring
        rw [hqd, Complex.sub_im]
        linarith [ht m]
      simpa [D, Q₀, inv_div] using complex_inv_im_neg hdiv_pos
  obtain ⟨hi_sh, hi_im⟩ := h_inc i
  obtain ⟨hj_sh, hj_im⟩ := h_inc j
  let Di : ℂ := (F (Function.update t i 1) - F (Function.update t i 0)).eval z
  let Dj : ℂ := (F (Function.update t j 1) - F (Function.update t j 0)).eval z
  have hexpand : (mixStep i j p F t).eval z =
      Q₀ * (1 + (p : ℂ) * (Di / Q₀) + ((1 - p : ℝ) : ℂ) * (Dj / Q₀)) := by
    simp only [mixStep, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    change (p : ℂ) * (F (Function.update t i (t i + 1))).eval z +
      ((1 - p : ℝ) : ℂ) * (F (Function.update t j (t j + 1))).eval z = _
    rw [hi_sh, hj_sh]
    have hsum : (p : ℂ) + ((1 - p : ℝ) : ℂ) = 1 := by push_cast; ring
    field_simp [hQ₀]
    calc ((p : ℂ) * (Q₀ + Di) + ((1 - p : ℝ) : ℂ) * (Q₀ + Dj))
        = ((p : ℂ) + ((1 - p : ℝ) : ℂ)) * Q₀ + (p : ℂ) * Di +
            ((1 - p : ℝ) : ℂ) * Dj := by ring
      _ = 1 * Q₀ + (p : ℂ) * Di + ((1 - p : ℝ) : ℂ) * Dj := by rw [hsum]
      _ = Q₀ + (p : ℂ) * Di + ((1 - p : ℝ) : ℂ) * Dj := by ring
  rw [hexpand]
  refine mul_ne_zero hQ₀ ?_
  have him_le : ∀ (c : ℝ) (w : ℂ), 0 ≤ c → (w = 0 ∨ w.im < 0) →
      (c = 0 ∨ w = 0) ∨ ((c : ℂ) * w).im < 0 := fun c w hc hw => by
    rcases eq_or_lt_of_le hc with rfl | hcp
    · exact Or.inl (Or.inl rfl)
    · rcases hw with rfl | hwi
      · exact Or.inl (Or.inr rfl)
      · right; simp [Complex.mul_im]; exact mul_neg_of_pos_of_neg hcp hwi
  have hi_im' : Di / Q₀ = 0 ∨ (Di / Q₀).im < 0 := by
    rcases hi_im with h | h
    · exact Or.inl (by simp [Di, h])
    · exact Or.inr h
  have hj_im' : Dj / Q₀ = 0 ∨ (Dj / Q₀).im < 0 := by
    rcases hj_im with h | h
    · exact Or.inl (by simp [Dj, h])
    · exact Or.inr h
  have h1 := him_le p (Di / Q₀) hp0 hi_im'
  have h2 := him_le (1 - p) (Dj / Q₀) (by linarith) hj_im'
  rcases h1 with h1z | h1n <;> rcases h2 with h2z | h2n
  · have he1 : (p : ℂ) * (Di / Q₀) = 0 := by rcases h1z with h | h <;> simp [h]
    have he2 : ((1 - p : ℝ) : ℂ) * (Dj / Q₀) = 0 := by rcases h2z with h | h <;> simp [h]
    rw [he1, he2, add_zero, add_zero]; exact one_ne_zero
  · have he1 : (p : ℂ) * (Di / Q₀) = 0 := by rcases h1z with h | h <;> simp [h]
    intro heq
    rw [he1, add_zero] at heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, zero_add] at him
    linarith
  · have he2 : ((1 - p : ℝ) : ℂ) * (Dj / Q₀) = 0 := by rcases h2z with h | h <;> simp [h]
    intro heq
    rw [he2, add_zero] at heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, zero_add] at him
    linarith
  · intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.one_im, Complex.zero_im, zero_add] at him
    linarith

/-- Iterated application of a list of Bernoulli shift-mixing steps `ops`. -/
noncomputable def evalOps {M : Nat} (ops : List (Fin M × Fin M × ℝ))
    (F : (Fin M → ℂ) → Polynomial ℂ) (t : Fin M → ℂ) : Polynomial ℂ :=
  match ops with
  | [] => F t
  | (i, j, p) :: rest => mixStep i j p (evalOps rest F) t

/-- `evalOps` preserves `IsMultiaffinePoly n`. -/
theorem evalOps_multiaffine {n M : Nat} (ops : List (Fin M × Fin M × ℝ))
    {F : (Fin M → ℂ) → Polynomial ℂ} (hF : IsMultiaffinePoly n F) :
    IsMultiaffinePoly n (evalOps ops F) := by
  induction ops with
  | nil => exact hF
  | cons hd tl ih => exact mixStep_multiaffine ih

/-- `evalOps` preserves `IsUHPStableFamily` when all mixing weights lie in `[0, 1]`. -/
theorem evalOps_uhp {n M : Nat} (ops : List (Fin M × Fin M × ℝ))
    (hops : ∀ x ∈ ops, 0 ≤ x.2.2 ∧ x.2.2 ≤ 1)
    {F : (Fin M → ℂ) → Polynomial ℂ} (hF : IsMultiaffinePoly n F) (hU : IsUHPStableFamily F) :
    IsUHPStableFamily (evalOps ops F) := by
  induction ops with
  | nil => exact hU
  | cons hd tl ih =>
      have hhd := hops hd List.mem_cons_self
      have htl := ih (fun x hx => hops x (List.mem_cons_of_mem _ hx))
      exact mixStep_uhp hhd.1 hhd.2 (evalOps_multiaffine tl hF) htl

/-- Even coordinate `2k` in `Fin (2 * m)` for positive-sign shift of index `k`. -/
def liftIdxT {m : Nat} (k : Fin m) : Fin (2 * m) := ⟨2 * k.1, by omega⟩

/-- Odd coordinate `2k + 1` in `Fin (2 * m)` for negative-sign shift of index `k`. -/
def liftIdxF {m : Nat} (k : Fin m) : Fin (2 * m) := ⟨2 * k.1 + 1, by omega⟩

/-- Coordinate shift vector in `Fin (2 * m) → ℂ` induced by Boolean assignment `σ` on `S`. -/
def liftBoolShift {m : Nat} (S : Finset (Fin m)) (σ : Fin m → Bool) (r : Fin (2 * m)) : ℂ :=
  Finset.sum S fun k =>
    (if r.1 = 2 * k.1 ∧ σ k = true then 1 else 0) +
    (if r.1 = 2 * k.1 + 1 ∧ σ k = false then 1 else 0)

/-- Finite set of Boolean assignments supported on `S` (false outside `S`). -/
def boolSubFin {m : Nat} (S : Finset (Fin m)) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun σ : Fin m → Bool => ∀ k, k ∉ S → σ k = false

/-- Expanding `evalOps` over a nodup list of Bernoulli `(liftIdxT k, liftIdxF k, p k)` pairs
yields the product-weighted expectation over `boolSubFin L.toFinset`. -/
theorem evalOps_lift_eq {m : Nat} (p : Fin m → ℝ)
    (F : (Fin (2 * m) → ℂ) → Polynomial ℂ) :
    ∀ (L : List (Fin m)), L.Nodup → ∀ (t : Fin (2 * m) → ℂ),
      evalOps (L.map fun k => (liftIdxT k, liftIdxF k, p k)) F t =
        ∑ σ ∈ boolSubFin L.toFinset,
          Polynomial.C (∏ k ∈ L.toFinset,
            if σ k then (p k : ℂ) else ((1 - p k : ℝ) : ℂ)) *
            F (fun r => t r + liftBoolShift L.toFinset σ r)
  | [], _, t => by
      have hsub : boolSubFin (∅ : Finset (Fin m)) = {fun _ => false} := by
        ext σ
        simp only [boolSubFin, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty,
          not_false_eq_true, forall_true_left, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext h, fun h k => by rw [h]⟩
      simp [evalOps, hsub, liftBoolShift]
  | a :: rest, hnd, t => by
      have hnd_list := List.nodup_cons.mp hnd
      have ha_not : a ∉ rest.toFinset := by simpa using hnd_list.1
      have ihT := evalOps_lift_eq p F rest hnd_list.2
        (Function.update t (liftIdxT a) (t (liftIdxT a) + 1))
      have ihF := evalOps_lift_eq p F rest hnd_list.2
        (Function.update t (liftIdxF a) (t (liftIdxF a) + 1))
      have hshT : ∀ σ : Fin m → Bool, (fun r =>
          Function.update t (liftIdxT a) (t (liftIdxT a) + 1) r +
            liftBoolShift rest.toFinset σ r) =
          fun r => t r +
            liftBoolShift (insert a rest.toFinset) (Function.update σ a true) r := fun σ => by
        funext r
        have hr_rest : (∑ k ∈ rest.toFinset,
            ((if r.1 = 2 * k.1 ∧ Function.update σ a true k = true then (1 : ℂ) else 0) +
             (if r.1 = 2 * k.1 + 1 ∧ Function.update σ a true k = false then 1 else 0))) =
            liftBoolShift rest.toFinset σ r := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hka : k ≠ a := fun h => ha_not (h ▸ hk)
          simp [Function.update_of_ne hka]
        have hins : liftBoolShift (insert a rest.toFinset) (Function.update σ a true) r =
            ((if r.1 = 2 * a.1 ∧ true = true then (1 : ℂ) else 0) +
              (if r.1 = 2 * a.1 + 1 ∧ true = false then 1 else 0)) +
            liftBoolShift rest.toFinset σ r := by
          unfold liftBoolShift
          rw [Finset.sum_insert ha_not, Function.update_self, hr_rest]; rfl
        rw [hins]
        by_cases hra : r = liftIdxT a
        · subst hra
          have hv : (liftIdxT a).1 = 2 * a.1 := rfl
          simp only [Function.update_self, hv, show 2 * a.1 ≠ 2 * a.1 + 1 by omega,
            true_and, false_and, ↓reduceIte, add_zero, Bool.true_eq_false]
          ring
        · have hne1 : r.1 ≠ 2 * a.1 := fun h => hra (Fin.ext h)
          simp only [Function.update_of_ne hra, hne1, false_and,
            Bool.true_eq_false, and_false, ↓reduceIte, add_zero, zero_add]
      have hshF : ∀ σ : Fin m → Bool, (fun r =>
          Function.update t (liftIdxF a) (t (liftIdxF a) + 1) r +
            liftBoolShift rest.toFinset σ r) =
          fun r => t r +
            liftBoolShift (insert a rest.toFinset) (Function.update σ a false) r := fun σ => by
        funext r
        have hr_rest : (∑ k ∈ rest.toFinset,
            ((if r.1 = 2 * k.1 ∧ Function.update σ a false k = true then (1 : ℂ) else 0) +
             (if r.1 = 2 * k.1 + 1 ∧ Function.update σ a false k = false then 1 else 0))) =
            liftBoolShift rest.toFinset σ r := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hka : k ≠ a := fun h => ha_not (h ▸ hk)
          simp [Function.update_of_ne hka]
        have hins : liftBoolShift (insert a rest.toFinset) (Function.update σ a false) r =
            ((if r.1 = 2 * a.1 ∧ false = true then (1 : ℂ) else 0) +
              (if r.1 = 2 * a.1 + 1 ∧ false = false then 1 else 0)) +
            liftBoolShift rest.toFinset σ r := by
          unfold liftBoolShift
          rw [Finset.sum_insert ha_not, Function.update_self, hr_rest]; rfl
        rw [hins]
        by_cases hra : r = liftIdxF a
        · subst hra
          have hv : (liftIdxF a).1 = 2 * a.1 + 1 := rfl
          simp only [Function.update_self, hv, show 2 * a.1 + 1 ≠ 2 * a.1 by omega,
            true_and, false_and, ↓reduceIte, zero_add, Bool.false_eq_true]
          ring
        · have hne1 : r.1 ≠ 2 * a.1 + 1 := fun h => hra (Fin.ext h)
          simp only [Function.update_of_ne hra, hne1, false_and,
            Bool.false_eq_true, and_false, ↓reduceIte, add_zero, zero_add]
      let g : (Fin m → Bool) → Polynomial ℂ := fun σ =>
        Polynomial.C (∏ k ∈ insert a rest.toFinset,
          if σ k then (p k : ℂ) else ((1 - p k : ℝ) : ℂ)) *
          F (fun r => t r + liftBoolShift (insert a rest.toFinset) σ r)
      have hgT : ∀ σ ∈ boolSubFin rest.toFinset,
          Polynomial.C (p a : ℂ) *
            (Polynomial.C (∏ k ∈ rest.toFinset,
              if σ k then (p k : ℂ) else ((1 - p k : ℝ) : ℂ)) *
              F (fun r => Function.update t (liftIdxT a) (t (liftIdxT a) + 1) r +
                liftBoolShift rest.toFinset σ r)) = g (Function.update σ a true) := fun σ _ => by
        dsimp only [g]
        rw [hshT σ, Finset.prod_insert ha_not, Function.update_self]
        have hpr : ∏ k ∈ rest.toFinset,
            (if Function.update σ a true k then (p k : ℂ) else ((1 - p k : ℝ) : ℂ)) =
            ∏ k ∈ rest.toFinset, (if σ k then (p k : ℂ) else ((1 - p k : ℝ) : ℂ)) :=
          Finset.prod_congr rfl fun k hk => by
            have hka : k ≠ a := fun h => ha_not (h ▸ hk)
            simp [Function.update_of_ne hka]
        simp only [hpr, ↓reduceIte, map_mul, mul_assoc]
      have hgF : ∀ σ ∈ boolSubFin rest.toFinset,
          Polynomial.C ((1 - p a : ℝ) : ℂ) *
            (Polynomial.C (∏ k ∈ rest.toFinset,
              if σ k then (p k : ℂ) else ((1 - p k : ℝ) : ℂ)) *
              F (fun r => Function.update t (liftIdxF a) (t (liftIdxF a) + 1) r +
                liftBoolShift rest.toFinset σ r)) = g (Function.update σ a false) := fun σ _ => by
        dsimp only [g]
        rw [hshF σ, Finset.prod_insert ha_not, Function.update_self]
        have hpr : ∏ k ∈ rest.toFinset,
            (if Function.update σ a false k then (p k : ℂ) else ((1 - p k : ℝ) : ℂ)) =
            ∏ k ∈ rest.toFinset, (if σ k then (p k : ℂ) else ((1 - p k : ℝ) : ℂ)) :=
          Finset.prod_congr rfl fun k hk => by
            have hka : k ≠ a := fun h => ha_not (h ▸ hk)
            simp [Function.update_of_ne hka]
        simp only [hpr, Bool.false_eq_true, ↓reduceIte, map_mul, mul_assoc]
      have hsplitB : ∑ σ ∈ boolSubFin (a :: rest).toFinset, g σ =
          (∑ σ ∈ boolSubFin rest.toFinset, g (Function.update σ a true)) +
            ∑ σ ∈ boolSubFin rest.toFinset, g (Function.update σ a false) := by
        have hins : (a :: rest).toFinset = insert a rest.toFinset := List.toFinset_cons
        rw [hins]
        let Bt := (boolSubFin (insert a rest.toFinset)).filter (fun σ => σ a = true)
        let Bf := (boolSubFin (insert a rest.toFinset)).filter (fun σ => σ a = false)
        have hdisj : Disjoint Bt Bf := Finset.disjoint_filter.mpr fun σ _ h1 h2 => by simp_all
        have hun : Bt ∪ Bf = boolSubFin (insert a rest.toFinset) := by
          ext σ; simp only [Bt, Bf, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; cases ha : σ a <;> [exact Or.inr ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩]
        have hBt : ∑ σ ∈ Bt, g σ =
            ∑ σ ∈ boolSubFin rest.toFinset, g (Function.update σ a true) := by
          refine Finset.sum_bij (fun σ _ => Function.update σ a false) ?_ ?_ ?_ ?_
          · intro σ hσ
            have hmem := (Finset.mem_filter.mp hσ).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩
            by_cases hka : k = a
            · subst hka; simp
            · rw [Function.update_of_ne hka]
              exact (Finset.mem_filter.mp hmem).2 k (by simp [hka, hk])
          · intro σ₁ h1 σ₂ h2 heq
            ext k
            by_cases hka : k = a
            · subst hka; rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
            · have := congrFun heq k; simpa [Function.update_of_ne hka] using this
          · intro σ hσ
            refine ⟨Function.update σ a true, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩,
                Function.update_self _ _ _⟩, ?_⟩
            · have hka : k ≠ a := fun h => hk (by simp [h])
              have hkr : k ∉ rest.toFinset := fun h => hk (by simp [h])
              rw [Function.update_of_ne hka]
              exact (Finset.mem_filter.mp hσ).2 k hkr
            · ext k
              by_cases hka : k = a
              · rw [hka]; simp [(Finset.mem_filter.mp hσ).2 a ha_not]
              · simp [Function.update_of_ne hka]
          · intro σ hσ
            congr 1; ext k
            by_cases hka : k = a
            · subst hka; simp [(Finset.mem_filter.mp hσ).2]
            · simp [Function.update_of_ne hka]
        have hBf : ∑ σ ∈ Bf, g σ =
            ∑ σ ∈ boolSubFin rest.toFinset, g (Function.update σ a false) := by
          refine Finset.sum_bij (fun σ _ => σ) ?_ ?_ ?_ ?_
          · intro σ hσ
            have hm := Finset.mem_filter.mp hσ
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩
            by_cases hka : k = a
            · subst hka; exact hm.2
            · exact (Finset.mem_filter.mp hm.1).2 k (by simp [hka, hk])
          · intro σ₁ _ σ₂ _ h; exact h
          · intro σ hσ
            have ha_f : σ a = false := (Finset.mem_filter.mp hσ).2 a ha_not
            exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk =>
              (Finset.mem_filter.mp hσ).2 k
                (by simp only [Finset.mem_insert, not_or] at hk; exact hk.2)⟩, ha_f⟩, rfl⟩
          · intro σ hσ
            have hm := (Finset.mem_filter.mp hσ).2
            congr 1; ext k
            by_cases hka : k = a
            · subst hka; simp [hm]
            · simp [Function.update_of_ne hka]
        rw [← hun, Finset.sum_union hdisj, hBt, hBf]
      simp only [List.map_cons, evalOps, mixStep, ihT, ihF, Finset.mul_sum]
      rw [Finset.sum_congr rfl hgT, Finset.sum_congr rfl hgF, ← hsplitB]
      dsimp only [g]
      simp only [List.toFinset_cons]

end MultiaffineShiftMixing

end PNP.MSS15RealStabilityFoundation
