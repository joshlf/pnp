/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KaibelKukharenko24Alg50Core

/-!
# Monotone Simplex Theorem and Crooked Prism Lifting (Sections 5 and 6)

This module formalizes Sections 5B and 6 of Kaibel and Kukharenko (2024, *Rock Extensions with
Linear Diameters*, *SIAM J. Discrete Math.* 38(4)):

1. **Closing Cone-Basis Inequality & Nondegenerate Rock Extensions (`Theorem 5.1`):**
   Given a nonempty bounded nondegenerate rational polytope `P = polyhedron A b` in dimension
   `1 ≤ d`, adjoining `α ⬝ᵥ x ≤ β` with `α = -(A_Uᵀ *ᵥ 1)` and `β = 2 ^ (22 * φ + 6)`
   preserves `polyhedron` and `IsNonDegenerateSystem`, turns `U ∪ {α ≤ β}` into a bounded
   simplex, and feeds `alg50` (via `alg50_interior_sign_witness`) to produce a simple
   linear-diameter rational rock extension of polynomial bit-size.
2. **Reduction to Strong LP Inputs (`Theorem 5.3`) and Monotone Simplex Reduction
   (`Theorem 5.8`):** Any arbitrary rational LP embeds in polynomial bit-size into an
   `IsStrongInput` system classifying infeasibility, unboundedness, and optimality; clearing
   denominators, applying `lemma5_4`, and calling `theorem5_1` solves any `IsStrongInput`
   over a polynomial-size simple linear-diameter rock extension.
3. **Crooked Prism Lifting & Monotone Edge Paths (`Section 6`, `Theorem 6.1`, `Theorem 6.2`):**
   Formalizes the repaired crooked prism `crookedPrism A a b` with `y - z/3 ≥ 0` and
   `y + z/3 ≤ 1`, refutes the literal paper sign `y - z/3 ≤ 1` in
   `crookedPrism_literal_y_minus_refutation`, proves `c_y = 6 * l1Norm c * 2 ^ (8 * φ_Q) + 1`
   makes every base-layer vertex reach the global optimum along a strictly monotone linear-length
   edge path, and combines this with `theorem5_8` in `theorem6_2`.

Strictly over `ℚ` with zero `Real` imports and zero axioms beyond
`propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace PNP.KaibelKukharenko24MonotoneSimplexTheorem

open Matrix PNP.KaibelKukharenko24RockBaseCore PNP.KaibelKukharenko24RockGeometryCore
  PNP.KaibelKukharenko24Alg50Core PNP.RationalPolyhedronBitSizeCore
open scoped Matrix BigOperators

-- ================================================================================================
-- Section 1: Denominator Clearing Helpers and Theorem 5.1 (Nondegenerate Rock Extensions)
-- ================================================================================================

-- Helper: indexed row extraction on Matrix.of (Fin.snoc A α).
private theorem snoc_matrix_castSucc {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (α : Fin d → ℚ)
    (i : Fin m) : Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α) i.castSucc = A i := by
  ext j; change Fin.snoc (α := fun _ => Fin d → ℚ) (fun r => A r) α i.castSucc j = A i j
  simp only [Fin.snoc_castSucc]

-- Helper: last row extraction on Matrix.of (Fin.snoc A α).
private theorem snoc_matrix_last {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (α : Fin d → ℚ) :
    Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α) (Fin.last m) = α := by
  ext j; change Fin.snoc (α := fun _ => Fin d → ℚ) (fun r => A r) α (Fin.last m) j = α j
  simp only [Fin.snoc_last]

-- Helper: vector entry extraction on Fin.snoc b β (castSucc).
private theorem snoc_vec_castSucc {m : ℕ} (b : Fin m → ℚ) (β : ℚ) (i : Fin m) :
    Fin.snoc (α := fun _ => ℚ) b β i.castSucc = b i := by
  simp

-- Helper: vector entry extraction on Fin.snoc b β (last).
private theorem snoc_vec_last {m : ℕ} (b : Fin m → ℚ) (β : ℚ) :
    Fin.snoc (α := fun _ => ℚ) b β (Fin.last m) = β := by
  simp

-- Helper: absolute value of an integer cast to ℚ equals natAbs cast.
private theorem abs_intCast_eq_natAbs (z : ℤ) : |(z : ℚ)| = (z.natAbs : ℚ) := by
  by_cases h : (0 : ℤ) ≤ z
  · have hq : (0 : ℚ) ≤ z := by exact_mod_cast h
    have hn_z : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg h
    have hn : ((z.natAbs : ℕ) : ℚ) = (z : ℚ) := by rw [← Int.cast_natCast z.natAbs, hn_z]
    rw [abs_of_nonneg hq, hn]
  · have hneg : z ≤ 0 := le_of_not_ge h
    have hq : (z : ℚ) ≤ 0 := by exact_mod_cast hneg
    have hn_z : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hneg
    have hn : ((z.natAbs : ℕ) : ℚ) = -(z : ℚ) := by
      rw [← Int.cast_natCast z.natAbs, hn_z, Int.cast_neg]
    rw [abs_of_nonpos hq, hn]

-- Helper: dot product with `Pi.single`.
private theorem single_dotProduct {d : ℕ} (j : Fin d) (s : ℚ) (x : Fin d → ℚ) :
    Pi.single j s ⬝ᵥ x = s * x j := by
  simp [dotProduct, Pi.single_apply]

-- Clear denominators across a rational vector using `clear_den_l1_bound`.
private theorem clear_den_exists {s : ℕ} (v : Fin s → ℚ) :
    ∃ (D : ℕ) (w : Fin s → ℤ),
      0 < D ∧ (∀ j : Fin s, (D : ℚ) * v j = (w j : ℚ)) ∧
      D + ∑ j : Fin s, (w j).natAbs ≤ 2 ^ (∑ j : Fin s, ratBitSize (v j)) := by
  classical
  have hcl := clear_den_l1_bound v
  obtain ⟨hDpos, hvec, hsum⟩ := hcl
  let D : ℕ := ∏ j : Fin s, (v j).den
  refine ⟨D, fun j => Classical.choose (hvec j), hDpos,
    fun j => (Classical.choose_spec (hvec j)).1, ?_⟩
  have hsum_eq : ∑ j : Fin s, (Classical.choose (hvec j)).natAbs =
      ∑ j : Fin s, (v j).num.natAbs * (∏ k ∈ Finset.univ.erase j, (v k).den) :=
    Finset.sum_congr rfl fun j _ => (Classical.choose_spec (hvec j)).2
  rw [hsum_eq]
  refine le_trans hsum (Nat.pow_le_pow_right (by decide) ?_)
  exact Finset.sum_le_sum fun j _ => Nat.sub_le _ _

-- Clear denominators across one inequality `(row, rhs)` with explicit `ineqBitSize` bound.
private theorem clear_row_den_bound {d : ℕ} (row : Fin d → ℚ) (rhs : ℚ) :
    ∃ (D : ℕ) (w : Fin d → ℤ) (z : ℤ),
      0 < D ∧ (∀ j : Fin d, (D : ℚ) * row j = (w j : ℚ)) ∧ (D : ℚ) * rhs = (z : ℚ) ∧
      D + (∑ j : Fin d, (w j).natAbs) + z.natAbs ≤ 2 ^ (ineqBitSize row rhs) := by
  obtain ⟨D, u, hD, hu, hsum⟩ := clear_den_exists (Fin.snoc row rhs)
  refine ⟨D, fun j => u j.castSucc, u (Fin.last d), hD,
    fun j => by simpa [Fin.snoc_castSucc] using hu j.castSucc,
    by simpa [Fin.snoc_last] using hu (Fin.last d), ?_⟩
  have hsplit : ∑ k : Fin (d + 1), (u k).natAbs =
      (∑ j : Fin d, (u j.castSucc).natAbs) + (u (Fin.last d)).natAbs := by
    rw [Fin.sum_univ_castSucc]
  have hbits : ∑ k : Fin (d + 1), ratBitSize (Fin.snoc (α := fun _ => ℚ) row rhs k) ≤ ineqBitSize row rhs := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ineqBitSize, vecBitSize]
    omega
  calc D + (∑ j : Fin d, (u j.castSucc).natAbs) + (u (Fin.last d)).natAbs
      = D + ((∑ j : Fin d, (u j.castSucc).natAbs) + (u (Fin.last d)).natAbs) := add_assoc _ _ _
    _ = D + ∑ k : Fin (d + 1), (u k).natAbs := by rw [hsplit]
    _ ≤ 2 ^ ∑ k : Fin (d + 1), ratBitSize (Fin.snoc (α := fun _ => ℚ) row rhs k) := hsum
    _ ≤ 2 ^ ineqBitSize row rhs := Nat.pow_le_pow_right (by decide) hbits

-- Lower bound `2 * d^2 + 2 * d + m + d ≤ sysBitSize A b` whenever `A` has a `d`-basis `U`.
private theorem sysBitSize_lower_of_isBasis {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) {U : Finset (Fin m)} (hU : IsBasis A U) :
    2 * d ^ 2 + 2 * d + m + d ≤ sysBitSize A b := by
  have hsub : U ⊆ Finset.univ := Finset.subset_univ U
  have hsum_ge : ∑ i ∈ U, (2 * d + 2) ≤ ∑ i : Fin m, ineqBitSize (A i) (b i) := by
    refine le_trans (Finset.sum_le_sum fun i _ => two_mul_add_two_le_ineqBitSize (A i) (b i)) ?_
    exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_const, hU.1, smul_eq_mul] at hsum_ge
  have hexp : d * (2 * d + 2) = 2 * d ^ 2 + 2 * d := by ring
  dsimp only [sysBitSize]
  omega

-- Entry-wise and `vecBitSize` bounds for the closing normal `α = -((basisMatrix A U)ᵀ *ᵥ 1)`.
private theorem alg50_closing_vecBitSize {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (U : Finset (Fin m)) (hU : IsBasis A U) :
    let α : Fin d → ℚ := -((basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ))
    (∀ j : Fin d, RatPowBound (α j) (sysBitSize A b)) ∧
    vecBitSize α ≤ 2 * sysBitSize A b := by
  intro α
  let φ := sysBitSize A b
  let eU := U.orderIsoOfFin hU.1
  have hcol_bound : ∀ j : Fin d,
      RatPowBound (α j) (∑ r : Fin d, ratBitSize (A (eU r).1 j)) := fun j => by
    let col : Fin d → ℚ := fun r => A (eU r).1 j
    obtain ⟨D, w, hD, hw, hsum⟩ := clear_den_exists col
    have hD_le : D ≤ 2 ^ (∑ r : Fin d, ratBitSize (col r)) := by omega
    have hw_le : (∑ r : Fin d, w r).natAbs ≤ 2 ^ (∑ r : Fin d, ratBitSize (col r)) := by
      have h1 : (∑ r : Fin d, w r).natAbs ≤ ∑ r : Fin d, (w r).natAbs := natAbs_sum_le _ _
      omega
    have hα_eq : α j = -(((∑ r : Fin d, w r : ℤ) : ℚ) / (D : ℚ)) := by
      have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have hsum_q : (D : ℚ) * ∑ r : Fin d, col r = ((∑ r : Fin d, w r : ℤ) : ℚ) := by
        rw [Finset.mul_sum, Int.cast_sum]
        exact Finset.sum_congr rfl fun r _ => hw r
      have hα_j : α j = -∑ r : Fin d, col r := by
        simp only [α, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, col]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ => ?_)
        exact congrFun (basisMatrix_row A U hU.1 r) j
      rw [hα_j]
      field_simp [hD0]
      linarith
    rw [hα_eq]
    exact ratPowBound_neg (ratPowBound_of_natAbs_den hD hw_le hD_le)
  have hcol_sum_le : ∀ j : Fin d, ∑ r : Fin d, ratBitSize (A (eU r).1 j) ≤ φ := fun j => by
    calc ∑ r : Fin d, ratBitSize (A (eU r).1 j)
        ≤ ∑ r : Fin d, ineqBitSize (A (eU r).1) (b (eU r).1) :=
          Finset.sum_le_sum fun r _ => by
            have h1 := ratBitSize_le_vecBitSize (A (eU r).1) j
            dsimp only [ineqBitSize]; omega
      _ = ∑ i ∈ U, ineqBitSize (A i) (b i) := by
          refine Finset.sum_bij (fun r _ => (eU r).1) (fun r _ => (eU r).2)
            (fun r₁ r₂ _ _ h => eU.injective (Subtype.ext h))
            (fun i hi => ⟨eU.symm ⟨i, hi⟩, Finset.mem_univ _,
              congrArg Subtype.val (eU.apply_symm_apply ⟨i, hi⟩)⟩) (fun _ _ => rfl)
      _ ≤ ∑ i : Fin m, ineqBitSize (A i) (b i) := Finset.sum_le_sum_of_subset (Finset.subset_univ U)
      _ ≤ φ := by dsimp only [φ, sysBitSize]; omega
  refine ⟨fun j => ratPowBound_mono (hcol_sum_le j) (hcol_bound j), ?_⟩
  have hsum_ub : d ^ 2 + d + ∑ j : Fin d, ∑ r : Fin d, ratBitSize (A (eU r).1 j) ≤ φ - d := by
    have hswap : (∑ j : Fin d, ∑ r : Fin d, ratBitSize (A (eU r).1 j)) =
        ∑ r : Fin d, ∑ j : Fin d, ratBitSize (A (eU r).1 j) := Finset.sum_comm
    have hrow_sum : ∑ r : Fin d, (d + ∑ j : Fin d, ratBitSize (A (eU r).1 j) + 1) ≤
        ∑ i ∈ U, ineqBitSize (A i) (b i) := by
      calc ∑ r : Fin d, (d + ∑ j : Fin d, ratBitSize (A (eU r).1 j) + 1)
          ≤ ∑ r : Fin d, ineqBitSize (A (eU r).1) (b (eU r).1) :=
            Finset.sum_le_sum fun r _ => by
              have hb := one_le_ratBitSize (b (eU r).1)
              dsimp only [ineqBitSize, vecBitSize]; omega
        _ = ∑ i ∈ U, ineqBitSize (A i) (b i) := by
            refine Finset.sum_bij (fun r _ => (eU r).1) (fun r _ => (eU r).2)
              (fun r₁ r₂ _ _ h => eU.injective (Subtype.ext h))
              (fun i hi => ⟨eU.symm ⟨i, hi⟩, Finset.mem_univ _,
                congrArg Subtype.val (eU.apply_symm_apply ⟨i, hi⟩)⟩) (fun _ _ => rfl)
    have hsum_split : ∑ r : Fin d, (d + ∑ j : Fin d, ratBitSize (A (eU r).1 j) + 1) =
        d ^ 2 + d + ∑ r : Fin d, ∑ j : Fin d, ratBitSize (A (eU r).1 j) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      ring
    have hs := Finset.sum_le_sum_of_subset (f := fun i => ineqBitSize (A i) (b i))
      (Finset.subset_univ U)
    have hsum_m : d ^ 2 + d + ∑ j : Fin d, ∑ r : Fin d, ratBitSize (A (eU r).1 j) ≤
        ∑ i : Fin m, ineqBitSize (A i) (b i) := by
      rw [hswap, ← hsum_split]; exact le_trans hrow_sum hs
    dsimp only [φ, sysBitSize] at hsum_m ⊢
    omega
  have hbit_sum : ∑ j : Fin d, ratBitSize (α j) ≤
      3 * d + 2 * ∑ j : Fin d, ∑ r : Fin d, ratBitSize (A (eU r).1 j) := by
    calc ∑ j : Fin d, ratBitSize (α j)
        ≤ ∑ j : Fin d, (2 * ∑ r : Fin d, ratBitSize (A (eU r).1 j) + 3) :=
          Finset.sum_le_sum fun j _ => ratBitSize_le_of_ratPowBound (hcol_bound j)
      _ = 3 * d + 2 * ∑ j : Fin d, ∑ r : Fin d, ratBitSize (A (eU r).1 j) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          ring
  have hd_sq : d ^ 2 ≥ d := by rw [sq]; exact Nat.le_mul_self d
  have hd_le : d ≤ φ := (dim_le_sysBitSize A b).2
  dsimp only [vecBitSize]
  dsimp only [φ] at hsum_ub hd_le ⊢
  omega

-- The closing normal `α = -((basisMatrix A U)ᵀ *ᵥ 1)` is nonzero when `1 ≤ d`.
private theorem alg50_closing_ne_zero {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ)
    (U : Finset (Fin m)) (hU : IsBasis A U) :
    -((basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ)) ≠ 0 := by
  intro hz
  have hpos := neg_eq_zero.mp hz
  have hdet_u : IsUnit (basisMatrix A U hU.1).det :=
    isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
  have hdet_t : IsUnit (basisMatrix A U hU.1)ᵀ.det := by simpa [Matrix.det_transpose] using hdet_u
  have hinv := congrArg ((basisMatrix A U hU.1)ᵀ⁻¹ *ᵥ ·) hpos
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_t, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv
  have h0 := congrFun hinv ⟨0, hd⟩
  norm_num at h0

-- `α ⬝ᵥ x < 2 ^ (22 * sysBitSize A b + 6)` on every point of bounded `polyhedron A b`.
private theorem alg50_closing_strict_lt {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (hbnd : IsBoundedPoly (polyhedron A b))
    (U : Finset (Fin m)) (hU : IsBasis A U) :
    let α : Fin d → ℚ := -((basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ))
    ∀ x ∈ polyhedron A b, α ⬝ᵥ x < (2 : ℚ) ^ (22 * sysBitSize A b + 6) := by
  intro α x hx
  let φ := sysBitSize A b
  obtain ⟨w, hw_ext, hw_le⟩ := exists_extremePoint_le_obj_of_bounded hbnd hx (-α)
  have hW : IsBasis A (activeSet A b w) := isSimpleHSystem_of_isNonDegenerate hnd w hw_ext
  have hw_eq : w = basicSol A b (activeSet A b w) hW :=
    eq_basicSol_of_forall_eq A b (activeSet A b w) hW fun i hi => (Finset.mem_filter.mp hi).2
  obtain ⟨_, _, _, _, _, _, _, hw_abs, _⟩ := basicSol_bitSize_bound A b (activeSet A b w) hW
  rw [← hw_eq] at hw_abs
  obtain ⟨hα_rat, _⟩ := alg50_closing_vecBitSize hd A b U hU
  have hdot_le : α ⬝ᵥ w ≤ (d : ℚ) * (2 : ℚ) ^ (2 * φ) := by
    have h1 : α ⬝ᵥ w ≤ ∑ j : Fin d, |α j| * |w j| := by
      dsimp only [dotProduct]
      refine le_trans (Finset.sum_le_sum fun j _ => le_abs_self _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
    have h2 : ∑ j : Fin d, |α j| * |w j| ≤ ∑ _j : Fin d, (2 : ℚ) ^ φ * (2 : ℚ) ^ φ := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul (abs_le_pow_of_ratPowBound (hα_rat j))
        (hw_abs j) (abs_nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_add,
      show φ + φ = 2 * φ by omega] at h2
    exact le_trans h1 h2
  have hd_le : (d : ℚ) ≤ (2 : ℚ) ^ φ := by
    have hd1 : d ≤ φ := (dim_le_sysBitSize A b).2
    have h2 : d ≤ 2 ^ φ := le_trans hd1 Nat.lt_two_pow_self.le
    exact_mod_cast h2
  have hpow_lt : (d : ℚ) * (2 : ℚ) ^ (2 * φ) < (2 : ℚ) ^ (22 * φ + 6) := by
    have h1 : (d : ℚ) * (2 : ℚ) ^ (2 * φ) ≤ (2 : ℚ) ^ (3 * φ) := by
      calc (d : ℚ) * (2 : ℚ) ^ (2 * φ) ≤ (2 : ℚ) ^ φ * (2 : ℚ) ^ (2 * φ) :=
            mul_le_mul_of_nonneg_right hd_le (by positivity)
        _ = (2 : ℚ) ^ (3 * φ) := by rw [← pow_add, show φ + 2 * φ = 3 * φ by omega]
    have h2 : (2 : ℚ) ^ (3 * φ) < (2 : ℚ) ^ (22 * φ + 6) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    exact lt_of_le_of_lt h1 h2
  have hxw : α ⬝ᵥ x ≤ α ⬝ᵥ w := by
    dsimp only [α] at hw_le ⊢
    simp only [neg_dotProduct] at hw_le ⊢
    linarith only [hw_le]
  exact lt_of_le_of_lt (le_trans hxw hdot_le) hpow_lt

-- The augmented closing-inequality simplex `insert (Fin.last m) (U.map castSucc)` is bounded.
private theorem alg50_closing_simplex_bounded {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (U : Finset (Fin m)) (hU : IsBasis A U)
    (β : ℚ) :
    let α : Fin d → ℚ := -((basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ))
    let A_aug := Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α)
    let b_aug := Fin.snoc (α := fun _ => ℚ) b β
    let I : Finset (Fin (m + 1)) := insert (Fin.last m) (U.map Fin.castSuccEmb)
    IsBoundedPoly {x : Fin d → ℚ | ∀ k ∈ I, A_aug k ⬝ᵥ x ≤ b_aug k} := by
  intro α A_aug b_aug I
  let M : Matrix (Fin d) (Fin d) ℚ := basisMatrix A U hU.1
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
  let eU := U.orderIsoOfFin hU.1
  let Bmax : ℚ := ∑ r : Fin d, |b (eU r).1|
  let Ybnd : ℚ := max 0 Bmax + |β| + Bmax
  let Cmat : ℚ := ∑ j : Fin d, (∑ r : Fin d, |M⁻¹ j r|) ^ 2
  refine ⟨Cmat * Ybnd ^ 2, fun x hx => ?_⟩
  let y : Fin d → ℚ := M *ᵥ x
  have hy_le : ∀ r : Fin d, y r ≤ b (eU r).1 := fun r => by
    have hrI : (eU r).1.castSucc ∈ I :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨(eU r).1, (eU r).2, rfl⟩)
    have hxi := hx (eU r).1.castSucc hrI
    change A_aug (eU r).1.castSucc ⬝ᵥ x ≤ b_aug (eU r).1.castSucc at hxi
    have hAr : A_aug (eU r).1.castSucc = A (eU r).1 := snoc_matrix_castSucc A α (eU r).1
    have hbr : b_aug (eU r).1.castSucc = b (eU r).1 := snoc_vec_castSucc b β (eU r).1
    rw [hAr, hbr] at hxi
    dsimp only [y, M, Matrix.mulVec]
    rwa [basisMatrix_row]
  have hα_dot : α ⬝ᵥ x = -∑ r : Fin d, y r := by
    have h1 : α ⬝ᵥ x = -(((Mᵀ *ᵥ fun _ => (1 : ℚ))) ⬝ᵥ x) := by rw [neg_dotProduct]
    rw [h1]
    refine congrArg Neg.neg ?_
    calc ((Mᵀ *ᵥ fun _ => (1 : ℚ)) ⬝ᵥ x)
        = ∑ c : Fin d, (∑ r : Fin d, M r c * 1) * x c := rfl
      _ = ∑ r : Fin d, (M r) ⬝ᵥ x := by
          simp_rw [mul_one, Finset.sum_mul]; rw [Finset.sum_comm]; rfl
  have hlast_le : -∑ r : Fin d, y r ≤ β := by
    have hxi := hx (Fin.last m) (Finset.mem_insert_self _ _)
    have hAl : A_aug (Fin.last m) = α := snoc_matrix_last A α
    have hbl : b_aug (Fin.last m) = β := snoc_vec_last b β
    change A_aug (Fin.last m) ⬝ᵥ x ≤ b_aug (Fin.last m) at hxi
    rwa [hAl, hbl, hα_dot] at hxi
  have hy_abs : ∀ r : Fin d, |y r| ≤ Ybnd := fun r => by
    have hy_ub : y r ≤ Bmax := le_trans (hy_le r) (le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun s => |b (eU s).1|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ r)))
    have hrest_ub : ∑ s ∈ Finset.univ.erase r, y s ≤ Bmax := by
      calc ∑ s ∈ Finset.univ.erase r, y s
          ≤ ∑ s ∈ Finset.univ.erase r, |b (eU s).1| :=
            Finset.sum_le_sum fun s _ => le_trans (hy_le s) (le_abs_self _)
        _ ≤ ∑ s : Fin d, |b (eU s).1| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _
    have hsum_split : ∑ s : Fin d, y s = y r + ∑ s ∈ Finset.univ.erase r, y s :=
      (Finset.add_sum_erase Finset.univ y (Finset.mem_univ r)).symm
    have hy_lb : -(max 0 Bmax + |β| + Bmax) ≤ y r := by
      have hB0 : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith [le_max_right (0 : ℚ) Bmax, neg_le_abs β, le_abs_self β]
    exact abs_le.mpr ⟨hy_lb, le_trans hy_ub (by
      have hB0 : 0 ≤ Bmax := Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [Ybnd]; linarith [le_max_right (0 : ℚ) Bmax, abs_nonneg β])⟩
  have hx_eq : x = M⁻¹ *ᵥ y := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hx_coord : ∀ j : Fin d, (x j) ^ 2 ≤ (∑ r : Fin d, |M⁻¹ j r|) ^ 2 * Ybnd ^ 2 := fun j => by
    have hj_abs : |x j| ≤ (∑ r : Fin d, |M⁻¹ j r|) * Ybnd := by
      rw [hx_eq]
      change |∑ r : Fin d, M⁻¹ j r * y r| ≤ _
      calc |∑ r : Fin d, M⁻¹ j r * y r|
          ≤ ∑ r : Fin d, |M⁻¹ j r * y r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin d, |M⁻¹ j r| * |y r| := Finset.sum_congr rfl fun r _ => abs_mul _ _
        _ ≤ ∑ r : Fin d, |M⁻¹ j r| * Ybnd :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hy_abs r) (abs_nonneg _)
        _ = (∑ r : Fin d, |M⁻¹ j r|) * Ybnd := by rw [← Finset.sum_mul]
    have hsq := mul_self_le_mul_self (abs_nonneg (x j)) hj_abs
    simpa [← sq, sq_abs, mul_pow] using hsq
  dsimp only [sqNorm, dotProduct]
  calc ∑ j : Fin d, x j * x j
      = ∑ j : Fin d, (x j) ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
    _ ≤ ∑ j : Fin d, (∑ r : Fin d, |M⁻¹ j r|) ^ 2 * Ybnd ^ 2 :=
        Finset.sum_le_sum fun j _ => hx_coord j
    _ = Cmat * Ybnd ^ 2 := by rw [← Finset.sum_mul]

-- Helper: lower bound on `|row ⬝ᵥ x|` when `row ⬝ᵥ x ≠ 0` using `clear_row_den_bound` and
-- `basicSol_bitSize_bound`.
private theorem row_dot_basicSol_lower {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (b : Fin m → ℚ) (U : Finset (Fin m)) (hU : IsBasis A U)
    (row : Fin d → ℚ) (rhs : ℚ) (hdot : row ⬝ᵥ basicSol A b U hU ≠ 0) :
    (2 : ℚ) ^ (-((ineqBitSize row rhs + sysBitSize A b : ℕ) : ℤ)) ≤
      |row ⬝ᵥ basicSol A b U hU| := by
  obtain ⟨D, w, _, hD_pos, hw, _, hDw_bnd⟩ := clear_row_den_bound row rhs
  obtain ⟨D_b, num_b, hDb0, hDb_le, hnum_le, hsol_eq, _, _, _⟩ := basicSol_bitSize_bound A b U hU
  let intSum : ℤ := ∑ j : Fin d, w j * num_b j
  have hmul : (D : ℚ) * (D_b : ℚ) * (row ⬝ᵥ basicSol A b U hU) = (intSum : ℚ) := by
    have hstep : (D : ℚ) * (D_b : ℚ) * (row ⬝ᵥ basicSol A b U hU) =
        ∑ j : Fin d, ((D : ℚ) * row j) * ((D_b : ℚ) * basicSol A b U hU j) := by
      dsimp only [dotProduct]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hstep]
    have hDbq : (D_b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hDb0
    simp only [intSum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => by
      rw [hw j, hsol_eq j, mul_div_cancel₀ _ hDbq]
  have hint0 : intSum ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at hmul
    rcases mul_eq_zero.mp hmul with hdd | hzero
    · rcases mul_eq_zero.mp hdd with h1 | h2
      · exact (Nat.cast_ne_zero.mpr hD_pos.ne') h1
      · exact (Int.cast_ne_zero.mpr hDb0) h2
    · exact hdot hzero
  have hint_abs : (1 : ℚ) ≤ |(intSum : ℚ)| := by
    rw [abs_intCast_eq_natAbs]; exact_mod_cast (Int.natAbs_pos.mpr hint0 : 1 ≤ intSum.natAbs)
  have hD_le_pow : (D : ℚ) ≤ (2 : ℚ) ^ ineqBitSize row rhs := by
    exact_mod_cast (le_trans (by omega : D ≤ _) hDw_bnd)
  have hDb_le_pow : |(D_b : ℚ)| ≤ (2 : ℚ) ^ sysBitSize A b := by
    rw [abs_intCast_eq_natAbs]; exact_mod_cast hDb_le
  have hprod_pos : (0 : ℚ) < (D : ℚ) * |(D_b : ℚ)| :=
    mul_pos (Nat.cast_pos.mpr hD_pos) (abs_pos.mpr (Int.cast_ne_zero.mpr hDb0))
  have hprod_le : (D : ℚ) * |(D_b : ℚ)| ≤ (2 : ℚ) ^ (ineqBitSize row rhs + sysBitSize A b) := by
    rw [pow_add]; exact mul_le_mul hD_le_pow hDb_le_pow (abs_nonneg _) (by positivity)
  have hEq : |(intSum : ℚ)| = (D : ℚ) * |(D_b : ℚ)| * |row ⬝ᵥ basicSol A b U hU| := by
    have := congrArg abs hmul
    rw [abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr hD_pos)] at this
    exact this.symm
  have hinv_le : ((2 : ℚ) ^ (ineqBitSize row rhs + sysBitSize A b))⁻¹ ≤
      ((D : ℚ) * |(D_b : ℚ)|)⁻¹ :=
    inv_anti₀ hprod_pos hprod_le
  have hdiv : ((D : ℚ) * |(D_b : ℚ)|)⁻¹ ≤ |row ⬝ᵥ basicSol A b U hU| := by
    rw [inv_le_iff_one_le_mul₀ hprod_pos, mul_comm, ← hEq]; exact hint_abs
  rw [zpow_neg, zpow_natCast]
  exact le_trans hinv_le hdiv

-- Helper: nondegeneracy in the closing-row branch with opaque `A_aug` and `b_aug`.
private theorem alg50_closing_last_nondeg {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (U : Finset (Fin m)) (hU : IsBasis A U)
    (α : Fin d → ℚ) (hα_def : α = -((basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ)))
    (β : ℚ) (hβ_def : β = (2 : ℚ) ^ (22 * sysBitSize A b + 6))
    (A_aug : Matrix (Fin (m + 1)) (Fin d) ℚ) (b_aug : Fin (m + 1) → ℚ)
    (hA_cast : ∀ i : Fin m, A_aug i.castSucc = A i) (hA_last : A_aug (Fin.last m) = α)
    (hb_cast : ∀ i : Fin m, b_aug i.castSucc = b i) (hb_last : b_aug (Fin.last m) = β)
    (W' : Finset (Fin (m + 1))) (hW' : IsBasis A_aug W') (hlast : Fin.last m ∈ W')
    (i0 : Fin m) (hi0 : i0.castSucc ∉ W') :
    A_aug i0.castSucc ⬝ᵥ basicSol A_aug b_aug W' hW' ≠ b_aug i0.castSucc := by
  classical
  let φ := sysBitSize A b
  let b_zero : Fin (m + 1) → ℚ := Fin.snoc (α := fun _ => ℚ) b 0
  let e_last : Fin (m + 1) → ℚ := fun r => if r = Fin.last m then 1 else 0
  obtain ⟨x0, hx0_eq⟩ : ∃ v, v = basicSol A_aug b_zero W' hW' := ⟨_, rfl⟩
  obtain ⟨d_vec, hd_eq⟩ : ∃ v, v = basicSol A_aug e_last W' hW' := ⟨_, rfl⟩
  have hsol_decomp : basicSol A_aug b_aug W' hW' = x0 + β • d_vec := by
    refine (eq_basicSol_of_forall_eq A_aug b_aug W' hW' fun r hr => ?_).symm
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hx0_eq, hd_eq,
      basicSol_eq_on A_aug b_zero W' hW' r hr, basicSol_eq_on A_aug e_last W' hW' r hr]
    revert hr; refine Fin.lastCases (fun _ => ?_) (fun j _ => ?_) r
    · simp [b_zero, hb_last, e_last]
    · simp [b_zero, hb_cast j, e_last, Fin.castSucc_ne_last j]
  rw [hsol_decomp, hA_cast i0, hb_cast i0, dotProduct_add, dotProduct_smul, smul_eq_mul]
  by_cases hAd : A i0 ⬝ᵥ d_vec = 0
  · intro heq
    rw [hAd, mul_zero, add_zero] at heq
    let S : Finset (Fin m) := (W'.erase (Fin.last m)).preimage Fin.castSucc
      fun _ _ _ _ h => Fin.castSucc_inj.mp h
    have hS_map : S.map Fin.castSuccEmb = W'.erase (Fin.last m) := by
      ext r; constructor
      · intro h; rcases Finset.mem_map.mp h with ⟨j, hj, rfl⟩; exact Finset.mem_preimage.mp hj
      · intro hr
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hr).1
        exact Finset.mem_map.mpr ⟨j, Finset.mem_preimage.mpr hr, rfl⟩
    have hS_card : S.card = d - 1 := by
      have h1 := Finset.card_erase_of_mem hlast; rw [hW'.1] at h1
      have hcm : (S.map Fin.castSuccEmb).card = S.card := Finset.card_map _
      rw [← hcm, hS_map, h1]
    have hS_li : LinearIndependent ℚ (fun s : S => A s.1) := by
      have hS_sub : ∀ s : S, s.1.castSucc ∈ W' :=
        fun s => Finset.mem_of_mem_erase (Finset.mem_preimage.mp s.2)
      have hcomp : (fun s : S => A s.1) = (fun r : W' => A_aug r.1) ∘
          fun s => ⟨s.1.castSucc, hS_sub s⟩ := funext fun s => (hA_cast s.1).symm
      rw [hcomp]
      exact hW'.2.comp (fun s : S => (⟨s.1.castSucc, hS_sub s⟩ : W'))
        fun a b h => Subtype.ext (Fin.castSucc_inj.mp (@congrArg (↥W') _ _ _ Subtype.val h))
    have hS_perp : ∀ s ∈ S, A s ⬝ᵥ d_vec = 0 := fun s hs => by
      have hsW : s.castSucc ∈ W'.erase (Fin.last m) := Finset.mem_preimage.mp hs
      have hs1 := (Finset.mem_erase.mp hsW).1
      have hdot := basicSol_eq_on A_aug e_last W' hW' s.castSucc (Finset.mem_of_mem_erase hsW)
      have he0 : e_last s.castSucc = 0 := by
        dsimp only [e_last]; split_ifs with he; exact (hs1 he).elim; rfl
      rw [← hd_eq, hA_cast s, he0] at hdot; exact hdot
    have hα_d : α ⬝ᵥ d_vec = 1 := by
      have hdot := basicSol_eq_on A_aug e_last W' hW' (Fin.last m) hlast
      have he1 : e_last (Fin.last m) = 1 := by
        dsimp only [e_last]; split_ifs with he; rfl; exact (he rfl).elim
      rw [← hd_eq, hA_last, he1] at hdot; exact hdot
    have hd_ne0 : d_vec ≠ 0 := fun hz => by rw [hz, dotProduct_zero] at hα_d; norm_num at hα_d
    have hdet_u : IsUnit (basisMatrix A U hU.1).det :=
      isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff A U hU.1).mpr hU)
    have hmul_ne : basisMatrix A U hU.1 *ᵥ d_vec ≠ 0 := fun hz => by
      have hinv := congrArg ((basisMatrix A U hU.1)⁻¹ *ᵥ ·) hz
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hd_ne0 hinv
    obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hmul_ne
    let j0 := (U.orderIsoOfFin hU.1 r0).1
    have hj0_ne : A j0 ⬝ᵥ d_vec ≠ 0 := by
      change basisMatrix A U hU.1 r0 ⬝ᵥ d_vec ≠ 0 at hr0; rwa [basisMatrix_row] at hr0
    have hj0_not_S : j0 ∉ S := fun hj0 => hj0_ne (hS_perp j0 hj0)
    have hj0_ne_i0 : j0 ≠ i0 := fun heq => hj0_ne (heq ▸ hAd)
    have hi0_not_S : i0 ∉ S :=
      fun hi0_s => hi0 (Finset.mem_of_mem_erase (Finset.mem_preimage.mp hi0_s))
    have hJS : IsBasis A (insert j0 S) :=
      isBasis_insert_of_dot_ne_zero hd A S hS_card hS_li hd_ne0 hS_perp j0 hj0_ne
    let t0 : ℚ := (b j0 - A j0 ⬝ᵥ x0) / (A j0 ⬝ᵥ d_vec)
    have hv_bad : basicSol A b (insert j0 S) hJS = x0 + t0 • d_vec := by
      refine (eq_basicSol_of_forall_eq A b (insert j0 S) hJS fun s hs => ?_).symm
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · dsimp only [t0]; field_simp [hj0_ne]; ring
      · have hsW : s.castSucc ∈ W'.erase (Fin.last m) := Finset.mem_preimage.mp hsS
        have hdot := basicSol_eq_on A_aug b_zero W' hW' s.castSucc (Finset.mem_of_mem_erase hsW)
        have hbs : b_zero s.castSucc = b s := snoc_vec_castSucc b 0 s
        rw [← hx0_eq, hA_cast s, hbs] at hdot
        rw [hdot, hS_perp s hsS, mul_zero, add_zero]
    have hbad_i0 : A i0 ⬝ᵥ basicSol A b (insert j0 S) hJS = b i0 := by
      rw [hv_bad, dotProduct_add, dotProduct_smul, smul_eq_mul, heq, hAd, mul_zero, add_zero]
    have hi0_not_JS : i0 ∉ insert j0 S :=
      fun h => (Finset.mem_insert.mp h).elim (fun he => hj0_ne_i0 he.symm) hi0_not_S
    exact hnd.2.2 (insert j0 S) hJS i0 hi0_not_JS hbad_i0
  · intro heq
    obtain ⟨_, hα_vec⟩ := alg50_closing_vecBitSize hd A b U hU; rw [← hα_def] at hα_vec
    have hlow_φ : 6 ≤ φ := by
      have h1 := sysBitSize_lower_of_isBasis A b hU
      have hm1 : d ≤ m := by
        simpa only [← hU.1, Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ U
      dsimp only [φ]; nlinarith [hd]
    have hsys_z : sysBitSize A_aug b_zero ≤ 4 * φ := by
      have hsum : ∑ r : Fin (m + 1), ineqBitSize (A_aug r) (b_zero r) =
          (∑ i : Fin m, ineqBitSize (A i) (b i)) + (vecBitSize α + 2) := by
        rw [Fin.sum_univ_castSucc]
        have hfirst : ∀ i : Fin m, ineqBitSize (A_aug i.castSucc) (b_zero i.castSucc) =
            ineqBitSize (A i) (b i) := fun i => by
          rw [hA_cast i]; dsimp only [b_zero]; rw [snoc_vec_castSucc]
        have hlast_r : ineqBitSize (A_aug (Fin.last m)) (b_zero (Fin.last m)) = vecBitSize α + 2 := by
          rw [hA_last]; dsimp only [b_zero]; rw [snoc_vec_last]
          dsimp only [ineqBitSize]; simp [ratBitSize, intBitSize]; omega
        rw [Finset.sum_congr rfl fun i _ => hfirst i, hlast_r]
      dsimp only [φ, sysBitSize] at hlow_φ hα_vec hsum ⊢; omega
    have hz0_bit : ratBitSize (0 : ℚ) = 1 := by simp [ratBitSize, intBitSize]
    have hsys_e : sysBitSize A_aug e_last ≤ 4 * φ := by
      have hsum : ∑ r : Fin (m + 1), ineqBitSize (A_aug r) (e_last r) ≤
          (∑ i : Fin m, ineqBitSize (A i) (b i)) + (vecBitSize α + 3) := by
        rw [Fin.sum_univ_castSucc]
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
        · have hei : e_last i.castSucc = 0 := by
            dsimp only [e_last]; split_ifs with he; exact (Fin.castSucc_ne_last i he).elim; rfl
          rw [hA_cast i, hei]; have h1 := one_le_ratBitSize (b i)
          dsimp only [ineqBitSize]; rw [hz0_bit]; omega
        · rw [hA_last]
          have he1 : e_last (Fin.last m) = 1 := by
            dsimp only [e_last]; split_ifs with he; rfl; exact (he rfl).elim
          have h1 : ratBitSize (1 : ℚ) = 2 := by
            have : (1 : ℚ) = ((1 : ℤ) : ℚ) := rfl; rw [this, ratBitSize_intCast]; decide
          rw [he1]; dsimp only [ineqBitSize]; rw [h1]; omega
      dsimp only [sysBitSize, φ] at hlow_φ hα_vec ⊢; omega
    have hrow_i0 : ineqBitSize (A i0) (b i0) ≤ φ := ineqBitSize_le_sysBitSize A b i0
    have hdot_low := row_dot_basicSol_lower A_aug e_last W' hW' (A i0) (b i0) (hd_eq ▸ hAd)
    rw [← hd_eq] at hdot_low
    have hlb : (2 : ℚ) ^ (-(5 * (φ : ℤ))) ≤ |A i0 ⬝ᵥ d_vec| :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hdot_low
    have hbig : (2 : ℚ) ^ (17 * φ + 6) ≤ |β * (A i0 ⬝ᵥ d_vec)| := by
      rw [hβ_def, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℚ) ^ (22 * φ + 6))]
      have h1 : (2 : ℚ) ^ (22 * φ + 6) * (2 : ℚ) ^ (-(5 * (φ : ℤ))) ≤
          (2 : ℚ) ^ (22 * φ + 6) * |A i0 ⬝ᵥ d_vec| := mul_le_mul_of_nonneg_left hlb (by positivity)
      have h2 : (2 : ℚ) ^ (22 * φ + 6) * (2 : ℚ) ^ (-(5 * (φ : ℤ))) = (2 : ℚ) ^ (17 * φ + 6) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; omega
      linarith
    obtain ⟨_, _, _, _, _, _, _, hx0_abs, _⟩ := basicSol_bitSize_bound A_aug b_zero W' hW'
    rw [← hx0_eq] at hx0_abs
    have hl1_i0 : l1Norm (A i0) ≤ (2 : ℚ) ^ φ := by
      have h1 := ratPowBound_mono (ineqBitSize_le_sysBitSize A b i0)
        (ratPowBound_mono (by dsimp only [ineqBitSize]; omega) (ratPowBound_l1Norm_vecBit (A i0)))
      exact le_trans (le_abs_self _) (abs_le_pow_of_ratPowBound h1)
    have hb_i0_abs : |b i0| ≤ (2 : ℚ) ^ φ :=
      abs_le_pow_of_ratPowBound (ratPowBound_of_ratBitSize (b i0) (ratBitSize_rhs_le_sysBitSize A b i0))
    have hAx0_abs : |A i0 ⬝ᵥ x0 - b i0| ≤ (2 : ℚ) ^ (5 * φ + 1) := by
      have hdot_le : |A i0 ⬝ᵥ x0| ≤ l1Norm (A i0) * (2 : ℚ) ^ (4 * φ) := by
        dsimp only [dotProduct, l1Norm]
        calc |∑ j : Fin d, A i0 j * x0 j| ≤ ∑ j : Fin d, |A i0 j * x0 j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, |A i0 j| * |x0 j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ j : Fin d, |A i0 j| * (2 : ℚ) ^ (4 * φ) := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (le_trans (hx0_abs j) (pow_le_pow_right₀ (by decide) hsys_z)) (abs_nonneg _)
          _ = (∑ j : Fin d, |A i0 j|) * (2 : ℚ) ^ (4 * φ) := by rw [← Finset.sum_mul]
      have htri := abs_sub (A i0 ⬝ᵥ x0) (b i0)
      have hpow1 : l1Norm (A i0) * (2 : ℚ) ^ (4 * φ) ≤ (2 : ℚ) ^ (5 * φ) := by
        calc l1Norm (A i0) * (2 : ℚ) ^ (4 * φ) ≤ (2 : ℚ) ^ φ * (2 : ℚ) ^ (4 * φ) :=
              mul_le_mul_of_nonneg_right hl1_i0 (by positivity)
          _ = (2 : ℚ) ^ (5 * φ) := by rw [← pow_add, show φ + 4 * φ = 5 * φ by omega]
      have hb2 : |b i0| ≤ (2 : ℚ) ^ (5 * φ) :=
        le_trans hb_i0_abs (pow_le_pow_right₀ (by decide) (by omega))
      have hpow_add : (2 : ℚ) ^ (5 * φ) + (2 : ℚ) ^ (5 * φ) = (2 : ℚ) ^ (5 * φ + 1) := by
        rw [pow_succ]; ring
      linarith
    have heq_abs : |β * (A i0 ⬝ᵥ d_vec)| = |A i0 ⬝ᵥ x0 - b i0| := by
      have : β * (A i0 ⬝ᵥ d_vec) = -(A i0 ⬝ᵥ x0 - b i0) := by linarith
      rw [this, abs_neg]
    have hpow_lt : (2 : ℚ) ^ (5 * φ + 1) < (2 : ℚ) ^ (17 * φ + 6) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith

-- Helper: adjoining a redundant inequality `α ⬝ᵥ x ≤ β` preserves `polyhedron`.
private theorem alg50_closing_polyhedron_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (α : Fin d → ℚ) (β : ℚ) (hstrict : ∀ x ∈ polyhedron A b, α ⬝ᵥ x < β) :
    polyhedron (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α))
      (Fin.snoc (α := fun _ => ℚ) b β) = polyhedron A b := by
  ext x; constructor
  · intro hx i
    have hi := hx i.castSucc
    change Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α) i.castSucc ⬝ᵥ x ≤
      Fin.snoc (α := fun _ => ℚ) b β i.castSucc at hi
    rwa [snoc_matrix_castSucc A α i, snoc_vec_castSucc b β i] at hi
  · intro hx; refine Fin.lastCases ?_ (fun i => ?_)
    · change Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α) (Fin.last m) ⬝ᵥ x ≤
        Fin.snoc (α := fun _ => ℚ) b β (Fin.last m)
      rw [snoc_matrix_last A α, snoc_vec_last b β]; exact (hstrict x hx).le
    · change Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α) i.castSucc ⬝ᵥ x ≤
        Fin.snoc (α := fun _ => ℚ) b β i.castSucc
      rw [snoc_matrix_castSucc A α i, snoc_vec_castSucc b β i]; exact hx i

-- Adjoining `α ⬝ᵥ x ≤ β` with `β = 2 ^ (22 * sysBitSize A b + 6)` preserves `IsNonDegenerateSystem`.
private theorem alg50_closing_nondegenerate {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (hbnd : IsBoundedPoly (polyhedron A b))
    (U : Finset (Fin m)) (hU : IsBasis A U) :
    let α : Fin d → ℚ := -((basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ))
    let β : ℚ := (2 : ℚ) ^ (22 * sysBitSize A b + 6)
    IsNonDegenerateSystem (Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α))
      (Fin.snoc (α := fun _ => ℚ) b β) := by
  intro α β
  let φ := sysBitSize A b
  let A_aug := Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α)
  let b_aug := Fin.snoc (α := fun _ => ℚ) b β
  have hpoly_eq := alg50_closing_polyhedron_eq A b α β (alg50_closing_strict_lt hd A b hnd hbnd U hU)
  have hne_aug : (polyhedron A_aug b_aug).Nonempty := by rw [hpoly_eq]; exact hnd.1
  have hnz_aug : ∀ k : Fin (m + 1), A_aug k ≠ 0 := Fin.lastCases
    (by dsimp only [A_aug]; rw [snoc_matrix_last A α]; exact alg50_closing_ne_zero hd A U hU)
    (fun i => by dsimp only [A_aug]; rw [snoc_matrix_castSucc A α i]; exact hnd.2.1 i)
  refine ⟨hne_aug, hnz_aug, fun W' hW' k hkW => ?_⟩
  by_cases hlast : Fin.last m ∈ W'
  · have hk_ne_last : k ≠ Fin.last m := fun heq => hkW (heq ▸ hlast)
    obtain ⟨i0, rfl⟩ := Fin.exists_castSucc_eq.mpr hk_ne_last
    exact alg50_closing_last_nondeg hd A b hnd U hU α rfl β rfl A_aug b_aug
      (snoc_matrix_castSucc A α) (snoc_matrix_last A α) (snoc_vec_castSucc b β)
      (snoc_vec_last b β) W' hW' hlast i0 hkW
  · let S : Finset (Fin m) := W'.preimage Fin.castSucc fun _ _ _ _ h => Fin.castSucc_inj.mp h
    have hS_map : S.map Fin.castSuccEmb = W' := by
      ext r; rw [Finset.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact Finset.mem_preimage.mp hj
      · intro hr
        have hr_ne : r ≠ Fin.last m := fun heq => hlast (heq ▸ hr)
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hr_ne
        exact ⟨j, Finset.mem_preimage.mpr hr, rfl⟩
    have hS_card : S.card = d := by
      rw [← S.card_map Fin.castSuccEmb, hS_map, hW'.1]
    have hS_li : LinearIndependent ℚ (fun s : S => A s.1) := by
      have hS_sub : ∀ s : S, s.1.castSucc ∈ W' := fun s => Finset.mem_preimage.mp s.2
      have hcomp : (fun s : S => A s.1) =
          (fun r : W' => A_aug r.1) ∘ fun s => ⟨s.1.castSucc, hS_sub s⟩ :=
        funext fun s => (snoc_matrix_castSucc A α s.1).symm
      rw [hcomp]
      exact hW'.2.comp (fun s : S => (⟨s.1.castSucc, hS_sub s⟩ : W'))
        fun a b h => Subtype.ext (Fin.castSucc_inj.mp (@congrArg (↥W') _ _ _ Subtype.val h))
    have hS : IsBasis A S := ⟨hS_card, hS_li⟩
    have hsol_eq : basicSol A_aug b_aug W' hW' = basicSol A b S hS := by
      refine (eq_basicSol_of_forall_eq A_aug b_aug W' hW' fun r hr => ?_).symm
      have hr_map : r ∈ S.map Fin.castSuccEmb := hS_map.symm ▸ hr
      rcases Finset.mem_map.mp hr_map with ⟨j, hjS, rfl⟩
      dsimp only [A_aug, b_aug]
      rw [Fin.castSuccEmb_apply, snoc_matrix_castSucc, snoc_vec_castSucc]
      exact basicSol_eq_on A b S hS j hjS
    rw [hsol_eq]
    revert hkW
    refine Fin.lastCases (fun _ => ?_) (fun j hjW => ?_) k
    · change Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α) (Fin.last m) ⬝ᵥ
          basicSol A b S hS ≠ Fin.snoc (α := fun _ => ℚ) b β (Fin.last m)
      rw [snoc_matrix_last, snoc_vec_last]
      obtain ⟨_, _, _, _, _, _, _, hv_abs, _⟩ := basicSol_bitSize_bound A b S hS
      obtain ⟨hα_rat, _⟩ := alg50_closing_vecBitSize hd A b U hU
      have hdot_le : |α ⬝ᵥ basicSol A b S hS| ≤ (d : ℚ) * (2 : ℚ) ^ (2 * φ) := by
        dsimp only [dotProduct]
        calc |∑ c : Fin d, α c * basicSol A b S hS c|
            ≤ ∑ c : Fin d, |α c * basicSol A b S hS c| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ c : Fin d, |α c| * |basicSol A b S hS c| :=
              Finset.sum_congr rfl fun c _ => abs_mul _ _
          _ ≤ ∑ _c : Fin d, (2 : ℚ) ^ φ * (2 : ℚ) ^ φ := Finset.sum_le_sum fun c _ =>
              mul_le_mul (abs_le_pow_of_ratPowBound (hα_rat c)) (hv_abs c) (abs_nonneg _)
                (by positivity)
          _ = (d : ℚ) * (2 : ℚ) ^ (2 * φ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_add,
                show φ + φ = 2 * φ by omega]
      have hd_le : (d : ℚ) ≤ (2 : ℚ) ^ φ := by
        have hd1 : d ≤ φ := (dim_le_sysBitSize A b).2
        exact_mod_cast le_trans hd1 Nat.lt_two_pow_self.le
      have hpow_lt : (d : ℚ) * (2 : ℚ) ^ (2 * φ) < β := by
        have h1 : (d : ℚ) * (2 : ℚ) ^ (2 * φ) ≤ (2 : ℚ) ^ (3 * φ) := by
          calc (d : ℚ) * (2 : ℚ) ^ (2 * φ) ≤ (2 : ℚ) ^ φ * (2 : ℚ) ^ (2 * φ) :=
                mul_le_mul_of_nonneg_right hd_le (by positivity)
            _ = (2 : ℚ) ^ (3 * φ) := by rw [← pow_add, show φ + 2 * φ = 3 * φ by omega]
        exact lt_of_le_of_lt h1 (pow_lt_pow_right₀ (by norm_num) (by omega))
      exact ne_of_lt (lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt hdot_le hpow_lt))
    · have hjS : j ∉ S := fun hjs => hjW (hS_map ▸ Finset.mem_map.mpr ⟨j, hjs, rfl⟩)
      change Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α) j.castSucc ⬝ᵥ
          basicSol A b S hS ≠ Fin.snoc (α := fun _ => ℚ) b β j.castSucc
      rw [snoc_matrix_castSucc, snoc_vec_castSucc]
      exact hnd.2.2 S hS j hjS

/-- **Theorem 5.1 (Nondegenerate Polytope Rock Extension via Algorithm 5.0):**
Every nonempty bounded nondegenerate rational polytope `P = polyhedron A b` (`1 ≤ d`)
admits a single closing inequality `(A_aug, b_aug)` preserving `polyhedron` and
nondegeneracy together with a computable simple linear-diameter rock extension
`Q = rockPolyhedron A_aug a b_aug` of diameter `≤ 2 * (m + 1 - d)`, polynomial bit-size
`≤ 10 ^ 8 * (sysBitSize A b + 1) ^ 5`, positive slopes `0 < a i`, `z ≤ 1` everywhere on `Q`,
and `z`-increasing edge walks of length `≤ m + 1 - (d + 1)` from every non-base vertex to
`Fin.snoc o 1`. -/
theorem theorem5_1 {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (hnd : IsNonDegenerateSystem A b) (hne : (polyhedron A b).Nonempty)
    (hbnd : IsBoundedPoly (polyhedron A b)) :
    ∃ (a : Fin (m + 1) → ℚ) (A_aug : Matrix (Fin (m + 1)) (Fin d) ℚ) (b_aug : Fin (m + 1) → ℚ)
      (o : Fin d → ℚ),
      let Q := rockPolyhedron A_aug a b_aug
      polyhedron A_aug b_aug = polyhedron A b ∧
      IsNonDegenerateSystem A_aug b_aug ∧
      IsSimplePolytope Q ∧ IsBoundedPoly Q ∧
      IsSimpleHSystem (rockMatrix A_aug a) (rockRhs b_aug) ∧
      PolyDiamLe Q (2 * (m + 1 - d)) ∧
      (∀ i : Fin (m + 1), 0 < a i) ∧
      (∀ v ∈ Q, v (Fin.last d) ≤ 1) ∧
      (∃ r_q : ℚ, 0 < r_q ∧ sqBall r_q (Fin.snoc o (1 / 2)) ⊆ Q) ∧
      Fin.snoc o 1 ∈ Q.extremePoints ℚ ∧
      (∀ v ∈ Q.extremePoints ℚ, v (Fin.last d) ≠ 0 →
        ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q v (Fin.snoc o 1) p ∧
          p.length - 1 ≤ m + 1 - (d + 1)) ∧
      rockBitSize A_aug a b_aug ≤ 10 ^ 8 * (sysBitSize A b + 1) ^ 5 := by
  classical
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨v0, hv0, _⟩ := exists_extremePoint_le_obj_of_bounded hbnd hx0 0
  let U := activeSet A b v0
  have hU : IsBasis A U := isSimpleHSystem_of_isNonDegenerate hnd v0 hv0
  have hv0_sol : basicSol A b U hU ∈ polyhedron A b := by
    have heq : v0 = basicSol A b U hU :=
      eq_basicSol_of_forall_eq A b U hU fun i hi => (Finset.mem_filter.mp hi).2
    simpa [← heq] using hv0.1
  let φ := sysBitSize A b
  let α : Fin d → ℚ := -((basisMatrix A U hU.1)ᵀ *ᵥ fun _ => (1 : ℚ))
  let β : ℚ := (2 : ℚ) ^ (22 * φ + 6)
  let A_aug := Matrix.of (Fin.snoc (α := fun _ => Fin d → ℚ) A α)
  let b_aug := Fin.snoc (α := fun _ => ℚ) b β
  have hpoly_eq := alg50_closing_polyhedron_eq A b α β (alg50_closing_strict_lt hd A b hnd hbnd U hU)
  have hnd_aug := alg50_closing_nondegenerate hd A b hnd hbnd U hU
  let I : Finset (Fin (m + 1)) := insert (Fin.last m) (U.map Fin.castSuccEmb)
  have hlast_not : Fin.last m ∉ U.map Fin.castSuccEmb := fun h => by
    rcases Finset.mem_map.mp h with ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
  have hI_card : I.card = d + 1 := by
    rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map, hU.1]
  have hbnd_I := alg50_closing_simplex_bounded A b U hU β
  obtain ⟨hϵ_pos, hball, _, ho_bit, hϵ_bit, _⟩ :=
    alg50_interior_sign_witness hd A b hnd U hU hv0_sol
  let t : ℚ := (2 : ℚ) ^ (-(7 * (φ : ℤ) + 4))
  let w : Fin d → ℚ := -((basisMatrix A U hU.1)⁻¹ *ᵥ fun _ => (1 : ℚ))
  let o : Fin d → ℚ := basicSol A b U hU + t • w
  let ϵ : ℚ := (2 : ℚ) ^ (-(10 * (φ : ℤ) + 6))
  have hball_aug : sqBall ϵ o ⊆ polyhedron A_aug b_aug := by rw [hpoly_eq]; exact hball
  obtain ⟨hsimp_poly, hconc, hdiam, ha_bit, _⟩ :=
    theorem4_1 hd A_aug b_aug hnd_aug I hI_card hbnd_I o ϵ hϵ_pos hball_aug
  obtain ⟨hbnd_q, hsimp_q, ha_pos, hwalk_q⟩ :=
    theorem4_1_witness hd A_aug b_aug hnd_aug I hI_card hbnd_I o ϵ hϵ_pos hball_aug
  let a := alg50 hd A_aug b_aug I o ϵ
  refine ⟨a, A_aug, b_aug, o, hpoly_eq, hnd_aug, hsimp_poly, hbnd_q, hsimp_q, hdiam, ha_pos,
    ?_, ?_, hconc.2.2.2.1, hwalk_q, ?_⟩
  · intro v hv
    obtain ⟨u, hu_ext, hu_le⟩ :=
      exists_extremePoint_le_obj_of_bounded hbnd_q hv (-Fin.snoc 0 1)
    have hu_z : u (Fin.last d) ≤ 1 := by
      by_cases heq : u = Fin.snoc o 1
      · simp [heq]
      · exact (hconc.2.2.2.2.1 u hu_ext heq).le
    have hvu : v (Fin.last d) ≤ u (Fin.last d) := by
      have hdv : (-Fin.snoc (0 : Fin d → ℚ) 1) ⬝ᵥ v = -v (Fin.last d) := by
        rw [neg_dotProduct]; conv_lhs => rw [← snoc_init_last v]
        rw [dotProduct_snoc, zero_dotProduct, zero_add, one_mul]
      have hdu : (-Fin.snoc (0 : Fin d → ℚ) 1) ⬝ᵥ u = -u (Fin.last d) := by
        rw [neg_dotProduct]; conv_lhs => rw [← snoc_init_last u]
        rw [dotProduct_snoc, zero_dotProduct, zero_add, one_mul]
      rw [hdu, hdv] at hu_le; linarith
    exact le_trans hvu hu_z
  · have hstrict_P : ∀ i : Fin (m + 1), A_aug i ⬝ᵥ o < b_aug i := fun i =>
      (sqBall_subset_polyhedron_row_bounds hϵ_pos hball_aug i (hnd_aug.2.1 i)).1
    have htop_mem := hconc.2.2.2.1.1
    have hstrict_Q : ∀ r : Fin (m + 2),
        rockMatrix A_aug a r ⬝ᵥ Fin.snoc o (1 / 2) < rockRhs b_aug r :=
      Fin.lastCases
        (by rw [rockMatrix_last, dotProduct_snoc, zero_dotProduct, zero_add]
            simp only [rockRhs, Fin.snoc_last]; norm_num)
        fun i => by
          rw [rockMatrix_castSucc, dotProduct_snoc]
          simp only [rockRhs, Fin.snoc_castSucc]
          have htop_i := (mem_rockPolyhedron_snoc_iff.mp htop_mem).1 i
          rw [mul_one] at htop_i
          linarith [hstrict_P i]
    exact sqBall_subset_polyhedron_of_strict (rockMatrix A_aug a) (rockRhs b_aug)
      (Fin.snoc o (1 / 2)) hstrict_Q
  · obtain ⟨_, hα_vec⟩ := alg50_closing_vecBitSize hd A b U hU
    change vecBitSize α ≤ 2 * φ at hα_vec
    have hlow_φ : 6 ≤ φ := by
      have h1 := sysBitSize_lower_of_isBasis A b hU
      have hm1 : d ≤ m := by
        simpa only [← hU.1, Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ U
      dsimp only [φ]; nlinarith [hd]
    have hβ_bit : ratBitSize β ≤ 44 * φ + 15 :=
      le_trans (ratBitSize_le_of_ratPowBound (ratPowBound_two_pow _)) (by omega)
    have hsys_aug : sysBitSize A_aug b_aug ≤ 52 * φ := by
      have hsum : ∑ i : Fin (m + 1), ineqBitSize (A_aug i) (b_aug i) ≤
          (∑ i : Fin m, ineqBitSize (A i) (b i)) + (1 + ratBitSize β + vecBitSize α) := by
        rw [Fin.sum_univ_castSucc]
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
        · dsimp only [A_aug, b_aug]; rw [snoc_matrix_castSucc, snoc_vec_castSucc]
        · dsimp only [A_aug, b_aug]; rw [snoc_matrix_last, snoc_vec_last]; rfl
      have hd_le : d ≤ φ := (dim_le_sysBitSize A b).2
      dsimp only [sysBitSize, φ] at hlow_φ hα_vec hβ_bit hd_le ⊢
      omega
    have hsum_arg : sysBitSize A_aug b_aug + vecBitSize o + ratBitSize ϵ + 1 ≤ 40 * φ ^ 2 := by
      change vecBitSize o ≤ 22 * φ ^ 2 + 14 * φ at ho_bit
      change ratBitSize ϵ ≤ 20 * φ + 15 at hϵ_bit
      have hlin : 52 * φ + (22 * φ ^ 2 + 14 * φ) + (20 * φ + 15) + 1 ≤ 40 * φ ^ 2 := by
        nlinarith only [hlow_φ]
      omega
    have ha_each : ∀ i : Fin (m + 1), ratBitSize (a i) ≤ 1440000 * φ ^ 4 := fun i => by
      have h1 := ha_bit i
      have hsq : (sysBitSize A_aug b_aug + vecBitSize o + ratBitSize ϵ + 1) ^ 2 ≤ (40 * φ ^ 2) ^ 2 :=
        Nat.pow_le_pow_left hsum_arg 2
      have hexp : 900 * (40 * φ ^ 2) ^ 2 = 1440000 * φ ^ 4 := by ring
      nlinarith only [h1, hsq, hexp]
    have hm1_le : m + 1 ≤ 50 * φ := by
      have hm := (dim_le_sysBitSize A b).1
      dsimp only [φ] at hlow_φ ⊢; omega
    have hrock_sum : ∑ r : Fin (m + 2), ineqBitSize (rockMatrix A_aug a r) (rockRhs b_aug r) ≤
        (∑ i : Fin (m + 1), (ineqBitSize (A_aug i) (b_aug i) + 1 + 1440000 * φ ^ 4)) +
          (2 * d + 5) := by
      rw [Fin.sum_univ_castSucc]
      refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
      · rw [rockMatrix_castSucc]
        simp only [rockRhs, Fin.snoc_castSucc, ineqBitSize, vecBitSize, Fin.sum_univ_castSucc,
          Fin.snoc_last]
        have := ha_each i
        omega
      · rw [rockMatrix_last]
        simp only [rockRhs, Fin.snoc_last, ineqBitSize, vecBitSize, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Pi.zero_apply]
        have hz0 : ratBitSize (0 : ℚ) = 1 := by simp [ratBitSize, intBitSize]
        have hn1 : ratBitSize (-1 : ℚ) = 2 := by
          have : (-1 : ℚ) = ((-1 : ℤ) : ℚ) := rfl
          rw [this, ratBitSize_intCast]; decide
        simp [hz0, hn1]; omega
    have hconst_sum : ∑ i : Fin (m + 1), (ineqBitSize (A_aug i) (b_aug i) + 1 + 1440000 * φ ^ 4) =
        (∑ i : Fin (m + 1), ineqBitSize (A_aug i) (b_aug i)) + (m + 1) +
          (m + 1) * (1440000 * φ ^ 4) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      omega
    have hmul5 : (m + 1) * (1440000 * φ ^ 4) ≤ 72000000 * φ ^ 5 := by
      calc (m + 1) * (1440000 * φ ^ 4) ≤ (50 * φ) * (1440000 * φ ^ 4) :=
            Nat.mul_le_mul_right _ hm1_le
        _ = 72000000 * φ ^ 5 := by ring
    have hd_le : d ≤ φ := (dim_le_sysBitSize A b).2
    have hφ_le5 : φ ≤ φ ^ 5 := by
      calc φ = φ * 1 := (mul_one φ).symm
        _ ≤ φ * φ ^ 4 := Nat.mul_le_mul_left φ (Nat.one_le_pow _ _ (by omega))
        _ = φ ^ 5 := by ring
    have haug_le : ∑ i : Fin (m + 1), ineqBitSize (A_aug i) (b_aug i) ≤ 52 * φ := by
      dsimp only [sysBitSize] at hsys_aug; omega
    have hpow5_le : φ ^ 5 ≤ (φ + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ φ) 5
    have hsr : rockBitSize A_aug a b_aug =
        (m + 2) + (d + 1) + ∑ r : Fin (m + 2), ineqBitSize (rockMatrix A_aug a r) (rockRhs b_aug r) := rfl
    change rockBitSize A_aug a b_aug ≤ 10 ^ 8 * (φ + 1) ^ 5
    omega

-- ================================================================================================
-- Section 2: Reduction to Strong LP Inputs (Theorem 5.3)
-- ================================================================================================

-- Helper: adding integer recession rays stays inside the rational polyhedron.
private theorem polyhedron_add_nsmul_ray {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    {P : Set (Fin d → ℚ)} (_hP : P = polyhedron A b) (y : Fin d → ℚ)
    (hstep : ∀ z ∈ P, z + y ∈ P) : ∀ (n : ℕ) (z : Fin d → ℚ), z ∈ P → z + (n : ℚ) • y ∈ P := by
  intro n z hz
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    have heq : z + ((n + 1 : ℕ) : ℚ) • y = (z + (n : ℚ) • y) + y := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [heq]; exact hstep _ ih

-- Augmented matrix for Theorem 5.3 (`m` shifted rows, `d` lower box, `d` upper box, `z ≥ 0`,
-- `z ≤ Λ`) in `Fin (m + (2 * d + 2)) × Fin (d + 1)`.
private def lpAugMat {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) :
    Matrix (Fin (m + (2 * d + 2))) (Fin (d + 1)) ℚ :=
  Matrix.of fun r =>
    if hm : r.1 < m then Fin.snoc (A ⟨r.1, hm⟩) (-1)
    else if hlow : r.1 < m + d then Fin.snoc (-Pi.single ⟨r.1 - m, by omega⟩ (1 : ℚ)) 0
    else if hup : r.1 < m + 2 * d then Fin.snoc (Pi.single ⟨r.1 - m - d, by omega⟩ (1 : ℚ)) 0
    else if r.1 = m + 2 * d then Fin.snoc 0 (-1)
    else Fin.snoc 0 1

-- Augmented RHS for Theorem 5.3.
private def lpAugRhs {m : ℕ} (d : ℕ) (b : Fin m → ℚ) (B Λ : ℚ) : Fin (m + (2 * d + 2)) → ℚ := fun r =>
  if hm : r.1 < m then b ⟨r.1, hm⟩
  else if r.1 < m + 2 * d then B
  else if r.1 = m + 2 * d then 0
  else Λ

private theorem lpAugMat_orig {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (i : Fin m) :
    lpAugMat A ⟨i.1, by omega⟩ = Fin.snoc (A i) (-1) := by
  ext c; dsimp only [lpAugMat]; simp [Matrix.of_apply, i.2]

private theorem lpAugMat_low {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (j : Fin d) :
    lpAugMat A ⟨m + j.1, by omega⟩ = Fin.snoc (-Pi.single j (1 : ℚ)) 0 := by
  ext c; dsimp only [lpAugMat]
  have h1 : ¬ (m + j.1 < m) := by omega
  have h2 : m + j.1 < m + d := by omega
  simp [Matrix.of_apply, h1, h2]

private theorem lpAugMat_up {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (j : Fin d) :
    lpAugMat A ⟨m + d + j.1, by omega⟩ = Fin.snoc (Pi.single j (1 : ℚ)) 0 := by
  ext c; dsimp only [lpAugMat]
  have h1 : ¬ (m + d + j.1 < m) := by omega
  have h2 : ¬ (m + d + j.1 < m + d) := by omega
  have h3 : m + d + j.1 < m + 2 * d := by omega
  simp [Matrix.of_apply, h1, h2, h3, show m + d + j.1 - m - d = j.1 by omega]

private theorem lpAugMat_z0 {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) :
    lpAugMat A ⟨m + 2 * d, by omega⟩ = Fin.snoc 0 (-1) := by
  ext c; dsimp only [lpAugMat]
  have h1 : ¬ (m + 2 * d < m) := by omega
  have h2 : ¬ (m + 2 * d < m + d) := by omega
  have h3 : ¬ (m + 2 * d < m + 2 * d) := by omega
  simp [Matrix.of_apply, h1, h2]

private theorem lpAugMat_zCap {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) :
    lpAugMat A ⟨m + 2 * d + 1, by omega⟩ = Fin.snoc 0 1 := by
  ext c; dsimp only [lpAugMat]
  have h1 : ¬ (m + 2 * d + 1 < m) := by omega
  have h2 : ¬ (m + 2 * d + 1 < m + d) := by omega
  have h3 : ¬ (m + 2 * d + 1 < m + 2 * d) := by omega
  have h4 : ¬ (m + 2 * d + 1 = m + 2 * d) := by omega
  simp [Matrix.of_apply, h1, h2, h3]

private theorem lpAugRhs_orig {m d : ℕ} (b : Fin m → ℚ) (B Λ : ℚ) (i : Fin m) :
    lpAugRhs d b B Λ ⟨i.1, by omega⟩ = b i := by
  dsimp only [lpAugRhs]; simp [i.2]

private theorem lpAugRhs_low {m d : ℕ} (b : Fin m → ℚ) (B Λ : ℚ) (j : Fin d) :
    lpAugRhs d b B Λ ⟨m + j.1, by omega⟩ = B := by
  dsimp only [lpAugRhs]; split_ifs <;> first | rfl | omega

private theorem lpAugRhs_up {m d : ℕ} (b : Fin m → ℚ) (B Λ : ℚ) (j : Fin d) :
    lpAugRhs d b B Λ ⟨m + d + j.1, by omega⟩ = B := by
  dsimp only [lpAugRhs]; split_ifs <;> first | rfl | omega

private theorem lpAugRhs_z0 {m d : ℕ} (b : Fin m → ℚ) (B Λ : ℚ) :
    lpAugRhs d b B Λ ⟨m + 2 * d, by omega⟩ = 0 := by
  dsimp only [lpAugRhs]; split_ifs <;> first | rfl | omega

private theorem lpAugRhs_zCap {m d : ℕ} (b : Fin m → ℚ) (B Λ : ℚ) :
    lpAugRhs d b B Λ ⟨m + 2 * d + 1, by omega⟩ = Λ := by
  dsimp only [lpAugRhs]; split_ifs <;> first | rfl | omega

-- Characterization of membership in the Theorem 5.3 augmented polytope.
private theorem mem_lpAugPoly_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {b : Fin m → ℚ}
    {B Λ : ℚ} (x : Fin d → ℚ) (lam : ℚ) :
    Fin.snoc x lam ∈ polyhedron (lpAugMat A) (lpAugRhs d b B Λ) ↔
      (∀ i : Fin m, A i ⬝ᵥ x - lam ≤ b i) ∧
      (∀ j : Fin d, -B ≤ x j ∧ x j ≤ B) ∧ 0 ≤ lam ∧ lam ≤ Λ := by
  constructor
  · intro hmem
    refine ⟨fun i => ?_, fun j => ⟨?_, ?_⟩, ?_, ?_⟩
    · have hi := hmem ⟨i.1, by omega⟩
      change lpAugMat A ⟨i.1, by omega⟩ ⬝ᵥ Fin.snoc x lam ≤ lpAugRhs d b B Λ ⟨i.1, by omega⟩ at hi
      rw [lpAugMat_orig, lpAugRhs_orig, dotProduct_snoc] at hi
      linarith
    · have hl := hmem ⟨m + j.1, by omega⟩
      change lpAugMat A ⟨m + j.1, by omega⟩ ⬝ᵥ Fin.snoc x lam ≤ lpAugRhs d b B Λ ⟨m + j.1, by omega⟩ at hl
      rw [lpAugMat_low, lpAugRhs_low, dotProduct_snoc, neg_dotProduct, single_dotProduct, one_mul,
        zero_mul, add_zero] at hl
      linarith
    · have hu := hmem ⟨m + d + j.1, by omega⟩
      change lpAugMat A ⟨m + d + j.1, by omega⟩ ⬝ᵥ Fin.snoc x lam ≤
        lpAugRhs d b B Λ ⟨m + d + j.1, by omega⟩ at hu
      rw [lpAugMat_up, lpAugRhs_up, dotProduct_snoc, single_dotProduct, one_mul, zero_mul, add_zero] at hu
      exact hu
    · have hz := hmem ⟨m + 2 * d, by omega⟩
      change lpAugMat A ⟨m + 2 * d, by omega⟩ ⬝ᵥ Fin.snoc x lam ≤
        lpAugRhs d b B Λ ⟨m + 2 * d, by omega⟩ at hz
      rw [lpAugMat_z0, lpAugRhs_z0, dotProduct_snoc, zero_dotProduct, zero_add, neg_mul, one_mul] at hz
      linarith
    · have hc := hmem ⟨m + 2 * d + 1, by omega⟩
      change lpAugMat A ⟨m + 2 * d + 1, by omega⟩ ⬝ᵥ Fin.snoc x lam ≤
        lpAugRhs d b B Λ ⟨m + 2 * d + 1, by omega⟩ at hc
      rw [lpAugMat_zCap, lpAugRhs_zCap, dotProduct_snoc, zero_dotProduct, zero_add, one_mul] at hc
      exact hc
  · rintro ⟨hAx, hbox, hz0, hzΛ⟩ r
    change lpAugMat A r ⬝ᵥ Fin.snoc x lam ≤ lpAugRhs d b B Λ r
    by_cases hm : r.1 < m
    · rw [show r = ⟨(⟨r.1, hm⟩ : Fin m).1, by omega⟩ from rfl, lpAugMat_orig, lpAugRhs_orig,
        dotProduct_snoc]
      have := hAx ⟨r.1, hm⟩; linarith
    · by_cases hlow : r.1 < m + d
      · let j : Fin d := ⟨r.1 - m, by omega⟩
        rw [show r = ⟨m + j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega), lpAugMat_low,
          lpAugRhs_low, dotProduct_snoc, neg_dotProduct, single_dotProduct, one_mul, zero_mul, add_zero]
        linarith [(hbox j).1]
      · by_cases hup : r.1 < m + 2 * d
        · let j : Fin d := ⟨r.1 - m - d, by omega⟩
          rw [show r = ⟨m + d + j.1, by omega⟩ from Fin.ext (by dsimp [j]; omega), lpAugMat_up,
            lpAugRhs_up, dotProduct_snoc, single_dotProduct, one_mul, zero_mul, add_zero]
          exact (hbox j).2
        · by_cases hz : r.1 = m + 2 * d
          · rw [show r = ⟨m + 2 * d, by omega⟩ from Fin.ext hz, lpAugMat_z0, lpAugRhs_z0,
              dotProduct_snoc, zero_dotProduct, zero_add, neg_mul, one_mul]
            linarith
          · have hr2 : r.1 < m + (2 * d + 2) := r.2
            have hval : r.1 = m + 2 * d + 1 := by omega
            rw [show r = ⟨m + 2 * d + 1, by omega⟩ from Fin.ext hval, lpAugMat_zCap,
              lpAugRhs_zCap, dotProduct_snoc, zero_dotProduct, zero_add, one_mul]
            exact hzΛ

-- Helper: isolated power-of-two arithmetic for initial feasible box point `v0` in Theorem 5.3.
private theorem theorem5_3_v0_pow_le (φ ψc V_bnd : ℕ) :
    (2 : ℚ) ^ φ * (2 : ℚ) ^ (2 * ψc + 3 * V_bnd + 6) + (2 : ℚ) ^ φ ≤
      (2 : ℚ) ^ (4 * φ + 4 * ψc + 3 * V_bnd + 12) := by
  have h1 : (2 : ℚ) ^ φ * (2 : ℚ) ^ (2 * ψc + 3 * V_bnd + 6) =
      (2 : ℚ) ^ (φ + 2 * ψc + 3 * V_bnd + 6) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℚ) ^ φ ≤ (2 : ℚ) ^ (φ + 2 * ψc + 3 * V_bnd + 6) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (2 : ℚ) ^ (φ + 2 * ψc + 3 * V_bnd + 6) + (2 : ℚ) ^ (φ + 2 * ψc + 3 * V_bnd + 6) =
      (2 : ℚ) ^ (φ + 2 * ψc + 3 * V_bnd + 7) := by
    have hp : (2 : ℚ) ^ (φ + 2 * ψc + 3 * V_bnd + 7) =
        (2 : ℚ) ^ (φ + 2 * ψc + 3 * V_bnd + 6) * 2 := pow_succ _ _
    linarith only [hp]
  have h4 : (2 : ℚ) ^ (φ + 2 * ψc + 3 * V_bnd + 7) ≤
      (2 : ℚ) ^ (4 * φ + 4 * ψc + 3 * V_bnd + 12) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [h1, h2, h3, h4]

-- Helper: split an augmented sum over `Fin (m + (2 * d + 2))` into the 5 constraint blocks.
private theorem sum_lpAug_split {m d : ℕ} (f : Fin (m + (2 * d + 2)) → ℕ) :
    ∑ r : Fin (m + (2 * d + 2)), f r =
      (∑ i : Fin m, f ⟨i.1, by omega⟩) +
      (∑ j : Fin d, f ⟨m + j.1, by omega⟩) +
      (∑ j : Fin d, f ⟨m + d + j.1, by omega⟩) +
      f ⟨m + 2 * d, by omega⟩ + f ⟨m + 2 * d + 1, by omega⟩ := by
  have hs1 : ∑ r : Fin (m + (2 * d + 2)), f r =
      (∑ i : Fin m, f ⟨i.1, by omega⟩) + ∑ t : Fin (2 * d + 2), f ⟨m + t.1, by omega⟩ := by
    rw [Fin.sum_univ_add f]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (by simp)))
      (Finset.sum_congr rfl fun t _ => congrArg f (Fin.ext (by simp)))
  let g : Fin ((2 * d + 1) + 1) → ℕ := fun t => f ⟨m + t.1, by omega⟩
  have hs2 : ∑ t : Fin (2 * d + 2), f ⟨m + t.1, by omega⟩ =
      (∑ s : Fin (2 * d), f ⟨m + s.1, by omega⟩) +
        f ⟨m + 2 * d, by omega⟩ + f ⟨m + 2 * d + 1, by omega⟩ := by
    change ∑ t : Fin ((2 * d + 1) + 1), g t = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [g, Fin.val_castSucc, Fin.val_last]
    rw [show (⟨m + (2 * d + 1), by omega⟩ : Fin (m + (2 * d + 2))) =
      ⟨m + 2 * d + 1, by omega⟩ from Fin.ext (Nat.add_assoc m (2 * d) 1).symm]
  have hs3 : ∑ s : Fin (2 * d), f ⟨m + s.1, by omega⟩ =
      (∑ j : Fin d, f ⟨m + j.1, by omega⟩) + ∑ j : Fin d, f ⟨m + d + j.1, by omega⟩ := by
    let e : Fin (d + d) ≃ Fin (2 * d) := finCongr (by ring)
    have he1 := Equiv.sum_comp e (fun s : Fin (2 * d) => f ⟨m + s.1, by omega⟩)
    rw [← he1, Fin.sum_univ_add (fun s : Fin (d + d) => f ⟨m + (e s).1, by omega⟩)]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [e])))
      (Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext (by simp [e]; omega)))
  omega

-- Helper: isolated exponential equalities for Theorem 5.3 with opaque exponents.
private theorem theorem5_3_B_mul_pow (ψc V_bnd : ℕ) :
    (2 : ℚ) ^ ψc * (2 : ℚ) ^ (2 * ψc + 3 * V_bnd + 6) = (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 6) := by
  rw [← pow_add]; congr 1; omega

private theorem theorem5_3_M_mul_pow (φ_aug ψc V_bnd : ℕ) :
    (2 : ℚ) ^ (φ_aug + 3 * ψc + 3 * V_bnd + 10) * (2 : ℚ) ^ (-(φ_aug : ℤ)) =
      (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 10) := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; omega

-- Helpers: isolated bit-size & power bounds for Theorem 5.3 without ambient let-bindings.
private theorem sum_ratBitSize_le_vecBitSize {d : ℕ} (v : Fin d → ℚ) :
    ∑ r : Fin d, ratBitSize (v r) ≤ vecBitSize v := by dsimp only [vecBitSize]; omega

private theorem theorem5_3_N_pow_le {d ψc φ : ℕ} (hd : 1 ≤ d) (hφ : d ≤ φ) :
    let V_bnd := 4 * d ^ 2 * φ
    1 + (2 * d * 2 ^ (ψc + V_bnd) * 2 ^ ψc + 1) ≤ 2 ^ (2 * ψc + 2 * V_bnd + 6) := by
  intro V_bnd
  have hd_le_V : d ≤ 2 ^ V_bnd := le_trans (by dsimp only [V_bnd]; nlinarith [hd, hφ]) Nat.lt_two_pow_self.le
  have hprod : 2 * d * 2 ^ (ψc + V_bnd) * 2 ^ ψc ≤ 2 * 2 ^ V_bnd * 2 ^ (ψc + V_bnd) * 2 ^ ψc :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd_le_V))
  have hpow : 2 * 2 ^ V_bnd * 2 ^ (ψc + V_bnd) * 2 ^ ψc = 2 ^ (2 * ψc + 2 * V_bnd + 1) := by
    calc (2 : ℕ) * 2 ^ V_bnd * 2 ^ (ψc + V_bnd) * 2 ^ ψc
        = 2 ^ 1 * 2 ^ V_bnd * 2 ^ (ψc + V_bnd) * 2 ^ ψc := by simp only [pow_one]
      _ = 2 ^ (1 + V_bnd + (ψc + V_bnd) + ψc) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ = 2 ^ (2 * ψc + 2 * V_bnd + 1) := by congr 1; omega
  have h11 : (1 + 1 : ℕ) ≤ 2 ^ (2 * ψc + 2 * V_bnd + 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have h3 : 2 * 2 ^ (2 * ψc + 2 * V_bnd + 1) ≤ 2 ^ (2 * ψc + 2 * V_bnd + 6) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem theorem5_3_z_box_bound {d ψc φ : ℕ} (hd : 1 ≤ d) (hφ : d ≤ φ)
    {x r : ℚ} (hx : |x| ≤ (2 : ℚ) ^ (4 * d ^ 2 * φ)) (hr : |r| ≤ (2 : ℚ) ^ (4 * d ^ 2 * φ)) :
    let V_bnd := 4 * d ^ 2 * φ
    let N : ℕ := 2 * d * 2 ^ (ψc + V_bnd) * 2 ^ ψc + 1
    |x + (N : ℚ) * r| ≤ (2 : ℚ) ^ (2 * ψc + 3 * V_bnd + 6) := by
  intro V_bnd N
  have hN_le : 1 + N ≤ 2 ^ (2 * ψc + 2 * V_bnd + 6) := theorem5_3_N_pow_le hd hφ
  have htri : |x + (N : ℚ) * r| ≤ (1 + (N : ℚ)) * (2 : ℚ) ^ V_bnd := by
    calc |x + (N : ℚ) * r|
        ≤ |x| + |(N : ℚ) * r| := abs_add_le _ _
      _ = |x| + (N : ℚ) * |r| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℚ) ≤ (N : ℚ))]
      _ ≤ (2 : ℚ) ^ V_bnd + (N : ℚ) * (2 : ℚ) ^ V_bnd :=
          by linarith [hx, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)]
      _ = (1 + (N : ℚ)) * (2 : ℚ) ^ V_bnd := by ring
  have hNq : (1 + (N : ℚ)) ≤ (2 : ℚ) ^ (2 * ψc + 2 * V_bnd + 6) := by exact_mod_cast hN_le
  have h1 := mul_le_mul_of_nonneg_right hNq (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ V_bnd)
  have h2 : (2 : ℚ) ^ (2 * ψc + 2 * V_bnd + 6) * (2 : ℚ) ^ V_bnd =
      (2 : ℚ) ^ (2 * ψc + 3 * V_bnd + 6) := by rw [← pow_add]; congr 1; omega
  exact le_trans htri (h1.trans_eq h2)

-- Isolated pure Nat polynomial comparison for Theorem 5.3 bit-size.
private theorem poly_5_3_le {d φ ψc : ℕ} (hd : 1 ≤ d) :
    48 * d ^ 3 * φ + 24 * d ^ 2 * φ + 8 * d * ψc + 8 * ψc + 12 * φ + 6 * d ^ 2 + 44 * d + 40 ≤
      200 * d ^ 3 * (φ + ψc + 1) ^ 2 := by
  have hd2 : d ^ 2 ≤ d ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hd1 : d ≤ d ^ 3 := le_trans (by simpa only [sq] using Nat.le_mul_of_pos_left d (by omega)) hd2
  have h1 : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
  have hφ : φ ≤ (φ + ψc + 1) ^ 2 := by rw [sq]; exact le_trans (by omega) (Nat.le_mul_self _)
  have hψ : ψc ≤ (φ + ψc + 1) ^ 2 := by rw [sq]; exact le_trans (by omega) (Nat.le_mul_self _)
  have h1s : 1 ≤ (φ + ψc + 1) ^ 2 := by rw [sq]; exact le_trans (by omega) (Nat.le_mul_self _)
  have m0 := Nat.mul_le_mul_left (d ^ 3) hφ; have m1 := Nat.mul_le_mul hd2 hφ
  have m2 := Nat.mul_le_mul hd1 hψ; have m3 := Nat.mul_le_mul h1 hψ
  have m4 := Nat.mul_le_mul h1 hφ; have m5 := Nat.mul_le_mul hd2 h1s
  have m6 := Nat.mul_le_mul hd1 h1s; have m7 := Nat.mul_le_mul h1 h1s
  rw [one_mul] at m3 m4 m7; rw [mul_one] at m5 m6
  rw [mul_assoc 48, mul_assoc 24, mul_assoc 8, mul_assoc 200]
  linarith only [m0, m1, m2, m3, m4, m5, m6, m7]

-- Helper: polynomial bit-size bound on `(lpAugMat A, lpAugRhs d b B Λ)` with opaque `B, Λ`.
private theorem theorem5_3_sysBitSize_le {m d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ) (B Λ : ℚ)
    (hB_bit : ratBitSize B ≤ 4 * vecBitSize c + 6 * (4 * d ^ 2 * sysBitSize A b) + 15)
    (hΛ_bit : ratBitSize Λ ≤
      8 * sysBitSize A b + 8 * vecBitSize c + 6 * (4 * d ^ 2 * sysBitSize A b) + 27) :
    let φ := sysBitSize A b
    let ψc := vecBitSize c
    sysBitSize (lpAugMat A) (lpAugRhs d b B Λ) ≤ 200 * d ^ 3 * (φ + ψc + 1) ^ 2 := by
  intro φ ψc
  let V_bnd := 4 * d ^ 2 * φ
  change ratBitSize B ≤ 4 * ψc + 6 * V_bnd + 15 at hB_bit
  change ratBitSize Λ ≤ 8 * φ + 8 * ψc + 6 * V_bnd + 27 at hΛ_bit
  let A_aug := lpAugMat A
  let b_aug := lpAugRhs d b B Λ
  have hψc_low : 2 * d ≤ ψc := two_mul_le_vecBitSize c
  have hφ_low : d ≤ φ := (dim_le_sysBitSize A b).2
  have hm_le : m ≤ φ := (dim_le_sysBitSize A b).1
  have hrat0 : ratBitSize (0 : ℚ) = 1 := by simp [ratBitSize, intBitSize]
  have hrat1 : ratBitSize (1 : ℚ) = 2 := by
    rw [show (1 : ℚ) = ((1 : ℤ) : ℚ) from rfl, ratBitSize_intCast]; decide
  have hratn1 : ratBitSize (-1 : ℚ) = 2 := by
    rw [show (-1 : ℚ) = ((-1 : ℤ) : ℚ) from rfl, ratBitSize_intCast]; decide
  have hvec_single : ∀ (j : Fin d) (s : ℚ), ratBitSize s ≤ 2 →
      vecBitSize (Fin.snoc (fun r => if r = j then s else 0) (0 : ℚ)) ≤ 3 * d + 2 := fun j s hs => by
    dsimp only [vecBitSize]; rw [Fin.sum_univ_castSucc, Fin.snoc_last]; simp only [Fin.snoc_castSucc]
    have hsum_j : ∑ r : Fin d, ratBitSize (if r = j then s else (0 : ℚ)) ≤ 2 * d :=
      le_trans (Finset.sum_le_sum fun r _ => by split_ifs <;> omega)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
    rw [hrat0]; omega
  have hsum_split := sum_lpAug_split fun r => ineqBitSize (A_aug r) (b_aug r)
  have horig : ∑ i : Fin m, ineqBitSize (A_aug ⟨i.1, by omega⟩) (b_aug ⟨i.1, by omega⟩) ≤
      (∑ i : Fin m, ineqBitSize (A i) (b i)) + 3 * m := by
    calc ∑ i : Fin m, ineqBitSize (A_aug ⟨i.1, by omega⟩) (b_aug ⟨i.1, by omega⟩)
        ≤ ∑ i : Fin m, (ineqBitSize (A i) (b i) + 3) := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [A_aug, b_aug]; rw [lpAugMat_orig, lpAugRhs_orig]
          simp only [ineqBitSize, vecBitSize, Fin.sum_univ_castSucc, Fin.snoc_last,
            Fin.snoc_castSucc, hratn1]; omega
      _ = (∑ i : Fin m, ineqBitSize (A i) (b i)) + 3 * m := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rw [smul_eq_mul]; omega
  have hunit_sum : ∀ (f_row : Fin d → Fin (d + 1) → ℚ),
      (∀ j, ∃ s : ℚ, ratBitSize s ≤ 2 ∧ f_row j = Fin.snoc (fun r => if r = j then s else 0) 0) →
      ∑ j : Fin d, ineqBitSize (f_row j) B ≤ d * (3 * d + 3 + (4 * ψc + 6 * V_bnd + 15)) := fun f_row hf => by
    calc ∑ j : Fin d, ineqBitSize (f_row j) B
        ≤ ∑ _j : Fin d, (3 * d + 3 + (4 * ψc + 6 * V_bnd + 15)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rcases hf j with ⟨s, hs, hj⟩; have hv := hvec_single j s hs
          rw [hj]; dsimp only [ineqBitSize]; omega
      _ = d * (3 * d + 3 + (4 * ψc + 6 * V_bnd + 15)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlow_sum : ∑ j : Fin d, ineqBitSize (A_aug ⟨m + j.1, by omega⟩) (b_aug ⟨m + j.1, by omega⟩) ≤
      d * (3 * d + 3 + (4 * ψc + 6 * V_bnd + 15)) := by
    simp_rw [show ∀ j : Fin d, b_aug ⟨m + j.1, by omega⟩ = B from lpAugRhs_low b B Λ]
    refine hunit_sum _ fun j => ⟨-1, by rw [hratn1], ?_⟩
    dsimp only [A_aug]; rw [lpAugMat_low]
    ext k; refine Fin.lastCases (by simp) (fun r => ?_) k
    simp only [Fin.snoc_castSucc, Pi.neg_apply, Pi.single_apply, eq_comm]; split_ifs <;> ring
  have hup_sum : ∑ j : Fin d, ineqBitSize (A_aug ⟨m + d + j.1, by omega⟩) (b_aug ⟨m + d + j.1, by omega⟩) ≤
      d * (3 * d + 3 + (4 * ψc + 6 * V_bnd + 15)) := by
    simp_rw [show ∀ j : Fin d, b_aug ⟨m + d + j.1, by omega⟩ = B from lpAugRhs_up b B Λ]
    refine hunit_sum _ fun j => ⟨1, by rw [hrat1], ?_⟩
    dsimp only [A_aug]; rw [lpAugMat_up]
    ext k; refine Fin.lastCases (by simp) (fun r => ?_) k
    simp only [Fin.snoc_castSucc, Pi.single_apply, eq_comm]
  have hz0_bnd : ineqBitSize (A_aug ⟨m + 2 * d, by omega⟩) (b_aug ⟨m + 2 * d, by omega⟩) ≤ 2 * d + 5 := by
    dsimp only [A_aug, b_aug]; rw [lpAugMat_z0, lpAugRhs_z0]
    simp only [ineqBitSize, vecBitSize, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
      Pi.zero_apply, hrat0, hratn1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]; omega
  have hzC_bnd : ineqBitSize (A_aug ⟨m + 2 * d + 1, by omega⟩) (b_aug ⟨m + 2 * d + 1, by omega⟩) ≤
      2 * d + 4 + (8 * φ + 8 * ψc + 6 * V_bnd + 27) := by
    dsimp only [A_aug, b_aug]; rw [lpAugMat_zCap, lpAugRhs_zCap]
    simp only [ineqBitSize, vecBitSize, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
      Pi.zero_apply, hrat0, hrat1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]; omega
  have hprod1 : d * (3 * d + 3 + (4 * ψc + 6 * (4 * d ^ 2 * φ) + 15)) =
      3 * d ^ 2 + 18 * d + 4 * d * ψc + 24 * d ^ 3 * φ := by ring
  have htot_le : sysBitSize A_aug b_aug ≤
      48 * d ^ 3 * φ + 24 * d ^ 2 * φ + 8 * d * ψc + 8 * ψc + 12 * φ + 6 * d ^ 2 + 44 * d + 40 := by
    have hm_sum : (∑ i : Fin m, ineqBitSize (A i) (b i)) + m + d = φ := by dsimp only [φ, sysBitSize]; omega
    change m + (2 * d + 2) + (d + 1) + ∑ r, ineqBitSize (A_aug r) (b_aug r) ≤ _
    rw [hsum_split]
    dsimp only [V_bnd] at hlow_sum hup_sum hzC_bnd
    linarith only [horig, hlow_sum, hup_sum, hz0_bnd, hzC_bnd, hprod1, hm_sum, hφ_low, hm_le]
  exact le_trans htot_le (poly_5_3_le hd)

/-- **Theorem 5.3 (Strongly Polynomial Reduction of Arbitrary Rational LPs to Strong Form):**
Given an arbitrary rational inequality system `A x ≤ b` and objective `c` over `Fin d → ℚ`
(`1 ≤ d`), adding slack variable `λ ≥ 0` and an explicit Schrijver bounding box yields a
polynomial-bit-size `IsStrongInput` system `(A_aug, b_aug, c_aug)` in `Fin (d + 1) → ℚ`
with `m + 2 * d + 2` rows whose `c_aug`-optimal extreme points classify infeasibility,
unboundedness below, and finite optimality of `(A, b, c)`. -/
theorem theorem5_3 {m d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (c : Fin d → ℚ) :
    ∃ (A_aug : Matrix (Fin (m + (2 * d + 2))) (Fin (d + 1)) ℚ)
      (b_aug : Fin (m + (2 * d + 2)) → ℚ) (c_aug : Fin (d + 1) → ℚ) (thresh : ℚ),
      let φ := sysBitSize A b
      let ψc := vecBitSize c
      IsStrongInput A_aug b_aug c_aug ∧
      sysBitSize A_aug b_aug ≤ 200 * d ^ 3 * (φ + ψc + 1) ^ 2 ∧
      vecBitSize c_aug ≤ 500 * d ^ 3 * (φ + ψc + 1) ^ 2 ∧
      0 < thresh ∧
      ∀ v ∈ (polyhedron A_aug b_aug).extremePoints ℚ,
        (∀ y ∈ polyhedron A_aug b_aug, c_aug ⬝ᵥ v ≤ c_aug ⬝ᵥ y) →
        ((0 < v (Fin.last d) → polyhedron A b = ∅) ∧
          (v (Fin.last d) = 0 ∧ c ⬝ᵥ Fin.init v < -thresh →
            ∀ L : ℚ, ∃ x ∈ polyhedron A b, c ⬝ᵥ x ≤ L) ∧
          (v (Fin.last d) = 0 ∧ -thresh ≤ c ⬝ᵥ Fin.init v →
            Fin.init v ∈ polyhedron A b ∧ ∀ x ∈ polyhedron A b, c ⬝ᵥ Fin.init v ≤ c ⬝ᵥ x)) := by
  classical
  let φ := sysBitSize A b
  let ψc := vecBitSize c
  let V_bnd := 4 * d ^ 2 * φ
  let B : ℚ := (2 : ℚ) ^ (2 * ψc + 3 * V_bnd + 6)
  let Λ : ℚ := (2 : ℚ) ^ (4 * φ + 4 * ψc + 3 * V_bnd + 12)
  let A_aug := lpAugMat A
  let b_aug := lpAugRhs d b B Λ
  have hB_pos : 0 < B := by positivity
  have hΛ_pos : 0 < Λ := by positivity
  have hφ_in : φ ∈ facetSizeSet (polyhedron A b) :=
    ⟨(dim_le_sysBitSize A b).2, m, A, b, rfl, fun i => ineqBitSize_le_sysBitSize A b i⟩
  obtain ⟨k, l, xv, yv, hMW, hxv_bit, hyv_bit, hy_rec⟩ := schrijver_rational_vrep_bitSize_bound hφ_in
  have hxv_abs : ∀ (i : Fin k) (j : Fin d), |xv i j| ≤ (2 : ℚ) ^ V_bnd := fun i j =>
    abs_le_pow_of_ratPowBound (ratPowBound_of_ratBitSize (xv i j)
      (le_trans (ratBitSize_le_vecBitSize (xv i) j) (hxv_bit i)))
  have hyv_abs : ∀ (j : Fin l) (r : Fin d), |intVecToRat (yv j) r| ≤ (2 : ℚ) ^ V_bnd := fun j r =>
    abs_le_pow_of_ratPowBound (ratPowBound_of_ratBitSize _
      (le_trans (ratBitSize_le_vecBitSize _ r) (hyv_bit j)))
  have hc_abs : ∀ r : Fin d, |c r| ≤ (2 : ℚ) ^ ψc := fun r =>
    abs_le_pow_of_ratPowBound (ratPowBound_of_ratBitSize (c r) (ratBitSize_le_vecBitSize c r))
  have hl1_c : l1Norm c ≤ (2 : ℚ) ^ ψc :=
    le_trans (le_abs_self _) (abs_le_pow_of_ratPowBound (ratPowBound_l1Norm_vecBit c))
  let v0 : Fin (d + 1) → ℚ := Fin.snoc (fun _ => -B) Λ
  have hv0_mem : v0 ∈ polyhedron A_aug b_aug := by
    rw [show v0 = Fin.snoc (fun _ => -B) Λ from rfl, mem_lpAugPoly_iff]
    refine ⟨fun i => ?_, fun j => ⟨le_refl (-B), by linarith only [hB_pos]⟩, hΛ_pos.le, le_refl Λ⟩
    have hl1_i : l1Norm (A i) ≤ (2 : ℚ) ^ φ := by
      have h1 := ratPowBound_mono (ineqBitSize_le_sysBitSize A b i)
        (ratPowBound_mono (by dsimp only [ineqBitSize]; omega) (ratPowBound_l1Norm_vecBit (A i)))
      exact le_trans (le_abs_self _) (abs_le_pow_of_ratPowBound h1)
    have hb_i : |b i| ≤ (2 : ℚ) ^ φ :=
      abs_le_pow_of_ratPowBound (ratPowBound_of_ratBitSize (b i) (ratBitSize_rhs_le_sysBitSize A b i))
    have hdot_le : |A i ⬝ᵥ fun _ => -B| ≤ (2 : ℚ) ^ φ * B := by
      dsimp only [dotProduct, l1Norm]
      calc |∑ j : Fin d, A i j * (-B)|
          ≤ ∑ j : Fin d, |A i j * (-B)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |A i j| * B := Finset.sum_congr rfl fun j _ => by
            rw [abs_mul, abs_neg, abs_of_pos hB_pos]
        _ = (∑ j : Fin d, |A i j|) * B := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 : ℚ) ^ φ * B := mul_le_mul_of_nonneg_right hl1_i hB_pos.le
    have hsum_le : (2 : ℚ) ^ φ * B + (2 : ℚ) ^ φ ≤ Λ := theorem5_3_v0_pow_le φ ψc V_bnd
    linarith only [(abs_le.mp hdot_le).2, (abs_le.mp hb_i).1, hsum_le]
  have hnz : ∀ r : Fin (m + (2 * d + 2)), A_aug r ≠ 0 := fun r hr => by
    by_cases hm : r.1 < m
    · let idx : Fin m := ⟨r.1, hm⟩
      have hrow : A_aug r = Fin.snoc (A idx) (-1) := lpAugMat_orig A idx
      have he := congrFun hr (Fin.last d)
      rw [hrow, Fin.snoc_last] at he; norm_num at he
    · by_cases hlow : r.1 < m + d
      · let j : Fin d := ⟨r.1 - m, by omega⟩
        have heq : r = ⟨m + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hrow : A_aug r = Fin.snoc (-Pi.single j (1 : ℚ)) 0 := heq ▸ lpAugMat_low A j
        have he := congrFun hr j.castSucc
        rw [hrow, Fin.snoc_castSucc] at he; simp at he
      · by_cases hup : r.1 < m + 2 * d
        · let j : Fin d := ⟨r.1 - m - d, by omega⟩
          have heq : r = ⟨m + d + j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hrow : A_aug r = Fin.snoc (Pi.single j (1 : ℚ)) 0 := heq ▸ lpAugMat_up A j
          have he := congrFun hr j.castSucc
          rw [hrow, Fin.snoc_castSucc] at he; simp at he
        · by_cases hz : r.1 = m + 2 * d
          · have heq : r = ⟨m + 2 * d, by omega⟩ := Fin.ext hz
            have hrow : A_aug r = Fin.snoc 0 (-1) := heq ▸ lpAugMat_z0 A
            have he := congrFun hr (Fin.last d)
            rw [hrow, Fin.snoc_last] at he; norm_num at he
          · have hr2 : r.1 < m + (2 * d + 2) := r.2
            have hval : r.1 = m + 2 * d + 1 := by omega
            have heq : r = ⟨m + 2 * d + 1, by omega⟩ := Fin.ext hval
            have hrow : A_aug r = Fin.snoc 0 1 := heq ▸ lpAugMat_zCap A
            have he := congrFun hr (Fin.last d)
            rw [hrow, Fin.snoc_last] at he; norm_num at he
  let U_init : Finset (Fin (m + (2 * d + 2))) :=
    insert ⟨m + 2 * d + 1, by omega⟩
      (Finset.univ.image fun j : Fin d => ⟨m + j.1, by omega⟩)
  have hU_init : IsBasis A_aug U_init := by
    have hnot : (⟨m + 2 * d + 1, by omega⟩ : Fin (m + (2 * d + 2))) ∉
        Finset.univ.image fun j : Fin d => ⟨m + j.1, by omega⟩ := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, Fin.ext_iff]
      intro j hj; omega
    have hinj : Function.Injective (fun j : Fin d => (⟨m + j.1, by omega⟩ : Fin (m + (2 * d + 2)))) :=
      fun j₁ j₂ h => Fin.ext (by
        have hv : (⟨m + j₁.1, by omega⟩ : Fin (m + (2 * d + 2))).1 =
            (⟨m + j₂.1, by omega⟩ : Fin (m + (2 * d + 2))).1 := congrArg Fin.val h
        dsimp only at hv; omega)
    have hcard : U_init.card = d + 1 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
    refine isBasis_of_ker_eq_zero A_aug U_init hcard fun w hw => ?_
    let eU := U_init.orderIsoOfFin hcard
    have hw_row : ∀ r ∈ U_init, A_aug r ⬝ᵥ w = 0 := fun r hr => by
      have h0 := congrFun hw (eU.symm ⟨r, hr⟩)
      change basisMatrix A_aug U_init hcard (eU.symm ⟨r, hr⟩) ⬝ᵥ w = 0 at h0
      rwa [basisMatrix_row, congrArg Subtype.val (eU.apply_symm_apply ⟨r, hr⟩)] at h0
    have hw_last : w (Fin.last d) = 0 := by
      have h1 := hw_row ⟨m + 2 * d + 1, by omega⟩ (Finset.mem_insert_self _ _)
      dsimp only [A_aug] at h1
      rw [lpAugMat_zCap, ← snoc_init_last w, dotProduct_snoc, zero_dotProduct, zero_add,
        one_mul] at h1
      exact h1
    have hw_init : ∀ j : Fin d, w j.castSucc = 0 := fun j => by
      have h1 := hw_row ⟨m + j.1, by omega⟩ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
      dsimp only [A_aug] at h1
      rw [lpAugMat_low, ← snoc_init_last w, dotProduct_snoc, neg_dotProduct, single_dotProduct,
        one_mul, zero_mul, add_zero, Fin.init_def] at h1
      linarith
    ext c; exact Fin.lastCases hw_last hw_init c
  have hbnd_aug : IsBoundedPoly (polyhedron A_aug b_aug) := by
    refine ⟨(d : ℚ) * B ^ 2 + Λ ^ 2, fun v hv => ?_⟩
    rw [← snoc_init_last v] at hv ⊢
    obtain ⟨_, hbox, hz0, hzΛ⟩ := (mem_lpAugPoly_iff (Fin.init v) (v (Fin.last d))).mp hv
    rw [sqNorm_snoc]
    have hsq_init : sqNorm (Fin.init v) ≤ (d : ℚ) * B ^ 2 := by
      dsimp only [sqNorm, dotProduct]
      calc ∑ j : Fin d, Fin.init v j * Fin.init v j
          = ∑ j : Fin d, (Fin.init v j) ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
        _ ≤ ∑ _j : Fin d, B ^ 2 := Finset.sum_le_sum fun j _ => by
            have hj := abs_le.mpr (hbox j)
            have := mul_self_le_mul_self (abs_nonneg (Fin.init v j)) hj
            simpa [← sq, sq_abs] using this
        _ = (d : ℚ) * B ^ 2 := by simp [Finset.sum_const]
    have hz_sq : (v (Fin.last d)) ^ 2 ≤ Λ ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self hz0 hzΛ
    linarith
  have hsys_aug : sysBitSize A_aug b_aug ≤ 200 * d ^ 3 * (φ + ψc + 1) ^ 2 := by
    have hB_bit : ratBitSize B ≤ 4 * ψc + 6 * V_bnd + 15 :=
      le_trans (ratBitSize_le_of_ratPowBound (ratPowBound_two_pow _)) (by omega)
    have hΛ_bit : ratBitSize Λ ≤ 8 * φ + 8 * ψc + 6 * V_bnd + 27 :=
      le_trans (ratBitSize_le_of_ratPowBound (ratPowBound_two_pow _)) (by omega)
    exact theorem5_3_sysBitSize_le hd A b c B Λ hB_bit hΛ_bit
  let φ_aug := sysBitSize A_aug b_aug
  let M_pen : ℚ := (2 : ℚ) ^ (φ_aug + 3 * ψc + 3 * V_bnd + 10)
  let c_aug : Fin (d + 1) → ℚ := Fin.snoc c M_pen
  have hM_pos : 0 < M_pen := by positivity
  have hc_ne : c_aug ≠ 0 := fun hz => by
    have h0 := congrFun hz (Fin.last d); simp only [c_aug, Fin.snoc_last, Pi.zero_apply] at h0; linarith
  have hc_bit : vecBitSize c_aug ≤ 500 * d ^ 3 * (φ + ψc + 1) ^ 2 := by
    have hM_bit : ratBitSize M_pen ≤ 2 * (φ_aug + 3 * ψc + 3 * V_bnd + 10) + 3 :=
      ratBitSize_le_of_ratPowBound (ratPowBound_two_pow _)
    have hc_sum : vecBitSize c_aug = ψc + 1 + ratBitSize M_pen := by
      dsimp only [vecBitSize, c_aug, ψc]; rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      have hs : ∑ j : Fin d, ratBitSize (Fin.snoc (α := fun _ => ℚ) c M_pen j.castSucc) =
          ∑ j : Fin d, ratBitSize (c j) := Finset.sum_congr rfl fun j _ => by simp
      rw [hs]; omega
    have hV_eq : V_bnd = 4 * d ^ 2 * φ := rfl
    have hd2 : d ^ 2 ≤ d ^ 3 := by nlinarith only [hd]
    have h1_le : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd
    have hφ1 : φ ≤ (φ + ψc + 1) ^ 2 := by rw [sq]; exact le_trans (by omega) (Nat.le_mul_self _)
    have hψ1 : ψc ≤ (φ + ψc + 1) ^ 2 := by rw [sq]; exact le_trans (by omega) (Nat.le_mul_self _)
    have hone1 : 1 ≤ (φ + ψc + 1) ^ 2 := by rw [sq]; exact le_trans (by omega) (Nat.le_mul_self _)
    nlinarith only [hc_sum, hM_bit, hsys_aug, hV_eq, hd2, h1_le, hφ1, hψ1, hone1]
  let thresh : ℚ := (d : ℚ) * (2 : ℚ) ^ (ψc + V_bnd)
  have hthresh_pos : 0 < thresh := by positivity
  refine ⟨A_aug, b_aug, c_aug, thresh,
    ⟨by omega, hnz, ⟨U_init, hU_init⟩, ⟨v0, hv0_mem⟩, hbnd_aug, hc_ne⟩,
    hsys_aug, hc_bit, hthresh_pos, fun v hv_ext hv_opt => ?_⟩
  have hzero_of_box : ∀ x0 : Fin d → ℚ, x0 ∈ polyhedron A b → (∀ r : Fin d, |x0 r| ≤ B) →
      v (Fin.last d) = 0 := fun x0 hx0 hx0_B => by
    by_contra hne0
    have hmem_v : Fin.snoc (Fin.init v) (v (Fin.last d)) ∈ polyhedron A_aug b_aug := by
      rw [snoc_init_last]; exact hv_ext.1
    obtain ⟨_, hbox_v, hz_nn, _⟩ := (mem_lpAugPoly_iff (Fin.init v) (v (Fin.last d))).mp hmem_v
    have hz_pos : 0 < v (Fin.last d) := lt_of_le_of_ne hz_nn (Ne.symm hne0)
    obtain ⟨W, hW_sub, hW⟩ := exists_basis_subset_activeSet_of_extremePoint hv_ext
    have hv_eq : v = basicSol A_aug b_aug W hW :=
      eq_basicSol_of_forall_eq A_aug b_aug W hW fun r hr => (Finset.mem_filter.mp (hW_sub hr)).2
    obtain ⟨_, _, _, _, _, _, hv_rat, _, _⟩ := basicSol_bitSize_bound A_aug b_aug W hW
    rw [← hv_eq] at hv_rat
    have hv_lb : (2 : ℚ) ^ (-(φ_aug : ℤ)) ≤ v (Fin.last d) := by
      have h1 := inv_pow_le_abs_of_ratPowBound hne0 (hv_rat (Fin.last d))
      rwa [abs_of_pos hz_pos] at h1
    have hc_diff : |c ⬝ᵥ x0 - c ⬝ᵥ Fin.init v| ≤ (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 7) := by
      have hbound : ∀ y : Fin d → ℚ, (∀ r : Fin d, |y r| ≤ B) → |c ⬝ᵥ y| ≤ (2 : ℚ) ^ ψc * B := fun y hy => by
        dsimp only [dotProduct]
        calc |∑ r : Fin d, c r * y r|
            ≤ ∑ r : Fin d, |c r * y r| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r : Fin d, |c r| * |y r| := Finset.sum_congr rfl fun r _ => abs_mul _ _
          _ ≤ ∑ r : Fin d, |c r| * B :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hy r) (abs_nonneg _)
          _ = l1Norm c * B := by rw [← Finset.sum_mul]; rfl
          _ ≤ (2 : ℚ) ^ ψc * B := mul_le_mul_of_nonneg_right hl1_c hB_pos.le
      have h1 := hbound x0 hx0_B; have h2 := hbound (Fin.init v) fun r => abs_le.mpr (hbox_v r)
      have hB_exp : (2 : ℚ) ^ ψc * B = (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 6) :=
        theorem5_3_B_mul_pow ψc V_bnd
      have hadd2 : (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 6) + (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 6) =
          (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 7) := by rw [pow_succ]; ring
      exact le_trans (abs_sub _ _) (by linarith)
    have hM_lb : (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 10) ≤ M_pen * v (Fin.last d) := by
      have h1 := mul_le_mul_of_nonneg_left hv_lb hM_pos.le
      have h2 : M_pen * (2 : ℚ) ^ (-(φ_aug : ℤ)) = (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 10) :=
        theorem5_3_M_mul_pow φ_aug ψc V_bnd
      linarith
    have hx0_mem : Fin.snoc x0 0 ∈ polyhedron A_aug b_aug :=
      (mem_lpAugPoly_iff x0 0).mpr ⟨fun i => by rw [sub_zero]; exact hx0 i,
        fun r => abs_le.mp (hx0_B r), le_rfl, hΛ_pos.le⟩
    have hopt := hv_opt (Fin.snoc x0 0) hx0_mem
    have hv_dot : c_aug ⬝ᵥ v = c ⬝ᵥ Fin.init v + M_pen * v (Fin.last d) := by
      conv_lhs => rw [← snoc_init_last v]
      dsimp only [c_aug]; rw [dotProduct_snoc]
    have hx0_dot : c_aug ⬝ᵥ Fin.snoc x0 0 = c ⬝ᵥ x0 := by
      dsimp only [c_aug]; rw [dotProduct_snoc, mul_zero, add_zero]
    have hpow_lt : (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 7) < (2 : ℚ) ^ (3 * ψc + 3 * V_bnd + 10) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith [(abs_le.mp hc_diff).2]
  have hbox_xv : ∀ i : Fin k, ∀ r : Fin d, |xv i r| ≤ B := fun i r =>
    le_trans (hxv_abs i r) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hxv_mem : ∀ i : Fin k, xv i ∈ polyhedron A b := fun i => by
    rw [hMW]
    exact ⟨xv i, subset_convexHull ℚ (Set.range xv) ⟨i, rfl⟩, 0, Submodule.zero_mem _, add_zero _⟩
  have hthresh_xv : ∀ i : Fin k, -thresh ≤ c ⬝ᵥ xv i ∧ c ⬝ᵥ xv i ≤ thresh := fun i => by
    have habs : |c ⬝ᵥ xv i| ≤ thresh := by
      dsimp only [dotProduct]
      calc |∑ r : Fin d, c r * xv i r|
          ≤ ∑ r : Fin d, |c r * xv i r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r : Fin d, |c r| * |xv i r| := Finset.sum_congr rfl fun r _ => abs_mul _ _
        _ ≤ ∑ _r : Fin d, (2 : ℚ) ^ ψc * (2 : ℚ) ^ V_bnd :=
            Finset.sum_le_sum fun r _ => mul_le_mul (hc_abs r) (hxv_abs i r) (abs_nonneg _) (by positivity)
        _ = (d : ℚ) * (2 : ℚ) ^ (ψc + V_bnd) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add]
    exact abs_le.mp habs
  have hconvex_lb : ∀ (L : ℚ), (∀ i : Fin k, L ≤ c ⬝ᵥ xv i) →
      ∀ p ∈ convexHull ℚ (Set.range xv), L ≤ c ⬝ᵥ p := fun L hL => by
    refine convexHull_min (fun p hp => ?_) (fun u hu v hv a b ha hb hab => ?_)
    · rcases hp with ⟨i, rfl⟩; exact hL i
    · change L ≤ c ⬝ᵥ (a • u + b • v)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hu ha; have h2 := mul_le_mul_of_nonneg_left hv hb
      have hid : a * L + b * L = L := by rw [← add_mul, hab, one_mul]
      linarith
  have hnonempty_k : ∀ z ∈ polyhedron A b, Nonempty (Fin k) := fun z hz => by
    rw [hMW] at hz; rcases hz with ⟨p, hp, _, _, _⟩; by_contra hk0
    have : IsEmpty (Fin k) := not_nonempty_iff.mp hk0
    have hrange : Set.range xv = ∅ := Set.range_eq_empty xv
    rw [hrange, convexHull_empty] at hp; exact hp
  refine ⟨?_, ?_, ?_⟩
  · intro hz_pos; by_contra hne_P
    obtain ⟨z0, hz0⟩ := Set.nonempty_iff_ne_empty.mpr hne_P; obtain ⟨i0⟩ := hnonempty_k z0 hz0
    have hz0' := hzero_of_box (xv i0) (hxv_mem i0) (hbox_xv i0); linarith
  · rintro ⟨hz0, hlt⟩ L
    have hv_mem : Fin.init v ∈ polyhedron A b := by
      have hmem_v : Fin.snoc (Fin.init v) 0 ∈ polyhedron A_aug b_aug := by rw [← hz0, snoc_init_last]; exact hv_ext.1
      have hax := ((mem_lpAugPoly_iff (Fin.init v) 0).mp hmem_v).1
      intro i; have hi := hax i; rw [sub_zero] at hi; exact hi
    have hex_neg : ∃ j0 : Fin l, c ⬝ᵥ intVecToRat (yv j0) < 0 := by
      by_contra hall; push Not at hall
      have hp_lb : ∀ p ∈ convexHull ℚ (Set.range xv), -thresh ≤ c ⬝ᵥ p :=
        hconvex_lb (-thresh) fun i => (hthresh_xv i).1
      have hq_lb : ∀ q ∈ (PointedCone.hull ℚ (Set.range fun j => intVecToRat (yv j)) :
          Set (Fin d → ℚ)), 0 ≤ c ⬝ᵥ q := fun q hq => by
        have hdual := (mem_pointedCone_hull_range_iff_double_dual
          (fun j => intVecToRat (yv j)) q).mp hq (-c) fun j => by
          rw [neg_dotProduct]; linarith [hall j]
        rw [neg_dotProduct] at hdual; linarith
      rcases hMW ▸ hv_mem with ⟨p, hp, q, hq, hpq⟩
      have h1 := hp_lb p hp; have h2 := hq_lb q hq
      rw [← hpq, dotProduct_add] at hlt; linarith
    obtain ⟨j0, hj0⟩ := hex_neg
    have hstep_pos : 0 < -(c ⬝ᵥ intVecToRat (yv j0)) := by linarith
    let r_bnd : ℚ := (c ⬝ᵥ Fin.init v - L) / (-(c ⬝ᵥ intVecToRat (yv j0)))
    let N : ℕ := r_bnd.num.natAbs + 1
    have hN : r_bnd < (N : ℚ) := by
      have hnum : (r_bnd.num : ℚ) ≤ (r_bnd.num.natAbs : ℚ) := Int.cast_le.mpr Int.le_natAbs
      have hden_pos : (0 : ℚ) < (r_bnd.den : ℚ) := by exact_mod_cast r_bnd.den_pos
      have hden1 : (1 : ℚ) ≤ (r_bnd.den : ℚ) := by exact_mod_cast r_bnd.den_pos
      have hdiv : r_bnd ≤ (r_bnd.num.natAbs : ℚ) := by
        have hq : r_bnd = (r_bnd.num : ℚ) / (r_bnd.den : ℚ) := by
          simpa using (Rat.num_div_den r_bnd).symm
        conv_lhs => rw [hq]
        rw [div_le_iff₀ hden_pos]
        exact hnum.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hden1)
      exact hdiv.trans_lt (by dsimp only [N]; push_cast; linarith)
    refine ⟨Fin.init v + (N : ℚ) • intVecToRat (yv j0),
      polyhedron_add_nsmul_ray rfl _ (hy_rec j0) N _ hv_mem, ?_⟩
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hmul := (div_lt_iff₀ hstep_pos).mp hN; linarith
  · rintro ⟨hz0, hge⟩
    have hv_mem : Fin.init v ∈ polyhedron A b := by
      have hmem_v : Fin.snoc (Fin.init v) 0 ∈ polyhedron A_aug b_aug := by rw [← hz0, snoc_init_last]; exact hv_ext.1
      have hax := ((mem_lpAugPoly_iff (Fin.init v) 0).mp hmem_v).1
      intro i; have hi := hax i; rw [sub_zero] at hi; exact hi
    refine ⟨hv_mem, fun x hx => ?_⟩
    obtain ⟨i0⟩ := hnonempty_k x hx
    have hray_nn : ∀ j : Fin l, 0 ≤ c ⬝ᵥ intVecToRat (yv j) := fun j => by
      by_contra hlt; push Not at hlt
      obtain ⟨D_c, w_c, hDc_pos, hw_c, hDc_bnd⟩ := clear_den_exists c
      let intDot : ℤ := ∑ r : Fin d, w_c r * yv j r
      have hint_eq : (D_c : ℚ) * (c ⬝ᵥ intVecToRat (yv j)) = (intDot : ℚ) := by
        dsimp only [dotProduct, intVecToRat, intDot]; rw [Finset.mul_sum, Int.cast_sum]
        refine Finset.sum_congr rfl fun r _ => ?_; rw [Int.cast_mul, ← hw_c r]; ring
      have hint_neg : intDot < 0 := by
        have hlt_q : (intDot : ℚ) < 0 := by rw [← hint_eq]; exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hDc_pos) hlt
        exact_mod_cast hlt_q
      have hint_le_n1 : (intDot : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hint_neg
      have hDc_le : (D_c : ℚ) ≤ (2 : ℚ) ^ ψc := by
        exact_mod_cast le_trans (Nat.le_add_right D_c _)
          (le_trans hDc_bnd (Nat.pow_le_pow_right (by decide) (sum_ratBitSize_le_vecBitSize c)))
      have hc_gap : c ⬝ᵥ intVecToRat (yv j) ≤ -((2 : ℚ) ^ ψc)⁻¹ := by
        have h1 : (D_c : ℚ) * (c ⬝ᵥ intVecToRat (yv j)) ≤ -1 := by linarith
        have h2 : c ⬝ᵥ intVecToRat (yv j) ≤ -(D_c : ℚ)⁻¹ := by
          rw [le_neg, ← one_div, div_le_iff₀ (Nat.cast_pos.mpr hDc_pos)]; linarith
        have hinv : ((2 : ℚ) ^ ψc)⁻¹ ≤ (D_c : ℚ)⁻¹ := inv_anti₀ (Nat.cast_pos.mpr hDc_pos) hDc_le; linarith
      let N : ℕ := 2 * d * 2 ^ (ψc + V_bnd) * 2 ^ ψc + 1
      let z := xv i0 + (N : ℚ) • intVecToRat (yv j)
      have hz_P : z ∈ polyhedron A b := polyhedron_add_nsmul_ray rfl _ (hy_rec j) N _ (hxv_mem i0)
      have hz_box : ∀ r : Fin d, |z r| ≤ B := fun r => by
        dsimp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact theorem5_3_z_box_bound hd (dim_le_sysBitSize A b).2 (hxv_abs i0 r) (hyv_abs j r)
      have hz_mem : Fin.snoc z 0 ∈ polyhedron A_aug b_aug :=
        (mem_lpAugPoly_iff z 0).mpr ⟨fun i => by rw [sub_zero]; exact hz_P i,
          fun r => abs_le.mp (hz_box r), le_rfl, hΛ_pos.le⟩
      have hc_z : c ⬝ᵥ z < -thresh := by
        dsimp only [z]; rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hxi := (hthresh_xv i0).2
        have hmul : (N : ℚ) * (c ⬝ᵥ intVecToRat (yv j)) ≤ -((N : ℚ) * ((2 : ℚ) ^ ψc)⁻¹) := by
          have := mul_le_mul_of_nonneg_left hc_gap (Nat.cast_nonneg N); linarith
        have hN_inv : (2 : ℚ) * thresh < (N : ℚ) * ((2 : ℚ) ^ ψc)⁻¹ := by
          have hpos : (0 : ℚ) < (2 : ℚ) ^ ψc := by positivity
          have h1 : (2 : ℚ) * thresh * (2 : ℚ) ^ ψc < (N : ℚ) := by
            have hN_gt : 2 * d * 2 ^ (ψc + V_bnd) * 2 ^ ψc < N := Nat.lt_succ_self _
            have hNq : (2 * d * 2 ^ (ψc + V_bnd) * 2 ^ ψc : ℚ) < (N : ℚ) := by exact_mod_cast hN_gt
            dsimp only [thresh]; simpa only [mul_assoc] using hNq
          rwa [lt_mul_inv_iff₀ hpos]
        linarith
      have hopt_z := hv_opt (Fin.snoc z 0) hz_mem
      have hv_dot : c_aug ⬝ᵥ v = c ⬝ᵥ Fin.init v := by
        (conv_lhs => rw [← snoc_init_last v]); dsimp only [c_aug]; rw [hz0, dotProduct_snoc, mul_zero, add_zero]
      have hz_dot : c_aug ⬝ᵥ Fin.snoc z 0 = c ⬝ᵥ z := by dsimp only [c_aug]; rw [dotProduct_snoc, mul_zero, add_zero]
      linarith
    have hp_opt : ∀ p ∈ convexHull ℚ (Set.range xv), c ⬝ᵥ Fin.init v ≤ c ⬝ᵥ p :=
      hconvex_lb (c ⬝ᵥ Fin.init v) fun i => by
        have hmem_i : Fin.snoc (xv i) 0 ∈ polyhedron A_aug b_aug :=
          (mem_lpAugPoly_iff (xv i) 0).mpr ⟨fun r => by rw [sub_zero]; exact hxv_mem i r,
            fun r => abs_le.mp (hbox_xv i r), le_rfl, hΛ_pos.le⟩
        have hopt := hv_opt (Fin.snoc (xv i) 0) hmem_i
        have hv_dot : c_aug ⬝ᵥ v = c ⬝ᵥ Fin.init v := by
          conv_lhs => rw [← snoc_init_last v]
          dsimp only [c_aug]; rw [hz0, dotProduct_snoc, mul_zero, add_zero]
        have hi_dot : c_aug ⬝ᵥ Fin.snoc (xv i) 0 = c ⬝ᵥ xv i := by
          dsimp only [c_aug]; rw [dotProduct_snoc, mul_zero, add_zero]
        linarith
    have hq_opt : ∀ q ∈ (PointedCone.hull ℚ (Set.range fun j => intVecToRat (yv j)) :
        Set (Fin d → ℚ)), 0 ≤ c ⬝ᵥ q := fun q hq => by
      have hdual := (mem_pointedCone_hull_range_iff_double_dual
        (fun j => intVecToRat (yv j)) q).mp hq (-c) fun j => by
        rw [neg_dotProduct]; linarith [hray_nn j]
      rw [neg_dotProduct] at hdual; linarith
    rcases hMW ▸ hx with ⟨p, hp, q, hq, rfl⟩
    rw [dotProduct_add]
    linarith [hp_opt p hp, hq_opt q hq]

-- ================================================================================================
-- Section 3: Perturbation Reduction & Monotone Simplex LP Solving (Theorem 5.8)
-- ================================================================================================

-- Scaling each row by positive rationals preserves `polyhedron`.
private theorem polyhedron_row_scale {m d : ℕ} {A A' : Matrix (Fin m) (Fin d) ℚ}
    {b b' : Fin m → ℚ} (D : Fin m → ℕ) (hD : ∀ i, 0 < D i)
    (hA : ∀ i, (D i : ℚ) • A i = A' i) (hb : ∀ i, (D i : ℚ) * b i = b' i) :
    polyhedron A' b' = polyhedron A b := by
  ext x; constructor <;> intro hx i
  · have hi := hx i; change A' i ⬝ᵥ x ≤ b' i at hi
    rw [← hA i, ← hb i, smul_dotProduct, smul_eq_mul] at hi
    exact le_of_mul_le_mul_left hi (Nat.cast_pos.mpr (hD i))
  · change A' i ⬝ᵥ x ≤ b' i
    rw [← hA i, ← hb i, smul_dotProduct, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)

-- Scaling each row by positive rationals preserves `IsBasis`.
private theorem isBasis_row_scale {m d : ℕ} {A A' : Matrix (Fin m) (Fin d) ℚ}
    (D : Fin m → ℕ) (hD : ∀ i, 0 < D i) (hA : ∀ i, (D i : ℚ) • A i = A' i)
    {U : Finset (Fin m)} (hU : IsBasis A U) : IsBasis A' U := by
  refine ⟨hU.1, Fintype.linearIndependent_iff.mpr fun g hg i => ?_⟩
  have hzero := Fintype.linearIndependent_iff.mp hU.2 (fun u => g u * (D u.1 : ℚ)) ?_ i
  · exact (mul_eq_zero.mp hzero).resolve_right (Nat.cast_ne_zero.mpr (hD i.1).ne')
  · rw [← hg]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← hA u.1, smul_smul, mul_comm (g u)]

-- Isolated pure natural-number bit-size helper for Theorem 5.8 (avoids whnf over choose terms).
private theorem theorem5_8_bit_arith (φ ψc φ_Q φ_peps ψc_rat cfin_bit : ℕ)
    (hφQ : φ_Q ≤ 10 ^ 8 * (φ_peps + 1) ^ 5) (hpeps : φ_peps ≤ 500 * (φ + ψc + 1) ^ 4)
    (hψ2 : ψc_rat ≤ 4 * (φ + ψc + 1) ^ 2)
    (hc : cfin_bit ≤ ψc_rat + 1 + (4 * φ_Q + 4 * φ_peps + 2 * ψc_rat + 13)) :
    φ_Q + cfin_bit ≤ 10 ^ 25 * (φ + ψc + 1) ^ 20 := by
  have h1X : 1 ≤ φ + ψc + 1 := by omega
  have hpeps1 : φ_peps + 1 ≤ 501 * (φ + ψc + 1) ^ 4 := by
    have := Nat.one_le_pow 4 (φ + ψc + 1) h1X; omega
  have hpow5 : (φ_peps + 1) ^ 5 ≤ (501 * (φ + ψc + 1) ^ 4) ^ 5 := Nat.pow_le_pow_left hpeps1 5
  have hpow5_eq : (501 * (φ + ψc + 1) ^ 4) ^ 5 = 501 ^ 5 * (φ + ψc + 1) ^ 20 := by
    rw [mul_pow, ← pow_mul]
  have hφQ_le : φ_Q ≤ 10 ^ 8 * 501 ^ 5 * (φ + ψc + 1) ^ 20 := by
    calc φ_Q ≤ 10 ^ 8 * (φ_peps + 1) ^ 5 := hφQ
      _ ≤ 10 ^ 8 * (501 ^ 5 * (φ + ψc + 1) ^ 20) := Nat.mul_le_mul_left _ (hpow5_eq ▸ hpow5)
      _ = 10 ^ 8 * 501 ^ 5 * (φ + ψc + 1) ^ 20 := (mul_assoc _ _ _).symm
  have h2_20 : (φ + ψc + 1) ^ 2 ≤ (φ + ψc + 1) ^ 20 := Nat.pow_le_pow_right h1X (by decide)
  have h4_20 : (φ + ψc + 1) ^ 4 ≤ (φ + ψc + 1) ^ 20 := Nat.pow_le_pow_right h1X (by decide)
  have h1_20 : 1 ≤ (φ + ψc + 1) ^ 20 := Nat.one_le_pow 20 _ h1X
  have hψ20 : ψc_rat ≤ 4 * (φ + ψc + 1) ^ 20 := le_trans hψ2 (Nat.mul_le_mul_left 4 h2_20)
  have hpeps20 : φ_peps ≤ 500 * (φ + ψc + 1) ^ 20 := le_trans hpeps (Nat.mul_le_mul_left 500 h4_20)
  generalize (φ + ψc + 1) ^ 20 = X20 at hφQ_le hψ20 hpeps20 h1_20 ⊢
  have hnum : 5 * (10 ^ 8 * 501 ^ 5) + 4 * 500 + 3 * 4 + 14 ≤ 10 ^ 25 := by norm_num
  nlinarith only [hφQ_le, hc, hψ20, hpeps20, h1_20, hnum]

/-- **Theorem 5.8 (Main LP-to-Rock Reduction via Perturbation and Algorithm 5.0):**
Given any strong LP input `(A, b, c)` (`IsStrongInput A b c`), clearing denominators,
applying `lemma5_4` with polynomial `ϵ`, invoking `theorem5_1` on the perturbed system, and
combining `c` with a steep height penalty `H` produces a polynomial-bit-size simple
linear-diameter rock extension `Q = rockPolyhedron A_fin a_fin b_fin` over `Peps` whose
`(c_scaled, H)`-optimal extreme points have zero height coordinate `z* = 0` and yield an exact
optimal basis and solution of `(A, b, c)`. -/
theorem theorem5_8 {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ)
    (hstrong : IsStrongInput A b c) :
    ∃ (A_fin : Matrix (Fin (m + 1)) (Fin d) ℚ) (a_fin b_fin : Fin (m + 1) → ℚ)
      (o : Fin d → ℚ) (c_fin : Fin (d + 1) → ℚ) (ϵ : ℚ) (A_int : Matrix (Fin m) (Fin d) ℤ)
      (b_int : Fin m → ℤ),
      let Q := rockPolyhedron A_fin a_fin b_fin
      let Peps := polyhedron (intMatrixToRat A_int) (bEps (intVecToRat b_int) ϵ)
      let φ := sysBitSize A b
      let ψc := vecBitSize c
      polyhedron (intMatrixToRat A_int) (intVecToRat b_int) = polyhedron A b ∧
      polyhedron A_fin b_fin = Peps ∧
      IsSimplePolytope Q ∧ IsBoundedPoly Q ∧
      IsSimpleHSystem (rockMatrix A_fin a_fin) (rockRhs b_fin) ∧
      PolyDiamLe Q (2 * (m + 1 - d)) ∧
      (∀ i : Fin (m + 1), 0 < a_fin i) ∧
      (∀ v ∈ Q, v (Fin.last d) ≤ 1) ∧
      (∃ r_q : ℚ, 0 < r_q ∧ sqBall r_q (Fin.snoc o (1 / 2)) ⊆ Q) ∧
      Fin.snoc o 1 ∈ Q.extremePoints ℚ ∧
      (∀ v ∈ Q.extremePoints ℚ, v (Fin.last d) ≠ 0 →
        ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q v (Fin.snoc o 1) p ∧
          p.length - 1 ≤ m + 1 - (d + 1)) ∧
      (∀ v ∈ Q.extremePoints ℚ, Fin.init v ∈ Peps) ∧
      (∀ y ∈ Peps, Fin.snoc y 0 ∈ Q) ∧
      c_fin ≠ 0 ∧ (Fin.init c_fin ≠ 0) ∧ (0 < c_fin (Fin.last d)) ∧
      (∀ v ∈ Q.extremePoints ℚ, (∀ q ∈ Q, c_fin ⬝ᵥ v ≤ c_fin ⬝ᵥ q) →
        v (Fin.last d) = 0 ∧ Fin.init v ∈ Peps.extremePoints ℚ ∧
        ∃ (W : Finset (Fin m)) (hW : IsBasis A W),
          basicSol A b W hW ∈ polyhedron A b ∧
          ∀ x ∈ polyhedron A b, c ⬝ᵥ basicSol A b W hW ≤ c ⬝ᵥ x) ∧
      rockBitSize A_fin a_fin b_fin + vecBitSize c_fin ≤ 10 ^ 25 * (φ + ψc + 1) ^ 20 := by
  classical
  rcases hstrong with ⟨hd, hnz_A, ⟨U0, hU0⟩, hne_P, hbnd_P, hc_ne0⟩
  let φ := sysBitSize A b
  let ψc := vecBitSize c
  have hrow_ex : ∀ i : Fin m, ∃ (D : ℕ) (w : Fin d → ℤ) (z : ℤ),
      0 < D ∧ (∀ j : Fin d, (D : ℚ) * A i j = (w j : ℚ)) ∧ (D : ℚ) * b i = (z : ℚ) ∧
      D + (∑ j : Fin d, (w j).natAbs) + z.natAbs ≤ 2 ^ (ineqBitSize (A i) (b i)) :=
    fun i => clear_row_den_bound (A i) (b i)
  let D_row : Fin m → ℕ := fun i => Classical.choose (hrow_ex i)
  let A_int : Matrix (Fin m) (Fin d) ℤ := Matrix.of fun i =>
    Classical.choose (Classical.choose_spec (hrow_ex i))
  let b_int : Fin m → ℤ := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hrow_ex i)))
  have hD_pos : ∀ i, 0 < D_row i := fun i =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrow_ex i)))).1
  have hA_eq : ∀ i j, (D_row i : ℚ) * A i j = (A_int i j : ℚ) := fun i j =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrow_ex i)))).2.1 j
  have hb_eq : ∀ i, (D_row i : ℚ) * b i = (b_int i : ℚ) := fun i =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrow_ex i)))).2.2.1
  have hrow_sum : ∀ i, D_row i + (∑ j : Fin d, (A_int i j).natAbs) + (b_int i).natAbs ≤
      2 ^ (ineqBitSize (A i) (b i)) := fun i =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrow_ex i)))).2.2.2
  let A_rat := intMatrixToRat A_int
  let b_rat := intVecToRat b_int
  have hA_smul : ∀ i, (D_row i : ℚ) • A i = A_rat i := fun i => by
    ext j; dsimp only [A_rat, intMatrixToRat, Pi.smul_apply, smul_eq_mul]; exact hA_eq i j
  have hP_eq : polyhedron A_rat b_rat = polyhedron A b :=
    polyhedron_row_scale D_row hD_pos hA_smul hb_eq
  have hU0_rat : IsBasis A_rat U0 := isBasis_row_scale D_row hD_pos hA_smul hU0
  have hnz_rat : ∀ i, A_rat i ≠ 0 := fun i hi => hnz_A i (by
    have h1 := hA_smul i; rw [hi] at h1
    ext j; have h2 := congrFun h1 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢
    exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (hD_pos i).ne'))
  obtain ⟨Dc, c_int, hDc_pos, hc_scale, hDc_bnd⟩ := clear_den_exists c
  let c_rat := intVecToRat c_int
  have hc_int_ne : c_int ≠ 0 := fun hz => hc_ne0 (by
    ext j; have := hc_scale j; rw [hz, Pi.zero_apply, Int.cast_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr hDc_pos.ne'))
  have hc_rat_ne : c_rat ≠ 0 := fun hz => hc_int_ne (by
    ext j; have := congrFun hz j
    simp only [c_rat, intVecToRat, Pi.zero_apply, Int.cast_eq_zero] at this; exact this)
  have hDc_smul : ∀ y : Fin d → ℚ, c_rat ⬝ᵥ y = (Dc : ℚ) * (c ⬝ᵥ y) := fun y => by
    dsimp only [c_rat, intVecToRat, dotProduct]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc_scale j]; ring
  let φ_rat := sysBitSize A_rat b_rat
  let ϵ : ℚ := ((3 : ℚ) * (d : ℚ) * l1Norm c_rat * (2 : ℚ) ^ (5 * φ_rat))⁻¹
  have hl1_c_ge1 : 1 ≤ l1Norm c_rat := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc_int_ne
    have h1 : (1 : ℚ) ≤ |c_rat j| := by
      dsimp only [c_rat, intVecToRat]; rw [abs_intCast_eq_natAbs]
      exact_mod_cast (Int.natAbs_pos.mpr hj : 1 ≤ (c_int j).natAbs)
    exact le_trans h1 (Finset.single_le_sum (f := fun j => |c_rat j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have hϵ_pos : 0 < ϵ := by positivity
  have hL54 := lemma5_4 hd A_int b_int c_int hc_int_ne ⟨U0, hU0_rat⟩ hϵ_pos (le_refl ϵ)
  rcases hL54 with ⟨⟨hne_iff, _⟩, _, _, h4_opt, h5_nd⟩
  let Peps := polyhedron A_rat (bEps b_rat ϵ)
  have hne_P_rat : (polyhedron A_rat b_rat).Nonempty := by rw [hP_eq]; exact hne_P
  have hne_Peps : Peps.Nonempty := hne_iff.mp hne_P_rat
  have hnd_Peps : IsNonDegenerateSystem A_rat (bEps b_rat ϵ) := h5_nd.2 hne_P_rat hnz_rat
  have hm_pos : 0 < m := by
    have := Finset.card_le_univ U0
    simp only [hU0.1, Fintype.card_fin] at this; omega
  have hbnd_Peps : IsBoundedPoly Peps := by
    refine isBoundedPoly_of_recession_zero hm_pos fun y hy => ?_
    obtain ⟨x_p, hx_p⟩ := hne_P
    refine ker_eq_zero_of_bounded hbnd_P hx_p fun i => ?_
    have hyi := hy i; change A_rat i ⬝ᵥ y ≤ 0 at hyi
    rw [← hA_smul i, smul_dotProduct, smul_eq_mul] at hyi
    exact nonpos_of_mul_nonpos_right hyi (Nat.cast_pos.mpr (hD_pos i))
  obtain ⟨a_fin, A_fin, b_fin, o, hpoly_fin, _, hsimp_poly, hbnd_q, hsimp_q, hdiam,
    ha_pos, hz_le1, hball_q, htop_q, hwalk_q, hrock_bit⟩ :=
    theorem5_1 hd A_rat (bEps b_rat ϵ) hnd_Peps hne_Peps hbnd_Peps
  let Q := rockPolyhedron A_fin a_fin b_fin
  let φ_Q := rockBitSize A_fin a_fin b_fin
  let φ_peps := sysBitSize A_rat (bEps b_rat ϵ)
  let ψc_rat := vecBitSize c_rat
  let H : ℚ := (2 : ℚ) ^ (2 * φ_Q + 2 * φ_peps + ψc_rat + 5)
  let c_fin : Fin (d + 1) → ℚ := Fin.snoc c_rat H
  have hH_pos : 0 < H := by positivity
  have hc_fin_ne : c_fin ≠ 0 := fun hz => by
    have h0 := congrFun hz (Fin.last d)
    simp only [c_fin, Fin.snoc_last, Pi.zero_apply] at h0; linarith
  have hc_fin_init_ne : Fin.init c_fin ≠ 0 := by
    convert hc_rat_ne using 1; ext j; simp [c_fin]
  have hrat_sub_Peps : ∀ v ∈ Q.extremePoints ℚ, Fin.init v ∈ Peps := fun v hv => by
    dsimp only [Peps]; rw [← hpoly_fin]
    have h1 := (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last v ▸ hv.1)).1
    have h2 := (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last v ▸ hv.1)).2
    intro i; have ha0 := (ha_pos i).le; have hvi := h1 i
    change A_fin i ⬝ᵥ Fin.init v ≤ b_fin i
    nlinarith only [hvi, mul_nonneg ha0 h2]
  have hy_in_Q : ∀ y ∈ Peps, Fin.snoc y 0 ∈ Q := fun y hy => by
    dsimp only [Peps] at hy; rw [← hpoly_fin] at hy
    exact mem_rockPolyhedron_snoc_iff.mpr ⟨fun i => by
      have hyi := hy i; change A_fin i ⬝ᵥ y ≤ b_fin i at hyi
      simpa using hyi, le_rfl⟩
  have hm_le : m ≤ φ := (dim_le_sysBitSize A b).1
  have hd_le : d ≤ φ := (dim_le_sysBitSize A b).2
  have hφ_low := sysBitSize_lower_of_isBasis A b hU0
  have hφ_rat_le : φ_rat ≤ 4 * (φ + 1) ^ 2 := by
    have hrow_bit : ∀ i : Fin m, ineqBitSize (A_rat i) (b_rat i) ≤
        (d + 1) * (ineqBitSize (A i) (b i) + 3) := fun i => by
      have hs := hrow_sum i
      let Irow := ineqBitSize (A i) (b i)
      have hA_b : ∀ j : Fin d, ratBitSize (A_rat i j) ≤ Irow + 2 := fun j => by
        change ratBitSize ((A_int i j : ℤ) : ℚ) ≤ _; rw [ratBitSize_intCast]
        exact intBitSize_le_of_natAbs_le_pow (le_trans (le_trans
          (Finset.single_le_sum (f := fun c => (A_int i c).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)) (by omega)) hs)
      have hb_b : ratBitSize (b_rat i) ≤ Irow + 2 := by
        change ratBitSize ((b_int i : ℤ) : ℚ) ≤ _; rw [ratBitSize_intCast]
        exact intBitSize_le_of_natAbs_le_pow (le_trans (by omega) hs)
      have hsum_j : ∑ j : Fin d, ratBitSize (A_rat i j) ≤ d * (Irow + 2) := by
        calc ∑ j : Fin d, ratBitSize (A_rat i j)
            ≤ ∑ _j : Fin d, (Irow + 2) := Finset.sum_le_sum fun j _ => hA_b j
          _ = d * (Irow + 2) := by simp [Finset.sum_const]
      have hbnd : 1 + ratBitSize (b_rat i) + (d + ∑ j : Fin d, ratBitSize (A_rat i j)) ≤
          (d + 1) * (Irow + 3) := by
        nlinarith only [hsum_j, hb_b]
      exact hbnd
    have hsum_m : ∑ i : Fin m, ineqBitSize (A_rat i) (b_rat i) ≤
        (d + 1) * (∑ i : Fin m, ineqBitSize (A i) (b i) + 3 * m) := by
      calc ∑ i : Fin m, ineqBitSize (A_rat i) (b_rat i)
          ≤ ∑ i : Fin m, (d + 1) * (ineqBitSize (A i) (b i) + 3) := Finset.sum_le_sum fun i _ => hrow_bit i
        _ = (d + 1) * (∑ i : Fin m, ineqBitSize (A i) (b i) + 3 * m) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, mul_comm m 3]
    have hS : ∑ i : Fin m, ineqBitSize (A i) (b i) + m + d = φ := by dsimp only [φ, sysBitSize]; omega
    have hsum3m : ∑ i : Fin m, ineqBitSize (A i) (b i) + 3 * m ≤ 3 * φ := by omega
    have hprod_le : (d + 1) * (∑ i : Fin m, ineqBitSize (A i) (b i) + 3 * m) ≤ (φ + 1) * (3 * φ) :=
      Nat.mul_le_mul (by omega) hsum3m
    dsimp only [φ_rat, sysBitSize]
    nlinarith only [hsum_m, hprod_le, hm_le, hd_le]
  have hψc_rat_le : ψc_rat ≤ 4 * d * (ψc + 1) := by
    have hc_b : ∀ j : Fin d, ratBitSize (c_rat j) ≤ ψc + 2 := fun j => by
      change ratBitSize ((c_int j : ℤ) : ℚ) ≤ _; rw [ratBitSize_intCast]
      exact intBitSize_le_of_natAbs_le_pow (le_trans (le_trans
        (Finset.single_le_sum (f := fun r => (c_int r).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)) (by omega)) (le_trans hDc_bnd (Nat.pow_le_pow_right (by decide)
            (by dsimp only [ψc, vecBitSize]; omega))))
    dsimp only [ψc_rat, vecBitSize]
    have hsum_c : ∑ j : Fin d, ratBitSize (c_rat j) ≤ d * (ψc + 2) := by
      calc ∑ j : Fin d, ratBitSize (c_rat j)
          ≤ ∑ _j : Fin d, (ψc + 2) := Finset.sum_le_sum fun j _ => hc_b j
        _ = d * (ψc + 2) := by simp [Finset.sum_const]
    have hc2 := two_mul_le_vecBitSize c
    change 2 * d ≤ ψc at hc2
    nlinarith only [hsum_c, hc2]
  have hϵ_rb : RatPowBound ϵ (6 * φ_rat + ψc_rat + 2) := by
    have h3 : RatPowBound (3 : ℚ) 2 := ratPowBound_natCast (by decide)
    have hd_r : RatPowBound (d : ℚ) φ_rat :=
      ratPowBound_natCast (le_trans (dim_le_sysBitSize A_rat b_rat).2 Nat.lt_two_pow_self.le)
    have hl1_r : RatPowBound (l1Norm c_rat) ψc_rat := ratPowBound_l1Norm_vecBit c_rat
    have hpow_r : RatPowBound ((2 : ℚ) ^ (5 * φ_rat)) (5 * φ_rat) := ratPowBound_two_pow _
    have hden_r : RatPowBound ((3 : ℚ) * (d : ℚ) * l1Norm c_rat * (2 : ℚ) ^ (5 * φ_rat))
        (6 * φ_rat + ψc_rat + 2) := by
      have h1 := ratPowBound_mul (ratPowBound_mul h3 hd_r) hl1_r
      have h2 := ratPowBound_mul h1 hpow_r
      exact ratPowBound_mono (by omega) h2
    dsimp only [ϵ]; exact ratPowBound_inv (by positivity) hden_r
  have hϵ_bit : ratBitSize ϵ ≤ 14 * φ_rat + 2 * ψc_rat + 8 :=
    le_trans (ratBitSize_le_of_ratPowBound hϵ_rb) (by omega)
  have hφ_peps_le : sysBitSize A_rat (bEps b_rat ϵ) ≤ 500 * (φ + ψc + 1) ^ 4 := by
    have hbe_row : ∀ i : Fin m, ineqBitSize (A_rat i) (bEps b_rat ϵ i) ≤
        ineqBitSize (A_rat i) (b_rat i) + (2 * φ_rat + 2 * m * (14 * φ_rat + 2 * ψc_rat + 8) + 6) :=
      fun i => by
      dsimp only [bEps]
      have hb_r : RatPowBound (b_rat i) φ_rat :=
        ratPowBound_of_ratBitSize _ (ratBitSize_rhs_le_sysBitSize A_rat b_rat i)
      have heps_i : RatPowBound (ϵ ^ (i.1 + 1)) (m * ratBitSize ϵ) := by
        have hpow := ratPowBound_pow (ratPowBound_of_ratBitSize ϵ (le_refl _)) (i.1 + 1)
        have hi_lt : i.1 + 1 ≤ m := i.2
        have hle : ratBitSize ϵ * (i.1 + 1) ≤ m * ratBitSize ϵ := by
          rw [mul_comm]; exact Nat.mul_le_mul_right (ratBitSize ϵ) hi_lt
        exact ratPowBound_mono hle hpow
      have hbit := ratBitSize_le_of_ratPowBound (ratPowBound_add hb_r heps_i)
      have hm2_mul : 2 * (m * ratBitSize ϵ) ≤ 2 * m * (14 * φ_rat + 2 * ψc_rat + 8) := by
        have h1 := Nat.mul_le_mul_left m hϵ_bit
        calc 2 * (m * ratBitSize ϵ) ≤ 2 * (m * (14 * φ_rat + 2 * ψc_rat + 8)) :=
              Nat.mul_le_mul_left 2 h1
          _ = 2 * m * (14 * φ_rat + 2 * ψc_rat + 8) := by ring
      dsimp only [ineqBitSize]
      omega
    have hsum_peps : ∑ i : Fin m, ineqBitSize (A_rat i) (bEps b_rat ϵ i) ≤
        φ_rat + m * (2 * φ_rat + 2 * m * (14 * φ_rat + 2 * ψc_rat + 8) + 6) := by
      calc ∑ i : Fin m, ineqBitSize (A_rat i) (bEps b_rat ϵ i)
          ≤ ∑ i : Fin m,
              (ineqBitSize (A_rat i) (b_rat i) + (2 * φ_rat + 2 * m * (14 * φ_rat + 2 * ψc_rat + 8) + 6)) :=
            Finset.sum_le_sum fun i _ => hbe_row i
        _ = (∑ i : Fin m, ineqBitSize (A_rat i) (b_rat i)) +
              m * (2 * φ_rat + 2 * m * (14 * φ_rat + 2 * ψc_rat + 8) + 6) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ φ_rat + m * (2 * φ_rat + 2 * m * (14 * φ_rat + 2 * ψc_rat + 8) + 6) := by
            dsimp only [φ_rat, sysBitSize]; omega
    have hX : φ + 1 ≤ φ + ψc + 1 := by omega
    have hψX : ψc + 1 ≤ φ + ψc + 1 := by omega
    have hφ2 : φ_rat ≤ 4 * (φ + ψc + 1) ^ 2 :=
      le_trans hφ_rat_le (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hX 2))
    have hψ2 : ψc_rat ≤ 4 * (φ + ψc + 1) ^ 2 := by
      have hdX : d ≤ φ + ψc + 1 := by omega
      have hψX' : ψc + 1 ≤ φ + ψc + 1 := by omega
      nlinarith only [hψc_rat_le, hdX, hψX']
    have hmX : m ≤ φ + ψc + 1 := by omega
    have h1X : 1 ≤ φ + ψc + 1 := by omega
    have hX_sq : (φ + ψc + 1) ^ 2 ≤ (φ + ψc + 1) ^ 4 := by
      calc (φ + ψc + 1) ^ 2 = (φ + ψc + 1) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (φ + ψc + 1) ^ 2 * (φ + ψc + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ h1X)
        _ = (φ + ψc + 1) ^ 4 := by ring
    have hm_sq : m * m ≤ (φ + ψc + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hmX hmX
    have hm_φ : m * φ_rat ≤ 4 * (φ + ψc + 1) ^ 3 := by
      calc m * φ_rat ≤ (φ + ψc + 1) * (4 * (φ + ψc + 1) ^ 2) := Nat.mul_le_mul hmX hφ2
        _ = 4 * (φ + ψc + 1) ^ 3 := by ring
    have hm2_φ : m * (m * (14 * φ_rat + 2 * ψc_rat + 8)) ≤ 72 * (φ + ψc + 1) ^ 4 := by
      have hlin : 14 * φ_rat + 2 * ψc_rat + 8 ≤ 72 * (φ + ψc + 1) ^ 2 := by
        have h8 : 8 ≤ 8 * (φ + ψc + 1) ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos h1X)
        omega
      calc m * (m * (14 * φ_rat + 2 * ψc_rat + 8))
          = (m * m) * (14 * φ_rat + 2 * ψc_rat + 8) := by ring
        _ ≤ (φ + ψc + 1) ^ 2 * (72 * (φ + ψc + 1) ^ 2) := Nat.mul_le_mul hm_sq hlin
        _ = 72 * (φ + ψc + 1) ^ 4 := by ring
    have hX3 : (φ + ψc + 1) ^ 3 ≤ (φ + ψc + 1) ^ 4 := by
      calc (φ + ψc + 1) ^ 3 = (φ + ψc + 1) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (φ + ψc + 1) ^ 3 * (φ + ψc + 1) := Nat.mul_le_mul_left _ h1X
        _ = (φ + ψc + 1) ^ 4 := by ring
    have hX1 : φ + ψc + 1 ≤ (φ + ψc + 1) ^ 4 := by
      calc φ + ψc + 1 = (φ + ψc + 1) * 1 := (mul_one _).symm
        _ ≤ (φ + ψc + 1) * (φ + ψc + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ h1X)
        _ = (φ + ψc + 1) ^ 4 := by ring
    dsimp only [sysBitSize] at hsum_peps ⊢
    nlinarith only [hsum_peps, hmX, hd_le, hm_le, hφ2, hm_φ, hm2_φ, hX_sq, hX3, hX1, h1X]
  have hbit_tot : φ_Q + vecBitSize c_fin ≤ 10 ^ 25 * (φ + ψc + 1) ^ 20 := by
    have hH_bit : ratBitSize H ≤ 4 * φ_Q + 4 * φ_peps + 2 * ψc_rat + 13 :=
      le_trans (ratBitSize_le_of_ratPowBound (ratPowBound_two_pow _)) (by omega)
    have hc_sum : vecBitSize c_fin = ψc_rat + 1 + ratBitSize H := by
      dsimp only [vecBitSize, c_fin, ψc_rat]
      rw [Fin.sum_univ_castSucc, snoc_vec_last]
      have hs : ∑ j : Fin d, ratBitSize (Fin.snoc (α := fun _ => ℚ) c_rat H j.castSucc) =
          ∑ j : Fin d, ratBitSize (c_rat j) :=
        Finset.sum_congr rfl fun j _ => by rw [snoc_vec_castSucc]
      rw [hs]; omega
    have hψ2 : ψc_rat ≤ 4 * (φ + ψc + 1) ^ 2 := by
      have hdX : d ≤ φ + ψc + 1 := by omega
      have hψX' : ψc + 1 ≤ φ + ψc + 1 := by omega
      nlinarith only [hψc_rat_le, hdX, hψX']
    exact theorem5_8_bit_arith φ ψc φ_Q φ_peps ψc_rat (vecBitSize c_fin)
      hrock_bit hφ_peps_le hψ2 (by omega)
  refine ⟨A_fin, a_fin, b_fin, o, c_fin, ϵ, A_int, b_int, hP_eq, hpoly_fin, hsimp_poly, hbnd_q,
    hsimp_q, hdiam, ha_pos, hz_le1, hball_q, htop_q, hwalk_q, hrat_sub_Peps, hy_in_Q, hc_fin_ne,
    hc_fin_init_ne, (by simp only [c_fin, Fin.snoc_last]; exact hH_pos), ?_, hbit_tot⟩
  intro v hv hv_opt
  have hv_z0 : v (Fin.last d) = 0 := by
    by_contra hne0
    have hv_mem := (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last v ▸ hv.1))
    have hz_pos : 0 < v (Fin.last d) := lt_of_le_of_ne hv_mem.2 (Ne.symm hne0)
    have hWv : IsBasis (rockMatrix A_fin a_fin)
        (activeSet (rockMatrix A_fin a_fin) (rockRhs b_fin) v) := hsimp_q v hv
    have hv_eq := eq_basicSol_of_forall_eq (rockMatrix A_fin a_fin) (rockRhs b_fin)
      (activeSet (rockMatrix A_fin a_fin) (rockRhs b_fin) v) hWv
      fun r hr => (Finset.mem_filter.mp hr).2
    obtain ⟨_, _, _, _, _, _, hv_rat, hv_abs, _⟩ :=
      basicSol_bitSize_bound (rockMatrix A_fin a_fin) (rockRhs b_fin)
        (activeSet (rockMatrix A_fin a_fin) (rockRhs b_fin) v) hWv
    rw [← hv_eq] at hv_rat hv_abs
    have hv_lb : (2 : ℚ) ^ (-(φ_Q : ℤ)) ≤ v (Fin.last d) := by
      have h1 := inv_pow_le_abs_of_ratPowBound hne0 (hv_rat (Fin.last d))
      rwa [abs_of_pos hz_pos] at h1
    obtain ⟨x_eps, hx_eps⟩ := hne_Peps
    obtain ⟨y0, hy0_ext, _⟩ := exists_extremePoint_le_obj_of_bounded hbnd_Peps hx_eps 0
    have hUy0 : IsBasis A_rat (activeSet A_rat (bEps b_rat ϵ) y0) :=
      isSimpleHSystem_of_isNonDegenerate hnd_Peps y0 hy0_ext
    have hy0_eq := eq_basicSol_of_forall_eq A_rat (bEps b_rat ϵ)
      (activeSet A_rat (bEps b_rat ϵ) y0) hUy0 fun r hr => (Finset.mem_filter.mp hr).2
    obtain ⟨_, _, _, _, _, _, _, hy0_abs, _⟩ :=
      basicSol_bitSize_bound A_rat (bEps b_rat ϵ) (activeSet A_rat (bEps b_rat ϵ) y0) hUy0
    rw [← hy0_eq] at hy0_abs
    have hl1_c : l1Norm c_rat ≤ (2 : ℚ) ^ ψc_rat :=
      le_trans (le_abs_self _) (abs_le_pow_of_ratPowBound (ratPowBound_l1Norm_vecBit c_rat))
    have hdot_bnd : ∀ (w : Fin d → ℚ) (M : ℕ), (∀ j : Fin d, |w j| ≤ (2 : ℚ) ^ M) →
        |c_rat ⬝ᵥ w| ≤ (2 : ℚ) ^ (ψc_rat + M) := fun w M hw => by
      dsimp only [dotProduct]
      calc |∑ j : Fin d, c_rat j * w j|
          ≤ ∑ j : Fin d, |c_rat j * w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |c_rat j| * |w j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j : Fin d, |c_rat j| * (2 : ℚ) ^ M :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
        _ = l1Norm c_rat * (2 : ℚ) ^ M := by rw [← Finset.sum_mul]; rfl
        _ ≤ (2 : ℚ) ^ ψc_rat * (2 : ℚ) ^ M := mul_le_mul_of_nonneg_right hl1_c (by positivity)
        _ = (2 : ℚ) ^ (ψc_rat + M) := by rw [← pow_add]
    have hy0_dot : |c_rat ⬝ᵥ y0| ≤ (2 : ℚ) ^ (ψc_rat + φ_peps) := hdot_bnd y0 φ_peps hy0_abs
    have hv_dot : |c_rat ⬝ᵥ Fin.init v| ≤ (2 : ℚ) ^ (ψc_rat + φ_Q) :=
      hdot_bnd (Fin.init v) φ_Q fun j => hv_abs j.castSucc
    have hsum_diff : c_rat ⬝ᵥ y0 - c_rat ⬝ᵥ Fin.init v ≤ (2 : ℚ) ^ (φ_Q + φ_peps + ψc_rat + 2) := by
      have h1 : (2 : ℚ) ^ (ψc_rat + φ_peps) ≤ (2 : ℚ) ^ (φ_Q + φ_peps + ψc_rat + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℚ) ^ (ψc_rat + φ_Q) ≤ (2 : ℚ) ^ (φ_Q + φ_peps + ψc_rat + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (2 : ℚ) ^ (φ_Q + φ_peps + ψc_rat + 1) + (2 : ℚ) ^ (φ_Q + φ_peps + ψc_rat + 1) =
          (2 : ℚ) ^ (φ_Q + φ_peps + ψc_rat + 2) := by rw [pow_succ]; ring
      linarith [(abs_le.mp hy0_dot).2, (abs_le.mp hv_dot).1]
    have hH_lb : (2 : ℚ) ^ (φ_Q + 2 * φ_peps + ψc_rat + 5) ≤ H * v (Fin.last d) := by
      have h1 := mul_le_mul_of_nonneg_left hv_lb hH_pos.le
      have h2 : H * (2 : ℚ) ^ (-(φ_Q : ℤ)) = (2 : ℚ) ^ (φ_Q + 2 * φ_peps + ψc_rat + 5) := by
        dsimp only [H]
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 1; push_cast; omega
      linarith
    have hy0_opt := hv_opt (Fin.snoc y0 0) (hy_in_Q y0 hy0_ext.1)
    have hcv : c_fin ⬝ᵥ v = c_rat ⬝ᵥ Fin.init v + H * v (Fin.last d) := by
      conv_lhs => rw [← snoc_init_last v]
      dsimp only [c_fin]; rw [dotProduct_snoc]
    have hcy : c_fin ⬝ᵥ Fin.snoc y0 0 = c_rat ⬝ᵥ y0 := by
      dsimp only [c_fin]; rw [dotProduct_snoc, mul_zero, add_zero]
    have hpow_lt : (2 : ℚ) ^ (φ_Q + φ_peps + ψc_rat + 2) < (2 : ℚ) ^ (φ_Q + 2 * φ_peps + ψc_rat + 5) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hv_init_ext : Fin.init v ∈ Peps.extremePoints ℚ := by
    refine ⟨hrat_sub_Peps v hv, fun p1 hp1 p2 hp2 hcomb => ?_⟩
    have hv_eq : Fin.snoc (Fin.init v) 0 = v := by rw [← hv_z0, snoc_init_last]
    have hsnoc_comb : v ∈ openSegment ℚ (Fin.snoc p1 0) (Fin.snoc p2 0) := by
      rcases hcomb with ⟨a, s, ha, hs, has, heq⟩
      refine ⟨a, s, ha, hs, has, ?_⟩
      ext k; refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [hv_z0]
      · have hj := congrFun heq j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Fin.init_def] at hj ⊢
        exact hj
    have heq_snoc := hv.2 (hy_in_Q p1 hp1) (hy_in_Q p2 hp2) hsnoc_comb
    ext j; have := congrFun heq_snoc j.castSucc; simpa only [Fin.snoc_castSucc, Fin.init_def] using this
  have hW_rat : IsBasis A_rat (activeSet A_rat (bEps b_rat ϵ) (Fin.init v)) :=
    isSimpleHSystem_of_isNonDegenerate hnd_Peps (Fin.init v) hv_init_ext
  let W := activeSet A_rat (bEps b_rat ϵ) (Fin.init v)
  have hW_sol : basicSol A_rat (bEps b_rat ϵ) W hW_rat = Fin.init v :=
    (eq_basicSol_of_forall_eq A_rat (bEps b_rat ϵ) W hW_rat fun i hi =>
      (Finset.mem_filter.mp hi).2).symm
  have hW_opt_peps : ∀ y ∈ Peps, c_rat ⬝ᵥ basicSol A_rat (bEps b_rat ϵ) W hW_rat ≤ c_rat ⬝ᵥ y :=
    fun y hy => by
    rw [hW_sol]
    have h1 := hv_opt (Fin.snoc y 0) (hy_in_Q y hy)
    have hcv : c_fin ⬝ᵥ v = c_rat ⬝ᵥ Fin.init v := by
      conv_lhs => rw [← snoc_init_last v]
      dsimp only [c_fin]; rw [hv_z0, dotProduct_snoc, mul_zero, add_zero]
    have hcy : c_fin ⬝ᵥ Fin.snoc y 0 = c_rat ⬝ᵥ y := by
      dsimp only [c_fin]; rw [dotProduct_snoc, mul_zero, add_zero]
    linarith
  obtain ⟨hsol_P, hopt_P⟩ := h4_opt W hW_rat (hW_sol ▸ hv_init_ext.1) hW_opt_peps
  have hA_inv : ∀ i : Fin m, (((D_row i : ℚ)⁻¹ : ℚ)) • A_rat i = A i := fun i => by
    rw [← hA_smul i, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hD_pos i).ne'), one_smul]
  have hW_orig : IsBasis A W := by
    refine ⟨hW_rat.1, Fintype.linearIndependent_iff.mpr fun g hg i => ?_⟩
    have hzero := Fintype.linearIndependent_iff.mp hW_rat.2
      (fun u => g u * ((D_row u.1 : ℚ)⁻¹)) ?_ i
    · exact (mul_eq_zero.mp hzero).resolve_right (inv_ne_zero (Nat.cast_ne_zero.mpr (hD_pos i.1).ne'))
    · rw [← hg]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hA_inv u.1, smul_smul, mul_comm (g u)]
  have hsol_orig : basicSol A b W hW_orig = basicSol A_rat b_rat W hW_rat := by
    refine (eq_basicSol_of_forall_eq A b W hW_orig fun i hi => ?_).symm
    have h1 := basicSol_eq_on A_rat b_rat W hW_rat i hi
    have h2 : A i ⬝ᵥ basicSol A_rat b_rat W hW_rat =
        (D_row i : ℚ)⁻¹ * (A_rat i ⬝ᵥ basicSol A_rat b_rat W hW_rat) := by
      rw [← hA_inv i, smul_dotProduct, smul_eq_mul]
    rw [h2, h1]; dsimp only [b_rat, intVecToRat]
    rw [← hb_eq i, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hD_pos i).ne'),
      one_mul]
  refine ⟨hv_z0, hv_init_ext, W, hW_orig, ?_, fun x hx => ?_⟩
  · rw [hsol_orig, ← hP_eq]; exact hsol_P
  · rw [hsol_orig]
    have h1 := hopt_P x (hP_eq.symm ▸ hx)
    rw [hDc_smul, hDc_smul] at h1
    exact le_of_mul_le_mul_left h1 (Nat.cast_pos.mpr hDc_pos)

-- ================================================================================================
-- Section 4: Crooked Prism Lifting, Literal Paper Refutation, and Theorems 6.1 & 6.2
-- ================================================================================================

/-- Matrix of the repaired crooked prism `crookedPrismMat A a` in dimension `d + 2` with
`m + 3` rows: the lifted rock constraints `(A_i, a_i, 0)` and `(0, -1, 0)`, lower slope
`z / 3 - y ≤ 0` (`y - z / 3 ≥ 0`), and repaired upper slope `z / 3 + y ≤ 1`. -/
def crookedPrismMat {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a : Fin m → ℚ) :
    Matrix (Fin (m + 3)) (Fin (d + 2)) ℚ :=
  Matrix.of <| Fin.lastCases (Fin.snoc (Fin.snoc (0 : Fin d → ℚ) (1 / 3)) 1) <|
    Fin.lastCases (Fin.snoc (Fin.snoc (0 : Fin d → ℚ) (1 / 3)) (-1)) <|
      fun r => Fin.snoc (rockMatrix A a r) 0

/-- Right-hand side of the repaired crooked prism `crookedPrism A a b`. -/
def crookedPrismRhs {m : ℕ} (b : Fin m → ℚ) : Fin (m + 3) → ℚ :=
  Fin.lastCases (1 : ℚ) <| Fin.lastCases (0 : ℚ) <| rockRhs b

/-- The repaired crooked prism extension `Q_hat` of `rockPolyhedron A a b`:
`{(x, z, y) | Ax + az ≤ b ∧ z ≥ 0 ∧ y - z/3 ≥ 0 ∧ y + z/3 ≤ 1}`. -/
def crookedPrism {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a b : Fin m → ℚ) :
    Set (Fin (d + 2) → ℚ) :=
  polyhedron (crookedPrismMat A a) (crookedPrismRhs b)

private theorem fin_add3_cases {m : ℕ} {P : Fin (m + 3) → Prop}
    (htop : P (Fin.last (m + 2))) (hbot : P (Fin.last (m + 1)).castSucc)
    (hbase : ∀ r : Fin (m + 1), P r.castSucc.castSucc) : ∀ r : Fin (m + 3), P r :=
  Fin.lastCases htop (Fin.lastCases hbot hbase)

/-- Top row of `crookedPrismMat A a` (`y + z / 3 ≤ 1`). -/
theorem crookedPrismMat_top {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a : Fin m → ℚ) :
    crookedPrismMat A a (Fin.last (m + 2)) = Fin.snoc (Fin.snoc (0 : Fin d → ℚ) (1 / 3)) 1 := by
  ext c; dsimp only [crookedPrismMat]; rw [Matrix.of_apply, Fin.lastCases_last]

/-- Bottom-prism row of `crookedPrismMat A a` (`z / 3 - y ≤ 0`). -/
theorem crookedPrismMat_bot {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a : Fin m → ℚ) :
    crookedPrismMat A a (Fin.last (m + 1)).castSucc =
      Fin.snoc (Fin.snoc (0 : Fin d → ℚ) (1 / 3)) (-1) := by
  ext c; dsimp only [crookedPrismMat]
  rw [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

/-- Base-rock row of `crookedPrismMat A a` for `r : Fin (m + 1)`. -/
theorem crookedPrismMat_base {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (a : Fin m → ℚ)
    (r : Fin (m + 1)) :
    crookedPrismMat A a r.castSucc.castSucc = Fin.snoc (rockMatrix A a r) 0 := by
  ext c; dsimp only [crookedPrismMat]
  rw [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

/-- RHS value of `crookedPrismRhs` on the top row. -/
theorem crookedPrismRhs_top {m : ℕ} (b : Fin m → ℚ) :
    crookedPrismRhs b (Fin.last (m + 2)) = 1 := by
  dsimp only [crookedPrismRhs]; rw [Fin.lastCases_last]

/-- RHS value of `crookedPrismRhs` on the bottom-prism row. -/
theorem crookedPrismRhs_bot {m : ℕ} (b : Fin m → ℚ) :
    crookedPrismRhs b (Fin.last (m + 1)).castSucc = 0 := by
  dsimp only [crookedPrismRhs]; rw [Fin.lastCases_castSucc, Fin.lastCases_last]

/-- RHS value of `crookedPrismRhs` on a base row `r : Fin (m + 1)`. -/
theorem crookedPrismRhs_base {m : ℕ} (b : Fin m → ℚ) (r : Fin (m + 1)) :
    crookedPrismRhs b r.castSucc.castSucc = rockRhs b r := by
  dsimp only [crookedPrismRhs]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]

/-- Membership characterization of `Fin.snoc v y` in `crookedPrism A a b`. -/
theorem mem_crookedPrism_snoc_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {a b : Fin m → ℚ}
    {v : Fin (d + 1) → ℚ} {y : ℚ} :
    Fin.snoc v y ∈ crookedPrism A a b ↔
      v ∈ rockPolyhedron A a b ∧ v (Fin.last d) / 3 ≤ y ∧ y + v (Fin.last d) / 3 ≤ 1 := by
  constructor
  · intro hv
    refine ⟨fun r => ?_, ?_, ?_⟩
    · have h := hv r.castSucc.castSucc
      change crookedPrismMat A a r.castSucc.castSucc ⬝ᵥ Fin.snoc v y ≤
        crookedPrismRhs b r.castSucc.castSucc at h
      rw [crookedPrismMat_base, crookedPrismRhs_base, dotProduct_snoc, zero_mul, add_zero] at h
      exact h
    · have h := hv (Fin.last (m + 1)).castSucc
      change crookedPrismMat A a (Fin.last (m + 1)).castSucc ⬝ᵥ Fin.snoc v y ≤
        crookedPrismRhs b (Fin.last (m + 1)).castSucc at h
      rw [crookedPrismMat_bot, crookedPrismRhs_bot, dotProduct_snoc, ← snoc_init_last v,
        dotProduct_snoc, zero_dotProduct, zero_add] at h
      linarith
    · have h := hv (Fin.last (m + 2))
      change crookedPrismMat A a (Fin.last (m + 2)) ⬝ᵥ Fin.snoc v y ≤
        crookedPrismRhs b (Fin.last (m + 2)) at h
      rw [crookedPrismMat_top, crookedPrismRhs_top, dotProduct_snoc, ← snoc_init_last v,
        dotProduct_snoc, zero_dotProduct, zero_add] at h
      linarith
  · rintro ⟨hvQ, hy_lo, hy_hi⟩
    refine fin_add3_cases ?_ ?_ (fun r => ?_)
    · change crookedPrismMat A a (Fin.last (m + 2)) ⬝ᵥ Fin.snoc v y ≤
        crookedPrismRhs b (Fin.last (m + 2))
      rw [crookedPrismMat_top, crookedPrismRhs_top, dotProduct_snoc, ← snoc_init_last v,
        dotProduct_snoc, zero_dotProduct, zero_add]
      linarith
    · change crookedPrismMat A a (Fin.last (m + 1)).castSucc ⬝ᵥ Fin.snoc v y ≤
        crookedPrismRhs b (Fin.last (m + 1)).castSucc
      rw [crookedPrismMat_bot, crookedPrismRhs_bot, dotProduct_snoc, ← snoc_init_last v,
        dotProduct_snoc, zero_dotProduct, zero_add]
      linarith
    · change crookedPrismMat A a r.castSucc.castSucc ⬝ᵥ Fin.snoc v y ≤
        crookedPrismRhs b r.castSucc.castSucc
      rw [crookedPrismMat_base, crookedPrismRhs_base, dotProduct_snoc, zero_mul, add_zero]
      exact hvQ r

-- Helper: boundedness of `crookedPrism A a b` from boundedness of `rockPolyhedron A a b`.
private theorem crookedPrism_isBounded {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {a b : Fin m → ℚ}
    (hbnd : IsBoundedPoly (rockPolyhedron A a b)) :
    IsBoundedPoly (crookedPrism A a b) := by
  rcases hbnd with ⟨R, hR⟩
  refine ⟨R + 1, fun u hu => ?_⟩
  rw [← snoc_init_last u] at hu ⊢
  obtain ⟨hvQ, hy_lo, hy_hi⟩ := mem_crookedPrism_snoc_iff.mp hu
  have hz_nn : 0 ≤ (Fin.init u) (Fin.last d) :=
    (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last (Fin.init u) ▸ hvQ)).2
  have hy_01 : 0 ≤ u (Fin.last (d + 1)) ∧ u (Fin.last (d + 1)) ≤ 1 := ⟨by linarith, by linarith⟩
  have hsq_y : (u (Fin.last (d + 1))) ^ 2 ≤ 1 := by nlinarith [hy_01.1, hy_01.2]
  rw [sqNorm_snoc]
  linarith [hR (Fin.init u) hvQ]

-- Helper: extreme point characterization of `crookedPrism A a b` when `z ≤ 1` on `Q`.
private theorem crookedPrism_extremePoint_elim {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {a b : Fin m → ℚ} (hz_le1 : ∀ v ∈ rockPolyhedron A a b, v (Fin.last d) ≤ 1)
    {u : Fin (d + 2) → ℚ} (hu : u ∈ (crookedPrism A a b).extremePoints ℚ) :
    Fin.init u ∈ (rockPolyhedron A a b).extremePoints ℚ ∧
      (u (Fin.last (d + 1)) = (Fin.init u) (Fin.last d) / 3 ∨
       u (Fin.last (d + 1)) = 1 - (Fin.init u) (Fin.last d) / 3) := by
  have hu_mem : Fin.snoc (Fin.init u) (u (Fin.last (d + 1))) ∈ crookedPrism A a b := by
    rw [snoc_init_last]; exact hu.1
  obtain ⟨hvQ, hy_lo, hy_hi⟩ := mem_crookedPrism_snoc_iff.mp hu_mem
  have hy_eq : u (Fin.last (d + 1)) = (Fin.init u) (Fin.last d) / 3 ∨
      u (Fin.last (d + 1)) = 1 - (Fin.init u) (Fin.last d) / 3 := by
    by_contra hnot; push Not at hnot
    have hlt1 : (Fin.init u) (Fin.last d) / 3 < u (Fin.last (d + 1)) :=
      lt_of_le_of_ne hy_lo (Ne.symm hnot.1)
    have hlt2 : u (Fin.last (d + 1)) < 1 - (Fin.init u) (Fin.last d) / 3 :=
      lt_of_le_of_ne (by linarith) (by intro heq; exact hnot.2 heq)
    let δ := min (u (Fin.last (d + 1)) - (Fin.init u) (Fin.last d) / 3)
      (1 - (Fin.init u) (Fin.last d) / 3 - u (Fin.last (d + 1)))
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    let p1 := Fin.snoc (Fin.init u) (u (Fin.last (d + 1)) - δ)
    let p2 := Fin.snoc (Fin.init u) (u (Fin.last (d + 1)) + δ)
    have hδ1 : δ ≤ u (Fin.last (d + 1)) - (Fin.init u) (Fin.last d) / 3 := min_le_left _ _
    have hδ2 : δ ≤ 1 - (Fin.init u) (Fin.last d) / 3 - u (Fin.last (d + 1)) := min_le_right _ _
    have hp1 : p1 ∈ crookedPrism A a b := mem_crookedPrism_snoc_iff.mpr ⟨hvQ, by linarith, by linarith⟩
    have hp2 : p2 ∈ crookedPrism A a b := mem_crookedPrism_snoc_iff.mpr ⟨hvQ, by linarith, by linarith⟩
    have hseg : u ∈ openSegment ℚ p1 p2 := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext k; refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [p1, p2]; ring
      · simp [p1, p2, Fin.init_def]; ring⟩
    have heq := congrFun (hu.2 hp1 hp2 hseg) (Fin.last (d + 1))
    simp only [p1, Fin.snoc_last] at heq; linarith
  refine ⟨⟨hvQ, fun p1 hp1 p2 hp2 ⟨c, s, hc, hs, hcs, hcomb⟩ => ?_⟩, hy_eq⟩
  rcases hy_eq with hbot | htop
  · let q1 : Fin (d + 2) → ℚ := Fin.snoc (α := fun _ => ℚ) p1 (p1 (Fin.last d) / 3)
    let q2 : Fin (d + 2) → ℚ := Fin.snoc (α := fun _ => ℚ) p2 (p2 (Fin.last d) / 3)
    have hq1 : q1 ∈ crookedPrism A a b := mem_crookedPrism_snoc_iff.mpr
      ⟨hp1, le_rfl, by linarith [hz_le1 p1 hp1]⟩
    have hq2 : q2 ∈ crookedPrism A a b := mem_crookedPrism_snoc_iff.mpr
      ⟨hp2, le_rfl, by linarith [hz_le1 p2 hp2]⟩
    have hseg : u ∈ openSegment ℚ q1 q2 := ⟨c, s, hc, hs, hcs, by
      ext k; refine Fin.lastCases ?_ (fun j => ?_) k
      · have hz := congrFun hcomb (Fin.last d)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
        simp only [q1, q2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last]
        rw [hbot, ← hz]; ring
      · have hj := congrFun hcomb j
        simp only [q1, q2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]
        exact hj⟩
    have heq := hu.2 hq1 hq2 hseg
    ext j; have := congrFun heq j.castSucc; simpa [q1, q2, Fin.init_def] using this
  · let q1 : Fin (d + 2) → ℚ := Fin.snoc (α := fun _ => ℚ) p1 (1 - p1 (Fin.last d) / 3)
    let q2 : Fin (d + 2) → ℚ := Fin.snoc (α := fun _ => ℚ) p2 (1 - p2 (Fin.last d) / 3)
    have hq1 : q1 ∈ crookedPrism A a b := mem_crookedPrism_snoc_iff.mpr
      ⟨hp1, by linarith [hz_le1 p1 hp1], by ring_nf; exact le_rfl⟩
    have hq2 : q2 ∈ crookedPrism A a b := mem_crookedPrism_snoc_iff.mpr
      ⟨hp2, by linarith [hz_le1 p2 hp2], by ring_nf; exact le_rfl⟩
    have hseg : u ∈ openSegment ℚ q1 q2 := ⟨c, s, hc, hs, hcs, by
      ext k; refine Fin.lastCases ?_ (fun j => ?_) k
      · have hz := congrFun hcomb (Fin.last d)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
        simp only [q1, q2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last]
        calc c * (1 - p1 (Fin.last d) / 3) + s * (1 - p2 (Fin.last d) / 3)
            = (c + s) - (c * p1 (Fin.last d) + s * p2 (Fin.last d)) / 3 := by ring
          _ = 1 - (Fin.init u) (Fin.last d) / 3 := by rw [hcs, hz]
          _ = u (Fin.last (d + 1)) := htop.symm
      · have hj := congrFun hcomb j
        simp only [q1, q2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]
        exact hj⟩
    have heq := hu.2 hq1 hq2 hseg
    ext j; have := congrFun heq j.castSucc; simpa [q1, q2, Fin.init_def] using this

-- Helper: lifting any extreme point of `Q` to bottom layer `y = z / 3` gives an extreme point.
private theorem crookedPrism_bot_extremePoint {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {a b : Fin m → ℚ} (hz_le1 : ∀ v ∈ rockPolyhedron A a b, v (Fin.last d) ≤ 1)
    {v : Fin (d + 1) → ℚ} (hv : v ∈ (rockPolyhedron A a b).extremePoints ℚ) :
    Fin.snoc v (v (Fin.last d) / 3) ∈ (crookedPrism A a b).extremePoints ℚ := by
  refine ⟨mem_crookedPrism_snoc_iff.mpr ⟨hv.1, le_rfl, by linarith [hz_le1 v hv.1]⟩,
    fun q1 hq1 q2 hq2 ⟨c, s, hc, hs, hcs, hcomb⟩ => ?_⟩
  have h1 := mem_crookedPrism_snoc_iff.mp (snoc_init_last q1 ▸ hq1)
  have h2 := mem_crookedPrism_snoc_iff.mp (snoc_init_last q2 ▸ hq2)
  have hseg : v ∈ openSegment ℚ (Fin.init q1) (Fin.init q2) := ⟨c, s, hc, hs, hcs, by
    ext j; have hj := congrFun hcomb j.castSucc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Fin.init_def] at hj ⊢
    exact hj⟩
  have hinit_eq := hv.2 h1.1 h2.1 hseg
  have hy_comb : c * q1 (Fin.last (d + 1)) + s * q2 (Fin.last (d + 1)) = v (Fin.last d) / 3 := by
    have := congrFun hcomb (Fin.last (d + 1))
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
  have hy1_ge : v (Fin.last d) / 3 ≤ q1 (Fin.last (d + 1)) := by
    have := h1.2.1; rw [hinit_eq] at this; exact this
  have hy2_eq : v ∈ openSegment ℚ (Fin.init q2) (Fin.init q1) :=
    ⟨s, c, hs, hc, by linarith, by
      ext j; have hj := congrFun hcomb j.castSucc
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Fin.init_def] at hj ⊢
      linarith⟩
  have hinit2 := hv.2 h2.1 h1.1 hy2_eq
  have hy2_ge : v (Fin.last d) / 3 ≤ q2 (Fin.last (d + 1)) := by
    have := h2.2.1; rw [hinit2] at this; exact this
  have hy1_eq : q1 (Fin.last (d + 1)) = v (Fin.last d) / 3 := by
    have h1_nn : 0 ≤ c * (q1 (Fin.last (d + 1)) - v (Fin.last d) / 3) :=
      mul_nonneg hc.le (sub_nonneg.mpr hy1_ge)
    have h2_nn : 0 ≤ s * (q2 (Fin.last (d + 1)) - v (Fin.last d) / 3) :=
      mul_nonneg hs.le (sub_nonneg.mpr hy2_ge)
    have hsum0 : c * (q1 (Fin.last (d + 1)) - v (Fin.last d) / 3) +
        s * (q2 (Fin.last (d + 1)) - v (Fin.last d) / 3) = 0 := by
      calc _ = (c * q1 (Fin.last (d + 1)) + s * q2 (Fin.last (d + 1))) -
              (c + s) * (v (Fin.last d) / 3) := by ring
        _ = 0 := by rw [hy_comb, hcs]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      c * (q1 (Fin.last (d + 1)) - v (Fin.last d) / 3) = 0)).resolve_left hc.ne')
  ext k; refine Fin.lastCases ?_ (fun j => ?_) k
  · simpa using hy1_eq
  · simpa [Fin.init_def] using congrFun hinit_eq j

-- Helper: lifting any extreme point of `Q` to top layer `y = 1 - z / 3` gives an extreme point.
private theorem crookedPrism_top_extremePoint {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {a b : Fin m → ℚ} (hz_le1 : ∀ v ∈ rockPolyhedron A a b, v (Fin.last d) ≤ 1)
    {v : Fin (d + 1) → ℚ} (hv : v ∈ (rockPolyhedron A a b).extremePoints ℚ) :
    Fin.snoc v (1 - v (Fin.last d) / 3) ∈ (crookedPrism A a b).extremePoints ℚ := by
  refine ⟨mem_crookedPrism_snoc_iff.mpr ⟨hv.1, by linarith [hz_le1 v hv.1], by ring_nf; exact le_rfl⟩,
    fun q1 hq1 q2 hq2 ⟨c, s, hc, hs, hcs, hcomb⟩ => ?_⟩
  have h1 := mem_crookedPrism_snoc_iff.mp (snoc_init_last q1 ▸ hq1)
  have h2 := mem_crookedPrism_snoc_iff.mp (snoc_init_last q2 ▸ hq2)
  have hseg : v ∈ openSegment ℚ (Fin.init q1) (Fin.init q2) := ⟨c, s, hc, hs, hcs, by
    ext j; have hj := congrFun hcomb j.castSucc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Fin.init_def] at hj ⊢
    exact hj⟩
  have hinit_eq := hv.2 h1.1 h2.1 hseg
  have hy_comb : c * q1 (Fin.last (d + 1)) + s * q2 (Fin.last (d + 1)) = 1 - v (Fin.last d) / 3 := by
    have := congrFun hcomb (Fin.last (d + 1))
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
  have hy1_le : q1 (Fin.last (d + 1)) ≤ 1 - v (Fin.last d) / 3 := by
    have := h1.2.2; rw [hinit_eq] at this; linarith
  have hy2_eq : v ∈ openSegment ℚ (Fin.init q2) (Fin.init q1) :=
    ⟨s, c, hs, hc, by linarith, by
      ext j; have hj := congrFun hcomb j.castSucc
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, Fin.init_def] at hj ⊢
      linarith⟩
  have hinit2 := hv.2 h2.1 h1.1 hy2_eq
  have hy2_le : q2 (Fin.last (d + 1)) ≤ 1 - v (Fin.last d) / 3 := by
    have := h2.2.2; rw [hinit2] at this; linarith
  have hy1_eq : q1 (Fin.last (d + 1)) = 1 - v (Fin.last d) / 3 := by
    have h1_nn : 0 ≤ c * (1 - v (Fin.last d) / 3 - q1 (Fin.last (d + 1))) :=
      mul_nonneg hc.le (sub_nonneg.mpr hy1_le)
    have h2_nn : 0 ≤ s * (1 - v (Fin.last d) / 3 - q2 (Fin.last (d + 1))) :=
      mul_nonneg hs.le (sub_nonneg.mpr hy2_le)
    have hsum0 : c * (1 - v (Fin.last d) / 3 - q1 (Fin.last (d + 1))) +
        s * (1 - v (Fin.last d) / 3 - q2 (Fin.last (d + 1))) = 0 := by
      calc _ = (c + s) * (1 - v (Fin.last d) / 3) -
              (c * q1 (Fin.last (d + 1)) + s * q2 (Fin.last (d + 1))) := by ring
        _ = 0 := by rw [hy_comb, hcs]; ring
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      c * (1 - v (Fin.last d) / 3 - q1 (Fin.last (d + 1))) = 0)).resolve_left hc.ne')).symm
  ext k; refine Fin.lastCases ?_ (fun j => ?_) k
  · simpa using hy1_eq
  · simpa [Fin.init_def] using congrFun hinit_eq j

-- Helper: `crookedPrism A a b` has a simple H-system whenever `Q` does and `z ≤ 1` on `Q`.
private theorem crookedPrism_isSimpleHSystem {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {a b : Fin m → ℚ} (hsimp : IsSimpleHSystem (rockMatrix A a) (rockRhs b))
    (hz_le1 : ∀ v ∈ rockPolyhedron A a b, v (Fin.last d) ≤ 1) :
    IsSimpleHSystem (crookedPrismMat A a) (crookedPrismRhs b) := by
  intro u hu
  obtain ⟨hv_ext, hy_eq⟩ := crookedPrism_extremePoint_elim hz_le1 hu
  let v := Fin.init u
  let U := activeSet (rockMatrix A a) (rockRhs b) v
  have hU : IsBasis (rockMatrix A a) U := hsimp v hv_ext
  let cast2 : Fin (m + 1) ↪ Fin (m + 3) := Fin.castSuccEmb.trans Fin.castSuccEmb
  have hU_li_base : ∀ (yrow : Fin (m + 3)), yrow ∉ U.map cast2 →
      (crookedPrismMat A a yrow) (Fin.last (d + 1)) ≠ 0 →
      IsBasis (crookedPrismMat A a) (insert yrow (U.map cast2)) := fun yrow hy_not hy_nz => by
    have hcard : (insert yrow (U.map cast2)).card = d + 2 := by
      rw [Finset.card_insert_of_notMem hy_not, Finset.card_map, hU.1]
    refine isBasis_of_ker_eq_zero (crookedPrismMat A a) (insert yrow (U.map cast2)) hcard fun w hw => ?_
    let S := insert yrow (U.map cast2)
    let eS := S.orderIsoOfFin hcard
    have hw_row : ∀ r ∈ S, crookedPrismMat A a r ⬝ᵥ w = 0 := fun r hr => by
      have h0 := congrFun hw (eS.symm ⟨r, hr⟩)
      change basisMatrix (crookedPrismMat A a) S hcard (eS.symm ⟨r, hr⟩) ⬝ᵥ w = 0 at h0
      rwa [basisMatrix_row, congrArg Subtype.val (eS.apply_symm_apply ⟨r, hr⟩)] at h0
    have hU_dot0 : ∀ r ∈ U, rockMatrix A a r ⬝ᵥ Fin.init w = 0 := fun r hr => by
      have h1 := hw_row (cast2 r) (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r, hr, rfl⟩))
      change crookedPrismMat A a r.castSucc.castSucc ⬝ᵥ w = 0 at h1
      rw [crookedPrismMat_base, ← snoc_init_last w, dotProduct_snoc, zero_mul, add_zero] at h1
      exact h1
    have hdetU : IsUnit (basisMatrix (rockMatrix A a) U hU.1).det :=
      isUnit_iff_ne_zero.mpr ((basisMatrix_det_ne_zero_iff (rockMatrix A a) U hU.1).mpr hU)
    have hmul0 : basisMatrix (rockMatrix A a) U hU.1 *ᵥ Fin.init w = 0 := funext fun r => by
      change basisMatrix (rockMatrix A a) U hU.1 r ⬝ᵥ Fin.init w = 0
      rw [basisMatrix_row]
      exact hU_dot0 _ (U.orderIsoOfFin hU.1 r).2
    have hw_init : Fin.init w = 0 := by
      have hinv := congrArg ((basisMatrix (rockMatrix A a) U hU.1)⁻¹ *ᵥ ·) hmul0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetU, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
    have hw_last : w (Fin.last (d + 1)) = 0 := by
      have h1 := hw_row yrow (Finset.mem_insert_self _ _)
      rw [← snoc_init_last (crookedPrismMat A a yrow), ← snoc_init_last w, hw_init,
        dotProduct_snoc, dotProduct_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left hy_nz
    ext k; refine Fin.lastCases (by simpa using hw_last) (fun j => ?_) k
    have hj := congrFun hw_init j; simpa [Fin.init_def] using hj
  have hz_v : v (Fin.last d) ≤ 1 := hz_le1 v hv_ext.1
  rcases hy_eq with hbot | htop
  · have hact : activeSet (crookedPrismMat A a) (crookedPrismRhs b) u =
        insert (Fin.last (m + 1)).castSucc (U.map cast2) := by
      ext r; simp only [activeSet, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map]
      revert r; refine fin_add3_cases ?_ ?_ (fun i => ?_)
      · rw [crookedPrismMat_top, crookedPrismRhs_top, ← snoc_init_last u, dotProduct_snoc]
        conv_lhs => lhs; lhs; rhs; rw [← snoc_init_last (Fin.init u)]
        rw [dotProduct_snoc, zero_dotProduct, zero_add]
        constructor
        · intro heq; exfalso; linarith
        · rintro (h1 | ⟨i, _, h2⟩)
          · exact absurd (congrArg Fin.val h1) (by simp)
          · have hv : i.1 = m + 2 := by simpa [cast2] using congrArg Fin.val h2
            omega
      · rw [crookedPrismMat_bot, crookedPrismRhs_bot, ← snoc_init_last u, dotProduct_snoc]
        conv_lhs => lhs; lhs; rhs; rw [← snoc_init_last (Fin.init u)]
        rw [dotProduct_snoc, zero_dotProduct, zero_add]
        constructor
        · intro _; left; rfl
        · rintro _; linarith
      · rw [crookedPrismMat_base, crookedPrismRhs_base, ← snoc_init_last u, dotProduct_snoc,
          zero_mul, add_zero]
        constructor
        · intro heq; right; exact ⟨i, heq, rfl⟩
        · rintro (h1 | ⟨j, hj, h2⟩)
          · have hv := congrArg Fin.val h1; simp at hv; omega
          · have hij : j = i := cast2.injective h2; subst hij; exact hj
    rw [hact]
    refine hU_li_base (Fin.last (m + 1)).castSucc (fun h => by
      rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
      have hv : i.1 = m + 1 := by simpa [cast2] using congrArg Fin.val hi
      omega) ?_
    rw [crookedPrismMat_bot, Fin.snoc_last]; norm_num
  · have hact : activeSet (crookedPrismMat A a) (crookedPrismRhs b) u =
        insert (Fin.last (m + 2)) (U.map cast2) := by
      ext r; simp only [activeSet, U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map]
      revert r; refine fin_add3_cases ?_ ?_ (fun i => ?_)
      · rw [crookedPrismMat_top, crookedPrismRhs_top, ← snoc_init_last u, dotProduct_snoc]
        conv_lhs => lhs; lhs; rhs; rw [← snoc_init_last (Fin.init u)]
        rw [dotProduct_snoc, zero_dotProduct, zero_add]
        constructor
        · intro _; left; rfl
        · rintro _; linarith
      · rw [crookedPrismMat_bot, crookedPrismRhs_bot, ← snoc_init_last u, dotProduct_snoc]
        conv_lhs => lhs; lhs; rhs; rw [← snoc_init_last (Fin.init u)]
        rw [dotProduct_snoc, zero_dotProduct, zero_add]
        constructor
        · intro heq; exfalso; linarith
        · rintro (h1 | ⟨i, _, h2⟩)
          · exact absurd (congrArg Fin.val h1) (by simp)
          · have hv : i.1 = m + 1 := by simpa [cast2] using congrArg Fin.val h2
            omega
      · rw [crookedPrismMat_base, crookedPrismRhs_base, ← snoc_init_last u, dotProduct_snoc,
          zero_mul, add_zero]
        constructor
        · intro heq; right; exact ⟨i, heq, rfl⟩
        · rintro (h1 | ⟨j, hj, h2⟩)
          · have hv := congrArg Fin.val h1; simp at hv; omega
          · have hij : j = i := cast2.injective h2; subst hij; exact hj
    rw [hact]
    refine hU_li_base (Fin.last (m + 2)) (fun h => by
      rcases Finset.mem_map.mp h with ⟨i, _, hi⟩
      have hv : i.1 = m + 2 := by simpa [cast2] using congrArg Fin.val hi
      omega) ?_
    rw [crookedPrismMat_top, Fin.snoc_last]; norm_num

-- Helper: bottom-layer edge lifting `(v1, v1_z/3) -- (v2, v2_z/3)` from `PolyEdge Q v1 v2`.
private theorem crookedPrism_edge_bottom {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {a b : Fin m → ℚ}
    (hz_le1 : ∀ v ∈ rockPolyhedron A a b, v (Fin.last d) ≤ 1) {v1 v2 : Fin (d + 1) → ℚ}
    (hedge : PolyEdge (rockPolyhedron A a b) v1 v2) :
    PolyEdge (crookedPrism A a b) (Fin.snoc v1 (v1 (Fin.last d) / 3))
      (Fin.snoc v2 (v2 (Fin.last d) / 3)) := by
  rcases hedge with ⟨hv1, hv2, hne, γ, θ, hγ_le, hγ_face⟩
  let r_bot : Fin (d + 2) → ℚ := Fin.snoc (Fin.snoc (0 : Fin d → ℚ) (1 / 3)) (-1)
  let γ' : Fin (d + 2) → ℚ := Fin.snoc γ 0 + r_bot
  have hγ'_dot : ∀ (w : Fin (d + 1) → ℚ) (y : ℚ),
      γ' ⬝ᵥ Fin.snoc w y = γ ⬝ᵥ w + (w (Fin.last d) / 3 - y) := fun w y => by
    dsimp only [γ', r_bot]; rw [add_dotProduct, dotProduct_snoc, dotProduct_snoc]
    conv_lhs => rhs; rw [← snoc_init_last w]
    rw [dotProduct_snoc, zero_dotProduct, zero_add]; ring
  refine ⟨crookedPrism_bot_extremePoint hz_le1 hv1, crookedPrism_bot_extremePoint hz_le1 hv2,
    fun heq => hne (by ext j; have := congrFun heq j.castSucc; simpa using this), γ', θ, fun u hu => ?_, ?_⟩
  · rw [← snoc_init_last u] at hu ⊢
    obtain ⟨hwQ, hy_lo, _⟩ := mem_crookedPrism_snoc_iff.mp hu
    rw [hγ'_dot]; linarith [hγ_le (Fin.init u) hwQ]
  · ext u; constructor
    · rintro ⟨huQ, hu_eq⟩
      rw [← snoc_init_last u] at huQ hu_eq ⊢
      obtain ⟨hwQ, hy_lo, _⟩ := mem_crookedPrism_snoc_iff.mp huQ
      rw [hγ'_dot] at hu_eq
      have hγ_w : γ ⬝ᵥ Fin.init u = θ := by linarith [hγ_le (Fin.init u) hwQ]
      have hy_w : u (Fin.last (d + 1)) = (Fin.init u) (Fin.last d) / 3 := by linarith
      have hw_seg : Fin.init u ∈ segment ℚ v1 v2 := by
        rw [← hγ_face]; exact ⟨hwQ, hγ_w⟩
      rcases hw_seg with ⟨c, s, hc, hs, hcs, hcomb⟩
      refine ⟨c, s, hc, hs, hcs, ?_⟩
      ext k; refine Fin.lastCases ?_ (fun j => ?_) k
      · have hz := congrFun hcomb (Fin.last d)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last] at hz ⊢
        rw [hy_w, ← hz]; ring
      · have hj := congrFun hcomb j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc] at hj ⊢
        exact hj
    · rintro ⟨c, s, hc, hs, hcs, hu_eq⟩; subst hu_eq
      have heq_s : c • Fin.snoc v1 (v1 (Fin.last d) / 3) + s • Fin.snoc v2 (v2 (Fin.last d) / 3) =
          Fin.snoc (c • v1 + s • v2) (c * (v1 (Fin.last d) / 3) + s * (v2 (Fin.last d) / 3)) := by
        ext k; refine Fin.lastCases (by simp) (fun j => by simp) k
      have huQ : Fin.snoc (c • v1 + s • v2) (c * (v1 (Fin.last d) / 3) + s * (v2 (Fin.last d) / 3)) ∈
          crookedPrism A a b := by
        rw [← heq_s]
        exact convex_polyhedron _ _ (crookedPrism_bot_extremePoint hz_le1 hv1).1
          (crookedPrism_bot_extremePoint hz_le1 hv2).1 hc hs hcs
      rw [heq_s]; refine ⟨huQ, ?_⟩
      rw [hγ'_dot]
      have hvw : c • v1 + s • v2 ∈ {p ∈ rockPolyhedron A a b | γ ⬝ᵥ p = θ} := by
        rw [hγ_face]; exact ⟨c, s, hc, hs, hcs, rfl⟩
      rw [hvw.2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

-- Helper: top-layer edge lifting `(v1, 1 - v1_z/3) -- (v2, 1 - v2_z/3)` from `PolyEdge Q v1 v2`.
private theorem crookedPrism_edge_top {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ} {a b : Fin m → ℚ}
    (hz_le1 : ∀ v ∈ rockPolyhedron A a b, v (Fin.last d) ≤ 1) {v1 v2 : Fin (d + 1) → ℚ}
    (hedge : PolyEdge (rockPolyhedron A a b) v1 v2) :
    PolyEdge (crookedPrism A a b) (Fin.snoc v1 (1 - v1 (Fin.last d) / 3))
      (Fin.snoc v2 (1 - v2 (Fin.last d) / 3)) := by
  rcases hedge with ⟨hv1, hv2, hne, γ, θ, hγ_le, hγ_face⟩
  let r_top : Fin (d + 2) → ℚ := Fin.snoc (Fin.snoc (0 : Fin d → ℚ) (1 / 3)) 1
  let γ' : Fin (d + 2) → ℚ := Fin.snoc γ 0 + r_top
  have hγ'_dot : ∀ (w : Fin (d + 1) → ℚ) (y : ℚ),
      γ' ⬝ᵥ Fin.snoc w y = γ ⬝ᵥ w + (y + w (Fin.last d) / 3) := fun w y => by
    dsimp only [γ', r_top]; rw [add_dotProduct, dotProduct_snoc, dotProduct_snoc]
    conv_lhs => rhs; rw [← snoc_init_last w]
    rw [dotProduct_snoc, zero_dotProduct, zero_add]; ring
  refine ⟨crookedPrism_top_extremePoint hz_le1 hv1, crookedPrism_top_extremePoint hz_le1 hv2,
    fun heq => hne (by ext j; have := congrFun heq j.castSucc; simpa using this), γ', θ + 1,
    fun u hu => ?_, ?_⟩
  · rw [← snoc_init_last u] at hu ⊢
    obtain ⟨hwQ, _, hy_hi⟩ := mem_crookedPrism_snoc_iff.mp hu
    rw [hγ'_dot]; linarith [hγ_le (Fin.init u) hwQ]
  · ext u; constructor
    · rintro ⟨huQ, hu_eq⟩
      rw [← snoc_init_last u] at huQ hu_eq ⊢
      obtain ⟨hwQ, _, hy_hi⟩ := mem_crookedPrism_snoc_iff.mp huQ
      rw [hγ'_dot] at hu_eq
      have hγ_w : γ ⬝ᵥ Fin.init u = θ := by linarith [hγ_le (Fin.init u) hwQ]
      have hy_w : u (Fin.last (d + 1)) = 1 - (Fin.init u) (Fin.last d) / 3 := by linarith
      have hw_seg : Fin.init u ∈ segment ℚ v1 v2 := by
        rw [← hγ_face]; exact ⟨hwQ, hγ_w⟩
      rcases hw_seg with ⟨c, s, hc, hs, hcs, hcomb⟩
      refine ⟨c, s, hc, hs, hcs, ?_⟩
      ext k; refine Fin.lastCases ?_ (fun j => ?_) k
      · have hz := congrFun hcomb (Fin.last d)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last] at hz ⊢
        calc c * (1 - v1 (Fin.last d) / 3) + s * (1 - v2 (Fin.last d) / 3)
            = (c + s) - (c * v1 (Fin.last d) + s * v2 (Fin.last d)) / 3 := by ring
          _ = 1 - (Fin.init u) (Fin.last d) / 3 := by rw [hcs, hz]
          _ = u (Fin.last (d + 1)) := hy_w.symm
      · have hj := congrFun hcomb j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc] at hj ⊢
        exact hj
    · rintro ⟨c, s, hc, hs, hcs, hu_eq⟩; subst hu_eq
      have heq_s : c • Fin.snoc v1 (1 - v1 (Fin.last d) / 3) +
            s • Fin.snoc v2 (1 - v2 (Fin.last d) / 3) =
          Fin.snoc (c • v1 + s • v2)
            (c * (1 - v1 (Fin.last d) / 3) + s * (1 - v2 (Fin.last d) / 3)) := by
        ext k; refine Fin.lastCases (by simp) (fun j => by simp) k
      have huQ : Fin.snoc (c • v1 + s • v2)
          (c * (1 - v1 (Fin.last d) / 3) + s * (1 - v2 (Fin.last d) / 3)) ∈ crookedPrism A a b := by
        rw [← heq_s]
        exact convex_polyhedron _ _ (crookedPrism_top_extremePoint hz_le1 hv1).1
          (crookedPrism_top_extremePoint hz_le1 hv2).1 hc hs hcs
      rw [heq_s]; refine ⟨huQ, ?_⟩
      rw [hγ'_dot]
      have hvw : c • v1 + s • v2 ∈ {p ∈ rockPolyhedron A a b | γ ⬝ᵥ p = θ} := by
        rw [hγ_face]; exact ⟨c, s, hc, hs, hcs, rfl⟩
      rw [hvw.2]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc θ + (c * (1 - v1 (Fin.last d) / 3) + s * (1 - v2 (Fin.last d) / 3) +
            (c * v1 (Fin.last d) + s * v2 (Fin.last d)) / 3)
          = θ + (c + s) := by ring
        _ = θ + 1 := by rw [hcs]

-- Helper: vertical edge `(v, v_z/3) -- (v, 1 - v_z/3)` at any extreme point `v` of `Q`.
private theorem crookedPrism_edge_vertical {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {a b : Fin m → ℚ} (hsimp : IsSimpleHSystem (rockMatrix A a) (rockRhs b))
    (hz_le1 : ∀ v ∈ rockPolyhedron A a b, v (Fin.last d) ≤ 1) {v : Fin (d + 1) → ℚ}
    (hv : v ∈ (rockPolyhedron A a b).extremePoints ℚ) :
    PolyEdge (crookedPrism A a b) (Fin.snoc v (v (Fin.last d) / 3))
      (Fin.snoc v (1 - v (Fin.last d) / 3)) := by
  let U := activeSet (rockMatrix A a) (rockRhs b) v
  have hU : IsBasis (rockMatrix A a) U := hsimp v hv
  have hv_eq : v = basicSol (rockMatrix A a) (rockRhs b) U hU :=
    eq_basicSol_of_forall_eq (rockMatrix A a) (rockRhs b) U hU fun r hr => (Finset.mem_filter.mp hr).2
  let γ : Fin (d + 1) → ℚ := ∑ r ∈ U, rockMatrix A a r
  let θ : ℚ := ∑ r ∈ U, rockRhs b r
  have hγ_dot : ∀ w : Fin (d + 1) → ℚ, γ ⬝ᵥ w = ∑ r ∈ U, rockMatrix A a r ⬝ᵥ w := fun w => by
    let f : Fin (m + 1) → (Fin (d + 1) → ℚ) := fun r j => rockMatrix A a r j
    change (∑ r ∈ U, f r) ⬝ᵥ w = ∑ r ∈ U, f r ⬝ᵥ w
    calc (∑ r ∈ U, f r) ⬝ᵥ w
        = ∑ i : Fin (d + 1), (∑ r ∈ U, f r i) * w i :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.sum_apply]
      _ = ∑ i : Fin (d + 1), ∑ r ∈ U, f r i * w i :=
          Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      _ = ∑ r ∈ U, f r ⬝ᵥ w := Finset.sum_comm
  have hz_v := hz_le1 v hv.1
  have hgap : 0 < 1 - 2 * v (Fin.last d) / 3 := by linarith
  refine ⟨crookedPrism_bot_extremePoint hz_le1 hv, crookedPrism_top_extremePoint hz_le1 hv,
    fun heq => by have := congrFun heq (Fin.last (d + 1)); simp at this; linarith,
    Fin.snoc γ 0, θ, fun u hu => ?_, ?_⟩
  · rw [← snoc_init_last u] at hu ⊢
    obtain ⟨hwQ, _, _⟩ := mem_crookedPrism_snoc_iff.mp hu
    rw [dotProduct_snoc, zero_mul, add_zero, hγ_dot]
    exact Finset.sum_le_sum fun r _ => hwQ r
  · ext u; constructor
    · rintro ⟨huQ, hu_eq⟩
      rw [← snoc_init_last u] at huQ hu_eq ⊢
      obtain ⟨hwQ, hy_lo, hy_hi⟩ := mem_crookedPrism_snoc_iff.mp huQ
      rw [dotProduct_snoc, zero_mul, add_zero, hγ_dot] at hu_eq
      have hdiff0 : ∑ r ∈ U, (rockRhs b r - rockMatrix A a r ⬝ᵥ Fin.init u) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      have hw_act : ∀ r ∈ U, rockMatrix A a r ⬝ᵥ Fin.init u = rockRhs b r := fun r hr => by
        have hnn : ∀ s ∈ U, 0 ≤ rockRhs b s - rockMatrix A a s ⬝ᵥ Fin.init u := fun s _ =>
          sub_nonneg.mpr (hwQ s)
        linarith [(Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 r hr]
      have hw_eq : Fin.init u = v := by
        rw [hv_eq]; exact eq_basicSol_of_forall_eq (rockMatrix A a) (rockRhs b) U hU hw_act
      let s : ℚ := (u (Fin.last (d + 1)) - v (Fin.last d) / 3) / (1 - 2 * v (Fin.last d) / 3)
      refine ⟨1 - s, s, ?_, ?_, by ring, ?_⟩
      · rw [sub_nonneg]; dsimp only [s]; rw [div_le_one hgap]; rw [hw_eq] at hy_hi; linarith
      · dsimp only [s]; exact div_nonneg (by rw [hw_eq] at hy_lo; linarith) hgap.le
      · ext k; refine Fin.lastCases ?_ (fun j => ?_) k
        · dsimp only [s]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last]
          have hs_mul : (u (Fin.last (d + 1)) - v (Fin.last d) / 3) / (1 - 2 * v (Fin.last d) / 3) *
              (1 - 2 * v (Fin.last d) / 3) = u (Fin.last (d + 1)) - v (Fin.last d) / 3 :=
            div_mul_cancel₀ _ hgap.ne'
          calc (1 - (u (Fin.last (d + 1)) - v (Fin.last d) / 3) / (1 - 2 * v (Fin.last d) / 3)) *
                  (v (Fin.last d) / 3) +
                ((u (Fin.last (d + 1)) - v (Fin.last d) / 3) / (1 - 2 * v (Fin.last d) / 3)) *
                  (1 - v (Fin.last d) / 3)
              = v (Fin.last d) / 3 +
                  ((u (Fin.last (d + 1)) - v (Fin.last d) / 3) / (1 - 2 * v (Fin.last d) / 3)) *
                    (1 - 2 * v (Fin.last d) / 3) := by ring
            _ = u (Fin.last (d + 1)) := by rw [hs_mul]; ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]
          rw [← add_mul, sub_add_cancel, one_mul, hw_eq]
    · rintro ⟨c, s, hc, hs, hcs, hu_eq⟩; subst hu_eq
      have heq_s : c • Fin.snoc v (v (Fin.last d) / 3) +
            s • Fin.snoc v (1 - v (Fin.last d) / 3) =
          Fin.snoc v (c * (v (Fin.last d) / 3) + s * (1 - v (Fin.last d) / 3)) := by
        ext k; refine Fin.lastCases (by simp) (fun j => ?_) k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]
        rw [← add_mul, hcs, one_mul]
      have huQ : Fin.snoc v (c * (v (Fin.last d) / 3) + s * (1 - v (Fin.last d) / 3)) ∈
          crookedPrism A a b := by
        rw [← heq_s]
        exact convex_polyhedron _ _ (crookedPrism_bot_extremePoint hz_le1 hv).1
          (crookedPrism_top_extremePoint hz_le1 hv).1 hc hs hcs
      rw [heq_s]; refine ⟨huQ, ?_⟩
      rw [dotProduct_snoc, zero_mul, add_zero, hγ_dot]
      exact Finset.sum_congr rfl fun r hr => (Finset.mem_filter.mp hr).2

-- Helper: objective increase along any `z`-increasing step of `Q` for `c_y`.
private theorem crookedPrism_slope_step_lt {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {a b : Fin m → ℚ} (hsimp : IsSimpleHSystem (rockMatrix A a) (rockRhs b))
    (c : Fin d → ℚ) {u v : Fin (d + 1) → ℚ}
    (hu : u ∈ (rockPolyhedron A a b).extremePoints ℚ)
    (hv : v ∈ (rockPolyhedron A a b).extremePoints ℚ) (hz_lt : u (Fin.last d) < v (Fin.last d)) :
    let φ_Q := rockBitSize A a b
    let c_y := 6 * l1Norm c * (2 : ℚ) ^ (8 * φ_Q) + 1
    let c_hat : Fin (d + 2) → ℚ := Fin.snoc (Fin.snoc c 0) c_y
    c_hat ⬝ᵥ Fin.snoc u (u (Fin.last d) / 3) < c_hat ⬝ᵥ Fin.snoc v (v (Fin.last d) / 3) ∧
    c_hat ⬝ᵥ Fin.snoc v (1 - v (Fin.last d) / 3) < c_hat ⬝ᵥ Fin.snoc u (1 - u (Fin.last d) / 3) := by
  intro φ_Q c_y c_hat
  have hUu := hsimp u hu; have hUv := hsimp v hv
  have hu_eq : u = basicSol (rockMatrix A a) (rockRhs b) (activeSet _ _ u) hUu :=
    eq_basicSol_of_forall_eq _ _ _ hUu fun r hr => (Finset.mem_filter.mp hr).2
  have hv_eq : v = basicSol (rockMatrix A a) (rockRhs b) (activeSet _ _ v) hUv :=
    eq_basicSol_of_forall_eq _ _ _ hUv fun r hr => (Finset.mem_filter.mp hr).2
  obtain ⟨_, _, _, _, _, _, hu_rat, hu_abs, _⟩ :=
    basicSol_bitSize_bound (rockMatrix A a) (rockRhs b) (activeSet _ _ u) hUu
  obtain ⟨_, _, _, _, _, _, hv_rat, hv_abs, _⟩ :=
    basicSol_bitSize_bound (rockMatrix A a) (rockRhs b) (activeSet _ _ v) hUv
  rw [← hu_eq] at hu_rat hu_abs
  rw [← hv_eq] at hv_rat hv_abs
  have hdz_pos : 0 < v (Fin.last d) - u (Fin.last d) := sub_pos.mpr hz_lt
  have hdz_rb : RatPowBound (v (Fin.last d) - u (Fin.last d)) (2 * φ_Q + 1) := by
    have h := ratPowBound_sub (hv_rat (Fin.last d)) (hu_rat (Fin.last d))
    dsimp only [φ_Q, rockBitSize]
    rwa [show sysBitSize (rockMatrix A a) (rockRhs b) + sysBitSize (rockMatrix A a) (rockRhs b) + 1 =
      2 * sysBitSize (rockMatrix A a) (rockRhs b) + 1 by omega] at h
  have hdz_lb : (2 : ℚ) ^ (-(2 * (φ_Q : ℤ) + 1)) ≤ v (Fin.last d) - u (Fin.last d) := by
    have h1 := inv_pow_le_abs_of_ratPowBound hdz_pos.ne' hdz_rb
    rwa [abs_of_pos hdz_pos] at h1
  have hφQ_ge1 : 1 ≤ φ_Q := by
    have := (dim_le_sysBitSize (rockMatrix A a) (rockRhs b)).2; dsimp only [φ_Q, rockBitSize]; omega
  have hcdot_diff : |c ⬝ᵥ Fin.init v - c ⬝ᵥ Fin.init u| ≤ l1Norm c * (2 : ℚ) ^ (φ_Q + 1) := by
    have h1 : ∀ w : Fin (d + 1) → ℚ, (∀ j : Fin d, |w j.castSucc| ≤ (2 : ℚ) ^ φ_Q) →
        |c ⬝ᵥ Fin.init w| ≤ l1Norm c * (2 : ℚ) ^ φ_Q := fun w hw => by
      dsimp only [dotProduct, l1Norm]
      calc |∑ j : Fin d, c j * Fin.init w j|
          ≤ ∑ j : Fin d, |c j * Fin.init w j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |c j| * |Fin.init w j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j : Fin d, |c j| * (2 : ℚ) ^ φ_Q :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
        _ = (∑ j : Fin d, |c j|) * (2 : ℚ) ^ φ_Q := by rw [← Finset.sum_mul]
    have hpu := h1 u fun j => hu_abs j.castSucc
    have hpv := h1 v fun j => hv_abs j.castSucc
    have hpow : l1Norm c * (2 : ℚ) ^ φ_Q + l1Norm c * (2 : ℚ) ^ φ_Q = l1Norm c * (2 : ℚ) ^ (φ_Q + 1) := by
      rw [pow_succ]; ring
    exact le_trans (abs_sub _ _) (by linarith)
  have hcy_gain : l1Norm c * (2 : ℚ) ^ (φ_Q + 1) < (c_y / 3) * (v (Fin.last d) - u (Fin.last d)) := by
    have hsplit : (c_y / 3) * (v (Fin.last d) - u (Fin.last d)) =
        (2 * l1Norm c * (2 : ℚ) ^ (8 * φ_Q)) * (v (Fin.last d) - u (Fin.last d)) +
        (1 / 3 : ℚ) * (v (Fin.last d) - u (Fin.last d)) := by
      dsimp only [c_y]; ring
    have hmain : l1Norm c * (2 : ℚ) ^ (φ_Q + 1) ≤
        (2 * l1Norm c * (2 : ℚ) ^ (8 * φ_Q)) * (v (Fin.last d) - u (Fin.last d)) := by
      have hl1_nn : 0 ≤ l1Norm c := l1Norm_nonneg c
      have hpow8 : (0 : ℚ) ≤ (2 : ℚ) ^ (8 * φ_Q) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hdz_lb
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hl1_nn) hpow8)
      have h2 : (2 * l1Norm c * (2 : ℚ) ^ (8 * φ_Q)) * (2 : ℚ) ^ (-(2 * (φ_Q : ℤ) + 1)) =
          l1Norm c * (2 : ℚ) ^ (6 * φ_Q) := by
        have h2pow : (2 : ℚ) * (2 : ℚ) ^ (8 * φ_Q) * (2 : ℚ) ^ (-(2 * (φ_Q : ℤ) + 1)) =
            (2 : ℚ) ^ (6 * φ_Q) := by
          rw [← zpow_natCast (2 : ℚ) (8 * φ_Q), ← zpow_natCast (2 : ℚ) (6 * φ_Q)]
          calc (2 : ℚ) * (2 : ℚ) ^ ((8 * φ_Q : ℕ) : ℤ) * (2 : ℚ) ^ (-(2 * (φ_Q : ℤ) + 1))
              = (2 : ℚ) ^ (1 : ℤ) * (2 : ℚ) ^ ((8 * φ_Q : ℕ) : ℤ) *
                  (2 : ℚ) ^ (-(2 * (φ_Q : ℤ) + 1)) := by rw [zpow_one]
            _ = (2 : ℚ) ^ ((1 : ℤ) + (8 * φ_Q : ℕ) + -(2 * (φ_Q : ℤ) + 1)) := by
                  rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
            _ = (2 : ℚ) ^ ((6 * φ_Q : ℕ) : ℤ) := by congr 1; push_cast; omega
        calc (2 * l1Norm c * (2 : ℚ) ^ (8 * φ_Q)) * (2 : ℚ) ^ (-(2 * (φ_Q : ℤ) + 1))
            = l1Norm c * ((2 : ℚ) * (2 : ℚ) ^ (8 * φ_Q) * (2 : ℚ) ^ (-(2 * (φ_Q : ℤ) + 1))) := by
                ring
          _ = l1Norm c * (2 : ℚ) ^ (6 * φ_Q) := by rw [h2pow]
      have hpow : (2 : ℚ) ^ (φ_Q + 1) ≤ (2 : ℚ) ^ (6 * φ_Q) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [mul_le_mul_of_nonneg_left hpow hl1_nn]
    linarith [mul_pos (by norm_num : (0 : ℚ) < 1 / 3) hdz_pos]
  have hdot_eval : ∀ (w : Fin (d + 1) → ℚ) (y : ℚ),
      c_hat ⬝ᵥ Fin.snoc w y = c ⬝ᵥ Fin.init w + c_y * y := fun w y => by
    dsimp only [c_hat]; rw [dotProduct_snoc]
    conv_lhs => lhs; rhs; rw [← snoc_init_last w]
    rw [dotProduct_snoc, zero_mul, add_zero]
  rw [hdot_eval, hdot_eval, hdot_eval, hdot_eval]
  constructor
  · have := (abs_le.mp hcdot_diff).1
    have hdiff : c_y * (v (Fin.last d) / 3) - c_y * (u (Fin.last d) / 3) =
        (c_y / 3) * (v (Fin.last d) - u (Fin.last d)) := by ring
    linarith
  · have := (abs_le.mp hcdot_diff).2
    have hdiff : c_y * (1 - u (Fin.last d) / 3) - c_y * (1 - v (Fin.last d) / 3) =
        (c_y / 3) * (v (Fin.last d) - u (Fin.last d)) := by ring
    linarith

-- Helper: reverse a chain along a symmetric/flipped step relation.
private theorem chain_reverse_of_flip {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.IsChain (fun a b => R b a)) : l.reverse.IsChain R := by
  have hcat : ∀ {xs : List α} {x : α}, xs.IsChain R → (∀ a, xs.getLast? = some a → R a x) →
      (xs ++ [x]).IsChain R := fun {xs} {x} hxs hlast => by
    induction xs with
    | nil => exact List.isChain_singleton x
    | cons u us ih =>
      cases us with
      | nil => exact List.isChain_cons_cons.mpr ⟨hlast u rfl, List.isChain_singleton x⟩
      | cons v vs =>
        rcases List.isChain_cons_cons.mp hxs with ⟨huv, hrest⟩
        exact List.isChain_cons_cons.mpr ⟨huv, ih hrest (fun a ha => hlast a (by simpa using ha))⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rcases List.isChain_cons_cons.mp hl with ⟨hyx, hrest⟩
      rw [List.reverse_cons]
      refine hcat (ih hrest) fun a ha => ?_
      have hhd : (y :: ys).head? = some a := by
        rw [← List.getLast?_reverse]; simpa using ha
      simp only [List.head?_cons, Option.some.injEq] at hhd
      rwa [← hhd]

-- Helper: append two compatible nonempty chains cleanly without duplicating the join vertex.
private theorem poly_chain_append {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (hne1 : l1 ≠ []) (hne2 : l2 ≠ []) {mid : α}
    (hl1 : l1.getLast? = some mid) (hl2 : l2.head? = some mid)
    (hc1 : l1.IsChain R) (hc2 : l2.IsChain R) :
    ∃ r : List α, r ≠ [] ∧ r.head? = l1.head? ∧ r.getLast? = l2.getLast? ∧
      r.IsChain R ∧ r.length ≤ l1.length + l2.length - 1 := by
  cases l2 with
  | nil => exact absurd rfl hne2
  | cons m2 t2 =>
    simp only [List.head?_cons, Option.some.injEq] at hl2
    have hcons : (l1 ++ t2).IsChain R := by
      induction l1 with
      | nil => exact absurd rfl hne1
      | cons x xs ih =>
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl1
          have hxm : x = m2 := hl1.trans hl2.symm
          subst hxm
          cases t2 with
          | nil => exact List.isChain_singleton x
          | cons y ys => exact hc2
        | cons y ys =>
          rcases List.isChain_cons_cons.mp hc1 with ⟨hxy, hrest⟩
          exact List.isChain_cons_cons.mpr ⟨hxy, ih (List.cons_ne_nil y ys) (by simpa using hl1) hrest⟩
    refine ⟨l1 ++ t2, List.append_ne_nil_of_left_ne_nil hne1 t2, ?_, ?_, hcons, ?_⟩
    · cases l1 with | nil => exact absurd rfl hne1 | cons _ _ => rfl
    · cases t2 with
      | nil => rw [List.append_nil, hl1, hl2]; rfl
      | cons y ys =>
        have hlast_app : (l1 ++ y :: ys).getLast? = (y :: ys).getLast? :=
          List.getLast?_append_of_ne_nil l1 (List.cons_ne_nil y ys)
        rw [hlast_app]; simp
    · simp only [List.length_append, List.length_cons]; omega

/-- **Literal Paper `y - z/3 ≤ 1` Bug Refutation (`crookedPrism_literal_y_minus_refutation`):**
On the literal paper upper inequality `y - z / 3 ≤ 1` (instead of `y + z / 3 ≤ 1`), for the
bounded simple `1`-dimensional rock `Q_ex = {(x, z) | -x + z/2 ≤ 0, x + z/2 ≤ 1, z ≥ 0}` with
`c = ![1]` and slope `c_y = 6 * l1Norm c * 2 ^ (8 * φ_Q) + 1`, the literal top apex
`t_lit = (1/2, 1, 4/3)` lies in the literal crooked prism and has strictly higher objective
`(c, 0, c_y)` than `(1, 0, 1)`, refuting both optimality of `(w*, 0, 1)` and existence
of a monotone edge walk from `t_lit` to `(1, 0, 1)`. -/
theorem crookedPrism_literal_y_minus_refutation :
    ∃ (A_ex : Matrix (Fin 2) (Fin 1) ℚ) (a_ex b_ex : Fin 2 → ℚ) (c_ex : Fin 1 → ℚ),
      let Q_ex := rockPolyhedron A_ex a_ex b_ex
      let Q_lit : Set (Fin 3 → ℚ) :=
        {u | Fin.init u ∈ Q_ex ∧ (Fin.init u) (Fin.last 1) / 3 ≤ u (Fin.last 2) ∧
          u (Fin.last 2) - (Fin.init u) (Fin.last 1) / 3 ≤ 1}
      let t_lit : Fin 3 → ℚ := Fin.snoc (Fin.snoc ![1 / 2] 1) (4 / 3)
      let w_target : Fin 3 → ℚ := Fin.snoc (Fin.snoc ![1] 0) 1
      let c_y := 6 * l1Norm c_ex * (2 : ℚ) ^ (8 * rockBitSize A_ex a_ex b_ex) + 1
      let c_hat := Fin.snoc (Fin.snoc c_ex 0) c_y
      t_lit ∈ Q_lit ∧ w_target ∈ Q_lit ∧
      c_hat ⬝ᵥ w_target < c_hat ⬝ᵥ t_lit ∧
      (∀ p : List (Fin 3 → ℚ), IsPolyWalk Q_lit t_lit w_target p →
        ¬ p.IsChain (fun a b => PolyEdge Q_lit a b ∧ c_hat ⬝ᵥ a < c_hat ⬝ᵥ b)) := by
  let A_ex : Matrix (Fin 2) (Fin 1) ℚ := ![![-1], ![1]]
  let a_ex : Fin 2 → ℚ := ![1 / 2, 1 / 2]
  let b_ex : Fin 2 → ℚ := ![0, 1]
  let c_ex : Fin 1 → ℚ := ![1]
  refine ⟨A_ex, a_ex, b_ex, c_ex, ?_⟩
  intro Q_ex Q_lit t_lit w_target c_y c_hat
  have ht_Q : Fin.snoc ![1 / 2] 1 ∈ Q_ex := mem_rockPolyhedron_snoc_iff.mpr ⟨fun i => by
    fin_cases i <;> norm_num [A_ex, a_ex, b_ex, dotProduct], by norm_num⟩
  have hw_Q : Fin.snoc ![1] 0 ∈ Q_ex := mem_rockPolyhedron_snoc_iff.mpr ⟨fun i => by
    fin_cases i <;> norm_num [A_ex, a_ex, b_ex, dotProduct], by norm_num⟩
  have ht_init : Fin.init t_lit = Fin.snoc ![1 / 2] 1 := by
    ext i; fin_cases i <;> rfl
  have hw_init : Fin.init w_target = Fin.snoc ![1] 0 := by
    ext i; fin_cases i <;> rfl
  have ht_z : (Fin.init t_lit) (Fin.last 1) = 1 := by
    rw [ht_init, snoc_vec_last]
  have ht_y : t_lit (Fin.last 2) = 4 / 3 := by
    dsimp only [t_lit]; rw [snoc_vec_last]
  have hw_z : (Fin.init w_target) (Fin.last 1) = 0 := by
    rw [hw_init, snoc_vec_last]
  have hw_y : w_target (Fin.last 2) = 1 := by
    dsimp only [w_target]; rw [snoc_vec_last]
  have ht_mem : t_lit ∈ Q_lit := ⟨ht_init ▸ ht_Q,
    by rw [ht_z, ht_y]; norm_num, by rw [ht_z, ht_y]; norm_num⟩
  have hw_mem : w_target ∈ Q_lit := ⟨hw_init ▸ hw_Q,
    by rw [hw_z, hw_y]; norm_num, by rw [hw_z, hw_y]; norm_num⟩
  have hcy_ge : 2 ≤ c_y := by
    have hl1 : 1 ≤ l1Norm c_ex := by simp [l1Norm, c_ex]
    have hpow : (1 : ℚ) ≤ (2 : ℚ) ^ (8 * rockBitSize A_ex a_ex b_ex) :=
      one_le_pow₀ (by norm_num)
    dsimp only [c_y]; nlinarith only [hl1, hpow]
  have hobj_lt : c_hat ⬝ᵥ w_target < c_hat ⬝ᵥ t_lit := by
    have hw_dot : c_hat ⬝ᵥ w_target = 1 + c_y := by
      simp [c_hat, w_target, c_ex, dotProduct, Fin.sum_univ_three]
    have ht_dot : c_hat ⬝ᵥ t_lit = 1 / 2 + (4 / 3 : ℚ) * c_y := by
      simp [c_hat, t_lit, c_ex, dotProduct, Fin.sum_univ_three]; ring
    linarith
  refine ⟨ht_mem, hw_mem, hobj_lt, fun p hp hch => ?_⟩
  have hmono : ∀ (l : List (Fin 3 → ℚ)),
      l.IsChain (fun a b => PolyEdge Q_lit a b ∧ c_hat ⬝ᵥ a < c_hat ⬝ᵥ b) →
      ∀ a b : Fin 3 → ℚ, l.head? = some a → l.getLast? = some b →
      a = b ∨ c_hat ⬝ᵥ a < c_hat ⬝ᵥ b := by
    intro l hl
    induction l with
    | nil => intro _ _ hhd; simp at hhd
    | cons x xs ih =>
      cases xs with
      | nil =>
        intro a b hhd hlast
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlast
        left; exact hhd.symm.trans hlast
      | cons y ys =>
        intro a b hhd hlast
        simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        rcases List.isChain_cons_cons.mp hl with ⟨⟨_, hxy⟩, hrest⟩
        have hy_end := ih hrest y b rfl (by simpa [List.getLast?_cons] using hlast)
        right; rcases hy_end with rfl | hlt
        · exact hxy
        · exact lt_trans hxy hlt
  rcases hp with ⟨hne, hhd, hlast, _⟩
  cases p with
  | nil => exact absurd rfl hne
  | cons x xs =>
    rcases hmono (x :: xs) hch t_lit w_target hhd hlast with heq | hlt
    · have := congrArg (fun u : Fin 3 → ℚ => u (Fin.last 2)) heq
      simp [t_lit, w_target] at this; norm_num at this
    · linarith

/-- **Theorem 6.1 (Crooked Prism Lifting for Rock Extensions):**
Given any bounded simple H-system rock extension `Q = rockPolyhedron A a b` of diameter
`≤ Δ` with interior ball, `z ≤ 1` everywhere on `Q`, projections in `P = polyhedron A b`,
and `z`-increasing walks of length `≤ L` from every non-base vertex to `top`, the
repaired crooked prism `Q_hat = crookedPrism A a b` is a simple polytope in dimension `d + 2`
of diameter `≤ Δ + 1` and bit-size `≤ 4 * rockBitSize A a b + 30` whose projection equals
`P`, and for every objective `c : Fin d → ℚ` maximizing over `P` at `w* ∈ P`, setting
`c_y = 6 * l1Norm c * 2 ^ (8 * rockBitSize A a b) + 1` makes `(w*, 0, 1)` maximal on `Q_hat`
and reachable from every base-layer vertex `(v, v_z / 3)` along a strictly
`(c, 0, c_y)`-increasing edge walk of length `≤ 2 * L + 3`. -/
theorem theorem6_1 {m d : ℕ} (_hd : 1 ≤ d) (A : Matrix (Fin m) (Fin d) ℚ) (a b : Fin m → ℚ)
    (hbnd : IsBoundedPoly (rockPolyhedron A a b))
    (hsimp : IsSimpleHSystem (rockMatrix A a) (rockRhs b))
    (hball_Q : ∃ (oq : Fin (d + 1) → ℚ) (rq : ℚ), 0 < rq ∧ sqBall rq oq ⊆ rockPolyhedron A a b)
    (hz_le1 : ∀ v ∈ rockPolyhedron A a b, v (Fin.last d) ≤ 1)
    (hproj : ∀ v ∈ rockPolyhedron A a b, Fin.init v ∈ polyhedron A b)
    {Δ L : ℕ} (hdiam : PolyDiamLe (rockPolyhedron A a b) Δ)
    {top : Fin (d + 1) → ℚ} (htop_ext : top ∈ (rockPolyhedron A a b).extremePoints ℚ)
    (hwalk : ∀ v ∈ (rockPolyhedron A a b).extremePoints ℚ, v (Fin.last d) ≠ 0 →
      ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk (rockPolyhedron A a b) v top p ∧
        p.length - 1 ≤ L) :
    let Q := rockPolyhedron A a b
    let Q_hat := crookedPrism A a b
    IsSimplePolytope Q_hat ∧ IsBoundedPoly Q_hat ∧ PolyDiamLe Q_hat (Δ + 1) ∧
    sysBitSize (crookedPrismMat A a) (crookedPrismRhs b) ≤ 4 * rockBitSize A a b + 30 ∧
    (∀ u ∈ Q_hat, Fin.init (Fin.init u) ∈ polyhedron A b) ∧
    (∀ x ∈ polyhedron A b, Fin.snoc (Fin.snoc x 0) 0 ∈ Q_hat) ∧
    ∀ (c : Fin d → ℚ) {w_opt : Fin d → ℚ},
      w_opt ∈ (polyhedron A b).extremePoints ℚ → (∀ x ∈ polyhedron A b, c ⬝ᵥ x ≤ c ⬝ᵥ w_opt) →
      let φ_Q := rockBitSize A a b
      let c_y := 6 * l1Norm c * (2 : ℚ) ^ (8 * φ_Q) + 1
      let c_hat : Fin (d + 2) → ℚ := Fin.snoc (Fin.snoc c 0) c_y
      let w1 : Fin (d + 2) → ℚ := Fin.snoc (Fin.snoc w_opt 0) 1
      w1 ∈ Q_hat.extremePoints ℚ ∧
      (∀ u ∈ Q_hat, c_hat ⬝ᵥ u ≤ c_hat ⬝ᵥ w1) ∧
      ∀ v ∈ Q.extremePoints ℚ,
        ∃ p : List (Fin (d + 2) → ℚ),
          IsPolyWalk Q_hat (Fin.snoc v (v (Fin.last d) / 3)) w1 p ∧
          p.IsChain (fun p1 p2 => PolyEdge Q_hat p1 p2 ∧ c_hat ⬝ᵥ p1 < c_hat ⬝ᵥ p2) ∧
          p.length - 1 ≤ 2 * L + 3 := by
  intro Q Q_hat
  have hbnd_hat := crookedPrism_isBounded hbnd
  have hsimp_hat := crookedPrism_isSimpleHSystem hsimp hz_le1
  have hball_hat : ∃ (o_hat : Fin (d + 2) → ℚ) (r_hat : ℚ), 0 < r_hat ∧ sqBall r_hat o_hat ⊆ Q_hat := by
    obtain ⟨oq, rq, hrq, hball⟩ := hball_Q
    let r_hat := min rq (1 / 12 : ℚ)
    refine ⟨Fin.snoc oq (1 / 2), r_hat, lt_min hrq (by norm_num), fun u hu => ?_⟩
    rw [← snoc_init_last u] at hu ⊢
    have hsq_lt : sqDist (Fin.init u) oq + (u (Fin.last (d + 1)) - 1 / 2) ^ 2 < r_hat ^ 2 := by
      have hu' : sqDist (Fin.snoc (Fin.init u) (u (Fin.last (d + 1)))) (Fin.snoc oq (1 / 2)) <
          r_hat ^ 2 := hu
      rwa [sqDist_snoc] at hu'
    have hinit_ball : Fin.init u ∈ sqBall rq oq := by
      have h1 : sqDist (Fin.init u) oq < r_hat ^ 2 := by linarith [sq_nonneg (u (Fin.last (d + 1)) - 1 / 2)]
      have h2 : r_hat ^ 2 ≤ rq ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (lt_min hrq (by norm_num)).le (min_le_left _ _)
      exact lt_of_lt_of_le h1 h2
    have hinit_Q : Fin.init u ∈ Q := hball hinit_ball
    have hz_ge0 : 0 ≤ (Fin.init u) (Fin.last d) :=
      (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last (Fin.init u) ▸ hinit_Q)).2
    have hz_le : (Fin.init u) (Fin.last d) ≤ 1 := hz_le1 _ hinit_Q
    have hy_sq : (u (Fin.last (d + 1)) - 1 / 2) ^ 2 < (1 / 12 : ℚ) ^ 2 := by
      have h1 : (u (Fin.last (d + 1)) - 1 / 2) ^ 2 < r_hat ^ 2 := by
        linarith [sqDist_nonneg (Fin.init u) oq]
      have h2 : r_hat ^ 2 ≤ (1 / 12 : ℚ) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (lt_min hrq (by norm_num)).le (min_le_right _ _)
      exact lt_of_lt_of_le h1 h2
    have hy_abs : |u (Fin.last (d + 1)) - 1 / 2| < 1 / 12 := by
      by_contra hge; push Not at hge
      have hsq := mul_self_le_mul_self (by norm_num : (0 : ℚ) ≤ 1 / 12) hge
      rw [← sq, ← sq, sq_abs] at hsq; linarith
    have hy_lo : 5 / 12 < u (Fin.last (d + 1)) := by linarith [(abs_lt.mp hy_abs).1]
    have hy_hi : u (Fin.last (d + 1)) < 7 / 12 := by linarith [(abs_lt.mp hy_abs).2]
    exact mem_crookedPrism_snoc_iff.mpr ⟨hinit_Q, by linarith, by linarith⟩
  have hsimp_poly : IsSimplePolytope Q_hat :=
    @isSimplePolytope_of_simpleHSystem (m + 3) (d + 2) (by omega)
      (crookedPrismMat A a) (crookedPrismRhs b) hball_hat hbnd_hat hsimp_hat
  have hlift_walk_bot : ∀ {v1 v2 : Fin (d + 1) → ℚ} {p : List (Fin (d + 1) → ℚ)},
      IsPolyWalk Q v1 v2 p →
      IsPolyWalk Q_hat (Fin.snoc v1 (v1 (Fin.last d) / 3)) (Fin.snoc v2 (v2 (Fin.last d) / 3))
        (p.map fun w => Fin.snoc w (w (Fin.last d) / 3)) := by
    intro v1 v2 p ⟨hne, hhd, hlast, hch⟩
    refine ⟨by simpa using hne, ?_, ?_, ?_⟩
    · cases p with
      | nil => exact absurd rfl hne
      | cons x xs => simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hhd ⊢; rw [hhd]
    · simp only [List.getLast?_map, hlast]; rfl
    · clear hne hhd hlast
      induction p with
      | nil => simp
      | cons x xs ih =>
        cases xs with
        | nil => simp
        | cons y ys =>
          rcases List.isChain_cons_cons.mp hch with ⟨hedge, hrest⟩
          exact List.isChain_cons_cons.mpr ⟨crookedPrism_edge_bottom hz_le1 hedge, ih hrest⟩
  have hlift_walk_top : ∀ {v1 v2 : Fin (d + 1) → ℚ} {p : List (Fin (d + 1) → ℚ)},
      IsPolyWalk Q v1 v2 p →
      IsPolyWalk Q_hat (Fin.snoc v1 (1 - v1 (Fin.last d) / 3)) (Fin.snoc v2 (1 - v2 (Fin.last d) / 3))
        (p.map fun w => Fin.snoc w (1 - w (Fin.last d) / 3)) := by
    intro v1 v2 p ⟨hne, hhd, hlast, hch⟩
    refine ⟨by simpa using hne, ?_, ?_, ?_⟩
    · cases p with
      | nil => exact absurd rfl hne
      | cons x xs => simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hhd ⊢; rw [hhd]
    · simp only [List.getLast?_map, hlast]; rfl
    · clear hne hhd hlast
      induction p with
      | nil => simp
      | cons x xs ih =>
        cases xs with
        | nil => simp
        | cons y ys =>
          rcases List.isChain_cons_cons.mp hch with ⟨hedge, hrest⟩
          exact List.isChain_cons_cons.mpr ⟨crookedPrism_edge_top hz_le1 hedge, ih hrest⟩
  have hdiam_hat : PolyDiamLe Q_hat (Δ + 1) := fun u1 hu1 u2 hu2 => by
    obtain ⟨hv1, hy1⟩ := crookedPrism_extremePoint_elim hz_le1 hu1
    obtain ⟨hv2, hy2⟩ := crookedPrism_extremePoint_elim hz_le1 hu2
    obtain ⟨p, hp, hplen⟩ := hdiam (Fin.init u1) hv1 (Fin.init u2) hv2
    rcases hy1 with h1b | h1t <;> rcases hy2 with h2b | h2t
    · have hu1' : u1 = Fin.snoc (Fin.init u1) ((Fin.init u1) (Fin.last d) / 3) := by
        rw [← h1b, snoc_init_last]
      have hu2' : u2 = Fin.snoc (Fin.init u2) ((Fin.init u2) (Fin.last d) / 3) := by
        rw [← h2b, snoc_init_last]
      rw [hu1', hu2']
      exact ⟨_, hlift_walk_bot hp, by simp; omega⟩
    · have hu1' : u1 = Fin.snoc (Fin.init u1) ((Fin.init u1) (Fin.last d) / 3) := by
        rw [← h1b, snoc_init_last]
      have hu2' : u2 = Fin.snoc (Fin.init u2) (1 - (Fin.init u2) (Fin.last d) / 3) := by
        rw [← h2t, snoc_init_last]
      rw [hu1', hu2']
      let mid := Fin.snoc (Fin.init u2) ((Fin.init u2) (Fin.last d) / 3)
      have hv_edge : IsPolyWalk Q_hat mid (Fin.snoc (Fin.init u2) (1 - (Fin.init u2) (Fin.last d) / 3))
          [mid, Fin.snoc (Fin.init u2) (1 - (Fin.init u2) (Fin.last d) / 3)] :=
        ⟨by simp, rfl, rfl, List.isChain_cons_cons.mpr
          ⟨crookedPrism_edge_vertical hsimp hz_le1 hv2, List.isChain_singleton _⟩⟩
      obtain ⟨r, hr, hlr⟩ := (hlift_walk_bot hp).append hv_edge
      refine ⟨r, hr, ?_⟩
      simp only [List.length_map, List.length_cons, List.length_nil] at hlr; omega
    · have hu1' : u1 = Fin.snoc (Fin.init u1) (1 - (Fin.init u1) (Fin.last d) / 3) := by
        rw [← h1t, snoc_init_last]
      have hu2' : u2 = Fin.snoc (Fin.init u2) ((Fin.init u2) (Fin.last d) / 3) := by
        rw [← h2b, snoc_init_last]
      rw [hu1', hu2']
      let mid := Fin.snoc (Fin.init u1) ((Fin.init u1) (Fin.last d) / 3)
      have hv_edge : IsPolyWalk Q_hat (Fin.snoc (Fin.init u1) (1 - (Fin.init u1) (Fin.last d) / 3)) mid
          [Fin.snoc (Fin.init u1) (1 - (Fin.init u1) (Fin.last d) / 3), mid] :=
        ⟨by simp, rfl, rfl, List.isChain_cons_cons.mpr
          ⟨(crookedPrism_edge_vertical hsimp hz_le1 hv1).symm, List.isChain_singleton _⟩⟩
      obtain ⟨r, hr, hlr⟩ := hv_edge.append (hlift_walk_bot hp)
      refine ⟨r, hr, ?_⟩
      simp only [List.length_map, List.length_cons, List.length_nil] at hlr; omega
    · have hu1' : u1 = Fin.snoc (Fin.init u1) (1 - (Fin.init u1) (Fin.last d) / 3) := by
        rw [← h1t, snoc_init_last]
      have hu2' : u2 = Fin.snoc (Fin.init u2) (1 - (Fin.init u2) (Fin.last d) / 3) := by
        rw [← h2t, snoc_init_last]
      rw [hu1', hu2']
      exact ⟨_, hlift_walk_top hp, by simp; omega⟩
  have hbit_hat : sysBitSize (crookedPrismMat A a) (crookedPrismRhs b) ≤ 4 * rockBitSize A a b + 30 := by
    have hrat0 : ratBitSize (0 : ℚ) = 1 := by simp [ratBitSize, intBitSize]
    have hrat1 : ratBitSize (1 : ℚ) = 2 := by
      have : (1 : ℚ) = ((1 : ℤ) : ℚ) := rfl; rw [this, ratBitSize_intCast]; decide
    have hratn1 : ratBitSize (-1 : ℚ) = 2 := by
      have : (-1 : ℚ) = ((-1 : ℤ) : ℚ) := rfl; rw [this, ratBitSize_intCast]; decide
    have hrat_third : ratBitSize (1 / 3 : ℚ) ≤ 7 := by
      have hrb : RatPowBound (1 / 3 : ℚ) 2 :=
        ratPowBound_of_natAbs_den (by decide) (by decide) (by decide)
      exact ratBitSize_le_of_ratPowBound hrb
    have hsum_split : ∑ r : Fin (m + 3), ineqBitSize (crookedPrismMat A a r) (crookedPrismRhs b r) =
        (∑ r : Fin (m + 1), ineqBitSize (crookedPrismMat A a r.castSucc.castSucc)
          (crookedPrismRhs b r.castSucc.castSucc)) +
        ineqBitSize (crookedPrismMat A a (Fin.last (m + 1)).castSucc)
          (crookedPrismRhs b (Fin.last (m + 1)).castSucc) +
        ineqBitSize (crookedPrismMat A a (Fin.last (m + 2))) (crookedPrismRhs b (Fin.last (m + 2))) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbase : ∑ r : Fin (m + 1), ineqBitSize (crookedPrismMat A a r.castSucc.castSucc)
          (crookedPrismRhs b r.castSucc.castSucc) =
        (∑ r : Fin (m + 1), ineqBitSize (rockMatrix A a r) (rockRhs b r)) + 2 * (m + 1) := by
      calc ∑ r : Fin (m + 1), ineqBitSize (crookedPrismMat A a r.castSucc.castSucc)
            (crookedPrismRhs b r.castSucc.castSucc)
          = ∑ r : Fin (m + 1), (ineqBitSize (rockMatrix A a r) (rockRhs b r) + 2) :=
              Finset.sum_congr rfl fun r _ => by
                rw [crookedPrismMat_base, crookedPrismRhs_base]
                simp only [ineqBitSize, vecBitSize, Fin.sum_univ_castSucc, Fin.snoc_last,
                  Fin.snoc_castSucc, hrat0]; omega
        _ = (∑ r : Fin (m + 1), ineqBitSize (rockMatrix A a r) (rockRhs b r)) + 2 * (m + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]; ring
    have hbot_b : ineqBitSize (crookedPrismMat A a (Fin.last (m + 1)).castSucc)
        (crookedPrismRhs b (Fin.last (m + 1)).castSucc) ≤ 2 * d + 13 := by
      rw [crookedPrismMat_bot, crookedPrismRhs_bot]
      simp only [ineqBitSize, vecBitSize, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
        Pi.zero_apply, hrat0, hratn1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      omega
    have htop_b : ineqBitSize (crookedPrismMat A a (Fin.last (m + 2)))
        (crookedPrismRhs b (Fin.last (m + 2))) ≤ 2 * d + 14 := by
      rw [crookedPrismMat_top, crookedPrismRhs_top]
      simp only [ineqBitSize, vecBitSize, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
        Pi.zero_apply, hrat0, hrat1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      omega
    have hS_lb : 2 * d + 4 ≤ ∑ r : Fin (m + 1), ineqBitSize (rockMatrix A a r) (rockRhs b r) := by
      have h0 := two_mul_add_two_le_ineqBitSize (rockMatrix A a 0) (rockRhs b 0)
      exact le_trans h0 (Finset.single_le_sum (f := fun r => ineqBitSize (rockMatrix A a r) (rockRhs b r))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
    have hm_le := (dim_le_sysBitSize (rockMatrix A a) (rockRhs b)).1
    have hd_le := (dim_le_sysBitSize (rockMatrix A a) (rockRhs b)).2
    dsimp only [rockBitSize, sysBitSize] at hm_le hd_le ⊢
    omega
  refine ⟨hsimp_poly, hbnd_hat, hdiam_hat, hbit_hat, ?_, ?_, fun c {w_opt} hw_opt hmax => ?_⟩
  · intro u hu
    rw [← snoc_init_last u] at hu
    exact hproj _ (mem_crookedPrism_snoc_iff.mp hu).1
  · intro x hx
    exact mem_crookedPrism_snoc_iff.mpr
      ⟨mem_rockPolyhedron_snoc_iff.mpr ⟨fun i => by rw [mul_zero, add_zero]; exact hx i, le_rfl⟩,
        by simp, by simp⟩
  · intro φ_Q c_y c_hat w1
    have hw_Q : Fin.snoc w_opt 0 ∈ Q.extremePoints ℚ := by
      refine ⟨mem_rockPolyhedron_snoc_iff.mpr
          ⟨fun i => by rw [mul_zero, add_zero]; exact hw_opt.1 i, le_rfl⟩,
        fun q1 hq1 q2 hq2 ⟨s1, s2, hs1, hs2, hss, hcomb⟩ => ?_⟩
      have hz1 : 0 ≤ q1 (Fin.last d) :=
        (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last q1 ▸ hq1)).2
      have hz2 : 0 ≤ q2 (Fin.last d) :=
        (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last q2 ▸ hq2)).2
      have hzc : s1 * q1 (Fin.last d) + s2 * q2 (Fin.last d) = 0 := by
        have := congrFun hcomb (Fin.last d)
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
      have hz1_0 : q1 (Fin.last d) = 0 := by nlinarith
      have hz2_0 : q2 (Fin.last d) = 0 := by nlinarith
      have hseg : w_opt ∈ openSegment ℚ (Fin.init q1) (Fin.init q2) := ⟨s1, s2, hs1, hs2, hss, by
        ext j; have := congrFun hcomb j.castSucc; simpa [Fin.init_def] using this⟩
      have hinit_eq := hw_opt.2 (hproj q1 hq1) (hproj q2 hq2) hseg
      ext k; refine Fin.lastCases (by rw [hz1_0, Fin.snoc_last]) (fun j => ?_) k
      simpa [Fin.init_def] using congrFun hinit_eq j
    have hw1_ext : w1 ∈ Q_hat.extremePoints ℚ := by
      simpa [w1] using crookedPrism_top_extremePoint hz_le1 hw_Q
    have hcy_pos : 0 < c_y := by
      have := l1Norm_nonneg c
      dsimp only [c_y]; positivity
    have hmax_hat : ∀ u ∈ Q_hat, c_hat ⬝ᵥ u ≤ c_hat ⬝ᵥ w1 := fun u hu => by
      rw [← snoc_init_last u] at hu ⊢
      obtain ⟨huQ, _, hy_hi⟩ := mem_crookedPrism_snoc_iff.mp hu
      have hz_nn : 0 ≤ (Fin.init u) (Fin.last d) :=
        (mem_rockPolyhedron_snoc_iff.mp (snoc_init_last (Fin.init u) ▸ huQ)).2
      have hx_P : Fin.init (Fin.init u) ∈ polyhedron A b := hproj _ huQ
      have hu_dot : c_hat ⬝ᵥ Fin.snoc (Fin.init u) (u (Fin.last (d + 1))) =
          c ⬝ᵥ Fin.init (Fin.init u) + c_y * u (Fin.last (d + 1)) := by
        dsimp only [c_hat]; rw [dotProduct_snoc]
        conv_lhs => lhs; rhs; rw [← snoc_init_last (Fin.init u)]
        rw [dotProduct_snoc, zero_mul, add_zero]
      have hw_dot : c_hat ⬝ᵥ w1 = c ⬝ᵥ w_opt + c_y * 1 := by
        dsimp only [c_hat, w1]; rw [dotProduct_snoc, dotProduct_snoc, zero_mul, add_zero]
      rw [hu_dot, hw_dot]
      have hcx := hmax _ hx_P
      have hy_1 : u (Fin.last (d + 1)) ≤ 1 := by linarith
      nlinarith only [hcx, mul_le_mul_of_nonneg_left hy_1 hcy_pos.le]
    refine ⟨hw1_ext, hmax_hat, fun v hv => ?_⟩
    have hwalk_all : ∀ u ∈ Q.extremePoints ℚ,
        ∃ p : List (Fin (d + 1) → ℚ), IsZIncreasingWalk Q u top p ∧ p.length - 1 ≤ L + 1 :=
      fun u hu => by
      by_cases hzn : u (Fin.last d) = 0
      · obtain ⟨w, hw_ext, hw_zpos, hedge⟩ := rock_z0_to_zpos_edge hbnd hsimp hu hzn
        obtain ⟨pw, ⟨hpw_ne, hpw_hd, hpw_last, hpw_ch⟩, hpw_len⟩ := hwalk w hw_ext (ne_of_gt hw_zpos)
        cases pw with
        | nil => exact absurd rfl hpw_ne
        | cons x xs =>
          simp only [List.head?_cons, Option.some.injEq] at hpw_hd; subst hpw_hd
          exact ⟨u :: x :: xs, ⟨List.cons_ne_nil _ _, rfl, hpw_last,
            List.isChain_cons_cons.mpr ⟨⟨hedge, by rw [hzn]; exact hw_zpos⟩, hpw_ch⟩⟩,
            by simp only [List.length_cons] at hpw_len ⊢; omega⟩
      · obtain ⟨p, hp, hlen⟩ := hwalk u hu hzn; exact ⟨p, hp, by omega⟩
    obtain ⟨p1, ⟨hp1_ne, hp1_hd, hp1_last, hp1_ch⟩, hp1_len⟩ := hwalk_all v hv
    obtain ⟨p2, ⟨hp2_ne, hp2_hd, hp2_last, hp2_ch⟩, hp2_len⟩ := hwalk_all (Fin.snoc w_opt 0) hw_Q
    let botMap : (Fin (d + 1) → ℚ) → (Fin (d + 2) → ℚ) := fun q => Fin.snoc q (q (Fin.last d) / 3)
    let topMap : (Fin (d + 1) → ℚ) → (Fin (d + 2) → ℚ) := fun q => Fin.snoc q (1 - q (Fin.last d) / 3)
    let Rmono : (Fin (d + 2) → ℚ) → (Fin (d + 2) → ℚ) → Prop :=
      fun q1 q2 => PolyEdge Q_hat q1 q2 ∧ c_hat ⬝ᵥ q1 < c_hat ⬝ᵥ q2
    have hc_bot : (p1.map botMap).IsChain Rmono := by
      clear hp1_ne hp1_hd hp1_last hp1_len
      induction p1 with
      | nil => simp
      | cons x xs ih =>
        cases xs with
        | nil => simp
        | cons y ys =>
          rcases List.isChain_cons_cons.mp hp1_ch with ⟨⟨hedge, hlt⟩, hrest⟩
          exact List.isChain_cons_cons.mpr ⟨⟨crookedPrism_edge_bottom hz_le1 hedge,
            (crookedPrism_slope_step_lt hsimp c hedge.1 hedge.2.1 hlt).1⟩, ih hrest⟩
    have hc_top_rev : ((p2.map topMap).reverse).IsChain Rmono := by
      refine chain_reverse_of_flip (R := Rmono) ?_
      clear hp2_ne hp2_hd hp2_last hp2_len
      induction p2 with
      | nil => simp
      | cons x xs ih =>
        cases xs with
        | nil => simp
        | cons y ys =>
          rcases List.isChain_cons_cons.mp hp2_ch with ⟨⟨hedge, hlt⟩, hrest⟩
          exact List.isChain_cons_cons.mpr ⟨⟨(crookedPrism_edge_top hz_le1 hedge).symm,
            (crookedPrism_slope_step_lt hsimp c hedge.1 hedge.2.1 hlt).2⟩, ih hrest⟩
    have hv_jump : Rmono (botMap top) (topMap top) := by
      refine ⟨crookedPrism_edge_vertical hsimp hz_le1 htop_ext, ?_⟩
      have hzt := hz_le1 top htop_ext.1
      have hdot : ∀ y : ℚ, c_hat ⬝ᵥ Fin.snoc top y = c ⬝ᵥ Fin.init top + c_y * y := fun y => by
        dsimp only [c_hat]; rw [dotProduct_snoc]
        conv_lhs => lhs; rhs; rw [← snoc_init_last top]
        rw [dotProduct_snoc, zero_mul, add_zero]
      rw [hdot, hdot]
      nlinarith [mul_lt_mul_of_pos_left (by linarith : top (Fin.last d) / 3 < 1 - top (Fin.last d) / 3) hcy_pos]
    have hc_bridge : ([botMap top, topMap top] : List (Fin (d + 2) → ℚ)).IsChain Rmono :=
      List.isChain_cons_cons.mpr ⟨hv_jump, List.isChain_singleton _⟩
    obtain ⟨m1, hm1_ne, hm1_hd, hm1_last, hm1_ch, hm1_len⟩ :=
      poly_chain_append (by simpa using hp1_ne) (List.cons_ne_nil _ _)
        (by simp [List.getLast?_map, hp1_last]) rfl hc_bot hc_bridge
    have hrev_hd : ((p2.map topMap).reverse).head? = some (topMap top) := by
      rw [List.head?_reverse]; simp [List.getLast?_map, hp2_last]
    have hrev_last : ((p2.map topMap).reverse).getLast? = some w1 := by
      rw [List.getLast?_reverse]; cases p2 with
      | nil => exact absurd rfl hp2_ne
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hp2_hd; subst hp2_hd
        dsimp only [topMap, w1]; simp only [List.map_cons, List.head?_cons, Fin.snoc_last]; norm_num
    obtain ⟨m2, hm2_ne, hm2_hd, hm2_last, hm2_ch, hm2_len⟩ :=
      poly_chain_append hm1_ne (by simp [hp2_ne]) hm1_last hrev_hd hm1_ch hc_top_rev
    have hm2_hd' : m2.head? = some (botMap v) := by
      rw [hm2_hd, hm1_hd]; cases p1 with
      | nil => exact absurd rfl hp1_ne
      | cons x xs => simp only [List.head?_cons, Option.some.injEq] at hp1_hd; simp [hp1_hd]
    have hm2_last' : m2.getLast? = some w1 := by rw [hm2_last, hrev_last]
    refine ⟨m2, ⟨hm2_ne, hm2_hd', hm2_last', ?_⟩, hm2_ch, ?_⟩
    · refine List.IsChain.imp (fun {a b} h => h.1) hm2_ch
    · have hp1_ge : 1 ≤ p1.length := List.length_pos_of_ne_nil hp1_ne
      have hp2_ge : 1 ≤ p2.length := List.length_pos_of_ne_nil hp2_ne
      simp only [List.length_map, List.length_reverse, List.length_cons, List.length_nil] at hm1_len hm2_len
      omega

-- Helper: every nonempty bounded H-polyhedron attains its global LP minimum at an extreme point.
private theorem exists_min_extremePoint_of_bounded {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℚ}
    {b : Fin m → ℚ} (hbnd : IsBoundedPoly (polyhedron A b)) (hne : (polyhedron A b).Nonempty)
    (c : Fin d → ℚ) :
    ∃ v ∈ (polyhedron A b).extremePoints ℚ, ∀ q ∈ polyhedron A b, c ⬝ᵥ v ≤ c ⬝ᵥ q := by
  classical
  let Bs : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Finset (Fin m))).filter fun U =>
      ∃ hU : IsBasis A U, basicSol A b U hU ∈ polyhedron A b
  have hBs_ne : Bs.Nonempty := by
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨v0, hv0, _⟩ := exists_extremePoint_le_obj_of_bounded hbnd hx0 c
    obtain ⟨U0, hU0_sub, hU0⟩ := exists_basis_subset_activeSet_of_extremePoint hv0
    have hsol0 : basicSol A b U0 hU0 = v0 :=
      (eq_basicSol_of_forall_eq A b U0 hU0 fun i hi => (Finset.mem_filter.mp (hU0_sub hi)).2).symm
    exact ⟨U0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hU0, hsol0 ▸ hv0.1⟩⟩⟩
  let obj : Finset (Fin m) → ℚ := fun U =>
    if hU : IsBasis A U then c ⬝ᵥ basicSol A b U hU else 0
  obtain ⟨U_min, hU_mem, hU_min⟩ := Finset.exists_min_image Bs obj hBs_ne
  obtain ⟨hU, hsol_mem⟩ := (Finset.mem_filter.mp hU_mem).2
  refine ⟨basicSol A b U_min hU, basicSol_mem_extremePoints hU hsol_mem, fun q hq => ?_⟩
  obtain ⟨vq, hvq_ext, hvq_le⟩ := exists_extremePoint_le_obj_of_bounded hbnd hq c
  obtain ⟨Uq, hUq_sub, hUq⟩ := exists_basis_subset_activeSet_of_extremePoint hvq_ext
  have hsol_q : basicSol A b Uq hUq = vq :=
    (eq_basicSol_of_forall_eq A b Uq hUq fun i hi => (Finset.mem_filter.mp (hUq_sub hi)).2).symm
  have hUq_mem : Uq ∈ Bs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hUq, hsol_q ▸ hvq_ext.1⟩⟩
  have hmin := hU_min Uq hUq_mem
  have hobj_eq : ∀ (W : Finset (Fin m)) (hW : IsBasis A W),
      obj W = c ⬝ᵥ basicSol A b W hW := fun W hW => by
    dsimp only [obj]; split_ifs; rfl
  rw [hobj_eq U_min hU, hobj_eq Uq hUq, hsol_q] at hmin
  exact le_trans hmin hvq_le

/-- **Theorem 6.2 (Monotone Simplex Theorem for Strong Rational Linear Programs):**
For every strong LP input `(A, b, c)` (`IsStrongInput A b c`), combining `theorem5_8` and
`theorem6_1` produces a polynomial-bit-size simple polytope `Q_hat = crookedPrism A_fin a_fin b_fin`
in dimension `d + 2` with `m + 4` constraints and diameter `≤ 2 * (m + 1 - d) + 1` whose
projection onto `Fin d → ℚ` equals `Peps`, together with a lifted objective `c_hat` such
that:
1. the global `c_hat`-maximum `(w*, 0, 1)` of `Q_hat` recovers an optimal basis and optimal
   solution of the original LP `(A, b, c)`, and
2. every base-layer vertex `(v, v_z / 3)` (including `(u, 0, 0)` for every extreme point `u`
   of `Peps`) reaches `(w*, 0, 1)` by a strictly `c_hat`-increasing edge walk of length at
   most `2 * (m + 1 - (d + 1)) + 3`. -/
theorem theorem6_2 {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ)
    (hstrong : IsStrongInput A b c) :
    ∃ (A_fin : Matrix (Fin (m + 1)) (Fin d) ℚ) (a_fin b_fin : Fin (m + 1) → ℚ)
      (c_hat : Fin (d + 2) → ℚ) (w_opt : Fin d → ℚ) (ϵ : ℚ)
      (A_int : Matrix (Fin m) (Fin d) ℤ) (b_int : Fin m → ℤ),
      let Q := rockPolyhedron A_fin a_fin b_fin
      let Q_hat := crookedPrism A_fin a_fin b_fin
      let Peps := polyhedron (intMatrixToRat A_int) (bEps (intVecToRat b_int) ϵ)
      let φ := sysBitSize A b
      let ψc := vecBitSize c
      polyhedron (intMatrixToRat A_int) (intVecToRat b_int) = polyhedron A b ∧
      polyhedron A_fin b_fin = Peps ∧
      IsSimplePolytope Q_hat ∧ IsBoundedPoly Q_hat ∧
      PolyDiamLe Q_hat (2 * (m + 1 - d) + 1) ∧
      (∀ u ∈ Q_hat, Fin.init (Fin.init u) ∈ Peps) ∧
      (∀ x ∈ Peps, Fin.snoc (Fin.snoc x 0) 0 ∈ Q_hat) ∧
      Fin.snoc (Fin.snoc w_opt 0) 1 ∈ Q_hat.extremePoints ℚ ∧
      (∀ u ∈ Q_hat, c_hat ⬝ᵥ u ≤ c_hat ⬝ᵥ Fin.snoc (Fin.snoc w_opt 0) 1) ∧
      (∃ (W : Finset (Fin m)) (hW : IsBasis A W),
        basicSol A b W hW ∈ polyhedron A b ∧
        ∀ x ∈ polyhedron A b, c ⬝ᵥ basicSol A b W hW ≤ c ⬝ᵥ x) ∧
      (∀ v ∈ Q.extremePoints ℚ,
        ∃ p : List (Fin (d + 2) → ℚ),
          IsPolyWalk Q_hat (Fin.snoc v (v (Fin.last d) / 3)) (Fin.snoc (Fin.snoc w_opt 0) 1) p ∧
          p.IsChain (fun p1 p2 => PolyEdge Q_hat p1 p2 ∧ c_hat ⬝ᵥ p1 < c_hat ⬝ᵥ p2) ∧
          p.length - 1 ≤ 2 * (m + 1 - (d + 1)) + 3) ∧
      sysBitSize (crookedPrismMat A_fin a_fin) (crookedPrismRhs b_fin) + vecBitSize c_hat ≤
        10 ^ 27 * (φ + ψc + 1) ^ 20 := by
  classical
  have hd : 1 ≤ d := hstrong.1
  let φ := sysBitSize A b
  let ψc := vecBitSize c
  obtain ⟨A_fin, a_fin, b_fin, o, c_fin, ϵ, A_int, b_int, hP_eq, hpoly_fin, hsimp_poly, hbnd_q,
    hsimp_q, hdiam, ha_pos, hz_le1, hball_q, htop_q, hwalk_q, _, hy_in_Q, _, hc_fin_init_ne,
    _, hopt_q, hbit_58⟩ := theorem5_8 A b c hstrong
  let Q := rockPolyhedron A_fin a_fin b_fin
  let Peps := polyhedron (intMatrixToRat A_int) (bEps (intVecToRat b_int) ϵ)
  have hproj_Q : ∀ v ∈ Q, Fin.init v ∈ polyhedron A_fin b_fin := fun v hv =>
    init_mem_polyhedron_of_mem_rockPolyhedron (fun i => (ha_pos i).le) hv
  obtain ⟨r_q, hr_q, hball_sub⟩ := hball_q
  obtain ⟨hsimp_hat, hbnd_hat, hdiam_hat, hbit_hat, hproj_hat, hin_hat, h61_obj⟩ :=
    theorem6_1 hd A_fin a_fin b_fin hbnd_q hsimp_q ⟨Fin.snoc o (1 / 2), r_q, hr_q, hball_sub⟩
      hz_le1 hproj_Q hdiam htop_q hwalk_q
  obtain ⟨v_opt, hv_opt_ext, hv_opt_all⟩ :=
    exists_min_extremePoint_of_bounded hbnd_q ⟨_, htop_q.1⟩ c_fin
  obtain ⟨hv_z0, hv_init_ext, W, hW, hW_mem, hW_opt⟩ := hopt_q v_opt hv_opt_ext hv_opt_all
  let c_neg := -Fin.init c_fin
  have hw_opt_ext : Fin.init v_opt ∈ (polyhedron A_fin b_fin).extremePoints ℚ := by
    rwa [hpoly_fin]
  have hw_opt_max : ∀ x ∈ polyhedron A_fin b_fin, c_neg ⬝ᵥ x ≤ c_neg ⬝ᵥ Fin.init v_opt := fun x hx => by
    have hx_peps : x ∈ Peps := by dsimp only [Peps]; rw [← hpoly_fin]; exact hx
    have hle := hv_opt_all (Fin.snoc x 0) (hy_in_Q x hx_peps)
    have h1 : c_fin ⬝ᵥ v_opt = Fin.init c_fin ⬝ᵥ Fin.init v_opt := by
      conv_lhs => rw [← snoc_init_last v_opt, ← snoc_init_last c_fin]
      rw [hv_z0, dotProduct_snoc, mul_zero, add_zero]
    have h2 : c_fin ⬝ᵥ Fin.snoc x 0 = Fin.init c_fin ⬝ᵥ x := by
      conv_lhs => rw [← snoc_init_last c_fin]
      rw [dotProduct_snoc, mul_zero, add_zero]
    dsimp only [c_neg]; rw [neg_dotProduct, neg_dotProduct]; linarith
  obtain ⟨hw1_ext, hmax_hat, hwalk_hat⟩ := h61_obj c_neg hw_opt_ext hw_opt_max
  let φ_Q := rockBitSize A_fin a_fin b_fin
  let c_y := 6 * l1Norm c_neg * (2 : ℚ) ^ (8 * φ_Q) + 1
  let c_hat : Fin (d + 2) → ℚ := Fin.snoc (Fin.snoc c_neg 0) c_y
  have hbit_total : sysBitSize (crookedPrismMat A_fin a_fin) (crookedPrismRhs b_fin) +
      vecBitSize c_hat ≤ 10 ^ 27 * (φ + ψc + 1) ^ 20 := by
    have hc_neg_bit : vecBitSize c_neg ≤ vecBitSize c_fin := by
      have hneg_r : ∀ r : ℚ, ratBitSize (-r) = ratBitSize r := fun r => by
        simp only [ratBitSize, intBitSize, show (-r).num = -r.num from rfl,
          show (-r).den = r.den from rfl, Int.natAbs_neg]
      dsimp only [vecBitSize, c_neg]
      have hs1 : ∑ j : Fin d, ratBitSize ((-Fin.init c_fin) j) =
          ∑ j : Fin d, ratBitSize (c_fin j.castSucc) :=
        Finset.sum_congr rfl fun j _ => hneg_r (Fin.init c_fin j)
      have hs2 : ∑ k : Fin (d + 1), ratBitSize (c_fin k) =
          (∑ j : Fin d, ratBitSize (c_fin j.castSucc)) + ratBitSize (c_fin (Fin.last d)) := by
        rw [Fin.sum_univ_castSucc]
      omega
    have hl1_rb : RatPowBound (l1Norm c_neg) (vecBitSize c_fin) :=
      ratPowBound_mono hc_neg_bit (ratPowBound_l1Norm_vecBit c_neg)
    have h6_rb : RatPowBound (6 : ℚ) 3 := ratPowBound_natCast (by decide)
    have hpow_rb : RatPowBound ((2 : ℚ) ^ (8 * φ_Q)) (8 * φ_Q) := ratPowBound_two_pow _
    have hcy_rb : RatPowBound c_y (vecBitSize c_fin + 8 * φ_Q + 4) := by
      have h1 := ratPowBound_mul (ratPowBound_mul h6_rb hl1_rb) hpow_rb
      have h2 := ratPowBound_add h1 (ratPowBound_one 0)
      exact ratPowBound_mono (by omega) h2
    have hcy_bit : ratBitSize c_y ≤ 2 * vecBitSize c_fin + 16 * φ_Q + 11 :=
      le_trans (ratBitSize_le_of_ratPowBound hcy_rb) (by omega)
    have hrat0 : ratBitSize (0 : ℚ) = 1 := by simp [ratBitSize, intBitSize]
    have hchat_bit : vecBitSize c_hat ≤ 3 * vecBitSize c_fin + 16 * φ_Q + 15 := by
      have hc_hat_eq : vecBitSize c_hat = vecBitSize c_neg + 3 + ratBitSize c_y := by
        dsimp only [vecBitSize, c_hat]
        rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.sum_univ_castSucc]
        have hsum_d : ∑ j : Fin d,
            ratBitSize (Fin.snoc (α := fun _ => ℚ) (Fin.snoc (α := fun _ => ℚ) c_neg 0) c_y
              j.castSucc.castSucc) = ∑ j : Fin d, ratBitSize (c_neg j) :=
          Finset.sum_congr rfl fun j _ => by simp only [snoc_vec_castSucc]
        have hmid : Fin.snoc (α := fun _ => ℚ) (Fin.snoc (α := fun _ => ℚ) c_neg 0) c_y
            (Fin.last d).castSucc = 0 := by rw [snoc_vec_castSucc, snoc_vec_last]
        have hc_neg_eq : vecBitSize c_neg = d + ∑ j : Fin d, ratBitSize (c_neg j) := rfl
        calc d + 2 + ((∑ j : Fin d, ratBitSize (Fin.snoc (α := fun _ => ℚ)
                (Fin.snoc (α := fun _ => ℚ) c_neg 0) c_y j.castSucc.castSucc)) +
                ratBitSize (Fin.snoc (α := fun _ => ℚ) (Fin.snoc (α := fun _ => ℚ) c_neg 0) c_y
                  (Fin.last d).castSucc) + ratBitSize c_y)
            = (d + ∑ j : Fin d, ratBitSize (c_neg j)) + 3 + ratBitSize c_y := by
                rw [hsum_d, hmid, hrat0]; ring
          _ = vecBitSize c_neg + 3 + ratBitSize c_y := by rw [← hc_neg_eq]
      omega
    have h1X : 1 ≤ (φ + ψc + 1) ^ 20 := Nat.one_le_pow 20 _ (by omega)
    generalize hX20 : (φ + ψc + 1) ^ 20 = X20 at hbit_58 h1X ⊢
    have hnum : 20 * 10 ^ 25 + 45 ≤ 10 ^ 27 := by norm_num
    nlinarith only [hbit_hat, hchat_bit, hbit_58, h1X, hnum]
  refine ⟨A_fin, a_fin, b_fin, c_hat, Fin.init v_opt, ϵ, A_int, b_int, hP_eq, hpoly_fin,
    hsimp_hat, hbnd_hat, hdiam_hat, ?_, ?_, hw1_ext, hmax_hat, ⟨W, hW, hW_mem, hW_opt⟩,
    hwalk_hat, hbit_total⟩
  · intro u hu; exact hpoly_fin ▸ hproj_hat u hu
  · intro x hx; exact hin_hat x (hpoly_fin.symm ▸ hx)

end PNP.KaibelKukharenko24MonotoneSimplexTheorem
