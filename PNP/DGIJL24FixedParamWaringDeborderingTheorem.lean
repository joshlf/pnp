/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DGIJL24GADLinearIndepAndSplitCore
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.IntegralDomain
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-!
# Fixed-Parameter Waring Debordering, Sharp Witnesses, and Small Border-Rank Normal Forms

This module completes the elementary fixed-parameter Waring debordering theorem of
Dutta, Gesmundo, Ikenmeyer, Jindal, and Lysikov (STACS 2024, LIPIcs Vol. 289, Art. 30,
`doi:10.4230/LIPIcs.STACS.2024.30`; extended preprint `arXiv:2401.07631v1`), together with
the sharp examples (`x^(d-1) y` and the wild cubic `f_3`) and the complete border-rank `2`
and `3` normal-form classifications:

1. **Section 1 (Monomial Waring Bounds):** Inline cyclotomic Oldenburger bound
   `WR(y_1^a y_2^b) ≤ max(a, b) + 1` over algebraically closed fields of characteristic `0`,
   plus an elementary Vandermonde bound `WR_w(y_1^a y_2^b) ≤ a + b + 1` over every field of
   characteristic `0` (including `ℚ`).
2. **Section 2 (Main Debordering Theorems):** `Definition 11` (`maxR(n, d)` and `M(r)`),
   `Proposition 12` (degree monotonicity of `maxR(n, d)` for `1 ≤ n`), `Theorem 13`
   (`WR(f) ≤ M(r) · d` for `1 ≤ d`, with explicit `d = 0` and `d = r_k - 1` boundary proofs),
   `Theorem 14` (`WR(f) ≤ C(2r - 2, r - 1) · d`), `Theorem 1` (`WR(f) ≤ 4^r · d` and
   `overline{VWaring}_{O(log d)} ⊆ VWaring`), and the arbitrary-characteristic-zero weighted
   bound `WR_w(f) ≤ C(2r - 2, r - 1) · (d + 1)` instantiated on `ℚ`.
3. **Section 3 (Sharp Witnesses & Wild Cubic):** Exact separation `WR_(x^(d-1) y) ≤ 2` vs.
   `WR(x^(d-1) y) ≥ d` for `d ≥ 2`, plus the 5-variable wild form `f_d` (`WR_(f_d) ≤ 6`,
   `WR_(f_3) ≤ 5` via the corrected `(2 x_0 + x_1)^3` term, and an explicit refutation of
   the misprinted `(2 x_0 + x_3)^3` expression).
4. **Section 4 (Border-Rank `2` & `3` Normal Forms):** Complete `Theorem 32` structural and
   corrected `ε^(dM)` perturbation classification (with explicit refutation of the misprinted
   `ε^M` scaling for `d ≥ 2, M ≥ 1`), and complete `Theorem 33` classification (`ℓ_1^d + ℓ_2^d + ℓ_3^d`,
   `ℓ_1^d + ℓ_2^(d-1) ℓ_3`, or `ℓ_1^(d-1) ℓ_2 + ℓ_1^(d-2) ℓ_3^2`) including the exact
   second-partial-derivative dimension jump at `d = 3` (`dim(T_2 · (α x_0^3 + x_0 x_1 x_2)) = 3 < 4`
   versus `4` for `d ≥ 4`) and the algebraic impossibility proof covering all `d ≥ 3`.
-/

namespace PNP.DGIJL24FixedParamWaringDeborderingTheorem

open PNP.DGIJL24LocalBorderWaringCore
open PNP.DGIJL24GADLinearIndepAndSplitCore
open PNP.EGOWSimplePolyRankCeilingCore
open PNP.Depth3HomogeneousCircuitAndPDCore

/-! ## Section 1: Monomial Waring Bounds (Cyclotomic Oldenburger & Char-0 Vandermonde) -/

/-- Existence of a primitive `m`-th root of unity (`1 ≤ m`) in every algebraically closed field of
characteristic `0`, proved from separability and splitting of `X^m - 1` together with cyclicity of
finite subgroups of `Kˣ`. -/
theorem exists_isPrimitiveRoot_of_isAlgClosed {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {m : Nat} (hm : 1 ≤ m) :
    ∃ ζ : K, IsPrimitiveRoot ζ m := by
  classical
  have : NeZero m := ⟨by omega⟩
  let P : Polynomial K := Polynomial.X ^ m - 1
  have h1 : (Polynomial.C (1 : K)) = (1 : Polynomial K) := map_one _
  have hdeg : P.natDegree = m := by simpa [P, h1] using Polynomial.natDegree_X_pow_sub_C (n := m) (r := (1 : K))
  have hsep : P.Separable := by
    simpa [P, h1] using Polynomial.separable_X_pow_sub_C (n := m) (a := (1 : K))
      (Nat.cast_ne_zero.mpr (by omega)) one_ne_zero
  let S : Finset K := P.roots.toFinset
  have hS_card : S.card = m := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      (IsAlgClosed.card_roots_eq_natDegree (p := P)).trans hdeg]
  have hP_ne : P ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hroot_pow : ∀ x ∈ S, x ^ m = 1 := fun x hx => by
    have hev := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hx)
    simpa [P, sub_eq_zero] using hev
  have hroot_ne : ∀ x ∈ S, x ≠ 0 := fun x hx h0 => by
    have hp := hroot_pow x hx
    rw [h0, zero_pow (by omega)] at hp
    exact zero_ne_one hp
  let toRoot : S → rootsOfUnity m K := fun x =>
    ⟨Units.mk0 x.1 (hroot_ne x.1 x.2), by
      rw [mem_rootsOfUnity]; apply Units.ext; simpa using hroot_pow x.1 x.2⟩
  have htoRoot_inj : Function.Injective toRoot := fun a b hab =>
    Subtype.ext (by simpa [toRoot] using congrArg (fun u : rootsOfUnity m K => ((u : Kˣ) : K)) hab)
  have hcard_eq : Nat.card (rootsOfUnity m K) = m :=
    le_antisymm (card_rootsOfUnity (R := K) (k := m))
      (by simpa [Nat.card_eq_fintype_card, hS_card] using Nat.card_le_card_of_injective toRoot htoRoot_inj)
  let incl : rootsOfUnity m K →* K := (Units.coeHom K).comp (rootsOfUnity m K).subtype
  have hincl_inj : Function.Injective incl := fun _ _ h => Subtype.ext (Units.ext h)
  obtain ⟨g, hg⟩ := (isCyclic_of_injective_ringHom incl hincl_inj).exists_generator
  exact ⟨incl g, by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_injective incl hincl_inj g]
    exact (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcard_eq⟩

/-- Cyclotomic orthogonality: if `ζ` is a primitive `m`-th root of unity (`1 ≤ m`) and `¬ m ∣ s`,
then `∑ k ∈ Finset.range m, (ζ ^ s) ^ k = 0`. -/
theorem cyclotomic_geom_sum_eq_zero {K : Type} [Field K] {m s : Nat} {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (hndvd : ¬ m ∣ s) :
    ∑ k ∈ Finset.range m, (ζ ^ s) ^ k = 0 := by
  have hne1 : ζ ^ s ≠ 1 := fun h => hndvd ((hζ.pow_eq_one_iff_dvd s).mp h)
  have hmul : (∑ k ∈ Finset.range m, (ζ ^ s) ^ k) * (ζ ^ s - 1) = (ζ ^ s) ^ m - 1 :=
    geom_sum_mul (ζ ^ s) m
  have hpow1 : (ζ ^ s) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hpow1, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)

/-- **Inline Cyclotomic Oldenburger Bound (`b ≤ a`):** Over any `[Field K] [CharZero K]` possessing a
primitive `(a + 1)`-th root of unity `ζ`, for any two linear forms `linForm u, linForm v` and
`b ≤ a`, the product `(linForm u)^a * (linForm v)^b` has weighted Waring rank at most `a + 1` via
the explicit cyclotomic identity `∑_{k=0}^a ζ^k (ζ^k u + v)^(a + b) = (a + 1) C(a + b, a) u^a v^b`. -/
theorem oldenburger_binary_monomial_weighted_of_le {K : Type} [Field K] [CharZero K]
    {n a b : Nat} (hba : b ≤ a) {ζ : K} (hζ : IsPrimitiveRoot ζ (a + 1))
    (u v : Fin n → K) :
    HasWeightedWaringRankLe n (a + b) ((linForm u) ^ a * (linForm v) ^ b) (a + 1) := by
  let scale : K := (((a + 1 : ℕ) : K) * ((Nat.choose (a + b) a : ℕ) : K))⁻¹
  let c : Fin (a + 1) → K := fun k => scale * ζ ^ (k : ℕ)
  let L : Fin (a + 1) → Fin n → K := fun k j => ζ ^ (k : ℕ) * u j + v j
  have hL : ∀ k : Fin (a + 1), linForm (L k) = MvPolynomial.C (ζ ^ (k : ℕ)) * linForm u + linForm v := fun k => by
    unfold linForm L; simp only [map_add, map_mul, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_id : ∑ k : Fin (a + 1), MvPolynomial.C (ζ ^ (k : ℕ)) * (linForm (L k)) ^ (a + b) =
      MvPolynomial.C (((a + 1 : ℕ) : K) * ((Nat.choose (a + b) a : ℕ) : K)) *
        ((linForm u) ^ a * (linForm v) ^ b) := by
    have hstep : ∀ k : Fin (a + 1),
        MvPolynomial.C (ζ ^ (k : ℕ)) * (linForm (L k)) ^ (a + b) =
        ∑ j ∈ Finset.range (a + b + 1),
          MvPolynomial.C ((ζ ^ (j + 1)) ^ (k : ℕ)) *
            (MvPolynomial.C ((Nat.choose (a + b) j : ℕ) : K) *
              ((linForm u) ^ j * (linForm v) ^ (a + b - j))) := fun k => by
      rw [hL k, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← map_pow,
        show (((Nat.choose (a + b) j : ℕ) : MvPolynomial (Fin n) K)) =
          MvPolynomial.C ((Nat.choose (a + b) j : ℕ) : K) by rw [map_natCast]]
      have hζpow : ζ ^ (k : ℕ) * (ζ ^ (k : ℕ)) ^ j = (ζ ^ (j + 1)) ^ (k : ℕ) := by
        rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
      calc MvPolynomial.C (ζ ^ (k : ℕ)) *
            (MvPolynomial.C ((ζ ^ (k : ℕ)) ^ j) * linForm u ^ j * linForm v ^ (a + b - j) *
              MvPolynomial.C ((Nat.choose (a + b) j : ℕ) : K))
          = (MvPolynomial.C (ζ ^ (k : ℕ)) * MvPolynomial.C ((ζ ^ (k : ℕ)) ^ j)) *
            (MvPolynomial.C ((Nat.choose (a + b) j : ℕ) : K) * (linForm u ^ j * linForm v ^ (a + b - j))) := by ring
        _ = _ := by rw [← map_mul, hζpow]
    simp_rw [hstep]; rw [Finset.sum_comm, Finset.sum_eq_single a]
    · rw [Nat.add_sub_cancel_left, ← Finset.sum_mul, ← map_sum,
        show ∑ k : Fin (a + 1), (ζ ^ (a + 1)) ^ (k : ℕ) = ((a + 1 : ℕ) : K) by simp [hζ.pow_eq_one],
        ← mul_assoc, ← map_mul]
    · intro j hj hja
      have hjlt : j < a + b + 1 := Finset.mem_range.mp hj
      have hndvd : ¬ (a + 1) ∣ (j + 1) := by
        rintro ⟨t, ht⟩
        have ht1 : t = 1 := by nlinarith
        subst ht1; omega
      rw [← Finset.sum_mul, ← map_sum, Fin.sum_univ_eq_sum_range (fun k => (ζ ^ (j + 1)) ^ k),
        cyclotomic_geom_sum_eq_zero hζ hndvd, map_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  refine ⟨c, L, ?_⟩
  have hne : (((a + 1 : ℕ) : K) * ((Nat.choose (a + b) a : ℕ) : K)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a))
      (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))))
  have hscaled := congrArg (fun p => MvPolynomial.C scale * p) hsum_id
  rw [Finset.mul_sum, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hscaled
  rw [← hscaled]; exact Finset.sum_congr rfl fun k _ => by simp only [c, map_mul, mul_assoc]

/-- **Inline Cyclotomic Oldenburger Bound (Symmetric Form):** Given a primitive `(max a b + 1)`-th
root of unity `ζ`, `(linForm u)^a * (linForm v)^b` has weighted Waring rank at most `max a b + 1`. -/
theorem oldenburger_binary_monomial_weighted {K : Type} [Field K] [CharZero K]
    {n a b : Nat} {ζ : K} (hζ : IsPrimitiveRoot ζ (max a b + 1)) (u v : Fin n → K) :
    HasWeightedWaringRankLe n (a + b) ((linForm u) ^ a * (linForm v) ^ b) (max a b + 1) := by
  by_cases hba : b ≤ a
  · have hmax : max a b = a := max_eq_left hba
    rw [hmax] at hζ ⊢
    exact oldenburger_binary_monomial_weighted_of_le hba hζ u v
  · have hab : a ≤ b := le_of_not_ge hba
    have hmax : max a b = b := max_eq_right hab
    rw [hmax] at hζ ⊢
    have h := oldenburger_binary_monomial_weighted_of_le hab hζ v u
    rw [add_comm b a, mul_comm ((linForm v) ^ b)] at h
    exact h

/-- **Unweighted Oldenburger Product Bound over Algebraically Closed Fields:** Over `[Field K]
[CharZero K] [IsAlgClosed K]`, for `1 ≤ a + b`, `(linForm u)^a * (linForm v)^b` has unweighted
Waring rank at most `max a b + 1`. -/
theorem oldenburger_linForm_prod_waring {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n a b : Nat} (hd : 1 ≤ a + b) (u v : Fin n → K) :
    HasWaringRankLe n (a + b) ((linForm u) ^ a * (linForm v) ^ b) (max a b + 1) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed (K := K) (m := max a b + 1) (by omega)
  exact (hasWeightedWaringRankLe_iff_hasWaringRankLe_of_isAlgClosed hd).mp
    (oldenburger_binary_monomial_weighted hζ u v)

/-- **Arbitrary Characteristic-`0` Vandermonde Binary Monomial Bound:** Over **every** field `K` of
characteristic `0` (in particular `ℚ`, with no roots of unity or algebraic closure), for all
`a, b : Nat` and linear forms `u, v`, `(linForm u)^a * (linForm v)^b` has weighted Waring rank
at most `a + b + 1`. -/
theorem vandermonde_binary_monomial_weighted {K : Type} [Field K] [CharZero K]
    {n a b : Nat} (u v : Fin n → K) :
    HasWeightedWaringRankLe n (a + b) ((linForm u) ^ a * (linForm v) ^ b) (a + b + 1) := by
  let m : Nat := a + b + 1
  let nodes : Fin m → K := fun k => ((k : ℕ) : K)
  let V : Matrix (Fin m) (Fin m) K := Matrix.vandermonde nodes
  have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact fun i j hij => Fin.ext (Nat.cast_injective (R := K) hij))
  let W : Matrix (Fin m) (Fin m) K := V⁻¹
  have hWV : W * V = 1 := Matrix.nonsing_inv_mul V hV_unit
  let idxA : Fin m := ⟨a, by omega⟩
  let chA : K := ((Nat.choose (a + b) a : ℕ) : K)
  have hchA_ne : chA ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
  let c : Fin m → K := fun k => chA⁻¹ * W idxA k
  let L : Fin m → Fin n → K := fun k j => nodes k * u j + v j
  have hL : ∀ k : Fin m, linForm (L k) = MvPolynomial.C (nodes k) * linForm u + linForm v := fun k => by
    unfold linForm L; simp only [map_add, map_mul, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨c, L, ?_⟩
  have hsum : ∑ k : Fin m, MvPolynomial.C (W idxA k) * (linForm (L k)) ^ (a + b) =
      MvPolynomial.C chA * ((linForm u) ^ a * (linForm v) ^ b) := by
    have hexp : ∀ k : Fin m,
        MvPolynomial.C (W idxA k) * (linForm (L k)) ^ (a + b) =
        ∑ j : Fin m, MvPolynomial.C (W idxA k * V k j) *
          (MvPolynomial.C ((Nat.choose (a + b) (j : ℕ) : ℕ) : K) *
            ((linForm u) ^ (j : ℕ) * (linForm v) ^ (a + b - (j : ℕ)))) := fun k => by
      rw [hL k, add_pow, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← map_pow,
        show (((Nat.choose (a + b) (j : ℕ) : ℕ) : MvPolynomial (Fin n) K)) =
          MvPolynomial.C ((Nat.choose (a + b) (j : ℕ) : ℕ) : K) by rw [map_natCast],
        show V k j = nodes k ^ (j : ℕ) from Matrix.vandermonde_apply nodes k j, map_mul]; ring
    simp_rw [hexp]; rw [Finset.sum_comm, Finset.sum_eq_single idxA]
    · rw [← Finset.sum_mul, ← map_sum]
      have h1 : (∑ k : Fin m, W idxA k * V k idxA) = 1 := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hWV idxA) idxA
      rw [h1, map_one, one_mul]; simp [idxA, chA]
    · intro j _ hja
      rw [← Finset.sum_mul, ← map_sum]
      have h0 : (∑ k : Fin m, W idxA k * V k j) = 0 := by
        simpa [Matrix.mul_apply, Matrix.one_apply, hja.symm] using congrFun (congrFun hWV idxA) j
      rw [h0, map_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ idxA) hnot
  have hscaled := congrArg (fun p => MvPolynomial.C chA⁻¹ * p) hsum
  rw [Finset.mul_sum, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hchA_ne, map_one, one_mul] at hscaled
  rw [← hscaled]; exact Finset.sum_congr rfl fun k _ => by simp only [c, map_mul, mul_assoc]

/-! ## Section 2: `Definition 11`, `Proposition 12`, `Theorems 13, 14, 1`, & `ℚ`-Weighted Bound -/

/-- Exact weighted Waring rank of a homogeneous degree-`d` polynomial over `[Field K] [CharZero K]`,
defined as the least `r` such that `HasWeightedWaringRankLe n d f r` (always finite by
`hasWeightedWaringRankLe_choose`). For `1 ≤ d` over `[IsAlgClosed K]`, this coincides with
unweighted Waring rank. -/
noncomputable def weightedWaringRank {K : Type} [Field K] [CharZero K] {n d : Nat}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) : Nat := by
  classical
  exact Nat.find (⟨Nat.choose (n + d - 1) d, hasWeightedWaringRankLe_choose hf⟩ :
    ∃ r, HasWeightedWaringRankLe n d f r)

/-- `weightedWaringRank hf` witnesses a weighted Waring decomposition of `f`. -/
theorem weightedWaringRank_spec {K : Type} [Field K] [CharZero K] {n d : Nat}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    HasWeightedWaringRankLe n d f (weightedWaringRank hf) := by
  classical
  unfold weightedWaringRank
  exact Nat.find_spec (⟨Nat.choose (n + d - 1) d, hasWeightedWaringRankLe_choose hf⟩ :
    ∃ r, HasWeightedWaringRankLe n d f r)

/-- Minimality of `weightedWaringRank`: any `r`-term weighted Waring decomposition gives
`weightedWaringRank hf ≤ r`. -/
theorem weightedWaringRank_le {K : Type} [Field K] [CharZero K] {n d r : Nat}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (h : HasWeightedWaringRankLe n d f r) :
    weightedWaringRank hf ≤ r := by
  classical
  unfold weightedWaringRank
  exact Nat.find_min' _ h

/-- Every homogeneous polynomial in `n` variables of degree `d` satisfies
`weightedWaringRank hf ≤ Nat.choose (n + d - 1) d`. -/
theorem weightedWaringRank_le_choose {K : Type} [Field K] [CharZero K] {n d : Nat}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    weightedWaringRank hf ≤ Nat.choose (n + d - 1) d :=
  weightedWaringRank_le hf (hasWeightedWaringRankLe_choose hf)

/-- **DGIJL Definition 11 (`maxR(n, d)`):** Maximum weighted Waring rank over all homogeneous
degree-`d` polynomials in `n` variables over `K`, defined as the least uniform upper bound `B`
such that every `f ∈ K[x_1, ..., x_n]_d` satisfies `HasWeightedWaringRankLe n d f B`. For `1 ≤ d`
and `[IsAlgClosed K]`, this equals the maximum unweighted Waring rank. -/
noncomputable def maxWaringRank (K : Type) [Field K] [CharZero K] (n d : Nat) : Nat := by
  classical
  exact Nat.find (⟨Nat.choose (n + d - 1) d, fun _ hf => hasWeightedWaringRankLe_choose hf⟩ :
    ∃ B : Nat, ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d → HasWeightedWaringRankLe n d f B)

/-- Every homogeneous degree-`d` polynomial in `n` variables has weighted Waring rank at most
`maxWaringRank K n d`. -/
theorem hasWeightedWaringRankLe_maxWaringRank {K : Type} [Field K] [CharZero K] {n d : Nat}
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    HasWeightedWaringRankLe n d f (maxWaringRank K n d) := by
  classical
  unfold maxWaringRank
  exact Nat.find_spec (⟨Nat.choose (n + d - 1) d, fun _ hf => hasWeightedWaringRankLe_choose hf⟩ :
    ∃ B : Nat, ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d → HasWeightedWaringRankLe n d f B)
    f hf

/-- Universal property of `maxWaringRank K n d`: `maxWaringRank K n d ≤ B` iff every homogeneous
degree-`d` polynomial in `n` variables has weighted Waring rank `≤ B`. -/
theorem maxWaringRank_le_iff {K : Type} [Field K] [CharZero K] {n d B : Nat} :
    maxWaringRank K n d ≤ B ↔
      ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d → HasWeightedWaringRankLe n d f B := by
  classical
  constructor
  · intro hle f hf
    exact hasWeightedWaringRankLe_mono (hasWeightedWaringRankLe_maxWaringRank hf) hle
  · intro hall
    unfold maxWaringRank
    exact Nat.find_min' _ hall

/-- Trivial dimension upper bound: `maxWaringRank K n d ≤ Nat.choose (n + d - 1) d`. -/
theorem maxWaringRank_le_choose (K : Type) [Field K] [CharZero K] (n d : Nat) :
    maxWaringRank K n d ≤ Nat.choose (n + d - 1) d :=
  maxWaringRank_le_iff.mpr (fun _ hf => hasWeightedWaringRankLe_choose hf)

/-- Exact attainment: there exists a homogeneous degree-`d` polynomial `f` in `n` variables with
`weightedWaringRank hf = maxWaringRank K n d`. -/
theorem exists_attaining_maxWaringRank (K : Type) [Field K] [CharZero K] (n d : Nat) :
    ∃ (f : MvPolynomial (Fin n) K) (hf : f.IsHomogeneous d),
      weightedWaringRank hf = maxWaringRank K n d := by
  classical
  cases hm : maxWaringRank K n d with
  | zero =>
      refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
      exact Nat.eq_zero_of_le_zero (weightedWaringRank_le _ ⟨Fin.elim0, Fin.elim0, by simp⟩)
  | succ m' =>
      have hnot : ¬ ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d →
          HasWeightedWaringRankLe n d f m' := by
        intro hall
        have hle : maxWaringRank K n d ≤ m' := maxWaringRank_le_iff.mpr hall
        omega
      push Not at hnot
      rcases hnot with ⟨f, hf, hnotm'⟩
      refine ⟨f, hf, le_antisymm ?_ ?_⟩
      · rw [← hm]
        exact weightedWaringRank_le hf (hasWeightedWaringRankLe_maxWaringRank hf)
      · by_contra hlt
        have hle : weightedWaringRank hf ≤ m' := by omega
        exact hnotm' (hasWeightedWaringRankLe_mono (weightedWaringRank_spec hf) hle)

/-- Exact base value `maxWaringRank K n 0 = 1` for every `n : Nat`. -/
theorem maxWaringRank_zero_deg (K : Type) [Field K] [CharZero K] (n : Nat) :
    maxWaringRank K n 0 = 1 := by
  apply le_antisymm
  · rw [maxWaringRank_le_iff]
    intro f hf
    have hC : f = MvPolynomial.C (f.coeff 0) := by
      have htd : f.totalDegree = 0 := by
        by_cases h0 : f = 0
        · rw [h0, MvPolynomial.totalDegree_zero]
        · exact hf.totalDegree h0
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at htd
      exact htd
    refine ⟨fun _ => f.coeff 0, fun _ _ => 0, ?_⟩
    rw [hC]
    simp
  · by_contra hlt
    have h0 : maxWaringRank K n 0 = 0 := by omega
    have h1 := hasWeightedWaringRankLe_maxWaringRank (K := K) (n := n) (d := 0)
      (f := (1 : MvPolynomial (Fin n) K)) (MvPolynomial.isHomogeneous_one (Fin n) K)
    rw [h0] at h1
    rcases h1 with ⟨_, _, heq⟩
    simp at heq

/-- Formal `X 0`-antiderivative on `MvPolynomial (Fin n) K` (`1 ≤ n`), sending each monomial `μ`
to `(f.coeff μ / (μ 0 + 1)) · X_0 · x^μ`. -/
noncomputable def formalIntX0 {K : Type} [Field K] {n : Nat} (hn : 1 ≤ n)
    (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  let i₀ : Fin n := ⟨0, hn⟩
  ∑ μ ∈ f.support,
    MvPolynomial.monomial (μ + Finsupp.single i₀ 1) (f.coeff μ / (((μ i₀ + 1 : ℕ) : K)))

/-- `formalIntX0` raises homogeneity degree from `d` to `d + 1`. -/
theorem formalIntX0_isHomogeneous {K : Type} [Field K] {n d : Nat} (hn : 1 ≤ n)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) :
    (formalIntX0 hn f).IsHomogeneous (d + 1) := by
  classical
  unfold formalIntX0
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
  apply MvPolynomial.isHomogeneous_monomial
  have hw := hf (MvPolynomial.mem_support_iff.mp hμ)
  have hdeg_μ : μ.degree = d := by
    have hsum : Finsupp.weight (1 : Fin n → Nat) μ = μ.degree := by
      change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) μ = ∑ i ∈ μ.support, μ i
      rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
    exact hsum.symm.trans hw
  let i₀ : Fin n := ⟨0, hn⟩
  have hadd : (μ + Finsupp.single i₀ 1 : Fin n →₀ Nat).degree = μ.degree + 1 := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply]
    have h1 : (∑ i ∈ (μ + Finsupp.single i₀ 1 : Fin n →₀ Nat).support,
        (μ + Finsupp.single i₀ 1 : Fin n →₀ Nat) i) =
        ∑ i : Fin n, (μ i + Finsupp.single i₀ 1 i) := by
      calc (∑ i ∈ (μ + Finsupp.single i₀ 1 : Fin n →₀ Nat).support,
              (μ + Finsupp.single i₀ 1 : Fin n →₀ Nat) i)
          = ∑ i : Fin n, (μ + Finsupp.single i₀ 1 : Fin n →₀ Nat) i :=
              Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
        _ = ∑ i : Fin n, (μ i + Finsupp.single i₀ 1 i) :=
              Finset.sum_congr rfl fun i _ => Finsupp.add_apply _ _ i
    have h2 : (∑ i ∈ μ.support, μ i) = ∑ i : Fin n, μ i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
    rw [h1, Finset.sum_add_distrib, h2]
    simp
  dsimp only [i₀] at hadd
  omega

/-- Differentiating `formalIntX0 hn f` with respect to `X 0` recovers `f` identically over
`[CharZero K]`. -/
theorem pderiv_formalIntX0 {K : Type} [Field K] [CharZero K] {n : Nat} (hn : 1 ≤ n)
    (f : MvPolynomial (Fin n) K) :
    MvPolynomial.pderiv (⟨0, hn⟩ : Fin n) (formalIntX0 hn f) = f := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  ext ν
  unfold formalIntX0
  rw [map_sum, MvPolynomial.coeff_sum]
  by_cases hν : ν ∈ f.support
  · rw [Finset.sum_eq_single ν]
    · rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
      have hne : (((ν i₀ + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      change f.coeff ν / (((ν i₀ + 1 : ℕ) : K)) * ((ν i₀ : K) + 1) = f.coeff ν
      have hcast : ((ν i₀ : K) + 1) = (((ν i₀ + 1 : ℕ) : K)) := by push_cast; rfl
      rw [hcast, div_mul_cancel₀ _ hne]
    · intro μ _ hμν
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
      have hne : μ + Finsupp.single (⟨0, hn⟩ : Fin n) 1 ≠ ν + Finsupp.single (⟨0, hn⟩ : Fin n) 1 :=
        fun h => hμν (add_right_cancel h)
      simp only [hne, ↓reduceIte, zero_mul]
    · intro hnot; exact absurd hν hnot
  · rw [MvPolynomial.notMem_support_iff.mp hν]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_monomial]
    have hne : μ + Finsupp.single (⟨0, hn⟩ : Fin n) 1 ≠ ν + Finsupp.single (⟨0, hn⟩ : Fin n) 1 :=
      fun h => hν ((add_right_cancel h) ▸ hμ)
    simp only [hne, ↓reduceIte, zero_mul]

/-- **DGIJL Proposition 12 (`dgijl_prop12_maxR_mono_degree`):** For `1 ≤ n` and `d₁ ≤ d₂`,
`maxWaringRank K n d₁ ≤ maxWaringRank K n d₂` (the `1 ≤ n` guard is necessary since at `n = 0`,
`maxR(0, 0) = 1 > 0 = maxR(0, 1)`). -/
theorem dgijl_prop12_maxR_mono_degree {K : Type} [Field K] [CharZero K]
    {n d₁ d₂ : Nat} (hn : 1 ≤ n) (hle : d₁ ≤ d₂) :
    maxWaringRank K n d₁ ≤ maxWaringRank K n d₂ := by
  have hstep : ∀ d : Nat, maxWaringRank K n d ≤ maxWaringRank K n (d + 1) := by
    intro d
    rw [maxWaringRank_le_iff]
    intro f hf
    let g : MvPolynomial (Fin n) K := formalIntX0 hn f
    have hg : g.IsHomogeneous (d + 1) := formalIntX0_isHomogeneous hn hf
    obtain ⟨c, L, hg_eq⟩ := hasWeightedWaringRankLe_maxWaringRank hg
    refine ⟨fun k => c k * (((d + 1 : ℕ) : K) * L k ⟨0, hn⟩), L, ?_⟩
    have hd := congrArg (MvPolynomial.pderiv (⟨0, hn⟩ : Fin n)) hg_eq
    rw [pderiv_formalIntX0 hn f, map_sum] at hd
    rw [hd]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
      pderiv_linForm_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact le_refl _
  | succ k' ih => exact le_trans ih (hstep (d₁ + k'))

/-- **DGIJL Definition 11 (`M(r)`):** Partition-maxrank function
`M(r) = max_{r_1 + ... + r_m = r, r_k ≥ 1} ∑_{k=1}^m maxR(r_k, r_k - 1)`,
defined recursively via dynamic programming over the first part `p ∈ {1, ..., r}`. -/
noncomputable def partitionMaxRank (K : Type) [Field K] [CharZero K] : Nat → Nat
  | 0 => 0
  | r + 1 =>
      (Finset.Icc 1 (r + 1)).attach.sup fun ⟨p, hp⟩ =>
        have : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        maxWaringRank K p (p - 1) + partitionMaxRank K (r + 1 - p)

/-- `partitionMaxRank K 0 = 0`. -/
@[simp] theorem partitionMaxRank_zero (K : Type) [Field K] [CharZero K] :
    partitionMaxRank K 0 = 0 := by
  rw [partitionMaxRank]

/-- Unfolding formula for `partitionMaxRank K (r + 1)`. -/
theorem partitionMaxRank_succ (K : Type) [Field K] [CharZero K] (r : Nat) :
    partitionMaxRank K (r + 1) =
      (Finset.Icc 1 (r + 1)).sup fun p =>
        maxWaringRank K p (p - 1) + partitionMaxRank K (r + 1 - p) := by
  rw [partitionMaxRank]
  exact Finset.sup_attach (Finset.Icc 1 (r + 1))
    (fun p => maxWaringRank K p (p - 1) + partitionMaxRank K (r + 1 - p))

/-- Single-part lower bound: `maxWaringRank K r (r - 1) ≤ partitionMaxRank K r` for `1 ≤ r`. -/
theorem maxWaringRank_le_partitionMaxRank (K : Type) [Field K] [CharZero K]
    {r : Nat} (hr : 1 ≤ r) :
    maxWaringRank K r (r - 1) ≤ partitionMaxRank K r := by
  cases r with
  | zero => omega
  | succ r' =>
      rw [partitionMaxRank_succ]
      have hmem : r' + 1 ∈ Finset.Icc 1 (r' + 1) := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
      have hle := Finset.le_sup (f := fun p => maxWaringRank K p (p - 1) + partitionMaxRank K (r' + 1 - p)) hmem
      simpa using hle

/-- `partitionMaxRank K r` is monotone in `r`. -/
theorem partitionMaxRank_mono (K : Type) [Field K] [CharZero K] :
    ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → partitionMaxRank K r₁ ≤ partitionMaxRank K r₂ := by
  intro r₁ r₂ hle
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact le_refl _
  | succ k' ih =>
      refine le_trans ih ?_
      rw [← Nat.add_assoc, partitionMaxRank_succ]
      have h1 : 1 ∈ Finset.Icc 1 (r₁ + k' + 1) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
      have hsup := Finset.le_sup
        (f := fun p => maxWaringRank K p (p - 1) + partitionMaxRank K (r₁ + k' + 1 - p)) h1
      have hsub : r₁ + k' + 1 - 1 = r₁ + k' := Nat.add_sub_cancel _ 1
      rw [hsub] at hsup
      omega

/-- Every positive integer composition `∑_{k : Fin m} parts k = r` satisfies
`∑ k, maxWaringRank K (parts k) (parts k - 1) ≤ partitionMaxRank K r`. -/
theorem sum_maxWaringRank_le_partitionMaxRank {K : Type} [Field K] [CharZero K] :
    ∀ {m r : Nat} (parts : Fin m → Nat),
      (∀ k, 1 ≤ parts k) → (∑ k : Fin m, parts k) = r →
      (∑ k : Fin m, maxWaringRank K (parts k) (parts k - 1)) ≤ partitionMaxRank K r := by
  intro m
  induction m with
  | zero =>
      intro r parts _ hsum
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum ⊢
      exact Nat.zero_le _
  | succ m' ih =>
      intro r parts hpos hsum
      rw [Fin.sum_univ_succ] at hsum ⊢
      have hp0 : 1 ≤ parts 0 := hpos 0
      have hr_pos : 1 ≤ r := by omega
      cases r with
      | zero => omega
      | succ r' =>
          have hrem : ∑ j : Fin m', parts j.succ = r' + 1 - parts 0 := by omega
          have hih := ih (fun j => parts j.succ) (fun j => hpos j.succ) hrem
          have hmem : parts 0 ∈ Finset.Icc 1 (r' + 1) := Finset.mem_Icc.mpr ⟨hp0, by omega⟩
          have hsup := Finset.le_sup
            (f := fun p => maxWaringRank K p (p - 1) + partitionMaxRank K (r' + 1 - p)) hmem
          rw [← partitionMaxRank_succ] at hsup
          omega

/-- Exact attainment of `partitionMaxRank K r`: there exists a positive integer composition
`∑ k, parts k = r` whose sum of `maxWaringRank K (parts k) (parts k - 1)` equals `partitionMaxRank K r`. -/
theorem partitionMaxRank_attained (K : Type) [Field K] [CharZero K] :
    ∀ r : Nat, ∃ (m : Nat) (parts : Fin m → Nat),
      (∀ k, 1 ≤ parts k) ∧ (∑ k : Fin m, parts k) = r ∧
      (∑ k : Fin m, maxWaringRank K (parts k) (parts k - 1)) = partitionMaxRank K r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      cases r with
      | zero => exact ⟨0, Fin.elim0, fun k => Fin.elim0 k, by simp, by simp⟩
      | succ r' =>
          have hne : (Finset.Icc 1 (r' + 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
          let f : Nat → Nat := fun p => maxWaringRank K p (p - 1) + partitionMaxRank K (r' + 1 - p)
          obtain ⟨p, hp_mem, hp_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (r' + 1)) hne f
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp_mem).1
          have hple : p ≤ r' + 1 := (Finset.mem_Icc.mp hp_mem).2
          have hlt : r' + 1 - p < r' + 1 := by omega
          obtain ⟨m', parts', hpos', hsum', hval'⟩ := ih (r' + 1 - p) hlt
          refine ⟨m' + 1, Fin.cons p parts', ?_, ?_, ?_⟩
          · intro k; refine Fin.cases hp1 hpos' k
          · rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ, hsum']; omega
          · rw [Fin.sum_univ_succ, partitionMaxRank_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, hval']
            exact hp_eq.symm

/-- **Superadditivity of Central Binomial Coefficients:** For all `1 ≤ p` and `1 ≤ q`,
`C(2p - 2, p - 1) + C(2q - 2, q - 1) ≤ C(2(p + q) - 2, p + q - 1)`. -/
theorem central_binom_superadditive {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Nat.choose (2 * p - 2) (p - 1) + Nat.choose (2 * q - 2) (q - 1) ≤
      Nat.choose (2 * (p + q) - 2) (p + q - 1) := by
  have hhalf : ∀ a b : Nat, 2 * Nat.choose (2 * a) a ≤ Nat.choose (2 * (a + b + 1)) (a + b + 1) := by
    intro a b
    have hv := Nat.add_choose_eq (2 * a) (2 * b + 2) (a + b + 1)
    have h2 : 2 * (a + b + 1) = 2 * a + (2 * b + 2) := by omega
    rw [h2, hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hmem : a ∈ Finset.range (a + b + 1 + 1) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun i : Nat => Nat.choose (2 * a) i * Nat.choose (2 * b + 2) (a + b + 1 - i))
      (fun _ _ => Nat.zero_le _) hmem
    have hsub : a + b + 1 - a = b + 1 := by omega
    rw [hsub] at hsingle
    have hge2 : 2 ≤ Nat.choose (2 * b + 2) (b + 1) := by
      have h1 : Nat.choose (2 * b + 2) (b + 1) =
          Nat.choose (2 * b + 1) b + Nat.choose (2 * b + 1) (b + 1) := by
        rw [show 2 * b + 2 = (2 * b + 1) + 1 by omega, Nat.choose_succ_succ]
      have hp1 : 1 ≤ Nat.choose (2 * b + 1) b := Nat.choose_pos (by omega)
      have hp2 : 1 ≤ Nat.choose (2 * b + 1) (b + 1) := Nat.choose_pos (by omega)
      omega
    have hmul : 2 * Nat.choose (2 * a) a ≤ Nat.choose (2 * a) a * Nat.choose (2 * b + 2) (b + 1) := by
      rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hge2
    exact le_trans hmul hsingle
  set a := p - 1
  set b := q - 1
  have hpa : 2 * p - 2 = 2 * a := by omega
  have hqb : 2 * q - 2 = 2 * b := by omega
  have hpq1 : 2 * (p + q) - 2 = 2 * (a + b + 1) := by omega
  have hpq2 : p + q - 1 = a + b + 1 := by omega
  rw [hpa, hqb, hpq1, hpq2]
  have h1 := hhalf a b
  have h2 := hhalf b a
  rw [add_comm b a] at h2
  omega

/-- Central binomial upper bound on `partitionMaxRank`: for every `1 ≤ r`,
`partitionMaxRank K r ≤ Nat.choose (2 * r - 2) (r - 1)`. -/
theorem partitionMaxRank_le_central_binom (K : Type) [Field K] [CharZero K] :
    ∀ {r : Nat}, 1 ≤ r → partitionMaxRank K r ≤ Nat.choose (2 * r - 2) (r - 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      intro hr
      cases r with
      | zero => omega
      | succ r' =>
          rw [partitionMaxRank_succ]
          refine Finset.sup_le fun p hp => ?_
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
          have hple : p ≤ r' + 1 := (Finset.mem_Icc.mp hp).2
          have hmax_p : maxWaringRank K p (p - 1) ≤ Nat.choose (2 * p - 2) (p - 1) := by
            have h := maxWaringRank_le_choose K p (p - 1)
            have heq : p + (p - 1) - 1 = 2 * p - 2 := by omega
            rwa [heq] at h
          by_cases hpeq : p = r' + 1
          · subst hpeq
            simp only [Nat.sub_self, partitionMaxRank_zero, add_zero]
            exact hmax_p
          · have hrem_pos : 1 ≤ r' + 1 - p := by omega
            have hrem_lt : r' + 1 - p < r' + 1 := by omega
            have hih := ih (r' + 1 - p) hrem_lt hrem_pos
            have hsup := central_binom_superadditive hp1 hrem_pos
            have hsum : p + (r' + 1 - p) = r' + 1 := by omega
            rw [hsum] at hsup
            omega

/-- Elementary exponential ceiling: `Nat.choose (2 * r - 2) (r - 1) ≤ 4 ^ (r - 1) ≤ 4 ^ r`
for every `1 ≤ r`. -/
theorem central_binom_le_four_pow {r : Nat} (hr : 1 ≤ r) :
    Nat.choose (2 * r - 2) (r - 1) ≤ 4 ^ (r - 1) ∧ 4 ^ (r - 1) ≤ 4 ^ r := by
  set k := r - 1
  have hk2 : 2 * r - 2 = 2 * k := by omega
  rw [hk2]
  constructor
  · have hmem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => Nat.choose (2 * k) j)
      (fun _ _ => Nat.zero_le _) hmem
    rw [Nat.sum_range_choose] at hle
    have hpow : 2 ^ (2 * k) = 4 ^ k := by
      rw [pow_mul]; norm_num
    rwa [hpow] at hle
  · exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **DGIJL Theorem 13 (`dgijl_thm13_waring_le_M_mul_d`):**
Over any algebraically closed field `K` of characteristic `0`, for every homogeneous polynomial
`f ∈ K[x_1, ..., x_n]_d` of degree `1 ≤ d` with weighted border Waring rank `≤ r` (`1 ≤ r`),
`f` has unweighted Waring rank at most `M(r) · d`.
Explicitly enforces both boundary guards: `1 ≤ d` (refuted at `d = 0`), non-strict `maxR(r, d) ≤
maxR(r, r - 1)` when `d < r - 1`, exact argument order `maxR(r_k, r_k - 1)`, and the separate
`d = r_k - 1` branch when `d ≥ r - 1`. -/
theorem dgijl_thm13_waring_le_M_mul_d {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n d r : Nat} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (hbr : HasWeightedBorderRankLe K n d f r) :
    HasWaringRankLe n d f (partitionMaxRank K r * d) := by
  classical
  by_cases hlow : d < r - 1
  · -- Low-degree case `1 ≤ d < r - 1`: `essVars f ≤ r`, so `WR(f) ≤ maxR(r, d) ≤ maxR(r, r - 1) ≤ M(r) ≤ M(r) · d`.
    have hess : essVars f ≤ r := dgijl_lemma4_essVars_le_borderRank hbr
    obtain ⟨A, f', hf'_hom, hf'_eq⟩ := exists_linSubst_of_essVars_le hf hess
    have hwr_f' : HasWeightedWaringRankLe r d f' (maxWaringRank K r d) :=
      hasWeightedWaringRankLe_maxWaringRank hf'_hom
    have hwr_f : HasWeightedWaringRankLe n d f (maxWaringRank K r d) := by
      rw [← hf'_eq]
      exact hasWeightedWaringRankLe_linSubst A hwr_f'
    have hmono1 : maxWaringRank K r d ≤ maxWaringRank K r (r - 1) :=
      dgijl_prop12_maxR_mono_degree hr (by omega)
    have hmono2 : maxWaringRank K r (r - 1) ≤ partitionMaxRank K r :=
      maxWaringRank_le_partitionMaxRank K hr
    have hmono3 : partitionMaxRank K r ≤ partitionMaxRank K r * d :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact (hasWeightedWaringRankLe_iff_hasWaringRankLe_of_isAlgClosed hd).mp
      (hasWeightedWaringRankLe_mono hwr_f (le_trans (le_trans hmono1 hmono2) hmono3))
  · -- High-degree case `r - 1 ≤ d`: apply Lemma 10 GAD splitting!
    have hge : r - 1 ≤ d := not_lt.mp hlow
    rcases hbr with ⟨D⟩
    obtain ⟨G, hsum_le, _, hloc⟩ := dgijl_lemma10_gad_split_of_le hr hge hf D
    -- Bound each GAD summand `(linForm (G.ℓ k))^(d - (G.r k - 1)) * G.g k` by `maxR(G.r k, G.r k - 1) * d`.
    have hterm : ∀ k : Fin G.m,
        HasWaringRankLe n d
          ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k)
          (maxWaringRank K (G.r k) (G.r k - 1) * d) := by
      intro k
      have hrk_pos : 1 ≤ G.r k := G.hr_pos k
      have hrk_le : G.r k - 1 ≤ d := G.hr_le k
      obtain ⟨Dk, _⟩ := hloc k
      have hess_term : essVars ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k) ≤ G.r k :=
        dgijl_lemma4_essVars_le_borderRank ⟨Dk⟩
      have hess_g : essVars (G.g k) ≤ G.r k := by
        by_cases ha0 : d - (G.r k - 1) = 0
        · rw [ha0, pow_zero, one_mul] at hess_term; exact hess_term
        · exact le_trans (essVars_le_essVars_pow_mul (G.hℓ_ne k) (by omega) (G.g k)) hess_term
      -- Express `G.g k` in `G.r k` variables and take its weighted Waring decomposition of
      -- size `maxR(G.r k, G.r k - 1)`.
      obtain ⟨Ak, g', hg'_hom, hg'_eq⟩ := exists_linSubst_of_essVars_le (G.hg_hom k) hess_g
      have hwr_g : HasWeightedWaringRankLe n (G.r k - 1) (G.g k) (maxWaringRank K (G.r k) (G.r k - 1)) := by
        rw [← hg'_eq]
        exact hasWeightedWaringRankLe_linSubst Ak (hasWeightedWaringRankLe_maxWaringRank hg'_hom)
      rcases hwr_g with ⟨cg, Lg, hgk_eq⟩
      rw [hgk_eq, Finset.mul_sum]
      -- Each individual term `C (cg i) * (linForm (G.ℓ k))^(d - (G.r k - 1)) * (linForm (Lg i))^(G.r k - 1)`
      -- has unweighted Waring rank at most `d`.
      have hper : ∀ i : Fin (maxWaringRank K (G.r k) (G.r k - 1)),
          HasWaringRankLe n d
            ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) *
              (MvPolynomial.C (cg i) * (linForm (Lg i)) ^ (G.r k - 1))) d := by
        intro i
        have hrearr : (linForm (G.ℓ k)) ^ (d - (G.r k - 1)) *
              (MvPolynomial.C (cg i) * (linForm (Lg i)) ^ (G.r k - 1)) =
            MvPolynomial.C (cg i) *
              ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * (linForm (Lg i)) ^ (G.r k - 1)) := by
          ring
        rw [hrearr]
        by_cases hrk1 : G.r k = 1
        · -- `G.r k = 1`: term is `C (cg i) * (linForm (G.ℓ k))^d`, rank `1 ≤ d`!
          have hsub0 : G.r k - 1 = 0 := by omega
          rw [hsub0, Nat.sub_zero, pow_zero, mul_one]
          have hw1 : HasWeightedWaringRankLe n d (MvPolynomial.C (cg i) * (linForm (G.ℓ k)) ^ d) 1 :=
            ⟨fun _ => cg i, fun _ => G.ℓ k, by simp⟩
          exact (hasWeightedWaringRankLe_iff_hasWaringRankLe_of_isAlgClosed hd).mp
            (hasWeightedWaringRankLe_mono hw1 hd)
        · by_cases hbdry : d = G.r k - 1
          · -- Boundary case `d = G.r k - 1` (`G.r k ≥ 2`): `(linForm (G.ℓ k))^0 = 1`, leaving a single
            -- `d`-th power of rank `1 ≤ d`!
            have hsub0 : d - (G.r k - 1) = 0 := by omega
            rw [hsub0, pow_zero, one_mul, ← hbdry]
            have hw1 : HasWeightedWaringRankLe n d (MvPolynomial.C (cg i) * (linForm (Lg i)) ^ d) 1 :=
              ⟨fun _ => cg i, fun _ => Lg i, by simp⟩
            exact (hasWeightedWaringRankLe_iff_hasWaringRankLe_of_isAlgClosed hd).mp
              (hasWeightedWaringRankLe_mono hw1 hd)
          · -- Interior case `2 ≤ G.r k` and `G.r k ≤ d`: apply cyclotomic Oldenburger (`max a b + 1 ≤ d`)!
            let a := d - (G.r k - 1)
            let b := G.r k - 1
            have hab : a + b = d := by omega
            have hmax_le : max a b + 1 ≤ d := by omega
            obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed (K := K) (m := max a b + 1) (by omega)
            have hold : HasWeightedWaringRankLe n (a + b) ((linForm (G.ℓ k)) ^ a * (linForm (Lg i)) ^ b)
                (max a b + 1) :=
              oldenburger_binary_monomial_weighted hζ (G.ℓ k) (Lg i)
            rw [hab] at hold
            have hscaled := hasWeightedWaringRankLe_C_mul (cg i) hold
            exact (hasWeightedWaringRankLe_iff_hasWaringRankLe_of_isAlgClosed hd).mp
              (hasWeightedWaringRankLe_mono hscaled hmax_le)
      have hsum_wr := hasWaringRankLe_sum Finset.univ
        (fun i : Fin (maxWaringRank K (G.r k) (G.r k - 1)) =>
          (linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * (MvPolynomial.C (cg i) * (linForm (Lg i)) ^ (G.r k - 1)))
        (fun _ => d) (fun i _ => hper i)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum_wr
    have htotal := hasWaringRankLe_sum Finset.univ
      (fun k : Fin G.m => (linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k)
      (fun k => maxWaringRank K (G.r k) (G.r k - 1) * d) (fun k _ => hterm k)
    rw [← G.heq, ← Finset.sum_mul] at htotal
    have hpart_le : (∑ k : Fin G.m, maxWaringRank K (G.r k) (G.r k - 1)) ≤ partitionMaxRank K r := by
      have h1 := sum_maxWaringRank_le_partitionMaxRank (K := K) G.r G.hr_pos rfl
      exact le_trans h1 (partitionMaxRank_mono K hsum_le)
    exact hasWaringRankLe_mono hd htotal (Nat.mul_le_mul_right d hpart_le)

/-- **Degree-`0` Boundary Refutation:** At `d = 0`, the constant polynomial `1 ∈ K[x_0]_0` has
weighted border rank `1` (`HasWeightedBorderRankLe K 1 0 1 1`), yet neither weighted nor unweighted
Waring rank `0` (`WR(1) = 1 > 0 = B · 0` for every multiplier `B`), proving that the `1 ≤ d` guard
in `Theorem 13`, `Theorem 14`, and `Theorem 1` is strictly necessary. -/
theorem degree_zero_refutes_linear_in_d_bound (K : Type) [Field K] (B : Nat) :
    HasWeightedBorderRankLe K 1 0 (1 : MvPolynomial (Fin 1) K) 1 ∧
    ¬ HasWeightedWaringRankLe 1 0 (1 : MvPolynomial (Fin 1) K) (B * 0) ∧
    ¬ HasWaringRankLe 1 0 (1 : MvPolynomial (Fin 1) K) (B * 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨fun _ => 1, fun _ _ => 1, fun _ => ⟨0, by simp⟩, ?_⟩⟩
    intro μ
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, pow_zero, mul_one,
      map_one]
    by_cases hμ : μ = 0
    · subst hμ
      exact ⟨by simpa using isRegularLaurent_one (K := K), by simp⟩
    · exact ⟨by simpa [MvPolynomial.coeff_one, Ne.symm hμ] using isRegularLaurent_zero (K := K),
        by simp [MvPolynomial.coeff_one, Ne.symm hμ]⟩
  · rintro ⟨c, L, heq⟩
    simp at heq
  · rintro ⟨L, heq⟩
    simp at heq

/-- **Boundary Degree `d = r - 1` Oldenburger Overshoot Witness:** For every `r ≥ 2` and `d = r - 1`,
substituting `a = d - (r - 1) = 0` and `b = r - 1` into `max(a, b) + 1` gives `r > d`, confirming
that the `d = r_k - 1` boundary in `Theorem 13` requires the separate direct `ℓ_k^0 g_k = g_k` branch
(giving rank `1 ≤ d` per Waring summand of `g_k`) rather than invoking the Oldenburger binary
monomial bound. -/
theorem boundary_degree_eq_rank_sub_one_oldenburger_overshoot {r : Nat} (hr : 2 ≤ r) :
    let d := r - 1
    max (d - (r - 1)) (r - 1) + 1 = r ∧ d < max (d - (r - 1)) (r - 1) + 1 := by
  dsimp only
  omega

/-- **DGIJL Theorem 14 (`dgijl_thm14_waring_le_central_binom_mul_d`):**
Over any algebraically closed field `K` of characteristic `0`, every homogeneous polynomial
`f ∈ K[x_1, ..., x_n]_d` (`1 ≤ d`) of weighted border Waring rank `≤ r` (`1 ≤ r`) satisfies
`WR(f) ≤ Nat.choose (2 * r - 2) (r - 1) * d`. -/
theorem dgijl_thm14_waring_le_central_binom_mul_d {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n d r : Nat} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (hbr : HasWeightedBorderRankLe K n d f r) :
    HasWaringRankLe n d f (Nat.choose (2 * r - 2) (r - 1) * d) :=
  hasWaringRankLe_mono hd (dgijl_thm13_waring_le_M_mul_d hd hr hf hbr)
    (Nat.mul_le_mul_right d (partitionMaxRank_le_central_binom K hr))

/-- **DGIJL Theorem 1 (`dgijl_thm1_fixed_param_debordering`):**
Over any algebraically closed field `K` of characteristic `0`, every homogeneous polynomial
`f ∈ K[x_1, ..., x_n]_d` (`1 ≤ d`) of weighted border Waring rank `≤ r` (`1 ≤ r`) satisfies
`WR(f) ≤ 4 ^ r * d` (and in fact `WR(f) ≤ 4 ^ (r - 1) * d`). -/
theorem dgijl_thm1_fixed_param_debordering {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n d r : Nat} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (hbr : HasWeightedBorderRankLe K n d f r) :
    HasWaringRankLe n d f (4 ^ (r - 1) * d) ∧ HasWaringRankLe n d f (4 ^ r * d) := by
  have h14 := dgijl_thm14_waring_le_central_binom_mul_d hd hr hf hbr
  have hc := central_binom_le_four_pow hr
  exact ⟨hasWaringRankLe_mono hd h14 (Nat.mul_le_mul_right d hc.1),
    hasWaringRankLe_mono hd h14 (Nat.mul_le_mul_right d (le_trans hc.1 hc.2))⟩

/-- **Complexity-Class Debordering Corollary (`overline{VWaring}_{O(log d)} ⊆ VWaring`):**
If a degree-`d` homogeneous polynomial (`1 ≤ d`) has weighted border Waring rank `r` (`1 ≤ r`)
bounded logarithmically by `r ≤ c * Nat.log 2 d + c₀`, then its exact Waring rank is polynomially
bounded by `4 ^ c₀ * d ^ (2 * c + 1)`. -/
theorem overline_vwaring_log_subset_vwaring {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n d r c c₀ : Nat} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hlog : r ≤ c * Nat.log 2 d + c₀)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (hbr : HasWeightedBorderRankLe K n d f r) :
    HasWaringRankLe n d f (4 ^ c₀ * d ^ (2 * c + 1)) := by
  have h1 := (dgijl_thm1_fixed_param_debordering hd hr hf hbr).2
  have h4le : 4 ^ r * d ≤ 4 ^ c₀ * d ^ (2 * c + 1) := by
    have hpow_log : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
    have h4log : 4 ^ (c * Nat.log 2 d) ≤ d ^ (2 * c) := by
      calc 4 ^ (c * Nat.log 2 d)
          = (2 ^ 2) ^ (c * Nat.log 2 d) := by norm_num
        _ = (2 ^ Nat.log 2 d) ^ (2 * c) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ d ^ (2 * c) := Nat.pow_le_pow_left hpow_log (2 * c)
    calc 4 ^ r * d
        ≤ 4 ^ (c * Nat.log 2 d + c₀) * d :=
          Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by omega) hlog)
      _ = 4 ^ c₀ * (4 ^ (c * Nat.log 2 d) * d) := by rw [pow_add]; ring
      _ ≤ 4 ^ c₀ * (d ^ (2 * c) * d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d h4log)
      _ = 4 ^ c₀ * d ^ (2 * c + 1) := by rw [pow_succ]
  exact hasWaringRankLe_mono hd h1 h4le

/-- **Arbitrary Characteristic-`0` Weighted Debordering (`dgijl_thm14_weighted_charZero`):**
Over **every** field `K` of characteristic `0` (with no algebraic closure hypothesis), for all
`d : Nat` (including `d = 0`) and `1 ≤ r`, every homogeneous degree-`d` polynomial with weighted
border Waring rank `≤ r` satisfies `WR_w(f) ≤ Nat.choose (2 * r - 2) (r - 1) * (d + 1)`. -/
theorem dgijl_thm14_weighted_charZero {K : Type} [Field K] [CharZero K]
    {n d r : Nat} (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (hbr : HasWeightedBorderRankLe K n d f r) :
    HasWeightedWaringRankLe n d f (Nat.choose (2 * r - 2) (r - 1) * (d + 1)) := by
  classical
  by_cases hlow : d < r - 1
  · have hess : essVars f ≤ r := dgijl_lemma4_essVars_le_borderRank hbr
    obtain ⟨A, f', hf'_hom, hf'_eq⟩ := exists_linSubst_of_essVars_le hf hess
    have hwr_f : HasWeightedWaringRankLe n d f (Nat.choose (r + d - 1) d) := by
      rw [← hf'_eq]
      exact hasWeightedWaringRankLe_linSubst A (hasWeightedWaringRankLe_choose hf'_hom)
    have hch : Nat.choose (r + d - 1) d ≤ Nat.choose (2 * r - 2) (r - 1) := by
      have hsymm : Nat.choose (r + d - 1) d = Nat.choose (r + d - 1) (r - 1) := by
        have heq : r + d - 1 - d = r - 1 := by omega
        rw [← heq]
        exact (Nat.choose_symm (by omega)).symm
      rw [hsymm]
      exact Nat.choose_le_choose (r - 1) (by omega)
    exact hasWeightedWaringRankLe_mono hwr_f
      (le_trans hch (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)))
  · have hge : r - 1 ≤ d := not_lt.mp hlow
    rcases hbr with ⟨D⟩
    obtain ⟨G, hsum_le, _, hloc⟩ := dgijl_lemma10_gad_split_of_le hr hge hf D
    have hterm : ∀ k : Fin G.m,
        HasWeightedWaringRankLe n d
          ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k)
          (maxWaringRank K (G.r k) (G.r k - 1) * (d + 1)) := by
      intro k
      have hrk_pos : 1 ≤ G.r k := G.hr_pos k
      have hrk_le : G.r k - 1 ≤ d := G.hr_le k
      obtain ⟨Dk, _⟩ := hloc k
      have hess_term : essVars ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k) ≤ G.r k :=
        dgijl_lemma4_essVars_le_borderRank ⟨Dk⟩
      have hess_g : essVars (G.g k) ≤ G.r k := by
        by_cases ha0 : d - (G.r k - 1) = 0
        · rw [ha0, pow_zero, one_mul] at hess_term; exact hess_term
        · exact le_trans (essVars_le_essVars_pow_mul (G.hℓ_ne k) (by omega) (G.g k)) hess_term
      obtain ⟨Ak, g', hg'_hom, hg'_eq⟩ := exists_linSubst_of_essVars_le (G.hg_hom k) hess_g
      have hwr_g : HasWeightedWaringRankLe n (G.r k - 1) (G.g k) (maxWaringRank K (G.r k) (G.r k - 1)) := by
        rw [← hg'_eq]
        exact hasWeightedWaringRankLe_linSubst Ak (hasWeightedWaringRankLe_maxWaringRank hg'_hom)
      rcases hwr_g with ⟨cg, Lg, hgk_eq⟩
      rw [hgk_eq, Finset.mul_sum]
      have hper : ∀ i : Fin (maxWaringRank K (G.r k) (G.r k - 1)),
          HasWeightedWaringRankLe n d
            ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) *
              (MvPolynomial.C (cg i) * (linForm (Lg i)) ^ (G.r k - 1))) (d + 1) := by
        intro i
        have hrearr : (linForm (G.ℓ k)) ^ (d - (G.r k - 1)) *
              (MvPolynomial.C (cg i) * (linForm (Lg i)) ^ (G.r k - 1)) =
            MvPolynomial.C (cg i) *
              ((linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * (linForm (Lg i)) ^ (G.r k - 1)) := by
          ring
        rw [hrearr]
        have hab : d - (G.r k - 1) + (G.r k - 1) = d := by omega
        have hv := vandermonde_binary_monomial_weighted (a := d - (G.r k - 1)) (b := G.r k - 1)
          (G.ℓ k) (Lg i)
        rw [hab] at hv
        exact hasWeightedWaringRankLe_C_mul (cg i) hv
      have hsum_wr := hasWeightedWaringRankLe_sum Finset.univ
        (fun i : Fin (maxWaringRank K (G.r k) (G.r k - 1)) =>
          (linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * (MvPolynomial.C (cg i) * (linForm (Lg i)) ^ (G.r k - 1)))
        (fun _ => d + 1) (fun i _ => hper i)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum_wr
    have htotal := hasWeightedWaringRankLe_sum Finset.univ
      (fun k : Fin G.m => (linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k)
      (fun k => maxWaringRank K (G.r k) (G.r k - 1) * (d + 1)) (fun k _ => hterm k)
    rw [← G.heq, ← Finset.sum_mul] at htotal
    have hpart_le : (∑ k : Fin G.m, maxWaringRank K (G.r k) (G.r k - 1)) ≤
        Nat.choose (2 * r - 2) (r - 1) :=
      le_trans (le_trans (sum_maxWaringRank_le_partitionMaxRank G.r G.hr_pos rfl)
        (partitionMaxRank_mono K hsum_le)) (partitionMaxRank_le_central_binom K hr)
    exact hasWeightedWaringRankLe_mono htotal (Nat.mul_le_mul_right (d + 1) hpart_le)

/-- Explicit rational (`ℚ`) instantiation of `dgijl_thm14_weighted_charZero`. -/
theorem dgijl_thm14_weighted_rat {n d r : Nat} (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) ℚ} (hf : f.IsHomogeneous d)
    (hbr : HasWeightedBorderRankLe ℚ n d f r) :
    HasWeightedWaringRankLe n d f (Nat.choose (2 * r - 2) (r - 1) * (d + 1)) :=
  dgijl_thm14_weighted_charZero hr hf hbr

/-! ## Section 3: Sharp Separation (`x^(d-1) y`) and the 5-Variable Wild Cubic `f_3` -/

private theorem coeff_add_apply {R : Type*} [CommSemiring R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) (μ : Fin n →₀ Nat) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

private theorem X_pow_eq_monomial {R : Type*} [CommSemiring R] {n : Nat}
    (i : Fin n) (k : Nat) :
    (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ k =
      MvPolynomial.monomial (Finsupp.single i k) (1 : R) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_single_index (by simp)]

private theorem ofPowerSeries_C_eq {K : Type} [Field K] (a : K) :
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.C a) = HahnSeries.C a := by
  ext m
  cases m with
  | ofNat k =>
      simp only [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C]
      cases k with
      | zero => simp [HahnSeries.C]
      | succ k' =>
          have hne : ((k' : ℤ) + 1) ≠ 0 := by omega
          simp [HahnSeries.C, hne]
  | negSucc k =>
      rw [isRegularLaurent_ofPowerSeries _ _ (Int.negSucc_lt_zero k)]
      simp [HahnSeries.C]

private theorem ofPowerSeries_X_mul_C_eq {K : Type} [Field K] (a : K) :
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.X * PowerSeries.C a) =
      HahnSeries.single (1 : ℤ) (1 : K) * HahnSeries.C a := by
  ext m
  rw [HahnSeries.coeff_single_mul, one_mul]
  cases m with
  | ofNat k =>
      simp only [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff]
      cases k with
      | zero => rw [PowerSeries.coeff_zero_X_mul]; simp [HahnSeries.C]
      | succ k' =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]
          cases k' with
          | zero => simp [HahnSeries.C]
          | succ k'' =>
              have hne : ((k'' : ℤ) + 1) ≠ 0 := by omega
              simp [HahnSeries.C, hne]
  | negSucc k =>
      rw [isRegularLaurent_ofPowerSeries _ _ (Int.negSucc_lt_zero k)]
      simp [HahnSeries.C]

private theorem eval_single_one_eq_coeff {R : Type*} [CommSemiring R] {n d : Nat}
    (i₀ : Fin n) {P : MvPolynomial (Fin n) R} (hP : P.IsHomogeneous d) :
    MvPolynomial.eval (Pi.single (M := fun _ => R) i₀ (1 : R)) P =
      P.coeff (Finsupp.single i₀ d) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  have hvanish : ∀ μ ∈ P.support, μ ≠ Finsupp.single i₀ d →
      MvPolynomial.eval (Pi.single (M := fun _ => R) i₀ (1 : R))
        (MvPolynomial.monomial μ (P.coeff μ)) = 0 := by
    intro μ hμ hne
    have hdeg : μ.degree = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hμ)
      have hsum : Finsupp.weight (1 : Fin n → Nat) μ = μ.degree := by
        change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) μ = ∑ i ∈ μ.support, μ i
        rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
      exact hsum.symm.trans hw
    have hex : ∃ j : Fin n, j ≠ i₀ ∧ μ j ≠ 0 := by
      by_contra hall; push Not at hall; apply hne; ext j
      by_cases hj : j = i₀
      · rw [hj]
        have hsum : μ.degree = μ i₀ := by
          rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ μ.support)
            (fun i _ hi => Finsupp.notMem_support_iff.mp hi), Finset.sum_eq_single i₀]
          · intro i _ hi; exact hall i hi
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        simp [← hsum, hdeg]
      · simp [hj, hall j hj]
    rcases hex with ⟨j, hji, hμj⟩
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
    have hprod0 : (∏ i ∈ μ.support, (Pi.single (M := fun _ => R) i₀ (1 : R) i) ^ μ i) = 0 :=
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hμj) (by simp [hji, hμj])
    rw [hprod0, mul_zero]
  by_cases hmem : Finsupp.single i₀ d ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single i₀ d)]
    · rw [MvPolynomial.eval_monomial, Finsupp.prod_single_index (by simp)]; simp
    · exact hvanish
    · intro hnot; exact absurd hmem hnot
  · rw [MvPolynomial.notMem_support_iff.mp hmem]
    exact Finset.sum_eq_zero fun μ hμ => hvanish μ hμ (fun heq => hmem (heq ▸ hμ))

private theorem hasWeightedBorderRankLe_add {K : Type} [Field K] {n d r₁ r₂ : Nat}
    {f₁ f₂ : MvPolynomial (Fin n) K}
    (h₁ : HasWeightedBorderRankLe K n d f₁ r₁)
    (h₂ : HasWeightedBorderRankLe K n d f₂ r₂) :
    HasWeightedBorderRankLe K n d (f₁ + f₂) (r₁ + r₂) := by
  rcases h₁ with ⟨D₁⟩; rcases h₂ with ⟨D₂⟩
  refine ⟨⟨Fin.addCases D₁.c D₂.c, Fin.addCases D₁.ℓ D₂.ℓ, ?_, ?_⟩⟩
  · intro k; refine Fin.addCases ?_ ?_ k
    · intro i; simpa using D₁.hnonzero i
    · intro j; simpa using D₂.hnonzero j
  · rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin r₁, MvPolynomial.C (Fin.addCases D₁.c D₂.c (Fin.castAdd r₂ i)) *
        (psLinForm (Fin.addCases D₁.ℓ D₂.ℓ (Fin.castAdd r₂ i))) ^ d) =
        ∑ i : Fin r₁, MvPolynomial.C (D₁.c i) * (psLinForm (D₁.ℓ i)) ^ d :=
      Finset.sum_congr rfl fun i _ => by simp
    have h2 : (∑ j : Fin r₂, MvPolynomial.C (Fin.addCases D₁.c D₂.c (Fin.natAdd r₁ j)) *
        (psLinForm (Fin.addCases D₁.ℓ D₂.ℓ (Fin.natAdd r₁ j))) ^ d) =
        ∑ j : Fin r₂, MvPolynomial.C (D₂.c j) * (psLinForm (D₂.ℓ j)) ^ d :=
      Finset.sum_congr rfl fun j _ => by simp
    rw [h1, h2]
    exact hasLaurentLimit_add D₁.hlimit D₂.hlimit

/-- Helper: Laurent-series embedding of `K`-polynomials via `HahnSeries.single 0`. -/
noncomputable def constToLaurentPoly {K : Type} [Field K] {n : Nat} :
    MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) (LaurentSeries K) :=
  MvPolynomial.map (HahnSeries.C : K →+* LaurentSeries K)

private theorem constToLaurentPoly_C {K : Type} [Field K] {n : Nat} (a : K) :
    constToLaurentPoly (MvPolynomial.C a : MvPolynomial (Fin n) K) =
      MvPolynomial.C (HahnSeries.C a) := by
  unfold constToLaurentPoly; rw [MvPolynomial.map_C]

/-- `constToLaurentPoly` maps `linForm u` to `psLinForm (fun j => PowerSeries.C (u j))`. -/
theorem psLinForm_const_eq {K : Type} [Field K] {n : Nat} (u : Fin n → K) :
    psLinForm (fun j => PowerSeries.C (u j)) = constToLaurentPoly (linForm u) := by
  unfold psLinForm constToLaurentPoly linForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, ofPowerSeries_C_eq]

/-- `psLinForm (fun j => PowerSeries.C (u j) + PowerSeries.X * PowerSeries.C (v j))` expands as
`constToLaurentPoly (linForm u) + C (single 1 1) * constToLaurentPoly (linForm v)`. -/
theorem psLinForm_linear_perturb {K : Type} [Field K] {n : Nat} (u v : Fin n → K) :
    psLinForm (fun j => PowerSeries.C (u j) + PowerSeries.X * PowerSeries.C (v j)) =
      constToLaurentPoly (linForm u) +
        MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : K)) * constToLaurentPoly (linForm v) := by
  unfold psLinForm constToLaurentPoly linForm
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [map_add, ofPowerSeries_C_eq, ofPowerSeries_X_mul_C_eq, map_mul, MvPolynomial.map_C,
    MvPolynomial.map_X, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, ← mul_assoc,
    ← map_mul, ← add_mul, ← map_add]

/-- Coefficient formula for `constToLaurentPoly p`: constant in `ε` at order `0`. -/
theorem coeff_constToLaurentPoly {K : Type} [Field K] {n : Nat}
    (p : MvPolynomial (Fin n) K) (μ : Fin n →₀ Nat) :
    (constToLaurentPoly p).coeff μ = HahnSeries.C (p.coeff μ) := by
  unfold constToLaurentPoly; rw [MvPolynomial.coeff_map]

/-- `constToLaurentPoly p` has Laurent limit `p`. -/
theorem hasLaurentLimit_constToLaurentPoly {K : Type} [Field K] {n : Nat}
    (p : MvPolynomial (Fin n) K) :
    HasLaurentLimit (constToLaurentPoly p) p := by
  intro μ
  rw [coeff_constToLaurentPoly]
  exact ⟨isRegularLaurent_C (p.coeff μ), by simp [HahnSeries.C]⟩

/-- For any positive integer `k ≥ 1`, `C (single k 1) * constToLaurentPoly p` has Laurent limit `0`. -/
theorem hasLaurentLimit_pos_single_const {K : Type} [Field K] {n : Nat}
    {k : ℤ} (hk : 1 ≤ k) (p : MvPolynomial (Fin n) K) :
    HasLaurentLimit (MvPolynomial.C (HahnSeries.single k (1 : K)) * constToLaurentPoly p) 0 := by
  intro μ
  rw [MvPolynomial.coeff_C_mul, coeff_constToLaurentPoly]
  have h0 : (0 : MvPolynomial (Fin n) K).coeff μ = 0 := by simp
  rw [h0]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_single_mul, one_mul]
    have hne : m - k ≠ 0 := by omega
    simp [HahnSeries.C, hne]
  · rw [HahnSeries.coeff_single_mul, one_mul, zero_sub]
    have hne : (-k : ℤ) ≠ 0 := by omega
    simp [HahnSeries.C, hne]

/-- **Difference-Quotient Laurent Limit Lemma:** Over `[Field K] [CharZero K]`, for any `1 ≤ d`
and linear forms `u, v : Fin n → K`,
`(d · ε)⁻¹ · ((u + ε v)^d - u^d)` has Laurent limit `(linForm u)^(d - 1) * linForm v`. -/
theorem hasLaurentLimit_diff_pow {K : Type} [Field K] [CharZero K] {n d : Nat} (hd : 1 ≤ d)
    (u v : Fin n → K) :
    HasLaurentLimit
      (MvPolynomial.C (HahnSeries.single (-1 : ℤ) (((d : ℕ) : K)⁻¹)) *
        ((psLinForm (fun j => PowerSeries.C (u j) + PowerSeries.X * PowerSeries.C (v j))) ^ d -
         (psLinForm (fun j => PowerSeries.C (u j))) ^ d))
      ((linForm u) ^ (d - 1) * linForm v) := by
  rw [psLinForm_linear_perturb, psLinForm_const_eq]
  set U := constToLaurentPoly (linForm u)
  set V := constToLaurentPoly (linForm v)
  set ε : MvPolynomial (Fin n) (LaurentSeries K) := MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : K))
  have hdiff : (U + ε * V) ^ d - U ^ d =
      ∑ j ∈ Finset.Icc 1 d,
        MvPolynomial.C (HahnSeries.single (j : ℤ) ((Nat.choose d j : ℕ) : K)) *
          constToLaurentPoly ((linForm u) ^ (d - j) * (linForm v) ^ j) := by
    rw [add_comm U (ε * V), add_pow]
    have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0not : (0 : Nat) ∉ Finset.Icc 1 d := by simp
    rw [hsplit, Finset.sum_insert h0not, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, add_sub_cancel_left]
    have hε_pow : ∀ t : Nat, ε ^ t = MvPolynomial.C (HahnSeries.single (t : ℤ) (1 : K)) := by
      intro t; induction t with
      | zero => simp [ε]
      | succ t' ih =>
          rw [pow_succ, ih]; dsimp only [ε]
          rw [← map_mul, HahnSeries.single_mul_single, one_mul]
          exact congrArg MvPolynomial.C
            (congrArg (fun z : ℤ => HahnSeries.single z (1 : K)) (by push_cast; ring))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, map_mul, map_pow, map_pow]
    have hεj := hε_pow j
    have hcast : ((Nat.choose d j : ℕ) : MvPolynomial (Fin n) (LaurentSeries K)) =
        MvPolynomial.C (HahnSeries.C ((Nat.choose d j : ℕ) : K)) := by
      rw [map_natCast, map_natCast]
    have hsing : HahnSeries.single (j : ℤ) (1 : K) * HahnSeries.C ((Nat.choose d j : ℕ) : K) =
        HahnSeries.single (j : ℤ) ((Nat.choose d j : ℕ) : K) := by
      change HahnSeries.single (j : ℤ) (1 : K) * HahnSeries.single 0 _ = _
      rw [HahnSeries.single_mul_single, add_zero, one_mul]
    rw [hεj, hcast]
    calc MvPolynomial.C (HahnSeries.single (j : ℤ) (1 : K)) * V ^ j * U ^ (d - j) *
          MvPolynomial.C (HahnSeries.C ((Nat.choose d j : ℕ) : K))
        = MvPolynomial.C (HahnSeries.single (j : ℤ) (1 : K) *
            HahnSeries.C ((Nat.choose d j : ℕ) : K)) * (U ^ (d - j) * V ^ j) := by
            rw [map_mul]; ring
      _ = MvPolynomial.C (HahnSeries.single (j : ℤ) ((Nat.choose d j : ℕ) : K)) *
            (U ^ (d - j) * V ^ j) := by rw [hsing]
  rw [hdiff, Finset.mul_sum]
  have h1mem : (1 : Nat) ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hterm1 : HasLaurentLimit
      (MvPolynomial.C (HahnSeries.single (-1 : ℤ) (((d : ℕ) : K)⁻¹)) *
        (MvPolynomial.C (HahnSeries.single (1 : ℤ) ((Nat.choose d 1 : ℕ) : K)) *
          constToLaurentPoly ((linForm u) ^ (d - 1) * (linForm v) ^ 1)))
      ((linForm u) ^ (d - 1) * linForm v) := by
    rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, neg_add_cancel, Nat.choose_one_right]
    have hd_ne : ((d : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [inv_mul_cancel₀ hd_ne, pow_one, show HahnSeries.single (0 : ℤ) (1 : K) = 1 from rfl,
      map_one, one_mul]
    exact hasLaurentLimit_constToLaurentPoly _
  have hrest : HasLaurentLimit
      (∑ j ∈ (Finset.Icc 1 d).erase 1,
        MvPolynomial.C (HahnSeries.single (-1 : ℤ) (((d : ℕ) : K)⁻¹)) *
          (MvPolynomial.C (HahnSeries.single (j : ℤ) ((Nat.choose d j : ℕ) : K)) *
            constToLaurentPoly ((linForm u) ^ (d - j) * (linForm v) ^ j))) 0 := by
    have h0 : (0 : MvPolynomial (Fin n) K) =
        ∑ _ ∈ (Finset.Icc 1 d).erase 1, (0 : MvPolynomial (Fin n) K) := by simp
    rw [h0]
    refine hasLaurentLimit_sum _ _ _ fun j hj => ?_
    have hj1 : j ≠ 1 := Finset.ne_of_mem_erase hj
    have hjge : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
    have hj2 : (1 : ℤ) ≤ -1 + (j : ℤ) := by omega
    rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single]
    have hfactor : HahnSeries.single (-1 + (j : ℤ))
          (((d : ℕ) : K)⁻¹ * ((Nat.choose d j : ℕ) : K)) =
        HahnSeries.single (-1 + (j : ℤ)) (1 : K) *
          HahnSeries.C (((d : ℕ) : K)⁻¹ * ((Nat.choose d j : ℕ) : K)) := by
      change _ = HahnSeries.single _ 1 * HahnSeries.single 0 _
      rw [HahnSeries.single_mul_single, add_zero, one_mul]
    rw [hfactor, map_mul, mul_assoc, ← constToLaurentPoly_C, ← map_mul]
    exact hasLaurentLimit_pos_single_const hj2 _
  simpa using hasLaurentLimit_add hterm1 hrest

/-- Every product `(linForm u)^(d - 1) * linForm v` (`1 ≤ d`, `u ≠ 0`) has weighted border rank
at most `2` over `[Field K] [CharZero K]`. -/
theorem hasWeightedBorderRankLe_two_of_pow_mul {K : Type} [Field K] [CharZero K] {n d : Nat}
    (hd : 1 ≤ d) {u : Fin n → K} (hu : u ≠ 0) (v : Fin n → K) :
    HasWeightedBorderRankLe K n d ((linForm u) ^ (d - 1) * linForm v) 2 := by
  let c : Fin 2 → LaurentSeries K := ![HahnSeries.single (-1 : ℤ) (((d : ℕ) : K)⁻¹),
    HahnSeries.single (-1 : ℤ) (-(((d : ℕ) : K)⁻¹))]
  let ℓ : Fin 2 → Fin n → PowerSeries K :=
    ![fun j => PowerSeries.C (u j) + PowerSeries.X * PowerSeries.C (v j),
      fun j => PowerSeries.C (u j)]
  have hnz : ∀ k : Fin 2, IsNonzeroAtZero (ℓ k) := by
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, u i₀ ≠ 0 := by
      by_contra hall; apply hu; funext i; by_contra h; exact hall ⟨i, h⟩
    intro k; fin_cases k <;> exact ⟨i₀, by simp [ℓ, hi₀]⟩
  refine ⟨⟨c, ℓ, hnz, ?_⟩⟩
  have hsum : (∑ k : Fin 2, MvPolynomial.C (c k) * (psLinForm (ℓ k)) ^ d) =
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (((d : ℕ) : K)⁻¹)) *
        ((psLinForm (fun j => PowerSeries.C (u j) + PowerSeries.X * PowerSeries.C (v j))) ^ d -
         (psLinForm (fun j => PowerSeries.C (u j))) ^ d) := by
    rw [Fin.sum_univ_two]
    simp only [c, ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, HahnSeries.single_neg, map_neg]
    ring
  rw [hsum]
  exact hasLaurentLimit_diff_pow hd u v

/-- **Classical Sharp Example — Upper Bound (`WR_(x^(d-1) y) ≤ 2`):** For every `1 ≤ d` and
`[Field K] [CharZero K]`, `X 0 ^ (d - 1) * X 1` has weighted border rank at most `2`. -/
theorem monomial_xdm1_y_border_rank_le_two {K : Type} [Field K] [CharZero K] {d : Nat}
    (hd : 1 ≤ d) :
    HasWeightedBorderRankLe K 2 d
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - 1) * MvPolynomial.X 1) 2 := by
  have hu : (Pi.single (M := fun _ => K) (0 : Fin 2) (1 : K)) ≠ 0 := by
    intro h0; have := congrFun h0 0; simp at this
  have h := hasWeightedBorderRankLe_two_of_pow_mul hd hu
    (Pi.single (M := fun _ => K) (1 : Fin 2) (1 : K))
  simpa [linForm_single_one] using h

/-- **Classical Sharp Example — Exact Lower Bound (`WR(x^(d-1) y) ≥ d`):** Over every `[Field K]
[CharZero K]` and `2 ≤ d`, `X 0 ^ (d - 1) * X 1` has no weighted (hence no unweighted) Waring
decomposition of size `r ≤ d - 1`, proved directly via differential apolarity (`diffAct`).
Combined with `monomial_xdm1_y_border_rank_le_two`, this shows the linear factor `d` in
`WR(f) ≤ M(r) · d` cannot be improved even at border rank `2`. -/
theorem monomial_xdm1_y_waring_rank_ge_d {K : Type} [Field K] [CharZero K] {d r : Nat}
    (hd : 2 ≤ d) (hr : r ≤ d - 1) :
    ¬ HasWeightedWaringRankLe 2 d
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - 1) * MvPolynomial.X 1) r := by
  classical
  rintro ⟨c, L, hf_eq⟩
  let S : Finset (Fin r) := Finset.univ.filter (fun k : Fin r => L k 0 ≠ 0 ∧ L k 1 ≠ 0)
  have hScard : S.card ≤ d - 1 := le_trans (Finset.card_le_univ S) (by simpa using hr)
  let fac : Fin r → MvPolynomial (Fin 2) K := fun k =>
    MvPolynomial.C (L k 1) * (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) -
      MvPolynomial.C (L k 0) * MvPolynomial.X 1
  let P : MvPolynomial (Fin 2) K :=
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - 1 - S.card) * ∏ k ∈ S, fac k
  let Q : MvPolynomial (Fin 2) K := (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) * P
  have hP_hom : P.IsHomogeneous (d - 1) := by
    have h1 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - 1 - S.card)).IsHomogeneous
        (d - 1 - S.card) := by
      simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin 2)).pow (d - 1 - S.card)
    have hfac : ∀ k ∈ S, (fac k).IsHomogeneous 1 := fun k _ => by
      have ha : (MvPolynomial.C (L k 1) * MvPolynomial.X (0 : Fin 2)).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (L k 1)).mul
          (MvPolynomial.isHomogeneous_X K 0)
      have hb : (MvPolynomial.C (L k 0) * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (L k 0)).mul
          (MvPolynomial.isHomogeneous_X K 1)
      exact ha.sub hb
    have hprod : (∏ k ∈ S, fac k).IsHomogeneous S.card := by
      simpa using MvPolynomial.IsHomogeneous.prod S fac (fun _ => 1) hfac
    have hm := h1.mul hprod
    have hdeg : (d - 1 - S.card) + S.card = d - 1 := by omega
    rwa [hdeg] at hm
  have hQ_hom : Q.IsHomogeneous d := by
    have hm := (MvPolynomial.isHomogeneous_X K (1 : Fin 2)).mul hP_hom
    have hdeg : 1 + (d - 1) = d := by omega
    rwa [hdeg] at hm
  have hQ_vanish : ∀ k : Fin r, MvPolynomial.eval (L k) Q = 0 := by
    intro k
    simp only [Q, P, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, map_prod]
    by_cases hk1 : L k 1 = 0
    · simp [hk1]
    · by_cases hk0 : L k 0 = 0
      · have hknot : k ∉ S := by simp [S, hk0]
        have hlt : S.card < r := by
          have hss : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ S, fun h => hknot (h ▸ Finset.mem_univ k)⟩
          simpa using Finset.card_lt_card hss
        rw [hk0, zero_pow (by omega), zero_mul, mul_zero]
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0, hk1⟩
        have hprod0 : (∏ t ∈ S, MvPolynomial.eval (L k) (fac t)) = 0 :=
          Finset.prod_eq_zero hkS (by
            simp only [fac, map_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C,
              MvPolynomial.eval_X]; ring)
        rw [hprod0, mul_zero, mul_zero]
  have hdiff0 : diffAct Q ((MvPolynomial.X (0 : Fin 2)) ^ (d - 1) * MvPolynomial.X 1) = 0 := by
    rw [hf_eq]
    have hsum : ∀ (s : Finset (Fin r)) (g : Fin r → MvPolynomial (Fin 2) K),
        diffAct Q (∑ k ∈ s, g k) = ∑ k ∈ s, diffAct Q (g k) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, diffAct_add_right, ih]
    rw [hsum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [diffAct_C_mul_right, diffAct_linForm_pow hQ_hom (le_refl d), hQ_vanish k, mul_zero,
      map_zero, zero_mul, mul_zero]
  let μ₀ : Fin 2 →₀ Nat := Finsupp.single (0 : Fin 2) (d - 1) + Finsupp.single (1 : Fin 2) 1
  have hmon_f : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ (d - 1) * MvPolynomial.X 1 =
      MvPolynomial.monomial μ₀ (1 : K) := by
    rw [X_pow_eq_monomial 0 (d - 1),
      show (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
        MvPolynomial.monomial (Finsupp.single 1 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hQ_to_P : Q.coeff μ₀ = P.coeff (Finsupp.single (0 : Fin 2) (d - 1)) := by
    dsimp only [Q]
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) =
        MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1 := rfl
    conv_lhs => rw [hX1, MvPolynomial.as_sum P, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hvan : ∀ ν ∈ P.support, ν ≠ Finsupp.single (0 : Fin 2) (d - 1) →
        (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (1 : K) *
          MvPolynomial.monomial ν (P.coeff ν)).coeff μ₀ = 0 := by
      intro ν _ hne
      rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
      have hne' : Finsupp.single (1 : Fin 2) 1 + ν ≠ μ₀ := fun h => hne <|
        add_left_cancel (h.trans (add_comm _ _))
      simp only [hne', ↓reduceIte]
    by_cases hmem : Finsupp.single (0 : Fin 2) (d - 1) ∈ P.support
    · rw [Finset.sum_eq_single (Finsupp.single (0 : Fin 2) (d - 1))]
      · rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
        have heq : Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) (d - 1) = μ₀ :=
          add_comm _ _
        simp only [heq, ↓reduceIte]
      · exact hvan
      · intro hnot; exact absurd hmem hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun ν hν => hvan ν hν (fun h => hmem (h ▸ hν))
  have hQ_coeff : Q.coeff μ₀ = ∏ k ∈ S, L k 1 := by
    rw [hQ_to_P, ← eval_single_one_eq_coeff (0 : Fin 2) hP_hom]
    simp [P, fac, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_X, map_prod,
      map_sub, MvPolynomial.eval_C]
  have hc0 := congrArg (fun p => p.coeff (0 : Fin 2 →₀ Nat)) hdiff0
  rw [coeff_diffAct, hmon_f] at hc0
  have hz : (0 : MvPolynomial (Fin 2) K).coeff (0 : Fin 2 →₀ Nat) = 0 := by simp
  rw [hz] at hc0
  have hQ_ne : Q.coeff μ₀ ≠ 0 := by
    rw [hQ_coeff, Finset.prod_ne_zero_iff]
    exact fun k hk => (Finset.mem_filter.mp hk).2.2
  have hμ₀_mem : μ₀ ∈ Q.support := MvPolynomial.mem_support_iff.mpr hQ_ne
  rw [Finset.sum_eq_single μ₀] at hc0
  · simp only [zero_add, MvPolynomial.coeff_monomial, ↓reduceIte, mul_one,
      Fin.prod_univ_two, Finsupp.zero_apply, Nat.descFactorial_self] at hc0
    have hμ0 : μ₀ 0 = d - 1 := by simp [μ₀]
    have hμ1 : μ₀ 1 = 1 := by simp [μ₀]
    rw [hμ0, hμ1, Nat.factorial_one, mul_one] at hc0
    exact mul_ne_zero hQ_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))) hc0
  · intro β _ hβ
    simp only [zero_add, MvPolynomial.coeff_monomial, hβ.symm, ↓reduceIte, mul_zero]
  · intro hnot; exact absurd hμ₀_mem hnot

/-- **5-Variable Wild Family `f_d` (`wildFamily d`):**
`f_d(x_0, x_1, y_0, y_1, y_2) = x_0^(d - 1) y_0 + x_1^(d - 1) y_1 + 2 (x_0 + x_1)^(d - 1) y_2`
with variable indexing `0 ↦ x_0, 1 ↦ x_1, 2 ↦ y_0, 3 ↦ y_1, 4 ↦ y_2`. -/
noncomputable def wildFamily {K : Type} [CommSemiring K] (d : Nat) : MvPolynomial (Fin 5) K :=
  (MvPolynomial.X (0 : Fin 5)) ^ (d - 1) * MvPolynomial.X 2 +
  (MvPolynomial.X (1 : Fin 5)) ^ (d - 1) * MvPolynomial.X 3 +
  MvPolynomial.C (2 : K) * (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (d - 1) * MvPolynomial.X 4

/-- **Wild Family Equation (1) (`WR_(f_d) ≤ 6`):** For every `1 ≤ d` and `[Field K] [CharZero K]`,
`wildFamily d` has a 6-summand weighted border decomposition built from three difference pairs. -/
theorem wildFamily_border_rank_le_six {K : Type} [Field K] [CharZero K] {d : Nat} (hd : 1 ≤ d) :
    HasWeightedBorderRankLe K 5 d (wildFamily d) 6 := by
  let u0 : Fin 5 → K := Pi.single (M := fun _ => K) 0 1
  let u1 : Fin 5 → K := Pi.single (M := fun _ => K) 1 1
  let u2 : Fin 5 → K := fun j => if j = 0 ∨ j = 1 then 1 else 0
  let v0 : Fin 5 → K := Pi.single (M := fun _ => K) 2 1
  let v1 : Fin 5 → K := Pi.single (M := fun _ => K) 3 1
  let v2 : Fin 5 → K := Pi.single (M := fun _ => K) 4 2
  have hb0 := hasWeightedBorderRankLe_two_of_pow_mul (u := u0) hd
    (fun h => by have := congrFun h 0; simp [u0] at this) v0
  have hb1 := hasWeightedBorderRankLe_two_of_pow_mul (u := u1) hd
    (fun h => by have := congrFun h 1; simp [u1] at this) v1
  have hb2 := hasWeightedBorderRankLe_two_of_pow_mul (u := u2) hd
    (fun h => by have := congrFun h 0; simp [u2] at this) v2
  have hsum := hasWeightedBorderRankLe_add (hasWeightedBorderRankLe_add hb0 hb1) hb2
  have hl0 : linForm u0 = MvPolynomial.X (0 : Fin 5) := linForm_single_one 0
  have hl1 : linForm u1 = MvPolynomial.X (1 : Fin 5) := linForm_single_one 1
  have hl2 : linForm u2 = MvPolynomial.X (0 : Fin 5) + MvPolynomial.X 1 := by
    simp [linForm, u2, Fin.sum_univ_five]
  have hv0 : linForm v0 = MvPolynomial.X (2 : Fin 5) := linForm_single_one 2
  have hv1 : linForm v1 = MvPolynomial.X (3 : Fin 5) := linForm_single_one 3
  have hv2 : linForm v2 = MvPolynomial.C (2 : K) * MvPolynomial.X (4 : Fin 5) := by
    simp [linForm, v2, Fin.sum_univ_five]
  have heq : (linForm u0) ^ (d - 1) * linForm v0 + (linForm u1) ^ (d - 1) * linForm v1 +
      (linForm u2) ^ (d - 1) * linForm v2 = wildFamily d := by
    rw [hl0, hl1, hl2, hv0, hv1, hv2, wildFamily]; ring
  rw [heq] at hsum
  exact hsum

/-- **Wild Cubic Equation (2) — Corrected 5-Summand Border Decomposition (`WR_(f_3) ≤ 5`):**
Over every `[Field K] [CharZero K]`, replacing the misprinted `(2 x_0 + x_3)^3` term with the
corrected `(2 x_0 + x_1)^3` term yields exact cancellation of the `ε^{-1}` pole and convergence
to `wildFamily 3` with `5` summands:
`(9 ε)⁻¹ (3 (x_0 + ε y_0)^3 + 3 (x_1 + ε y_1)^3 + 6 (x_0 + x_1 + ε y_2)^3 - (x_0 + 2 x_1)^3 - (2 x_0 + x_1)^3)`. -/
theorem wildCubic_border_rank_le_five {K : Type} [Field K] [CharZero K] :
    HasWeightedBorderRankLe K 5 3 (wildFamily 3) 5 := by
  let inv9 : K := (9 : K)⁻¹
  have h9ne : (9 : K) ≠ 0 := by norm_num
  let c : Fin 5 → LaurentSeries K :=
    ![HahnSeries.single (-1 : ℤ) (3 * inv9),
      HahnSeries.single (-1 : ℤ) (3 * inv9),
      HahnSeries.single (-1 : ℤ) (6 * inv9),
      HahnSeries.single (-1 : ℤ) (-inv9),
      HahnSeries.single (-1 : ℤ) (-inv9)]
  let u0 : Fin 5 → K := Pi.single (M := fun _ => K) 0 1
  let v0 : Fin 5 → K := Pi.single (M := fun _ => K) 2 1
  let u1 : Fin 5 → K := Pi.single (M := fun _ => K) 1 1
  let v1 : Fin 5 → K := Pi.single (M := fun _ => K) 3 1
  let u2 : Fin 5 → K := fun j => if j = 0 ∨ j = 1 then 1 else 0
  let v2 : Fin 5 → K := Pi.single (M := fun _ => K) 4 1
  let u3 : Fin 5 → K := fun j => if j = 0 then 1 else if j = 1 then 2 else 0
  let u4 : Fin 5 → K := fun j => if j = 0 then 2 else if j = 1 then 1 else 0
  let ℓ : Fin 5 → Fin 5 → PowerSeries K :=
    ![fun j => PowerSeries.C (u0 j) + PowerSeries.X * PowerSeries.C (v0 j),
      fun j => PowerSeries.C (u1 j) + PowerSeries.X * PowerSeries.C (v1 j),
      fun j => PowerSeries.C (u2 j) + PowerSeries.X * PowerSeries.C (v2 j),
      fun j => PowerSeries.C (u3 j),
      fun j => PowerSeries.C (u4 j)]
  have hnz : ∀ k : Fin 5, IsNonzeroAtZero (ℓ k) := fun k => by
    fin_cases k
    · exact ⟨0, by simp [ℓ, u0, v0]⟩
    · exact ⟨1, by simp [ℓ, u1, v1]⟩
    · exact ⟨0, by simp [ℓ, u2, v2]⟩
    · exact ⟨0, by simp [ℓ, u3]⟩
    · exact ⟨0, by simp [ℓ, u4]⟩
  refine ⟨⟨c, ℓ, hnz, ?_⟩⟩
  rw [Fin.sum_univ_five]
  simp only [c, ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [psLinForm_linear_perturb, psLinForm_linear_perturb, psLinForm_linear_perturb,
    psLinForm_const_eq, psLinForm_const_eq]
  have hl0 : linForm u0 = MvPolynomial.X (0 : Fin 5) := linForm_single_one 0
  have hv0 : linForm v0 = MvPolynomial.X (2 : Fin 5) := linForm_single_one 2
  have hl1 : linForm u1 = MvPolynomial.X (1 : Fin 5) := linForm_single_one 1
  have hv1 : linForm v1 = MvPolynomial.X (3 : Fin 5) := linForm_single_one 3
  have hl2 : linForm u2 = MvPolynomial.X (0 : Fin 5) + MvPolynomial.X 1 := by
    simp [linForm, u2, Fin.sum_univ_five]
  have hv2 : linForm v2 = MvPolynomial.X (4 : Fin 5) := linForm_single_one 4
  have hl3 : linForm u3 = MvPolynomial.X (0 : Fin 5) + MvPolynomial.C (2 : K) * MvPolynomial.X 1 := by
    simp [linForm, u3, Fin.sum_univ_five]
  have hl4 : linForm u4 = MvPolynomial.C (2 : K) * MvPolynomial.X (0 : Fin 5) + MvPolynomial.X 1 := by
    simp [linForm, u4, Fin.sum_univ_five]
  rw [hl0, hv0, hl1, hv1, hl2, hv2, hl3, hl4]
  set x0 : MvPolynomial (Fin 5) K := MvPolynomial.X 0
  set x1 : MvPolynomial (Fin 5) K := MvPolynomial.X 1
  set y0 : MvPolynomial (Fin 5) K := MvPolynomial.X 2
  set y1 : MvPolynomial (Fin 5) K := MvPolynomial.X 3
  set y2 : MvPolynomial (Fin 5) K := MvPolynomial.X 4
  set p2 : MvPolynomial (Fin 5) K :=
    MvPolynomial.C (9 * inv9) * (x0 * y0 ^ 2 + x1 * y1 ^ 2 + MvPolynomial.C 2 * (x0 + x1) * y2 ^ 2)
  set p3 : MvPolynomial (Fin 5) K :=
    MvPolynomial.C (3 * inv9) * (y0 ^ 3 + y1 ^ 3 + MvPolynomial.C 2 * y2 ^ 3)
  have hsingle_scale : ∀ (k : ℤ) (a : K),
      HahnSeries.single k a = HahnSeries.single k (1 : K) * HahnSeries.C a := fun k a => by
    change HahnSeries.single k a = HahnSeries.single k 1 * HahnSeries.single 0 a
    rw [HahnSeries.single_mul_single, add_zero, one_mul]
  have hε1 : HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K) = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul]; rfl
  have hε2 : HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K) ^ 2 =
      HahnSeries.single (1 : ℤ) (1 : K) := by rw [sq, ← mul_assoc, hε1, one_mul]
  have hε3 : HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K) ^ 3 =
      HahnSeries.single (2 : ℤ) (1 : K) := by
    rw [pow_succ, ← mul_assoc, hε2, HahnSeries.single_mul_single, one_mul]; norm_num
  have halg :
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (3 * inv9)) *
        (constToLaurentPoly x0 + MvPolynomial.C (HahnSeries.single 1 1) * constToLaurentPoly y0) ^ 3 +
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (3 * inv9)) *
        (constToLaurentPoly x1 + MvPolynomial.C (HahnSeries.single 1 1) * constToLaurentPoly y1) ^ 3 +
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (6 * inv9)) *
        (constToLaurentPoly (x0 + x1) + MvPolynomial.C (HahnSeries.single 1 1) * constToLaurentPoly y2) ^ 3 +
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (-inv9)) *
        constToLaurentPoly (x0 + MvPolynomial.C 2 * x1) ^ 3 +
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (-inv9)) *
        constToLaurentPoly (MvPolynomial.C 2 * x0 + x1) ^ 3 =
      constToLaurentPoly (wildFamily 3) +
      MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : K)) * constToLaurentPoly p2 +
      MvPolynomial.C (HahnSeries.single (2 : ℤ) (1 : K)) * constToLaurentPoly p3 := by
    have h9inv : (9 : K) * inv9 = 1 := mul_inv_cancel₀ h9ne
    rw [hsingle_scale (-1) (3 * inv9), hsingle_scale (-1) (6 * inv9), hsingle_scale (-1) (-inv9)]
    simp only [map_mul, map_add, map_pow, p2, p3, wildFamily, constToLaurentPoly_C]
    simp only [constToLaurentPoly]
    have hcast9 : (MvPolynomial.C (HahnSeries.C (9 : K)) : MvPolynomial (Fin 5) (LaurentSeries K)) = 9 := by
      rw [map_ofNat, map_ofNat]
    simp only [map_ofNat, map_neg]
    set X0 := MvPolynomial.map (HahnSeries.C : K →+* LaurentSeries K) x0
    set X1 := MvPolynomial.map (HahnSeries.C : K →+* LaurentSeries K) x1
    set Y0 := MvPolynomial.map (HahnSeries.C : K →+* LaurentSeries K) y0
    set Y1 := MvPolynomial.map (HahnSeries.C : K →+* LaurentSeries K) y1
    set Y2 := MvPolynomial.map (HahnSeries.C : K →+* LaurentSeries K) y2
    set I9 := MvPolynomial.C (HahnSeries.C inv9 : LaurentSeries K)
    set Eneg := MvPolynomial.C (HahnSeries.single (-1 : ℤ) (1 : K))
    set Epos := MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : K))
    set E2 := MvPolynomial.C (HahnSeries.single (2 : ℤ) (1 : K))
    have hE1 : Eneg * Epos = 1 := by dsimp only [Eneg, Epos]; rw [← map_mul, hε1, map_one]
    have hE2 : Eneg * Epos ^ 2 = Epos := by dsimp only [Eneg, Epos]; rw [← map_pow, ← map_mul, hε2]
    have hE3 : Eneg * Epos ^ 3 = E2 := by dsimp only [Eneg, Epos, E2]; rw [← map_pow, ← map_mul, hε3]
    have h9I9 : (9 : MvPolynomial (Fin 5) (LaurentSeries K)) * I9 = 1 := by
      dsimp only [I9]; rw [← hcast9, ← map_mul, ← map_mul, h9inv, map_one, map_one]
    have hgrp :
        Eneg * (3 * I9) * (X0 + Epos * Y0) ^ 3 +
        Eneg * (3 * I9) * (X1 + Epos * Y1) ^ 3 +
        Eneg * (6 * I9) * (X0 + X1 + Epos * Y2) ^ 3 +
        Eneg * (-I9) * (X0 + 2 * X1) ^ 3 +
        Eneg * (-I9) * (2 * X0 + X1) ^ 3 =
        (Eneg * Epos) * (9 * I9) * (X0 ^ 2 * Y0 + X1 ^ 2 * Y1 + 2 * (X0 + X1) ^ 2 * Y2) +
        (Eneg * Epos ^ 2) * (9 * I9) * (X0 * Y0 ^ 2 + X1 * Y1 ^ 2 + 2 * (X0 + X1) * Y2 ^ 2) +
        (Eneg * Epos ^ 3) * (3 * I9) * (Y0 ^ 3 + Y1 ^ 3 + 2 * Y2 ^ 3) := by ring
    have h9I9' : (9 * I9 : MvPolynomial (Fin 5) (LaurentSeries K)) = 1 := h9I9
    rw [hgrp, hE1, hE2, hE3, h9I9']; ring
  rw [halg]
  simpa using hasLaurentLimit_add
    (hasLaurentLimit_add (hasLaurentLimit_constToLaurentPoly (wildFamily (K := K) 3))
      (hasLaurentLimit_pos_single_const (k := (1 : ℤ)) (by omega) p2))
    (hasLaurentLimit_pos_single_const (k := (2 : ℤ)) (by omega) p3)

/-- **Refutation of the Misprinted Wild Cubic Equation (2) (`(2 x_0 + x_3)^3`):**
Replacing `(2 x_0 + x_1)^3` with `(2 x_0 + y_1)^3` (i.e. coordinate `3` instead of `1`) leaves an
uncanceled `-(9 ε)⁻¹ y_1^3` pole at `ε^{-1}`, so the Laurent family has **no** finite limit as
`ε → 0`. -/
theorem wildCubic_printed_x3_typo_diverges {K : Type} [Field K] [CharZero K] :
    let inv9 : K := (9 : K)⁻¹
    let Fprinted : MvPolynomial (Fin 5) (LaurentSeries K) :=
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (3 * inv9)) *
        (constToLaurentPoly (MvPolynomial.X 0) +
          MvPolynomial.C (HahnSeries.single 1 1) * constToLaurentPoly (MvPolynomial.X 2)) ^ 3 +
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (3 * inv9)) *
        (constToLaurentPoly (MvPolynomial.X 1) +
          MvPolynomial.C (HahnSeries.single 1 1) * constToLaurentPoly (MvPolynomial.X 3)) ^ 3 +
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (6 * inv9)) *
        (constToLaurentPoly (MvPolynomial.X 0 + MvPolynomial.X 1) +
          MvPolynomial.C (HahnSeries.single 1 1) * constToLaurentPoly (MvPolynomial.X 4)) ^ 3 +
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (-inv9)) *
        constToLaurentPoly (MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1) ^ 3 +
      MvPolynomial.C (HahnSeries.single (-1 : ℤ) (-inv9)) *
        constToLaurentPoly (MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.X 3) ^ 3
    ((Fprinted.coeff (Finsupp.single (3 : Fin 5) 3)).coeff (-1 : ℤ) = -inv9) ∧
    (¬ ∃ g : MvPolynomial (Fin 5) K, HasLaurentLimit Fprinted g) := by
  intro inv9 Fprinted
  have hF_hom : Fprinted.IsHomogeneous 3 := by
    have hX : ∀ i : Fin 5,
        (constToLaurentPoly (MvPolynomial.X i : MvPolynomial (Fin 5) K)).IsHomogeneous 1 := fun i => by
      unfold constToLaurentPoly; rw [MvPolynomial.map_X]; exact MvPolynomial.isHomogeneous_X _ i
    have hC : ∀ (a : LaurentSeries K) {p : MvPolynomial (Fin 5) (LaurentSeries K)} {k : Nat},
        p.IsHomogeneous k → (MvPolynomial.C a * p).IsHomogeneous k := fun a _ _ hp => by
      simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 5) a).mul hp
    have hpow3 : ∀ {p : MvPolynomial (Fin 5) (LaurentSeries K)},
        p.IsHomogeneous 1 → (p ^ 3).IsHomogeneous 3 := fun hp => by
      simpa only [one_mul] using hp.pow 3
    dsimp only [Fprinted]
    refine ((((hC _ (hpow3 ((hX 0).add (hC _ (hX 2))))).add
      (hC _ (hpow3 ((hX 1).add (hC _ (hX 3)))))).add
      (hC _ (hpow3 (MvPolynomial.IsHomogeneous.add (by rw [map_add]; exact (hX 0).add (hX 1))
        (hC _ (hX 4)))))).add
      (hC _ (hpow3 (by rw [map_add, map_mul, constToLaurentPoly_C]; exact (hX 0).add (hC _ (hX 1)))))).add
      (hC _ (hpow3 (by rw [map_add, map_mul, constToLaurentPoly_C]; exact (hC _ (hX 0)).add (hX 3))))
  have hcoeff_eq : Fprinted.coeff (Finsupp.single (3 : Fin 5) 3) =
      HahnSeries.single (-1 : ℤ) (3 * inv9) * (HahnSeries.single (1 : ℤ) (1 : K)) ^ 3 +
      HahnSeries.single (-1 : ℤ) (-inv9) := by
    rw [← eval_single_one_eq_coeff (3 : Fin 5) hF_hom]
    have hevX : ∀ i : Fin 5, MvPolynomial.eval (Pi.single (3 : Fin 5) (1 : LaurentSeries K))
        (constToLaurentPoly (MvPolynomial.X i : MvPolynomial (Fin 5) K)) =
        if i = 3 then 1 else 0 := fun i => by
      unfold constToLaurentPoly; rw [MvPolynomial.map_X, MvPolynomial.eval_X, Pi.single_apply]
    have h0 : (0 : Fin 5) ≠ 3 := by decide
    have h1 : (1 : Fin 5) ≠ 3 := by decide
    have h2 : (2 : Fin 5) ≠ 3 := by decide
    have h4 : (4 : Fin 5) ≠ 3 := by decide
    simp only [Fprinted, map_add, map_mul, map_pow, MvPolynomial.eval_C, constToLaurentPoly_C, hevX,
      h0, h1, h2, h4, ↓reduceIte, zero_add, add_zero, mul_zero, mul_one, one_pow,
      zero_pow (by decide : 3 ≠ 0)]
  have hpole : (Fprinted.coeff (Finsupp.single (3 : Fin 5) 3)).coeff (-1 : ℤ) = -inv9 := by
    rw [hcoeff_eq, HahnSeries.coeff_add]
    have hpow3 : (HahnSeries.single (1 : ℤ) (1 : K)) ^ 3 = HahnSeries.single (3 : ℤ) (1 : K) := by
      rw [pow_succ, pow_succ, pow_one, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
      norm_num
    rw [hpow3, HahnSeries.single_mul_single]; simp
  refine ⟨hpole, ?_⟩
  rintro ⟨g, hg⟩
  have hreg := (hg (Finsupp.single (3 : Fin 5) 3)).1 (-1 : ℤ) (by omega)
  rw [hpole] at hreg
  exact neg_ne_zero.mpr (inv_ne_zero (by norm_num)) hreg

/-! ## Section 4: Border-Rank `2` and `3` Normal Forms (`Theorem 32` & `Theorem 33`) -/

/-- Every homogeneous degree-`0` polynomial is a constant `MvPolynomial.C c`. -/
theorem eq_C_of_isHomogeneous_zero {K : Type} [Field K] {n : Nat}
    {g : MvPolynomial (Fin n) K} (hg : g.IsHomogeneous 0) :
    ∃ c : K, g = MvPolynomial.C c := by
  have htd : g.totalDegree = 0 := by
    by_cases h0 : g = 0
    · rw [h0, MvPolynomial.totalDegree_zero]
    · exact hg.totalDegree h0
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at htd
  exact ⟨g.coeff 0, htd⟩

/-- Every homogeneous degree-`1` polynomial is a linear form `linForm w`. -/
theorem eq_linForm_of_isHomogeneous_one {K : Type} [Field K] {n : Nat}
    {g : MvPolynomial (Fin n) K} (hg : g.IsHomogeneous 1) :
    ∃ w : Fin n → K, g = linForm w := by
  classical
  refine ⟨fun i => g.coeff (Finsupp.single i 1), ?_⟩
  ext μ
  unfold linForm
  rw [MvPolynomial.coeff_sum]
  by_cases hμ : μ ∈ g.support
  · have hdeg : μ.degree = 1 := by
      have hw := hg (MvPolynomial.mem_support_iff.mp hμ)
      have hsum : Finsupp.weight (1 : Fin n → Nat) μ = μ.degree := by
        change Finsupp.linearCombination ℕ (1 : Fin n → ℕ) μ = ∑ i ∈ μ.support, μ i
        rw [Finsupp.linearCombination_apply]; simp [Finsupp.sum]
      exact hsum.symm.trans hw
    have hne0 : μ ≠ 0 := by intro h; subst h; simp at hdeg
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hne0
    have hμ_eq : μ = Finsupp.single i₀ 1 := by
      have hge1 : 1 ≤ μ i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
      have hsum_all : ∑ i : Fin n, μ i = 1 := by
        rw [← hdeg, Finsupp.degree_apply]
        exact (Finset.sum_subset (Finset.subset_univ μ.support)
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum_all
      have hrest0 : ∑ i ∈ Finset.univ.erase i₀, μ i = 0 := by omega
      have hμi₀ : μ i₀ = 1 := by omega
      ext i
      by_cases hi : i = i₀
      · subst hi; simp [hμi₀]
      · have h0 : μ i = 0 := (Finset.sum_eq_zero_iff.mp hrest0) i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        simp [hi, h0]
    rw [hμ_eq, Finset.sum_eq_single i₀]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro i _ hi
      have hne : Finsupp.single i 1 ≠ Finsupp.single i₀ 1 := fun h => by
        have := congrArg (fun f => f i) h; simp [hi] at this
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  · rw [MvPolynomial.notMem_support_iff.mp hμ]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with heq
    · subst heq; dsimp only; rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]
    · rw [mul_zero]

/-- Over `[IsAlgClosed K]`, any scalar multiple `C c * (linForm u)^d` (`1 ≤ d`) can be absorbed
into `(linForm u')^d`. -/
theorem exists_pow_eq_C_mul_pow_of_isAlgClosed {K : Type} [Field K] [IsAlgClosed K]
    {n d : Nat} (hd : 1 ≤ d) (c : K) (u : Fin n → K) :
    ∃ u' : Fin n → K, MvPolynomial.C c * (linForm u) ^ d = (linForm u') ^ d := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < d)
  refine ⟨fun j => a * u j, ?_⟩
  have hlin : linForm (fun j => a * u j) = MvPolynomial.C a * linForm u := by
    unfold linForm; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
  rw [hlin, mul_pow, ← map_pow, ha]

/-- **Linear Substitution Preserves Weighted Border Rank:** For any `A : Fin n → Fin m → K`
(`1 ≤ m`, `1 ≤ d`), `HasWeightedBorderRankLe K n d f r` implies
`HasWeightedBorderRankLe K m d (linSubst A f) r`. -/
theorem hasWeightedBorderRankLe_linSubst {K : Type} [Field K] {n m d r : Nat}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (A : Fin n → Fin m → K)
    {f : MvPolynomial (Fin n) K} (hbr : HasWeightedBorderRankLe K n d f r) :
    HasWeightedBorderRankLe K m d (linSubst A f) r := by
  classical
  rcases hbr with ⟨D⟩
  let ℓ' : Fin r → Fin m → PowerSeries K :=
    fun k j => ∑ i : Fin n, D.ℓ k i * PowerSeries.C (A i j)
  have hlim_raw : HasLaurentLimit
      (∑ k : Fin r, MvPolynomial.C (D.c k) * (psLinForm (ℓ' k)) ^ d) (linSubst A f) := by
    have h1 := hasLaurentLimit_linSubst_const A D.hlimit
    rw [map_sum] at h1
    refine Eq.mp (congrArg (fun F => HasLaurentLimit F (linSubst A f)) ?_) h1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold linSubst
    rw [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 2
    unfold psLinForm linForm ℓ'
    rw [map_sum]
    have h2 : ∀ i : Fin n,
        MvPolynomial.aeval (fun i => ∑ j : Fin m, MvPolynomial.C (HahnSeries.C (A i j)) * MvPolynomial.X j)
          (MvPolynomial.C (HahnSeries.ofPowerSeries ℤ K (D.ℓ k i)) * MvPolynomial.X i) =
        ∑ j : Fin m, MvPolynomial.C
          (HahnSeries.ofPowerSeries ℤ K (D.ℓ k i * PowerSeries.C (A i j))) * MvPolynomial.X j := by
      intro i
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← map_mul, ← ofPowerSeries_C_eq, ← map_mul]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, ← map_sum, ← map_sum]
  have hnorm : ∀ k : Fin r, ∃ (ck : LaurentSeries K) (ℓk : Fin m → PowerSeries K),
      IsNonzeroAtZero ℓk ∧
      MvPolynomial.C ck * (psLinForm ℓk) ^ d = MvPolynomial.C (D.c k) * (psLinForm (ℓ' k)) ^ d := by
    intro k
    by_cases hz : ∀ j : Fin m, ℓ' k j = 0
    · refine ⟨0, fun j => PowerSeries.C (Pi.single (M := fun _ => K) (⟨0, hm⟩ : Fin m) (1 : K) j),
        ⟨⟨0, hm⟩, by simp⟩, ?_⟩
      have hps0 : psLinForm (ℓ' k) = 0 := by
        unfold psLinForm linForm
        exact Finset.sum_eq_zero fun j _ => by dsimp only; rw [hz j, map_zero, map_zero, zero_mul]
      rw [hps0, zero_pow (by omega), map_zero, zero_mul, mul_zero]
    · push Not at hz
      let L : Fin m → LaurentSeries K := fun j => HahnSeries.ofPowerSeries ℤ K (ℓ' k j)
      have hLne : L ≠ 0 := by
        rcases hz with ⟨j, hj⟩
        intro h0; apply hj; ext s
        have hc := congrArg (fun f : Fin m → LaurentSeries K => (f j).coeff (s : ℤ)) h0
        dsimp only [L] at hc
        rw [HahnSeries.ofPowerSeries_apply_coeff] at hc
        simpa using hc
      obtain ⟨q, ℓk, hnz, hL_eq⟩ := factor_laurent_vec_nonzero L hLne
      refine ⟨D.c k * (HahnSeries.single q (1 : K)) ^ d, ℓk, hnz, ?_⟩
      have hps : psLinForm (ℓ' k) = MvPolynomial.C (HahnSeries.single q (1 : K)) * psLinForm ℓk := by
        unfold psLinForm linForm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [← mul_assoc, ← map_mul, ← hL_eq j]
      rw [hps, mul_pow, ← MvPolynomial.C_pow, ← mul_assoc, ← MvPolynomial.C_mul]
  choose c' ℓ'' hnz'' heq'' using hnorm
  refine ⟨⟨c', ℓ'', hnz'', ?_⟩⟩
  rw [Finset.sum_congr rfl fun k _ => heq'' k]
  exact hlim_raw

/-- **Essential-Variables Border Reduction (`exists_border_reduction_of_essVars_le`):**
For `1 ≤ m`, `1 ≤ d`, if `f ∈ K[x_1, ..., x_n]_d` has `HasWeightedBorderRankLe K n d f r` and
`essVars f ≤ m`, then there exist `A : Fin m → Fin n → K` and a homogeneous degree-`d` polynomial
`f' ∈ K[y_1, ..., y_m]_d` such that `linSubst A f' = f` AND `HasWeightedBorderRankLe K m d f' r`. -/
theorem exists_border_reduction_of_essVars_le {K : Type} [Field K] [CharZero K]
    {n m d r : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (hess : essVars f ≤ m) (hbr : HasWeightedBorderRankLe K n d f r) :
    ∃ (A : Fin m → Fin n → K) (f' : MvPolynomial (Fin m) K),
      f'.IsHomogeneous d ∧ linSubst A f' = f ∧ HasWeightedBorderRankLe K m d f' r := by
  classical
  obtain ⟨M, N, eFin, hMN, hpderiv_U⟩ := exists_essVars_basis_matrix f
  have hhom : (linSubst M f).IsHomogeneous d := linSubst_isHomogeneous M hf
  obtain ⟨g, hg_hom, hrename_g⟩ := exists_rename_of_pderiv_inr_zero eFin hhom hpderiv_U
  let embR : Fin (essVars f) → Fin n := fun t => eFin (Sum.inl t)
  let f' : MvPolynomial (Fin m) K := MvPolynomial.rename (Fin.castLE hess) g
  have hf'_hom : f'.IsHomogeneous d := rename_isHomogeneous (Fin.castLE hess) hg_hom
  let A : Fin m → Fin n → K := fun s j =>
    if hs : s.1 < essVars f then N (embR ⟨s.1, hs⟩) j else 0
  have hNh : linSubst N (linSubst M f) = f := by
    rw [linSubst_comp]
    have hprod : (fun i t => ∑ j : Fin n, M i j * N j t) =
        (fun i t => (1 : Matrix (Fin n) (Fin n) K) i t) := funext fun i => funext (hMN i)
    rw [hprod]; exact linSubst_one f
  have hAf' : linSubst A f' = f := by
    rw [← hNh, ← hrename_g]
    change MvPolynomial.aeval (fun s => linForm (A s)) (MvPolynomial.rename (Fin.castLE hess) g) =
      MvPolynomial.aeval (fun j => linForm (N j)) (MvPolynomial.rename embR g)
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
    have hfn : ((fun s => linForm (A s)) ∘ Fin.castLE hess) = ((fun j => linForm (N j)) ∘ embR) := by
      funext t; simp [A, t.2]
    rw [hfn]
  let P : Fin n → Fin m → K := fun j s =>
    match eFin.symm j with
    | Sum.inl t => if Fin.castLE hess t = s then 1 else 0
    | Sum.inr _ => 0
  have hf'_eq : linSubst P (linSubst M f) = f' := by
    rw [← hrename_g]
    change MvPolynomial.aeval (fun j => linForm (P j)) (MvPolynomial.rename embR g) =
      MvPolynomial.rename (Fin.castLE hess) g
    rw [MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval]
    have hfn : ((fun j => linForm (P j)) ∘ embR) = (fun t : Fin (essVars f) =>
        MvPolynomial.X (Fin.castLE hess t)) := by
      funext t
      simp only [Function.comp_apply, embR, P, Equiv.symm_apply_apply]
      have hsingle : (fun s : Fin m => if Fin.castLE hess t = s then (1 : K) else 0) =
          Pi.single (M := fun _ => K) (Fin.castLE hess t) (1 : K) := by
        funext s; simp [Pi.single_apply, eq_comm]
      rw [hsingle, linForm_single_one]
    rw [hfn]; rfl
  have hbr' : HasWeightedBorderRankLe K m d f' r := by
    rw [← hf'_eq, linSubst_comp]
    exact hasWeightedBorderRankLe_linSubst hm hd _ hbr
  exact ⟨A, f', hf'_hom, hAf', hbr'⟩

private theorem fin_sum_of_eq_zero {α : Type} [AddCommMonoid α] {m : Nat} (hm : m = 0)
    (f : Fin m → α) : (∑ k : Fin m, f k) = 0 := by subst hm; simp

private theorem fin_sum_of_eq_one {α : Type} [AddCommMonoid α] {m : Nat} (hm : m = 1)
    (f : Fin m → α) : (∑ k : Fin m, f k) = f ⟨0, by omega⟩ := by subst hm; simp

private theorem fin_sum_of_eq_two {α : Type} [AddCommMonoid α] {m : Nat} (hm : m = 2)
    (f : Fin m → α) : (∑ k : Fin m, f k) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hm; simp [Fin.sum_univ_two]

private theorem fin_sum_of_eq_three {α : Type} [AddCommMonoid α] {m : Nat} (hm : m = 3)
    (f : Fin m → α) : (∑ k : Fin m, f k) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hm; simp [Fin.sum_univ_three, add_assoc]

/-- **DGIJL Theorem 32 — Structural Normal Form (`dgijl_thm32_border_rank_two_normal_form`):**
Over any algebraically closed field `K` of characteristic `0` and `1 ≤ d`, every homogeneous
degree-`d` polynomial `f` with weighted border Waring rank `≤ 2` has the normal form
`ℓ_1^d + ℓ_2^d` or `ℓ_1^(d - 1) ℓ_2`. -/
theorem dgijl_thm32_border_rank_two_normal_form {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n d : Nat} (hd : 1 ≤ d) {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (hbr : HasWeightedBorderRankLe K n d f 2) :
    (∃ u v : Fin n → K, f = (linForm u) ^ d + (linForm v) ^ d) ∨
    (∃ u v : Fin n → K, f = (linForm u) ^ (d - 1) * linForm v) := by
  rcases hbr with ⟨D⟩
  obtain ⟨G, hsum_le, _, _⟩ := dgijl_lemma10_gad_split_of_le (by omega : 1 ≤ 2) (by omega) hf D
  have hm_le : G.m ≤ 2 := by
    have h1 : G.m = ∑ _ : Fin G.m, 1 := by simp
    have h2 : ∑ _ : Fin G.m, 1 ≤ ∑ k : Fin G.m, G.r k := Finset.sum_le_sum fun k _ => G.hr_pos k
    omega
  have hm_cases : G.m = 0 ∨ G.m = 1 ∨ G.m = 2 := by omega
  rcases hm_cases with hm0 | hm1 | hm2
  · left; refine ⟨0, 0, ?_⟩
    conv_lhs => rw [G.heq, fin_sum_of_eq_zero hm0]
    simp [linForm, zero_pow (by omega : d ≠ 0)]
  · let k0 : Fin G.m := ⟨0, by omega⟩
    have hf1 : f = (linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0 := by
      conv_lhs => rw [G.heq, fin_sum_of_eq_one hm1]
    have hr0_le : G.r k0 ≤ 2 := by rw [fin_sum_of_eq_one hm1] at hsum_le; exact hsum_le
    have hr0_pos : 1 ≤ G.r k0 := G.hr_pos k0
    have hr0_cases : G.r k0 = 1 ∨ G.r k0 = 2 := by omega
    rcases hr0_cases with hr1 | hr2
    · left
      obtain ⟨c, hc⟩ := eq_C_of_isHomogeneous_zero (by have := G.hg_hom k0; rw [hr1] at this; exact this)
      obtain ⟨u', hu'⟩ := exists_pow_eq_C_mul_pow_of_isAlgClosed hd c (G.ℓ k0)
      refine ⟨u', 0, ?_⟩
      rw [hf1, hr1, Nat.sub_self, Nat.sub_zero, hc, mul_comm, hu']
      simp [linForm, zero_pow (by omega : d ≠ 0)]
    · right
      obtain ⟨w, hw⟩ := eq_linForm_of_isHomogeneous_one (by have := G.hg_hom k0; rw [hr2] at this; exact this)
      refine ⟨G.ℓ k0, w, ?_⟩
      calc f = (linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0 := hf1
        _ = (linForm (G.ℓ k0)) ^ (d - 1) * linForm w := by rw [hr2, hw]
  · let k0 : Fin G.m := ⟨0, by omega⟩
    let k1 : Fin G.m := ⟨1, by omega⟩
    have hsum2 : G.r k0 + G.r k1 ≤ 2 := by rw [fin_sum_of_eq_two hm2] at hsum_le; exact hsum_le
    have hr0 : G.r k0 = 1 := by have := G.hr_pos k0; have := G.hr_pos k1; omega
    have hr1 : G.r k1 = 1 := by have := G.hr_pos k0; have := G.hr_pos k1; omega
    obtain ⟨c0, hc0⟩ := eq_C_of_isHomogeneous_zero (by have := G.hg_hom k0; rw [hr0] at this; exact this)
    obtain ⟨c1, hc1⟩ := eq_C_of_isHomogeneous_zero (by have := G.hg_hom k1; rw [hr1] at this; exact this)
    obtain ⟨u0, hu0⟩ := exists_pow_eq_C_mul_pow_of_isAlgClosed hd c0 (G.ℓ k0)
    obtain ⟨u1, hu1⟩ := exists_pow_eq_C_mul_pow_of_isAlgClosed hd c1 (G.ℓ k1)
    left; refine ⟨u0, u1, ?_⟩
    conv_lhs => rw [G.heq, fin_sum_of_eq_two hm2]
    change (linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0 +
      (linForm (G.ℓ k1)) ^ (d - (G.r k1 - 1)) * G.g k1 = _
    rw [hr0, hr1, Nat.sub_self, Nat.sub_zero, hc0, hc1,
      mul_comm _ (MvPolynomial.C c0), mul_comm _ (MvPolynomial.C c1), hu0, hu1]

/-- **DGIJL Theorem 32 — Corrected `ε^(dM)` Perturbation Scaling & Divergence Refutation:**
For a local border-rank-`2` decomposition of `ℓ_1^(d - 1) ℓ_2` with pole `ε^(-M)` inside each
`d`-th power (`1 ≤ d`, `1 ≤ M`, `a ≠ 0`):
1. **Corrected `ε^(dM)` perturbation converges:** perturbing `a ℓ_1 + ε b_1` by
   `ε^(dM) ((a^(d-1) d)⁻¹ ℓ_2 + ℓ_3)` and `ε^(dM) (ℓ_3 + ε b_2)` yields exact Laurent limit
   `ℓ_1^(d - 1) ℓ_2`.
2. **Misprinted `ε^M` perturbation diverges:** for `2 ≤ d` and `1 ≤ M`, perturbing by `ε^M`
   leaves a nonzero pole of order `-(d - 1) M < 0` at `X_0^(d - 1) X_1` and has no finite limit.
3. **Necessity of `ε^(dM)` cancellation:** any convergent pair `ε^(-dM) (A(ε)^d - B(ε)^d)` with
   `A(0) = B(0) = a ℓ_1 ≠ 0` and limit `ℓ_1^(d - 1) ℓ_2` must agree through `ε^(dM - 1)` and satisfy
   `A_{dM} - B_{dM} = (a^(d - 1) d)⁻¹ ℓ_2`. -/
theorem dgijl_thm32_perturbation_scaling_corrected_and_refutation {K : Type} [Field K] [CharZero K] :
    (∀ {n d M : Nat}, 1 ≤ d → 1 ≤ M → ∀ {a : K}, a ≠ 0 →
      ∀ (ℓ₁ ℓ₂ ℓ₃ : Fin n → K) (b₁ b₂ : Fin n → PowerSeries K),
      let P := psLinForm (fun j => PowerSeries.C (a * ℓ₁ j) + PowerSeries.X * b₁ j)
      let Q₁ := psLinForm (fun j => PowerSeries.C ((a ^ (d - 1) * (d : K))⁻¹ * ℓ₂ j + ℓ₃ j))
      let Q₂ := psLinForm (fun j => PowerSeries.C (ℓ₃ j) + PowerSeries.X * b₂ j)
      HasLaurentLimit
        (MvPolynomial.C (HahnSeries.single (-(d * M : ℤ)) (1 : K)) *
          ((P + MvPolynomial.C (HahnSeries.single (d * M : ℤ) (1 : K)) * Q₁) ^ d -
           (P + MvPolynomial.C (HahnSeries.single (d * M : ℤ) (1 : K)) * Q₂) ^ d))
        ((linForm ℓ₁) ^ (d - 1) * linForm ℓ₂)) ∧
    (∀ {d M : Nat}, 2 ≤ d → 1 ≤ M →
      let Fprinted : MvPolynomial (Fin 2) (LaurentSeries K) :=
        MvPolynomial.C (HahnSeries.single (-(d * M : ℤ)) (1 : K)) *
          ((constToLaurentPoly (MvPolynomial.X 0) +
            MvPolynomial.C (HahnSeries.single (M : ℤ) (((d : ℕ) : K)⁻¹)) *
              constToLaurentPoly (MvPolynomial.X 1)) ^ d -
           (constToLaurentPoly (MvPolynomial.X 0)) ^ d)
      ((Fprinted.coeff (Finsupp.single (0 : Fin 2) (d - 1) + Finsupp.single 1 1)).coeff
        (-(((d - 1) * M : ℕ) : ℤ)) = 1) ∧
      (¬ ∃ g : MvPolynomial (Fin 2) K, HasLaurentLimit Fprinted g)) ∧
    (∀ {n d M : Nat}, 1 ≤ d → 1 ≤ M → ∀ {a : K}, a ≠ 0 →
      ∀ {ℓ₁ ℓ₂ : Fin n → K}, ℓ₁ ≠ 0 →
      ∀ (A B : Fin n → PowerSeries K),
      limitVec A = a • ℓ₁ → limitVec B = a • ℓ₁ →
      HasLaurentLimit
        (MvPolynomial.C (HahnSeries.single (-(d * M : ℤ)) (1 : K)) *
          ((psLinForm A) ^ d - (psLinForm B) ^ d))
        ((linForm ℓ₁) ^ (d - 1) * linForm ℓ₂) →
      (∀ k < d * M, ∀ j : Fin n, (A j).coeff k = (B j).coeff k) ∧
      (∀ j : Fin n, (A j).coeff (d * M) - (B j).coeff (d * M) =
        (a ^ (d - 1) * (d : K))⁻¹ * ℓ₂ j)) := by
  have hps_lim : ∀ {n : Nat} (v : Fin n → PowerSeries K),
      HasLaurentLimit (psLinForm v) (linForm (limitVec v)) := fun v => by
    unfold psLinForm linForm limitVec
    refine hasLaurentLimit_sum _ _ _ fun j _ μ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    split_ifs with hμ
    · rw [mul_one, mul_one]; exact ⟨isRegularLaurent_ofPowerSeries (v j), by simp⟩
    · rw [mul_zero, mul_zero]; exact ⟨isRegularLaurent_zero, by simp⟩
  have hmul_lim : ∀ {n : Nat} {F G : MvPolynomial (Fin n) (LaurentSeries K)}
      {f g : MvPolynomial (Fin n) K},
      HasLaurentLimit F f → HasLaurentLimit G g → HasLaurentLimit (F * G) (f * g) := by
    intro n F G f g hF hG
    obtain ⟨FP, hFP_eq, hFP_lim⟩ := exists_powerSeries_poly_of_hasLaurentLimit hF
    obtain ⟨GP, hGP_eq, hGP_lim⟩ := exists_powerSeries_poly_of_hasLaurentLimit hG
    rw [← hFP_eq, ← hGP_eq, ← map_mul, ← hFP_lim, ← hGP_lim, ← map_mul]
    exact hasLaurentLimit_map_ofPowerSeries (FP * GP)
  have hpow_lim : ∀ {n : Nat} {F : MvPolynomial (Fin n) (LaurentSeries K)}
      {f : MvPolynomial (Fin n) K} (k : Nat),
      HasLaurentLimit F f → HasLaurentLimit (F ^ k) (f ^ k) := by
    intro n F f k hF
    induction k with
    | zero =>
        rw [pow_zero, pow_zero]; intro μ
        by_cases hμ : μ = 0
        · subst hμ; exact ⟨by simpa using isRegularLaurent_one (K := K), by simp⟩
        · exact ⟨by simpa [MvPolynomial.coeff_one, Ne.symm hμ] using isRegularLaurent_zero (K := K),
            by simp [MvPolynomial.coeff_one, Ne.symm hμ]⟩
    | succ k' ih => rw [pow_succ, pow_succ]; exact hmul_lim ih hF
  have hpos_mul_lim : ∀ {n : Nat} {s : ℤ}, 1 ≤ s →
      ∀ {F : MvPolynomial (Fin n) (LaurentSeries K)} {f : MvPolynomial (Fin n) K},
      HasLaurentLimit F f → HasLaurentLimit (MvPolynomial.C (HahnSeries.single s (1 : K)) * F) 0 := by
    intro n s hs F f hF μ
    rw [MvPolynomial.coeff_C_mul, show (0 : MvPolynomial (Fin n) K).coeff μ = 0 by simp]
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [HahnSeries.coeff_single_mul, one_mul]; exact (hF μ).1 (m - s) (by omega)
    · rw [HahnSeries.coeff_single_mul, one_mul]; exact (hF μ).1 (0 - s) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Corrected `ε^(dM)` convergence.
    intro n d M hd hM a ha ℓ₁ ℓ₂ ℓ₃ b₁ b₂ P Q₁ Q₂
    set E := MvPolynomial.C (HahnSeries.single (d * M : ℤ) (1 : K))
    set Einv := MvPolynomial.C (HahnSeries.single (-(d * M : ℤ)) (1 : K))
    have hP_lim : HasLaurentLimit P (MvPolynomial.C a * linForm ℓ₁) := by
      have h1 := hps_lim (fun j => PowerSeries.C (a * ℓ₁ j) + PowerSeries.X * b₁ j)
      have hlim : linForm (limitVec (fun j => PowerSeries.C (a * ℓ₁ j) + PowerSeries.X * b₁ j)) =
          MvPolynomial.C a * linForm ℓ₁ := by
        unfold linForm limitVec; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp [map_mul, mul_assoc]
      rwa [hlim] at h1
    have hQ₁_lim : HasLaurentLimit Q₁
        (MvPolynomial.C ((a ^ (d - 1) * (d : K))⁻¹) * linForm ℓ₂ + linForm ℓ₃) := by
      have h1 := hps_lim (fun j => PowerSeries.C ((a ^ (d - 1) * (d : K))⁻¹ * ℓ₂ j + ℓ₃ j))
      have hlim : linForm (limitVec (fun j => PowerSeries.C ((a ^ (d - 1) * (d : K))⁻¹ * ℓ₂ j + ℓ₃ j))) =
          MvPolynomial.C ((a ^ (d - 1) * (d : K))⁻¹) * linForm ℓ₂ + linForm ℓ₃ := by
        unfold linForm limitVec; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp [map_add, map_mul, add_mul, mul_assoc]
      rwa [hlim] at h1
    have hQ₂_lim : HasLaurentLimit Q₂ (linForm ℓ₃) := by
      have h1 := hps_lim (fun j => PowerSeries.C (ℓ₃ j) + PowerSeries.X * b₂ j)
      have hlim : linForm (limitVec (fun j => PowerSeries.C (ℓ₃ j) + PowerSeries.X * b₂ j)) =
          linForm ℓ₃ := by
        unfold linForm limitVec; exact Finset.sum_congr rfl fun j _ => by simp
      rwa [hlim] at h1
    have hdiff : (P + E * Q₁) ^ d - (P + E * Q₂) ^ d =
        ∑ j ∈ Finset.Icc 1 d,
          MvPolynomial.C (HahnSeries.single ((j * (d * M) : ℕ) : ℤ) (1 : K)) *
            (MvPolynomial.C (HahnSeries.C ((Nat.choose d j : ℕ) : K)) *
              P ^ (d - j) * (Q₁ ^ j - Q₂ ^ j)) := by
      rw [add_comm P (E * Q₁), add_comm P (E * Q₂), add_pow, add_pow]
      have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h0not : (0 : Nat) ∉ Finset.Icc 1 d := by simp
      rw [hsplit, Finset.sum_insert h0not, Finset.sum_insert h0not]
      simp only [pow_zero, one_mul, Nat.sub_zero, add_sub_add_left_eq_sub]
      rw [← Finset.sum_sub_distrib]
      have hE_pow : ∀ t : Nat, E ^ t = MvPolynomial.C (HahnSeries.single ((t * (d * M) : ℕ) : ℤ) (1 : K)) := by
        intro t; induction t with
        | zero => simp [E]
        | succ t' ih =>
            rw [pow_succ, ih]; dsimp only [E]
            rw [← map_mul, HahnSeries.single_mul_single, one_mul]
            exact congrArg MvPolynomial.C
              (congrArg (fun z : ℤ => HahnSeries.single z (1 : K)) (by push_cast; ring))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_pow]
      have hEj := hE_pow j
      have hcast : ((Nat.choose d j : ℕ) : MvPolynomial (Fin n) (LaurentSeries K)) =
          MvPolynomial.C (HahnSeries.C ((Nat.choose d j : ℕ) : K)) := by
        rw [map_natCast, map_natCast]
      rw [hEj, hcast]; ring
    rw [hdiff, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩)]
    have hterm1 : HasLaurentLimit
        (Einv * (MvPolynomial.C (HahnSeries.single ((1 * (d * M) : ℕ) : ℤ) (1 : K)) *
          (MvPolynomial.C (HahnSeries.C ((Nat.choose d 1 : ℕ) : K)) *
            P ^ (d - 1) * (Q₁ ^ 1 - Q₂ ^ 1))))
        ((linForm ℓ₁) ^ (d - 1) * linForm ℓ₂) := by
      rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul, one_mul,
        show -(d * M : ℤ) + ((d * M : ℕ) : ℤ) = 0 by push_cast; ring,
        show HahnSeries.single (0 : ℤ) (1 : K) = 1 from rfl, map_one, one_mul,
        Nat.choose_one_right, pow_one, pow_one]
      have hlim_body := hmul_lim
        (hmul_lim (hasLaurentLimit_constToLaurentPoly (MvPolynomial.C ((d : ℕ) : K)))
          (hpow_lim (d - 1) hP_lim))
        (hasLaurentLimit_sub hQ₁_lim hQ₂_lim)
      rw [constToLaurentPoly_C] at hlim_body
      have hne : a ^ (d - 1) * (d : K) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ ha) (Nat.cast_ne_zero.mpr (by omega))
      have hsimp : MvPolynomial.C ((d : ℕ) : K) * (MvPolynomial.C a * linForm ℓ₁) ^ (d - 1) *
          (MvPolynomial.C ((a ^ (d - 1) * (d : K))⁻¹) * linForm ℓ₂ + linForm ℓ₃ - linForm ℓ₃) =
          (linForm ℓ₁) ^ (d - 1) * linForm ℓ₂ := by
        rw [add_sub_cancel_right, mul_pow, ← map_pow]
        calc MvPolynomial.C ((d : ℕ) : K) * (MvPolynomial.C (a ^ (d - 1)) * linForm ℓ₁ ^ (d - 1)) *
              (MvPolynomial.C ((a ^ (d - 1) * (d : K))⁻¹) * linForm ℓ₂)
            = MvPolynomial.C (a ^ (d - 1) * (d : K) * (a ^ (d - 1) * (d : K))⁻¹) *
              (linForm ℓ₁ ^ (d - 1) * linForm ℓ₂) := by simp only [map_mul]; ring
          _ = linForm ℓ₁ ^ (d - 1) * linForm ℓ₂ := by rw [mul_inv_cancel₀ hne, map_one, one_mul]
      rwa [hsimp] at hlim_body
    have hrest : HasLaurentLimit
        (∑ j ∈ (Finset.Icc 1 d).erase 1,
          Einv * (MvPolynomial.C (HahnSeries.single ((j * (d * M) : ℕ) : ℤ) (1 : K)) *
            (MvPolynomial.C (HahnSeries.C ((Nat.choose d j : ℕ) : K)) *
              P ^ (d - j) * (Q₁ ^ j - Q₂ ^ j)))) 0 := by
      rw [show (0 : MvPolynomial (Fin n) K) =
        ∑ _ ∈ (Finset.Icc 1 d).erase 1, (0 : MvPolynomial (Fin n) K) by simp]
      refine hasLaurentLimit_sum _ _ _ fun j hj => ?_
      have hj1 : j ≠ 1 := Finset.ne_of_mem_erase hj
      have hjge : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)).1
      have hpos_exp : (1 : ℤ) ≤ -(d * M : ℤ) + ((j * (d * M) : ℕ) : ℤ) := by
        have h2 : 2 ≤ j := by omega
        have hdm : 1 ≤ d * M := Nat.mul_pos hd hM
        push_cast; nlinarith
      rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul]
      have hbody := hmul_lim
        (hmul_lim (hasLaurentLimit_constToLaurentPoly (MvPolynomial.C ((Nat.choose d j : ℕ) : K)))
          (hpow_lim (d - j) hP_lim))
        (hasLaurentLimit_sub (hpow_lim j hQ₁_lim) (hpow_lim j hQ₂_lim))
      rw [constToLaurentPoly_C] at hbody
      exact hpos_mul_lim hpos_exp hbody
    simpa using hasLaurentLimit_add hterm1 hrest
  · -- Part (2): Refutation of printed `ε^M` scaling for `2 ≤ d`, `1 ≤ M`.
    intro d M hd hM Fprinted
    let μ₀ : Fin 2 →₀ Nat := Finsupp.single (0 : Fin 2) (d - 1) + Finsupp.single (1 : Fin 2) 1
    have hcoeff : Fprinted.coeff μ₀ = HahnSeries.single (-(((d - 1) * M : ℕ) : ℤ)) (1 : K) := by
      dsimp only [Fprinted]
      rw [MvPolynomial.coeff_C_mul]
      set X0 := constToLaurentPoly (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)
      set X1 := constToLaurentPoly (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K)
      set sM := MvPolynomial.C (HahnSeries.single (M : ℤ) (((d : ℕ) : K)⁻¹))
      have hbin : (X0 + sM * X1) ^ d - X0 ^ d =
          ∑ j ∈ Finset.Icc 1 d,
            MvPolynomial.C ((HahnSeries.single (M : ℤ) (((d : ℕ) : K)⁻¹)) ^ j *
              HahnSeries.C ((Nat.choose d j : ℕ) : K)) *
              MvPolynomial.monomial
                (Finsupp.single (0 : Fin 2) (d - j) + Finsupp.single (1 : Fin 2) j)
                (1 : LaurentSeries K) := by
        rw [add_comm X0 (sM * X1), add_pow]
        have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp : (0 : Nat) ∉ Finset.Icc 1 d), pow_zero, one_mul,
          Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hX0m : X0 ^ (d - j) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d - j)) (1 : LaurentSeries K) := by
          simp only [X0, constToLaurentPoly, MvPolynomial.map_X]; exact X_pow_eq_monomial 0 (d - j)
        have hX1m : X1 ^ j =
            MvPolynomial.monomial (Finsupp.single (1 : Fin 2) j) (1 : LaurentSeries K) := by
          simp only [X1, constToLaurentPoly, MvPolynomial.map_X]; exact X_pow_eq_monomial 1 j
        have hcast : ((Nat.choose d j : ℕ) : MvPolynomial (Fin 2) (LaurentSeries K)) =
            MvPolynomial.C (HahnSeries.C ((Nat.choose d j : ℕ) : K)) := by
          rw [map_natCast, map_natCast]
        rw [mul_pow, hX0m, hX1m, hcast, ← map_pow]
        calc MvPolynomial.C (HahnSeries.single (M : ℤ) (((d : ℕ) : K)⁻¹) ^ j) *
              MvPolynomial.monomial (Finsupp.single (1 : Fin 2) j) 1 *
              MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d - j)) 1 *
              MvPolynomial.C (HahnSeries.C ((Nat.choose d j : ℕ) : K))
            = MvPolynomial.C (HahnSeries.single (M : ℤ) (((d : ℕ) : K)⁻¹) ^ j *
                HahnSeries.C ((Nat.choose d j : ℕ) : K)) *
              (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (d - j)) 1 *
                MvPolynomial.monomial (Finsupp.single (1 : Fin 2) j) 1) := by rw [map_mul]; ring
          _ = _ := by rw [MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hbin, MvPolynomial.coeff_sum, Finset.sum_eq_single (1 : Nat)]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        simp only [μ₀, ↓reduceIte, mul_one, pow_one, Nat.choose_one_right]
        change HahnSeries.single (-(d * M : ℤ)) 1 *
            (HahnSeries.single (M : ℤ) (((d : ℕ) : K)⁻¹) * HahnSeries.single 0 ((d : ℕ) : K)) = _
        rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, add_zero, one_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
        exact congrArg (fun z : ℤ => HahnSeries.single z (1 : K))
          (by push_cast [Nat.cast_sub (by omega : 1 ≤ d)]; ring)
      · intro j _ hj1
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) (d - j) + Finsupp.single (1 : Fin 2) j ≠ μ₀ := fun h => by
          have := congrArg (fun f => f 1) h; simp [μ₀] at this; exact hj1 this
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩) hnot
    have hpole : (Fprinted.coeff μ₀).coeff (-(((d - 1) * M : ℕ) : ℤ)) = 1 := by rw [hcoeff]; simp
    refine ⟨hpole, ?_⟩
    rintro ⟨g, hg⟩
    have hpos : 0 < (d - 1) * M := Nat.mul_pos (by omega) hM
    have h0 := (hg μ₀).1 (-(((d - 1) * M : ℕ) : ℤ)) (by omega)
    rw [hpole] at h0; exact one_ne_zero h0
  · -- Part (3): Necessity of `ε^(dM)` agreement & exact `ε^(dM)` difference.
    intro n d M hd hM a ha ℓ₁ ℓ₂ hℓ₁ A B hAlim hBlim hlim
    let S : MvPolynomial (Fin n) (LaurentSeries K) :=
      ∑ j ∈ Finset.range d, (psLinForm A) ^ j * (psLinForm B) ^ (d - 1 - j)
    have hfac : (psLinForm A) ^ d - (psLinForm B) ^ d = (psLinForm A - psLinForm B) * S := by
      have h := geom_sum₂_mul (psLinForm A) (psLinForm B) d
      rw [mul_comm] at h; exact h.symm
    let S₀ : MvPolynomial (Fin n) K :=
      MvPolynomial.C (((d : ℕ) : K) * a ^ (d - 1)) * (linForm ℓ₁) ^ (d - 1)
    have hP_of : ∀ X : Fin n → PowerSeries K, limitVec X = a • ℓ₁ →
        HasLaurentLimit (psLinForm X) (MvPolynomial.C a * linForm ℓ₁) := fun X hX => by
      have h1 := hps_lim X
      have h2 : linForm (limitVec X) = MvPolynomial.C a * linForm ℓ₁ := by
        rw [hX]; unfold linForm; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
      rwa [h2] at h1
    have hS_lim : HasLaurentLimit S S₀ := by
      have hPA := hP_of A hAlim; have hPB := hP_of B hBlim
      have hsum := hasLaurentLimit_sum (Finset.range d)
        (fun j => (psLinForm A) ^ j * (psLinForm B) ^ (d - 1 - j))
        (fun _ => (MvPolynomial.C a * linForm ℓ₁) ^ (d - 1))
        (fun j hj => by
          have hjlt : j < d := Finset.mem_range.mp hj
          have hm := hmul_lim (hpow_lim j hPA) (hpow_lim (d - 1 - j) hPB)
          rwa [← pow_add, show j + (d - 1 - j) = d - 1 by omega] at hm)
      have hsum_eq : (∑ _ ∈ Finset.range d, (MvPolynomial.C a * linForm ℓ₁) ^ (d - 1)) = S₀ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, ← map_pow, ← mul_assoc,
          show ((d : ℕ) : MvPolynomial (Fin n) K) = MvPolynomial.C ((d : ℕ) : K) by rw [map_natCast],
          ← map_mul]
      rwa [hsum_eq] at hsum
    have hS₀_ne : S₀ ≠ 0 := mul_ne_zero
      (MvPolynomial.C_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ ha)))
      (pow_ne_zero _ (linForm_ne_zero_iff.mpr hℓ₁))
    let Δps : Fin n → PowerSeries K := fun j => A j - B j
    have hAB_eq : psLinForm A - psLinForm B = psLinForm Δps := by
      unfold psLinForm linForm Δps
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp only; rw [map_sub, map_sub, sub_mul]
    have hshift_Δ : ∀ k : Nat, (∀ t < k, ∀ j : Fin n, (Δps j).coeff t = 0) →
        HasLaurentLimit
          (MvPolynomial.C (HahnSeries.single (-(k : ℤ)) (1 : K)) * psLinForm Δps)
          (linForm (fun j => (Δps j).coeff k)) := by
      intro k hk
      unfold psLinForm linForm
      rw [Finset.mul_sum]
      refine hasLaurentLimit_sum _ _ _ fun j _ μ => ?_
      rw [← mul_assoc, ← map_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      split_ifs with hμ
      · rw [mul_one, mul_one]
        refine ⟨fun m hm => ?_, ?_⟩
        · rw [HahnSeries.coeff_single_mul, one_mul]
          by_cases hneg : m - -(k : ℤ) < 0
          · exact isRegularLaurent_ofPowerSeries _ _ hneg
          · lift (m - -(k : ℤ)) to ℕ using (not_lt.mp hneg) with t ht
            rw [HahnSeries.ofPowerSeries_apply_coeff]
            exact hk t (by omega) j
        · rw [HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg,
            HahnSeries.ofPowerSeries_apply_coeff]
      · rw [mul_zero, mul_zero]; exact ⟨isRegularLaurent_zero, by simp⟩
    have hlt_zero : ∀ k < d * M, ∀ j : Fin n, (Δps j).coeff k = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          intro hklt
          have hprod_lim := hmul_lim (hshift_Δ k fun t ht => ih t ht (by omega)) hS_lim
          have hzero_lim := hpos_mul_lim (s := ((d * M : ℤ) - (k : ℤ))) (by omega) hlim
          have heqF : MvPolynomial.C (HahnSeries.single ((d * M : ℤ) - (k : ℤ)) (1 : K)) *
              (MvPolynomial.C (HahnSeries.single (-(d * M : ℤ)) (1 : K)) *
                ((psLinForm A) ^ d - (psLinForm B) ^ d)) =
              MvPolynomial.C (HahnSeries.single (-(k : ℤ)) (1 : K)) * psLinForm Δps * S := by
            rw [hfac, hAB_eq, ← mul_assoc, ← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul,
              show ((d * M : ℤ) - (k : ℤ)) + -(d * M : ℤ) = -(k : ℤ) by ring]
          rw [heqF] at hzero_lim
          have hlin0 : linForm (fun j => (Δps j).coeff k) = 0 :=
            (mul_eq_zero.mp (hasLaurentLimit_unique hprod_lim hzero_lim)).resolve_right hS₀_ne
          exact fun j => congrFun (linForm_eq_zero_iff.mp hlin0) j
    refine ⟨fun k hk j => sub_eq_zero.mp (by simpa [Δps] using hlt_zero k hk j), ?_⟩
    have hprod_lim := hmul_lim (hshift_Δ (d * M) hlt_zero) hS_lim
    have heq_top : MvPolynomial.C (HahnSeries.single (-(d * M : ℤ)) (1 : K)) *
        ((psLinForm A) ^ d - (psLinForm B) ^ d) =
        MvPolynomial.C (HahnSeries.single (-((d * M : ℕ) : ℤ)) (1 : K)) * psLinForm Δps * S := by
      rw [hfac, hAB_eq, mul_assoc]; push_cast; rfl
    rw [heq_top] at hlim
    have hlim_eq := hasLaurentLimit_unique hprod_lim hlim
    have hcancel : MvPolynomial.C (((d : ℕ) : K) * a ^ (d - 1)) *
        linForm (fun j => (Δps j).coeff (d * M)) = linForm ℓ₂ :=
      mul_left_cancel₀ (pow_ne_zero _ (linForm_ne_zero_iff.mpr hℓ₁)) (by
        calc _ = linForm (fun j => (Δps j).coeff (d * M)) * S₀ := by dsimp only [S₀]; ring
          _ = (linForm ℓ₁) ^ (d - 1) * linForm ℓ₂ := hlim_eq)
    have hne : ((d : ℕ) : K) * a ^ (d - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ ha)
    have hcoef_eq : linForm (fun j => (Δps j).coeff (d * M)) =
        linForm (fun j => (a ^ (d - 1) * (d : K))⁻¹ * ℓ₂ j) := by
      have h1 := congrArg (fun p => MvPolynomial.C ((((d : ℕ) : K) * a ^ (d - 1))⁻¹) * p) hcancel
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h1
      rw [h1]; unfold linForm; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← map_mul, mul_comm (a ^ (d - 1))]
    exact fun j => by simpa [Δps] using congrFun (linForm_injective hcoef_eq) j

/-- The exceptional 3-variable family `α X_0^d + X_0^(d - 2) X_1 X_2` arising in the `Theorem 33`
local border-rank-`3` classification (`d ≥ 3`). -/
noncomputable def exceptionalForm {K : Type} [CommSemiring K] (α : K) (d : Nat) :
    MvPolynomial (Fin 3) K :=
  MvPolynomial.C α * (MvPolynomial.X (0 : Fin 3)) ^ d +
    (MvPolynomial.X (0 : Fin 3)) ^ (d - 2) * MvPolynomial.X 1 * MvPolynomial.X 2

private theorem coeff_exceptionalForm {K : Type} [Field K] (α : K) (d : Nat) (μ : Fin 3 →₀ Nat) :
    (exceptionalForm α d).coeff μ =
      (if Finsupp.single (0 : Fin 3) d = μ then α else 0) +
      (if Finsupp.single (0 : Fin 3) (d - 2) + Finsupp.single 1 1 + Finsupp.single 2 1 = μ
        then 1 else 0) := by
  unfold exceptionalForm
  rw [coeff_add_apply, X_pow_eq_monomial 0 d, X_pow_eq_monomial 0 (d - 2),
    show (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K) =
      MvPolynomial.monomial (Finsupp.single 1 1) 1 from rfl,
    show (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K) =
      MvPolynomial.monomial (Finsupp.single 2 1) 1 from rfl,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  simp only [mul_ite, mul_one, mul_zero]

/-- **Second-Partial-Derivative Dimension Jump at `d = 3` (`dim(T_2 · f) = 3 < 4`):**
At `d = 3`, every second-order partial derivative of `α X_0^3 + X_0 X_1 X_2` lies in the
`3`-dimensional linear span of `{X_0, X_1, X_2}` (so `pdDimEq K 2 (exceptionalForm α 3) = 3 < 4`,
directly showing that the `dim(T_2 · f) ≥ 4` argument applies only to `d ≥ 4`). -/
theorem pdDimEq_exceptionalForm_cubic {K : Type} [Field K] [CharZero K] (α : K) :
    pdDimEq K 2 (exceptionalForm α 3) = 3 := by
  classical
  let f : MvPolynomial (Fin 3) K := exceptionalForm α 3
  have hp0 : MvPolynomial.pderiv (0 : Fin 3) f =
      MvPolynomial.C (3 * α) * (MvPolynomial.X 0) ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2 := by
    simp only [f, exceptionalForm, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow, smul_eq_mul, map_mul, map_ofNat]
    norm_num; ring
  have hp1 : MvPolynomial.pderiv (1 : Fin 3) f = MvPolynomial.X 0 * MvPolynomial.X 2 := by
    simp only [f, exceptionalForm, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow, smul_eq_mul]
    norm_num; ring
  have hp2 : MvPolynomial.pderiv (2 : Fin 3) f = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    simp only [f, exceptionalForm, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow, smul_eq_mul]
    norm_num
  let W : Submodule K (MvPolynomial (Fin 3) K) :=
    Submodule.span K (Set.range (fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) K)))
  have hX_mem : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) K) ∈ W := fun i =>
    Submodule.subset_span ⟨i, rfl⟩
  have hle : pdSpaceEq K 2 f ≤ W := by
    rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨idx, rfl⟩
    change MvPolynomial.pderiv (idx 0) (MvPolynomial.pderiv (idx 1) f) ∈ W
    have hi0 : idx 0 = 0 ∨ idx 0 = 1 ∨ idx 0 = 2 := by omega
    have hi1 : idx 1 = 0 ∨ idx 1 = 1 ∨ idx 1 = 2 := by omega
    rcases hi1 with h1 | h1 | h1 <;> rw [h1]
    · rw [hp0]
      rcases hi0 with h0 | h0 | h0 <;> rw [h0]
      · have heq : MvPolynomial.pderiv (0 : Fin 3)
            (MvPolynomial.C (3 * α) * (MvPolynomial.X 0) ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2) =
            (6 * α) • MvPolynomial.X (0 : Fin 3) := by
          simp only [map_add, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
            MvPolynomial.pderiv_pow, smul_eq_mul, MvPolynomial.smul_eq_C_mul]
          simp only [map_mul, map_ofNat]; norm_num; ring
        rw [heq]; exact Submodule.smul_mem W _ (hX_mem 0)
      · have heq : MvPolynomial.pderiv (1 : Fin 3)
            (MvPolynomial.C (3 * α) * (MvPolynomial.X 0) ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2) =
            MvPolynomial.X (2 : Fin 3) := by
          simp [Derivation.leibniz, MvPolynomial.pderiv_X]
        rw [heq]; exact hX_mem 2
      · have heq : MvPolynomial.pderiv (2 : Fin 3)
            (MvPolynomial.C (3 * α) * (MvPolynomial.X 0) ^ 2 + MvPolynomial.X 1 * MvPolynomial.X 2) =
            MvPolynomial.X (1 : Fin 3) := by
          simp [Derivation.leibniz, MvPolynomial.pderiv_X]
        rw [heq]; exact hX_mem 1
    · rw [hp1]
      rcases hi0 with h0 | h0 | h0 <;> rw [h0]
      · simpa [Derivation.leibniz, MvPolynomial.pderiv_X] using hX_mem 2
      · simp [Derivation.leibniz, MvPolynomial.pderiv_X]
      · simpa [Derivation.leibniz, MvPolynomial.pderiv_X] using hX_mem 0
    · rw [hp2]
      rcases hi0 with h0 | h0 | h0 <;> rw [h0]
      · simpa [Derivation.leibniz, MvPolynomial.pderiv_X] using hX_mem 1
      · simpa [Derivation.leibniz, MvPolynomial.pderiv_X] using hX_mem 0
      · simp [Derivation.leibniz, MvPolynomial.pderiv_X]
  have hge : W ≤ pdSpaceEq K 2 f := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i
    · have hmem : tuplePDeriv ![1, 2] f ∈ pdSpaceEq K 2 f := Submodule.subset_span ⟨![1, 2], rfl⟩
      have heq : tuplePDeriv ![1, 2] f = MvPolynomial.X (0 : Fin 3) := by
        change MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f) = _
        rw [hp2]; simp [Derivation.leibniz, MvPolynomial.pderiv_X]
      rwa [heq] at hmem
    · have hmem : tuplePDeriv ![0, 2] f ∈ pdSpaceEq K 2 f := Submodule.subset_span ⟨![0, 2], rfl⟩
      have heq : tuplePDeriv ![0, 2] f = MvPolynomial.X (1 : Fin 3) := by
        change MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f) = _
        rw [hp2]; simp [Derivation.leibniz, MvPolynomial.pderiv_X]
      rwa [heq] at hmem
    · have hmem : tuplePDeriv ![0, 1] f ∈ pdSpaceEq K 2 f := Submodule.subset_span ⟨![0, 1], rfl⟩
      have heq : tuplePDeriv ![0, 1] f = MvPolynomial.X (2 : Fin 3) := by
        change MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f) = _
        rw [hp1]; simp [Derivation.leibniz, MvPolynomial.pderiv_X]
      rwa [heq] at hmem
  have hli : LinearIndependent K (fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) K)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 3) K => p.coeff (Finsupp.single i 1)) hc
    rw [MvPolynomial.coeff_sum, show (0 : MvPolynomial (Fin 3) K).coeff (Finsupp.single i 1) = 0 by simp,
      Finset.sum_eq_single i] at hcoeff
    · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_X] using hcoeff
    · intro j _ hji
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h => by
        have := congrArg (fun f => f j) h; simp [hji] at this
      simp [MvPolynomial.coeff_X, hne]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  unfold pdDimEq; rw [le_antisymm hle hge, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Second-Partial-Derivative Dimension for `d ≥ 4` (`dim(T_2 · f) ≥ 4`):**
For every `4 ≤ d` and every `α : K`, `exceptionalForm α d` has `4` linearly independent second
partial derivatives (`∂_1 ∂_2`, `∂_0 ∂_2`, `∂_0 ∂_1`, `∂_0^2`), so `4 ≤ pdDimEq K 2 (exceptionalForm α d)`. -/
theorem pdDimEq_exceptionalForm_ge_four {K : Type} [Field K] [CharZero K] (α : K) {d : Nat}
    (hd : 4 ≤ d) :
    4 ≤ pdDimEq K 2 (exceptionalForm α d) := by
  let f : MvPolynomial (Fin 3) K := exceptionalForm α d
  let g : Fin 4 → MvPolynomial (Fin 3) K :=
    ![tuplePDeriv ![1, 2] f, tuplePDeriv ![0, 2] f, tuplePDeriv ![0, 1] f, tuplePDeriv ![0, 0] f]
  have hmem : ∀ a : Fin 4, g a ∈ pdSpaceEq K 2 f := fun a => by
    fin_cases a <;> exact Submodule.subset_span ⟨_, rfl⟩
  let μ0 : Fin 3 →₀ Nat := Finsupp.single 0 (d - 2)
  let μ1 : Fin 3 →₀ Nat := Finsupp.single 0 (d - 3) + Finsupp.single 1 1
  let μ2 : Fin 3 →₀ Nat := Finsupp.single 0 (d - 3) + Finsupp.single 2 1
  let μ3 : Fin 3 →₀ Nat := Finsupp.single 0 (d - 4) + Finsupp.single 1 1 + Finsupp.single 2 1
  have hmon0 : g 0 = MvPolynomial.monomial μ0 (1 : K) := by
    have hg0 : g 0 = (MvPolynomial.X (0 : Fin 3)) ^ (d - 2) := by
      change MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f) = _
      simp only [f, exceptionalForm, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow, smul_eq_mul]; norm_num
    rw [hg0, X_pow_eq_monomial 0 (d - 2)]
  have hmon1 : g 1 = MvPolynomial.monomial μ1 ((d - 2 : ℕ) : K) := by
    have hg1 : g 1 = MvPolynomial.C ((d - 2 : ℕ) : K) * (MvPolynomial.X (0 : Fin 3)) ^ (d - 3) *
        MvPolynomial.X 1 := by
      change MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3) f) = _
      have hsub : d - 2 - 1 = d - 3 := by omega
      simp only [f, exceptionalForm, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow, smul_eq_mul, hsub]; norm_num; ring
    rw [hg1, X_pow_eq_monomial 0 (d - 3),
      show (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K) =
        MvPolynomial.monomial (Finsupp.single 1 1) 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
  have hmon2 : g 2 = MvPolynomial.monomial μ2 ((d - 2 : ℕ) : K) := by
    have hg2 : g 2 = MvPolynomial.C ((d - 2 : ℕ) : K) * (MvPolynomial.X (0 : Fin 3)) ^ (d - 3) *
        MvPolynomial.X 2 := by
      change MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3) f) = _
      have hsub : d - 2 - 1 = d - 3 := by omega
      simp only [f, exceptionalForm, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow, smul_eq_mul, hsub]; norm_num; ring
    rw [hg2, X_pow_eq_monomial 0 (d - 3),
      show (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K) =
        MvPolynomial.monomial (Finsupp.single 2 1) 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
  have hmon3 : g 3 = MvPolynomial.monomial μ0 (((d : ℕ) : K) * ((d - 1 : ℕ) : K) * α) +
      MvPolynomial.monomial μ3 (((d - 2 : ℕ) : K) * ((d - 3 : ℕ) : K)) := by
    have hg3 : g 3 = MvPolynomial.C (((d : ℕ) : K) * ((d - 1 : ℕ) : K) * α) *
          (MvPolynomial.X (0 : Fin 3)) ^ (d - 2) +
        MvPolynomial.C (((d - 2 : ℕ) : K) * ((d - 3 : ℕ) : K)) *
          (MvPolynomial.X (0 : Fin 3)) ^ (d - 4) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
      change MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (0 : Fin 3) f) = _
      have h1 : d - 1 - 1 = d - 2 := by omega
      have h2 : d - 2 - 1 = d - 3 := by omega
      have h3 : d - 3 - 1 = d - 4 := by omega
      simp only [f, exceptionalForm, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow, smul_eq_mul, h1, h2, h3, map_mul]
      norm_num; ring
    rw [hg3, X_pow_eq_monomial 0 (d - 2), X_pow_eq_monomial 0 (d - 4),
      show (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) K) =
        MvPolynomial.monomial (Finsupp.single 1 1) 1 from rfl,
      show (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K) =
        MvPolynomial.monomial (Finsupp.single 2 1) 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
  have hli : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hne01 : μ0 ≠ μ1 := fun h => by have := congrArg (fun x => x 1) h; simp [μ0, μ1] at this
    have hne02 : μ0 ≠ μ2 := fun h => by have := congrArg (fun x => x 2) h; simp [μ0, μ2] at this
    have hne03 : μ0 ≠ μ3 := fun h => by have := congrArg (fun x => x 1) h; simp [μ0, μ3] at this
    have hne12 : μ1 ≠ μ2 := fun h => by have := congrArg (fun x => x 1) h; simp [μ1, μ2] at this
    have hne13 : μ1 ≠ μ3 := fun h => by have := congrArg (fun x => x 2) h; simp [μ1, μ3] at this
    have hne23 : μ2 ≠ μ3 := fun h => by have := congrArg (fun x => x 1) h; simp [μ2, μ3] at this
    have hextr : ∀ μ : Fin 3 →₀ Nat,
        c 0 * (g 0).coeff μ + c 1 * (g 1).coeff μ + c 2 * (g 2).coeff μ + c 3 * (g 3).coeff μ = 0 := by
      intro μ
      have h := congrArg (fun p : MvPolynomial (Fin 3) K => p.coeff μ) hc
      rw [Fin.sum_univ_four, coeff_add_apply, coeff_add_apply, coeff_add_apply,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_smul] at h
      simpa [smul_eq_mul] using h
    have hc3 : c 3 = 0 := by
      have h := hextr μ3
      rw [hmon0, hmon1, hmon2, hmon3, coeff_add_apply] at h
      simp only [MvPolynomial.coeff_monomial, hne03, hne13, hne23, ↓reduceIte, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)))
    have hc2 : c 2 = 0 := by
      have h := hextr μ2
      rw [hmon0, hmon1, hmon2, hmon3, coeff_add_apply] at h
      simp only [MvPolynomial.coeff_monomial, hne02, hne12, hne23.symm, ↓reduceIte,
        mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr (by omega))
    have hc1 : c 1 = 0 := by
      have h := hextr μ1
      rw [hmon0, hmon1, hmon2, hmon3, coeff_add_apply] at h
      simp only [MvPolynomial.coeff_monomial, hne01, hne12.symm, hne13.symm, ↓reduceIte,
        mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (Nat.cast_ne_zero.mpr (by omega))
    have hc0 : c 0 = 0 := by
      have h := hextr μ0
      rw [hmon0, hmon1, hmon2, hmon3, hc3] at h
      simp only [MvPolynomial.coeff_monomial, hne01.symm, hne02.symm, ↓reduceIte,
        mul_zero, zero_mul, add_zero, mul_one] at h
      exact h
    intro i; fin_cases i <;> assumption
  simpa using pdDimEq_ge_of_linearIndependent g hmem hli

/-- **Algebraic Rank-1 Obstruction (`not_local_border3_exceptionalForm`):**
For **every** `d ≥ 3` (including `d = 3`, where `dim(T_2 · f) = 3`) and every `α : K`,
`exceptionalForm α d = α X_0^d + X_0^(d - 2) X_1 X_2` has **no** local border-rank-`3`
decomposition based at `[X_0]`. Proved via the exact ring identity
`((c_1 p_1 + c_2 p_2) q_1 - (c_1 q_1 + c_2 q_2) p_1) *`
`((c_1 p_1 + c_2 p_2) q_2 - (c_1 q_1 + c_2 q_2) p_2) = Q_{12}^2 - Q_{11} Q_{22}`. -/
theorem not_local_border3_exceptionalForm {K : Type} [Field K] [CharZero K] (α : K)
    {d : Nat} (hd : 3 ≤ d)
    (D : WeightedBorderDecomp K 3 d (exceptionalForm α d) 3)
    (hloc : IsLocalBorderDecomp D (Pi.single (0 : Fin 3) (1 : K))) : False := by
  obtain ⟨D', hstd⟩ := dgijl_lemma6_standard_coord (0 : Fin 3) D hloc
  obtain ⟨γ, _, hℓ0⟩ := hstd.2 (by omega : 0 < 3)
  have hunit : ∀ k : Fin 3, IsUnit (D'.ℓ k 0) := fun k => by
    obtain ⟨c, hc, hck⟩ := hstd.1.2 k
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0 := congrFun hck 0
    simp only [limitVec, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h0
    rw [h0]; exact IsUnit.mk0 c hc
  have hnorm_k : ∀ k : Fin 3, ∃ (c' : LaurentSeries K) (p q : PowerSeries K),
      PowerSeries.constantCoeff p = 0 ∧ PowerSeries.constantCoeff q = 0 ∧
      MvPolynomial.C (D'.c k) * (psLinForm (D'.ℓ k)) ^ d =
        MvPolynomial.C c' *
          (MvPolynomial.X 0 + MvPolynomial.C (HahnSeries.ofPowerSeries ℤ K p) * MvPolynomial.X 1 +
            MvPolynomial.C (HahnSeries.ofPowerSeries ℤ K q) * MvPolynomial.X 2) ^ d := by
    intro k
    obtain ⟨u, hu⟩ := hunit k
    let uinv : PowerSeries K := (u⁻¹ : (PowerSeries K)ˣ)
    let p : PowerSeries K := uinv * D'.ℓ k 1
    let q : PowerSeries K := uinv * D'.ℓ k 2
    obtain ⟨c, _, hck⟩ := hstd.1.2 k
    have hp0 : PowerSeries.constantCoeff p = 0 := by
      have h1 := congrFun hck 1
      simp only [limitVec, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), mul_zero] at h1
      simp [p, map_mul, h1]
    have hq0 : PowerSeries.constantCoeff q = 0 := by
      have h2 := congrFun hck 2
      simp only [limitVec, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_zero] at h2
      simp [q, map_mul, h2]
    refine ⟨D'.c k * (HahnSeries.ofPowerSeries ℤ K (u : PowerSeries K)) ^ d, p, q, hp0, hq0, ?_⟩
    have hps : psLinForm (D'.ℓ k) =
        MvPolynomial.C (HahnSeries.ofPowerSeries ℤ K (u : PowerSeries K)) *
          (MvPolynomial.X 0 + MvPolynomial.C (HahnSeries.ofPowerSeries ℤ K p) * MvPolynomial.X 1 +
            MvPolynomial.C (HahnSeries.ofPowerSeries ℤ K q) * MvPolynomial.X 2) := by
      unfold psLinForm linForm
      rw [Fin.sum_univ_three]; dsimp only; rw [← hu]
      have hup : HahnSeries.ofPowerSeries ℤ K (u : PowerSeries K) * HahnSeries.ofPowerSeries ℤ K p =
          HahnSeries.ofPowerSeries ℤ K (D'.ℓ k 1) := by
        rw [← map_mul]; congr 1; dsimp only [p, uinv]; rw [← mul_assoc]; simp
      have huq : HahnSeries.ofPowerSeries ℤ K (u : PowerSeries K) * HahnSeries.ofPowerSeries ℤ K q =
          HahnSeries.ofPowerSeries ℤ K (D'.ℓ k 2) := by
        rw [← map_mul]; congr 1; dsimp only [q, uinv]; rw [← mul_assoc]; simp
      simp only [mul_add, ← mul_assoc, ← map_mul, hup, huq]
    rw [hps, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
  obtain ⟨c1, p1, q1, hp1_0, hq1_0, hterm1⟩ := hnorm_k 1
  obtain ⟨c2, p2, q2, hp2_0, hq2_0, hterm2⟩ := hnorm_k 2
  have hterm0 : MvPolynomial.C (D'.c 0) * (psLinForm (D'.ℓ 0)) ^ d =
      MvPolynomial.C (D'.c 0 * (HahnSeries.C γ) ^ d) * (MvPolynomial.X (0 : Fin 3)) ^ d := by
    have hps0 : psLinForm (D'.ℓ 0) = MvPolynomial.C (HahnSeries.C γ) * MvPolynomial.X (0 : Fin 3) := by
      unfold psLinForm linForm
      rw [Fin.sum_univ_three]; dsimp only
      have h0 : D'.ℓ 0 0 = PowerSeries.C γ := by simpa using congrFun hℓ0 0
      have h1 : D'.ℓ 0 1 = 0 := by simpa using congrFun hℓ0 1
      have h2 : D'.ℓ 0 2 = 0 := by simpa using congrFun hℓ0 2
      rw [h0, h1, h2, ofPowerSeries_C_eq]
      simp only [map_zero, zero_mul, add_zero]
    rw [hps0, mul_pow, ← map_pow, ← mul_assoc, ← MvPolynomial.C_mul]
  set P1 : LaurentSeries K := HahnSeries.ofPowerSeries ℤ K p1
  set Q1 : LaurentSeries K := HahnSeries.ofPowerSeries ℤ K q1
  set P2 : LaurentSeries K := HahnSeries.ofPowerSeries ℤ K p2
  set Q2 : LaurentSeries K := HahnSeries.ofPowerSeries ℤ K q2
  have htrinom_mon : ∀ (P Q : LaurentSeries K) (j t : Nat),
      (MvPolynomial.X (0 : Fin 3)) ^ (d - j) *
          ((MvPolynomial.C P * MvPolynomial.X 1) ^ t *
            (MvPolynomial.C Q * MvPolynomial.X 2) ^ (j - t) *
            ((Nat.choose j t : ℕ) : MvPolynomial (Fin 3) (LaurentSeries K))) =
        MvPolynomial.C (P ^ t * Q ^ (j - t) * ((Nat.choose j t : ℕ) : LaurentSeries K)) *
          MvPolynomial.monomial
            (Finsupp.single (0 : Fin 3) (d - j) + Finsupp.single 1 t + Finsupp.single 2 (j - t)) 1 := by
    intro P Q j t
    rw [mul_pow, mul_pow, X_pow_eq_monomial 0 (d - j), X_pow_eq_monomial 1 t,
      X_pow_eq_monomial 2 (j - t), ← map_pow, ← map_pow,
      show ((Nat.choose j t : ℕ) : MvPolynomial (Fin 3) (LaurentSeries K)) =
        MvPolynomial.C ((Nat.choose j t : ℕ) : LaurentSeries K) by rw [map_natCast]]
    calc MvPolynomial.monomial (Finsupp.single (0 : Fin 3) (d - j)) (1 : LaurentSeries K) *
          (MvPolynomial.C (P ^ t) * MvPolynomial.monomial (Finsupp.single 1 t) 1 *
            (MvPolynomial.C (Q ^ (j - t)) * MvPolynomial.monomial (Finsupp.single 2 (j - t)) 1) *
            MvPolynomial.C ((Nat.choose j t : ℕ) : LaurentSeries K))
        = MvPolynomial.C (P ^ t * Q ^ (j - t) * ((Nat.choose j t : ℕ) : LaurentSeries K)) *
          ((MvPolynomial.monomial (Finsupp.single (0 : Fin 3) (d - j)) 1 *
            MvPolynomial.monomial (Finsupp.single 1 t) 1) *
            MvPolynomial.monomial (Finsupp.single 2 (j - t)) 1) := by simp only [map_mul]; ring
      _ = _ := by rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
  have htrinom_coeff : ∀ (P Q : LaurentSeries K) (a b : Nat), a + b ≤ d →
      ((MvPolynomial.X (0 : Fin 3) + MvPolynomial.C P * MvPolynomial.X 1 +
          MvPolynomial.C Q * MvPolynomial.X 2) ^ d).coeff
        (Finsupp.single 0 (d - (a + b)) + Finsupp.single 1 a + Finsupp.single 2 b) =
      (((Nat.choose d (a + b) * Nat.choose (a + b) a : ℕ) : K)) • (P ^ a * Q ^ b) := by
    intro P Q a b hab
    set j₀ := a + b
    set μ := Finsupp.single (0 : Fin 3) (d - j₀) + Finsupp.single 1 a + Finsupp.single 2 b
    have hexp : (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C P * MvPolynomial.X 1 +
        MvPolynomial.C Q * MvPolynomial.X 2) ^ d =
        ∑ j ∈ Finset.range (d + 1),
          ((Nat.choose d j : ℕ) : LaurentSeries K) •
            ((MvPolynomial.X (0 : Fin 3)) ^ (d - j) *
              (MvPolynomial.C P * MvPolynomial.X 1 + MvPolynomial.C Q * MvPolynomial.X 2) ^ j) := by
      rw [add_assoc, add_comm (MvPolynomial.X (0 : Fin 3)), add_pow]
      exact Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.smul_eq_C_mul, map_natCast]; ring
    rw [hexp, MvPolynomial.coeff_sum, Finset.sum_eq_single j₀]
    · rw [MvPolynomial.coeff_smul, smul_eq_mul, add_pow, Finset.mul_sum, MvPolynomial.coeff_sum,
        Finset.sum_eq_single a]
      · rw [htrinom_mon P Q j₀ a, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          show j₀ - a = b by omega]
        simp only [μ, ↓reduceIte, mul_one]
        have hC : (((Nat.choose d (a + b) * Nat.choose (a + b) a : ℕ) : LaurentSeries K)) =
            HahnSeries.single 0 (((Nat.choose d (a + b) * Nat.choose (a + b) a : ℕ) : K)) := by
          rw [← map_natCast (HahnSeries.C : K →+* LaurentSeries K)]; rfl
        have hsmul : ((Nat.choose d (a + b) : ℕ) : LaurentSeries K) *
            (P ^ a * Q ^ b * ((Nat.choose (a + b) a : ℕ) : LaurentSeries K)) =
            (((Nat.choose d (a + b) * Nat.choose (a + b) a : ℕ) : LaurentSeries K)) * (P ^ a * Q ^ b) := by
          rw [Nat.cast_mul]; ring
        dsimp only [j₀]; rw [hsmul, hC]
        ext s; rw [HahnSeries.coeff_single_mul, sub_zero, HahnSeries.coeff_smul, smul_eq_mul]
      · intro t _ hta
        rw [htrinom_mon P Q j₀ t, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 3) (d - j₀) + Finsupp.single 1 t +
            Finsupp.single 2 (j₀ - t) ≠ μ := fun h =>
          hta (by simpa [μ] using congrArg (fun f => f 1) h)
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · intro j hj hjne
      rw [MvPolynomial.coeff_smul, smul_eq_mul, add_pow, Finset.mul_sum, MvPolynomial.coeff_sum]
      have h0 : (∑ t ∈ Finset.range (j + 1),
          ((MvPolynomial.X (0 : Fin 3)) ^ (d - j) *
            ((MvPolynomial.C P * MvPolynomial.X 1) ^ t *
              (MvPolynomial.C Q * MvPolynomial.X 2) ^ (j - t) *
              ((Nat.choose j t : ℕ) : MvPolynomial (Fin 3) (LaurentSeries K)))).coeff μ) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have htle : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [htrinom_mon P Q j t, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 3) (d - j) + Finsupp.single 1 t +
            Finsupp.single 2 (j - t) ≠ μ := fun h => by
          have h1 := congrArg (fun f => f 1) h; have h2 := congrArg (fun f => f 2) h
          simp [μ] at h1 h2; omega
        simp only [hne, ↓reduceIte, mul_zero]
      rw [h0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hF_eq : (∑ k : Fin 3, MvPolynomial.C (D'.c k) * (psLinForm (D'.ℓ k)) ^ d) =
      MvPolynomial.C (D'.c 0 * (HahnSeries.C γ) ^ d) * (MvPolynomial.X (0 : Fin 3)) ^ d +
      MvPolynomial.C c1 * (MvPolynomial.X 0 + MvPolynomial.C P1 * MvPolynomial.X 1 +
        MvPolynomial.C Q1 * MvPolynomial.X 2) ^ d +
      MvPolynomial.C c2 * (MvPolynomial.X 0 + MvPolynomial.C P2 * MvPolynomial.X 1 +
        MvPolynomial.C Q2 * MvPolynomial.X 2) ^ d := by
    rw [Fin.sum_univ_three, hterm0, hterm1, hterm2]
  have hX0d_coeff : ∀ μ : Fin 3 →₀ Nat, μ 1 + μ 2 ≠ 0 →
      ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) (LaurentSeries K)) ^ d).coeff μ = 0 := by
    intro μ hne; rw [X_pow_eq_monomial 0 d, MvPolynomial.coeff_monomial]
    have hne' : Finsupp.single (0 : Fin 3) d ≠ μ := fun heq => hne (by rw [← heq]; simp)
    simp only [hne', ↓reduceIte]
  have hmul_smul : ∀ (a : LaurentSeries K) (k : K) (b : LaurentSeries K),
      a * (k • b) = k • (a * b) := fun a k b => by
    have hC : ∀ x : LaurentSeries K, k • x = HahnSeries.single 0 k * x := fun x => by
      ext s; rw [HahnSeries.coeff_single_mul, sub_zero, HahnSeries.coeff_smul, smul_eq_mul]
    rw [hC b, hC (a * b)]; ring
  have hextract : ∀ (a b : Nat), 1 ≤ a + b → a + b ≤ 2 →
      IsRegularLaurent (c1 * (P1 ^ a * Q1 ^ b) + c2 * (P2 ^ a * Q2 ^ b)) ∧
      (c1 * (P1 ^ a * Q1 ^ b) + c2 * (P2 ^ a * Q2 ^ b)).coeff 0 =
        (((Nat.choose d (a + b) * Nat.choose (a + b) a : ℕ) : K))⁻¹ *
          (exceptionalForm α d).coeff
            (Finsupp.single (0 : Fin 3) (d - (a + b)) + Finsupp.single 1 a + Finsupp.single 2 b) := by
    intro a b hab1 hab2
    let μ := Finsupp.single (0 : Fin 3) (d - (a + b)) + Finsupp.single 1 a + Finsupp.single 2 b
    let s : K := ((Nat.choose d (a + b) * Nat.choose (a + b) a : ℕ) : K)
    have h := D'.hlimit μ
    have hμ12 : μ 1 + μ 2 ≠ 0 := by simp [μ]; omega
    rw [hF_eq, coeff_add_apply, coeff_add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, hX0d_coeff μ hμ12, mul_zero, zero_add,
      htrinom_coeff P1 Q1 a b (by omega), htrinom_coeff P2 Q2 a b (by omega),
      hmul_smul, hmul_smul, ← smul_add] at h
    have hs_ne : s ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
      (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega)))
      (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))))
    refine ⟨fun m hm => ?_, ?_⟩
    · have := h.1 m hm; simp only [HahnSeries.coeff_smul, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hs_ne
    · have := h.2; simp only [HahnSeries.coeff_smul, smul_eq_mul] at this
      rw [← this, inv_mul_cancel_left₀ hs_ne]
  have hex0 : ∀ a b : Nat, 1 ≤ a + b → a + b ≤ 2 → ¬ (a = 1 ∧ b = 1) →
      (exceptionalForm α d).coeff
        (Finsupp.single (0 : Fin 3) (d - (a + b)) + Finsupp.single 1 a + Finsupp.single 2 b) = 0 := by
    intro a b hab1 hab2 hne11
    rw [coeff_exceptionalForm]
    have h1 : Finsupp.single (0 : Fin 3) d ≠
        Finsupp.single 0 (d - (a + b)) + Finsupp.single 1 a + Finsupp.single 2 b := fun e => by
      have ha := congrArg (fun f => f 1) e; have hb := congrArg (fun f => f 2) e
      simp at ha hb; omega
    have h2 : Finsupp.single (0 : Fin 3) (d - 2) + Finsupp.single 1 1 + Finsupp.single 2 1 ≠
        Finsupp.single 0 (d - (a + b)) + Finsupp.single 1 a + Finsupp.single 2 b := fun e => by
      have ha := congrArg (fun f => f 1) e; have hb := congrArg (fun f => f 2) e
      simp at ha hb
      exact hne11 ⟨by omega, by omega⟩
    simp only [h1, h2, ↓reduceIte, add_zero]
  have hAB : IsRegularLaurent (c1 * P1 + c2 * P2) ∧ (c1 * P1 + c2 * P2).coeff 0 = 0 := by
    have h := hextract 1 0 (by omega) (by omega)
    rw [hex0 1 0 (by omega) (by omega) (by omega), mul_zero] at h; simpa using h
  have hCD : IsRegularLaurent (c1 * Q1 + c2 * Q2) ∧ (c1 * Q1 + c2 * Q2).coeff 0 = 0 := by
    have h := hextract 0 1 (by omega) (by omega)
    rw [hex0 0 1 (by omega) (by omega) (by omega), mul_zero] at h; simpa using h
  have hQ11 : IsRegularLaurent (c1 * P1 ^ 2 + c2 * P2 ^ 2) ∧ (c1 * P1 ^ 2 + c2 * P2 ^ 2).coeff 0 = 0 := by
    have h := hextract 2 0 (by omega) (by omega)
    rw [hex0 2 0 (by omega) (by omega) (by omega), mul_zero] at h; simpa using h
  have hQ22 : IsRegularLaurent (c1 * Q1 ^ 2 + c2 * Q2 ^ 2) ∧ (c1 * Q1 ^ 2 + c2 * Q2 ^ 2).coeff 0 = 0 := by
    have h := hextract 0 2 (by omega) (by omega)
    rw [hex0 0 2 (by omega) (by omega) (by omega), mul_zero] at h; simpa using h
  have hQ12 : IsRegularLaurent (c1 * (P1 * Q1) + c2 * (P2 * Q2)) ∧
      (c1 * (P1 * Q1) + c2 * (P2 * Q2)).coeff 0 = (((Nat.choose d 2 * 2 : ℕ) : K))⁻¹ := by
    have h := hextract 1 1 (by omega) (by omega)
    have hex1 : (exceptionalForm α d).coeff
        (Finsupp.single (0 : Fin 3) (d - (1 + 1)) + Finsupp.single 1 1 + Finsupp.single 2 1) = 1 := by
      rw [coeff_exceptionalForm]
      have h1 : Finsupp.single (0 : Fin 3) d ≠
          Finsupp.single 0 (d - (1 + 1)) + Finsupp.single 1 1 + Finsupp.single 2 1 := fun e => by
        have := congrArg (fun f => f 1) e; simp at this
      simp only [h1, ↓reduceIte, zero_add]
    rw [hex1, mul_one] at h; simpa using h
  have hid : ((c1 * P1 + c2 * P2) * Q1 - (c1 * Q1 + c2 * Q2) * P1) *
      ((c1 * P1 + c2 * P2) * Q2 - (c1 * Q1 + c2 * Q2) * P2) =
      (c1 * (P1 * Q1) + c2 * (P2 * Q2)) ^ 2 -
      (c1 * P1 ^ 2 + c2 * P2 ^ 2) * (c1 * Q1 ^ 2 + c2 * Q2 ^ 2) := by ring
  have hL1_reg : IsRegularLaurent ((c1 * P1 + c2 * P2) * Q1 - (c1 * Q1 + c2 * Q2) * P1) :=
    isRegularLaurent_sub (isRegularLaurent_mul hAB.1 (isRegularLaurent_ofPowerSeries q1))
      (isRegularLaurent_mul hCD.1 (isRegularLaurent_ofPowerSeries p1))
  have hL2_reg : IsRegularLaurent ((c1 * P1 + c2 * P2) * Q2 - (c1 * Q1 + c2 * Q2) * P2) :=
    isRegularLaurent_sub (isRegularLaurent_mul hAB.1 (isRegularLaurent_ofPowerSeries q2))
      (isRegularLaurent_mul hCD.1 (isRegularLaurent_ofPowerSeries p2))
  have hL0 : (((c1 * P1 + c2 * P2) * Q1 - (c1 * Q1 + c2 * Q2) * P1) *
      ((c1 * P1 + c2 * P2) * Q2 - (c1 * Q1 + c2 * Q2) * P2)).coeff 0 = 0 := by
    rw [coeff_zero_mul_of_isRegular hL1_reg hL2_reg, HahnSeries.coeff_sub,
      coeff_zero_mul_of_isRegular hAB.1 (isRegularLaurent_ofPowerSeries q1),
      coeff_zero_mul_of_isRegular hCD.1 (isRegularLaurent_ofPowerSeries p1),
      hAB.2, hCD.2, zero_mul, zero_mul, sub_self, zero_mul]
  have hR0 : ((c1 * (P1 * Q1) + c2 * (P2 * Q2)) ^ 2 -
      (c1 * P1 ^ 2 + c2 * P2 ^ 2) * (c1 * Q1 ^ 2 + c2 * Q2 ^ 2)).coeff 0 =
      ((((Nat.choose d 2 * 2 : ℕ) : K))⁻¹) ^ 2 := by
    rw [sq, HahnSeries.coeff_sub, coeff_zero_mul_of_isRegular hQ12.1 hQ12.1,
      coeff_zero_mul_of_isRegular hQ11.1 hQ22.1, hQ12.2, hQ11.2, hQ22.2, zero_mul, sub_zero, sq]
  rw [hid, hR0] at hL0
  have hd_ne : (((Nat.choose d 2 * 2 : ℕ) : K)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))) (by omega))
  exact pow_ne_zero 2 (inv_ne_zero hd_ne) hL0

/-- **Cubic Hessian Minor Obstruction (`no_cubic_dirDeriv_square_of_exceptionalForm`):**
Over `[Field K] [CharZero K]`, for any `α : K`, no nonzero direction `w : Fin 3 → K` produces a
rank-`≤ 1` quadratic form `dirDeriv w (exceptionalForm α 3) = C c * (linForm u)^2`. -/
theorem no_cubic_dirDeriv_square_of_exceptionalForm {K : Type} [Field K] [CharZero K] (α : K)
    {w : Fin 3 → K} (hw : w ≠ 0) (c : K) (u : Fin 3 → K)
    (heq : dirDeriv w (exceptionalForm α 3) = MvPolynomial.C c * (linForm u) ^ 2) : False := by
  have hsq_hess : ∀ i j : Fin 3,
      (MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.C c * (linForm u) ^ 2))).coeff 0 =
        2 * c * u i * u j := fun i j => by
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
      pderiv_linForm_pow, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero,
      smul_eq_mul, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
      show MvPolynomial.pderiv i (linForm u ^ (2 - 1)) = MvPolynomial.C (u i) by
        rw [show 2 - 1 = 1 by decide, pow_one]
        have h := pderiv_linForm_pow (R := K) i u 1
        simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at h
        exact h]
    rw [← map_mul, ← map_mul, MvPolynomial.coeff_C]
    simp only [↓reduceIte, Nat.cast_ofNat]; ring
  have hf_dir : dirDeriv w (exceptionalForm α 3) =
      MvPolynomial.C (3 * α * w 0) * (MvPolynomial.X 0) ^ 2 +
      MvPolynomial.C (w 0) * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.C (w 1) * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C (w 2) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [dirDeriv_apply, Fin.sum_univ_three]
    simp only [exceptionalForm, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
      map_mul, map_ofNat]
    norm_num; ring
  have hH11 : (MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3)
      (dirDeriv w (exceptionalForm α 3)))).coeff 0 = 0 := by
    rw [hf_dir]; simp [Derivation.leibniz, MvPolynomial.pderiv_X]
  have hH22 : (MvPolynomial.pderiv (2 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3)
      (dirDeriv w (exceptionalForm α 3)))).coeff 0 = 0 := by
    rw [hf_dir]; simp [Derivation.leibniz, MvPolynomial.pderiv_X]
  have hH12 : (MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3)
      (dirDeriv w (exceptionalForm α 3)))).coeff 0 = w 0 := by
    rw [hf_dir]; simp [Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.coeff_C]
  have hH01 : (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (1 : Fin 3)
      (dirDeriv w (exceptionalForm α 3)))).coeff 0 = w 2 := by
    rw [hf_dir]; simp [Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.coeff_C]
  have hH02 : (MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.pderiv (2 : Fin 3)
      (dirDeriv w (exceptionalForm α 3)))).coeff 0 = w 1 := by
    rw [hf_dir]; simp [Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.coeff_C]
  rw [heq, hsq_hess] at hH11 hH22 hH12 hH01 hH02
  have hw0 : w 0 = 0 := eq_zero_of_pow_eq_zero (by
    calc w 0 ^ 2 = (2 * c * u 1 * u 1) * (2 * c * u 2 * u 2) := by rw [← hH12]; ring
      _ = 0 := by rw [hH11, zero_mul])
  have hw1 : w 1 = 0 := eq_zero_of_pow_eq_zero (by
    calc w 1 ^ 2 = (2 * c * u 0 * u 0) * (2 * c * u 2 * u 2) := by rw [← hH02]; ring
      _ = 0 := by rw [hH22, mul_zero])
  have hw2 : w 2 = 0 := eq_zero_of_pow_eq_zero (by
    calc w 2 ^ 2 = (2 * c * u 0 * u 0) * (2 * c * u 1 * u 1) := by rw [← hH01]; ring
      _ = 0 := by rw [hH11, mul_zero])
  exact hw (funext fun i => by fin_cases i <;> assumption)

/-- **Global Border-Rank-`3` Impossibility for `α X_0^d + X_0^(d - 2) X_1 X_2` (`d ≥ 3`):**
For every `3 ≤ d` and every `α : K` over `[Field K] [CharZero K]`,
`¬ HasWeightedBorderRankLe K 3 d (exceptionalForm α d) 3`.
For `d ≥ 4`, this follows from `pdDimEq_exceptionalForm_ge_four` and `pdDimEq_le_of_borderRank`;
for `d = 3` (where `pdDimEq = 3`), it follows from Lemma 10 GAD splitting combined with
`no_cubic_dirDeriv_square_of_exceptionalForm` (for `m ≥ 2` or `r_0 ≤ 2`) and
`not_local_border3_exceptionalForm` (for the local `m = 1, r_0 = 3` case). -/
theorem not_borderRank3_exceptionalForm {K : Type} [Field K] [CharZero K] (α : K)
    {d : Nat} (hd : 3 ≤ d) :
    ¬ HasWeightedBorderRankLe K 3 d (exceptionalForm α d) 3 := by
  by_cases hd4 : 4 ≤ d
  · intro hbr
    have hle := pdDimEq_le_of_borderRank (k := 2) hbr
    have hge := pdDimEq_exceptionalForm_ge_four (K := K) α hd4
    omega
  · have hd3 : d = 3 := by omega
    subst hd3
    rintro ⟨D⟩
    have hf_hom : (exceptionalForm α 3).IsHomogeneous 3 := by
      have h1 : (MvPolynomial.C α * (MvPolynomial.X (0 : Fin 3)) ^ 3).IsHomogeneous 3 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) α).mul
          ((MvPolynomial.isHomogeneous_X K (0 : Fin 3)).pow 3)
      have h2 : ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ 1 *
          MvPolynomial.X 1 * MvPolynomial.X 2).IsHomogeneous 3 := by
        have ha := ((MvPolynomial.isHomogeneous_X K (0 : Fin 3)).pow 1).mul (MvPolynomial.isHomogeneous_X K 1)
        simpa using ha.mul (MvPolynomial.isHomogeneous_X K 2)
      exact h1.add h2
    obtain ⟨G, hsum_le, _, hloc⟩ := dgijl_lemma10_gad_split_of_le (by omega : 1 ≤ 3) (by omega) hf_hom D
    have hdir_lin : ∀ (w u : Fin 3 → K), dirDeriv w (linForm u) = MvPolynomial.C (∑ i : Fin 3, w i * u i) := by
      intro w u; rw [dirDeriv_apply]
      have hp : ∀ i : Fin 3, MvPolynomial.pderiv i (linForm u) = MvPolynomial.C (u i) := fun i => by
        have h := pderiv_linForm_pow (R := K) i u 1
        simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at h
        exact h
      simp only [hp, MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_sum]
    have hdir_pow : ∀ (w u : Fin 3 → K) (k : Nat),
        dirDeriv w ((linForm u) ^ k) =
          MvPolynomial.C (((k : ℕ) : K) * ∑ i : Fin 3, w i * u i) * (linForm u) ^ (k - 1) := by
      intro w u k; rw [dirDeriv_apply]
      simp only [pderiv_linForm_pow, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
      rw [← Finset.sum_mul, ← map_sum]; congr 2
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hex_orth2 : ∀ (u v : Fin 3 → K), ∃ w : Fin 3 → K, w ≠ 0 ∧
        (∑ i : Fin 3, w i * u i) = 0 ∧ (∑ i : Fin 3, w i * v i) = 0 := by
      intro u v
      let w0 : Fin 3 → K := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
      by_cases hw0 : w0 ≠ 0
      · exact ⟨w0, hw0, by simp [w0, Fin.sum_univ_three]; ring, by simp [w0, Fin.sum_univ_three]; ring⟩
      · push Not at hw0
        by_cases hu0 : u = 0
        · subst hu0
          by_cases hv0 : v 0 = 0
          · exact ⟨![1, 0, 0], fun h => by have := congrFun h 0; simp at this, by simp,
              by simp [Fin.sum_univ_three, hv0]⟩
          · exact ⟨![-v 1, v 0, 0], fun h => by have := congrFun h 1; simp [hv0] at this, by simp,
              by simp [Fin.sum_univ_three]; ring⟩
        · have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, u i₀ ≠ 0 := by
            by_contra hall; apply hu0; funext i; by_contra h; exact hall ⟨i, h⟩
          have hprop : ∀ j : Fin 3, u i₀ * v j = v i₀ * u j := fun j => by
            have h0 := congrFun hw0 0; have h1 := congrFun hw0 1; have h2 := congrFun hw0 2
            simp only [w0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Pi.zero_apply] at h0 h1 h2
            fin_cases i₀ <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
            · ring
            · linear_combination h2
            · linear_combination -h1
            · linear_combination -h2
            · ring
            · linear_combination h0
            · linear_combination h1
            · linear_combination -h0
            · ring
          have horth_u : ∃ w : Fin 3 → K, w ≠ 0 ∧ (∑ i : Fin 3, w i * u i) = 0 := by
            fin_cases i₀ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi₀
            · exact ⟨![-u 1, u 0, 0], fun h => by have := congrFun h 1; simp [hi₀] at this,
                by simp [Fin.sum_univ_three]; ring⟩
            · exact ⟨![u 1, -u 0, 0], fun h => by have := congrFun h 0; simp [hi₀] at this,
                by simp [Fin.sum_univ_three]; ring⟩
            · exact ⟨![u 2, 0, -u 0], fun h => by have := congrFun h 0; simp [hi₀] at this,
                by simp [Fin.sum_univ_three]; ring⟩
          rcases horth_u with ⟨w, hwne, hwu⟩
          refine ⟨w, hwne, hwu, (mul_eq_zero.mp ?_).resolve_left hi₀⟩
          rw [Finset.mul_sum]
          have hsw : ∑ i : Fin 3, u i₀ * (w i * v i) = v i₀ * ∑ i : Fin 3, w i * u i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by have := hprop i; linear_combination w i * this
          rw [hsw, hwu, mul_zero]
    have hterm_dir : ∀ (w : Fin 3 → K) (k : Fin G.m), (∑ i : Fin 3, w i * G.ℓ k i) = 0 →
        (G.r k = 1 → dirDeriv w ((linForm (G.ℓ k)) ^ (3 - (G.r k - 1)) * G.g k) = 0) ∧
        (G.r k = 2 → ∃ c : K, dirDeriv w ((linForm (G.ℓ k)) ^ (3 - (G.r k - 1)) * G.g k) =
          MvPolynomial.C c * (linForm (G.ℓ k)) ^ 2) := fun w k hwk => by
      constructor
      · intro hr1
        obtain ⟨c, hc⟩ := eq_C_of_isHomogeneous_zero (by have := G.hg_hom k; rw [hr1] at this; exact this)
        rw [hr1, Nat.sub_self, Nat.sub_zero, hc, Derivation.leibniz,
          show dirDeriv w (MvPolynomial.C c) = 0 by simp, smul_zero, zero_add,
          smul_eq_mul, hdir_pow, hwk, mul_zero, map_zero, zero_mul, mul_zero]
      · intro hr2
        obtain ⟨u, hu⟩ := eq_linForm_of_isHomogeneous_one (by have := G.hg_hom k; rw [hr2] at this; exact this)
        refine ⟨∑ i : Fin 3, w i * u i, ?_⟩
        rw [hr2, hu, show 3 - (2 - 1) = 2 by decide, Derivation.leibniz,
          hdir_pow, hwk, mul_zero, map_zero, zero_mul, smul_zero, add_zero, smul_eq_mul,
          hdir_lin, mul_comm]
    have hm_le : G.m ≤ 3 := by
      have h1 : G.m = ∑ _ : Fin G.m, 1 := by simp
      have h2 : ∑ _ : Fin G.m, 1 ≤ ∑ k : Fin G.m, G.r k := Finset.sum_le_sum fun k _ => G.hr_pos k
      omega
    have hm_cases : G.m = 0 ∨ G.m = 1 ∨ G.m = 2 ∨ G.m = 3 := by omega
    rcases hm_cases with hm0 | hm1 | hm2 | hm3
    · have hf0 : exceptionalForm α 3 = 0 := by rw [G.heq, fin_sum_of_eq_zero hm0]
      have h1 := congrArg (MvPolynomial.eval (![1, 1, 1] : Fin 3 → K)) hf0
      have h2 := congrArg (MvPolynomial.eval (![1, 1, -1] : Fin 3 → K)) hf0
      simp [exceptionalForm] at h1 h2
      exact (by norm_num : (2 : K) ≠ 0) (by linear_combination h1 - h2)
    · let k0 : Fin G.m := ⟨0, by omega⟩
      have hf1 : exceptionalForm α 3 = (linForm (G.ℓ k0)) ^ (3 - (G.r k0 - 1)) * G.g k0 := by
        conv_lhs => rw [G.heq, fin_sum_of_eq_one hm1]
      have hr0_le : G.r k0 ≤ 3 := by rw [fin_sum_of_eq_one hm1] at hsum_le; exact hsum_le
      have hr0_pos : 1 ≤ G.r k0 := G.hr_pos k0
      by_cases hr3 : G.r k0 = 3
      · obtain ⟨Dk0, hloc0⟩ := hloc k0
        let D0' : WeightedBorderDecomp K 3 3 (exceptionalForm α 3) (G.r k0) :=
          ⟨Dk0.c, Dk0.ℓ, Dk0.hnonzero, Eq.mp (congrArg (HasLaurentLimit _) hf1.symm) Dk0.hlimit⟩
        have hloc_ex : ∀ r' : Nat, r' = 3 →
            ∀ D' : WeightedBorderDecomp K 3 3 (exceptionalForm α 3) r',
              IsLocalBorderDecomp D' (G.ℓ k0) →
              ∃ D0 : WeightedBorderDecomp K 3 3 (exceptionalForm α 3) 3,
                IsLocalBorderDecomp D0 (G.ℓ k0) := by
          rintro _ rfl D0 h; exact ⟨D0, h⟩
        obtain ⟨D0, hloc_D0⟩ := hloc_ex (G.r k0) hr3 D0' hloc0
        set v := G.ℓ k0
        have hv_ne : v ≠ 0 := G.hℓ_ne k0
        have hdvd : linForm v ∣ exceptionalForm α 3 :=
          ⟨G.g k0, by
            calc exceptionalForm α 3 = (linForm (G.ℓ k0)) ^ (3 - (G.r k0 - 1)) * G.g k0 := hf1
              _ = linForm v * G.g k0 := by rw [hr3]; simp [v]⟩
        have hperm_contra : ∀ (i₀ : Fin 3),
            LinearProportional v (Pi.single i₀ (1 : K)) → (i₀ = 0 ∨ α = 0) → False := by
          intro i₀ hprop hcase
          have hloc_e : IsLocalBorderDecomp D0 (Pi.single i₀ (1 : K)) :=
            ⟨fun h => by have := congrFun h i₀; simp at this,
              fun k => linearProportional_trans (hloc_D0.2 k) hprop⟩
          by_cases hi0 : i₀ = 0
          · subst hi0; exact not_local_border3_exceptionalForm α (by omega) D0 hloc_e
          · have hα0 : α = 0 := hcase.resolve_left hi0
            subst hα0
            let sw : Fin 3 → Fin 3 → K := fun i j => if j = Equiv.swap (0 : Fin 3) i₀ i then 1 else 0
            have hsw_inv : ∀ u : Fin 3 → K, (fun j => ∑ k, (∑ i, u i * sw i k) * sw k j) = u := by
              intro u; funext j
              fin_cases i₀ <;> fin_cases j <;>
                simp [sw, Equiv.swap_apply_def, Fin.sum_univ_three]
            obtain ⟨Ds, _, _, hlim_s⟩ := transport_weightedBorderDecomp_linSubst sw sw hsw_inv D0
            have hfix : linSubst sw (exceptionalForm (0 : K) 3) = exceptionalForm (0 : K) 3 := by
              simp only [exceptionalForm, map_zero, zero_mul, zero_add, show 3 - 2 = 1 by decide,
                pow_one, map_mul, linSubst, MvPolynomial.aeval_X]
              fin_cases i₀
              · exact absurd rfl hi0
              · have h0 : linForm (sw 0) = MvPolynomial.X (1 : Fin 3) := by simp [linForm, sw]
                have h1 : linForm (sw 1) = MvPolynomial.X (0 : Fin 3) := by simp [linForm, sw]
                have h2 : linForm (sw 2) = MvPolynomial.X (2 : Fin 3) := by
                  simp [linForm, sw, Equiv.swap_apply_def]
                rw [h0, h1, h2]; ring
              · have h0 : linForm (sw 0) = MvPolynomial.X (2 : Fin 3) := by simp [linForm, sw]
                have h1 : linForm (sw 1) = MvPolynomial.X (1 : Fin 3) := by
                  simp [linForm, sw, Equiv.swap_apply_def]
                have h2 : linForm (sw 2) = MvPolynomial.X (0 : Fin 3) := by simp [linForm, sw]
                rw [h0, h1, h2]; ring
            let Ds' : WeightedBorderDecomp K 3 3 (exceptionalForm (0 : K) 3) 3 :=
              ⟨Ds.c, Ds.ℓ, Ds.hnonzero, Eq.mp (congrArg (HasLaurentLimit _) hfix) Ds.hlimit⟩
            have hloc_s : IsLocalBorderDecomp Ds' (Pi.single (0 : Fin 3) (1 : K)) := by
              refine ⟨fun h => by have := congrFun h 0; simp at this, fun k => ?_⟩
              obtain ⟨c, hc, hck⟩ := hloc_e.2 k
              refine ⟨c, hc, ?_⟩
              change limitVec (Ds.ℓ k) = c • Pi.single 0 1
              rw [hlim_s k, hck]
              funext j; fin_cases i₀ <;> fin_cases j <;>
                simp [sw, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
            exact not_local_border3_exceptionalForm (0 : K) (by omega) Ds' hloc_s
        have hkill_eval : ∀ x : Fin 3 → K, (∑ i : Fin 3, v i * x i) = 0 →
            α * x 0 ^ 3 + x 0 * x 1 * x 2 = 0 := fun x hx => by
          rcases hdvd with ⟨q, hq⟩
          have hev := congrArg (MvPolynomial.eval x) hq
          rw [MvPolynomial.eval_mul, eval_linForm, hx, zero_mul] at hev
          simpa [exceptionalForm] using hev
        by_cases hv1 : v 1 = 0
        · by_cases hv2 : v 2 = 0
          · have hv0 : v 0 ≠ 0 := fun h => hv_ne (funext fun i => by fin_cases i <;> assumption)
            exact hperm_contra 0 ⟨v 0, hv0, funext fun i => by fin_cases i <;> simp [hv1, hv2]⟩ (Or.inl rfl)
          · have hA := hkill_eval ![1, 1, -v 0 / v 2] (by simp [Fin.sum_univ_three, hv1]; field_simp [hv2]; ring)
            have hB := hkill_eval ![1, -1, -v 0 / v 2] (by simp [Fin.sum_univ_three, hv1]; field_simp [hv2]; ring)
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hA hB
            have hα0 : α = 0 := (mul_eq_zero.mp (by linear_combination hA + hB : (2 : K) * α = 0)).resolve_left
              (by norm_num)
            have hv0 : v 0 = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp
              ((mul_eq_zero.mp (by linear_combination hA - hB : (2 : K) * (-v 0 / v 2) = 0)).resolve_left
                (by norm_num))).resolve_right hv2)
            exact hperm_contra 2 ⟨v 2, hv2, funext fun i => by fin_cases i <;> simp [hv0, hv1]⟩ (Or.inr hα0)
        · have h0 := hkill_eval ![1, -v 0 / v 1, 0] (by simp [Fin.sum_univ_three]; field_simp [hv1]; ring)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            one_pow, mul_one, mul_zero, add_zero] at h0
          have hP := hkill_eval ![1, -(v 0 + v 2) / v 1, 1] (by simp [Fin.sum_univ_three]; field_simp [hv1]; ring)
          have hM := hkill_eval ![1, -(v 0 - v 2) / v 1, -1] (by simp [Fin.sum_univ_three]; field_simp [hv1]; ring)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            h0, zero_mul, one_mul, zero_add] at hP hM
          have hv0 : v 0 = 0 := by
            have hdiff : (-(v 0 + v 2) / v 1) * 1 - (-(v 0 - v 2) / v 1) * -1 = -2 * v 0 / v 1 := by
              field_simp [hv1]; ring
            have h0' : -2 * v 0 / v 1 = 0 := by linear_combination hP - hM - hdiff
            exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h0').resolve_right hv1)).resolve_left (by norm_num)
          have hv2 : v 2 = 0 := by
            rw [hv0, zero_add, mul_one] at hP
            exact neg_eq_zero.mp ((div_eq_zero_iff.mp hP).resolve_right hv1)
          exact hperm_contra 1 ⟨v 1, hv1, funext fun i => by fin_cases i <;> simp [hv0, hv2]⟩ (Or.inr h0)
      · obtain ⟨w, hwne, hwu, _⟩ := hex_orth2 (G.ℓ k0) (G.ℓ k0)
        have hcases : G.r k0 = 1 ∨ G.r k0 = 2 := by omega
        rcases hcases with hr1 | hr2
        · have h0 := (hterm_dir w k0 hwu).1 hr1
          rw [← hf1] at h0
          exact no_cubic_dirDeriv_square_of_exceptionalForm α hwne 0 (G.ℓ k0) (by simpa using h0)
        · obtain ⟨c, hc⟩ := (hterm_dir w k0 hwu).2 hr2
          rw [← hf1] at hc
          exact no_cubic_dirDeriv_square_of_exceptionalForm α hwne c (G.ℓ k0) hc
    · let k0 : Fin G.m := ⟨0, by omega⟩
      let k1 : Fin G.m := ⟨1, by omega⟩
      have hsum2 : G.r k0 + G.r k1 ≤ 3 := by rw [fin_sum_of_eq_two hm2] at hsum_le; exact hsum_le
      obtain ⟨w, hwne, hw0, hw1⟩ := hex_orth2 (G.ℓ k0) (G.ℓ k1)
      have hdir_sum : dirDeriv w (exceptionalForm α 3) =
          dirDeriv w ((linForm (G.ℓ k0)) ^ (3 - (G.r k0 - 1)) * G.g k0) +
          dirDeriv w ((linForm (G.ℓ k1)) ^ (3 - (G.r k1 - 1)) * G.g k1) := by
        conv_lhs => rw [G.heq, fin_sum_of_eq_two hm2]
        rw [map_add]
      have hr0_pos := G.hr_pos k0; have hr1_pos := G.hr_pos k1
      by_cases hr0 : G.r k0 = 1
      · have h0 := (hterm_dir w k0 hw0).1 hr0
        by_cases hr1 : G.r k1 = 1
        · rw [h0, (hterm_dir w k1 hw1).1 hr1, add_zero] at hdir_sum
          exact no_cubic_dirDeriv_square_of_exceptionalForm α hwne 0 (G.ℓ k0) (by simpa using hdir_sum)
        · obtain ⟨c, hc⟩ := (hterm_dir w k1 hw1).2 (by omega)
          rw [h0, hc, zero_add] at hdir_sum
          exact no_cubic_dirDeriv_square_of_exceptionalForm α hwne c (G.ℓ k1) hdir_sum
      · obtain ⟨c, hc⟩ := (hterm_dir w k0 hw0).2 (by omega)
        rw [hc, (hterm_dir w k1 hw1).1 (by omega), add_zero] at hdir_sum
        exact no_cubic_dirDeriv_square_of_exceptionalForm α hwne c (G.ℓ k0) hdir_sum
    · let k0 : Fin G.m := ⟨0, by omega⟩
      let k1 : Fin G.m := ⟨1, by omega⟩
      let k2 : Fin G.m := ⟨2, by omega⟩
      have hsum3 : G.r k0 + G.r k1 + G.r k2 ≤ 3 := by rw [fin_sum_of_eq_three hm3] at hsum_le; exact hsum_le
      have hr0 : G.r k0 = 1 := by have := G.hr_pos k0; have := G.hr_pos k1; have := G.hr_pos k2; omega
      have hr1 : G.r k1 = 1 := by have := G.hr_pos k0; have := G.hr_pos k1; have := G.hr_pos k2; omega
      have hr2 : G.r k2 = 1 := by have := G.hr_pos k0; have := G.hr_pos k1; have := G.hr_pos k2; omega
      obtain ⟨c2, hc2⟩ := eq_C_of_isHomogeneous_zero (by have := G.hg_hom k2; rw [hr2] at this; exact this)
      obtain ⟨w, hwne, hw0, hw1⟩ := hex_orth2 (G.ℓ k0) (G.ℓ k1)
      have hdir_sum : dirDeriv w (exceptionalForm α 3) =
          MvPolynomial.C (3 * c2 * ∑ i : Fin 3, w i * G.ℓ k2 i) * (linForm (G.ℓ k2)) ^ 2 := by
        conv_lhs => rw [G.heq, fin_sum_of_eq_three hm3]
        change dirDeriv w ((linForm (G.ℓ k0)) ^ (3 - (G.r k0 - 1)) * G.g k0 +
          (linForm (G.ℓ k1)) ^ (3 - (G.r k1 - 1)) * G.g k1 +
          (linForm (G.ℓ k2)) ^ (3 - (G.r k2 - 1)) * G.g k2) = _
        rw [map_add, map_add, (hterm_dir w k0 hw0).1 hr0, (hterm_dir w k1 hw1).1 hr1,
          zero_add, zero_add, hr2, Nat.sub_self, Nat.sub_zero, hc2, Derivation.leibniz,
          show dirDeriv w (MvPolynomial.C c2) = 0 by simp, smul_zero, zero_add, smul_eq_mul, hdir_pow]
        simp only [Nat.cast_ofNat, map_mul]; ring
      exact no_cubic_dirDeriv_square_of_exceptionalForm α hwne _ (G.ℓ k2) hdir_sum

/-- Helper: every binary quadratic form `a X_1^2 + b X_1 X_2 + c X_2^2` over `[IsAlgClosed K]
[CharZero K]` is either a single square `(u_1 X_1 + u_2 X_2)^2` (when `b^2 = 4 a c`) or a product
`Y_1 * Y_2` of two linearly independent linear forms in `X_1, X_2` (when `b^2 ≠ 4 a c`). -/
theorem binary_quadratic_classify {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (a b c : K) :
    (∃ u₁ u₂ : K, ∀ x₁ x₂ : MvPolynomial (Fin 3) K,
      MvPolynomial.C a * x₁ ^ 2 + MvPolynomial.C b * x₁ * x₂ + MvPolynomial.C c * x₂ ^ 2 =
        (MvPolynomial.C u₁ * x₁ + MvPolynomial.C u₂ * x₂) ^ 2) ∨
    (∃ r₁ s₁ r₂ s₂ : K, r₁ * s₂ - s₁ * r₂ ≠ 0 ∧
      ∀ x₁ x₂ : MvPolynomial (Fin 3) K,
      MvPolynomial.C a * x₁ ^ 2 + MvPolynomial.C b * x₁ * x₂ + MvPolynomial.C c * x₂ ^ 2 =
        (MvPolynomial.C r₁ * x₁ + MvPolynomial.C s₁ * x₂) *
        (MvPolynomial.C r₂ * x₁ + MvPolynomial.C s₂ * x₂)) := by
  by_cases hΔ : b ^ 2 - 4 * a * c = 0
  · left
    obtain ⟨u₁, hu₁⟩ := IsAlgClosed.exists_pow_nat_eq a (by omega : 0 < 2)
    obtain ⟨u₂', hu₂'⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < 2)
    have hprod_sq : (2 * u₁ * u₂') ^ 2 = b ^ 2 := by
      calc (2 * u₁ * u₂') ^ 2 = 4 * u₁ ^ 2 * u₂' ^ 2 := by ring
        _ = 4 * a * c := by rw [hu₁, hu₂']
        _ = b ^ 2 := by linear_combination -hΔ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hpos | hneg
    · refine ⟨u₁, u₂', fun x₁ x₂ => ?_⟩
      rw [← hu₁, ← hu₂', ← hpos]; simp only [map_pow, map_mul, map_ofNat]; ring
    · refine ⟨u₁, -u₂', fun x₁ x₂ => ?_⟩
      rw [← hu₁, ← hu₂', show b = -(2 * u₁ * u₂') by linear_combination hneg]
      simp only [map_neg, map_pow, map_mul, map_ofNat]; ring
  · right
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb0 => hΔ (by simp [hb0])
      refine ⟨0, 1, b, c, by simp [hb], fun x₁ x₂ => ?_⟩
      simp only [map_zero, zero_mul, zero_add, map_one, one_mul]; ring
    · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) (by omega : 0 < 2)
      have hδ_ne : δ ≠ 0 := fun h => hΔ (by rw [← hδ, h]; norm_num)
      have h2a_ne : (2 : K) * a ≠ 0 := mul_ne_zero (by norm_num) ha
      refine ⟨a, (b + δ) / 2, 1, (b - δ) / (2 * a), ?_, fun x₁ x₂ => ?_⟩
      · have hdet : a * ((b - δ) / (2 * a)) - (b + δ) / 2 * 1 = -δ := by
          field_simp [ha, h2a_ne]; ring
        rw [hdet]; exact neg_ne_zero.mpr hδ_ne
      · have hsum : a * ((b - δ) / (2 * a)) + (b + δ) / 2 = b := by field_simp [ha, h2a_ne]; ring
        have hmul : (b + δ) / 2 * ((b - δ) / (2 * a)) = c := by
          have : (b + δ) * (b - δ) = 4 * a * c := by linear_combination -hδ
          field_simp [ha, h2a_ne]; linear_combination this
        conv_lhs => rw [← hsum, ← hmul]
        simp only [map_add, map_mul, map_one]; ring

/-- Helper: over `[IsAlgClosed K] [CharZero K]`, every product `Y₁ * Y₂` of linear forms is a sum
of `2` squares of linear forms (`Y₁ Y₂ = ((Y₁ + Y₂)/2)^2 + (i(Y₁ - Y₂)/2)^2`). -/
theorem prod_linForm_eq_sum_two_squares {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n : Nat} (u v : Fin n → K) :
    ∃ a b : Fin n → K, linForm u * linForm v = (linForm a) ^ 2 + (linForm b) ^ 2 := by
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by omega : 0 < 2)
  refine ⟨fun j => (2 : K)⁻¹ * (u j + v j), fun j => (2 : K)⁻¹ * I * (u j - v j), ?_⟩
  have h1 : linForm (fun j => (2 : K)⁻¹ * (u j + v j)) =
      MvPolynomial.C (2 : K)⁻¹ * (linForm u + linForm v) := by
    unfold linForm; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [map_mul, map_add]; ring
  have h2 : linForm (fun j => (2 : K)⁻¹ * I * (u j - v j)) =
      MvPolynomial.C ((2 : K)⁻¹ * I) * (linForm u - linForm v) := by
    unfold linForm; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [map_mul, map_sub]; ring
  rw [h1, h2, map_mul]
  have hI2 : MvPolynomial.C I ^ 2 = (-1 : MvPolynomial (Fin n) K) := by
    rw [← map_pow, hI, map_neg, map_one]
  have h4inv : MvPolynomial.C ((2 : K)⁻¹) ^ 2 * 4 = (1 : MvPolynomial (Fin n) K) := by
    have h2 : (2 : MvPolynomial (Fin n) K) = MvPolynomial.C (2 : K) := (map_ofNat MvPolynomial.C 2).symm
    calc MvPolynomial.C ((2 : K)⁻¹) ^ 2 * 4 = (MvPolynomial.C ((2 : K)⁻¹) * 2) ^ 2 := by ring
      _ = 1 := by rw [h2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_pow]
  calc linForm u * linForm v
      = (MvPolynomial.C ((2 : K)⁻¹) ^ 2 * 4) * (linForm u * linForm v) := by rw [h4inv, one_mul]
    _ = MvPolynomial.C (2 : K)⁻¹ ^ 2 * (linForm u + linForm v) ^ 2 +
          MvPolynomial.C (2 : K)⁻¹ ^ 2 * (-1) * (linForm u - linForm v) ^ 2 := by ring
    _ = (MvPolynomial.C (2 : K)⁻¹ * (linForm u + linForm v)) ^ 2 +
          (MvPolynomial.C (2 : K)⁻¹ * MvPolynomial.C I * (linForm u - linForm v)) ^ 2 := by
        rw [← hI2]; ring

/-- Helper: every 3-variable homogeneous quadratic polynomial `g ∈ K[X_0, X_1, X_2]_2` expands in
the 6-monomial quadratic basis. -/
theorem expand_quadratic_fin3 {K : Type} [Field K] {g : MvPolynomial (Fin 3) K}
    (hg : g.IsHomogeneous 2) :
    ∃ c00 c01 c02 c11 c12 c22 : K,
      g = MvPolynomial.C c00 * (MvPolynomial.X 0) ^ 2 +
          MvPolynomial.C c01 * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C c02 * MvPolynomial.X 0 * MvPolynomial.X 2 +
          MvPolynomial.C c11 * (MvPolynomial.X 1) ^ 2 +
          MvPolynomial.C c12 * MvPolynomial.X 1 * MvPolynomial.X 2 +
          MvPolynomial.C c22 * (MvPolynomial.X 2) ^ 2 := by
  classical
  let μ00 : Fin 3 →₀ Nat := Finsupp.single 0 2
  let μ01 : Fin 3 →₀ Nat := Finsupp.single 0 1 + Finsupp.single 1 1
  let μ02 : Fin 3 →₀ Nat := Finsupp.single 0 1 + Finsupp.single 2 1
  let μ11 : Fin 3 →₀ Nat := Finsupp.single 1 2
  let μ12 : Fin 3 →₀ Nat := Finsupp.single 1 1 + Finsupp.single 2 1
  let μ22 : Fin 3 →₀ Nat := Finsupp.single 2 2
  refine ⟨g.coeff μ00, g.coeff μ01, g.coeff μ02, g.coeff μ11, g.coeff μ12, g.coeff μ22, ?_⟩
  have hmon :
      MvPolynomial.C (g.coeff μ00) * (MvPolynomial.X 0) ^ 2 +
      MvPolynomial.C (g.coeff μ01) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (g.coeff μ02) * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C (g.coeff μ11) * (MvPolynomial.X 1) ^ 2 +
      MvPolynomial.C (g.coeff μ12) * MvPolynomial.X 1 * MvPolynomial.X 2 +
      MvPolynomial.C (g.coeff μ22) * (MvPolynomial.X 2) ^ 2 =
      MvPolynomial.monomial μ00 (g.coeff μ00) + MvPolynomial.monomial μ01 (g.coeff μ01) +
      MvPolynomial.monomial μ02 (g.coeff μ02) + MvPolynomial.monomial μ11 (g.coeff μ11) +
      MvPolynomial.monomial μ12 (g.coeff μ12) + MvPolynomial.monomial μ22 (g.coeff μ22) := by
    have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) K) =
        MvPolynomial.monomial (Finsupp.single i 1) 1 := fun _ => rfl
    rw [X_pow_eq_monomial 0 2, X_pow_eq_monomial 1 2, X_pow_eq_monomial 2 2]
    simp only [hX, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial,
      μ00, μ01, μ02, μ11, μ12, μ22]
  rw [hmon]; ext ν
  simp only [coeff_add_apply, MvPolynomial.coeff_monomial]
  by_cases hν : g.coeff ν = 0
  · rw [hν]
    have hif : ∀ μ : Fin 3 →₀ Nat, (if μ = ν then g.coeff μ else 0) = 0 := fun μ => by
      split_ifs with h <;> [rw [h, hν]; rfl]
    simp only [hif, add_zero]
  · have hdeg : ν 0 + ν 1 + ν 2 = 2 := by
      have hw := hg hν
      have hsum : Finsupp.weight (1 : Fin 3 → Nat) ν = ν 0 + ν 1 + ν 2 := by
        change Finsupp.linearCombination ℕ (1 : Fin 3 → ℕ) ν = ν 0 + ν 1 + ν 2
        rw [Finsupp.linearCombination_apply]
        simpa [Finsupp.sum, Fin.sum_univ_three, add_assoc] using
          Finset.sum_subset (Finset.subset_univ ν.support) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
      exact hsum.symm.trans hw
    have hvals : (ν 0 = 2 ∧ ν 1 = 0 ∧ ν 2 = 0) ∨ (ν 0 = 1 ∧ ν 1 = 1 ∧ ν 2 = 0) ∨
        (ν 0 = 1 ∧ ν 1 = 0 ∧ ν 2 = 1) ∨ (ν 0 = 0 ∧ ν 1 = 2 ∧ ν 2 = 0) ∨
        (ν 0 = 0 ∧ ν 1 = 1 ∧ ν 2 = 1) ∨ (ν 0 = 0 ∧ ν 1 = 0 ∧ ν 2 = 2) := by omega
    have hneq : ∀ {a b : Fin 3 →₀ Nat} (i : Fin 3), a i ≠ b i → a ≠ b :=
      fun i h hab => h (congrArg (fun f => f i) hab)
    rcases hvals with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have h : ν = μ00 := by ext i; fin_cases i <;> simp [μ00, a, b, c]
      subst h; simp [hneq (1 : Fin 3), hneq (2 : Fin 3), μ00, μ01, μ02, μ11, μ12, μ22]
    · have h : ν = μ01 := by ext i; fin_cases i <;> simp [μ01, a, b, c]
      subst h; simp [hneq (1 : Fin 3), hneq (2 : Fin 3), μ00, μ01, μ02, μ11, μ12, μ22]
    · have h : ν = μ02 := by ext i; fin_cases i <;> simp [μ02, a, b, c]
      subst h; simp [hneq (1 : Fin 3), hneq (2 : Fin 3), μ00, μ01, μ02, μ11, μ12, μ22]
    · have h : ν = μ11 := by ext i; fin_cases i <;> simp [μ11, a, b, c]
      subst h; simp [hneq (0 : Fin 3), hneq (2 : Fin 3), μ00, μ01, μ02, μ11, μ12, μ22]
    · have h : ν = μ12 := by ext i; fin_cases i <;> simp [μ12, a, b, c]
      subst h; simp [hneq (1 : Fin 3), hneq (2 : Fin 3), μ00, μ01, μ02, μ11, μ12, μ22]
    · have h : ν = μ22 := by ext i; fin_cases i <;> simp [μ22, a, b, c]
      subst h; simp [hneq (0 : Fin 3), hneq (1 : Fin 3), μ00, μ01, μ02, μ11, μ12, μ22]

/-- Helper: every 3-variable quadratic form over `[IsAlgClosed K] [CharZero K]` is a sum of `3`
squares of linear forms. -/
theorem quadratic_fin3_eq_sum_three_squares {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {g : MvPolynomial (Fin 3) K} (hg : g.IsHomogeneous 2) :
    ∃ u₁ u₂ u₃ : Fin 3 → K, g = (linForm u₁) ^ 2 + (linForm u₂) ^ 2 + (linForm u₃) ^ 2 := by
  obtain ⟨c00, c01, c02, c11, c12, c22, hg_eq⟩ := expand_quadratic_fin3 hg
  have hbin2 : ∀ a b c : K, ∃ v₁ v₂ : Fin 3 → K,
      MvPolynomial.C a * (MvPolynomial.X 1) ^ 2 + MvPolynomial.C b * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C c * (MvPolynomial.X 2) ^ 2 = (linForm v₁) ^ 2 + (linForm v₂) ^ 2 := by
    intro a b c
    rcases binary_quadratic_classify a b c with ⟨u₁, u₂, hsq⟩ | ⟨r₁, s₁, r₂, s₂, _, hprod⟩
    · refine ⟨![0, u₁, u₂], 0, ?_⟩
      rw [hsq (MvPolynomial.X 1) (MvPolynomial.X 2)]; simp [linForm, Fin.sum_univ_three]
    · obtain ⟨v₁, v₂, h2⟩ := prod_linForm_eq_sum_two_squares (![0, r₁, s₁] : Fin 3 → K) ![0, r₂, s₂]
      refine ⟨v₁, v₂, ?_⟩
      rw [hprod (MvPolynomial.X 1) (MvPolynomial.X 2), ← h2]; simp [linForm, Fin.sum_univ_three]
  by_cases h00 : c00 ≠ 0
  · obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_pow_nat_eq c00 (by omega : 0 < 2)
    have hr0_ne : r0 ≠ 0 := fun h => h00 (by rw [← hr0, h]; norm_num)
    let u₁ : Fin 3 → K := ![r0, c01 / (2 * r0), c02 / (2 * r0)]
    obtain ⟨u₂, u₃, hrem⟩ := hbin2 (c11 - c01 ^ 2 / (4 * c00)) (c12 - c01 * c02 / (2 * c00))
      (c22 - c02 ^ 2 / (4 * c00))
    refine ⟨u₁, u₂, u₃, ?_⟩
    have hlin1 : linForm u₁ = MvPolynomial.C r0 * MvPolynomial.X 0 +
        MvPolynomial.C (c01 / (2 * r0)) * MvPolynomial.X 1 +
        MvPolynomial.C (c02 / (2 * r0)) * MvPolynomial.X 2 := by
      simp [linForm, u₁, Fin.sum_univ_three]
    rw [hg_eq, add_assoc (linForm u₁ ^ 2), ← hrem, hlin1]
    have h1 : c00 = r0 ^ 2 := hr0.symm
    have h2 : c01 = 2 * r0 * (c01 / (2 * r0)) := by field_simp [hr0_ne]
    have h3 : c02 = 2 * r0 * (c02 / (2 * r0)) := by field_simp [hr0_ne]
    have h4 : c11 = (c01 / (2 * r0)) ^ 2 + (c11 - c01 ^ 2 / (4 * c00)) := by
      rw [← hr0]; field_simp [hr0_ne]; ring
    have h5 : c12 = 2 * (c01 / (2 * r0)) * (c02 / (2 * r0)) + (c12 - c01 * c02 / (2 * c00)) := by
      rw [← hr0]; field_simp [hr0_ne]; ring
    have h6 : c22 = (c02 / (2 * r0)) ^ 2 + (c22 - c02 ^ 2 / (4 * c00)) := by
      rw [← hr0]; field_simp [hr0_ne]; ring
    conv_lhs => rw [h1, h2, h3, h4, h5, h6]
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  · push Not at h00; subst h00
    by_cases h01 : c01 ≠ 0
    · let a2 : K := c12 - c02 * c11 / c01
      let β : K := c22 - a2 * (c02 / c01)
      obtain ⟨rβ, hrβ⟩ := IsAlgClosed.exists_pow_nat_eq β (by omega : 0 < 2)
      obtain ⟨u₁, u₂, hprod⟩ := prod_linForm_eq_sum_two_squares
        (![c01, c11, a2] : Fin 3 → K) ![0, 1, c02 / c01]
      refine ⟨u₁, u₂, ![0, 0, rβ], ?_⟩
      rw [hg_eq, ← hprod]
      have hl1 : linForm (![c01, c11, a2] : Fin 3 → K) = MvPolynomial.C c01 * MvPolynomial.X 0 +
          MvPolynomial.C c11 * MvPolynomial.X 1 + MvPolynomial.C a2 * MvPolynomial.X 2 := by
        simp [linForm, Fin.sum_univ_three]
      have hl2 : linForm (![0, 1, c02 / c01] : Fin 3 → K) =
          MvPolynomial.X 1 + MvPolynomial.C (c02 / c01) * MvPolynomial.X 2 := by
        simp [linForm, Fin.sum_univ_three]
      have hl3 : linForm (![0, 0, rβ] : Fin 3 → K) = MvPolynomial.C rβ * MvPolynomial.X 2 := by
        simp [linForm, Fin.sum_univ_three]
      rw [hl1, hl2, hl3]
      have h1 : c02 = c01 * (c02 / c01) := (mul_div_cancel₀ c02 h01).symm
      have h2 : c12 = c11 * (c02 / c01) + a2 := by dsimp only [a2]; field_simp [h01]; ring
      have h3 : c22 = a2 * (c02 / c01) + rβ ^ 2 := by rw [hrβ]; dsimp only [β]; ring
      simp only [map_zero, zero_mul, zero_add]
      conv_lhs => rw [h1, h2, h3]
      simp only [map_add, map_mul, map_pow]; ring
    · push Not at h01; subst h01
      by_cases h02 : c02 ≠ 0
      · obtain ⟨r11, hr11⟩ := IsAlgClosed.exists_pow_nat_eq c11 (by omega : 0 < 2)
        obtain ⟨u₁, u₂, hprod⟩ := prod_linForm_eq_sum_two_squares
          (![c02, c12, c22] : Fin 3 → K) ![0, 0, 1]
        refine ⟨u₁, u₂, ![0, r11, 0], ?_⟩
        rw [hg_eq, ← hprod]
        have hl1 : linForm (![c02, c12, c22] : Fin 3 → K) = MvPolynomial.C c02 * MvPolynomial.X 0 +
            MvPolynomial.C c12 * MvPolynomial.X 1 + MvPolynomial.C c22 * MvPolynomial.X 2 := by
          simp [linForm, Fin.sum_univ_three]
        have hl2 : linForm (![0, 0, 1] : Fin 3 → K) = MvPolynomial.X 2 := by
          simp [linForm, Fin.sum_univ_three]
        have hl3 : linForm (![0, r11, 0] : Fin 3 → K) = MvPolynomial.C r11 * MvPolynomial.X 1 := by
          simp [linForm, Fin.sum_univ_three]
        rw [hl1, hl2, hl3]; simp only [map_zero, zero_mul, zero_add]; rw [← hr11, map_pow]; ring
      · push Not at h02; subst h02
        obtain ⟨u₁, u₂, h2⟩ := hbin2 c11 c12 c22
        refine ⟨u₁, u₂, 0, ?_⟩
        rw [hg_eq]; simp only [map_zero, zero_mul, zero_add]; rw [h2]; simp [linForm]

/-- **DGIJL Theorem 33 — Complete Border-Rank-`3` Normal Form Classification
(`dgijl_thm33_border_rank_three_normal_form`):**
Over any algebraically closed field `K` of characteristic `0` and every degree `2 ≤ d`, every
homogeneous degree-`d` polynomial `f ∈ K[x_1, ..., x_n]_d` with weighted border Waring rank `≤ 3`
has one of the three normal forms:
1. `ℓ_1^d + ℓ_2^d + ℓ_3^d`,
2. `ℓ_1^d + ℓ_2^(d - 1) ℓ_3` (correcting the misprinted `ℓ_3^d` exponent), or
3. `ℓ_1^(d - 1) ℓ_2 + ℓ_1^(d - 2) ℓ_3^2`.
Uses `not_borderRank3_exceptionalForm` to exclude `α ℓ_1^d + ℓ_1^(d - 2) ℓ_2 ℓ_3` uniformly for all
`d ≥ 3` (including `d = 3`, where `dim(T_2 · f) = 3 < 4`). -/
theorem dgijl_thm33_border_rank_three_normal_form {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n d : Nat} (hd : 2 ≤ d) {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d)
    (hbr : HasWeightedBorderRankLe K n d f 3) :
    (∃ u₁ u₂ u₃ : Fin n → K, f = (linForm u₁) ^ d + (linForm u₂) ^ d + (linForm u₃) ^ d) ∨
    (∃ u₁ u₂ u₃ : Fin n → K, f = (linForm u₁) ^ d + (linForm u₂) ^ (d - 1) * linForm u₃) ∨
    (∃ u₁ u₂ u₃ : Fin n → K,
      f = (linForm u₁) ^ (d - 1) * linForm u₂ + (linForm u₁) ^ (d - 2) * (linForm u₃) ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨A, f3, hf3_hom, hf3_eq, hbr3⟩ :=
    exists_border_reduction_of_essVars_le (m := 3) (by omega) hd1 hf
      (dgijl_lemma4_essVars_le_borderRank hbr) hbr
  suffices h3 :
      (∃ u₁ u₂ u₃ : Fin 3 → K, f3 = (linForm u₁) ^ d + (linForm u₂) ^ d + (linForm u₃) ^ d) ∨
      (∃ u₁ u₂ u₃ : Fin 3 → K, f3 = (linForm u₁) ^ d + (linForm u₂) ^ (d - 1) * linForm u₃) ∨
      (∃ u₁ u₂ u₃ : Fin 3 → K,
        f3 = (linForm u₁) ^ (d - 1) * linForm u₂ + (linForm u₁) ^ (d - 2) * (linForm u₃) ^ 2) by
    rcases h3 with ⟨u₁, u₂, u₃, h⟩ | ⟨u₁, u₂, u₃, h⟩ | ⟨u₁, u₂, u₃, h⟩
    · left
      refine ⟨fun j => ∑ i, u₁ i * A i j, fun j => ∑ i, u₂ i * A i j, fun j => ∑ i, u₃ i * A i j, ?_⟩
      rw [← hf3_eq, h, map_add, map_add, map_pow, map_pow, map_pow,
        linSubst_linForm, linSubst_linForm, linSubst_linForm]
    · right; left
      refine ⟨fun j => ∑ i, u₁ i * A i j, fun j => ∑ i, u₂ i * A i j, fun j => ∑ i, u₃ i * A i j, ?_⟩
      rw [← hf3_eq, h, map_add, map_mul, map_pow, map_pow,
        linSubst_linForm, linSubst_linForm, linSubst_linForm]
    · right; right
      refine ⟨fun j => ∑ i, u₁ i * A i j, fun j => ∑ i, u₂ i * A i j, fun j => ∑ i, u₃ i * A i j, ?_⟩
      rw [← hf3_eq, h, map_add, map_mul, map_mul, map_pow, map_pow, map_pow,
        linSubst_linForm, linSubst_linForm, linSubst_linForm]
  by_cases hd2 : d = 2
  · subst hd2; left; exact quadratic_fin3_eq_sum_three_squares hf3_hom
  · have hd3 : 3 ≤ d := by omega
    rcases hbr3 with ⟨D3⟩
    obtain ⟨G, hsum_le, _, _⟩ := dgijl_lemma10_gad_split_of_le (by omega : 1 ≤ 3) (by omega) hf3_hom D3
    have hm_le : G.m ≤ 3 := by
      have h1 : G.m = ∑ _ : Fin G.m, 1 := by simp
      have h2 : ∑ _ : Fin G.m, 1 ≤ ∑ k : Fin G.m, G.r k := Finset.sum_le_sum fun k _ => G.hr_pos k
      omega
    have hpow1 : ∀ k : Fin G.m, G.r k = 1 →
        ∃ u : Fin 3 → K, (linForm (G.ℓ k)) ^ (d - (G.r k - 1)) * G.g k = (linForm u) ^ d := by
      intro k hrk
      obtain ⟨c, hc⟩ := eq_C_of_isHomogeneous_zero (by have := G.hg_hom k; rw [hrk] at this; exact this)
      obtain ⟨u, hu⟩ := exists_pow_eq_C_mul_pow_of_isAlgClosed hd1 c (G.ℓ k)
      exact ⟨u, by rw [hrk, Nat.sub_self, Nat.sub_zero, hc, mul_comm, hu]⟩
    have hm_cases : G.m = 0 ∨ G.m = 1 ∨ G.m = 2 ∨ G.m = 3 := by omega
    rcases hm_cases with hm0 | hm1 | hm2 | hm3
    · left; refine ⟨0, 0, 0, ?_⟩
      conv_lhs => rw [G.heq, fin_sum_of_eq_zero hm0]
      simp [linForm, zero_pow (by omega : d ≠ 0)]
    · let k0 : Fin G.m := ⟨0, by omega⟩
      have hf1 : f3 = (linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0 := by
        conv_lhs => rw [G.heq, fin_sum_of_eq_one hm1]
      have hr0_le : G.r k0 ≤ 3 := by rw [fin_sum_of_eq_one hm1] at hsum_le; exact hsum_le
      have hr0_pos : 1 ≤ G.r k0 := G.hr_pos k0
      have hr_cases : G.r k0 = 1 ∨ G.r k0 = 2 ∨ G.r k0 = 3 := by omega
      rcases hr_cases with hr1 | hr2 | hr3
      · left; obtain ⟨u, hu⟩ := hpow1 k0 hr1
        refine ⟨u, 0, 0, ?_⟩; rw [hf1, hu]; simp [linForm, zero_pow (by omega : d ≠ 0)]
      · right; left
        obtain ⟨w, hw⟩ := eq_linForm_of_isHomogeneous_one (by have := G.hg_hom k0; rw [hr2] at this; exact this)
        refine ⟨0, G.ℓ k0, w, ?_⟩
        calc f3 = (linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0 := hf1
          _ = (linForm 0) ^ d + (linForm (G.ℓ k0)) ^ (d - 1) * linForm w := by
            rw [hr2, hw]; simp [linForm, zero_pow (by omega : d ≠ 0)]
      · have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, G.ℓ k0 i₀ ≠ 0 := by
          by_contra hall; apply G.hℓ_ne k0; funext i; by_contra h; exact hall ⟨i, h⟩
        obtain ⟨A₁, hA₁⟩ := coordPivotEquiv_eq_linSubst (G.ℓ k0) i₀ hi₀
        obtain ⟨B₁, hB₁⟩ := coordPivotEquiv_symm_eq_linSubst (G.ℓ k0) i₀ hi₀
        let sw : Fin 3 → Fin 3 → K := fun i j => if j = Equiv.swap (0 : Fin 3) i₀ i then 1 else 0
        let A₂ : Fin 3 → Fin 3 → K := fun i t => ∑ j : Fin 3, sw i j * A₁ j t
        let B₂ : Fin 3 → Fin 3 → K := fun i t => ∑ j : Fin 3, B₁ i j * sw j t
        have hAB₂ : ∀ p : MvPolynomial (Fin 3) K, linSubst A₂ (linSubst B₂ p) = p := fun p => by
          rw [← linSubst_comp B₁ sw, ← linSubst_comp sw A₁]
          have hss : ∀ q : MvPolynomial (Fin 3) K, linSubst sw (linSubst sw q) = q := fun q => by
            rw [linSubst_comp]
            have h1 : (fun i t => ∑ j : Fin 3, sw i j * sw j t) = (1 : Matrix (Fin 3) (Fin 3) K) := by
              funext i t
              fin_cases i₀ <;> fin_cases i <;> fin_cases t <;>
                simp [sw, Equiv.swap_apply_def, Fin.sum_univ_three]
            rw [h1]; exact linSubst_one q
          rw [hss, ← hA₁, ← hB₁, AlgEquiv.apply_symm_apply]
        have hB₂v : linSubst B₂ (linForm (G.ℓ k0)) = MvPolynomial.X (0 : Fin 3) := by
          rw [← linSubst_comp B₁ sw, ← hB₁, coordPivotEquiv_symm_linForm]
          simp only [linSubst, MvPolynomial.aeval_X]
          have hsingle : sw i₀ = Pi.single (M := fun _ => K) (0 : Fin 3) (1 : K) := by
            funext j; fin_cases i₀ <;> fin_cases j <;> simp [sw, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          rw [hsingle, linForm_single_one]
        let g' : MvPolynomial (Fin 3) K := linSubst B₂ (G.g k0)
        have hg'_hom : g'.IsHomogeneous 2 :=
          linSubst_isHomogeneous B₂ (by have := G.hg_hom k0; rw [hr3] at this; exact this)
        let f' : MvPolynomial (Fin 3) K := linSubst B₂ f3
        have hf'_eq : f' = (MvPolynomial.X (0 : Fin 3)) ^ (d - 2) * g' := by
          dsimp only [f', g']
          calc linSubst B₂ f3 = linSubst B₂ ((linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0) :=
                congrArg (linSubst B₂) hf1
            _ = (MvPolynomial.X (0 : Fin 3)) ^ (d - 2) * linSubst B₂ (G.g k0) := by
                rw [hr3, map_mul, map_pow, hB₂v]
        have hbr_f' : HasWeightedBorderRankLe K 3 d f' 3 :=
          hasWeightedBorderRankLe_linSubst (by omega) hd1 B₂ ⟨D3⟩
        obtain ⟨c00, c01, c02, c11, c12, c22, hg'_exp⟩ := expand_quadratic_fin3 hg'_hom
        rcases binary_quadratic_classify c11 c12 c22 with ⟨r₁, r₂, hsq⟩ | ⟨r₁, s₁, r₂, s₂, hdet, hprod⟩
        · right; right
          have hf'_form3 : f' = (MvPolynomial.X (0 : Fin 3)) ^ (d - 1) *
              linForm (![c00, c01, c02] : Fin 3 → K) +
              (MvPolynomial.X (0 : Fin 3)) ^ (d - 2) * (linForm (![0, r₁, r₂] : Fin 3 → K)) ^ 2 := by
            rw [hf'_eq, hg'_exp]
            have hq := hsq (MvPolynomial.X 1) (MvPolynomial.X 2)
            have hl1 : linForm (![c00, c01, c02] : Fin 3 → K) = MvPolynomial.C c00 * MvPolynomial.X 0 +
                MvPolynomial.C c01 * MvPolynomial.X 1 + MvPolynomial.C c02 * MvPolynomial.X 2 := by
              simp [linForm, Fin.sum_univ_three]
            have hl2 : linForm (![0, r₁, r₂] : Fin 3 → K) =
                MvPolynomial.C r₁ * MvPolynomial.X 1 + MvPolynomial.C r₂ * MvPolynomial.X 2 := by
              simp [linForm, Fin.sum_univ_three]
            have hrearr : MvPolynomial.C c00 * (MvPolynomial.X 0) ^ 2 +
                MvPolynomial.C c01 * MvPolynomial.X 0 * MvPolynomial.X 1 +
                MvPolynomial.C c02 * MvPolynomial.X 0 * MvPolynomial.X 2 +
                MvPolynomial.C c11 * (MvPolynomial.X 1) ^ 2 +
                MvPolynomial.C c12 * MvPolynomial.X 1 * MvPolynomial.X 2 +
                MvPolynomial.C c22 * (MvPolynomial.X 2) ^ 2 =
                MvPolynomial.X 0 * linForm (![c00, c01, c02] : Fin 3 → K) +
                (linForm (![0, r₁, r₂] : Fin 3 → K)) ^ 2 := by rw [hl1, hl2, ← hq]; ring
            rw [hrearr, mul_add, ← mul_assoc, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
          have hlift := congrArg (linSubst A₂) hf'_form3
          rw [hAB₂, map_add, map_mul, map_mul, map_pow, map_pow, map_pow, linSubst_linForm,
            linSubst_linForm, show linSubst A₂ (MvPolynomial.X (0 : Fin 3)) = linForm (A₂ 0) by
              simp [linSubst]] at hlift
          exact ⟨A₂ 0, fun j => ∑ i, (![c00, c01, c02] : Fin 3 → K) i * A₂ i j,
            fun j => ∑ i, (![0, r₁, r₂] : Fin 3 → K) i * A₂ i j, hlift⟩
        · exfalso
          let b₁ : K := (c01 * s₂ - c02 * r₂) / (r₁ * s₂ - s₁ * r₂)
          let b₂ : K := (r₁ * c02 - s₁ * c01) / (r₁ * s₂ - s₁ * r₂)
          let α : K := c00 - b₁ * b₂
          have hb_x1 : b₁ * r₁ + b₂ * r₂ = c01 := by
            dsimp only [b₁, b₂]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring
          have hb_x2 : b₁ * s₁ + b₂ * s₂ = c02 := by
            dsimp only [b₁, b₂]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]; ring
          let invD : K := (r₁ * s₂ - s₁ * r₂)⁻¹
          have hinvD : invD * (r₁ * s₂ - s₁ * r₂) = 1 := inv_mul_cancel₀ hdet
          let M : Fin 3 → Fin 3 → K :=
            ![![1, 0, 0],
              ![invD * (s₁ * b₁ - s₂ * b₂), invD * s₂, invD * (-s₁)],
              ![invD * (r₂ * b₂ - r₁ * b₁), invD * (-r₂), invD * r₁]]
          have hM_f' : linSubst M f' = exceptionalForm α d := by
            have hM0 : linSubst M (MvPolynomial.X (0 : Fin 3)) = MvPolynomial.X (0 : Fin 3) := by
              simp [linSubst, linForm, M, Fin.sum_univ_three]
            have hM1 : linSubst M (linForm (![b₂, r₁, s₁] : Fin 3 → K)) = MvPolynomial.X (1 : Fin 3) := by
              rw [linSubst_linForm, ← linForm_single_one (1 : Fin 3)]; congr 1
              funext j; fin_cases j <;> simp [M, Fin.sum_univ_three]
              · linear_combination -b₂ * hinvD
              · linear_combination hinvD
              · ring
            have hM2 : linSubst M (linForm (![b₁, r₂, s₂] : Fin 3 → K)) = MvPolynomial.X (2 : Fin 3) := by
              rw [linSubst_linForm, ← linForm_single_one (2 : Fin 3)]; congr 1
              funext j; fin_cases j <;> simp [M, Fin.sum_univ_three]
              · linear_combination -b₁ * hinvD
              · ring
              · linear_combination hinvD
            have hl1 : linForm (![b₂, r₁, s₁] : Fin 3 → K) = MvPolynomial.C b₂ * MvPolynomial.X 0 +
                MvPolynomial.C r₁ * MvPolynomial.X 1 + MvPolynomial.C s₁ * MvPolynomial.X 2 := by
              simp [linForm, Fin.sum_univ_three]
            have hl2 : linForm (![b₁, r₂, s₂] : Fin 3 → K) = MvPolynomial.C b₁ * MvPolynomial.X 0 +
                MvPolynomial.C r₂ * MvPolynomial.X 1 + MvPolynomial.C s₂ * MvPolynomial.X 2 := by
              simp [linForm, Fin.sum_univ_three]
            have hg'_fac : g' = MvPolynomial.C α * (MvPolynomial.X 0) ^ 2 +
                linForm (![b₂, r₁, s₁] : Fin 3 → K) * linForm (![b₁, r₂, s₂] : Fin 3 → K) := by
              rw [hg'_exp, hl1, hl2, ← hb_x1, ← hb_x2]
              have hq := hprod (MvPolynomial.X 1) (MvPolynomial.X 2)
              calc MvPolynomial.C c00 * (MvPolynomial.X (0 : Fin 3)) ^ 2 +
                    MvPolynomial.C (b₁ * r₁ + b₂ * r₂) * MvPolynomial.X 0 * MvPolynomial.X 1 +
                    MvPolynomial.C (b₁ * s₁ + b₂ * s₂) * MvPolynomial.X 0 * MvPolynomial.X 2 +
                    MvPolynomial.C c11 * (MvPolynomial.X 1) ^ 2 +
                    MvPolynomial.C c12 * MvPolynomial.X 1 * MvPolynomial.X 2 +
                    MvPolynomial.C c22 * (MvPolynomial.X 2) ^ 2
                  = MvPolynomial.C (c00 - b₁ * b₂) * (MvPolynomial.X 0) ^ 2 +
                    (MvPolynomial.C (b₁ * r₁ + b₂ * r₂) * MvPolynomial.X 0 * MvPolynomial.X 1 +
                     MvPolynomial.C (b₁ * s₁ + b₂ * s₂) * MvPolynomial.X 0 * MvPolynomial.X 2 +
                     MvPolynomial.C (b₁ * b₂) * (MvPolynomial.X 0) ^ 2) +
                    (MvPolynomial.C c11 * (MvPolynomial.X 1) ^ 2 +
                     MvPolynomial.C c12 * MvPolynomial.X 1 * MvPolynomial.X 2 +
                     MvPolynomial.C c22 * (MvPolynomial.X 2) ^ 2) := by
                      simp only [map_sub, map_mul]; ring
                _ = _ := by rw [hq]; simp only [α, map_add, map_sub, map_mul]; ring
            rw [hf'_eq, hg'_fac, map_mul, map_add, map_mul, map_mul, map_pow, map_pow,
              show linSubst M (MvPolynomial.C α) = MvPolynomial.C α by
                simp [linSubst, MvPolynomial.algebraMap_eq],
              hM0, hM1, hM2, mul_add]
            unfold exceptionalForm
            have hpow : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ^ (d - 2) *
                (MvPolynomial.C α * (MvPolynomial.X 0) ^ 2) =
                MvPolynomial.C α * (MvPolynomial.X 0) ^ d := by
              rw [mul_left_comm, ← pow_add, show d - 2 + 2 = d by omega]
            rw [hpow, mul_assoc]
          have hbr_exc : HasWeightedBorderRankLe K 3 d (exceptionalForm α d) 3 := by
            rw [← hM_f']; exact hasWeightedBorderRankLe_linSubst (by omega) hd1 M hbr_f'
          exact not_borderRank3_exceptionalForm α hd3 hbr_exc
    · let k0 : Fin G.m := ⟨0, by omega⟩
      let k1 : Fin G.m := ⟨1, by omega⟩
      have hsum2 : G.r k0 + G.r k1 ≤ 3 := by rw [fin_sum_of_eq_two hm2] at hsum_le; exact hsum_le
      have hr0_pos := G.hr_pos k0; have hr1_pos := G.hr_pos k1
      by_cases hr0 : G.r k0 = 1
      · obtain ⟨u0, hu0⟩ := hpow1 k0 hr0
        by_cases hr1 : G.r k1 = 1
        · left; obtain ⟨u1, hu1⟩ := hpow1 k1 hr1
          refine ⟨u0, u1, 0, ?_⟩
          conv_lhs => rw [G.heq, fin_sum_of_eq_two hm2]
          change (linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0 +
            (linForm (G.ℓ k1)) ^ (d - (G.r k1 - 1)) * G.g k1 = _
          rw [hu0, hu1]; simp [linForm, zero_pow (by omega : d ≠ 0)]
        · right; left
          have hr1_2 : G.r k1 = 2 := by omega
          obtain ⟨w, hw⟩ := eq_linForm_of_isHomogeneous_one (by have := G.hg_hom k1; rw [hr1_2] at this; exact this)
          refine ⟨u0, G.ℓ k1, w, ?_⟩
          conv_lhs => rw [G.heq, fin_sum_of_eq_two hm2]
          change (linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0 +
            (linForm (G.ℓ k1)) ^ (d - (G.r k1 - 1)) * G.g k1 = _
          rw [hu0, hr1_2, hw]
      · right; left
        have hr0_2 : G.r k0 = 2 := by omega
        obtain ⟨w, hw⟩ := eq_linForm_of_isHomogeneous_one (by have := G.hg_hom k0; rw [hr0_2] at this; exact this)
        obtain ⟨u1, hu1⟩ := hpow1 k1 (by omega)
        refine ⟨u1, G.ℓ k0, w, ?_⟩
        conv_lhs => rw [G.heq, fin_sum_of_eq_two hm2]
        change (linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0 +
          (linForm (G.ℓ k1)) ^ (d - (G.r k1 - 1)) * G.g k1 = _
        rw [hu1, hr0_2, hw, add_comm]
    · left
      let k0 : Fin G.m := ⟨0, by omega⟩
      let k1 : Fin G.m := ⟨1, by omega⟩
      let k2 : Fin G.m := ⟨2, by omega⟩
      have hsum3 : G.r k0 + G.r k1 + G.r k2 ≤ 3 := by rw [fin_sum_of_eq_three hm3] at hsum_le; exact hsum_le
      obtain ⟨u0, hu0⟩ := hpow1 k0 (by have := G.hr_pos k0; have := G.hr_pos k1; have := G.hr_pos k2; omega)
      obtain ⟨u1, hu1⟩ := hpow1 k1 (by have := G.hr_pos k0; have := G.hr_pos k1; have := G.hr_pos k2; omega)
      obtain ⟨u2, hu2⟩ := hpow1 k2 (by have := G.hr_pos k0; have := G.hr_pos k1; have := G.hr_pos k2; omega)
      refine ⟨u0, u1, u2, ?_⟩
      conv_lhs => rw [G.heq, fin_sum_of_eq_three hm3]
      change (linForm (G.ℓ k0)) ^ (d - (G.r k0 - 1)) * G.g k0 +
        (linForm (G.ℓ k1)) ^ (d - (G.r k1 - 1)) * G.g k1 +
        (linForm (G.ℓ k2)) ^ (d - (G.r k2 - 1)) * G.g k2 = _
      rw [hu0, hu1, hu2]

end PNP.DGIJL24FixedParamWaringDeborderingTheorem
