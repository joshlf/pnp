/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AGG21ExactHyperplaneSmallMissCore
import PNP.AGG21HammingDominationAndAsympCore
import PNP.AGG21DimensionReductionAndLayerTheorem

/-!
# Exact Hyperplane Covers for Subsets of the Hypercube: Atlas (AGG21)

Atlas for the formalization of James Aaronson, Carla Groenland, Andrzej Grzesik, Tom Johnston, and
Bartłomiej Kielak, *"Exact hyperplane covers for subsets of the hypercube"*, *Discrete
Mathematics* 344(9):112490, 2021 (`https://doi.org/10.1016/j.disc.2021.112490`),
`arXiv:2010.00315v4` (`https://doi.org/10.48550/arXiv.2010.00315`).

The three underlying modules are
`PNP.AGG21ExactHyperplaneSmallMissCore` (Sections 1–2: Theorem 4, Lemmas 5–6, Theorem 1),
`PNP.AGG21DimensionReductionAndLayerTheorem` (Proposition 7, Lemma 8, Theorem 3), and
`PNP.AGG21HammingDominationAndAsympCore` (Lemmas 9–10, Theorem 2, Alon's bound).

## Main Components

1. **Real-number forms of Theorem 2:** `agg21_theorem2_real` and `agg21_alon_lower_real`.
2. **Introduction:** the two exact covers of `{0, 1}^n \ {0}` by `n` hyperplanes
   (`coordinate_cover_compl_zero`, `layer_cover_compl_zero`).
3. **Section 4 remarks:** the paper's general notion of a `d`-dimensional subcube (`IsSubcube`)
   and its agreement with `IsTwoSubcube` for `d = 2` (`isSubcube_two_iff`,
   `ec_eq_sub_two_iff_isSubcube`); the algebraic characterization
   `isTwoSubcube_iff_affinelyDependent`; the valid half of the retracted padding conjecture
   (`ec_compl_pad_le`); unboundedness of `ec(n, k) - n` (`agg21_no_additive_constant`); cylinders
   over intersection patterns (`isPattern_cylinder`, `exists_pattern_pow_mul`).
4. **Wagner's counterexample (cited in Section 4):** `agg21_wagner_counterexample` verifies that
   for `S = {1000, 1111, 1001, 1011, 0110, 0001, 0010, 0111}` one has `ec({0, 1}^4 \ S) ≥ 3` but
   `ec({0, 1}^6 \ (S × {0}^2)) ≤ 4`, using Wagner's four hyperplanes and twelve affine-dependence
   certificates for the lower bound.
5. **Bridges to `PNP.DY22ExactHyperplaneCoverCore`:** `ec` agrees with arbitrary exact covers
   away from the full cube (`ec_le_length_of_isExactHyperplaneCover`), `ec_disjointSet_one`,
   `ec_symmetric_le_succ`, and the explicit-versus-existential contrast `agg21_dy22_contrast`.
6. **Master statements:** `agg21_exact_hyperplane_atlas` and
   `agg21_boundary_and_sharpness_controls`.
-/

set_option autoImplicit false

namespace PNP.AGG21ExactHyperplaneAtlas

open scoped BigOperators
open PNP.DY22ExactHyperplaneCoverCore PNP.AGG21ExactHyperplaneSmallMissCore
open PNP.AGG21HammingDominationAndAsympCore PNP.AGG21DimensionReductionAndLayerTheorem

/-! ## Section 1: Real-Number Forms of Theorem 2 -/

/-- **Alon's bound, real form:** `2 ^ n / n ^ 2 ≤ ec(n)` for every `n ≥ 1`. -/
theorem agg21_alon_lower_real {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ n / (n : ℝ) ^ 2 ≤ (ecN n : ℝ) := by
  have h := agg21_alon_lower hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have h' : ((2 ^ n : ℕ) : ℝ) ≤ ((n ^ 2 * ecN n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-- **Theorem 2, real form.** For any positive integer `n`,
`2 ^ (n - 2) / n ^ 2 ≤ ec(n) ≤ 2 ^ (n + 1) / n` (the exponent `n - 2` is an integer exponent, so
the statement is literally the paper's also for `n = 1`). -/
theorem agg21_theorem2_real {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℤ) - 2) / (n : ℝ) ^ 2 ≤ (ecN n : ℝ) ∧
      (ecN n : ℝ) ≤ (2 : ℝ) ^ (n + 1) / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ^ ((n : ℤ) - 2) ≤ (2 : ℝ) ^ n := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (agg21_alon_lower_real hn)
  · rw [le_div_iff₀ hnpos]
    exact_mod_cast agg21_theorem2_upper hn

/-! ## Section 2: The Two Covers of the Introduction -/

/-- **Introduction, first cover:** the `n` coordinate hyperplanes `x_i = 1` exactly cover
`{0, 1}^n \ {0}`. -/
theorem coordinate_cover_compl_zero (n : ℕ) :
    IsProperCover (List.ofFn fun i : Fin n => coordNeHyp (fun _ => false) i)
      ({fun _ => false} : Finset (Fin n → Bool))ᶜ := by
  refine ⟨fun H hH => ?_, fun x => ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hH
    exact coordNeHyp_normal_ne_zero _ i
  · simp only [Finset.mem_compl, Finset.mem_singleton, List.mem_ofFn', Set.mem_range,
      exists_exists_eq_and, coordNeHyp_containsBool]
    rw [← not_forall, not_iff_not]
    exact funext_iff

/-- The weight of a cube point as a real mismatch count against the origin. -/
theorem sum_ne_false_eq_hammingWeight {n : ℕ} (x : Fin n → Bool) :
    (∑ i, if x i ≠ false then (1 : ℝ) else 0) = (hammingWeight x : ℝ) := by
  rw [hammingWeight_cast]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

/-- **Introduction, second cover:** the `n` hyperplanes `x_1 + ⋯ + x_n = j`, `j ∈ [n]`, exactly
cover `{0, 1}^n \ {0}`. -/
theorem layer_cover_compl_zero (n : ℕ) :
    IsProperCover ((List.range n).map fun j : ℕ =>
        mismatchHyp (fun _ : Fin n => false) (fun _ => 1) ((j : ℝ) + 1))
      ({fun _ => false} : Finset (Fin n → Bool))ᶜ := by
  refine ⟨fun H hH => ?_, fun x => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hH
    rw [List.mem_range] at hj
    exact mismatchHyp_normal_ne_zero _ _ _ (i := ⟨0, by omega⟩) one_ne_zero
  · simp only [Finset.mem_compl, Finset.mem_singleton, List.mem_map, List.mem_range,
      exists_exists_and_eq_and, mismatchHyp_containsBool, sum_ne_false_eq_hammingWeight]
    have hle : hammingWeight x ≤ n := by
      have h := offCount_add_le x x
      have h2 := hammingWeight_eq_on_add_off x x
      omega
    have hzero : x = (fun _ => false) ↔ hammingWeight x = 0 := by
      constructor
      · rintro rfl
        simp [hammingWeight]
      · intro h0
        funext i
        by_contra hi
        have hmem : i ∈ Finset.univ.filter fun i : Fin n => x i = true := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases hxi : x i
          · exact absurd hxi hi
          · rfl
        have hpos : 0 < hammingWeight x := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
    rw [hzero]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h
      exact ⟨j, by omega, by rw [hj]; push_cast; ring⟩
    · rintro ⟨j, _, hj⟩ h0
      rw [h0] at hj
      have hj' : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      push_cast at hj
      linarith

/-! ## Section 3: Bridges to the Exact Covers of Diamond and Yehudayoff -/

/-- Away from the full cube, `ec` is bounded by the length of any exact cover in the sense of
`IsExactHyperplaneCover` (zero normal vectors allowed). -/
theorem ec_le_length_of_isExactHyperplaneCover {n : ℕ} {B : Finset (Fin n → Bool)}
    (hB : B ≠ Finset.univ) {C : List (AffineHyperplane ℝ n)}
    (hC : IsExactHyperplaneCover C B) : ec B ≤ C.length :=
  ec_le (exactCoverable_of_exactCover hB hC)

/-- The exact cover number of the two-bit disjointness set is `2`, restating
`disjointSet_two_exact_cover_eq_two` in terms of `ec`. -/
theorem ec_disjointSet_one : ec (disjointSet 1) = 2 := by
  classical
  obtain ⟨hcard, ⟨C, hlen, hC⟩, -, hlow⟩ := disjointSet_two_exact_cover_eq_two ℝ
  have hne : disjointSet 1 ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, card_cube] at hcard
    norm_num at hcard
  have hup : ExactCoverable (disjointSet 1) 2 := by
    have h := exactCoverable_of_exactCover hne hC
    rwa [hlen] at h
  exact le_antisymm (ec_le hup) (le_ec ⟨_, hup⟩ fun C' hC' => hlow C' hC'.2)

/-- A set depending only on the Hamming weight, other than the full cube, has exact cover number
at most `n + 1` (from `exactCover_symmetric_le_succ`). -/
theorem ec_symmetric_le_succ {n : ℕ} (S : Finset (Fin n → Bool))
    (hsym : ∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S))
    (hS : S ≠ Finset.univ) : ec S ≤ n + 1 := by
  obtain ⟨C, hlen, hC⟩ := exactCover_symmetric_le_succ (R := ℝ) S hsym
  exact (ec_le_length_of_isExactHyperplaneCover hS hC).trans hlen

/-- **Explicit versus existential.** The explicit disjointness set `D_{2h}` studied by Diamond and
Yehudayoff satisfies `ec(D_{2h}) ≤ ec(2h)`, while the counting arguments of Theorem 2 place
`ec(2h)` between `2 ^ (2h) / (2h) ^ 2` and `2 ^ (2h + 1) / (2h)` without exhibiting a hard set. -/
theorem agg21_dy22_contrast {h : ℕ} (hh : 1 ≤ h) :
    ec (disjointSet h) ≤ ecN (2 * h) ∧ 2 ^ (2 * h) ≤ (2 * h) ^ 2 * ecN (2 * h) ∧
      ecN (2 * h) * (2 * h) ≤ 2 ^ (2 * h + 1) :=
  ⟨ec_le_ecN _, agg21_alon_lower (by omega), agg21_theorem2_upper (by omega)⟩

/-! ## Section 4: The Remarks of Section 4 of the Paper -/

/-- The real vector of a cube point determines the point. -/
theorem realVec_injective {n : ℕ} {x y : Fin n → Bool} (h : realVec x = realVec y) : x = y := by
  funext i
  exact bit_eq_iff.mp (congrFun h i)

/-- **Section 4, definition of a `d`-dimensional subcube.** A set `A ⊆ {0, 1}^n` of size `2 ^ d`
forms a `d`-dimensional subcube if there are vectors `u, w₁, …, w_d ∈ ℝ^n` with
`A = {u + α₁ w₁ + ⋯ + α_d w_d : α₁, …, α_d ∈ {0, 1}}`. -/
def IsSubcube {n : ℕ} (A : Finset (Fin n → Bool)) (d : ℕ) : Prop :=
  A.card = 2 ^ d ∧ ∃ (u : Fin n → ℝ) (w : Fin d → Fin n → ℝ),
    (∀ α : Fin d → Bool, ∃ x ∈ A, realVec x = u + ∑ i, bit (α i) • w i) ∧
    ∀ x ∈ A, ∃ α : Fin d → Bool, realVec x = u + ∑ i, bit (α i) • w i

/-- For four-point sets, the paper's `2`-dimensional subcubes are exactly the parallelograms
`IsTwoSubcube` used in the proof of Lemma 6. -/
theorem isSubcube_two_iff {n : ℕ} {A : Finset (Fin n → Bool)} (hA : A.card = 4) :
    IsSubcube A 2 ↔ IsTwoSubcube A := by
  constructor
  · rintro ⟨-, u, w, hall, hex⟩
    obtain ⟨p, hp, hpv⟩ := hall ![false, false]
    obtain ⟨q, hq, hqv⟩ := hall ![true, false]
    obtain ⟨r, hr, hrv⟩ := hall ![false, true]
    obtain ⟨t, ht, htv⟩ := hall ![true, true]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bit_true, bit_false,
      one_smul, zero_smul, add_zero, zero_add] at hpv hqv hrv htv
    refine ⟨p, q, r, t, ?_, fun i => ?_⟩
    · ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨α, hα⟩ := hex x hx
        rw [Fin.sum_univ_two] at hα
        cases h0 : α 0 <;> cases h1 : α 1 <;>
          simp only [h0, h1, bit_true, bit_false, one_smul, zero_smul, add_zero, zero_add] at hα
        · exact Or.inl (realVec_injective (hα.trans hpv.symm))
        · exact Or.inr (Or.inr (Or.inl (realVec_injective (hα.trans hrv.symm))))
        · exact Or.inr (Or.inl (realVec_injective (hα.trans hqv.symm)))
        · exact Or.inr (Or.inr (Or.inr (realVec_injective (hα.trans htv.symm))))
      · rintro (h | h | h | h) <;> rw [h] <;> assumption
    · have h1 := congrFun hpv i
      have h2 := congrFun hqv i
      have h3 := congrFun hrv i
      have h4 := congrFun htv i
      simp only [realVec, Pi.add_apply] at h1 h2 h3 h4
      linarith
  · rintro ⟨p, q, r, t, rfl, hrel⟩
    refine ⟨by rw [hA]; norm_num, realVec p, ![realVec q - realVec p, realVec r - realVec p],
      fun α => ?_, fun x hx => ?_⟩
    · have hvec : realVec t = realVec p + (realVec q - realVec p) + (realVec r - realVec p) := by
        funext i
        have h := hrel i
        simp only [realVec, Pi.add_apply, Pi.sub_apply]
        linarith
      rw [Fin.sum_univ_two]
      cases h0 : α 0 <;> cases h1 : α 1 <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, bit_true, bit_false,
          one_smul, zero_smul, add_zero, zero_add]
      · exact ⟨p, by simp, rfl⟩
      · exact ⟨r, by simp, by abel⟩
      · exact ⟨q, by simp, by abel⟩
      · exact ⟨t, by simp, by rw [hvec]; abel⟩
    · have hvec : realVec t = realVec p + (realVec q - realVec p) + (realVec r - realVec p) := by
        funext i
        have h := hrel i
        simp only [realVec, Pi.add_apply, Pi.sub_apply]
        linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨![false, false], by simp [Fin.sum_univ_two]⟩
      · exact ⟨![true, false], by simp [Fin.sum_univ_two]⟩
      · exact ⟨![false, true], by simp [Fin.sum_univ_two]⟩
      · refine ⟨![true, true], ?_⟩
        rw [hvec]
        simp [Fin.sum_univ_two]
        abel

/-- **Section 4, final remark:** the sets `S ⊆ {0, 1}^n` of size `4` with
`ec({0, 1}^n \ S) = n - 2` are exactly the `2`-dimensional subcubes. -/
theorem ec_eq_sub_two_iff_isSubcube {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.card = 4) :
    ec Sᶜ = n - 2 ↔ IsSubcube S 2 :=
  (ec_eq_sub_two_iff_isTwoSubcube hS).trans (isSubcube_two_iff hS).symm

/-- A finite set of cube points is **affinely dependent** (as a set of real vectors): some
nontrivial real combination with coefficient sum zero vanishes. -/
def AffinelyDependent {n : ℕ} (S : Finset (Fin n → Bool)) : Prop :=
  ∃ μ : (Fin n → Bool) → ℝ, (∃ s ∈ S, μ s ≠ 0) ∧ ∑ s ∈ S, μ s = 0 ∧
    ∀ i, ∑ s ∈ S, μ s * bit (s i) = 0

/-- Three distinct cube points are affinely independent (a line meets the cube in at most two
points). -/
theorem not_affinelyDependent_of_card_three {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.card = 3) :
    ¬ AffinelyDependent S := by
  rintro ⟨μ, ⟨s, hs, hμs⟩, hsum, hcoord⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS
  have hsum3 : μ a + μ b + μ c = 0 := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at hsum
    linarith
  have hcoord3 : ∀ i, μ a * bit (a i) + μ b * bit (b i) + μ c * bit (c i) = 0 := by
    intro i
    have h := hcoord i
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton] at h
    linarith
  have key : ∀ (x y z : Fin n → Bool) (μx μy μz : ℝ), x ≠ y → μx + μy + μz = 0 →
      (∀ i, μx * bit (x i) + μy * bit (y i) + μz * bit (z i) = 0) → μx = 0 ∨ μy = 0 := by
    intro x y z μx μy μz hxy h0 hi
    obtain ⟨i, hne⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    have h := hi i
    cases hx : x i <;> cases hy : y i <;> cases hz : z i <;>
      simp only [hx, hy, hz, bit_true, bit_false, mul_one, mul_zero, add_zero, zero_add] at h
    · exact absurd (hx.trans hy.symm) hne
    · exact absurd (hx.trans hy.symm) hne
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact absurd (hx.trans hy.symm) hne
    · exact absurd (hx.trans hy.symm) hne
  have h1 := key a b c (μ a) (μ b) (μ c) hab hsum3 hcoord3
  have h2 := key a c b (μ a) (μ c) (μ b) hac (by linarith) fun i => by linarith [hcoord3 i]
  have h3 := key b c a (μ b) (μ c) (μ a) hbc (by linarith) fun i => by linarith [hcoord3 i]
  have hall : μ a = 0 ∧ μ b = 0 ∧ μ c = 0 := by
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> rcases h3 with h'' | h'' <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with h | h | h <;> rw [h] at hμs
  · exact hμs hall.1
  · exact hμs hall.2.1
  · exact hμs hall.2.2

/-- A two-dimensional subcube is affinely dependent: `p - q - r + t = 0`. -/
theorem affinelyDependent_of_isTwoSubcube {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.card = 4)
    (h : IsTwoSubcube S) : AffinelyDependent S := by
  obtain ⟨p, q, r, t, rfl, hrel⟩ := h
  obtain ⟨hpq, hpr, hpt, hqr, hqt, hrt⟩ := four_distinct hS
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin n → Bool) → ℝ, μ = fun s => if s = p ∨ s = t then 1 else -1 :=
    ⟨_, rfl⟩
  have hμp : μ p = 1 := by simp [hμ]
  have hμq : μ q = -1 := by simp [hμ, Ne.symm hpq, hqt]
  have hμr : μ r = -1 := by simp [hμ, Ne.symm hpr, hrt]
  have hμt : μ t = 1 := by simp [hμ]
  refine ⟨μ, ⟨p, by simp, by rw [hμp]; norm_num⟩, ?_, fun i => ?_⟩
  · rw [Finset.sum_insert (by simp [hpq, hpr, hpt]), Finset.sum_insert (by simp [hqr, hqt]),
      Finset.sum_insert (by simp [hrt]), Finset.sum_singleton, hμp, hμq, hμr, hμt]
    norm_num
  · rw [Finset.sum_insert (by simp [hpq, hpr, hpt]), Finset.sum_insert (by simp [hqr, hqt]),
      Finset.sum_insert (by simp [hrt]), Finset.sum_singleton, hμp, hμq, hμr, hμt]
    linarith [hrel i]

/-- An affinely dependent four-point set has no three-point section: applying the affine
functional of the hyperplane to the dependence isolates the excluded point, and the remaining
three points are affinely independent. -/
theorem not_hasThreeSection_of_affinelyDependent {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.card = 4) (h : AffinelyDependent S) : ¬ HasThreeSection S := by
  rintro ⟨Q, s₀, hs₀, hQs₀, hQ⟩
  obtain ⟨μ, hne, hsum, hcoord⟩ := h
  have h1 : ∑ s ∈ S, μ s * Q.evalBool s = 0 := by
    simp only [evalBool_eq_sum_bit, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    calc ∑ s ∈ S, μ s * (Q.normal i * bit (s i)) = Q.normal i * ∑ s ∈ S, μ s * bit (s i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [hcoord i, mul_zero]
  have hzero : ∑ s ∈ S, μ s * (Q.evalBool s - Q.offset) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, h1, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
  have hterm : ∀ s ∈ S, s ≠ s₀ → μ s * (Q.evalBool s - Q.offset) = 0 := fun s hs hne' => by
    have hs' : Q.evalBool s = Q.offset := hQ s hs hne'
    rw [hs', sub_self, mul_zero]
  rw [Finset.sum_eq_single_of_mem s₀ hs₀ hterm] at hzero
  have hf : Q.evalBool s₀ - Q.offset ≠ 0 := sub_ne_zero.mpr hQs₀
  have hμ0 : μ s₀ = 0 := (mul_eq_zero.mp hzero).resolve_right hf
  apply not_affinelyDependent_of_card_three (S := S.erase s₀)
    (by rw [Finset.card_erase_of_mem hs₀, hS])
  refine ⟨μ, ?_, ?_, fun i => ?_⟩
  · obtain ⟨s, hs, hμs⟩ := hne
    exact ⟨s, Finset.mem_erase.mpr ⟨fun h => hμs (h ▸ hμ0), hs⟩, hμs⟩
  · rw [← Finset.add_sum_erase S μ hs₀, hμ0, zero_add] at hsum
    exact hsum
  · have h := hcoord i
    rw [← Finset.add_sum_erase S (fun s => μ s * bit (s i)) hs₀, hμ0, zero_mul, zero_add] at h
    exact h

/-- **Algebraic characterization of the two-dimensional subcubes (`[AGG21-P2-1]`).** For a
four-point set `S ⊆ {0, 1}^n` the following are equivalent: `S` is a two-dimensional subcube;
`S` is affinely dependent; no hyperplane contains exactly three points of `S`. -/
theorem isTwoSubcube_iff_affinelyDependent {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.card = 4) :
    (IsTwoSubcube S ↔ AffinelyDependent S) ∧ (AffinelyDependent S ↔ ¬ HasThreeSection S) := by
  have h1 : IsTwoSubcube S → AffinelyDependent S := affinelyDependent_of_isTwoSubcube hS
  have h2 : AffinelyDependent S → ¬ HasThreeSection S :=
    not_hasThreeSection_of_affinelyDependent hS
  have h3 : ¬ HasThreeSection S → IsTwoSubcube S := fun h => by
    by_contra hsub
    exact h ((hasThreeSection_iff_not_isTwoSubcube hS).mpr hsub)
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨h2, fun h => h1 (h3 h)⟩⟩

/-- Deleting an inserted coordinate. -/
theorem delCoord_insertNth {n : ℕ} (i : Fin (n + 1)) (c : Bool) (y : Fin n → Bool) :
    delCoord i (Fin.insertNth i c y : Fin (n + 1) → Bool) = y := by
  funext k
  simp [delCoord]

/-- **The valid half of the retracted padding conjecture of Section 4.** Appending a coordinate
that is zero on `S` costs at most one hyperplane:
`ec({0, 1}^(n+1) \ (S × {0})) ≤ ec({0, 1}^n \ S) + 1`.  Equality, conjectured in the first version
of the paper, fails in general (`agg21_wagner_counterexample`). -/
theorem ec_compl_pad_le {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty) (i : Fin (n + 1)) :
    ec (S.image fun y => (Fin.insertNth i false y : Fin (n + 1) → Bool))ᶜ ≤ ec Sᶜ + 1 := by
  have hred : RedAt (S.image fun y => (Fin.insertNth i false y : Fin (n + 1) → Bool)) i := by
    refine Or.inl ⟨false, fun s hs => ?_⟩
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hs
    simp
  have himg : (S.image fun y => (Fin.insertNth i false y : Fin (n + 1) → Bool)).image
      (delCoord i) = S := by
    rw [Finset.image_image]
    have hid : (delCoord i ∘ fun y => (Fin.insertNth i false y : Fin (n + 1) → Bool)) = id := by
      funext y
      exact delCoord_insertNth i false y
    rw [hid, Finset.image_id]
  have hcov : ExactCoverable ((S.image fun y => (Fin.insertNth i false y : Fin (n + 1) → Bool)).image
      (delCoord i))ᶜ (ec Sᶜ) := by
    rw [himg]
    exact exactCoverable_ec (exists_exactCoverable_compl hS)
  exact ec_le (hred.exactCoverable hcov)

/-- `2 n ^ 3 ≤ 2 ^ n` for `n ≥ 12`. -/
theorem two_mul_cube_le_two_pow {n : ℕ} (hn : 12 ≤ n) : 2 * n ^ 3 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : 2 * (12 + d + 1) ^ 3 + 2 * (1259 + 357 * d + 33 * d ^ 2 + d ^ 3) =
        2 * (2 * (12 + d) ^ 3) := by ring
    calc 2 * (12 + d + 1) ^ 3 ≤ 2 * (2 * (12 + d) ^ 3) := Nat.le.intro h1
      _ ≤ 2 * 2 ^ (12 + d) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (12 + d + 1) := by ring

/-- **Section 4:** there is no constant `C` with `ec(n, k) ≤ n + C` for all `n` and `k`, by the
lower bound of Theorem 2. -/
theorem agg21_no_additive_constant (C : ℕ) : ∃ n k : ℕ, n + C < ecK n k := by
  have h1 : 2 * (C + 12) ^ 3 ≤ 2 ^ (C + 12) := two_mul_cube_le_two_pow (by omega)
  have h2 := agg21_alon_lower (n := C + 12) (by omega)
  have h3 : (C + 12) + C < ecN (C + 12) := by
    by_contra hcon
    push Not at hcon
    have h4 : (C + 12) ^ 2 * ecN (C + 12) ≤ (C + 12) ^ 2 * ((C + 12) + C) :=
      Nat.mul_le_mul_left _ hcon
    have h5 : (C + 12) ^ 2 * ((C + 12) + C) < (C + 12) ^ 2 * (2 * (C + 12)) :=
      (Nat.mul_lt_mul_left (by positivity)).mpr (by omega)
    have h6 : (C + 12) ^ 2 * (2 * (C + 12)) = 2 * (C + 12) ^ 3 := by ring
    omega
  obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Finset (Fin (C + 12) → Bool))) Finset.univ_nonempty ec
  have h6 := ec_compl_le_ecK Bᶜ
  rw [compl_compl] at h6
  have h7 : ecN (C + 12) = ec B := hB
  exact ⟨C + 12, Bᶜ.card, by omega⟩

/-- **Section 4, cylinders over intersection patterns.** If `P` is an intersection pattern of
`{0, 1}^n`, then the cylinder `{x : x with coordinate i deleted ∈ P}` is an intersection pattern
of `{0, 1}^(n + 1)` with twice as many points. -/
theorem isPattern_cylinder {n : ℕ} {P : Finset (Fin n → Bool)} (hP : IsPattern P)
    (i : Fin (n + 1)) :
    IsPattern (Finset.univ.filter fun x : Fin (n + 1) → Bool => delCoord i x ∈ P) ∧
      (Finset.univ.filter fun x : Fin (n + 1) → Bool => delCoord i x ∈ P).card = 2 * P.card := by
  obtain ⟨⟨y, hy⟩, H, hH0, hH⟩ := hP
  refine ⟨⟨⟨Fin.insertNth i false y, ?_⟩, liftHyp i H, liftHyp_normal_ne_zero i hH0, fun x => ?_⟩,
    ?_⟩
  · rw [Finset.mem_filter, delCoord_insertNth]
    exact ⟨Finset.mem_univ _, hy⟩
  · rw [Finset.mem_filter, liftHyp_containsBool, ← hH]
    simp
  · have himg : (Finset.univ.filter fun x : Fin (n + 1) → Bool => delCoord i x ∈ P) =
        ((Finset.univ : Finset Bool) ×ˢ P).image
          fun cy : Bool × (Fin n → Bool) => (Fin.insertNth i cy.1 cy.2 : Fin (n + 1) → Bool) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · intro hx
        exact ⟨x i, delCoord i x, hx, Fin.insertNth_self_removeNth i x⟩
      · rintro ⟨c, z, hz, rfl⟩
        rwa [delCoord_insertNth]
    rw [himg, Finset.card_image_of_injective, Finset.card_product, Finset.card_univ,
      Fintype.card_bool]
    rintro ⟨c, z⟩ ⟨c', z'⟩ h
    have h1 := congrFun h i
    have h2 : z = z' := by
      funext k
      have h3 := congrFun h (i.succAbove k)
      simpa using h3
    simp only [Fin.insertNth_apply_same] at h1
    rw [h1, h2]

/-- **Section 4:** if `B` is a nonempty intersection pattern of `{0, 1}^n`, then `{0, 1}^a × B` is
an intersection pattern of `{0, 1}^(n + a)` with `2 ^ a · |B|` points. -/
theorem exists_pattern_pow_mul {n : ℕ} {P : Finset (Fin n → Bool)} (hP : IsPattern P) (a : ℕ) :
    ∃ P' : Finset (Fin (n + a) → Bool), IsPattern P' ∧ P'.card = 2 ^ a * P.card := by
  induction a with
  | zero => exact ⟨P, hP, by simp⟩
  | succ a ih =>
    obtain ⟨P', hP', hcard⟩ := ih
    obtain ⟨hpat, hc⟩ := isPattern_cylinder hP' (0 : Fin (n + a + 1))
    exact ⟨_, hpat, by rw [hc, hcard]; ring⟩

/-! ## Section 5: Wagner's Counterexample to the Padding Conjecture (Section 4) -/

/-- Boolean membership test for the set
`{1000, 1111, 1001, 1011, 0110, 0001, 0010, 0111} ⊆ {0, 1}^4` of Wagner's counterexample. -/
def inWagner (a b c d : Bool) : Bool :=
  (a && !b && !c && !d) || (a && b && c && d) || (a && !b && !c && d) || (a && !b && c && d) ||
    (!a && b && c && !d) || (!a && !b && !c && d) || (!a && !b && c && !d) || (!a && b && c && d)

/-- Wagner's set `S = {1000, 1111, 1001, 1011, 0110, 0001, 0010, 0111} ⊆ {0, 1}^4`. -/
def wagnerS4 : Finset (Fin 4 → Bool) :=
  Finset.univ.filter fun x => inWagner (x 0) (x 1) (x 2) (x 3) = true

/-- The padded set `S × {0}^2 ⊆ {0, 1}^6`. -/
def wagnerS6 : Finset (Fin 6 → Bool) :=
  Finset.univ.filter fun x => (!x 4 && !x 5 && inWagner (x 0) (x 1) (x 2) (x 3)) = true

/-- An integer hyperplane `c₀ x₁ + ⋯ + c₅ x₆ = off` of `ℝ^6`. -/
def hyp6 (c0 c1 c2 c3 c4 c5 off : ℤ) : AffineHyperplane ℝ 6 :=
  ⟨![(c0 : ℝ), (c1 : ℝ), (c2 : ℝ), (c3 : ℝ), (c4 : ℝ), (c5 : ℝ)], (off : ℝ)⟩

/-- Membership in `hyp6` is an integer equation in the six coordinates. -/
theorem hyp6_containsBool (c0 c1 c2 c3 c4 c5 off : ℤ) (x : Fin 6 → Bool) :
    (hyp6 c0 c1 c2 c3 c4 c5 off).containsBool x ↔
      cond (x 0) c0 0 + cond (x 1) c1 0 + cond (x 2) c2 0 + cond (x 3) c3 0 + cond (x 4) c4 0 +
        cond (x 5) c5 0 = off := by
  unfold AffineHyperplane.containsBool
  rw [evalBool_eq_sum_bit, Fin.sum_univ_six, ← Int.cast_inj (α := ℝ)]
  push_cast [cast_cond_eq]
  simp [hyp6]

/-- Boolean form of Wagner's four hyperplanes
`-x₂ + x₅ + x₆ = 1`, `x₂ - x₃ + x₆ = 1`, `x₁ + x₂ - x₄ + x₅ + x₆ = 2`,
`2x₁ - x₂ - 2x₃ + 2x₄ + x₅ - x₆ = 0`: together they contain exactly the cube points outside
`S × {0}^2`. -/
theorem wagner_cover_check : ∀ a b c d e f : Bool,
    (decide (cond a 0 0 + cond b (-1) 0 + cond c 0 0 + cond d 0 0 + cond e 1 0 + cond f 1 0 =
        (1 : ℤ)) ||
      decide (cond a 0 0 + cond b 1 0 + cond c (-1) 0 + cond d 0 0 + cond e 0 0 + cond f 1 0 =
        (1 : ℤ)) ||
      decide (cond a 1 0 + cond b 1 0 + cond c 0 0 + cond d (-1) 0 + cond e 1 0 + cond f 1 0 =
        (2 : ℤ)) ||
      decide (cond a 2 0 + cond b (-1) 0 + cond c (-2) 0 + cond d 2 0 + cond e 1 0 +
        cond f (-1) 0 = (0 : ℤ))) =
      !(!e && !f && inWagner a b c d) := by
  decide

/-- **Wagner's four hyperplanes.** `{0, 1}^6 \ (S × {0}^2)` has a proper exact cover by four
hyperplanes. -/
theorem wagner_dim6_cover : ExactCoverable wagnerS6ᶜ 4 := by
  refine ⟨[hyp6 0 (-1) 0 0 1 1 1, hyp6 0 1 (-1) 0 0 1 1, hyp6 1 1 0 (-1) 1 1 2,
    hyp6 2 (-1) (-2) 2 1 (-1) 0], le_refl _, ?_, fun x => ?_⟩
  · intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl <;> intro h0
    · have h1 := congrFun h0 1
      simp [hyp6] at h1
    · have h1 := congrFun h0 1
      simp [hyp6] at h1
    · have h1 := congrFun h0 0
      simp [hyp6] at h1
    · have h1 := congrFun h0 0
      simp [hyp6] at h1
  · have hchk := Bool.eq_iff_iff.mp (wagner_cover_check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    simp only [Finset.mem_compl, wagnerS6, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      hyp6_containsBool, Bool.not_eq_true]
    rw [← hchk]
    tauto

/-- A hyperplane containing three cube points contains every cube point that is an affine
combination of them. -/
theorem containsBool_of_affine_three {n : ℕ} (H : AffineHyperplane ℝ n)
    (t₁ t₂ t₃ s : Fin n → Bool) (l₁ l₂ l₃ : ℝ) (hsum : l₁ + l₂ + l₃ = 1)
    (hc : ∀ i, bit (s i) = l₁ * bit (t₁ i) + l₂ * bit (t₂ i) + l₃ * bit (t₃ i))
    (h₁ : H.containsBool t₁) (h₂ : H.containsBool t₂) (h₃ : H.containsBool t₃) :
    H.containsBool s := by
  unfold AffineHyperplane.containsBool at *
  have hlin : H.evalBool s = l₁ * H.evalBool t₁ + l₂ * H.evalBool t₂ + l₃ * H.evalBool t₃ := by
    simp only [evalBool_eq_sum_bit, hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hfac : l₁ * H.offset + l₂ * H.offset + l₃ * H.offset = (l₁ + l₂ + l₃) * H.offset := by ring
  rw [hlin, h₁, h₂, h₃, hfac, hsum, one_mul]

/-- One monochromatic triple of Wagner's lower bound: if three points `t₁, t₂, t₃` outside `S`
have a point `s ∈ S` in their affine hull and are all on `H₁` or all off `H₁`, then two
hyperplanes `H₁, H₂` cannot exactly cover the complement of `S`. -/
theorem wagner_triple {H₁ H₂ : AffineHyperplane ℝ 4}
    (hcov : ∀ x, x ∉ wagnerS4 → H₁.containsBool x ∨ H₂.containsBool x)
    (hH₁ : ∀ x, H₁.containsBool x → x ∉ wagnerS4) (hH₂ : ∀ x, H₂.containsBool x → x ∉ wagnerS4)
    (t₁ t₂ t₃ s : Fin 4 → Bool) (hs : s ∈ wagnerS4) (ht₁ : t₁ ∉ wagnerS4) (ht₂ : t₂ ∉ wagnerS4)
    (ht₃ : t₃ ∉ wagnerS4)
    (hbad : ∀ H : AffineHyperplane ℝ 4, H.containsBool t₁ → H.containsBool t₂ →
      H.containsBool t₃ → H.containsBool s)
    (h : (H₁.containsBool t₁ ∧ H₁.containsBool t₂ ∧ H₁.containsBool t₃) ∨
      (¬ H₁.containsBool t₁ ∧ ¬ H₁.containsBool t₂ ∧ ¬ H₁.containsBool t₃)) : False := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hH₁ s (hbad H₁ h1 h2 h3) hs
  · exact hH₂ s (hbad H₂ ((hcov t₁ ht₁).resolve_left h1) ((hcov t₂ ht₂).resolve_left h2)
      ((hcov t₃ ht₃).resolve_left h3)) hs

/-- **Two-colouring obstruction.** In every two-colouring of the eight points
`0000, 0011, 0100, 0101, 1010, 1100, 1101, 1110` outside Wagner's set, one of twelve triples
(each having a point of `S` in its affine hull) is monochromatic. -/
theorem wagner_coloring : ∀ m0 m1 m2 m3 m4 m5 m6 m7 : Bool,
    ((m0 && m2 && m6) || (!m0 && !m2 && !m6)) || ((m0 && m3 && m4) || (!m0 && !m3 && !m4)) ||
    ((m1 && m4 && m7) || (!m1 && !m4 && !m7)) || ((m1 && m5 && m6) || (!m1 && !m5 && !m6)) ||
    ((m2 && m4 && m5) || (!m2 && !m4 && !m5)) || ((m3 && m4 && m6) || (!m3 && !m4 && !m6)) ||
    ((m3 && m5 && m7) || (!m3 && !m5 && !m7)) || ((m3 && m6 && m7) || (!m3 && !m6 && !m7)) ||
    ((m4 && m5 && m6) || (!m4 && !m5 && !m6)) || ((m4 && m5 && m7) || (!m4 && !m5 && !m7)) ||
    ((m4 && m6 && m7) || (!m4 && !m6 && !m7)) || ((m5 && m6 && m7) || (!m5 && !m6 && !m7)) =
      true := by
  decide

/-- **Wagner's lower bound in dimension four, two hyperplanes.** No two hyperplanes exactly cover
`{0, 1}^4 \ S`. -/
theorem wagner_dim4_two_hyperplanes {H₁ H₂ : AffineHyperplane ℝ 4}
    (hcov : ∀ x, x ∉ wagnerS4 → H₁.containsBool x ∨ H₂.containsBool x)
    (hH₁ : ∀ x, H₁.containsBool x → x ∉ wagnerS4) (hH₂ : ∀ x, H₂.containsBool x → x ∉ wagnerS4) :
    False := by
  classical
  have hp0 : (![false, false, false, false] : Fin 4 → Bool) ∉ wagnerS4 := by simp [wagnerS4, inWagner]
  have hp1 : (![false, false, true, true] : Fin 4 → Bool) ∉ wagnerS4 := by simp [wagnerS4, inWagner]
  have hp2 : (![false, true, false, false] : Fin 4 → Bool) ∉ wagnerS4 := by simp [wagnerS4, inWagner]
  have hp3 : (![false, true, false, true] : Fin 4 → Bool) ∉ wagnerS4 := by simp [wagnerS4, inWagner]
  have hp4 : (![true, false, true, false] : Fin 4 → Bool) ∉ wagnerS4 := by simp [wagnerS4, inWagner]
  have hp5 : (![true, true, false, false] : Fin 4 → Bool) ∉ wagnerS4 := by simp [wagnerS4, inWagner]
  have hp6 : (![true, true, false, true] : Fin 4 → Bool) ∉ wagnerS4 := by simp [wagnerS4, inWagner]
  have hp7 : (![true, true, true, false] : Fin 4 → Bool) ∉ wagnerS4 := by simp [wagnerS4, inWagner]
  have key := wagner_coloring
    (decide (H₁.containsBool ![false, false, false, false]))
    (decide (H₁.containsBool ![false, false, true, true]))
    (decide (H₁.containsBool ![false, true, false, false]))
    (decide (H₁.containsBool ![false, true, false, true]))
    (decide (H₁.containsBool ![true, false, true, false]))
    (decide (H₁.containsBool ![true, true, false, false]))
    (decide (H₁.containsBool ![true, true, false, true]))
    (decide (H₁.containsBool ![true, true, true, false]))
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, and_assoc] at key
  rcases key with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![true, false, false, true]
      (by simp [wagnerS4, inWagner]) hp0 hp2 hp6
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 (-1) 1 (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![true, true, true, true]
      (by simp [wagnerS4, inWagner]) hp0 hp3 hp4
      (fun H => containsBool_of_affine_three H _ _ _ _ (-1) 1 1 (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![false, true, true, true]
      (by simp [wagnerS4, inWagner]) hp1 hp4 hp7
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 (-1) 1 (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![false, false, true, false]
      (by simp [wagnerS4, inWagner]) hp1 hp5 hp6
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 1 (-1) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![false, false, true, false]
      (by simp [wagnerS4, inWagner]) hp2 hp4 hp5
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 1 (-1) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![false, false, true, false]
      (by simp [wagnerS4, inWagner]) hp3 hp4 hp6
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 1 (-1) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![false, true, true, true]
      (by simp [wagnerS4, inWagner]) hp3 hp5 hp7
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 (-1) 1 (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![false, true, true, false]
      (by simp [wagnerS4, inWagner]) hp3 hp6 hp7
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 (-1) 1 (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![true, false, true, true]
      (by simp [wagnerS4, inWagner]) hp4 hp5 hp6
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 (-1) 1 (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![true, false, false, false]
      (by simp [wagnerS4, inWagner]) hp4 hp5 hp7
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 1 (-1) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![true, false, false, true]
      (by simp [wagnerS4, inWagner]) hp4 hp6 hp7
      (fun H => containsBool_of_affine_three H _ _ _ _ 1 1 (-1) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h
  · exact wagner_triple hcov hH₁ hH₂ _ _ _ ![true, true, true, true]
      (by simp [wagnerS4, inWagner]) hp5 hp6 hp7
      (fun H => containsBool_of_affine_three H _ _ _ _ (-1) 1 1 (by norm_num)
        (by intro i; fin_cases i <;> norm_num)) h

/-- **Wagner's lower bound in dimension four.** Every exact cover of `{0, 1}^4 \ S` (zero normal
vectors allowed) has at least three hyperplanes. -/
theorem wagner_dim4_lower {C : List (AffineHyperplane ℝ 4)}
    (hC : IsExactHyperplaneCover C wagnerS4ᶜ) : 3 ≤ C.length := by
  have hmem : ∀ H ∈ C, ∀ x, H.containsBool x → x ∉ wagnerS4 := fun H hH x hx =>
    Finset.mem_compl.mp ((hC x).mpr ⟨H, hH, hx⟩)
  have hcov : ∀ x, x ∉ wagnerS4 → ∃ H ∈ C, H.containsBool x := fun x hx =>
    (hC x).mp (Finset.mem_compl.mpr hx)
  have hp0 : (![false, false, false, false] : Fin 4 → Bool) ∉ wagnerS4 := by simp [wagnerS4, inWagner]
  rcases C with _ | ⟨A, _ | ⟨B, _ | ⟨D, rest⟩⟩⟩
  · obtain ⟨H, hH, -⟩ := hcov _ hp0
    exact absurd hH List.not_mem_nil
  · exfalso
    refine wagner_dim4_two_hyperplanes (H₁ := A) (H₂ := A) (fun x hx => ?_)
      (hmem A List.mem_cons_self) (hmem A List.mem_cons_self)
    obtain ⟨H, hH, hxH⟩ := hcov x hx
    rw [List.mem_singleton] at hH
    rw [hH] at hxH
    exact Or.inl hxH
  · exfalso
    refine wagner_dim4_two_hyperplanes (H₁ := A) (H₂ := B) (fun x hx => ?_)
      (hmem A List.mem_cons_self) (hmem B (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨H, hH, hxH⟩ := hcov x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with h | h <;> rw [h] at hxH
    · exact Or.inl hxH
    · exact Or.inr hxH
  · simp

/-- **Wagner's counterexample (Section 4 of the paper).** For Wagner's set `S ⊆ {0, 1}^4`,
`ec({0, 1}^4 \ S) ≥ 3` while `ec({0, 1}^6 \ (S × {0}^2)) ≤ 4`; hence
`ec({0, 1}^6 \ (S × {0}^2)) < ec({0, 1}^4 \ S) + 2`, refuting the padding conjecture of the first
version of the paper. -/
theorem agg21_wagner_counterexample :
    3 ≤ ec wagnerS4ᶜ ∧ ec wagnerS6ᶜ ≤ 4 ∧ ec wagnerS6ᶜ < ec wagnerS4ᶜ + 2 := by
  have h4 : 3 ≤ ec wagnerS4ᶜ :=
    le_ec ⟨_, exactCoverable_card (by norm_num) _⟩ fun C hC => wagner_dim4_lower hC.2
  have h6 : ec wagnerS6ᶜ ≤ 4 := ec_le wagner_dim6_cover
  exact ⟨h4, h6, by omega⟩

/-! ## Section 6: Master Statements -/

/-- **Atlas of the main results of the paper.** Theorem 1, the Section 4 subcube characterization,
Proposition 7, Lemma 8, Theorem 3, Lemma 9, Lemma 10, Theorem 2, and Alon's bound. -/
theorem agg21_exact_hyperplane_atlas :
    (∀ (n : ℕ) (S : Finset (Fin n → Bool)), ((S.card = 2 ∨ S.card = 3) → ec Sᶜ = n - 1) ∧
      (S.card = 4 →
        (HasThreeSection S → ec Sᶜ = n - 1) ∧ (¬ HasThreeSection S → ec Sᶜ = n - 2))) ∧
    (∀ (n : ℕ) (S : Finset (Fin n → Bool)), S.card = 4 → (ec Sᶜ = n - 2 ↔ IsTwoSubcube S)) ∧
    (∀ (n i : ℕ) (b : Fin n → Bool), b ∈ layer n i →
      ec ((layer n i).erase b) = min i (n - i)) ∧
    (∀ n k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ n + 1 → ecK (n + 1) k ≤ 1 + ecK n k) ∧
    (∀ n k : ℕ, 1 ≤ k → 2 ^ k ≤ n →
      n - Nat.log 2 k ≤ ecK n k ∧ ecK n k ≤ n - 2 ^ k + ecK (2 ^ k) k) ∧
    (∀ n : ℕ, (patterns n).card ≤ 2 ^ (n ^ 2)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ D : Finset (Fin n → Bool), IsTotalDominating D ∧ D.card * n ≤ 2 ^ (n + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → 2 ^ (n - 2) ≤ n ^ 2 * ecN n ∧ ecN n * n ≤ 2 ^ (n + 1)) ∧
    (∀ n : ℕ, 1 ≤ n → 2 ^ n ≤ n ^ 2 * ecN n) :=
  ⟨fun _ S => agg21_theorem1 S, fun _ _ hS => ec_eq_sub_two_iff_isTwoSubcube hS,
    fun _ _ b hb => agg21_prop7 b hb, fun _ _ hk hn => agg21_lemma8 hk hn,
    fun _ _ hk hn => agg21_theorem3 hk hn, card_patterns_le, fun _ hn => agg21_lemma10 hn,
    fun _ hn => agg21_theorem2 hn, fun _ hn => agg21_alon_lower hn⟩

/-- **Boundary and sharpness controls.** The printed cover of Proposition 7 fails
(`[AGG21-E5]`), pullbacks along the embedding of Proposition 7 can have zero normal vector
(`[AGG21-P2-1]`), the deletion claim of Lemma 8 fails below its guard (`[AGG21-E6]`), and the
nonemptiness requirement in Lemma 9 is needed (`[AGG21-E6]`). -/
theorem agg21_boundary_and_sharpness_controls :
    (∀ (n : ℕ) (b : Fin n → Bool), 0 < hammingWeight b →
      (twoWeightHyp b 1 0 0).containsBool (fun _ => false) ∧
        (fun _ => false) ∉ (layer n (hammingWeight b)).erase b) ∧
    (∃ (b : Fin 4 → Bool) (p q : Fin 1 → Fin 4) (H : AffineHyperplane ℝ 4),
      H.normal ≠ 0 ∧ (layerPullback b p q H).normal = 0 ∧ (layerPullback b p q H).offset = 1) ∧
    (∀ (S : Finset (Fin 2 → Bool)) (i : Fin 2), (S.image (delCoord i)).card ≤ 2) ∧
    ((patterns 1).card = 2 ∧
      ∃ H : AffineHyperplane ℝ 1, H.normal ≠ 0 ∧ ∀ x, ¬ H.containsBool x) :=
  ⟨fun _ b hb => agg21_prop7_printed_cover_fails b hb, layerPullback_zero_normal_example,
    agg21_lemma8_guard_sharp, agg21_lemma9_nonempty_guard⟩

end PNP.AGG21ExactHyperplaneAtlas
