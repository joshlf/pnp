/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import PNP.BB23HomogenizationAndBalasCore
import PNP.BB23CircuitInheritanceTheorems

/-!
# BB23 Theorems 4 and 6: Fixed-Direction and All-Circuit Pointed Inheritance

This module formalizes Section 4.2 of Borgwardt and Brugger (2024), establishing
characterizations of circuit inheritance for nonempty pointed rational polyhedra:

- **BB23 Theorem 6 (`thm6_single_direction_inherited_iff`):** For any nonempty pointed
  rational polyhedron `P ⊆ ℚ^n` and nonzero direction `g : Fin n → ℚ`, `g` is an edge
  direction of `P` if and only if `g ∈ π(C(Q))` for every nonempty pointed rational
  polyhedron `Q ⊆ ℚ^m` and linear map `π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)` with
  `π '' Q = P`. When `g` is not an edge direction of `P` (including unbounded `P`), a
  constructive rational Balas-diamond-times-orthant extension `Q = balasPoly S × ℝ^q_{≥0}`
  with a single global rational perturbation `ε > 0` realizes `P` without inheriting `g`
  (avoiding the unbounded `conv(V(P))` pitfall by embedding each diamond inside `F_{u,v}^P ⊆ P`).
- **BB23 Theorem 4 (`thm4_pointed_all_circuits_inherited_iff`):** All circuits of `P` are
  edge directions of `P` if and only if `C(P) ⊆ π(C(Q))` for all nonempty pointed rational
  extensions `(Q, π)` of `P`.
-/

namespace PNP.BB23PointedAndFixedDirectionTheorems

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.BB23HomogenizationAndBalasCore
open PNP.BB23NonInheritanceConstructionsCore
open PNP.BB23CircuitInheritanceTheorems
open scoped Matrix Pointwise

section DotAndVertexHelpers

private lemma dotProduct_self_pos {n : ℕ} {x : Fin n → ℚ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hge : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hne : x ⬝ᵥ x ≠ 0 := by
    intro h0
    apply hx; ext i
    have hle : x i * x i ≤ ∑ j : Fin n, x j * x j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hsq : x i * x i ≤ 0 := hle.trans h0.le
    exact mul_self_eq_zero.mp (le_antisymm hsq (mul_self_nonneg (x i)))
  exact lt_of_le_of_ne hge hne.symm

private lemma eq_of_isVertex_open_segment {n : ℕ} {P : Set (Fin n → ℚ)} {v a b : Fin n → ℚ}
    (hv : IsVertex P v) (ha : a ∈ P) (hb : b ∈ P) {t : ℚ} (ht0 : 0 < t) (ht1 : t < 1)
    (hcomb : v = (1 - t) • a + t • b) : a = v ∧ b = v := by
  rcases hv.2.2 with h_empty | ⟨c, δ, hle, hEq⟩
  · exfalso; have : v ∈ (∅ : Set (Fin n → ℚ)) := h_empty ▸ Set.mem_singleton v; exact this
  · have hcv : c ⬝ᵥ v = δ := by
      have hm : v ∈ {x ∈ P | c ⬝ᵥ x = δ} := hEq ▸ Set.mem_singleton v
      exact hm.2
    have hca : c ⬝ᵥ a ≤ δ := hle a ha
    have hcb : c ⬝ᵥ b ≤ δ := hle b hb
    have hdot : c ⬝ᵥ v = (1 - t) * (c ⬝ᵥ a) + t * (c ⬝ᵥ b) := by
      rw [hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hca_eq : c ⬝ᵥ a = δ := by nlinarith
    have hcb_eq : c ⬝ᵥ b = δ := by nlinarith
    have ha_mem : a ∈ ({v} : Set (Fin n → ℚ)) := hEq.symm ▸ ⟨ha, hca_eq⟩
    have hb_mem : b ∈ ({v} : Set (Fin n → ℚ)) := hEq.symm ▸ ⟨hb, hcb_eq⟩
    exact ⟨Set.mem_singleton_iff.mp ha_mem, Set.mem_singleton_iff.mp hb_mem⟩

private lemma three_collinear_vertices_false {n : ℕ} {P : Set (Fin n → ℚ)} {u v w g : Fin n → ℚ}
    (hu : IsVertex P u) (hv : IsVertex P v) (hw : IsVertex P w)
    {c1 c2 : ℚ} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    (huv : u - v = c1 • g) (hwv : w - v = c2 • g) : u = w := by
  by_cases hg : g = 0
  · subst hg
    have hu' : u = v := sub_eq_zero.mp (huv.trans (smul_zero c1))
    have hw' : w = v := sub_eq_zero.mp (hwv.trans (smul_zero c2))
    exact hu'.trans hw'.symm
  · set r : ℚ := c2 / c1
    have hr0 : r ≠ 0 := div_ne_zero hc2 hc1
    have hw_eq : w - v = r • (u - v) := by
      rw [huv, smul_smul, show r * c1 = c2 from div_mul_cancel₀ c2 hc1, hwv]
    rcases lt_trichotomy r 0 with hr_neg | hr_zero | hr_pos
    · have ht0 : 0 < (-r) / (1 - r) := div_pos (neg_pos.mpr hr_neg) (by linarith)
      have ht1 : (-r) / (1 - r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hv_comb : v = (1 - (-r) / (1 - r)) • w + ((-r) / (1 - r)) • u := by
        have hdenom : 1 - r ≠ 0 := by linarith
        ext i
        have hwi := congrFun hw_eq i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwi ⊢
        field_simp [hdenom]
        linarith
      have hvw := (eq_of_isVertex_open_segment hv hw.1 hu.1 ht0 ht1 hv_comb).1
      have huv_eq := (eq_of_isVertex_open_segment hv hw.1 hu.1 ht0 ht1 hv_comb).2
      exact huv_eq.trans hvw.symm
    · exact absurd hr_zero hr0
    · rcases lt_trichotomy r 1 with hr_lt | hr_eq | hr_gt
      · have hw_comb : w = (1 - r) • v + r • u := by
          ext i
          have hwi := congrFun hw_eq i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwi ⊢
          linarith
        have hwv_eq := (eq_of_isVertex_open_segment hw hv.1 hu.1 hr_pos hr_lt hw_comb).1
        have hwu_eq := (eq_of_isVertex_open_segment hw hv.1 hu.1 hr_pos hr_lt hw_comb).2
        exact hwu_eq
      · have hce : c2 = c1 := (div_eq_one_iff_eq hc1).mp hr_eq
        subst hce
        have h1 : u - v = w - v := huv.trans hwv.symm
        exact sub_left_inj.mp h1
      · have ht0 : 0 < (1 : ℚ) / r := div_pos zero_lt_one hr_pos
        have ht1 : (1 : ℚ) / r < 1 := (div_lt_one hr_pos).mpr hr_gt
        have hu_comb : u = (1 - 1 / r) • v + (1 / r) • w := by
          ext i
          have hwi := congrFun hw_eq i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwi ⊢
          field_simp [hr0]
          linarith
        exact (eq_of_isVertex_open_segment hu hv.1 hw.1 ht0 ht1 hu_comb).2.symm

end DotAndVertexHelpers

section SingletonAndDiamondSystems

private noncomputable def singletonSys {n : ℕ} (w : Fin n → ℚ) : LinSys n 4 n where
  A := (1 : Matrix (Fin n) (Fin n) ℚ)
  b := w
  B := 0
  d := 0

private lemma singletonSys_poly {n : ℕ} (w : Fin n → ℚ) : (singletonSys w).poly = {w} := by
  ext x
  simp only [LinSys.poly, singletonSys, Set.mem_ofPred_eq, Matrix.one_mulVec, Matrix.zero_mulVec,
    Pi.zero_apply, le_refl, implies_true, and_true, Set.mem_singleton_iff]

private lemma singletonSys_isBounded_nonempty {n : ℕ} (w : Fin n → ℚ) :
    IsBounded (singletonSys w).poly ∧ (singletonSys w).poly.Nonempty := by
  rw [singletonSys_poly]
  refine ⟨⟨∑ i : Fin n, |w i|, fun x hx i => ?_⟩, w, rfl⟩
  rw [Set.mem_singleton_iff.mp hx]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)

private lemma singletonSys_isBasicSol {n : ℕ} (w x : Fin n → ℚ)
    (hx : IsBasicSol (singletonSys w) x) : x = w := by
  simpa [IsBasicSol, singletonSys] using hx.1

private lemma singletonSys_not_isCircuit {n : ℕ} (w g : Fin n → ℚ) :
    ¬ IsCircuit (singletonSys w) g := fun ⟨hAg, hg0, _⟩ => by
  simp only [singletonSys, Matrix.one_mulVec] at hAg
  exact hg0 hAg

private noncomputable def diamondProjLM {n : ℕ} (b c : Fin n → ℚ) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun x := x - ((b ⬝ᵥ b)⁻¹ • b ⬝ᵥ x) • b - ((c ⬝ᵥ c)⁻¹ • c ⬝ᵥ x) • c
  map_add' x y := by
    simp only [dotProduct_add, add_smul]
    abel
  map_smul' r x := by
    simp only [dotProduct_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    module

private lemma diamondProjLM_apply_span {n : ℕ} {b c : Fin n → ℚ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ⬝ᵥ c = 0) (s t : ℚ) :
    diamondProjLM b c (s • b + t • c) = 0 := by
  have hbb : b ⬝ᵥ b ≠ 0 := (dotProduct_self_pos hb).ne'
  have hcc : c ⬝ᵥ c ≠ 0 := (dotProduct_self_pos hc).ne'
  have hcb : c ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbc]
  have h1 : (b ⬝ᵥ b)⁻¹ • b ⬝ᵥ (s • b + t • c) = s := by
    simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, hbc, mul_zero,
      add_zero]
    field_simp [hbb]
  have h2 : (c ⬝ᵥ c)⁻¹ • c ⬝ᵥ (s • b + t • c) = t := by
    simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcb, mul_zero,
      zero_add]
    field_simp [hcc]
  change (s • b + t • c) - ((b ⬝ᵥ b)⁻¹ • b ⬝ᵥ (s • b + t • c)) • b -
      ((c ⬝ᵥ c)⁻¹ • c ⬝ᵥ (s • b + t • c)) • c = 0
  rw [h1, h2]; abel

private noncomputable def diamondRow {n : ℕ} (b c : Fin n → ℚ) (i : Fin 4) : Fin n → ℚ :=
  let φ0 := (b ⬝ᵥ b)⁻¹ • b
  let φ1 := (c ⬝ᵥ c)⁻¹ • c
  match i with
  | 0 => φ0 + φ1
  | 1 => φ0 - φ1
  | 2 => -φ0 + φ1
  | 3 => -φ0 - φ1

private noncomputable def diamondSys {n : ℕ} (a b c : Fin n → ℚ) : LinSys n 4 n where
  A := LinearMap.toMatrix' (diamondProjLM b c)
  b := (LinearMap.toMatrix' (diamondProjLM b c)) *ᵥ a
  B := Matrix.of (fun i j => diamondRow b c i j)
  d := fun i => 1 + (Matrix.of (fun r j => diamondRow b c r j) *ᵥ a) i

private lemma diamondSys_mulVec_A_eq {n : ℕ} {a b c y : Fin n → ℚ} :
    (diamondSys a b c).A *ᵥ y = diamondProjLM b c y := by
  simp only [diamondSys, LinearMap.toMatrix'_mulVec]

private lemma diamondSys_mulVec_B_sub {n : ℕ} {a b c y : Fin n → ℚ} (i : Fin 4) :
    ((diamondSys a b c).B *ᵥ y) i - (diamondSys a b c).d i =
      diamondRow b c i ⬝ᵥ (y - a) - 1 := by
  have hi : ((diamondSys a b c).B *ᵥ y) i = diamondRow b c i ⬝ᵥ y := rfl
  have ha : (Matrix.of (fun r j => diamondRow b c r j) *ᵥ a) i = diamondRow b c i ⬝ᵥ a := rfl
  rw [hi]; simp only [diamondSys, ha, dotProduct_sub]; ring

private lemma diamondRow_dot_span {n : ℕ} {b c : Fin n → ℚ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ⬝ᵥ c = 0) (s t : ℚ) (i : Fin 4) :
    diamondRow b c i ⬝ᵥ (s • b + t • c) =
      match i with
      | 0 => s + t
      | 1 => s - t
      | 2 => -s + t
      | 3 => -s - t := by
  have hbb : b ⬝ᵥ b ≠ 0 := (dotProduct_self_pos hb).ne'
  have hcc : c ⬝ᵥ c ≠ 0 := (dotProduct_self_pos hc).ne'
  have hcb : c ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbc]
  have hφ0 : ((b ⬝ᵥ b)⁻¹ • b) ⬝ᵥ (s • b + t • c) = s := by
    simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, hbc, mul_zero,
      add_zero]
    field_simp [hbb]
  have hφ1 : ((c ⬝ᵥ c)⁻¹ • c) ⬝ᵥ (s • b + t • c) = t := by
    simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, hcb, mul_zero,
      zero_add]
    field_simp [hcc]
  fin_cases i <;>
    simp only [diamondRow, add_dotProduct, sub_dotProduct, neg_dotProduct, hφ0, hφ1]

private lemma diamondSys_ker_iff {n : ℕ} {a b c y : Fin n → ℚ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ⬝ᵥ c = 0) :
    (diamondSys a b c).A *ᵥ y = 0 ↔ ∃ s t : ℚ, y = s • b + t • c := by
  rw [diamondSys_mulVec_A_eq]
  constructor
  · intro hy
    refine ⟨(b ⬝ᵥ b)⁻¹ • b ⬝ᵥ y, (c ⬝ᵥ c)⁻¹ • c ⬝ᵥ y, ?_⟩
    have h0 : y - ((b ⬝ᵥ b)⁻¹ • b ⬝ᵥ y) • b - ((c ⬝ᵥ c)⁻¹ • c ⬝ᵥ y) • c = 0 := hy
    calc y = (y - ((b ⬝ᵥ b)⁻¹ • b ⬝ᵥ y) • b - ((c ⬝ᵥ c)⁻¹ • c ⬝ᵥ y) • c) +
          ((b ⬝ᵥ b)⁻¹ • b ⬝ᵥ y) • b + ((c ⬝ᵥ c)⁻¹ • c ⬝ᵥ y) • c := by abel
      _ = 0 + ((b ⬝ᵥ b)⁻¹ • b ⬝ᵥ y) • b + ((c ⬝ᵥ c)⁻¹ • c ⬝ᵥ y) • c := by rw [h0]
      _ = ((b ⬝ᵥ b)⁻¹ • b ⬝ᵥ y) • b + ((c ⬝ᵥ c)⁻¹ • c ⬝ᵥ y) • c := by abel
  · rintro ⟨s, t, rfl⟩
    exact diamondProjLM_apply_span hb hc hbc s t

private lemma diamondSys_poly_iff {n : ℕ} {a b c x : Fin n → ℚ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ⬝ᵥ c = 0) :
    x ∈ (diamondSys a b c).poly ↔ ∃ s t : ℚ, |s| + |t| ≤ 1 ∧ x = a + s • b + t • c := by
  constructor
  · rintro ⟨hxA, hxB⟩
    have hsub : (diamondSys a b c).A *ᵥ (x - a) = 0 := by
      rw [Matrix.mulVec_sub, hxA]
      exact sub_self _
    obtain ⟨s, t, hst⟩ := (diamondSys_ker_iff (a := a) hb hc hbc).mp hsub
    refine ⟨s, t, ?_, by
      calc x = a + (x - a) := by abel
        _ = a + (s • b + t • c) := by rw [hst]
        _ = a + s • b + t • c := by abel⟩
    have hle : ∀ i : Fin 4, diamondRow b c i ⬝ᵥ (x - a) ≤ 1 := fun i => by
      have hi := diamondSys_mulVec_B_sub (a := a) (b := b) (c := c) (y := x) i
      have hbi : ((diamondSys a b c).B *ᵥ x) i - (diamondSys a b c).d i ≤ 0 :=
        sub_nonpos.mpr (hxB i)
      linarith
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    rw [hst, diamondRow_dot_span hb hc hbc s t 0] at h0
    rw [hst, diamondRow_dot_span hb hc hbc s t 1] at h1
    rw [hst, diamondRow_dot_span hb hc hbc s t 2] at h2
    rw [hst, diamondRow_dot_span hb hc hbc s t 3] at h3
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg hs, abs_of_nonneg ht]; linarith
    · rw [abs_of_nonneg hs, abs_of_nonpos ht]; linarith
    · rw [abs_of_nonpos hs, abs_of_nonneg ht]; linarith
    · rw [abs_of_nonpos hs, abs_of_nonpos ht]; linarith
  · rintro ⟨s, t, hst, rfl⟩
    have hxa : (a + s • b + t • c) - a = s • b + t • c := by abel
    refine ⟨?_, fun i => ?_⟩
    · have h0 : (diamondSys a b c).A *ᵥ ((a + s • b + t • c) - a) = 0 :=
        (diamondSys_ker_iff (a := a) hb hc hbc).mpr ⟨s, t, hxa⟩
      rw [Matrix.mulVec_sub] at h0
      exact sub_eq_zero.mp h0
    · have hi := diamondSys_mulVec_B_sub (a := a) (b := b) (c := c) (y := a + s • b + t • c) i
      rw [hxa, diamondRow_dot_span hb hc hbc s t i] at hi
      have hbd : |s| + |t| ≤ 1 := hst
      have hs : -|s| ≤ s ∧ s ≤ |s| := neg_abs_le s |> fun h => ⟨h, le_abs_self s⟩
      have ht : -|t| ≤ t ∧ t ≤ |t| := neg_abs_le t |> fun h => ⟨h, le_abs_self t⟩
      fin_cases i <;> linarith

private lemma diamondSys_poly_eq_convexHull {n : ℕ} {a b c : Fin n → ℚ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ⬝ᵥ c = 0) :
    (diamondSys a b c).poly = convexHull ℚ ({a + b, a - b, a + c, a - c} : Set (Fin n → ℚ)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨s, t, hst, rfl⟩ := (diamondSys_poly_iff hb hc hbc).mp hx
    have h_abs_s : max s 0 + max (-s) 0 = |s| := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs, max_eq_right (by linarith), abs_of_nonneg hs, add_zero]
      · rw [max_eq_right hs, max_eq_left (by linarith), abs_of_nonpos hs, zero_add]
    have h_abs_t : max t 0 + max (-t) 0 = |t| := by
      rcases le_total 0 t with ht | ht
      · rw [max_eq_left ht, max_eq_right (by linarith), abs_of_nonneg ht, add_zero]
      · rw [max_eq_right ht, max_eq_left (by linarith), abs_of_nonpos ht, zero_add]
    have h_diff_s : max s 0 - max (-s) 0 = s := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hs, max_eq_left (by linarith)]; linarith
    have h_diff_t : max t 0 - max (-t) 0 = t := by
      rcases le_total 0 t with ht | ht
      · rw [max_eq_left ht, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right ht, max_eq_left (by linarith)]; linarith
    let rem : ℚ := 1 - (|s| + |t|)
    have hrem : 0 ≤ rem := by dsimp [rem]; linarith
    let w0 := max s 0 + rem / 2
    let w1 := max (-s) 0 + rem / 2
    let w2 := max t 0
    let w3 := max (-t) 0
    have hw0 : 0 ≤ w0 := by dsimp [w0]; linarith [le_max_right s 0]
    have hw1 : 0 ≤ w1 := by dsimp [w1]; linarith [le_max_right (-s) 0]
    have hw2 : 0 ≤ w2 := le_max_right t 0
    have hw3 : 0 ≤ w3 := le_max_right (-t) 0
    have hsum1 : w0 + w1 + w2 + w3 = 1 := by
      dsimp [w0, w1, w2, w3, rem]; linarith [h_abs_s, h_abs_t]
    have hpt : a + s • b + t • c =
        w0 • (a + b) + w1 • (a - b) + w2 • (a + c) + w3 • (a - c) := by
      have hwdiff : w0 - w1 = s := by dsimp [w0, w1]; linarith [h_diff_s]
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc a j + s * b j + t * c j
          = (w0 + w1 + w2 + w3) * a j + (w0 - w1) * b j + (w2 - w3) * c j := by
            rw [hsum1, one_mul, hwdiff, h_diff_t]
        _ = w0 * (a j + b j) + w1 * (a j - b j) + w2 * (a j + c j) + w3 * (a j - c j) := by ring
    rw [hpt]
    have hconv : Convex ℚ (convexHull ℚ ({a + b, a - b, a + c, a - c} : Set (Fin n → ℚ))) :=
      convex_convexHull ℚ _
    have hmem0 : a + b ∈ convexHull ℚ ({a + b, a - b, a + c, a - c} : Set (Fin n → ℚ)) :=
      subset_convexHull ℚ _ (by simp)
    have hmem1 : a - b ∈ convexHull ℚ ({a + b, a - b, a + c, a - c} : Set (Fin n → ℚ)) :=
      subset_convexHull ℚ _ (by simp)
    have hmem2 : a + c ∈ convexHull ℚ ({a + b, a - b, a + c, a - c} : Set (Fin n → ℚ)) :=
      subset_convexHull ℚ _ (by simp)
    have hmem3 : a - c ∈ convexHull ℚ ({a + b, a - b, a + c, a - c} : Set (Fin n → ℚ)) :=
      subset_convexHull ℚ _ (by simp)
    by_cases h23 : w2 + w3 = 0
    · have hw2z : w2 = 0 := by linarith
      have hw3z : w3 = 0 := by linarith
      rw [hw2z, hw3z, zero_smul, zero_smul, add_zero, add_zero]
      exact hconv hmem0 hmem1 hw0 hw1 (by linarith)
    · have h23_pos : 0 < w2 + w3 := lt_of_le_of_ne (by linarith) (Ne.symm h23)
      have hz23 := hconv hmem2 hmem3 (div_nonneg hw2 h23_pos.le)
        (div_nonneg hw3 h23_pos.le) (by field_simp [h23])
      have h123_pos : 0 < w1 + w2 + w3 := by linarith
      have hz123 := hconv hmem1 hz23 (div_nonneg hw1 h123_pos.le)
        (div_nonneg h23_pos.le h123_pos.le) (by field_simp [h123_pos.ne']; ring)
      have hgoal := hconv hmem0 hz123 hw0 h123_pos.le (by linarith)
      have hstep : (w1 + w2 + w3) • ((w1 / (w1 + w2 + w3)) • (a - b) +
          ((w2 + w3) / (w1 + w2 + w3)) •
            ((w2 / (w2 + w3)) • (a + c) + (w3 / (w2 + w3)) • (a - c))) =
          w1 • (a - b) + w2 • (a + c) + w3 • (a - c) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h123_pos.ne',
          mul_div_cancel₀ _ h123_pos.ne', smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ h23_pos.ne', mul_div_cancel₀ _ h23_pos.ne', add_assoc]
      rwa [hstep, ← add_assoc, ← add_assoc] at hgoal
  · refine convexHull_min ?_ (diamondSys a b c).poly_convex
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (diamondSys_poly_iff hb hc hbc).mpr ⟨1, 0, by norm_num, by simp⟩
    · exact (diamondSys_poly_iff hb hc hbc).mpr ⟨-1, 0, by norm_num, by simp [sub_eq_add_neg]⟩
    · exact (diamondSys_poly_iff hb hc hbc).mpr ⟨0, 1, by norm_num, by simp⟩
    · exact (diamondSys_poly_iff hb hc hbc).mpr ⟨0, -1, by norm_num, by simp [sub_eq_add_neg]⟩

private lemma diamondSys_isBounded_nonempty {n : ℕ} {a b c : Fin n → ℚ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ⬝ᵥ c = 0) :
    IsBounded (diamondSys a b c).poly ∧ (diamondSys a b c).poly.Nonempty := by
  refine ⟨⟨∑ i : Fin n, (|a i| + |b i| + |c i|), fun x hx i => ?_⟩,
    a + b, (diamondSys_poly_iff hb hc hbc).mpr ⟨1, 0, by norm_num, by simp⟩⟩
  obtain ⟨s, t, hst, rfl⟩ := (diamondSys_poly_iff hb hc hbc).mp hx
  have hs1 : |s| ≤ 1 := le_trans (le_add_of_nonneg_right (abs_nonneg t)) hst
  have ht1 : |t| ≤ 1 := le_trans (le_add_of_nonneg_left (abs_nonneg s)) hst
  have hsb : |s * b i| ≤ |b i| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg (b i)) hs1
  have htc : |t * c i| ≤ |c i| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg (c i)) ht1
  have hi_le : |a i + s * b i + t * c i| ≤ |a i| + |b i| + |c i| := by
    linarith [abs_add_le (a i + s * b i) (t * c i), abs_add_le (a i) (s * b i)]
  calc |(a + s • b + t • c) i| = |a i + s * b i + t * c i| := by simp
    _ ≤ |a i| + |b i| + |c i| := hi_le
    _ ≤ ∑ j : Fin n, (|a j| + |b j| + |c j|) :=
        Finset.single_le_sum (f := fun j : Fin n => |a j| + |b j| + |c j|)
          (fun j _ => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
          (Finset.mem_univ i)

private lemma diamondSys_isBasicSol {n : ℕ} {a b c y : Fin n → ℚ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ⬝ᵥ c = 0)
    (hy : IsBasicSol (diamondSys a b c) y) :
    y = a + b ∨ y = a - b ∨ y = a + c ∨ y = a - c := by
  have hsub : (diamondSys a b c).A *ᵥ (y - a) = 0 := by
    rw [Matrix.mulVec_sub, hy.1]; exact sub_self _
  obtain ⟨s, t, hst⟩ := (diamondSys_ker_iff (a := a) hb hc hbc).mp hsub
  have hy_eq : y = a + s • b + t • c := by
    calc y = a + (y - a) := by abel
      _ = a + (s • b + t • c) := by rw [hst]
      _ = a + s • b + t • c := by abel
  have hB_row : ∀ (v : Fin n → ℚ) (j : Fin 4),
      ((diamondSys a b c).B *ᵥ v) j = diamondRow b c j ⬝ᵥ v := fun _ _ => rfl
  have hbc_sub : b - c = (1 : ℚ) • b + (-1 : ℚ) • c := by module
  have hbc_add : b + c = (1 : ℚ) • b + (1 : ℚ) • c := by module
  have h12 : ((diamondSys a b c).B *ᵥ y) 1 = (diamondSys a b c).d 1 ∨
      ((diamondSys a b c).B *ᵥ y) 2 = (diamondSys a b c).d 2 := by
    by_contra hnone
    push Not at hnone
    have hAw : (diamondSys a b c).A *ᵥ (b - c) = 0 :=
      (diamondSys_ker_iff (a := a) hb hc hbc).mpr ⟨1, -1, by simp [sub_eq_add_neg]⟩
    have htight : ∀ i : Fin 4, ((diamondSys a b c).B *ᵥ y) i = (diamondSys a b c).d i →
        ((diamondSys a b c).B *ᵥ (b - c)) i = 0 := fun i hi => by
      fin_cases i
      · rw [hB_row (b - c), hbc_sub, diamondRow_dot_span hb hc hbc 1 (-1)]; norm_num
      · exact absurd hi hnone.1
      · exact absurd hi hnone.2
      · rw [hB_row (b - c), hbc_sub, diamondRow_dot_span hb hc hbc 1 (-1)]; norm_num
    have h0 := hy.2 (b - c) hAw htight
    have hb_eq_c : b = c := sub_eq_zero.mp h0
    have hbb_eq : b ⬝ᵥ b = b ⬝ᵥ c := by rw [← hb_eq_c]
    exact (dotProduct_self_pos hb).ne' (hbb_eq.trans hbc)
  have h03 : ((diamondSys a b c).B *ᵥ y) 0 = (diamondSys a b c).d 0 ∨
      ((diamondSys a b c).B *ᵥ y) 3 = (diamondSys a b c).d 3 := by
    by_contra hnone
    push Not at hnone
    have hAw : (diamondSys a b c).A *ᵥ (b + c) = 0 :=
      (diamondSys_ker_iff (a := a) hb hc hbc).mpr ⟨1, 1, by simp⟩
    have htight : ∀ i : Fin 4, ((diamondSys a b c).B *ᵥ y) i = (diamondSys a b c).d i →
        ((diamondSys a b c).B *ᵥ (b + c)) i = 0 := fun i hi => by
      fin_cases i
      · exact absurd hi hnone.1
      · rw [hB_row (b + c), hbc_add, diamondRow_dot_span hb hc hbc 1 1]; norm_num
      · rw [hB_row (b + c), hbc_add, diamondRow_dot_span hb hc hbc 1 1]; norm_num
      · exact absurd hi hnone.2
    have h0 := hy.2 (b + c) hAw htight
    have hb_eq_neg_c : b = -c := eq_neg_of_add_eq_zero_left h0
    have hneg : b ⬝ᵥ c = -(c ⬝ᵥ c) := by rw [hb_eq_neg_c, neg_dotProduct]
    rw [hbc] at hneg
    exact (dotProduct_self_pos hc).ne' (neg_eq_zero.mp hneg.symm)
  have heval12 : s - t = 1 ∨ -s + t = 1 := by
    rcases h12 with h1 | h2
    · left; have hi := diamondSys_mulVec_B_sub (a := a) (b := b) (c := c) (y := y) 1
      rw [h1, sub_self, hst, diamondRow_dot_span hb hc hbc s t 1] at hi; linarith
    · right; have hi := diamondSys_mulVec_B_sub (a := a) (b := b) (c := c) (y := y) 2
      rw [h2, sub_self, hst, diamondRow_dot_span hb hc hbc s t 2] at hi; linarith
  have heval03 : s + t = 1 ∨ -s - t = 1 := by
    rcases h03 with h0 | h3
    · left; have hi := diamondSys_mulVec_B_sub (a := a) (b := b) (c := c) (y := y) 0
      rw [h0, sub_self, hst, diamondRow_dot_span hb hc hbc s t 0] at hi; linarith
    · right; have hi := diamondSys_mulVec_B_sub (a := a) (b := b) (c := c) (y := y) 3
      rw [h3, sub_self, hst, diamondRow_dot_span hb hc hbc s t 3] at hi; linarith
  rcases heval12 with h | h <;> rcases heval03 with h' | h'
  · left; rw [hy_eq, show s = 1 by linarith, show t = 0 by linarith]; simp
  · right; right; right; rw [hy_eq, show s = 0 by linarith, show t = -1 by linarith]
    simp [sub_eq_add_neg]
  · right; right; left; rw [hy_eq, show s = 0 by linarith, show t = 1 by linarith]; simp
  · right; left; rw [hy_eq, show s = -1 by linarith, show t = 0 by linarith]
    simp [sub_eq_add_neg]

private lemma diamondSys_isCircuit {n : ℕ} {a b c h : Fin n → ℚ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ⬝ᵥ c = 0)
    (hh : IsCircuit (diamondSys a b c) h) :
    ∃ α : ℚ, α ≠ 0 ∧ (h = α • (b + c) ∨ h = α • (b - c)) := by
  rcases hh with ⟨hAh, hh0, hmin⟩
  obtain ⟨α, β, rfl⟩ := (diamondSys_ker_iff (a := a) hb hc hbc).mp hAh
  have hB : ∀ (v : Fin n → ℚ) (i : Fin 4),
      ((diamondSys a b c).B *ᵥ v) i = diamondRow b c i ⬝ᵥ v := fun _ _ => rfl
  by_cases hsum : α + β = 0
  · have hβ : β = -α := eq_neg_of_add_eq_zero_right hsum
    have hα0 : α ≠ 0 := by intro h0; apply hh0; rw [hβ, h0]; simp
    refine ⟨α, hα0, Or.inr ?_⟩
    rw [hβ, smul_sub]; simp [sub_eq_add_neg]
  · by_cases hdiff : α - β = 0
    · have hβ : β = α := sub_eq_zero.mp hdiff |>.symm
      have hα0 : α ≠ 0 := by intro h0; apply hh0; rw [hβ, h0]; simp
      refine ⟨α, hα0, Or.inl ?_⟩
      rw [hβ, smul_add]
    · exfalso
      have hAw : (diamondSys a b c).A *ᵥ (b + c) = 0 :=
        (diamondSys_ker_iff (a := a) hb hc hbc).mpr ⟨1, 1, by simp⟩
      have hw0 : b + c ≠ 0 := by
        intro h0
        have hneg : b = -c := eq_neg_of_add_eq_zero_left h0
        have : c ⬝ᵥ c = 0 := by
          have := hbc; rw [hneg, neg_dotProduct] at this; linarith
        exact (dotProduct_self_pos hc).ne' this
      have hsub : supp ((diamondSys a b c).B *ᵥ (b + c)) ⊆
          supp ((diamondSys a b c).B *ᵥ (α • b + β • c)) := by
        intro i _
        rw [mem_supp_iff, hB (α • b + β • c) i, diamondRow_dot_span hb hc hbc α β i]
        fin_cases i
        · exact hsum
        · exact hdiff
        · intro h; exact hdiff (by linarith)
        · intro h; exact hsum (by linarith)
      have heq := hmin (b + c) hAw hw0 hsub
      have h1_in : (1 : Fin 4) ∈ supp ((diamondSys a b c).B *ᵥ (α • b + β • c)) := by
        rw [mem_supp_iff, hB (α • b + β • c) 1, diamondRow_dot_span hb hc hbc α β 1]
        exact hdiff
      rw [← heq, mem_supp_iff, hB (b + c) 1, show b + c = (1 : ℚ) • b + (1 : ℚ) • c by module,
        diamondRow_dot_span hb hc hbc 1 1 1] at h1_in
      norm_num at h1_in

end SingletonAndDiamondSystems

section MinimalFaceAndRecCone

private lemma minimal_face_diamond_dir {p q n : ℕ} {P : Set (Fin n → ℚ)} (S : LinSys p q n)
    (hmin : IsMinimalDesc P S) {u v g : Fin n → ℚ}
    (hu : IsVertex P u) (hv : IsVertex P v) (hne : u ≠ v)
    {c : ℚ} (hc : c ≠ 0) (huv : u - v = c • g) (hnot_edge : ¬ IsEdgeDir P g) :
    ∃ z : Fin n → ℚ, z ≠ 0 ∧ g ⬝ᵥ z = 0 ∧
      S.A *ᵥ z = 0 ∧
      (∀ i : Fin q, (S.B *ᵥ ((1 / 2 : ℚ) • (u + v))) i = S.d i → (S.B *ᵥ z) i = 0) := by
  let m : Fin n → ℚ := (1 / 2 : ℚ) • (u + v)
  let I : Finset (Fin q) := Finset.univ.filter fun i : Fin q => (S.B *ᵥ m) i = S.d i
  have hm_mem : m ∈ P := by
    have huS : u ∈ S.poly := hmin.poly_eq.symm ▸ hu.1
    have hvS : v ∈ S.poly := hmin.poly_eq.symm ▸ hv.1
    rw [← hmin.poly_eq, show m = (1 / 2 : ℚ) • u + (1 / 2 : ℚ) • v from smul_add _ u v]
    exact S.poly_convex huS hvS (by norm_num : (0 : ℚ) ≤ 1 / 2)
      (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num)
  have huS : u ∈ S.poly := hmin.poly_eq.symm ▸ hu.1
  have hvS : v ∈ S.poly := hmin.poly_eq.symm ▸ hv.1
  have hmS : m ∈ S.poly := hmin.poly_eq.symm ▸ hm_mem
  have hI_uv : ∀ i ∈ I, (S.B *ᵥ u) i = S.d i ∧ (S.B *ᵥ v) i = S.d i := fun i hi => by
    have hmi : (S.B *ᵥ m) i = S.d i := (Finset.mem_filter.mp hi).2
    have hbu : (S.B *ᵥ u) i ≤ S.d i := huS.2 i
    have hbv : (S.B *ᵥ v) i ≤ S.d i := hvS.2 i
    have hbm : (S.B *ᵥ m) i = (1 / 2 : ℚ) * (S.B *ᵥ u) i + (1 / 2 : ℚ) * (S.B *ᵥ v) i := by
      dsimp [m]; rw [Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]; ring
    exact ⟨by linarith, by linarith⟩
  let F : Set (Fin n → ℚ) := {x ∈ P | ∀ i ∈ I, (S.B *ᵥ x) i = S.d i}
  have hsum_dot : ∀ (I' : Finset (Fin q)) (x : Fin n → ℚ),
      (∑ i ∈ I', S.B i) ⬝ᵥ x = ∑ i ∈ I', (S.B *ᵥ x) i := fun I' x => by
    have h_app : ∀ j : Fin n, (∑ i ∈ I', S.B i) j = ∑ i ∈ I', S.B i j :=
      fun j => Finset.sum_apply j I' (fun i => S.B i)
    calc (∑ i ∈ I', S.B i) ⬝ᵥ x = ∑ j : Fin n, (∑ i ∈ I', S.B i) j * x j := rfl
      _ = ∑ j : Fin n, (∑ i ∈ I', S.B i j) * x j := by simp_rw [h_app]
      _ = ∑ i ∈ I', ∑ j : Fin n, S.B i j * x j := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ i ∈ I', (S.B *ᵥ x) i := rfl
  have hF_face : IsFace P F := by
    refine ⟨fun x hx => hx.1, Or.inr ⟨∑ i ∈ I, S.B i, ∑ i ∈ I, S.d i, fun x hx => ?_, ?_⟩⟩
    · have hxS : x ∈ S.poly := hmin.poly_eq.symm ▸ hx
      calc (∑ i ∈ I, S.B i) ⬝ᵥ x = ∑ i ∈ I, (S.B *ᵥ x) i := hsum_dot I x
        _ ≤ ∑ i ∈ I, S.d i := Finset.sum_le_sum fun i _ => hxS.2 i
    · ext x
      simp only [F, Set.mem_sep_iff]
      refine ⟨fun ⟨hxP, hxI⟩ => ⟨hxP, ?_⟩, fun ⟨hxP, hsum⟩ => ⟨hxP, fun i hi => ?_⟩⟩
      · calc (∑ i ∈ I, S.B i) ⬝ᵥ x = ∑ i ∈ I, (S.B *ᵥ x) i := hsum_dot I x
          _ = ∑ i ∈ I, S.d i := Finset.sum_congr rfl fun i hi => hxI i hi
      · have hxS : x ∈ S.poly := hmin.poly_eq.symm ▸ hxP
        rw [hsum_dot I x] at hsum
        by_contra hne_i
        have hlt : (S.B *ᵥ x) i < S.d i := lt_of_le_of_ne (hxS.2 i) hne_i
        have hlt_sum : ∑ j ∈ I, (S.B *ᵥ x) j < ∑ j ∈ I, S.d j :=
          Finset.sum_lt_sum (fun j _ => hxS.2 j) ⟨i, hi, hlt⟩
        linarith
  by_contra hnone
  push Not at hnone
  have hg0 : g ≠ 0 := by
    intro h0
    apply hne; apply sub_eq_zero.mp; rw [huv, h0, smul_zero]
  have hsub_dir : ∀ w : Fin n → ℚ, S.A *ᵥ w = 0 →
      (∀ i : Fin q, (S.B *ᵥ m) i = S.d i → (S.B *ᵥ w) i = 0) →
      ∃ t : ℚ, w = t • (u - v) := fun w hwA hwB => by
    let z := (g ⬝ᵥ g) • w - (g ⬝ᵥ w) • g
    have hz_dot : g ⬝ᵥ z = 0 := by
      dsimp [z]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hgA : S.A *ᵥ g = 0 := by
      have huva : S.A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huS.1, hvS.1, sub_self]
      rw [huv, Matrix.mulVec_smul] at huva
      exact (smul_eq_zero.mp huva).resolve_left hc
    have hgB : ∀ i : Fin q, (S.B *ᵥ m) i = S.d i → (S.B *ᵥ g) i = 0 := fun i hi => by
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hsubB : (S.B *ᵥ (u - v)) i = 0 := by
        rw [Matrix.mulVec_sub, Pi.sub_apply, (hI_uv i hiI).1, (hI_uv i hiI).2, sub_self]
      rw [huv, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hsubB
      exact (mul_eq_zero.mp hsubB).resolve_left hc
    have hzA : S.A *ᵥ z = 0 := by
      dsimp [z]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hwA, hgA,
        smul_zero, smul_zero, sub_self]
    have hzB : ∀ i : Fin q, (S.B *ᵥ m) i = S.d i → (S.B *ᵥ z) i = 0 := fun i hi => by
      dsimp [z]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hwB i hi, hgB i hi,
        mul_zero, mul_zero, sub_self]
    have hz0 : z = 0 := by
      by_contra hzne
      obtain ⟨i, hi1, hi2⟩ := hnone z hzne hz_dot hzA
      exact hi2 (hzB i hi1)
    have hgg : g ⬝ᵥ g ≠ 0 := (dotProduct_self_pos hg0).ne'
    have hw_g : w = ((g ⬝ᵥ w) / (g ⬝ᵥ g)) • g := by
      have hz' : (g ⬝ᵥ g) • w = (g ⬝ᵥ w) • g := sub_eq_zero.mp hz0
      calc w = (g ⬝ᵥ g)⁻¹ • ((g ⬝ᵥ g) • w) := by rw [smul_smul, inv_mul_cancel₀ hgg, one_smul]
        _ = (g ⬝ᵥ g)⁻¹ • ((g ⬝ᵥ w) • g) := by rw [hz']
        _ = ((g ⬝ᵥ w) / (g ⬝ᵥ g)) • g := by rw [smul_smul, div_eq_inv_mul]
    refine ⟨((g ⬝ᵥ w) / (g ⬝ᵥ g)) / c, ?_⟩
    conv_lhs => rw [hw_g]
    rw [huv, smul_smul, div_mul_cancel₀ _ hc]
  have hF_eq : F = convexHull ℚ ({u, v} : Set (Fin n → ℚ)) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxS : x ∈ S.poly := hmin.poly_eq.symm ▸ hx.1
      have hxmA : S.A *ᵥ (x - m) = 0 := by rw [Matrix.mulVec_sub, hxS.1, hmS.1, sub_self]
      have hxmB : ∀ i : Fin q, (S.B *ᵥ m) i = S.d i → (S.B *ᵥ (x - m)) i = 0 := fun i hi => by
        have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [Matrix.mulVec_sub, Pi.sub_apply, hx.2 i hiI, hi, sub_self]
      obtain ⟨t, ht⟩ := hsub_dir (x - m) hxmA hxmB
      have hx_eq : x = (1 / 2 + t) • u + (1 / 2 - t) • v := by
        have h1 : x = m + t • (u - v) := by rw [← ht]; abel
        rw [h1]; dsimp [m]; module
      by_cases ht_hi : 1 / 2 < t
      · exfalso
        set θ : ℚ := 1 / (1 / 2 + t)
        have hθ0 : 0 < θ := div_pos zero_lt_one (by linarith)
        have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hu_comb : u = (1 - θ) • v + θ • x := by
          ext j
          have hxj := congrFun hx_eq j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxj ⊢
          have hden : 1 / 2 + t ≠ 0 := by linarith
          have hθm : θ * (1 / 2 + t) = 1 := one_div_mul_cancel hden
          rw [hxj]; linear_combination (v j - u j) * hθm
        exact hne (eq_of_isVertex_open_segment hu hv.1 hx.1 hθ0 hθ1 hu_comb).1.symm
      · by_cases ht_lo : t < -(1 / 2)
        · exfalso
          set θ : ℚ := 1 / (1 / 2 - t)
          have hθ0 : 0 < θ := div_pos zero_lt_one (by linarith)
          have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          have hv_comb : v = (1 - θ) • u + θ • x := by
            ext j
            have hxj := congrFun hx_eq j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxj ⊢
            have hden : 1 / 2 - t ≠ 0 := by linarith
            have hθm : θ * (1 / 2 - t) = 1 := one_div_mul_cancel hden
            rw [hxj]; linear_combination (u j - v j) * hθm
          exact hne (eq_of_isVertex_open_segment hv hu.1 hx.1 hθ0 hθ1 hv_comb).1
        · have hge := not_lt.mp ht_lo
          have hle := not_lt.mp ht_hi
          have ht_le1 : 0 ≤ 1 / 2 + t := by linarith
          have ht_le2 : 0 ≤ 1 / 2 - t := by linarith
          have hu_mem : u ∈ convexHull ℚ ({u, v} : Set (Fin n → ℚ)) :=
            subset_convexHull ℚ _ (by simp)
          have hv_mem : v ∈ convexHull ℚ ({u, v} : Set (Fin n → ℚ)) :=
            subset_convexHull ℚ _ (by simp)
          rw [hx_eq]
          exact (convex_convexHull ℚ _) hu_mem hv_mem ht_le1 ht_le2 (by linarith)
    · refine convexHull_min ?_ (by
        intro a ha b hb α β hα hβ hαβ
        refine ⟨hmin.poly_eq ▸ S.poly_convex (hmin.poly_eq.symm ▸ ha.1)
          (hmin.poly_eq.symm ▸ hb.1) hα hβ hαβ, fun i hi => ?_⟩
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ha.2 i hi, hb.2 i hi]
        linear_combination (S.d i) * hαβ)
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨hu.1, fun i hi => (hI_uv i hi).1⟩
      · exact ⟨hv.1, fun i hi => (hI_uv i hi).2⟩
  have hadj : IsAdjacent P u v := ⟨hne, hu, hv, hF_eq ▸ hF_face⟩
  exact hnot_edge ⟨hg0, Or.inr ⟨u, v, hadj, c⁻¹, inv_ne_zero hc, by
    rw [huv, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩⟩

private lemma recSet_eq_hull_finset_rays {p q n : ℕ} {P : Set (Fin n → ℚ)} (S : LinSys p q n)
    (hmin : IsMinimalDesc P S) (hpt : IsPointed S) (hne : P.Nonempty)
    {R : Finset (Fin n → ℚ)}
    (_hR1 : ∀ r ∈ R, IsExtremeRay P r)
    (hR2 : ∀ r, IsExtremeRay P r → ∃ c : ℚ, 0 < c ∧ ∃ r0 ∈ R, r = c • r0) :
    ∀ y ∈ recSet P, ∃ lam : Fin R.card → ℚ, (∀ j, 0 ≤ lam j) ∧
      y = ∑ j : Fin R.card, lam j • ((R.equivFin.symm j).1) := fun y hy => by
  have hy_cone : y ∈ S.recCone := by
    rw [← S.recSet_eq_recCone (hmin.poly_eq.symm ▸ hne), hmin.poly_eq]; exact hy
  have hy_hull : y ∈ (PointedCone.hull ℚ {r | IsExtremeRay S.poly r} : Set (Fin n → ℚ)) := by
    rw [← pointed_hcone_eq_hull_extremeRays S hpt (hmin.poly_eq.symm ▸ hne)]
    exact hy_cone
  obtain ⟨f, hsupp, hnonneg, hsum⟩ := PointedCone.mem_hull_set.mp hy_hull
  have hmain : ∀ s : Finset (Fin n → ℚ),
      (∀ m ∈ s, ∃ c : ℚ, 0 < c ∧ ∃ r0 ∈ R, m = c • r0) →
      ∀ f : (Fin n → ℚ) →₀ ℚ, (∀ m, 0 ≤ f m) → f.support ⊆ s →
      ∃ lam : Fin R.card → ℚ, (∀ j, 0 ≤ lam j) ∧
        f.sum (fun m r => r • m) = ∑ j : Fin R.card, lam j • ((R.equivFin.symm j).1) := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
      intro f _ hfs
      refine ⟨0, fun _ => le_rfl, ?_⟩
      have hfe : f = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hfs)
      simp [hfe]
    | @insert m₀ s' hm₀ ih =>
      intro f hf_nn hfs
      let f' : (Fin n → ℚ) →₀ ℚ := f.erase m₀
      have hf'_nn : ∀ m, 0 ≤ f' m := fun m => by
        dsimp [f']; by_cases hm : m = m₀ <;> simp [hm, hf_nn]
      have hf'_sub : f'.support ⊆ s' := fun m hm => by
        have hm_er : m ∈ f.support.erase m₀ := by simpa [f', Finsupp.support_erase] using hm
        have hm_p := Finset.mem_erase.mp hm_er
        exact (Finset.mem_insert.mp (hfs hm_p.2)).resolve_left hm_p.1
      obtain ⟨lam', hlam'_nn, hsum'⟩ := ih (fun m hm => hs m (Finset.mem_insert_of_mem hm)) f'
        hf'_nn hf'_sub
      obtain ⟨c, hc0, r0, hr0, hm0_eq⟩ := hs m₀ (Finset.mem_insert_self m₀ s')
      let j0 : Fin R.card := R.equivFin ⟨r0, hr0⟩
      let lam : Fin R.card → ℚ := fun j => lam' j + if j = j0 then f m₀ * c else 0
      refine ⟨lam, fun j => ?_, ?_⟩
      · dsimp [lam]; split_ifs
        · exact add_nonneg (hlam'_nn j) (mul_nonneg (hf_nn m₀) hc0.le)
        · exact add_nonneg (hlam'_nn j) le_rfl
      · have hsplit : f = Finsupp.single m₀ (f m₀) + f' := by
          ext m; dsimp [f']; by_cases hm : m = m₀ <;> simp [hm]
        have hsum_f : f.sum (fun m r => r • m) = f m₀ • m₀ + f'.sum (fun m r => r • m) := by
          conv_lhs => rw [hsplit]
          rw [Finsupp.sum_add_index' (fun a => zero_smul ℚ a) (fun a b1 b2 => add_smul b1 b2 a),
            Finsupp.sum_single_index (zero_smul ℚ m₀)]
        have hj0_val : (R.equivFin.symm j0).1 = r0 := by
          dsimp [j0]; simp
        have hrhs : (∑ j : Fin R.card, lam j • (R.equivFin.symm j).1) =
            (∑ j : Fin R.card, lam' j • (R.equivFin.symm j).1) + (f m₀ * c) • r0 := by
          simp only [lam, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hj0_val]
        rw [hsum_f, hsum', hrhs, hm0_eq, smul_smul, add_comm]
  have hf_sub_ex : ∀ m ∈ f.support, ∃ c : ℚ, 0 < c ∧ ∃ r0 ∈ R, m = c • r0 := fun m hm => by
    have hray : IsExtremeRay P m := by
      have := hsupp (Finset.mem_coe.mpr hm)
      rwa [Set.mem_ofPred_eq, hmin.poly_eq] at this
    exact hR2 m hray
  obtain ⟨lam, hlam_nn, hlam_sum⟩ := hmain f.support hf_sub_ex f hnonneg (fun _ h => h)
  exact ⟨lam, hlam_nn, hsum.symm.trans hlam_sum⟩

end MinimalFaceAndRecCone

section TheoremsSixAndFour

private lemma orthantSys_isPointed (m : ℕ) : IsPointed (orthantSys m) := by
  intro y _ hyB
  ext i
  have := congrFun hyB i
  simpa [orthantSys, Matrix.neg_mulVec, Matrix.one_mulVec] using this

private lemma eps_inv_gt_bound {ι : Type*} [Fintype ι] (A B : ι → ℚ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 < B i) (cond : ι → Prop) [DecidablePred cond] :
    let D := (1 : ℚ) + ∑ i : ι, if cond i then A i / B i else 0
    0 < D⁻¹ ∧ ∀ i, cond i → D⁻¹ * A i < B i := by
  intro D
  have hterm_nn : ∀ i : ι, 0 ≤ if cond i then A i / B i else 0 := fun i => by
    split_ifs
    · exact div_nonneg (hA i) (hB i).le
    · exact le_rfl
  have hD_ge : 1 ≤ D := le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun i _ => hterm_nn i)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge
  refine ⟨inv_pos.mpr hD_pos, fun i hi => ?_⟩
  have hle : A i / B i ≤ ∑ j : ι, (if cond j then A j / B j else 0) := by
    have := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
    rwa [ite_eq_left hi] at this
  have hlt : A i / B i < D := by dsimp [D]; linarith
  have hmul : (A i / B i) * (B i * D⁻¹) < D * (B i * D⁻¹) :=
    mul_lt_mul_of_pos_right hlt (mul_pos (hB i) (inv_pos.mpr hD_pos))
  have hBi : B i ≠ 0 := (hB i).ne'
  have hDi : D ≠ 0 := hD_pos.ne'
  calc D⁻¹ * A i = (A i / B i) * (B i * D⁻¹) := by field_simp [hBi, hDi]
    _ < D * (B i * D⁻¹) := hmul
    _ = B i := by field_simp [hDi]

private noncomputable def thm6Proj {k n q : ℕ} (Rvec : Fin q → (Fin n → ℚ)) :
    (Fin ((n + (k * n + k)) + q) → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun z := balasX (splitLeft z) + ∑ j : Fin q, splitRight z j • Rvec j
  map_add' x y := by
    simp only [balasX, splitLeft_add, splitRight_add, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [balasX, splitLeft_smul, splitRight_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum, smul_add, RingHom.id_apply]

private lemma thm6_constructive_witness {p q n : ℕ} {P : Set (Fin n → ℚ)} (SP : LinSys p q n)
    (hmin : IsMinimalDesc P SP) (hpt : IsPointed SP) (hne : P.Nonempty)
    {g : Fin n → ℚ} (hg0 : g ≠ 0) (hnot : ¬ IsEdgeDir P g) :
    ∃ (m p2 q2 : ℕ) (SQ : LinSys p2 q2 m) (π : (Fin m → ℚ) →ₗ[ℚ] Fin n → ℚ),
      IsPointed SQ ∧ SQ.poly.Nonempty ∧ π '' SQ.poly = P ∧
        g ∉ π '' {h | IsPolyCircuit SQ.poly h} := by
  classical
  obtain ⟨V, hV⟩ := finite_vertices SP
  have hV_ne : V.Nonempty := by
    obtain ⟨v0, hv0⟩ := exists_vertex_of_pointed_nonempty SP hpt (hmin.poly_eq.symm ▸ hne)
    exact ⟨v0, (hV v0).mpr (hmin.poly_eq ▸ hv0)⟩
  obtain ⟨R, hR1, hR2⟩ := finite_extremeRay_directions SP hpt (hmin.poly_eq.symm ▸ hne)
  have hV_mem : ∀ v ∈ V, IsVertex P v := fun v hv => hmin.poly_eq ▸ (hV v).mp hv
  let kV : ℕ := V.card
  let eV : V ≃ Fin kV := V.equivFin
  let vtx : Fin kV → (Fin n → ℚ) := fun i => (eV.symm i).1
  have hvtx_vtx : ∀ i : Fin kV, IsVertex P (vtx i) := fun i => hV_mem _ (eV.symm i).2
  have hvtx_inj : Function.Injective vtx := fun i j h => by
    have : eV.symm i = eV.symm j := Subtype.ext h
    exact eV.symm.injective this
  let isPair : Fin kV → Fin kV → Prop := fun i j =>
    i.val < j.val ∧ ∃ c : ℚ, c ≠ 0 ∧ vtx i - vtx j = c • g
  have hpair_uniq_right : ∀ i j1 j2 : Fin kV, isPair i j1 → isPair i j2 → j1 = j2 := by
    rintro i j1 j2 ⟨_, c1, hc1, h1⟩ ⟨_, c2, hc2, h2⟩
    apply hvtx_inj
    exact three_collinear_vertices_false (hvtx_vtx j1) (hvtx_vtx i) (hvtx_vtx j2)
      (neg_ne_zero.mpr hc1) (neg_ne_zero.mpr hc2)
      (by rw [← neg_sub, h1, neg_smul]) (by rw [← neg_sub, h2, neg_smul])
  have hpair_disj : ∀ i1 i2 j1 j2 : Fin kV, isPair i1 j1 → isPair i2 j2 →
      j1 ≠ i2 ∧ i1 ≠ j2 := by
    rintro i1 i2 j1 j2 ⟨hlt1, c1, hc1, h1⟩ ⟨hlt2, c2, hc2, h2⟩
    refine ⟨?_, ?_⟩
    · intro hji
      subst hji
      have heq := three_collinear_vertices_false (hvtx_vtx i1) (hvtx_vtx j1) (hvtx_vtx j2)
        hc1 (neg_ne_zero.mpr hc2) h1 (by rw [← neg_sub, h2, neg_smul])
      have hi12 : i1 = j2 := hvtx_inj heq
      omega
    · intro hij
      subst hij
      have heq := three_collinear_vertices_false (hvtx_vtx i2) (hvtx_vtx i1) (hvtx_vtx j1)
        hc2 (neg_ne_zero.mpr hc1) h2 (by rw [← neg_sub, h1, neg_smul])
      have hi21 : i2 = j1 := hvtx_inj heq
      omega
  have hpair_uniq_left : ∀ i1 i2 j : Fin kV, isPair i1 j → isPair i2 j → i1 = i2 := by
    rintro i1 i2 j ⟨_, c1, hc1, h1⟩ ⟨_, c2, hc2, h2⟩
    exact hvtx_inj (three_collinear_vertices_false (hvtx_vtx i1) (hvtx_vtx j) (hvtx_vtx i2)
      hc1 hc2 h1 h2)
  let K_idx : Finset (Fin kV) := Finset.univ.filter fun i : Fin kV =>
    (∃ j : Fin kV, isPair i j) ∨ (∀ j : Fin kV, ¬ isPair i j ∧ ¬ isPair j i)
  have hK_ne : K_idx.Nonempty := by
    obtain ⟨v0, hv0⟩ := hV_ne
    let r0 := eV ⟨v0, hv0⟩
    by_cases hL : ∃ l : Fin kV, isPair l r0
    · obtain ⟨l, hl⟩ := hL
      exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, Or.inl ⟨r0, hl⟩⟩⟩
    · by_cases hR : ∃ l : Fin kV, isPair r0 l
      · obtain ⟨l, hl⟩ := hR
        exact ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ r0, Or.inl ⟨l, hl⟩⟩⟩
      · exact ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ r0, Or.inr fun j =>
          ⟨fun h => hR ⟨j, h⟩, fun h => hL ⟨j, h⟩⟩⟩⟩
  let k : ℕ := K_idx.card
  have hk_pos : 0 < k := Finset.card_pos.mpr hK_ne
  let eK : K_idx ≃ Fin k := K_idx.equivFin
  let idxOf : Fin k → Fin kV := fun p => (eK.symm p).1
  have hidx_inj : Function.Injective idxOf := fun p1 p2 h =>
    eK.symm.injective (Subtype.ext h)
  have hidx_mem : ∀ p : Fin k, idxOf p ∈ K_idx := fun p => (eK.symm p).2
  have hidx_not_pair : ∀ p1 p2 : Fin k, p1 ≠ p2 →
      ¬ isPair (idxOf p1) (idxOf p2) := fun p1 p2 _ hp12 => by
    have hm2 := (Finset.mem_filter.mp (hidx_mem p2)).2
    rcases hm2 with ⟨j2, hp2⟩ | hnone
    · exact (hpair_disj (idxOf p1) (idxOf p2) (idxOf p2) j2 hp12 hp2).1 rfl
    · exact (hnone (idxOf p1)).2 hp12
  let hasPartner : Fin k → Prop := fun p => ∃ j : Fin kV, isPair (idxOf p) j
  let partnerIdx : Fin k → Fin kV := fun p =>
    if h : hasPartner p then Classical.choose h else idxOf p
  have hpartner_spec : ∀ p : Fin k, hasPartner p → isPair (idxOf p) (partnerIdx p) := by
    intro p hp; dsimp [partnerIdx]; split_ifs; exact Classical.choose_spec hp
  let uVec : Fin k → (Fin n → ℚ) := fun p => vtx (idxOf p)
  let vVec : Fin k → (Fin n → ℚ) := fun p => vtx (partnerIdx p)
  let mVec : Fin k → (Fin n → ℚ) := fun p => (1 / 2 : ℚ) • (uVec p + vVec p)
  let bVec : Fin k → (Fin n → ℚ) := fun p => (1 / 2 : ℚ) • (uVec p - vVec p)
  have hdiam_ex : ∀ p : Fin k, ∃ z : Fin n → ℚ,
      (hasPartner p → z ≠ 0 ∧ g ⬝ᵥ z = 0 ∧ SP.A *ᵥ z = 0 ∧
        ∀ i : Fin q, (SP.B *ᵥ mVec p) i = SP.d i → (SP.B *ᵥ z) i = 0) ∧
      (¬ hasPartner p → z = 0) := fun p => by
    by_cases hp : hasPartner p
    · have hp_spec := hpartner_spec p hp
      rcases hp_spec with ⟨hlt, c, hc, huv⟩
      have hne_uv : uVec p ≠ vVec p := fun h => by
        have := hvtx_inj h; omega
      obtain ⟨z, hz0, hgz, hzA, hzB⟩ := minimal_face_diamond_dir SP hmin
        (hvtx_vtx (idxOf p)) (hvtx_vtx (partnerIdx p)) hne_uv hc huv hnot
      exact ⟨z, fun _ => ⟨hz0, hgz, hzA, hzB⟩, fun h => absurd hp h⟩
    · exact ⟨0, fun h => absurd h hp, fun _ => rfl⟩
  let zVec : Fin k → (Fin n → ℚ) := fun p => Classical.choose (hdiam_ex p)
  have hzVec_p : ∀ p : Fin k, hasPartner p →
      zVec p ≠ 0 ∧ g ⬝ᵥ zVec p = 0 ∧ SP.A *ᵥ zVec p = 0 ∧
      ∀ i : Fin q, (SP.B *ᵥ mVec p) i = SP.d i → (SP.B *ᵥ zVec p) i = 0 :=
    fun p hp => (Classical.choose_spec (hdiam_ex p)).1 hp
  have hzVec_np : ∀ p : Fin k, ¬ hasPartner p → zVec p = 0 :=
    fun p hp => (Classical.choose_spec (hdiam_ex p)).2 hp
  let anchor : Fin k → Fin 3 → (Fin n → ℚ) := fun p a =>
    match a with
    | 0 => uVec p
    | 1 => vVec p
    | 2 => mVec p
  have hanchor_diff_not_g : ∀ (p1 p2 : Fin k), p1 ≠ p2 → ∀ (a1 a2 : Fin 3) (t : ℚ),
      anchor p1 a1 - anchor p2 a2 ≠ t • g := by
    intro p1 p2 hp12 a1 a2 t heq
    have hdiff_u : ∀ (p : Fin k) (a : Fin 3), ∃ s : ℚ, anchor p a - uVec p = s • g := by
      intro p a
      by_cases hp : hasPartner p
      · rcases hpartner_spec p hp with ⟨_, c, _, huv⟩
        fin_cases a
        · exact ⟨0, by simp [anchor]⟩
        · refine ⟨-c, ?_⟩
          change vVec p - uVec p = (-c) • g
          rw [← neg_sub, huv, neg_smul]
        · refine ⟨-(c / 2), ?_⟩
          change mVec p - uVec p = (-(c / 2)) • g
          have : mVec p - uVec p = -(1 / 2 : ℚ) • (uVec p - vVec p) := by
            dsimp [mVec]; module
          rw [this, huv, smul_smul]; ring_nf
      · have hvp : vVec p = uVec p := by
          dsimp [vVec, uVec, partnerIdx]; rw [dite_eq_right fun h => absurd h hp]
        fin_cases a <;> refine ⟨0, by simp [anchor, mVec, hvp]; try module⟩
    obtain ⟨s1, hs1⟩ := hdiff_u p1 a1
    obtain ⟨s2, hs2⟩ := hdiff_u p2 a2
    have hu_eq : uVec p1 - uVec p2 = (t - s1 + s2) • g := by
      calc uVec p1 - uVec p2
          = (anchor p1 a1 - anchor p2 a2) - (anchor p1 a1 - uVec p1) + (anchor p2 a2 - uVec p2) := by
            abel
        _ = t • g - s1 • g + s2 • g := by rw [heq, hs1, hs2]
        _ = (t - s1 + s2) • g := by module
    have hu_ne : uVec p1 ≠ uVec p2 := fun h => hp12 (hidx_inj (hvtx_inj h))
    have hc0 : t - s1 + s2 ≠ 0 := by
      intro h0
      apply hu_ne; apply sub_eq_zero.mp; rw [hu_eq, h0, zero_smul]
    rcases lt_trichotomy (idxOf p1).val (idxOf p2).val with hlt | heqi | hgt
    · exact hidx_not_pair p1 p2 hp12 ⟨hlt, t - s1 + s2, hc0, hu_eq⟩
    · exact hp12 (hidx_inj (Fin.ext heqi))
    · have hu_eq' : uVec p2 - uVec p1 = (-(t - s1 + s2)) • g := by
        rw [← neg_sub, hu_eq, neg_smul]
      exact hidx_not_pair p2 p1 hp12.symm ⟨hgt, -(t - s1 + s2), neg_ne_zero.mpr hc0, hu_eq'⟩
  let sepW : Fin k → Fin 3 → Fin k → Fin 3 → Fin n → ℚ := fun p1 a1 p2 a2 =>
    let Δ := anchor p1 a1 - anchor p2 a2
    (g ⬝ᵥ g) • Δ - (g ⬝ᵥ Δ) • g
  have hsepW_spec : ∀ p1 p2 : Fin k, p1 ≠ p2 → ∀ a1 a2 : Fin 3,
      sepW p1 a1 p2 a2 ≠ 0 ∧ g ⬝ᵥ sepW p1 a1 p2 a2 = 0 ∧
      0 < sepW p1 a1 p2 a2 ⬝ᵥ (anchor p1 a1 - anchor p2 a2) := by
    intro p1 p2 hp12 a1 a2
    set Δ := anchor p1 a1 - anchor p2 a2
    have hgg : 0 < g ⬝ᵥ g := dotProduct_self_pos hg0
    have hw_ne : sepW p1 a1 p2 a2 ≠ 0 := by
      intro hw0
      have h1 : (g ⬝ᵥ g) • Δ = (g ⬝ᵥ Δ) • g := sub_eq_zero.mp hw0
      have h2 : Δ = ((g ⬝ᵥ Δ) / (g ⬝ᵥ g)) • g := by
        calc Δ = (g ⬝ᵥ g)⁻¹ • ((g ⬝ᵥ g) • Δ) := by
              rw [smul_smul, inv_mul_cancel₀ hgg.ne', one_smul]
          _ = (g ⬝ᵥ g)⁻¹ • ((g ⬝ᵥ Δ) • g) := by rw [h1]
          _ = ((g ⬝ᵥ Δ) / (g ⬝ᵥ g)) • g := by rw [smul_smul, div_eq_inv_mul]
      exact hanchor_diff_not_g p1 p2 hp12 a1 a2 _ h2
    have hwg : g ⬝ᵥ sepW p1 a1 p2 a2 = 0 := by
      dsimp [sepW]
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hw_self : 0 < sepW p1 a1 p2 a2 ⬝ᵥ sepW p1 a1 p2 a2 := dotProduct_self_pos hw_ne
    have hcs : sepW p1 a1 p2 a2 ⬝ᵥ sepW p1 a1 p2 a2 =
        (g ⬝ᵥ g) * (sepW p1 a1 p2 a2 ⬝ᵥ Δ) := by
      calc sepW p1 a1 p2 a2 ⬝ᵥ sepW p1 a1 p2 a2
          = sepW p1 a1 p2 a2 ⬝ᵥ ((g ⬝ᵥ g) • Δ - (g ⬝ᵥ Δ) • g) := rfl
        _ = (g ⬝ᵥ g) * (sepW p1 a1 p2 a2 ⬝ᵥ Δ) -
            (g ⬝ᵥ Δ) * (sepW p1 a1 p2 a2 ⬝ᵥ g) := by
          rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        _ = (g ⬝ᵥ g) * (sepW p1 a1 p2 a2 ⬝ᵥ Δ) := by
          rw [show sepW p1 a1 p2 a2 ⬝ᵥ g = 0 from (dotProduct_comm _ g).trans hwg,
            mul_zero, sub_zero]
    have hwΔ : 0 < sepW p1 a1 p2 a2 ⬝ᵥ Δ := by nlinarith
    exact ⟨hw_ne, hwg, hwΔ⟩
  let sCoeff : Fin 3 → ℚ := ![0, 1, -1]
  let idxType := (Fin k × Fin q) ⊕ (Fin k × Fin 3 × Fin 3 × Fin k × Fin 3 × Fin 3)
  let A_fn : idxType → ℚ
    | Sum.inl (p, i) => |(SP.B *ᵥ zVec p) i|
    | Sum.inr (p1, a1, s1, p2, a2, s2) =>
      |sepW p1 a1 p2 a2 ⬝ᵥ (sCoeff s1 • zVec p1 - sCoeff s2 • zVec p2)|
  let B_fn : idxType → ℚ
    | Sum.inl (p, i) =>
      if (SP.B *ᵥ mVec p) i < SP.d i then SP.d i - (SP.B *ᵥ mVec p) i else 1
    | Sum.inr (p1, a1, _, p2, a2, _) =>
      if p1 = p2 then 1 else sepW p1 a1 p2 a2 ⬝ᵥ (anchor p1 a1 - anchor p2 a2)
  let condFn : idxType → Prop
    | Sum.inl (p, i) => (SP.B *ᵥ mVec p) i < SP.d i
    | Sum.inr (p1, _, _, p2, _, _) => p1 ≠ p2
  have hA_nn : ∀ t, 0 ≤ A_fn t := fun t => by
    rcases t with ⟨p, i⟩ | ⟨p1, a1, s1, p2, a2, s2⟩ <;> exact abs_nonneg _
  have hB_pos : ∀ t, 0 < B_fn t := fun t => by
    rcases t with ⟨p, i⟩ | ⟨p1, a1, s1, p2, a2, s2⟩
    · dsimp [B_fn]; split_ifs with h
      · linarith
      · exact zero_lt_one
    · dsimp [B_fn]; split_ifs with h
      · exact zero_lt_one
      · exact (hsepW_spec p1 p2 h a1 a2).2.2
  let ε : ℚ := ((1 : ℚ) + ∑ t : idxType, if condFn t then A_fn t / B_fn t else 0)⁻¹
  have hε_spec := eps_inv_gt_bound A_fn B_fn hA_nn hB_pos condFn
  have hε_pos : 0 < ε := hε_spec.1
  have hε_face : ∀ (p : Fin k) (i : Fin q), (SP.B *ᵥ mVec p) i < SP.d i →
      ε * |(SP.B *ᵥ zVec p) i| < SP.d i - (SP.B *ᵥ mVec p) i := fun p i hi => by
    have h := hε_spec.2 (Sum.inl (p, i)) hi
    dsimp [A_fn, B_fn] at h
    rwa [ite_eq_left hi] at h
  have hε_sep : ∀ (p1 p2 : Fin k), p1 ≠ p2 → ∀ a1 a2 s1 s2 : Fin 3,
      ε * |sepW p1 a1 p2 a2 ⬝ᵥ (sCoeff s1 • zVec p1 - sCoeff s2 • zVec p2)| <
        sepW p1 a1 p2 a2 ⬝ᵥ (anchor p1 a1 - anchor p2 a2) := fun p1 p2 hp a1 a2 s1 s2 => by
    have h := hε_spec.2 (Sum.inr (p1, a1, s1, p2, a2, s2)) hp
    dsimp [A_fn, B_fn] at h
    rwa [ite_eq_right hp] at h
  let S : Fin k → LinSys n 4 n := fun p =>
    if hasPartner p then diamondSys (mVec p) (bVec p) (ε • zVec p) else singletonSys (uVec p)
  have hS_diam : ∀ p : Fin k, hasPartner p →
      bVec p ≠ 0 ∧ ε • zVec p ≠ 0 ∧ bVec p ⬝ᵥ (ε • zVec p) = 0 := fun p hp => by
    obtain ⟨hlt, c, hc, huv⟩ := hpartner_spec p hp
    have hb0 : bVec p ≠ 0 := fun h => by
      have : uVec p - vVec p = 0 := by
        dsimp [bVec] at h; ext j
        have := congrFun h j
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
        linarith
      exact absurd (hvtx_inj (sub_eq_zero.mp this)) (by omega)
    have hz0 : ε • zVec p ≠ 0 := smul_ne_zero hε_pos.ne' (hzVec_p p hp).1
    have hbz : bVec p ⬝ᵥ (ε • zVec p) = 0 := by
      dsimp [bVec]
      rw [dotProduct_smul, smul_dotProduct, huv, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, (hzVec_p p hp).2.1, mul_zero, mul_zero, mul_zero]
    exact ⟨hb0, hz0, hbz⟩
  have hS_ne : ∀ p : Fin k, (S p).poly.Nonempty := fun p => by
    dsimp [S]; split_ifs with hp
    · obtain ⟨hb0, hc0, hbc⟩ := hS_diam p hp
      exact (diamondSys_isBounded_nonempty (a := mVec p) hb0 hc0 hbc).2
    · exact (singletonSys_isBounded_nonempty (uVec p)).2
  have hS_bdd : ∀ p : Fin k, IsBounded (S p).poly := fun p => by
    dsimp [S]; split_ifs with hp
    · obtain ⟨hb0, hc0, hbc⟩ := hS_diam p hp
      exact (diamondSys_isBounded_nonempty (a := mVec p) hb0 hc0 hbc).1
    · exact (singletonSys_isBounded_nonempty (uVec p)).1
  have hm_mem_P : ∀ p : Fin k, mVec p ∈ P := fun p => by
    have huS := hmin.poly_eq.symm ▸ (hvtx_vtx (idxOf p)).1
    have hvS := hmin.poly_eq.symm ▸ (hvtx_vtx (partnerIdx p)).1
    rw [← hmin.poly_eq, show mVec p = (1 / 2 : ℚ) • uVec p + (1 / 2 : ℚ) • vVec p from
      smul_add _ _ _]
    exact SP.poly_convex huS hvS (by norm_num : (0 : ℚ) ≤ 1 / 2)
      (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num)
  have hS_sub_P : ∀ p : Fin k, (S p).poly ⊆ P := fun p => by
    dsimp [S]; split_ifs with hp
    · obtain ⟨hb0, hc0, hbc⟩ := hS_diam p hp
      rw [diamondSys_poly_eq_convexHull hb0 hc0 hbc, ← hmin.poly_eq]
      refine convexHull_min ?_ SP.poly_convex
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · have hpt_eq : mVec p + bVec p = uVec p := by dsimp [mVec, bVec]; module
        rw [hpt_eq]; exact hmin.poly_eq.symm ▸ (hvtx_vtx (idxOf p)).1
      · have hpt_eq : mVec p - bVec p = vVec p := by dsimp [mVec, bVec]; module
        rw [hpt_eq]; exact hmin.poly_eq.symm ▸ (hvtx_vtx (partnerIdx p)).1
      · have hmS : mVec p ∈ SP.poly := hmin.poly_eq.symm ▸ hm_mem_P p
        have hzA_mul : SP.A *ᵥ (ε • zVec p) = 0 := by
          rw [Matrix.mulVec_smul, (hzVec_p p hp).2.2.1, smul_zero]
        have hzB_mul : SP.B *ᵥ (ε • zVec p) = ε • (SP.B *ᵥ zVec p) :=
          Matrix.mulVec_smul SP.B ε (zVec p)
        refine ⟨by rw [Matrix.mulVec_add, hzA_mul, add_zero]; exact hmS.1, fun i => ?_⟩
        rw [Matrix.mulVec_add, hzB_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : (SP.B *ᵥ mVec p) i = SP.d i
        · rw [(hzVec_p p hp).2.2.2 i hi, mul_zero, add_zero]; exact hi.le
        · have hlt : (SP.B *ᵥ mVec p) i < SP.d i := lt_of_le_of_ne (hmS.2 i) hi
          have hbd := hε_face p i hlt
          have := le_abs_self ((SP.B *ᵥ zVec p) i)
          nlinarith
      · have hmS : mVec p ∈ SP.poly := hmin.poly_eq.symm ▸ hm_mem_P p
        have hzA_mul : SP.A *ᵥ (ε • zVec p) = 0 := by
          rw [Matrix.mulVec_smul, (hzVec_p p hp).2.2.1, smul_zero]
        have hzB_mul : SP.B *ᵥ (ε • zVec p) = ε • (SP.B *ᵥ zVec p) :=
          Matrix.mulVec_smul SP.B ε (zVec p)
        refine ⟨by rw [Matrix.mulVec_sub, hzA_mul, sub_zero]; exact hmS.1, fun i => ?_⟩
        rw [Matrix.mulVec_sub, hzB_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : (SP.B *ᵥ mVec p) i = SP.d i
        · rw [(hzVec_p p hp).2.2.2 i hi, mul_zero, sub_zero]; exact hi.le
        · have hlt : (SP.B *ᵥ mVec p) i < SP.d i := lt_of_le_of_ne (hmS.2 i) hi
          have hbd := hε_face p i hlt
          have := neg_abs_le ((SP.B *ᵥ zVec p) i)
          nlinarith
    · rw [singletonSys_poly]; intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact (hvtx_vtx (idxOf p)).1
  have hV_sub_union : {v | IsVertex P v} ⊆ ⋃ p : Fin k, (S p).poly := by
    intro v hv
    have hv_mem : v ∈ V := (hV v).mpr (hmin.poly_eq.symm ▸ hv)
    let r := eV ⟨v, hv_mem⟩
    have hv_eq : vtx r = v := by dsimp [vtx, r]; simp
    rw [← hv_eq, Set.mem_iUnion]
    by_cases hL : ∃ l : Fin kV, isPair l r
    · obtain ⟨l, hl⟩ := hL
      have hl_mem : l ∈ K_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ l, Or.inl ⟨r, hl⟩⟩
      let p : Fin k := eK ⟨l, hl_mem⟩
      have hp_idx : idxOf p = l := by dsimp [idxOf, p]; simp
      have hp_has : hasPartner p := ⟨r, hp_idx ▸ hl⟩
      have hp_part : partnerIdx p = r :=
        hpair_uniq_right l (partnerIdx p) r (hp_idx ▸ hpartner_spec p hp_has) hl
      refine ⟨p, ?_⟩
      dsimp [S]; rw [ite_eq_left hp_has]
      obtain ⟨hb0, hc0, hbc⟩ := hS_diam p hp_has
      refine (diamondSys_poly_iff hb0 hc0 hbc).mpr ⟨-1, 0, by norm_num, ?_⟩
      have hvr : vVec p = vtx r := by dsimp [vVec]; rw [hp_part]
      dsimp [mVec, bVec]; rw [hvr]; module
    · by_cases hR' : ∃ l : Fin kV, isPair r l
      · obtain ⟨l, hl⟩ := hR'
        have hr_mem : r ∈ K_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inl ⟨l, hl⟩⟩
        let p : Fin k := eK ⟨r, hr_mem⟩
        have hp_idx : idxOf p = r := by dsimp [idxOf, p]; simp
        have hp_has : hasPartner p := ⟨l, hp_idx ▸ hl⟩
        refine ⟨p, ?_⟩
        dsimp [S]; rw [ite_eq_left hp_has]
        obtain ⟨hb0, hc0, hbc⟩ := hS_diam p hp_has
        refine (diamondSys_poly_iff hb0 hc0 hbc).mpr ⟨1, 0, by norm_num, ?_⟩
        have hur : uVec p = vtx r := by dsimp [uVec]; rw [hp_idx]
        dsimp [mVec, bVec]; rw [hur]; module
      · have hr_mem : r ∈ K_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ r, Or.inr fun j =>
          ⟨fun h => hR' ⟨j, h⟩, fun h => hL ⟨j, h⟩⟩⟩
        let p : Fin k := eK ⟨r, hr_mem⟩
        have hp_idx : idxOf p = r := by dsimp [idxOf, p]; simp
        have hp_nhas : ¬ hasPartner p := fun ⟨j, hj⟩ => hR' ⟨j, hp_idx ▸ hj⟩
        refine ⟨p, ?_⟩
        dsimp [S]; rw [ite_eq_right hp_nhas, singletonSys_poly, Set.mem_singleton_iff]
        dsimp [uVec]; rw [hp_idx]
  let qR : ℕ := R.card
  let Rvec : Fin qR → (Fin n → ℚ) := fun j => (R.equivFin.symm j).1
  have hR_ray : ∀ j : Fin qR, IsExtremeRay P (Rvec j) := fun j =>
    hmin.poly_eq ▸ hR1 _ (R.equivFin.symm j).2
  let SQ := prodSys (balasSys S) (orthantSys qR)
  let π := thm6Proj (k := k) Rvec
  have hBalas := prop2_balas_compact S hS_ne hS_bdd
  have hSQ_pt : IsPointed SQ := prodSys_isPointed hBalas.1 (orthantSys_isPointed qR)
  have hbalas_ne : (balasPoly S).Nonempty := by
    have : (⋃ i, (S i).poly).Nonempty := ⟨(hS_ne ⟨0, hk_pos⟩).some,
      Set.mem_iUnion.mpr ⟨⟨0, hk_pos⟩, (hS_ne ⟨0, hk_pos⟩).some_mem⟩⟩
    have hch : ((convexHull ℚ (⋃ i, (S i).poly)) : Set (Fin n → ℚ)).Nonempty :=
      this.mono (subset_convexHull ℚ _)
    rw [← hBalas.2.2] at hch
    obtain ⟨z0, hz0, _⟩ := hch.some_mem
    exact ⟨z0, hz0⟩
  have hSQ_poly : SQ.poly = prodPoly (balasPoly S) (orthantCone qR) := by
    rw [prodSys_poly, balasSys_poly, orthantSys_poly]
  have horth_ne : (orthantCone qR).Nonempty :=
    ⟨0, by rw [← orthantSys_poly]; exact ⟨by ext i; exact Fin.elim0 i, fun i => by simp [orthantSys]⟩⟩
  have hSQ_ne : SQ.poly.Nonempty := by
    rw [hSQ_poly]
    exact ⟨joinVec hbalas_ne.some horth_ne.some,
      by simp [prodPoly, hbalas_ne.some_mem, horth_ne.some_mem]⟩
  have hπ_img : π '' SQ.poly = P := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hSQ_poly] at hz
      have hx1 : balasX (splitLeft z) ∈ P := by
        have hmem : balasX (splitLeft z) ∈ convexHull ℚ (⋃ i, (S i).poly) := by
          rw [← hBalas.2.2]; exact ⟨splitLeft z, hz.1, rfl⟩
        have hP_conv : Convex ℚ P := hmin.poly_eq ▸ SP.poly_convex
        exact convexHull_min (Set.iUnion_subset fun i => hS_sub_P i) hP_conv hmem
      have hx2 : ∀ j : Fin qR, 0 ≤ splitRight z j := fun j => by
        have hz2 : splitRight z ∈ (orthantSys qR).poly := orthantSys_poly qR ▸ hz.2
        have hj := hz2.2 j
        simpa [orthantSys, Matrix.neg_mulVec, Matrix.one_mulVec] using hj
      have hr_rec : (∑ j : Fin qR, splitRight z j • Rvec j) ∈ recSet P := by
        intro y hy t ht
        have hadd : ∀ (J : Finset (Fin qR)),
            (∀ j ∈ J, 0 ≤ t * splitRight z j) →
            y + ∑ j ∈ J, (t * splitRight z j) • Rvec j ∈ P := fun J hJ => by
          induction J using Finset.induction with
          | empty => simpa using hy
          | @insert j0 J' hj0 ih =>
            have hy' := ih fun j hj => hJ j (Finset.mem_insert_of_mem hj)
            have hr0 := (hR_ray j0).2.1
            rw [Finset.sum_insert hj0, add_comm ((t * splitRight z j0) • Rvec j0), ← add_assoc]
            exact hr0 _ hy' _ (hJ j0 (Finset.mem_insert_self j0 J'))
        have hsum_eq : t • ∑ j : Fin qR, splitRight z j • Rvec j =
            ∑ j : Fin qR, (t * splitRight z j) • Rvec j := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [smul_smul]
        rw [hsum_eq]
        exact hadd Finset.univ fun j _ => mul_nonneg ht (hx2 j)
      exact hr_rec (balasX (splitLeft z)) hx1 1 zero_le_one |> fun h => by
        simpa [π, thm6Proj, one_smul] using h
    · intro hxP
      have hxS : x ∈ convexHull ℚ {v | IsVertex SP.poly v} + recSet SP.poly := by
        rw [← pointed_polyhedron_eq_conv_vertices_add_rec SP hpt (hmin.poly_eq.symm ▸ hne)]
        exact hmin.poly_eq.symm ▸ hxP
      rcases Set.mem_add.mp hxS with ⟨x0, hx0, r, hr, rfl⟩
      have hx0_conv : x0 ∈ convexHull ℚ (⋃ i, (S i).poly) :=
        convexHull_mono (by simpa [hmin.poly_eq] using hV_sub_union) hx0
      rw [← hBalas.2.2] at hx0_conv
      obtain ⟨z1, hz1, hz1_eq⟩ := hx0_conv
      obtain ⟨lam, hlam_nn, hr_eq⟩ := recSet_eq_hull_finset_rays SP hmin hpt hne
        (fun r hr => hmin.poly_eq ▸ hR1 r hr)
        (fun r hr => hR2 r (hmin.poly_eq ▸ hr)) r (hmin.poly_eq ▸ hr)
      refine ⟨joinVec z1 lam, ?_, ?_⟩
      · rw [hSQ_poly]
        refine ⟨by simpa [prodPoly, splitLeft_joinVec] using hz1, ?_⟩
        rw [← orthantSys_poly]
        refine ⟨by ext i; exact Fin.elim0 i, fun i => ?_⟩
        simpa [orthantSys, Matrix.neg_mulVec, Matrix.one_mulVec, splitRight_joinVec] using
          hlam_nn i
      · change balasX (splitLeft (joinVec z1 lam)) +
            ∑ j : Fin qR, splitRight (joinVec z1 lam) j • Rvec j = x0 + r
        rw [splitLeft_joinVec, splitRight_joinVec, hz1_eq, hr_eq]
  refine ⟨_, _, _, SQ, π, hSQ_pt, hSQ_ne, hπ_img, ?_⟩
  rintro ⟨h, hh_circ, hh_proj⟩
  obtain ⟨p_min, q_min, S_bal_min, hmin_bal⟩ := exists_minimalDesc
    (by rw [← balasSys_poly]; exact (balasSys S).isRationalPolyhedron) hbalas_ne
  have hpt_bal_min : IsPointed S_bal_min :=
    S_bal_min.isPointed_of_isBounded (hmin_bal.poly_eq.symm ▸ hbalas_ne)
      (hmin_bal.poly_eq ▸ hBalas.2.1)
  have hh_prod : IsPolyCircuit (prodPoly (balasPoly S) (orthantCone qR)) h := hSQ_poly ▸ hh_circ
  have hsplit_circ := (prop1_polyCircuits_prod hmin_bal (orthantSys_isMinimalDesc qR).1
    hpt_bal_min (orthantSys_isPointed qR) hbalas_ne horth_ne h).mp hh_prod
  rcases hsplit_circ with ⟨h_bal_circ, h_orth_zero⟩ | ⟨h_bal_zero, h_orth_circ⟩
  · have h_bal_eq : balasX (splitLeft h) = g := by
      have h0 : π h = balasX (splitLeft h) := by
        change balasX (splitLeft h) + ∑ j : Fin qR, splitRight h j • Rvec j =
          balasX (splitLeft h)
        rw [h_orth_zero]; simp
      exact h0.symm.trans hh_proj
    have hcase := lemma10_balasPoly_circuits S hS_ne hS_bdd hk_pos (splitLeft h) h_bal_circ
    rcases hcase with ⟨p0, _, _, hx_eq, hc_circ⟩ |
        ⟨p1, p2, c, v1, v2, hp12, hc0, _, _, _, hv1, hv2, _, _, hx_eq⟩
    · have hg_circ : IsCircuit (S p0) g := by rwa [← h_bal_eq, hx_eq]
      by_cases hp0 : hasPartner p0
      · dsimp [S] at hg_circ; rw [ite_eq_left hp0] at hg_circ
        obtain ⟨hb0, hc0, hbc⟩ := hS_diam p0 hp0
        obtain ⟨α, hα0, h_or⟩ := diamondSys_isCircuit hb0 hc0 hbc hg_circ
        obtain ⟨_, c0, _, huv0⟩ := hpartner_spec p0 hp0
        have hb_g : bVec p0 = ((1 / 2 : ℚ) * c0) • g := by
          dsimp [bVec]; rw [huv0, smul_smul]
        have hz_g : zVec p0 ⬝ᵥ g = 0 := by rw [dotProduct_comm, (hzVec_p p0 hp0).2.1]
        have hzz : 0 < zVec p0 ⬝ᵥ zVec p0 := dotProduct_self_pos (hzVec_p p0 hp0).1
        have hzb : zVec p0 ⬝ᵥ bVec p0 = 0 := by
          rw [hb_g, dotProduct_smul, smul_eq_mul, hz_g, mul_zero]
        rcases h_or with hg_eq | hg_eq
        · have hdot : zVec p0 ⬝ᵥ g = α * ε * (zVec p0 ⬝ᵥ zVec p0) := by
            conv_lhs => rw [hg_eq]
            rw [dotProduct_smul, dotProduct_add, hzb, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, zero_add]; ring
          rw [hz_g] at hdot
          have : α * ε * (zVec p0 ⬝ᵥ zVec p0) = 0 := hdot.symm
          rcases mul_eq_zero.mp this with h1 | h2
          · rcases mul_eq_zero.mp h1 with rfl | hε0
            · exact hα0 rfl
            · exact hε_pos.ne' hε0
          · exact hzz.ne' h2
        · have hdot : zVec p0 ⬝ᵥ g = -(α * ε * (zVec p0 ⬝ᵥ zVec p0)) := by
            conv_lhs => rw [hg_eq]
            rw [dotProduct_smul, dotProduct_sub, hzb, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, zero_sub]; ring
          rw [hz_g] at hdot
          have : α * ε * (zVec p0 ⬝ᵥ zVec p0) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · rcases mul_eq_zero.mp h1 with rfl | hε0
            · exact hα0 rfl
            · exact hε_pos.ne' hε0
          · exact hzz.ne' h2
      · dsimp [S] at hg_circ; rw [ite_eq_right hp0] at hg_circ
        exact singletonSys_not_isCircuit (uVec p0) g hg_circ
    · have hv_form : ∀ (p : Fin k) (v : Fin n → ℚ), IsBasicSol (S p) v →
          ∃ a s : Fin 3, v = anchor p a + sCoeff s • (ε • zVec p) := fun p v hv => by
        by_cases hp : hasPartner p
        · dsimp [S] at hv; rw [ite_eq_left hp] at hv
          obtain ⟨hb0, hc0, hbc⟩ := hS_diam p hp
          rcases diamondSys_isBasicSol hb0 hc0 hbc hv with rfl | rfl | rfl | rfl
          · exact ⟨0, 0, by simp [anchor, sCoeff, mVec, bVec]; module⟩
          · exact ⟨1, 0, by simp [anchor, sCoeff, mVec, bVec]; module⟩
          · exact ⟨2, 1, by simp [anchor, sCoeff]⟩
          · exact ⟨2, 2, by simp [anchor, sCoeff, sub_eq_add_neg]⟩
        · dsimp [S] at hv; rw [ite_eq_right hp] at hv
          rw [singletonSys_isBasicSol (uVec p) v hv]
          exact ⟨0, 0, by simp [anchor, sCoeff]⟩
      obtain ⟨a1, s1, hv1_eq⟩ := hv_form p1 v1 hv1
      obtain ⟨a2, s2, hv2_eq⟩ := hv_form p2 v2 hv2
      have hdiff : v1 - v2 = (anchor p1 a1 - anchor p2 a2) +
          ε • (sCoeff s1 • zVec p1 - sCoeff s2 • zVec p2) := by
        rw [hv1_eq, hv2_eq, smul_sub, smul_smul, smul_smul]; module
      have hdot_g : sepW p1 a1 p2 a2 ⬝ᵥ (v1 - v2) = 0 := by
        have hc_eq : v1 - v2 = c⁻¹ • g := by
          have := h_bal_eq.symm.trans hx_eq
          calc v1 - v2 = c⁻¹ • (c • (v1 - v2)) := by
                rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
            _ = c⁻¹ • g := by rw [this]
        rw [hc_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm _ g,
          (hsepW_spec p1 p2 hp12 a1 a2).2.1, mul_zero]
      have hdot_expand : sepW p1 a1 p2 a2 ⬝ᵥ (v1 - v2) =
          sepW p1 a1 p2 a2 ⬝ᵥ (anchor p1 a1 - anchor p2 a2) +
            ε * (sepW p1 a1 p2 a2 ⬝ᵥ (sCoeff s1 • zVec p1 - sCoeff s2 • zVec p2)) := by
        rw [hdiff, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hsep := hε_sep p1 p2 hp12 a1 a2 s1 s2
      have habs := neg_abs_le (sepW p1 a1 p2 a2 ⬝ᵥ (sCoeff s1 • zVec p1 - sCoeff s2 • zVec p2))
      nlinarith
  · obtain ⟨j, r, hr0, hr_eq⟩ := (orthantCone_circuits qR (splitRight h)).mp h_orth_circ
    have hπ_eq : π h = r • Rvec j := by
      change balasX (splitLeft h) + ∑ i : Fin qR, splitRight h i • Rvec i = r • Rvec j
      rw [h_bal_zero, show balasX (0 : Fin (n + (k * n + k)) → ℚ) = 0 from rfl, zero_add,
        hr_eq]
      simp [stdBasis_apply]
    have hg_eq : g = r • Rvec j := hh_proj.symm.trans hπ_eq
    exact hnot ⟨hg0, Or.inl ⟨Rvec j, hR_ray j, r, hr0, hg_eq⟩⟩

/-- **BB23 Theorem 6 (Fixed-Direction Pointed Inheritance Characterization):** For any
nonempty pointed rational polyhedron `P ⊆ ℚ^n` (`IsMinimalDesc P SP`, `IsPointed SP`) and
nonzero vector `g : Fin n → ℚ`, `g` is an edge direction of `P` if and only if every
nonempty pointed rational polyhedron `Q ⊆ ℚ^m` and linear map `π` with `π '' Q = P`
satisfies `g ∈ π '' {h | IsPolyCircuit Q h}`. -/
theorem thm6_single_direction_inherited_iff {p q n : ℕ} {P : Set (Fin n → ℚ)} (SP : LinSys p q n)
    (hmin : IsMinimalDesc P SP) (hpt : IsPointed SP) (hne : P.Nonempty)
    {g : Fin n → ℚ} (hg0 : g ≠ 0) :
    IsEdgeDir P g ↔
      ∀ (m p2 q2 : ℕ) (SQ : LinSys p2 q2 m), IsPointed SQ → SQ.poly.Nonempty →
        ∀ (π : (Fin m → ℚ) →ₗ[ℚ] Fin n → ℚ), π '' SQ.poly = P →
          g ∈ π '' {h | IsPolyCircuit SQ.poly h} := by
  constructor
  · intro hedge m p2 q2 SQ hSQ_pt hSQ_ne π himg
    have hedge_img : IsEdgeDir (π '' SQ.poly) g := himg.symm ▸ hedge
    obtain ⟨g', hg'_edge, _, hg'_eq⟩ := lemma1_edgeDir_inherited SQ hSQ_pt hSQ_ne π hedge_img
    have hg'_circ : IsPolyCircuit SQ.poly g' :=
      isEdgeDir_isPolyCircuit SQ.isRationalPolyhedron hSQ_ne hg'_edge
    exact ⟨g', hg'_circ, hg'_eq⟩
  · intro hall
    by_contra hnot
    obtain ⟨m, p2, q2, SQ, π, hSQ_pt, hSQ_ne, himg, hmiss⟩ :=
      thm6_constructive_witness SP hmin hpt hne hg0 hnot
    exact hmiss (hall m p2 q2 SQ hSQ_pt hSQ_ne π himg)

/-- **BB23 Theorem 4 (Characterization of Inheriting Pointed Polyhedra):** For any nonempty
pointed rational polyhedron `P ⊆ ℚ^n` (`IsMinimalDesc P SP`, `IsPointed SP`), every
circuit of `P` is an edge direction of `P` if and only if `C(P) ⊆ π(C(Q))` for every
nonempty pointed rational polyhedron `Q ⊆ ℚ^m` and linear map `π` with `π '' Q = P`. -/
theorem thm4_pointed_all_circuits_inherited_iff {p q n : ℕ} {P : Set (Fin n → ℚ)}
    (SP : LinSys p q n) (hmin : IsMinimalDesc P SP) (hpt : IsPointed SP) (hne : P.Nonempty) :
    (∀ g : Fin n → ℚ, IsPolyCircuit P g → IsEdgeDir P g) ↔
      ∀ (m p2 q2 : ℕ) (SQ : LinSys p2 q2 m), IsPointed SQ → SQ.poly.Nonempty →
        ∀ (π : (Fin m → ℚ) →ₗ[ℚ] Fin n → ℚ), π '' SQ.poly = P →
          ∀ g : Fin n → ℚ, IsPolyCircuit P g → g ∈ π '' {h | IsPolyCircuit SQ.poly h} := by
  constructor
  · intro hedge m p2 q2 SQ hSQ_pt hSQ_ne π himg g hgP
    have hg0 : g ≠ 0 := by
      rcases (isPolyCircuit_iff_isCircuit hmin g).mp hgP with ⟨_, hg0, _⟩; exact hg0
    exact ((thm6_single_direction_inherited_iff SP hmin hpt hne hg0).mp (hedge g hgP))
      m p2 q2 SQ hSQ_pt hSQ_ne π himg
  · intro hall g hgP
    have hg0 : g ≠ 0 := by
      rcases (isPolyCircuit_iff_isCircuit hmin g).mp hgP with ⟨_, hg0, _⟩; exact hg0
    exact (thm6_single_direction_inherited_iff SP hmin hpt hne hg0).mpr
      (fun m p2 q2 SQ hSQ_pt hSQ_ne π himg => hall m p2 q2 SQ hSQ_pt hSQ_ne π himg g hgP)

end TheoremsSixAndFour

end PNP.BB23PointedAndFixedDirectionTheorems
