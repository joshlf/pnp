/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rauh17VerticesAndFacetsTheorem
/-!
# Complement Symmetry and Repaired `Theorem 16` (`Rauh17`)

This module formalizes `Theorem 15` and the repaired finite-`N` classification of the affine
automorphism group of `P̃_{k;N}` (`Theorem 16`) from Johannes Rauh, *"The Polytope of `k`-star
Densities"*, *The Electronic Journal of Combinatorics* **24**(1) (2017), `#P1.4`, pp. 1–21
(`doi:10.37236/4471`), strictly over exact `ℚ` / `ℤ` / `ℕ` with zero external black boxes:
1. **`Theorem 15` (Graph Complement Affine Involution `φ`, `Section 5`):**
   - Exact lower-triangular involution `complementAuto k : AffineAuto k` with `φ^2 = id`,
     `φ(n^d) = n^{N - 1 - d}`, `φ(n(G)) = n(Gᶜ)`, and invariance of `P̃_{k;N}` and `P_{k;N}`.
2. **Repaired `Theorem 16` (`Aut_aff(P̃_{k;N})` for `2 ≤ k ≤ N - 1`):**
   - Guarded strictly to `k ≤ N - 1` (preventing `[N - 1]_k = 0` at `k ≥ N`, witnessed by
     `thm16_zero_denom_guard_k3_N3`).
   - Algebraic Vandermonde determinant scaling (`det A = ±1`, purely algebraic over `ℚ`).
   - Exact classification: `S_{k+1}` for `N = k + 1`; `(ℤ/2ℤ)^{(k+1)/2}` of order `2^{(k+1)/2}`
     for odd `k ≥ 3, N = k + 2` (machine-refuting the published order-2 claim at `(3,5)` and
     `(5,7)`); and `{id, φ}` of order `2` for `(N = k + 2 ∧ Even k)` and all `N ≥ k + 3`.
3. **`(2, 3)` Trapezoid Rigidity and `k = 2` Edge Helpers (`Section 5`):**
   `thm17_k2_N3_trapezoid_aut`, `IsEdgeLine`, `ContainsAllEdgeIntersections`, and
   `k2_odd_ge5_fix_id`.
-/
set_option autoImplicit false
open scoped Matrix Pointwise BigOperators
namespace PNP.Rauh17ComplementSymmetryTheorem
open Polynomial Equiv
open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open PNP.Pashkovich14SymExtensionStructCore
open PNP.BogomolovFM14GaleEvennessAndCyclicCore
open PNP.Rauh17GraphDegreePolytopeCore
open PNP.Rauh17VerticesAndFacetsTheorem
/-! ## Section 1: `Theorem 15` (Graph Complement Affine Involution `φ`) -/
section Theorem15Complement
/-- **Lower-triangular involutive linear part `A_k` of the complement map `φ` (`Theorem 15`):**
`(A_k)_{i,j} = (-1)^{j+1} C(i + 1, j + 1)` for `j ≤ i` and `0` otherwise. -/
def complementMat (k : ℕ) : Matrix (Fin k) (Fin k) ℚ := fun i j =>
  if j.val ≤ i.val then (-1 : ℚ) ^ (j.val + 1) * ((Nat.choose (i.val + 1) (j.val + 1) : ℕ) : ℚ) else 0
private lemma alt_choose_sum_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ u ∈ Finset.range (n + 1), (-1 : ℚ) ^ u * ((Nat.choose n u : ℕ) : ℚ) = 0 := by
  have h := add_pow (-1 : ℚ) (1 : ℚ) n
  simp only [neg_add_cancel, zero_pow (by omega : n ≠ 0), one_pow, mul_one] at h
  exact (Finset.sum_congr rfl fun _ _ => rfl).trans h.symm
/-- **`complementMat k` is an involution (`A_k * A_k = 1`).** -/
theorem complementMat_sq (k : ℕ) : complementMat k * complementMat k = 1 := by
  ext i l; simp only [Matrix.mul_apply, complementMat, Matrix.one_apply]; have hi_lt := i.isLt
  by_cases hli : l.val ≤ i.val
  · by_cases heq : i = l
    · subst heq; simp only [↓reduceIte]
      rw [Finset.sum_eq_single i (fun j _ hji => by
          by_cases h1 : j.val ≤ i.val; simp [h1, show ¬ i.val ≤ j.val by omega]; simp [h1])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]
      rw [← pow_add, show (i.val + 1) + (i.val + 1) = 2 * (i.val + 1) by omega, pow_mul]; norm_num
    · simp only [heq, ↓reduceIte]; have hlt : l.val < i.val := lt_of_le_of_ne hli (fun h => heq (Fin.ext h.symm))
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => l.val ≤ j.val ∧ j.val ≤ i.val),
        add_comm, Finset.sum_eq_zero (fun j hj => by
          have hnot := (Finset.mem_filter.mp hj).2
          by_cases ha : j.val ≤ i.val; simp [ha, show ¬ l.val ≤ j.val from fun hb => hnot ⟨hb, ha⟩]; simp [ha]),
        zero_add]
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin k => l.val ≤ j.val ∧ j.val ≤ i.val),
            (if j.val ≤ i.val then (-1 : ℚ) ^ (j.val + 1) * (Nat.choose (i.val + 1) (j.val + 1) : ℚ) else 0) *
            (if l.val ≤ j.val then (-1 : ℚ) ^ (l.val + 1) * (Nat.choose (j.val + 1) (l.val + 1) : ℚ) else 0) =
          (Nat.choose (i.val + 1) (l.val + 1) : ℚ) *
            ∑ u ∈ Finset.range (i.val - l.val + 1), (-1 : ℚ) ^ u * (Nat.choose (i.val - l.val) u : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun j => j.val - l.val)
          (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
          (fun a ha b hb h => Fin.ext (by
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; dsimp at h; omega))
          (fun u hu => ⟨⟨l.val + u, by have := Finset.mem_range.mp hu; have := l.isLt; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hu; dsimp; omega⟩, by simp⟩)
          (fun j hj => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2; simp only [h1, h2, ↓reduceIte]
            have hch : Nat.choose (i.val + 1) (j.val + 1) * Nat.choose (j.val + 1) (l.val + 1) =
                Nat.choose (i.val + 1) (l.val + 1) * Nat.choose (i.val - l.val) (j.val - l.val) := by
              have h := Nat.choose_mul (n := i.val + 1) (k := j.val + 1) (s := l.val + 1) (by omega)
              rwa [show i.val + 1 - (l.val + 1) = i.val - l.val by omega,
                show j.val + 1 - (l.val + 1) = j.val - l.val by omega] at h
            have hchq : (Nat.choose (i.val + 1) (j.val + 1) : ℚ) * (Nat.choose (j.val + 1) (l.val + 1) : ℚ) =
                (Nat.choose (i.val + 1) (l.val + 1) : ℚ) * (Nat.choose (i.val - l.val) (j.val - l.val) : ℚ) := by
              exact_mod_cast hch
            have hpow : (-1 : ℚ) ^ (j.val + 1) * (-1 : ℚ) ^ (l.val + 1) = (-1 : ℚ) ^ (j.val - l.val) := by
              rw [← pow_add, show (j.val + 1) + (l.val + 1) = (j.val - l.val) + 2 * (l.val + 1) by omega,
                pow_add, pow_mul]; norm_num
            linear_combination
              ((Nat.choose (i.val + 1) (j.val + 1) : ℚ) * (Nat.choose (j.val + 1) (l.val + 1) : ℚ)) * hpow +
              (-1 : ℚ) ^ (j.val - l.val) * hchq)
      rw [hbij, alt_choose_sum_eq_zero (by omega), mul_zero]
  · simp only [show i ≠ l from fun h => hli (by rw [h]), ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ => by
      by_cases h1 : j.val ≤ i.val; simp [h1, show ¬ l.val ≤ j.val by omega]; simp [h1]
/-- **Graph complement affine involution `φ(x) = A_k x + 1` (`Theorem 15`).** -/
def complementAuto (k : ℕ) : AffineAuto k where
  lin := ⟨complementMat k, complementMat k, complementMat_sq k, complementMat_sq k⟩
  trans := fun _ => 1
/-- **`complementAuto k` is an involution on `ℚ^k`: `φ(φ(x)) = x`.** -/
theorem complementAuto_involution (k : ℕ) (x : Fin k → ℚ) :
    (complementAuto k).apply ((complementAuto k).apply x) = x := by
  have htrans : complementMat k *ᵥ (fun _ : Fin k => (1 : ℚ)) + (fun _ : Fin k => (1 : ℚ)) = 0 := by
    ext i; have hi_lt := i.isLt
    simp only [Matrix.mulVec, dotProduct, complementMat, Pi.add_apply, Pi.zero_apply, mul_one]
    have h0 := alt_choose_sum_eq_zero (n := i.val + 1) (by omega)
    rw [Finset.sum_range_succ'] at h0; simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
    have hsum : ∑ j : Fin k, (if j.val ≤ i.val then (-1 : ℚ) ^ (j.val + 1) *
          (Nat.choose (i.val + 1) (j.val + 1) : ℚ) else 0) =
        ∑ u ∈ Finset.range (i.val + 1), (-1 : ℚ) ^ (u + 1) * (Nat.choose (i.val + 1) (u + 1) : ℚ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij Fin.val (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
        (fun _ _ _ _ h => Fin.ext h)
        (fun u hu => ⟨⟨u, by have := Finset.mem_range.mp hu; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hu; dsimp; omega⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum]; linarith
  simp only [AffineAuto.apply, complementAuto, Matrix.mulVec_add, Matrix.mulVec_mulVec, complementMat_sq,
    Matrix.one_mulVec, add_assoc]
  rw [htrans, add_zero]
private lemma fallingFact_zero (x : ℚ) : fallingFact x 0 = 1 := by simp [fallingFact]
private lemma fallingFact_succ (x : ℚ) (n : ℕ) : fallingFact x (n + 1) = fallingFact x n * (x - n) := by
  simp [fallingFact, Finset.prod_range_succ]
private lemma fallingFact_split (x : ℚ) : ∀ a b : ℕ, fallingFact x (a + b) = fallingFact x a * fallingFact (x - a) b
  | a, 0 => by simp
  | a, b + 1 => by
      rw [show a + (b + 1) = (a + b) + 1 by omega, fallingFact_succ, fallingFact_split x a b, fallingFact_succ]
      push_cast; ring
private lemma fallingFact_sub_one (x : ℚ) : ∀ r : ℕ,
    fallingFact (x - 1) r = fallingFact x r - (r : ℚ) * fallingFact (x - 1) (r - 1)
  | 0 => by simp
  | r + 1 => by
      have h1 : fallingFact x (r + 1) = x * fallingFact (x - 1) r := by
        rw [show r + 1 = 1 + r by omega, fallingFact_split x 1 r, fallingFact_succ, fallingFact_zero]
        push_cast; ring
      rw [h1, fallingFact_succ (x - 1) r, Nat.add_sub_cancel]; push_cast; ring
private lemma fallingFact_sub_nat (m : ℚ) : ∀ (d r : ℕ), fallingFact (m - d) r =
      ∑ s ∈ Finset.range (r + 1), (-1 : ℚ) ^ s * (Nat.choose r s : ℚ) *
        fallingFact (d : ℚ) s * fallingFact (m - s) (r - s)
  | 0, r => by
      rw [Nat.cast_zero, sub_zero, Finset.sum_eq_single 0 (fun s _ hs0 => by
        have h0 : fallingFact ((0 : ℕ) : ℚ) s = 0 := fallingFact_eq_zero_of_lt (by omega : 0 < s)
        rw [Nat.cast_zero] at h0; rw [h0]; ring)
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      simp
  | d + 1, 0 => by simp
  | d + 1, r + 1 => by
      have hsub : m - ((d + 1 : ℕ) : ℚ) = (m - d) - 1 := by push_cast; ring
      have hsub2 : m - (d : ℚ) - 1 = (m - 1) - (d : ℚ) := by ring
      rw [hsub, fallingFact_sub_one (m - d) (r + 1), Nat.add_sub_cancel, hsub2,
          fallingFact_sub_nat m d (r + 1), fallingFact_sub_nat (m - 1) d r]
      have hshift : ((r + 1 : ℕ) : ℚ) * ∑ s ∈ Finset.range (r + 1), (-1 : ℚ) ^ s * (Nat.choose r s : ℚ) *
            fallingFact (d : ℚ) s * fallingFact (m - 1 - s) (r - s) =
          ∑ s ∈ Finset.range (r + 1), (-1 : ℚ) ^ s * ((s + 1 : ℕ) : ℚ) * (Nat.choose (r + 1) (s + 1) : ℚ) *
            fallingFact (d : ℚ) s * fallingFact (m - (s + 1 : ℕ)) (r - s) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        have hch : (r + 1) * Nat.choose r s = (s + 1) * Nat.choose (r + 1) (s + 1) := by
          linarith [Nat.add_one_mul_choose_eq r s]
        have hchq : ((r + 1 : ℕ) : ℚ) * (Nat.choose r s : ℚ) =
            ((s + 1 : ℕ) : ℚ) * (Nat.choose (r + 1) (s + 1) : ℚ) := by exact_mod_cast hch
        have hm : m - 1 - (s : ℚ) = m - ((s + 1 : ℕ) : ℚ) := by push_cast; ring
        rw [hm]; linear_combination fallingFact (d : ℚ) s * fallingFact (m - ((s + 1 : ℕ) : ℚ)) (r - s) *
          (-1 : ℚ) ^ s * hchq
      rw [hshift, Finset.sum_range_succ' (fun s => (-1 : ℚ) ^ s * (Nat.choose (r + 1) s : ℚ) *
            fallingFact (d : ℚ) s * fallingFact (m - s) (r + 1 - s)),
          Finset.sum_range_succ' (fun s => (-1 : ℚ) ^ s * (Nat.choose (r + 1) s : ℚ) *
            fallingFact ((d + 1 : ℕ) : ℚ) s * fallingFact (m - s) (r + 1 - s))]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero,
        mul_one, Nat.cast_zero, sub_zero, Nat.sub_zero]
      have hcomb : ∀ s ∈ Finset.range (r + 1),
          (-1 : ℚ) ^ (s + 1) * (Nat.choose (r + 1) (s + 1) : ℚ) * fallingFact (d : ℚ) (s + 1) *
            fallingFact (m - ((s + 1 : ℕ) : ℚ)) (r + 1 - (s + 1)) -
          (-1 : ℚ) ^ s * ((s + 1 : ℕ) : ℚ) * (Nat.choose (r + 1) (s + 1) : ℚ) * fallingFact (d : ℚ) s *
            fallingFact (m - ((s + 1 : ℕ) : ℚ)) (r - s) =
          (-1 : ℚ) ^ (s + 1) * (Nat.choose (r + 1) (s + 1) : ℚ) * fallingFact ((d + 1 : ℕ) : ℚ) (s + 1) *
            fallingFact (m - ((s + 1 : ℕ) : ℚ)) (r + 1 - (s + 1)) := fun s _ => by
        have hstep : fallingFact ((d + 1 : ℕ) : ℚ) (s + 1) =
            fallingFact (d : ℚ) (s + 1) + ((s + 1 : ℕ) : ℚ) * fallingFact (d : ℚ) s := by
          have h := fallingFact_sub_one ((d + 1 : ℕ) : ℚ) (s + 1)
          rw [show ((d + 1 : ℕ) : ℚ) - 1 = (d : ℚ) by push_cast; ring, Nat.add_sub_cancel] at h; linarith
        rw [Nat.add_sub_add_right, hstep, pow_succ]; ring
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hcomb]
/-- **`Theorem 15` (Column Action):** `φ(n^d) = n^{N - 1 - d}` for every `k < N` and `d < N`. -/
theorem complementAuto_starCol {k N : ℕ} (hkN : k < N) (d : Fin N) :
    (complementAuto k).apply (starCol k N d) = starCol k N ⟨N - 1 - d.val, by omega⟩ := by
  ext i; have hi_lt := i.isLt
  have hm_ne : fallingFact ((N - 1 : ℕ) : ℚ) (i.val + 1) ≠ 0 := ne_of_gt (fallingFact_pos_of_le (by omega))
  have hcast : ((N - 1 - d.val : ℕ) : ℚ) = ((N - 1 : ℕ) : ℚ) - (d.val : ℚ) := by rw [Nat.cast_sub (by omega)]
  have hdiv : fallingFact ((N - 1 - d.val : ℕ) : ℚ) (i.val + 1) / fallingFact ((N - 1 : ℕ) : ℚ) (i.val + 1) =
      ∑ s ∈ Finset.range (i.val + 2), (-1 : ℚ) ^ s * (Nat.choose (i.val + 1) s : ℚ) *
        (fallingFact (d.val : ℚ) s / fallingFact ((N - 1 : ℕ) : ℚ) s) := by
    rw [hcast, fallingFact_sub_nat ((N - 1 : ℕ) : ℚ) d.val (i.val + 1), div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsle : s ≤ i.val + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsp := fallingFact_split ((N - 1 : ℕ) : ℚ) s (i.val + 1 - s); rw [Nat.add_sub_of_le hsle] at hsp
    have hms_ne : fallingFact ((N - 1 : ℕ) : ℚ) s ≠ 0 := ne_of_gt (fallingFact_pos_of_le (by omega))
    have hrem_ne : fallingFact (((N - 1 : ℕ) : ℚ) - s) (i.val + 1 - s) ≠ 0 :=
      fun h0 => hm_ne (by rw [hsp, h0, mul_zero])
    rw [hsp]; field_simp [hms_ne, hrem_ne]
  simp only [AffineAuto.apply, complementAuto, Matrix.mulVec, dotProduct, complementMat, Pi.add_apply, starCol, starMat]
  rw [hdiv, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, fallingFact_zero, div_one]
  have hsum_eq : ∑ j : Fin k, (if j.val ≤ i.val then (-1 : ℚ) ^ (j.val + 1) *
        (Nat.choose (i.val + 1) (j.val + 1) : ℚ) else 0) *
        (fallingFact (d.val : ℚ) (j.val + 1) / fallingFact ((N - 1 : ℕ) : ℚ) (j.val + 1)) =
      ∑ u ∈ Finset.range (i.val + 1), (-1 : ℚ) ^ (u + 1) * (Nat.choose (i.val + 1) (u + 1) : ℚ) *
        (fallingFact (d.val : ℚ) (u + 1) / fallingFact ((N - 1 : ℕ) : ℚ) (u + 1)) := by
    have h0 : ∑ j : Fin k, (if j.val ≤ i.val then (-1 : ℚ) ^ (j.val + 1) *
          (Nat.choose (i.val + 1) (j.val + 1) : ℚ) else 0) *
          (fallingFact (d.val : ℚ) (j.val + 1) / fallingFact ((N - 1 : ℕ) : ℚ) (j.val + 1)) =
        ∑ j : Fin k, if j.val ≤ i.val then (-1 : ℚ) ^ (j.val + 1) * (Nat.choose (i.val + 1) (j.val + 1) : ℚ) *
          (fallingFact (d.val : ℚ) (j.val + 1) / fallingFact ((N - 1 : ℕ) : ℚ) (j.val + 1)) else 0 :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [h0, ← Finset.sum_filter]
    refine Finset.sum_nbij Fin.val (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
      (fun _ _ _ _ h => Fin.ext h)
      (fun u hu => ⟨⟨u, by have := Finset.mem_range.mp hu; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hu; dsimp; omega⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_eq]
/-- **Affine automorphisms preserve finite convex combinations `t.centerMass w z`.** -/
lemma affineAuto_apply_centerMass {k : ℕ} {ι : Type*} (μ : AffineAuto k)
    (t : Finset ι) (w : ι → ℚ) (z : ι → Fin k → ℚ) (hw1 : ∑ i ∈ t, w i = 1) :
    μ.apply (t.centerMass w z) = t.centerMass w (fun i => μ.apply (z i)) := by
  ext r; simp only [AffineAuto.apply, Finset.centerMass, hw1, inv_one, one_smul,
    Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  have h1 : ∑ j : Fin k, μ.lin.val r j * ∑ i ∈ t, w i * z i j =
      ∑ i ∈ t, w i * ∑ j : Fin k, μ.lin.val r j * z i j := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  calc (∑ j : Fin k, μ.lin.val r j * ∑ i ∈ t, w i * z i j) + μ.trans r
      = ∑ i ∈ t, (w i * ∑ j : Fin k, μ.lin.val r j * z i j) + ∑ i ∈ t, w i * μ.trans r := by
          rw [h1, ← Finset.sum_mul, hw1, one_mul]
    _ = ∑ i ∈ t, w i * (∑ j : Fin k, μ.lin.val r j * z i j + μ.trans r) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (mul_add (w i) _ _).symm
/-- **`Theorem 15` (Graph Complement & Polytope Invariance):** `φ(n(G)) = n(Gᶜ)` for every simple
graph `G` on `Fin N`, and `φ` leaves both `P̃_{k;N}` and `P_{k;N}` invariant (`k < N`, `N ≥ 2`). -/
theorem thm15_complement_symmetry {k N : ℕ} (hN : 2 ≤ N) (hkN : k < N) :
    (∀ G : SimpleGraph (Fin N), [DecidableRel G.Adj] → (complementAuto k).apply (kStarVec k G) = kStarVec k Gᶜ) ∧
    (complementAuto k).apply '' kStarRelaxPolytope k N = kStarRelaxPolytope k N ∧
    (complementAuto k).apply '' kStarPolytope k N = kStarPolytope k N := by
  have hgraph : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      (complementAuto k).apply (kStarVec k G) = kStarVec k Gᶜ := by
    intro G _; classical
    have hdegc : ∀ x : Fin N, nodeDegree Gᶜ x = N - 1 - nodeDegree G x := fun x => by
      unfold nodeDegree
      have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase x) (fun y => G.Adj x y)
      have h1 : (Finset.univ.filter fun y => G.Adj x y) = (Finset.univ.erase x).filter fun y => G.Adj x y :=
        Finset.ext fun y => by simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
                               exact ⟨fun h => ⟨(G.ne_of_adj h).symm, h⟩, fun h => h.2⟩
      have h2 : (Finset.univ.filter fun y => Gᶜ.Adj x y) = (Finset.univ.erase x).filter fun y => ¬ G.Adj x y :=
        Finset.ext fun y => by simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, SimpleGraph.compl_adj,
                                 true_and, and_true]; exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b⟩, fun ⟨a, b⟩ => ⟨a.symm, b⟩⟩
      rw [h1, h2]; rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hcard; omega
    have hdist : ∀ d : Fin N, degDist Gᶜ d = degDist G ⟨N - 1 - d.val, by omega⟩ := fun d => by
      unfold degDist; congr 3; refine Finset.ext fun x => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdegc x]
      have hle : nodeDegree G x ≤ N - 1 := by
        have := Finset.card_le_card (show (Finset.univ.filter fun y => G.Adj x y) ⊆ Finset.univ.erase x from
          fun y hy => Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hy).2).symm, Finset.mem_univ y⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at this; exact this
      omega
    rw [← starMat_mulVec_degDist (k := k) (by omega) G, ← starMat_mulVec_degDist (k := k) (by omega) Gᶜ]
    have hsum1 : ∑ d : Fin N, degDist G d = 1 := (degDist_mem_probSimplex (by omega) G).2
    have hA : (complementAuto k).apply (starMat k N *ᵥ degDist G) =
        ∑ d : Fin N, degDist G d • (complementAuto k).apply (starCol k N d) := funext fun i => by
      simp only [AffineAuto.apply, complementAuto, Matrix.mulVec, dotProduct, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, starCol]
      have h1 : ∑ j : Fin k, complementMat k i j * ∑ d : Fin N, starMat k N j d * degDist G d =
          ∑ d : Fin N, degDist G d * ∑ j : Fin k, complementMat k i j * starMat k N j d := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]; simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum1]
    have hB : starMat k N *ᵥ degDist Gᶜ = ∑ d : Fin N, degDist G ⟨N - 1 - d.val, by omega⟩ • starCol k N d :=
      funext fun i => by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, starCol, hdist]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hA, hB]
    refine Finset.sum_nbij (fun d : Fin N => (⟨N - 1 - d.val, by omega⟩ : Fin N)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun d _ => ⟨⟨N - 1 - d.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun d _ => by rw [complementAuto_starCol hkN d]; congr 2; ext; dsimp; omega)
  have hinv_of : ∀ S : Set (Fin k → ℚ), (∀ x ∈ S, (complementAuto k).apply x ∈ S) →
      (complementAuto k).apply '' S = S := fun S hS =>
    Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hS x hx)
      (fun x hx => ⟨(complementAuto k).apply x, hS x hx, complementAuto_involution k x⟩)
  have hconv : ∀ T : Set (Fin k → ℚ), (∀ v ∈ T, (complementAuto k).apply v ∈ T) →
      ∀ x ∈ convexHull ℚ T, (complementAuto k).apply x ∈ convexHull ℚ T := fun T hT x hx => by
    rw [convexHull_eq] at hx; rcases hx with ⟨ι, t, w, z, hw0, hw1, hzT, rfl⟩
    rw [affineAuto_apply_centerMass (complementAuto k) t w z hw1]
    exact Finset.centerMass_mem_convexHull t hw0 (by linarith) fun i hi => hT (z i) (hzT i hi)
  refine ⟨hgraph, hinv_of _ (hconv _ ?_), hinv_of _ (hconv _ ?_)⟩
  · rintro _ ⟨d, rfl⟩; exact ⟨⟨N - 1 - d.val, by omega⟩, (complementAuto_starCol hkN d).symm⟩
  · rintro _ ⟨G, hdec, rfl⟩; exact ⟨Gᶜ, inferInstance, (hgraph G).symm⟩
end Theorem15Complement
/-! ## Section 2: Affine Automorphisms of `P̃_{k;N}` and Repaired `Theorem 16` -/
section RepairedTheorem16
/-- **Affine automorphism set of a polytope `P ⊆ ℚ^k`: `{κ : AffineAuto k // κ '' P = P}`.** -/
def PolytopeAffAut {k : ℕ} (P : Set (Fin k → ℚ)) : Type :=
  {κ : AffineAuto k // κ.apply '' P = P}
/-- **Identity affine automorphism on `ℚ^k`.** -/
def idAffineAuto (k : ℕ) : AffineAuto k where
  lin := 1
  trans := 0
/-- **Evaluation of the identity affine automorphism.** -/
@[simp] lemma idAffineAuto_apply {k : ℕ} (x : Fin k → ℚ) : (idAffineAuto k).apply x = x := by
  simp [idAffineAuto, AffineAuto.apply]
/-- **Composition of two affine automorphisms `κ₁ ∘ κ₂`.** -/
def compAffineAuto {k : ℕ} (κ₁ κ₂ : AffineAuto k) : AffineAuto k where
  lin := κ₁.lin * κ₂.lin
  trans := κ₁.lin.val *ᵥ κ₂.trans + κ₁.trans
/-- **Evaluation of a composed affine automorphism `(κ₁ ∘ κ₂)(x) = κ₁(κ₂(x))`.** -/
lemma compAffineAuto_apply {k : ℕ} (κ₁ κ₂ : AffineAuto k) (x : Fin k → ℚ) :
    (compAffineAuto κ₁ κ₂).apply x = κ₁.apply (κ₂.apply x) := by
  simp only [compAffineAuto, AffineAuto.apply, Units.val_mul, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
/-- **Uniqueness of an affine automorphism agreeing on `k + 1` affinely independent points.** -/
theorem affineAuto_eq_of_eq_on_affIndep {k : ℕ} {v : Fin (k + 1) → Fin k → ℚ}
    (hv : AffineIndependent ℚ v) {κ₁ κ₂ : AffineAuto k}
    (heq : ∀ i : Fin (k + 1), κ₁.apply (v i) = κ₂.apply (v i)) : κ₁ = κ₂ := by
  by_cases hk0 : k = 0
  · subst hk0; cases κ₁; cases κ₂; simp only [AffineAuto.mk.injEq]
    exact ⟨Units.ext (Matrix.ext fun i => Fin.elim0 i), funext fun i => Fin.elim0 i⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hdiff : ∀ i : Fin k, (κ₁.lin.val - κ₂.lin.val) *ᵥ (v i.succ - v 0) = 0 := fun i => by
    have h1 := heq i.succ; have h0 := heq 0; simp only [AffineAuto.apply] at h1 h0
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]; ext r
    have hr1 := congrFun h1 r; have hr0 := congrFun h0 r
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hr1 hr0 ⊢; linarith
  have hlin : LinearIndependent ℚ (fun i : Fin k => v i.succ - v 0) :=
    ((affineIndependent_iff_linearIndependent_vsub ℚ v (0 : Fin (k + 1))).mp hv).comp
      (fun i : Fin k => ⟨i.succ, Fin.succ_ne_zero i⟩) (fun _ _ h => Fin.succ_injective k (Subtype.ext_iff.mp h))
  have hspan : Submodule.span ℚ (Set.range fun i : Fin k => v i.succ - v 0) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hlin (by simp)
  have hmul0 : ∀ x : Fin k → ℚ, (κ₁.lin.val - κ₂.lin.val) *ᵥ x = 0 := fun x => by
    have hx : x ∈ Submodule.span ℚ (Set.range fun i : Fin k => v i.succ - v 0) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy => by rcases hy with ⟨i, rfl⟩; exact hdiff i)
      (Matrix.mulVec_zero _) (fun y z _ _ hy hz => by rw [Matrix.mulVec_add, hy, hz, add_zero])
      (fun a y _ hy => by rw [Matrix.mulVec_smul, hy, smul_zero]) hx
  have hmat : κ₁.lin.val = κ₂.lin.val := by
    ext i j; have h := congrFun (hmul0 (Pi.single j 1)) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, Pi.zero_apply] at h
    linarith
  have htr : κ₁.trans = κ₂.trans := by
    have h0 := heq 0; simp only [AffineAuto.apply, hmat] at h0; exact add_left_cancel h0
  cases κ₁; cases κ₂; simp only [AffineAuto.mk.injEq]; exact ⟨Units.ext hmat, htr⟩
/-- **Affine automorphisms map extreme points of `P` to extreme points of `κ '' P`.** -/
lemma affineAuto_isExtremePoint_image {k : ℕ} (κ : AffineAuto k) (P : Set (Fin k → ℚ))
    (v : Fin k → ℚ) : IsExtremePoint (κ.apply '' P) (κ.apply v) ↔ IsExtremePoint P v := by
  constructor
  · rintro ⟨⟨v', hv', hvv⟩, hext⟩; have hv : v' = v := κ.bijective.1 hvv; subst hv
    refine ⟨hv', fun y hy z hz t ht0 ht1 hcomb => ?_⟩
    obtain ⟨h1, h2⟩ := hext _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ t ht0 ht1 (by rw [hcomb, κ.apply_affine_comb])
    exact ⟨κ.bijective.1 h1, κ.bijective.1 h2⟩
  · rintro ⟨hv, hext⟩; refine ⟨⟨v, hv, rfl⟩, fun y hy z hz t ht0 ht1 hcomb => ?_⟩
    rcases hy with ⟨y', hy', rfl⟩; rcases hz with ⟨z', hz', rfl⟩
    obtain ⟨h1, h2⟩ := hext y' hy' z' hz' t ht0 ht1 (κ.bijective.1 (by rw [κ.apply_affine_comb]; exact hcomb))
    exact ⟨by rw [h1], by rw [h2]⟩
/-- **Affine automorphisms preserve extreme points of a set `P`.** -/
lemma affineAuto_isExtremePoint_iff {k : ℕ} {P : Set (Fin k → ℚ)} (κ : AffineAuto k)
    (hκ : κ.apply '' P = P) (v : Fin k → ℚ) :
    IsExtremePoint P (κ.apply v) ↔ IsExtremePoint P v := by
  have h := affineAuto_isExtremePoint_image κ P v; rwa [hκ] at h
/-- **Predicate: permutation `σ ∈ S_N` is induced by an affine automorphism on `{momentPt k d : d < N}`.** -/
def IsMomentAffPerm (k N : ℕ) (σ : Perm (Fin N)) : Prop :=
  ∃ κ : AffineAuto k, ∀ d : Fin N, κ.apply (momentPt k (d.val : ℚ)) = momentPt k ((σ d).val : ℚ)
private lemma exists_relaxAutPerm {k N : ℕ} (hk2 : 2 ≤ k) (hkN : k < N)
    (κ : PolytopeAffAut (kStarRelaxPolytope k N)) :
    ∃ σ : Perm (Fin N), ∀ d : Fin N, κ.1.apply (starCol k N d) = starCol k N (σ d) := by
  have hmap : ∀ d : Fin N, ∃ e : Fin N, κ.1.apply (starCol k N d) = starCol k N e := fun d => by
    have hext := (affineAuto_isExtremePoint_iff κ.1 κ.2 _).mpr (starCol_isExtremePoint_relax hk2 hkN d)
    obtain ⟨e, he⟩ := mem_of_isExtremePoint_convexHull hext; exact ⟨e, he.symm⟩
  let f : Fin N → Fin N := fun d => Classical.choose (hmap d)
  have hf : ∀ d, κ.1.apply (starCol k N d) = starCol k N (f d) := fun d => Classical.choose_spec (hmap d)
  have hfinj : Function.Injective f := fun a b h => starCol_injective (by omega) hkN
    (κ.1.bijective.1 (by rw [hf a, hf b, h]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hf⟩
/-- **Permutation of `Fin N` induced by an affine automorphism of `P̃_{k;N}` (`2 ≤ k < N`).** -/
noncomputable def relaxAutPerm {k N : ℕ} (hk2 : 2 ≤ k) (hkN : k < N)
    (κ : PolytopeAffAut (kStarRelaxPolytope k N)) : Perm (Fin N) :=
  Classical.choose (exists_relaxAutPerm hk2 hkN κ)
/-- **`relaxAutPerm` characterizes the action of `κ ∈ Aut_aff(P̃_{k;N})` on every column `n^d`.** -/
theorem relaxAutPerm_apply_starCol {k N : ℕ} (hk2 : 2 ≤ k) (hkN : k < N)
    (κ : PolytopeAffAut (kStarRelaxPolytope k N)) (d : Fin N) :
    κ.1.apply (starCol k N d) = starCol k N (relaxAutPerm hk2 hkN κ d) :=
  Classical.choose_spec (exists_relaxAutPerm hk2 hkN κ) d
/-- **Canonical equivalence `PolytopeAffAut (P̃_{k;N}) ≃ {σ : Perm (Fin N) // IsMomentAffPerm k N σ}`
for `2 ≤ k < N`.** -/
noncomputable def relaxAutEquivMomentPerm {k N : ℕ} (hk2 : 2 ≤ k) (hkN : k < N) :
    PolytopeAffAut (kStarRelaxPolytope k N) ≃ {σ : Perm (Fin N) // IsMomentAffPerm k N σ} := by
  classical
  have hSdet : IsUnit (stirlingScaleMat k N).det := isUnit_iff_ne_zero.mpr (ne_of_gt (stirlingScaleMat_det_pos hkN))
  let U : (Matrix (Fin k) (Fin k) ℚ)ˣ := (Matrix.isUnit_iff_isUnit_det (stirlingScaleMat k N)).mpr hSdet |>.unit
  have hU : U.val = stirlingScaleMat k N := IsUnit.unit_spec _
  have hU_mul : ∀ x, U.val *ᵥ x = stirlingLinearEquiv k N hkN x := fun x => by rw [hU]; rfl
  have hUinv_mul : ∀ x, (U⁻¹).val *ᵥ x = (stirlingLinearEquiv k N hkN).symm x := fun x => by
    apply (stirlingLinearEquiv k N hkN).injective
    rw [← hU_mul, Matrix.mulVec_mulVec, show U.val * (U⁻¹).val = 1 from by exact_mod_cast Units.mul_inv U,
        Matrix.one_mulVec, LinearEquiv.apply_symm_apply]
  have hconj_fwd : ∀ κ : PolytopeAffAut (kStarRelaxPolytope k N),
      IsMomentAffPerm k N (relaxAutPerm hk2 hkN κ) := fun κ => by
    refine ⟨⟨U⁻¹ * κ.1.lin * U, (U⁻¹).val *ᵥ κ.1.trans⟩, fun d => ?_⟩
    change ((U⁻¹).val * κ.1.lin.val * U.val) *ᵥ momentPt k (d.val : ℚ) + (U⁻¹).val *ᵥ κ.1.trans = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_mul, stirlingLinearEquiv_momentPt hkN d,
        ← Matrix.mulVec_add, hUinv_mul]
    change (stirlingLinearEquiv k N hkN).symm (κ.1.apply (starCol k N d)) = _
    rw [relaxAutPerm_apply_starCol hk2 hkN κ d, ← stirlingLinearEquiv_momentPt hkN _, LinearEquiv.symm_apply_apply]
  let toFun : PolytopeAffAut (kStarRelaxPolytope k N) → {σ : Perm (Fin N) // IsMomentAffPerm k N σ} :=
    fun κ => ⟨relaxAutPerm hk2 hkN κ, hconj_fwd κ⟩
  let invFun : {σ : Perm (Fin N) // IsMomentAffPerm k N σ} → PolytopeAffAut (kStarRelaxPolytope k N) :=
    fun ⟨σ, hσ⟩ => by
      let κ₀ := Classical.choose hσ; have hκ₀ := Classical.choose_spec hσ
      let κ : AffineAuto k := ⟨U * κ₀.lin * U⁻¹, U.val *ᵥ κ₀.trans⟩
      have hκ_col : ∀ d : Fin N, κ.apply (starCol k N d) = starCol k N (σ d) := fun d => by
        change (U.val * κ₀.lin.val * (U⁻¹).val) *ᵥ starCol k N d + U.val *ᵥ κ₀.trans = _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUinv_mul,
            ← stirlingLinearEquiv_momentPt hkN d, LinearEquiv.symm_apply_apply, ← Matrix.mulVec_add, hU_mul]
        change stirlingLinearEquiv k N hkN (κ₀.apply (momentPt k (d.val : ℚ))) = _
        rw [hκ₀ d, stirlingLinearEquiv_momentPt hkN (σ d)]
      have hmap : ∀ (μ : AffineAuto k) (τ : Perm (Fin N)), (∀ d, μ.apply (starCol k N d) = starCol k N (τ d)) →
          ∀ x ∈ kStarRelaxPolytope k N, μ.apply x ∈ kStarRelaxPolytope k N := fun μ τ hμ x hx => by
        rw [kStarRelaxPolytope, convexHull_eq] at hx; rcases hx with ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩
        rw [affineAuto_apply_centerMass μ t w z hw1]
        exact Finset.centerMass_mem_convexHull t hw0 (by linarith) fun i hi => by
          obtain ⟨d, hd⟩ := hz i hi; rw [← hd, hμ d]; exact ⟨τ d, rfl⟩
      have hsym_col : ∀ d : Fin N, κ.symm.apply (starCol k N d) = starCol k N (σ⁻¹ d) := fun d => by
        have h1 := hκ_col (σ⁻¹ d); rw [show σ (σ⁻¹ d) = d from by simp] at h1
        rw [← h1, κ.symm_apply]
      exact ⟨κ, Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hmap κ σ hκ_col x hx)
        (fun x hx => ⟨κ.symm.apply x, hmap κ.symm σ⁻¹ hsym_col x hx, κ.apply_symm x⟩)⟩
  have hinv_col : ∀ (s : {σ : Perm (Fin N) // IsMomentAffPerm k N σ}) (d : Fin N),
      (invFun s).1.apply (starCol k N d) = starCol k N (s.1 d) := fun ⟨σ, hσ⟩ d => by
    change (U.val * (Classical.choose hσ).lin.val * (U⁻¹).val) *ᵥ starCol k N d +
      U.val *ᵥ (Classical.choose hσ).trans = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUinv_mul,
        ← stirlingLinearEquiv_momentPt hkN d, LinearEquiv.symm_apply_apply, ← Matrix.mulVec_add, hU_mul]
    change stirlingLinearEquiv k N hkN ((Classical.choose hσ).apply (momentPt k (d.val : ℚ))) = _
    rw [Classical.choose_spec hσ d, stirlingLinearEquiv_momentPt hkN]
  refine ⟨toFun, invFun, fun κ => Subtype.ext ?_, fun s => Subtype.ext ?_⟩
  · refine affineAuto_eq_of_eq_on_affIndep
      (starCol_affineIndependent hkN (le_refl (k + 1)) (fun i : Fin (k + 1) => ⟨i.val, by omega⟩)
        (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))) fun i => ?_
    rw [hinv_col (toFun κ), relaxAutPerm_apply_starCol hk2 hkN]
  · ext d; apply congrArg Fin.val; apply starCol_injective (by omega) hkN
    rw [← relaxAutPerm_apply_starCol hk2 hkN (invFun s) d, hinv_col s d]
/-- **Augmented `(k + 1) × (k + 1)` Vandermonde matrix with columns `(1, t_j, t_j^2, ..., t_j^k)`.** -/
def augMomentMat {k : ℕ} (t : Fin (k + 1) → ℚ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
  (Matrix.vandermonde t)ᵀ
private lemma augMomentMat_det {k : ℕ} (t : Fin (k + 1) → ℚ) :
    (augMomentMat t).det = ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (t j - t i) := by
  rw [augMomentMat, Matrix.det_transpose, Matrix.det_vandermonde]
/-- **Block-matrix representation `blockAffMat κ` of `κ : AffineAuto k` in homogeneous coordinates.** -/
def blockAffMat {k : ℕ} (κ : AffineAuto k) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
  Fin.cons (Fin.cons 1 0) (fun i => Fin.cons (κ.trans i) (κ.lin.val i))
private lemma blockAffMat_det {k : ℕ} (κ : AffineAuto k) : (blockAffMat κ).det = κ.lin.val.det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (k + 1)) (fun j _ hj => by
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj; simp [blockAffMat]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Fin.val_zero, pow_zero, one_mul, blockAffMat, Fin.cons_zero]; congr 1
private lemma blockAffMat_mul_augMomentMat {k : ℕ} (κ : AffineAuto k) (t s : Fin (k + 1) → ℚ)
    (h : ∀ j : Fin (k + 1), κ.apply (momentPt k (t j)) = momentPt k (s j)) :
    blockAffMat κ * augMomentMat t = augMomentMat s := by
  ext r j; refine Fin.cases ?_ (fun i => ?_) r
  · rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [blockAffMat, augMomentMat, Matrix.vandermonde_apply]
  · have hi := congrFun (h j) i; simp only [AffineAuto.apply, Matrix.mulVec, dotProduct, Pi.add_apply, momentPt] at hi
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [blockAffMat, augMomentMat, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Fin.cons_succ, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    linarith
/-- **Every injective `(k + 1)`-tuple maps to any other on the moment curve via an `AffineAuto k`.** -/
theorem exists_affineAuto_momentPt_of_inj {k : ℕ} (t s : Fin (k + 1) → ℚ)
    (ht : Function.Injective t) (hs : Function.Injective s) :
    ∃ κ : AffineAuto k, ∀ j : Fin (k + 1), κ.apply (momentPt k (t j)) = momentPt k (s j) := by
  have hdet_ne : ∀ u : Fin (k + 1) → ℚ, Function.Injective u → (augMomentMat u).det ≠ 0 := fun u hu => by
    rw [augMomentMat_det]; refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr fun h => ne_of_gt (Finset.mem_Ioi.mp hj) (hu h)
  have ht_u : IsUnit (augMomentMat t).det := isUnit_iff_ne_zero.mpr (hdet_ne t ht)
  have hs_u : IsUnit (augMomentMat s).det := isUnit_iff_ne_zero.mpr (hdet_ne s hs)
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := augMomentMat s * (augMomentMat t)⁻¹
  have hM_mul : M * augMomentMat t = augMomentMat s := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ht_u, Matrix.mul_one]
  have hM_row0 : ∀ r : Fin (k + 1), M 0 r = if r = 0 then 1 else 0 := by
    have hrow : (fun r => M 0 r) ᵥ* augMomentMat t = (fun r => if r = 0 then (1 : ℚ) else 0) ᵥ* augMomentMat t := by
      ext j; have h1 := congrFun (congrFun hM_mul 0) j
      simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, augMomentMat, Matrix.transpose_apply,
        Matrix.vandermonde_apply, Fin.val_zero, pow_zero] at h1 ⊢
      rw [h1, Finset.sum_eq_single (0 : Fin (k + 1)) (fun r _ hr => by simp [hr])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hinv := congrArg (fun v => v ᵥ* (augMomentMat t)⁻¹) hrow
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ ht_u, Matrix.vecMul_one] at hinv; exact congrFun hinv
  let C : Matrix (Fin k) (Fin k) ℚ := fun i j => M i.succ j.succ; let b : Fin k → ℚ := fun i => M i.succ 0
  have hM_det : M.det = C.det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (k + 1))
      (fun j _ hj => by simp [hM_row0 j, hj]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Fin.val_zero, pow_zero, one_mul, hM_row0 0, ↓reduceIte]; rfl
  have hC_u : IsUnit C.det := by
    rw [← hM_det]; dsimp only [M]; rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hs_u.mul ht_u.ringInverse
  let U : (Matrix (Fin k) (Fin k) ℚ)ˣ := (Matrix.isUnit_iff_isUnit_det C).mpr hC_u |>.unit
  have hU : U.val = C := IsUnit.unit_spec _; refine ⟨⟨U, b⟩, fun j => funext fun i => ?_⟩
  have h1 := congrFun (congrFun hM_mul i.succ) j; rw [Matrix.mul_apply, Fin.sum_univ_succ] at h1
  simp only [AffineAuto.apply, hU, C, b, Matrix.mulVec, dotProduct, Pi.add_apply, momentPt]
  simp only [augMomentMat, Matrix.transpose_apply, Matrix.vandermonde_apply, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ] at h1
  linarith
/-- **Algebraic Vandermonde determinant scaling (purely algebraic over `ℚ`):** every
affine symmetry `σ` of `{momentPt k d : d < N}` preserves `|∏_{i < j} (t_j - t_i)|` on every
`(k + 1)`-tuple `t : Fin (k + 1) → Fin N`. -/
theorem momentAffPerm_abs_vandermonde {k N : ℕ} (hkN : k < N) {σ : Perm (Fin N)}
    (hσ : IsMomentAffPerm k N σ) (t : Fin (k + 1) → Fin N) :
    |∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (((σ (t j)).val : ℚ) - ((σ (t i)).val : ℚ))| =
      |∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (((t j).val : ℚ) - ((t i).val : ℚ))| := by
  obtain ⟨κ, hκ⟩ := hσ
  have hscale : ∀ u : Fin (k + 1) → Fin N, (augMomentMat (fun j => ((σ (u j)).val : ℚ))).det =
        κ.lin.val.det * (augMomentMat (fun j => ((u j).val : ℚ))).det := fun u => by
    rw [← blockAffMat_mul_augMomentMat κ _ _ (fun j => hκ (u j)), Matrix.det_mul, blockAffMat_det]
  have hiter : ∀ m : ℕ, ∀ u : Fin (k + 1) → Fin N, (augMomentMat (fun j => (((σ ^ m) (u j)).val : ℚ))).det =
        κ.lin.val.det ^ m * (augMomentMat (fun j => ((u j).val : ℚ))).det := by
    intro m; induction m with
    | zero => intro u; simp
    | succ m ih =>
      intro u; have h1 := hscale (fun j => (σ ^ m) (u j))
      have hperm : ∀ j, σ ((σ ^ m) (u j)) = (σ ^ (m + 1)) (u j) := fun j => by rw [pow_succ']; rfl
      simp_rw [hperm] at h1; rw [h1, ih u, pow_succ']; ring
  let n : ℕ := orderOf σ; have hn_pos : 0 < n := orderOf_pos σ
  let u₀ : Fin (k + 1) → Fin N := fun j => ⟨j.val, by omega⟩
  have hu₀_det : (augMomentMat (fun j => ((u₀ j).val : ℚ))).det ≠ 0 := by
    rw [augMomentMat_det]; refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (fun h => by
      have := Nat.cast_injective h; dsimp [u₀] at this; have := Fin.lt_def.mp (Finset.mem_Ioi.mp hj); omega)
  have hpow1 : κ.lin.val.det ^ n = 1 := by
    have h := hiter n u₀; rw [pow_orderOf_eq_one] at h
    have h0 : (κ.lin.val.det ^ n - 1) * (augMomentMat (fun j => ((u₀ j).val : ℚ))).det = 0 := by
      simp only [Perm.coe_one, id_eq] at h; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu₀_det)
  have habs1 : |κ.lin.val.det| = 1 := by
    have h1 : |κ.lin.val.det| ^ n = 1 := by rw [← abs_pow, hpow1, abs_one]
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : |κ.lin.val.det| ^ n < 1 := pow_lt_one₀ (abs_nonneg _) hlt (by omega); linarith
    · have : 1 < |κ.lin.val.det| ^ n := one_lt_pow₀ hgt (by omega); linarith
  have hst := congrArg abs (hscale t)
  rw [abs_mul, habs1, one_mul, augMomentMat_det, augMomentMat_det] at hst; exact hst
/-- **Case `N = k + 1` of Repaired `Theorem 16` (`2 ≤ k`, strictly guarded `k ≤ N - 1`):**
every permutation of `Fin (k + 1)` induces a unique affine automorphism of `P̃_{k; k+1}`. -/
theorem thm16_simplex_case {k : ℕ} (hk2 : 2 ≤ k) :
    Nonempty (PolytopeAffAut (kStarRelaxPolytope k (k + 1)) ≃ Perm (Fin (k + 1))) ∧
    ∀ σ : Perm (Fin (k + 1)), IsMomentAffPerm k (k + 1) σ := by
  have hall : ∀ σ : Perm (Fin (k + 1)), IsMomentAffPerm k (k + 1) σ := fun σ =>
    exists_affineAuto_momentPt_of_inj (fun j : Fin (k + 1) => (j.val : ℚ))
      (fun j : Fin (k + 1) => ((σ j).val : ℚ))
      (fun _ _ h => Fin.ext (Nat.cast_injective h))
      (fun _ _ h => σ.injective (Fin.ext (Nat.cast_injective h)))
  exact ⟨⟨(relaxAutEquivMomentPerm hk2 (Nat.lt_succ_self k)).trans
    ⟨Subtype.val, fun σ => ⟨σ, hall σ⟩, fun _ => rfl, fun _ => rfl⟩⟩, hall⟩
/-- **Zero-denominator guard (`[Rauh17-P2-1]`):** `[N - 1]_k = 0` whenever `1 ≤ N ≤ k`. -/
theorem thm16_zero_denom_guard {k N : ℕ} (hN1 : 1 ≤ N) (hNk : N ≤ k) :
    fallingFact ((N - 1 : ℕ) : ℚ) k = 0 := fallingFact_eq_zero_of_lt (by omega)
/-- **Concrete `[Rauh17-P2-1]` witness at `k = 3, N = 3`: `[(3 - 1)]_3 = 0`.** -/
theorem thm16_zero_denom_guard_k3_N3 : fallingFact ((3 - 1 : ℕ) : ℚ) 3 = 0 :=
  thm16_zero_denom_guard (by omega) (le_refl 3)
private lemma alt_choose_poly_sum_eq_zero : ∀ (n : ℕ) (p : ℚ[X]), p.natDegree < n →
    ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j * (Nat.choose n j : ℚ) * p.eval (j : ℚ) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, p, h => by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)]
      simp [Finset.sum_range_succ]
  | n + 2, p, h => by
      let q : ℚ[X] := p.comp (X + C 1) - p
      have hX1_deg : (X + C (1 : ℚ)).natDegree = 1 := by
        rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]; exact natDegree_X
      have hX1_lc : (X + C (1 : ℚ)).leadingCoeff = 1 := by
        rw [leadingCoeff, hX1_deg, coeff_add, coeff_X, coeff_C]; simp
      have hq_deg : q.natDegree < n + 1 := by
        by_cases hpd : p.natDegree = 0
        · dsimp only [q]; rw [Polynomial.eq_C_of_natDegree_eq_zero hpd]; simp
        · have hle : q.natDegree ≤ p.natDegree - 1 := by
            apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro m hm
            have hdeg_eq : (p.comp (X + C 1)).natDegree = p.natDegree := by rw [natDegree_comp, hX1_deg, mul_one]
            rcases lt_or_eq_of_le (by omega : p.natDegree ≤ m) with hgt | rfl
            · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (hdeg_eq.symm ▸ hgt),
                  coeff_eq_zero_of_natDegree_lt hgt, sub_self]
            · have hlc := Polynomial.leadingCoeff_comp (show (X + C (1 : ℚ)).natDegree ≠ 0 by omega) (p := p)
              rw [hX1_lc, one_pow, mul_one, leadingCoeff, leadingCoeff, hdeg_eq] at hlc; rw [coeff_sub, hlc, sub_self]
          omega
      have ih := alt_choose_poly_sum_eq_zero (n + 1) q hq_deg
      have hq_ev : ∀ j : ℕ, q.eval (j : ℚ) = p.eval ((j + 1 : ℕ) : ℚ) - p.eval (j : ℚ) := fun j => by simp [q]
      simp_rw [hq_ev, mul_sub, Finset.sum_sub_distrib] at ih
      have hsplit : ∑ j ∈ Finset.range (n + 3), (-1 : ℚ) ^ j * (Nat.choose (n + 2) j : ℚ) * p.eval (j : ℚ) =
          -(∑ j ∈ Finset.range (n + 2), (-1 : ℚ) ^ j * (Nat.choose (n + 1) j : ℚ) * p.eval ((j + 1 : ℕ) : ℚ) -
            ∑ j ∈ Finset.range (n + 2), (-1 : ℚ) ^ j * (Nat.choose (n + 1) j : ℚ) * p.eval (j : ℚ)) := by
        rw [Finset.sum_range_succ' (fun j => (-1 : ℚ) ^ j * (Nat.choose (n + 2) j : ℚ) * p.eval (j : ℚ)),
            Finset.sum_range_succ (fun j => (-1 : ℚ) ^ j * (Nat.choose (n + 1) j : ℚ) * p.eval ((j + 1 : ℕ) : ℚ)),
            Finset.sum_range_succ' (fun j => (-1 : ℚ) ^ j * (Nat.choose (n + 1) j : ℚ) * p.eval (j : ℚ))]
        have hch_split : ∀ x : ℕ, (Nat.choose (n + 2) (x + 1) : ℚ) =
            (Nat.choose (n + 1) x : ℚ) + (Nat.choose (n + 1) (x + 1) : ℚ) := fun x => by
          exact_mod_cast Nat.choose_succ_succ (n + 1) x
        simp_rw [hch_split]
        rw [Finset.sum_range_succ (fun x => (-1 : ℚ) ^ (x + 1) *
          ((Nat.choose (n + 1) x : ℚ) + (Nat.choose (n + 1) (x + 1) : ℚ)) * p.eval ((x + 1 : ℕ) : ℚ))]
        simp only [pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_self, Nat.cast_zero,
          Nat.cast_one, one_mul, mul_one, add_zero, add_mul, mul_add, Finset.sum_add_distrib]
        have hneg : ∀ x : ℕ, (-1 : ℚ) ^ (x + 1) = -((-1 : ℚ) ^ x) := fun x => by rw [pow_succ]; ring
        simp_rw [hneg, neg_mul, Finset.sum_neg_distrib]; ring
      rw [hsplit, ih, neg_zero]
private lemma choose_eq_iff_symm {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    Nat.choose m i = Nat.choose m j ↔ i = j ∨ i + j = m := by
  constructor
  · intro heq
    have hstep : ∀ r : ℕ, r < m / 2 → Nat.choose m r < Nat.choose m (r + 1) := fun r hr => by
      have h1 := Nat.choose_succ_right_eq m r; have hpos := Nat.choose_pos (by omega : r ≤ m)
      have h2 := Nat.mul_lt_mul_of_pos_right (by omega : r + 1 < m - r) hpos; nlinarith
    have hstrict : ∀ a b : ℕ, a < b → b ≤ m / 2 → Nat.choose m a < Nat.choose m b := fun a b hab hb => by
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases hba : a = b
        · subst hba; exact hstep a (by omega)
        · exact lt_trans (ih (by omega) (by omega)) (hstep b (by omega))
    let a := min i (m - i); let b := min j (m - j)
    have hca : Nat.choose m a = Nat.choose m i := by
      dsimp [a]; by_cases h : i ≤ m - i
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega), Nat.choose_symm hi]
    have hcb : Nat.choose m b = Nat.choose m j := by
      dsimp [b]; by_cases h : j ≤ m - j
      · rw [min_eq_left h]
      · rw [min_eq_right (by omega), Nat.choose_symm hj]
    have hab : a = b := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (hstrict a b hlt (by dsimp [b]; omega)) (hca.trans (heq.trans hcb.symm))
      · exact ne_of_gt (hstrict b a hgt (by dsimp [a]; omega)) (hca.trans (heq.trans hcb.symm))
    dsimp [a, b] at hab; omega
  · rintro (rfl | hsum)
    · rfl
    · rw [show j = m - i by omega, Nat.choose_symm hi]
/-- **Radon kernel weight `λ_j = (-1)^j C(k + 1, j)` on `Fin (k + 2)`.** -/
def radonWeight (k : ℕ) (j : Fin (k + 2)) : ℚ := (-1 : ℚ) ^ j.val * (Nat.choose (k + 1) j.val : ℚ)
/-- **Exact characterization of `IsMomentAffPerm k (k + 2) σ` via the 1D Radon kernel `radonWeight k`.** -/
theorem isMomentAffPerm_k_add_two_iff {k : ℕ} (_hk2 : 2 ≤ k) (σ : Perm (Fin (k + 2))) : IsMomentAffPerm k (k + 2) σ ↔
      (∃ c : ℚ, (c = 1 ∨ c = -1) ∧ ∀ j : Fin (k + 2), radonWeight k (σ j) = c * radonWeight k j) := by
  have hsum0 : ∑ j : Fin (k + 2), radonWeight k j = 0 := by
    simp only [radonWeight]; rw [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℚ) ^ j * (Nat.choose (k + 1) j : ℚ))]
    simpa using alt_choose_poly_sum_eq_zero (k + 1) (1 : ℚ[X]) (by simp)
  have hmom0 : ∑ j : Fin (k + 2), radonWeight k j • momentPt k (j.val : ℚ) = 0 := funext fun r => by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, momentPt, radonWeight]
    rw [Fin.sum_univ_eq_sum_range (fun j => (-1 : ℚ) ^ j * (Nat.choose (k + 1) j : ℚ) * (j : ℚ) ^ (r.val + 1))]
    simpa using alt_choose_poly_sum_eq_zero (k + 1) (X ^ (r.val + 1)) (by rw [natDegree_X_pow]; omega)
  have hlam_ne : ∀ j : Fin (k + 2), radonWeight k j ≠ 0 := fun j =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega))))
  have hkern_uniq : ∀ w : Fin (k + 2) → ℚ, (∑ j, w j = 0) → (∑ j, w j • momentPt k (j.val : ℚ) = 0) →
      ∃ c : ℚ, ∀ j : Fin (k + 2), w j = c * radonWeight k j := fun w hw0 hwm => by
    let c := w 0 / radonWeight k 0; refine ⟨c, fun j => ?_⟩
    let u : Fin (k + 1) → ℚ := fun i => w i.succ - c * radonWeight k i.succ
    have h0 : w 0 - c * radonWeight k 0 = 0 := by dsimp [c]; rw [div_mul_cancel₀ _ (hlam_ne 0), sub_self]
    have hu0 : ∑ i : Fin (k + 1), u i = 0 := by
      have htot : ∑ x : Fin (k + 2), (w x - c * radonWeight k x) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw0, hsum0, mul_zero, sub_self]
      rw [Fin.sum_univ_succ] at htot; linarith
    have hum : Finset.univ.weightedVSub (fun i : Fin (k + 1) => momentPt k (i.succ.val : ℚ)) u = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hu0]; ext r
      have htot := congrFun (show ∑ x : Fin (k + 2), (w x - c * radonWeight k x) • momentPt k (x.val : ℚ) = 0 by
        simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hwm, hmom0, smul_zero, sub_self]) r
      rw [Fin.sum_univ_succ] at htot
      simpa only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        h0, zero_mul, zero_add] using htot
    have hind := momentPt_affineIndependent (k := k) (le_refl (k + 1)) (fun i : Fin (k + 1) => (i.succ.val : ℚ))
      (fun _ _ h => Fin.succ_injective (k + 1) (Fin.ext (Nat.cast_injective h)))
    refine Fin.cases (by linarith) (fun i => by
      have := hind Finset.univ u hu0 hum i (Finset.mem_univ i); dsimp [u] at this; linarith) j
  refine ⟨fun ⟨κ, hκ⟩ => ?_, fun ⟨c, hc, hlam⟩ => ?_⟩
  · let w : Fin (k + 2) → ℚ := fun j => radonWeight k (σ⁻¹ j)
    have hw0 : ∑ j, w j = 0 := (Equiv.sum_comp σ⁻¹ (radonWeight k)).trans hsum0
    have hwm : ∑ j, w j • momentPt k (j.val : ℚ) = 0 := by
      rw [show ∑ j : Fin (k + 2), w j • momentPt k (j.val : ℚ) =
        ∑ i : Fin (k + 2), radonWeight k i • κ.apply (momentPt k (i.val : ℚ)) by
        rw [← Equiv.sum_comp σ (fun j => w j • momentPt k (j.val : ℚ))]
        exact Finset.sum_congr rfl fun i _ => by simp [w, hκ i]]
      ext r; simp only [AffineAuto.apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [show ∑ i : Fin (k + 2), radonWeight k i *
            (∑ l : Fin k, κ.lin.val r l * momentPt k (i.val : ℚ) l + κ.trans r) =
          ∑ l : Fin k, κ.lin.val r l * (∑ i : Fin (k + 2), radonWeight k i * momentPt k (i.val : ℚ) l) +
          (∑ i : Fin (k + 2), radonWeight k i) * κ.trans r by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]; congr 1
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
        hsum0, zero_mul, add_zero]
      exact Finset.sum_eq_zero fun l _ => by
        have hl := congrFun hmom0 l
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hl; rw [hl, mul_zero]
    obtain ⟨c₀, hc₀⟩ := hkern_uniq w hw0 hwm
    have hc₀_ne : c₀ ≠ 0 := fun h0 => hlam_ne (σ⁻¹ 0) (by have := hc₀ 0; simp [w, h0] at this; exact this)
    have hinv : ∀ j : Fin (k + 2), radonWeight k (σ j) = c₀⁻¹ * radonWeight k j := fun j => by
      have h1 := hc₀ (σ j); dsimp only [w] at h1; rw [show σ⁻¹ (σ j) = j from by simp] at h1
      rw [h1, inv_mul_cancel_left₀ hc₀_ne]
    have habs : |c₀⁻¹| = 1 := mul_right_cancel₀
      (ne_of_gt (Finset.sum_pos (fun j _ => abs_pos.mpr (hlam_ne j)) Finset.univ_nonempty))
      (by rw [Finset.mul_sum, one_mul, ← Equiv.sum_comp σ (fun j => |radonWeight k j|)]
          exact Finset.sum_congr rfl fun j _ => by rw [hinv j, abs_mul])
    exact ⟨c₀⁻¹, eq_or_eq_neg_of_abs_eq (by rw [habs]), hinv⟩
  · have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    obtain ⟨κ, hκ⟩ := exists_affineAuto_momentPt_of_inj (fun i : Fin (k + 1) => (i.castSucc.val : ℚ))
      (fun i : Fin (k + 1) => ((σ i.castSucc).val : ℚ))
      (fun _ _ h => Fin.castSucc_injective (k + 1) (Fin.ext (Nat.cast_injective h)))
      (fun _ _ h => Fin.castSucc_injective (k + 1) (σ.injective (Fin.ext (Nat.cast_injective h))))
    refine ⟨κ, fun j => Fin.lastCases ?_ (fun i => hκ i) j⟩
    have hlast_eq : ∀ u : Fin (k + 2) → Fin k → ℚ, (∑ x : Fin (k + 2), radonWeight k x • u x = 0) →
        u (Fin.last (k + 1)) = -(radonWeight k (Fin.last (k + 1)))⁻¹ •
          ∑ i : Fin (k + 1), radonWeight k i.castSucc • u i.castSucc := fun u hu => by
      rw [Fin.sum_univ_castSucc] at hu
      rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hu, smul_smul, inv_mul_cancel₀ (hlam_ne _), one_smul]
    have hmom_σ : ∑ x : Fin (k + 2), radonWeight k x • momentPt k ((σ x).val : ℚ) = 0 :=
      (smul_eq_zero.mp (show c • ∑ x : Fin (k + 2), radonWeight k x • momentPt k ((σ x).val : ℚ) = 0 by
        rw [Finset.smul_sum]
        convert (Equiv.sum_comp σ (fun x => radonWeight k x • momentPt k (x.val : ℚ))).trans hmom0 using 2 with x
        rw [hlam x, mul_smul])).resolve_left hc_ne
    have hsum_cast : ∑ i : Fin (k + 1), radonWeight k i.castSucc = -radonWeight k (Fin.last (k + 1)) := by
      rw [Fin.sum_univ_castSucc] at hsum0; linarith
    rw [hlast_eq _ hmom0, hlast_eq _ hmom_σ]; ext r
    simp only [AffineAuto.apply, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [show ∑ l : Fin k, κ.lin.val r l * (-(radonWeight k (Fin.last (k + 1)))⁻¹ *
          ∑ i : Fin (k + 1), radonWeight k i.castSucc * momentPt k (i.castSucc.val : ℚ) l) =
        -(radonWeight k (Fin.last (k + 1)))⁻¹ * ∑ i : Fin (k + 1),
          radonWeight k i.castSucc * (κ.lin.val *ᵥ momentPt k (i.castSucc.val : ℚ)) r by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      show κ.trans r = -(radonWeight k (Fin.last (k + 1)))⁻¹ *
          ∑ i : Fin (k + 1), radonWeight k i.castSucc * κ.trans r by
        rw [← Finset.sum_mul, hsum_cast]; field_simp [hlam_ne (Fin.last (k + 1))],
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hi := congrFun (hκ i) r; simp only [AffineAuto.apply, Pi.add_apply] at hi; rw [← mul_add, hi]
/-- **Repaired `Theorem 16` (`N = k + 2`, odd `k ≥ 3` — Refutation of Published `Theorem 16`):**
`Aut_aff(P̃_{k; k+2}) ≃ (Fin ((k + 1) / 2) → Bool)` of cardinality `2^{(k + 1) / 2}`. -/
theorem thm16_repaired_odd_k_add_two {k : ℕ} (hk3 : 3 ≤ k) (hkodd : Odd k) :
    Nonempty (PolytopeAffAut (kStarRelaxPolytope k (k + 2)) ≃ (Fin ((k + 1) / 2) → Bool)) ∧
    (∀ σ : Perm (Fin (k + 2)), IsMomentAffPerm k (k + 2) σ ↔
      ∀ j : Fin (k + 2), σ j = j ∨ σ j = ⟨k + 1 - j.val, by omega⟩) := by
  have hchar : ∀ σ : Perm (Fin (k + 2)), IsMomentAffPerm k (k + 2) σ ↔
      ∀ j : Fin (k + 2), σ j = j ∨ σ j = ⟨k + 1 - j.val, by omega⟩ := fun σ => by
    rw [isMomentAffPerm_k_add_two_iff (by omega)]; rcases hkodd with ⟨m, rfl⟩; constructor
    · rintro ⟨c, hc, hlam⟩ j
      have habs : Nat.choose (2 * m + 2) (σ j).val = Nat.choose (2 * m + 2) j.val := by
        have h := congrArg abs (hlam j)
        simp only [radonWeight, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast] at h
        rw [show |c| = 1 from by rcases hc with rfl | rfl <;> norm_num, one_mul] at h; exact_mod_cast h
      exact ((choose_eq_iff_symm (by omega : (σ j).val ≤ 2 * m + 2) (by omega : j.val ≤ 2 * m + 2)).mp habs).elim
        (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext (by dsimp; omega)))
    · intro hpair; refine ⟨1, Or.inl rfl, fun j => ?_⟩; rw [one_mul]; rcases hpair j with h | h
      · rw [h]
      · rw [h]; unfold radonWeight; dsimp only; rw [Nat.choose_symm (by omega : j.val ≤ 2 * m + 2)]
        have h1 : (-1 : ℚ) ^ (2 * m + 2 - j.val) * (-1 : ℚ) ^ j.val = 1 := by
          rw [← pow_add, show (2 * m + 2 - j.val) + j.val = 2 * (m + 1) by omega, pow_mul]; norm_num
        have h2 : (-1 : ℚ) ^ j.val * (-1 : ℚ) ^ j.val = 1 := by
          rw [← pow_add, show j.val + j.val = 2 * j.val by omega, pow_mul]; norm_num
        rw [show (-1 : ℚ) ^ (2 * m + 2 - j.val) = (-1 : ℚ) ^ j.val by
          linear_combination (-1 : ℚ) ^ j.val * h1 - (-1 : ℚ) ^ (2 * m + 2 - j.val) * h2]
  rcases hkodd with ⟨m, rfl⟩; let half : ℕ := (2 * m + 1 + 1) / 2
  have hhalf : half = m + 1 := by dsimp [half]; omega
  let toBits : {σ : Perm (Fin (2 * m + 1 + 2)) // IsMomentAffPerm (2 * m + 1) (2 * m + 1 + 2) σ} →
      (Fin half → Bool) := fun ⟨σ, _⟩ i => decide (σ ⟨i.val, by omega⟩ ≠ ⟨i.val, by omega⟩)
  let fromBitsFun : (Fin half → Bool) → Fin (2 * m + 1 + 2) → Fin (2 * m + 1 + 2) := fun b j =>
    if hlt : j.val < half then if b ⟨j.val, hlt⟩ then ⟨2 * m + 2 - j.val, by omega⟩ else j
    else if hgt : 2 * m + 2 - j.val < half then
      if b ⟨2 * m + 2 - j.val, hgt⟩ then ⟨2 * m + 2 - j.val, by omega⟩ else j
    else j
  have hinv_bits : ∀ b j, fromBitsFun b (fromBitsFun b j) = j := fun b j => by
    by_cases h1 : j.val < half
    · by_cases hb : b ⟨j.val, h1⟩ = true
      · rw [show fromBitsFun b j = ⟨2 * m + 2 - j.val, by omega⟩ by simp [fromBitsFun, h1, hb]]
        have hn : ¬ (2 * m + 2 - j.val < half) := by omega
        have hg : 2 * m + 2 - (2 * m + 2 - j.val) < half := by omega
        have hidx : (⟨2 * m + 2 - (2 * m + 2 - j.val), hg⟩ : Fin half) = ⟨j.val, h1⟩ := Fin.ext (by dsimp; omega)
        simp only [fromBitsFun, hn, ↓reduceDIte, hg, hidx, hb, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
      · rw [show fromBitsFun b j = j by simp [fromBitsFun, h1, hb]]; simp [fromBitsFun, h1, hb]
    · by_cases h2 : 2 * m + 2 - j.val < half
      · by_cases hb : b ⟨2 * m + 2 - j.val, h2⟩ = true
        · rw [show fromBitsFun b j = ⟨2 * m + 2 - j.val, by omega⟩ by simp [fromBitsFun, h1, h2, hb]]
          simp only [fromBitsFun, h2, ↓reduceDIte, hb, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
        · rw [show fromBitsFun b j = j by simp [fromBitsFun, h1, h2, hb]]; simp [fromBitsFun, h1, h2, hb]
      · rw [show fromBitsFun b j = j by simp [fromBitsFun, h1, h2]]; simp [fromBitsFun, h1, h2]
  let fromBits : (Fin half → Bool) →
      {σ : Perm (Fin (2 * m + 1 + 2)) // IsMomentAffPerm (2 * m + 1) (2 * m + 1 + 2) σ} := fun b =>
    ⟨⟨fromBitsFun b, fromBitsFun b, hinv_bits b, hinv_bits b⟩, (hchar _).mpr fun j => by
      dsimp only [Equiv.coe_fn_mk, fromBitsFun]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl⟩
  refine ⟨⟨(relaxAutEquivMomentPerm (by omega) (by omega)).trans
    ⟨toBits, fromBits, fun ⟨σ, hσ⟩ => Subtype.ext ?_, fun b => ?_⟩⟩, hchar⟩
  · have hp := (hchar σ).mp hσ; ext j; dsimp only [fromBits, toBits, Equiv.coe_fn_mk, fromBitsFun]
    split_ifs with h1 h2 h3 h4
    · rcases hp j with heq | heq; simp [heq] at h2; rw [heq]
    · simp only [decide_eq_true_eq, not_not] at h2; rw [h2]
    · simp only [decide_eq_true_eq] at h4
      have hsym : σ ⟨2 * m + 2 - j.val, by omega⟩ = j := (hp _).elim (fun h => absurd h h4)
        (fun h => h.trans (Fin.ext (by dsimp; omega)))
      rcases hp j with heq | heq
      · exfalso; have := congrArg Fin.val (σ.injective (hsym.trans heq.symm)); dsimp at this; omega
      · rw [heq]
    · simp only [decide_eq_true_eq, not_not] at h4
      rcases hp j with heq | heq; rw [heq]
      exfalso; have := congrArg Fin.val (σ.injective (heq.trans h4.symm)); dsimp at this; omega
    · rcases hp j with heq | heq; rw [heq]; rw [heq]; dsimp; omega
  · funext i; dsimp only [toBits, fromBits, Equiv.coe_fn_mk, fromBitsFun]; simp only [i.isLt, ↓reduceDIte]
    have hne : (⟨2 * m + 2 - i.val, by omega⟩ : Fin (2 * m + 1 + 2)) ≠ ⟨i.val, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    cases hb : b i <;> simp [hne]
/-- **Repaired `Theorem 16` (`N = k + 2`, even `k ≥ 2`):** `Aut_aff(P̃_{k; k+2}) = {id, φ}` (order 2). -/
theorem thm16_repaired_even_k_add_two {k : ℕ} (hk2 : 2 ≤ k) (hkeven : Even k) :
    ∀ κ : PolytopeAffAut (kStarRelaxPolytope k (k + 2)), κ.1 = idAffineAuto k ∨ κ.1 = complementAuto k := by
  intro κ; let e := relaxAutEquivMomentPerm hk2 (by omega : k < k + 2)
  obtain ⟨c, hc, hlam⟩ := (isMomentAffPerm_k_add_two_iff hk2 (e κ).1).mp (e κ).2; rcases hkeven with ⟨m, rfl⟩
  have hne_lam : ∀ j : Fin (m + m + 2), (-1 : ℚ) ^ j.val * (Nat.choose (m + m + 1) j.val : ℚ) ≠ 0 := fun j =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega))))
  have habs_j : ∀ j : Fin (m + m + 2), ((e κ).1 j).val = j.val ∨ ((e κ).1 j).val + j.val = m + m + 1 := fun j => by
    have h := congrArg abs (hlam j)
    simp only [radonWeight, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast] at h
    rw [show |c| = 1 from by rcases hc with rfl | rfl <;> norm_num, one_mul] at h
    exact (choose_eq_iff_symm (by omega) (by omega)).mp (by exact_mod_cast h)
  have haff := starCol_affineIndependent (by omega : m + m < m + m + 2) (le_refl _)
    (fun i : Fin (m + m + 1) => ⟨i.val, by have := i.isLt; omega⟩)
    (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
  rcases hc with rfl | rfl
  · left; refine affineAuto_eq_of_eq_on_affIndep haff fun i => ?_
    rw [relaxAutPerm_apply_starCol hk2 (by omega) κ, idAffineAuto_apply]; congr 1
    have hi := i.isLt
    rcases habs_j ⟨i.val, by omega⟩ with h | h
    · exact Fin.ext h
    · exfalso; have hj := hlam ⟨i.val, by omega⟩; unfold radonWeight at hj; dsimp only at h
      rw [show ((e κ).1 ⟨i.val, by omega⟩).val = m + m + 1 - i.val by omega,
        Nat.choose_symm (by omega : i.val ≤ m + m + 1)] at hj
      have h1 : (-1 : ℚ) ^ (m + m + 1 - i.val) * (-1 : ℚ) ^ i.val = -1 := by
        rw [← pow_add, show (m + m + 1 - i.val) + i.val = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℚ) ^ i.val * (-1 : ℚ) ^ i.val = 1 := by
        rw [← pow_add, show i.val + i.val = 2 * i.val by omega, pow_mul]; norm_num
      rw [show (-1 : ℚ) ^ (m + m + 1 - i.val) = -((-1 : ℚ) ^ i.val) by
        linear_combination (-1 : ℚ) ^ i.val * h1 - (-1 : ℚ) ^ (m + m + 1 - i.val) * h2, one_mul] at hj
      exact hne_lam ⟨i.val, by omega⟩ (by linarith)
  · right; refine affineAuto_eq_of_eq_on_affIndep haff fun i => ?_
    rw [relaxAutPerm_apply_starCol hk2 (by omega) κ, complementAuto_starCol (by omega)]; congr 1
    have hi := i.isLt
    rcases habs_j ⟨i.val, by omega⟩ with h | h
    · exfalso; have hj := hlam ⟨i.val, by omega⟩; unfold radonWeight at hj; rw [h] at hj
      exact hne_lam ⟨i.val, by omega⟩ (by linarith)
    · exact Fin.ext (by change ((e κ).1 ⟨i.val, by omega⟩).val = _; dsimp at h ⊢; omega)
private lemma finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))
private lemma abs_vandermonde_eq_min_consecutive {k N : ℕ} (_hkN : k < N)
    (f : Fin (k + 1) → Fin N) (hf : Function.Injective f)
    (hdet : |∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (((f j).val : ℚ) - ((f i).val : ℚ))| =
      ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, ((j.val : ℚ) - (i.val : ℚ))) :
    ∃ (a : ℕ) (ha : a + k < N), Finset.univ.image f = (Finset.range (k + 1)).attach.image
      (fun r => (⟨a + r.1, by have := Finset.mem_range.mp r.2; omega⟩ : Fin N)) := by
  let S : Finset ℕ := Finset.univ.image fun i => (f i).val
  have hScard : S.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => hf (Fin.ext h)), Finset.card_univ, Fintype.card_fin]
  let L : List ℕ := S.sort (· ≤ ·); have hLlen : L.length = k + 1 := by rw [Finset.length_sort, hScard]
  let s : Fin (k + 1) → ℕ := fun i => L.get ⟨i.val, by rw [hLlen]; exact i.isLt⟩
  have hs_strict : StrictMono s := fun a b hab => by
    have hle : s a ≤ s b := List.Pairwise.rel_get_of_lt (Finset.pairwise_sort S (· ≤ ·))
      (show (⟨a.val, by rw [hLlen]; exact a.isLt⟩ : Fin L.length) < ⟨b.val, by rw [hLlen]; exact b.isLt⟩ from hab)
    have hne : s a ≠ s b := fun h => ne_of_lt hab (Fin.ext (by
      have h' := congrArg Fin.val ((List.Nodup.get_inj_iff (Finset.sort_nodup S (· ≤ ·))).mp h); exact h'))
    omega
  have hs_mem : ∀ i : Fin (k + 1), ∃ j : Fin (k + 1), (f j).val = s i := fun i => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp (List.get_mem L _)); exact ⟨j, hj⟩
  let gFun : Fin (k + 1) → Fin (k + 1) := fun i => Classical.choose (hs_mem i)
  have hgFun : ∀ i, (f (gFun i)).val = s i := fun i => Classical.choose_spec (hs_mem i)
  let g : Perm (Fin (k + 1)) := Equiv.ofBijective gFun
    (Finite.injective_iff_bijective.mp fun _ _ h => hs_strict.injective (by rw [← hgFun, ← hgFun, h]))
  have hperm_abs : |∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (((f j).val : ℚ) - ((f i).val : ℚ))| =
      ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, ((s j : ℚ) - (s i : ℚ)) := by
    have hsub : augMomentMat (fun i => (s i : ℚ)) = (augMomentMat (fun i => ((f i).val : ℚ))).submatrix id g := by
      ext r j; simp only [augMomentMat, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, Matrix.vandermonde_apply]
      congr 2; exact_mod_cast (hgFun j).symm
    have hdet_eq : (augMomentMat (fun i => (s i : ℚ))).det =
        ((Equiv.Perm.sign g : ℤ) : ℚ) * (augMomentMat (fun i => ((f i).val : ℚ))).det := by
      rw [hsub, Matrix.det_permute']
    have hpos : 0 ≤ ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, ((s j : ℚ) - (s i : ℚ)) :=
      Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
        sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt (hs_strict (Finset.mem_Ioi.mp hj))))
    have hsign : |((Equiv.Perm.sign g : ℤ) : ℚ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
    have h1 := congrArg abs hdet_eq
    rw [abs_mul, hsign, one_mul, augMomentMat_det, augMomentMat_det, abs_of_nonneg hpos] at h1; exact h1.symm
  rw [hperm_abs] at hdet
  have hge : ∀ i : Fin (k + 1), ∀ j ∈ Finset.Ioi i,
      (j.val : ℚ) - (i.val : ℚ) ≤ (s j : ℚ) - (s i : ℚ) := fun i j hj => by
    have hlt_fin : i < j := Finset.mem_Ioi.mp hj; have hlt : i.val < j.val := Fin.lt_def.mp hlt_fin
    have hind : ∀ d : ℕ, ∀ a b : Fin (k + 1), b.val = a.val + d → s a + d ≤ s b := fun d => by
      induction d with
      | zero => intro a b h; have : a = b := Fin.ext (by omega); subst this; omega
      | succ d ih =>
        intro a b h; have hc := ih a ⟨a.val + d, by omega⟩ rfl
        have hstep := hs_strict (show (⟨a.val + d, by omega⟩ : Fin (k + 1)) < b from Fin.lt_def.mpr (by dsimp; omega))
        omega
    have hq : ((j.val - i.val : ℕ) : ℚ) ≤ ((s j - s i : ℕ) : ℚ) :=
      Nat.cast_le.mpr (by have := hind (j.val - i.val) i j (by omega); omega)
    rwa [Nat.cast_sub (le_of_lt hlt), Nat.cast_sub (le_of_lt (hs_strict hlt_fin))] at hq
  have hdiff_pos : ∀ (i j : Fin (k + 1)), j ∈ Finset.Ioi i → (0 : ℚ) < (j.val : ℚ) - (i.val : ℚ) := fun i j hj =>
    sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)))
  have heq_all : ∀ i : Fin (k + 1), ∀ j ∈ Finset.Ioi i,
      (s j : ℚ) - (s i : ℚ) = (j.val : ℚ) - (i.val : ℚ) := fun i j hj => by
    by_contra hne
    have hstrict : (j.val : ℚ) - (i.val : ℚ) < (s j : ℚ) - (s i : ℚ) := lt_of_le_of_ne (hge i j hj) (Ne.symm hne)
    have hinner_lt : ∏ j' ∈ Finset.Ioi i, ((j'.val : ℚ) - (i.val : ℚ)) <
        ∏ j' ∈ Finset.Ioi i, ((s j' : ℚ) - (s i : ℚ)) := by
      rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj]
      have hrp : 0 < ∏ j' ∈ (Finset.Ioi i).erase j, ((j'.val : ℚ) - (i.val : ℚ)) :=
        Finset.prod_pos fun j' hj' => hdiff_pos i j' (Finset.mem_of_mem_erase hj')
      have hrl := finset_prod_le_prod ((Finset.Ioi i).erase j) _ _
        (fun j' hj' => le_of_lt (hdiff_pos i j' (Finset.mem_of_mem_erase hj')))
        (fun j' hj' => hge i j' (Finset.mem_of_mem_erase hj'))
      have hpj : 0 < (s j : ℚ) - (s i : ℚ) := lt_trans (hdiff_pos i j hj) hstrict; nlinarith
    have hout_lt : ∏ i' : Fin (k + 1), ∏ j' ∈ Finset.Ioi i', ((j'.val : ℚ) - (i'.val : ℚ)) <
        ∏ i' : Fin (k + 1), ∏ j' ∈ Finset.Ioi i', ((s j' : ℚ) - (s i' : ℚ)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrp : 0 < ∏ i' ∈ Finset.univ.erase i, ∏ j' ∈ Finset.Ioi i', ((j'.val : ℚ) - (i'.val : ℚ)) :=
        Finset.prod_pos fun i' _ => Finset.prod_pos fun j' hj' => hdiff_pos i' j' hj'
      have hrl := finset_prod_le_prod (Finset.univ.erase i) _ _
        (fun i' _ => Finset.prod_nonneg fun j' hj' => le_of_lt (hdiff_pos i' j' hj'))
        (fun i' _ => finset_prod_le_prod _ _ _ (fun j' hj' => le_of_lt (hdiff_pos i' j' hj'))
          (fun j' hj' => hge i' j' hj'))
      have hpi : 0 < ∏ j' ∈ Finset.Ioi i, ((s j' : ℚ) - (s i : ℚ)) :=
        Finset.prod_pos fun j' hj' => sub_pos.mpr (Nat.cast_lt.mpr (hs_strict (Finset.mem_Ioi.mp hj')))
      nlinarith
    linarith
  have hs_lin : ∀ j : Fin (k + 1), s j = s 0 + j.val := fun j => by
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have h := heq_all 0 j (Finset.mem_Ioi.mpr (Fin.pos_iff_ne_zero.mpr hj0))
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at h
      exact_mod_cast (show (s j : ℚ) = (s 0 : ℚ) + (j.val : ℚ) by linarith)
  have hs_top : s 0 + k < N := by
    have hlt := (f (gFun ⟨k, by omega⟩)).isLt; rwa [hgFun, hs_lin ⟨k, by omega⟩] at hlt
  refine ⟨s 0, hs_top, ?_⟩; ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach, Subtype.exists, Finset.mem_range]
  exact ⟨fun ⟨i, hi⟩ => by
    subst hi; obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((Finset.mem_sort (s := S) (· ≤ ·)).mpr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    let j : Fin (k + 1) := ⟨idx.val, by rw [← hLlen]; exact idx.isLt⟩
    exact ⟨j.val, j.isLt, Fin.ext (by dsimp; rw [← hs_lin j]; simpa [s, j, L] using hidx)⟩,
    fun ⟨r, hr, hr'⟩ => ⟨gFun ⟨r, hr⟩, Fin.ext (by rw [← hr', hgFun, hs_lin ⟨r, hr⟩])⟩⟩
private lemma path_perm_eq_id_or_rev {m : ℕ} (hm : 2 ≤ m) (π : Perm (Fin m))
    (hadj : ∀ a b : Fin m, (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
      ((π a).val + 1 = (π b).val ∨ (π b).val + 1 = (π a).val)) :
    (∀ a : Fin m, π a = a) ∨ (∀ a : Fin m, (π a).val = m - 1 - a.val) := by
  have hdeg1 : ∀ a : Fin m, (π a).val = 0 ∨ (π a).val = m - 1 → a.val = 0 ∨ a.val = m - 1 := fun a ha => by
    by_contra hmid; push Not at hmid
    have h1 := hadj ⟨a.val - 1, by omega⟩ a (Or.inl (by dsimp; omega))
    have h2 := hadj a ⟨a.val + 1, by omega⟩ (Or.inl rfl)
    have hne : (π ⟨a.val - 1, by omega⟩).val ≠ (π ⟨a.val + 1, by omega⟩).val := fun h => by
      have := congrArg Fin.val (π.injective (Fin.ext h)); dsimp at this; omega
    rcases ha with h0 | hm1 <;> omega
  let z0 : Fin m := ⟨0, by omega⟩; let zM : Fin m := ⟨m - 1, by omega⟩
  have h0_end : (π z0).val = 0 ∨ (π z0).val = m - 1 := by
    have hinv0 := hdeg1 (π⁻¹ z0) (by simp [z0]); have hinvM := hdeg1 (π⁻¹ zM) (by simp [zM])
    have hne : (π⁻¹ z0).val ≠ (π⁻¹ zM).val := fun h => by
      have := congrArg Fin.val (π⁻¹.injective (Fin.ext h)); dsimp [z0, zM] at this; omega
    rcases hinv0 with h1 | h1 <;> rcases hinvM with h2 | h2
    · exfalso; omega
    · left; have : π⁻¹ z0 = z0 := Fin.ext h1; rw [← this]; simp [z0]
    · right; have : π⁻¹ zM = z0 := Fin.ext h2; rw [← this]; simp [zM]
    · exfalso; omega
  rcases h0_end with h0 | hm1
  · left; have hind : ∀ r : ℕ, (hr : r < m) → (π ⟨r, hr⟩).val = r := fun r => by
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro hr; cases r with
        | zero => exact h0
        | succ n =>
          have hn := ih n (by omega) (by omega); have had := hadj ⟨n, by omega⟩ ⟨n + 1, hr⟩ (Or.inl rfl)
          rw [hn] at had; rcases had with h | h
          · exact h.symm
          · exfalso; cases n with
            | zero => omega
            | succ p =>
              have hp := ih p (by omega) (by omega)
              have hne : (π ⟨p, by omega⟩).val ≠ (π ⟨p + 1 + 1, hr⟩).val := fun h' => by
                have := congrArg Fin.val (π.injective (Fin.ext h')); dsimp at this; omega
              omega
    exact fun a => Fin.ext (hind a.val a.isLt)
  · right; have hind : ∀ r : ℕ, (hr : r < m) → (π ⟨r, hr⟩).val = m - 1 - r := fun r => by
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro hr; cases r with
        | zero => simpa using hm1
        | succ n =>
          have hn := ih n (by omega) (by omega); have had := hadj ⟨n, by omega⟩ ⟨n + 1, hr⟩ (Or.inl rfl)
          rw [hn] at had; rcases had with h | h
          · exfalso; cases n with
            | zero => have := (π ⟨1, hr⟩).isLt; omega
            | succ p =>
              have hp := ih p (by omega) (by omega)
              have hne : (π ⟨p, by omega⟩).val ≠ (π ⟨p + 1 + 1, hr⟩).val := fun h' => by
                have := congrArg Fin.val (π.injective (Fin.ext h')); dsimp at this; omega
              omega
          · omega
    exact fun a => hind a.val a.isLt
/-- **Repaired `Theorem 16` (`N ≥ k + 3`, `k ≥ 2`):** `Aut_aff(P̃_{k;N}) = {id, φ}` (order 2). -/
theorem thm16_repaired_large_N {k N : ℕ} (hk2 : 2 ≤ k) (hN : k + 3 ≤ N) :
    ∀ κ : PolytopeAffAut (kStarRelaxPolytope k N), κ.1 = idAffineAuto k ∨ κ.1 = complementAuto k := by
  intro κ
  let σ : Perm (Fin N) := relaxAutPerm hk2 (by omega) κ
  have hσ : IsMomentAffPerm k N σ := (relaxAutEquivMomentPerm hk2 (by omega) κ).2
  let Iset : Fin (N - k) → Finset (Fin N) := fun a => (Finset.range (k + 1)).attach.image fun r =>
      ⟨a.val + r.1, by have := a.isLt; have := Finset.mem_range.mp r.2; omega⟩
  have hIset_mem : ∀ (a : Fin (N - k)) (d : Fin N), d ∈ Iset a ↔ a.val ≤ d.val ∧ d.val ≤ a.val + k := fun a d => by
    simp only [Iset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]; constructor
    · rintro ⟨r, hr, rfl⟩; dsimp; omega
    · rintro ⟨h1, h2⟩; exact ⟨d.val - a.val, by omega, Fin.ext (by dsimp; omega)⟩
  have hIset_img : ∀ a : Fin (N - k), ∃ b : Fin (N - k), (Iset a).image σ = Iset b := fun a => by
    have ha := a.isLt
    let t : Fin (k + 1) → Fin N := fun i => ⟨a.val + i.val, by have := i.isLt; omega⟩
    have hdet := momentAffPerm_abs_vandermonde (by omega) hσ t
    have ht_det : |∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (((t j).val : ℚ) - ((t i).val : ℚ))| =
        ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, ((j.val : ℚ) - (i.val : ℚ)) := by
      rw [Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
        (show (((t j).val : ℚ) - ((t i).val : ℚ)) = ((j.val : ℚ) - (i.val : ℚ)) by dsimp [t]; push_cast; ring)]
      exact abs_of_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
        sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)))))
    rw [ht_det] at hdet
    obtain ⟨b, hb_lt, hb_eq⟩ := abs_vandermonde_eq_min_consecutive (by omega) (fun i => σ (t i))
      (fun _ _ h => Fin.ext (by have := congrArg Fin.val (σ.injective h); dsimp [t] at this; omega)) hdet
    refine ⟨⟨b, by omega⟩, ?_⟩
    have hIa : (Iset a).image σ = Finset.univ.image (fun i => σ (t i)) := by
      ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and, hIset_mem]
      exact ⟨fun ⟨x, ⟨h1, h2⟩, hx⟩ => ⟨⟨x.val - a.val, by omega⟩,
               (congrArg σ (Fin.ext (by dsimp [t]; omega))).trans hx⟩,
             fun ⟨i, hi⟩ => ⟨t i, ⟨by dsimp [t]; omega, by have := i.isLt; dsimp [t]; omega⟩, hi⟩⟩
    exact hIa.trans hb_eq
  let πFun : Fin (N - k) → Fin (N - k) := fun a => Classical.choose (hIset_img a)
  have hπFun : ∀ a, (Iset a).image σ = Iset (πFun a) := fun a => Classical.choose_spec (hIset_img a)
  have hIset_inj : Function.Injective Iset := fun a b h => Fin.ext (by
    have ha := a.isLt; have hb := b.isLt
    have h1 := (hIset_mem b ⟨a.val, by omega⟩).mp
      (h ▸ (hIset_mem a ⟨a.val, by omega⟩).mpr ⟨le_refl _, by dsimp; omega⟩)
    have h2 := (hIset_mem a ⟨b.val, by omega⟩).mp
      (h.symm ▸ (hIset_mem b ⟨b.val, by omega⟩).mpr ⟨le_refl _, by dsimp; omega⟩)
    dsimp at h1 h2; omega)
  let π : Perm (Fin (N - k)) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp fun a b h => hIset_inj (by
    have h1 := (hπFun a).trans (h ▸ (hπFun b).symm); ext d
    have := Finset.ext_iff.mp h1 (σ d); simpa [Finset.mem_image] using this))
  have hIset_inter_card : ∀ a b : Fin (N - k), ((Iset a) ∩ (Iset b)).card = k ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val := fun a b => by
    have ha := a.isLt; have hb := b.isLt
    have hcard_eq : ((Iset a) ∩ (Iset b)).card = if max a.val b.val ≤ min a.val b.val + k then
        min a.val b.val + k + 1 - max a.val b.val else 0 := by
      have hset : (Iset a) ∩ (Iset b) = (Finset.Icc (max a.val b.val) (min a.val b.val + k)).attach.image
          (fun x => (⟨x.1, by have := (Finset.mem_Icc.mp x.2).2; omega⟩ : Fin N)) := by
        ext d; simp only [Finset.mem_inter, hIset_mem, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists, Finset.mem_Icc]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨d.val, ⟨by omega, by omega⟩, Fin.ext rfl⟩,
               fun ⟨v, ⟨h1, h2⟩, hv⟩ => by subst hv; dsimp; omega⟩
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Nat.card_Icc]
      by_cases h : max a.val b.val ≤ min a.val b.val + k <;> (simp [h]; try omega)
    rw [hcard_eq]; split_ifs with h <;> omega
  have hπ_adj : ∀ a b : Fin (N - k), (a.val + 1 = b.val ∨ b.val + 1 = a.val) →
      ((π a).val + 1 = (π b).val ∨ (π b).val + 1 = (π a).val) := fun a b hab => by
    rw [← hIset_inter_card]; change ((Iset (πFun a)) ∩ (Iset (πFun b))).card = k
    rw [← hπFun a, ← hπFun b, ← Finset.image_inter _ _ σ.injective, Finset.card_image_of_injective _ σ.injective]
    exact (hIset_inter_card a b).mpr hab
  have hfix_id : ∀ (τ : Perm (Fin N)), IsMomentAffPerm k N τ →
      (∀ a : Fin (N - k), (Iset a).image τ = Iset a) → τ = 1 := fun τ hτ hfix => by
    obtain ⟨μ, hμ⟩ := hτ
    have hW : ∀ (a : Fin (N - k)) (d : Fin N), a.val ≤ d.val → d.val ≤ a.val + k →
        a.val ≤ (τ d).val ∧ (τ d).val ≤ a.val + k := fun a d h1 h2 =>
      (hIset_mem a _).mp (hfix a ▸ Finset.mem_image_of_mem τ ((hIset_mem a d).mpr ⟨h1, h2⟩))
    have hW0 : ∀ j : Fin (k + 2), (τ ⟨j.val, by have := j.isLt; omega⟩).val < k + 2 := fun j => by
      have hj_lt := j.isLt; by_cases hj : j.val ≤ k
      · have := hW ⟨0, by omega⟩ ⟨j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega); dsimp at this; omega
      · have := hW ⟨1, by omega⟩ ⟨j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega); dsimp at this; omega
    let f0 : Fin (k + 2) → Fin (k + 2) := fun j => ⟨(τ ⟨j.val, by have := j.isLt; omega⟩).val, hW0 j⟩
    let τ0 : Perm (Fin (k + 2)) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp fun a b h =>
      Fin.ext (by
        have hτe := congrArg Fin.val (τ.injective (Fin.ext (by have := congrArg Fin.val h; exact this)))
        exact hτe))
    obtain ⟨c0, hc0, hlam0⟩ := (isMomentAffPerm_k_add_two_iff hk2 τ0).mp
      ⟨μ, fun j => hμ ⟨j.val, by have := j.isLt; omega⟩⟩
    have hW1 : ∀ j : Fin (k + 2), 1 ≤ (τ ⟨j.val + 1, by have := j.isLt; omega⟩).val ∧
        (τ ⟨j.val + 1, by have := j.isLt; omega⟩).val < k + 3 := fun j => by
      have hj_lt := j.isLt; by_cases hj : j.val ≤ k
      · have := hW ⟨1, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega); dsimp at this; omega
      · have := hW ⟨2, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega); dsimp at this; omega
    let f1 : Fin (k + 2) → Fin (k + 2) := fun j =>
      ⟨(τ ⟨j.val + 1, by have := j.isLt; omega⟩).val - 1, by have := hW1 j; omega⟩
    let τ1 : Perm (Fin (k + 2)) := Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp fun a b h => Fin.ext (by
      have hval := congrArg Fin.val h; dsimp [f1] at hval; have ha := (hW1 a).1; have hb := (hW1 b).1
      have := congrArg Fin.val (τ.injective (Fin.ext (by omega : (τ ⟨a.val + 1, _⟩).val =
        (τ ⟨b.val + 1, _⟩).val))); dsimp at this; omega))
    have hτ1 : IsMomentAffPerm k (k + 2) τ1 := by
      let sh := shiftMomentEquiv k (1 : ℚ)
      let Msh := LinearMap.toMatrix' sh.linear.toLinearMap
      let MshInv := LinearMap.toMatrix' sh.symm.linear.toLinearMap
      have hMsh : ∀ x, Msh *ᵥ x = sh.linear x := LinearMap.congr_fun (Matrix.toLin'_toMatrix' _)
      have hMshInv : ∀ x, MshInv *ᵥ x = sh.symm.linear x := LinearMap.congr_fun (Matrix.toLin'_toMatrix' _)
      have hmul1 : Msh * MshInv = 1 := Matrix.toLin'.injective (LinearMap.ext fun x => by
        simp [Matrix.toLin'_apply, hMshInv, hMsh, sh])
      have hmul2 : MshInv * Msh = 1 := Matrix.toLin'.injective (LinearMap.ext fun x => by
        simp [Matrix.toLin'_apply, hMsh, hMshInv, sh])
      let shAuto : AffineAuto k := ⟨⟨Msh, MshInv, hmul1, hmul2⟩, sh 0⟩
      have hsh_apply : ∀ x, shAuto.apply x = sh x := fun x => by
        have hlin := sh.map_vadd (0 : Fin k → ℚ) x; simp only [vadd_eq_add, add_zero] at hlin
        simp only [AffineAuto.apply, shAuto, hMsh, hlin]
      refine ⟨compAffineAuto shAuto.symm (compAffineAuto μ shAuto), fun j => ?_⟩
      rw [compAffineAuto_apply, compAffineAuto_apply, hsh_apply, shiftMomentEquiv_momentPt,
        show (j.val : ℚ) + 1 = ((j.val + 1 : ℕ) : ℚ) by push_cast; ring, hμ ⟨j.val + 1, by have := j.isLt; omega⟩]
      apply shAuto.bijective.1; rw [shAuto.apply_symm, hsh_apply, shiftMomentEquiv_momentPt]
      congr 1; dsimp [τ1, f1]; rw [Nat.cast_sub (hW1 j).1, Nat.cast_one]; ring
    obtain ⟨c1, hc1, hlam1⟩ := (isMomentAffPerm_k_add_two_iff hk2 τ1).mp hτ1
    have hfix_mid : ∀ i : Fin (k + 1),
        τ ⟨i.val + 1, by have := i.isLt; omega⟩ = ⟨i.val + 1, by have := i.isLt; omega⟩ := fun i => by
      have hi := i.isLt
      have hsym : ∀ (ρ : Perm (Fin (k + 2))) (c : ℚ) (_ : c = 1 ∨ c = -1)
          (_ : ∀ j, radonWeight k (ρ j) = c * radonWeight k j) (j : Fin (k + 2)),
          (ρ j).val = j.val ∨ (ρ j).val + j.val = k + 1 := fun ρ c hc hl j => by
        have h := congrArg abs (hl j)
        simp only [radonWeight, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast] at h
        rw [show |c| = 1 from by rcases hc with rfl | rfl <;> norm_num, one_mul] at h
        exact (choose_eq_iff_symm (by omega) (by omega)).mp (by exact_mod_cast h)
      have h0' : (τ ⟨i.val + 1, by omega⟩).val = i.val + 1 ∨ (τ ⟨i.val + 1, by omega⟩).val + (i.val + 1) = k + 1 :=
        hsym τ0 c0 hc0 hlam0 ⟨i.val + 1, by omega⟩
      have h1' : (τ ⟨i.val + 1, by omega⟩).val - 1 = i.val ∨ ((τ ⟨i.val + 1, by omega⟩).val - 1) + i.val = k + 1 :=
        hsym τ1 c1 hc1 hlam1 ⟨i.val, by omega⟩
      have hw' : 1 ≤ (τ ⟨i.val + 1, by omega⟩).val := (hW1 ⟨i.val, by omega⟩).1; exact Fin.ext (by dsimp; omega)
    have hμ_id : μ = idAffineAuto k := affineAuto_eq_of_eq_on_affIndep
      (momentPt_affineIndependent (le_refl (k + 1)) (fun i : Fin (k + 1) => ((i.val + 1 : ℕ) : ℚ))
        (fun _ _ h => Fin.ext (by have := Nat.cast_injective h; omega)))
      (fun i => by rw [hμ ⟨i.val + 1, by have := i.isLt; omega⟩, hfix_mid i, idAffineAuto_apply])
    ext d; apply Nat.cast_injective (R := ℚ); apply momentPt_injective (by omega : 1 ≤ k)
    rw [← hμ d, hμ_id, idAffineAuto_apply]; rfl
  have haff := starCol_affineIndependent (by omega : k < N) (le_refl _)
    (fun i : Fin (k + 1) => ⟨i.val, by have := i.isLt; omega⟩)
    (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
  rcases path_perm_eq_id_or_rev (by omega : 2 ≤ N - k) π hπ_adj with hπ_id | hπ_rev
  · left; have hσ1 : σ = 1 := hfix_id σ hσ fun a => by rw [hπFun a]; exact congrArg Iset (hπ_id a)
    refine affineAuto_eq_of_eq_on_affIndep haff fun i => ?_
    rw [relaxAutPerm_apply_starCol hk2 (by omega) κ, idAffineAuto_apply]; change starCol k N (σ _) = _; rw [hσ1]; rfl
  · right
    let revP : Perm (Fin N) := ⟨fun d => ⟨N - 1 - d.val, by have := d.isLt; omega⟩,
      fun d => ⟨N - 1 - d.val, by have := d.isLt; omega⟩,
      fun d => Fin.ext (by have := d.isLt; dsimp; omega), fun d => Fin.ext (by have := d.isLt; dsimp; omega)⟩
    have hcomp_rel := (thm15_complement_symmetry (k := k) (N := N) (by omega) (by omega)).2.1
    let κ' : PolytopeAffAut (kStarRelaxPolytope k N) := ⟨compAffineAuto (complementAuto k) κ.1, Set.ext fun x =>
      ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ by
          rw [compAffineAuto_apply]; exact hcomp_rel.subset ⟨κ.1.apply y, κ.2.subset ⟨y, hy, rfl⟩, rfl⟩,
       fun hx => by
          rcases κ.2.symm.subset (hcomp_rel.subset ⟨x, hx, rfl⟩) with ⟨y, hy, hyx⟩
          exact ⟨y, hy, by rw [compAffineAuto_apply, hyx, complementAuto_involution]⟩⟩⟩
    have hσ' : relaxAutPerm hk2 (by omega) κ' = revP * σ := by
      ext d; apply congrArg Fin.val; apply starCol_injective (k := k) (N := N) (by omega) (by omega)
      rw [← relaxAutPerm_apply_starCol hk2 (by omega) κ' d]
      dsimp only [κ']; rw [compAffineAuto_apply, relaxAutPerm_apply_starCol hk2 (by omega) κ d,
        complementAuto_starCol (by omega)]; rfl
    have hfix' : ∀ a : Fin (N - k), (Iset a).image (revP * σ) = Iset a := fun a => by
      have ha := a.isLt; rw [show (Iset a).image (revP * σ) = ((Iset a).image σ).image revP from by
        ext x; simp [Finset.mem_image], hπFun a]
      ext d; simp only [Finset.mem_image, hIset_mem]
      have hrev := hπ_rev a; change (πFun a).val = N - k - 1 - a.val at hrev
      exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hxd⟩ => by subst hxd; dsimp [revP]; omega,
        fun ⟨hd1, hd2⟩ => ⟨revP d, ⟨by dsimp [revP]; omega, by dsimp [revP]; omega⟩,
          by ext; have := d.isLt; dsimp [revP]; omega⟩⟩
    have hprod1 : revP * σ = 1 := hfix_id (revP * σ) (hσ' ▸ (relaxAutEquivMomentPerm hk2 (by omega) κ').2) hfix'
    have hσ_rev : σ = revP := by
      ext d; have := congrArg (fun p : Perm (Fin N) => revP (p d)) hprod1
      simp only [Perm.mul_apply, Perm.coe_one, id_eq] at this
      rw [show revP (revP (σ d)) = σ d from Fin.ext (by have := (σ d).isLt; dsimp [revP]; omega)] at this
      exact congrArg Fin.val this
    refine affineAuto_eq_of_eq_on_affIndep haff fun i => ?_
    rw [relaxAutPerm_apply_starCol hk2 (by omega) κ, complementAuto_starCol (by omega)]
    change starCol k N (σ _) = _; rw [hσ_rev]; rfl
/-- **The complement involution `φ` is strictly distinct from the identity for every `k ≥ 1`.** -/
theorem complementAuto_ne_idAffineAuto {k : ℕ} (hk : 1 ≤ k) : complementAuto k ≠ idAffineAuto k := fun h => by
  have h0 := congrFun (congrArg (fun μ : AffineAuto k => μ.apply 0) h) ⟨0, hk⟩
  simp [complementAuto, idAffineAuto, AffineAuto.apply] at h0
end RepairedTheorem16
/-! ## Section 3: Affine Helper Lemmas, `(2, 3)` Trapezoid Rigidity, and `k = 2` Edge Helpers -/
section K2TrapezoidAndEdgeHelpers
/-- **Difference of affine-automorphism images equals the linear action on the difference.** -/
lemma affineAuto_sub {k : ℕ} (μ : AffineAuto k) (a b : Fin k → ℚ) : μ.apply a - μ.apply b = μ.lin.val *ᵥ (a - b) := by
  ext i; simp only [AffineAuto.apply, Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]; ring
/-- **Inverse of a polytope-preserving affine automorphism preserves the polytope.** -/
lemma affineAuto_symm_image {k : ℕ} (μ : AffineAuto k) {P : Set (Fin k → ℚ)}
    (hP : μ.apply '' P = P) : μ.symm.apply '' P = P := by
  ext y; constructor
  · rintro ⟨w, hw, rfl⟩; obtain ⟨z, hz, rfl⟩ := hP.symm.subset hw; rwa [μ.symm_apply]
  · intro hy; exact ⟨μ.apply y, hP.subset ⟨y, hy, rfl⟩, μ.symm_apply y⟩
/-- **Convert an `AffineAuto k` into a Mathlib `AffineEquiv` on `ℚ^k`.** -/
noncomputable def affineAutoToEquiv {k : ℕ} (μ : AffineAuto k) :
    (Fin k → ℚ) ≃ᵃ[ℚ] (Fin k → ℚ) :=
  (LinearEquiv.ofLinearMap (Matrix.mulVecLin μ.lin.val) (Matrix.mulVecLin μ.lin.inv)
    (by ext x i; simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
          Matrix.mulVec_mulVec, μ.lin.val_inv, Matrix.one_mulVec])
    (by ext x i; simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
          Matrix.mulVec_mulVec, μ.lin.inv_val, Matrix.one_mulVec])).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℚ μ.trans)
/-- **Evaluation formula for `affineAutoToEquiv`.** -/
lemma affineAutoToEquiv_apply {k : ℕ} (μ : AffineAuto k) (x : Fin k → ℚ) : affineAutoToEquiv μ x = μ.apply x := by
  simp [affineAutoToEquiv, AffineAuto.apply, add_comm]
/-- **Affine automorphisms commute with rational convex hulls.** -/
lemma affineAuto_image_convexHull {k : ℕ} (μ : AffineAuto k) (S : Set (Fin k → ℚ)) :
    μ.apply '' convexHull ℚ S = convexHull ℚ (μ.apply '' S) := by
  have h1 : ∀ T : Set (Fin k → ℚ), μ.apply '' T = (affineAutoToEquiv μ).toAffineMap '' T := fun T => by
    ext y; simp [affineAutoToEquiv_apply]
  rw [h1, h1, AffineMap.image_convexHull]
/-- **Pullback identity for linear functionals under an affine automorphism.** -/
lemma affineAuto_pullback_dot {k : ℕ} (μ : AffineAuto k) (c : Fin k → ℚ) (γ : ℚ) (x : Fin k → ℚ) :
    (μ.lin.valᵀ *ᵥ c) ⬝ᵥ x - (γ - c ⬝ᵥ μ.trans) = c ⬝ᵥ μ.apply x - γ := by
  dsimp only [AffineAuto.apply]; rw [dotProduct_add, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]; ring
/-- **Lift a linear equivalence on `ℚ^k` to an `AffineAuto k`.** -/
lemma linearEquiv_to_affineAuto {k : ℕ} (L : (Fin k → ℚ) ≃ₗ[ℚ] (Fin k → ℚ)) :
    ∃ A : AffineAuto k, ∀ x, A.apply x = L x := by
  let M := LinearMap.toMatrix' L.toLinearMap; let Minv := LinearMap.toMatrix' L.symm.toLinearMap
  have hM : ∀ x, M *ᵥ x = L x := fun x => LinearMap.congr_fun (Matrix.toLin'_toMatrix' L.toLinearMap) x
  have hMinv : ∀ x, Minv *ᵥ x = L.symm x := fun x =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' L.symm.toLinearMap) x
  have h1 : M * Minv = 1 := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x; ext i
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
    change (M *ᵥ (Minv *ᵥ x)) i = x i; rw [hMinv, hM]; simp
  have h2 : Minv * M = 1 := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro x; ext i
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply]
    change (Minv *ᵥ (M *ᵥ x)) i = x i; rw [hM, hMinv]; simp
  exact ⟨⟨⟨M, Minv, h1, h2⟩, 0⟩, fun x => by simp [AffineAuto.apply, hM]⟩
/-- **Trapezoid asymmetry at `(k, N) = (2, 3)`:** `Aut_aff(P_{2;3}) = {id, φ}` (order `2`,
refuting `D_4` dihedral symmetry since the two parallel edges have length ratio `3 : 1`). -/
theorem thm17_k2_N3_trapezoid_aut :
    ∀ κ : PolytopeAffAut (kStarPolytope 2 3), κ.1 = idAffineAuto 2 ∨ κ.1 = complementAuto 2 := fun κ => by
  let v0 := starCol 2 3 ⟨0, by omega⟩; let v2 := starCol 2 3 ⟨2, by omega⟩
  let w0 := starPairPt 2 3 ⟨1, by omega⟩ ⟨0, by omega⟩; let w2 := starPairPt 2 3 ⟨1, by omega⟩ ⟨2, by omega⟩
  have hv0 : v0 = ![0, 0] := funext fun i => by
    fin_cases i <;> simp [v0, starCol, starMat, fallingFact, Finset.prod_range_succ]
  have hv2 : v2 = ![1, 1] := funext fun i => by
    fin_cases i <;> (simp [v2, starCol, starMat, fallingFact, Finset.prod_range_succ]; try norm_num)
  have hw0 : w0 = ![1 / 3, 0] := funext fun i => by
    fin_cases i <;> (simp [w0, starPairPt, starCol, starMat, fallingFact, Finset.prod_range_succ]; try norm_num)
  have hw2 : w2 = ![2 / 3, 1 / 3] := funext fun i => by
    fin_cases i <;> (simp [w2, starPairPt, starCol, starMat, fallingFact, Finset.prod_range_succ]; try norm_num)
  have hext_iff : ∀ x, IsExtremePoint (kStarPolytope 2 3) x ↔ x = v0 ∨ x = v2 ∨ x = w0 ∨ x = w2 := fun x => by
    rw [thm6_kStarPolytope_extremePoint_iff (N := 3) (by omega) ⟨1, by omega⟩ (by omega) (by omega)]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with ⟨d, hd, rfl⟩ | ⟨d, d', ⟨hd, _, _⟩, rfl⟩
      · fin_cases d; exact Or.inl rfl; exact absurd hd (by decide); exact Or.inr (Or.inl rfl)
      · fin_cases d <;> fin_cases d' <;>
          first | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
                | (exfalso; rcases hd with ⟨r, hr⟩; dsimp at hr; omega)
    · rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨⟨0, by omega⟩, ⟨0, rfl⟩, rfl⟩
      · exact Or.inl ⟨⟨2, by omega⟩, ⟨1, rfl⟩, rfl⟩
      · exact Or.inr ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ⟨⟨0, rfl⟩, ⟨0, rfl⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩, rfl⟩
      · exact Or.inr ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨⟨0, rfl⟩, ⟨1, rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩, rfl⟩
  have hmap : ∀ x, (x = v0 ∨ x = v2 ∨ x = w0 ∨ x = w2) →
      κ.1.apply x = v0 ∨ κ.1.apply x = v2 ∨ κ.1.apply x = w0 ∨ κ.1.apply x = w2 := fun x hx =>
    (hext_iff _).mp ((affineAuto_isExtremePoint_iff κ.1 κ.2 x).mpr ((hext_iff x).mpr hx))
  have hrel : κ.1.apply v2 - κ.1.apply v0 = (3 : ℚ) • (κ.1.apply w2 - κ.1.apply w0) := by
    rw [affineAuto_sub, affineAuto_sub, ← Matrix.mulVec_smul]
    congr 1; ext i; fin_cases i <;> (simp [hv0, hv2, hw0, hw2]; try norm_num)
  have h01 : (κ.1.apply v2 - κ.1.apply v0) 0 = 3 * (κ.1.apply w2 - κ.1.apply w0) 0 ∧
      (κ.1.apply v2 - κ.1.apply v0) 1 = 3 * (κ.1.apply w2 - κ.1.apply w0) 1 := ⟨congrFun hrel 0, congrFun hrel 1⟩
  have hne : ∀ a b, a ≠ b → κ.1.apply a ≠ κ.1.apply b := fun _ _ hab h => hab (κ.1.bijective.1 h)
  have h3indep : AffineIndependent ℚ ![v0, v2, w0] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℚ _ (0 : Fin 3), Fintype.linearIndependent_iff]; intro g hg i
    have hsum : ∀ j : Fin 2, ∑ x : {y : Fin 3 // y ≠ 0}, g x * (![v0, v2, w0] x.1 - v0) j = 0 := fun j => by
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        vsub_eq_sub, Matrix.cons_val_zero] using congrFun hg j
    have hs0 := hsum 0; have hs1 := hsum 1
    have huniv : (Finset.univ : Finset {y : Fin 3 // y ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨y, hy⟩; fin_cases y; exact absurd rfl hy; simp; simp
    rw [huniv, Finset.sum_pair (by decide)] at hs0 hs1; simp [hv0, hv2, hw0] at hs0 hs1
    have hg1 : g ⟨1, by decide⟩ = 0 := by linarith
    have hg2 : g ⟨2, by decide⟩ = 0 := by linarith
    rcases i with ⟨y, hy⟩; fin_cases y; exact absurd rfl hy; exact hg1; exact hg2
  have hcases : (κ.1.apply v0 = v0 ∧ κ.1.apply v2 = v2 ∧ κ.1.apply w0 = w0) ∨
      (κ.1.apply v0 = v2 ∧ κ.1.apply v2 = v0 ∧ κ.1.apply w0 = w2) := by
    have hne0 : ∀ a b : Fin 2 → ℚ, a 0 ≠ b 0 → κ.1.apply a ≠ κ.1.apply b :=
      fun _ _ h0 h => h0 (congrFun (κ.1.bijective.1 h) 0)
    have hne02 := hne0 v0 v2 (by rw [hv0, hv2]; norm_num); have hne0w0 := hne0 v0 w0 (by rw [hv0, hw0]; norm_num)
    have hne0w2 := hne0 v0 w2 (by rw [hv0, hw2]; norm_num); have hne2w0 := hne0 v2 w0 (by rw [hv2, hw0]; norm_num)
    have hne2w2 := hne0 v2 w2 (by rw [hv2, hw2]; norm_num); have hnew02 := hne0 w0 w2 (by rw [hw0, hw2]; norm_num)
    rcases hmap v0 (Or.inl rfl) with e1 | e1 | e1 | e1 <;>
      rcases hmap v2 (Or.inr (Or.inl rfl)) with e2 | e2 | e2 | e2 <;>
      rcases hmap w0 (Or.inr (Or.inr (Or.inl rfl))) with e3 | e3 | e3 | e3 <;>
      rcases hmap w2 (Or.inr (Or.inr (Or.inr rfl))) with e4 | e4 | e4 | e4
    all_goals first
      | (exact Or.inl ⟨e1, e2, e3⟩) | (exact Or.inr ⟨e1, e2, e3⟩)
      | (exfalso; exact hne02 (e1.trans e2.symm)) | (exfalso; exact hne0w0 (e1.trans e3.symm))
      | (exfalso; exact hne0w2 (e1.trans e4.symm)) | (exfalso; exact hne2w0 (e2.trans e3.symm))
      | (exfalso; exact hne2w2 (e2.trans e4.symm)) | (exfalso; exact hnew02 (e3.trans e4.symm))
      | (exfalso; rw [e1, e2, e3, e4, hv0, hv2, hw0, hw2] at h01; norm_num at h01)
  rcases hcases with ⟨e0, e2, ew0⟩ | ⟨e0, e2, ew0⟩
  · exact Or.inl (affineAuto_eq_of_eq_on_affIndep h3indep fun i => by
      fin_cases i <;> simp [idAffineAuto_apply, e0, e2, ew0])
  · right; refine affineAuto_eq_of_eq_on_affIndep h3indep fun i => ?_
    have hφv0 : (complementAuto 2).apply v0 = v2 := complementAuto_starCol (by omega) ⟨0, by omega⟩
    have hφv2 : (complementAuto 2).apply v2 = v0 := complementAuto_starCol (by omega) ⟨2, by omega⟩
    have hφw0 : (complementAuto 2).apply w0 = w2 := funext fun r => by
      fin_cases r <;> (simp [complementAuto, complementMat, AffineAuto.apply, hw0, hw2, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]; try norm_num)
    fin_cases i <;> simp [e0, e2, ew0, hφv0, hφv2, hφw0]
/-- **Supporting line of a 2D edge of `M ⊆ ℚ^2`:** nonzero normal `c` with `c ⬝ᵥ x ≤ γ` on `M`
hitting at least two distinct extreme points of `M`. -/
def IsEdgeLine (M : Set (Fin 2 → ℚ)) (c : Fin 2 → ℚ) (γ : ℚ) : Prop := c ≠ 0 ∧ (∀ x ∈ M, c ⬝ᵥ x ≤ γ) ∧
    ∃ u v : Fin 2 → ℚ, u ≠ v ∧ IsExtremePoint M u ∧ IsExtremePoint M v ∧ c ⬝ᵥ u = γ ∧ c ⬝ᵥ v = γ
/-- **Affine-invariant edge-intersection containment property in `ℚ^2`:** every unique
intersection of two edge lines of `M` lies in the closed half-space `{z | c ⬝ᵥ z ≤ γ}`. -/
def ContainsAllEdgeIntersections (M : Set (Fin 2 → ℚ)) (c : Fin 2 → ℚ) (γ : ℚ) : Prop :=
  ∀ c₁ γ₁ c₂ γ₂ z, IsEdgeLine M c₁ γ₁ → IsEdgeLine M c₂ γ₂ →
    c₁ ⬝ᵥ z = γ₁ → c₂ ⬝ᵥ z = γ₂ → (∀ z', c₁ ⬝ᵥ z' = γ₁ → c₂ ⬝ᵥ z' = γ₂ → z' = z) → c ⬝ᵥ z ≤ γ
/-- **Pullback of a 2D edge supporting line under a polytope-preserving automorphism.** -/
lemma isEdgeLine_pullback {M : Set (Fin 2 → ℚ)} (μ : AffineAuto 2) (hM : μ.apply '' M = M)
    {c : Fin 2 → ℚ} {γ : ℚ} (hE : IsEdgeLine M c γ) :
    IsEdgeLine M (μ.lin.valᵀ *ᵥ c) (γ - c ⬝ᵥ μ.trans) := by
  obtain ⟨hc0, hval, u, v, huv, hu, hv, hcu, hcv⟩ := hE
  have hdot := affineAuto_pullback_dot μ c γ; have hM' := affineAuto_symm_image μ hM
  refine ⟨fun h0 => hc0 ?_, fun x hx => ?_, μ.symm.apply u, μ.symm.apply v,
    fun h => huv (μ.symm.bijective.1 h), (affineAuto_isExtremePoint_iff μ.symm hM' u).mpr hu,
    (affineAuto_isExtremePoint_iff μ.symm hM' v).mpr hv, ?_, ?_⟩
  · have h1 : μ.lin.invᵀ *ᵥ (μ.lin.valᵀ *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, μ.lin.val_inv, Matrix.transpose_one, Matrix.one_mulVec]
    rw [← h1, h0, Matrix.mulVec_zero]
  · linarith [hdot x, hval _ (hM.subset ⟨x, hx, rfl⟩)]
  · have := hdot (μ.symm.apply u); rw [μ.apply_symm] at this; linarith
  · have := hdot (μ.symm.apply v); rw [μ.apply_symm] at this; linarith
/-- **Pullback of `ContainsAllEdgeIntersections` under an automorphism.** -/
lemma containsAllEdgeIntersections_pullback {M : Set (Fin 2 → ℚ)} (μ : AffineAuto 2) (hM : μ.apply '' M = M)
    {c : Fin 2 → ℚ} {γ : ℚ} (hC : ContainsAllEdgeIntersections M c γ) :
    ContainsAllEdgeIntersections M (μ.lin.valᵀ *ᵥ c) (γ - c ⬝ᵥ μ.trans) := fun c₁ γ₁ c₂ γ₂ z hE1 hE2 hz1 hz2 huniq => by
  have hM' := affineAuto_symm_image μ hM
  have hd1 := affineAuto_pullback_dot μ.symm c₁ γ₁; have hd2 := affineAuto_pullback_dot μ.symm c₂ γ₂
  have hle := hC _ _ _ _ (μ.apply z) (isEdgeLine_pullback μ.symm hM' hE1) (isEdgeLine_pullback μ.symm hM' hE2)
    (by have := hd1 (μ.apply z); rw [μ.symm_apply] at this; linarith)
    (by have := hd2 (μ.apply z); rw [μ.symm_apply] at this; linarith)
    (fun z' h1 h2 => by rw [← huniq (μ.symm.apply z') (by linarith [hd1 z']) (by linarith [hd2 z']), μ.apply_symm])
  linarith [affineAuto_pullback_dot μ c γ z]
/-- **Explicit expansion of `![a, b] ⬝ᵥ x` in `ℚ^2`.** -/
lemma vec2_dot (a b : ℚ) (x : Fin 2 → ℚ) : ![a, b] ⬝ᵥ x = a * x 0 + b * x 1 := by simp [dotProduct, Fin.sum_univ_two]
/-- **Automorphisms of the `k = 2` odd-`N ≥ 5` moment polytope fixing `p_0` and `p_{N-1}` are the identity.** -/
lemma k2_odd_ge5_fix_id {m N : ℕ} (hm : N = 2 * m + 1) (hm2 : 2 ≤ m) {M : Set (Fin 2 → ℚ)} {ν : AffineAuto 2}
    (hM_hull : M = convexHull ℚ {x : Fin 2 → ℚ | (∃ e : Fin N, Even e.val ∧ x = momentPt 2 (e.val : ℚ)) ∨
      (∃ o e : Fin N, Odd o.val ∧ Even e.val ∧ x = (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • momentPt 2 (o.val : ℚ) +
        (1 / (N : ℚ)) • momentPt 2 (e.val : ℚ))})
    (hM_b : ∀ x ∈ M, 0 ≤ x 0 ∧ x 0 ≤ (2 * m : ℚ) ∧ x 1 ≤ (2 * m : ℚ) * x 0 ∧ x 0 ≤ x 1 ∧
      2 * x 0 - x 1 ≤ ((N - 1 : ℕ) : ℚ) / (N : ℚ))
    (hE_sec0 : IsEdgeLine M ![1, -1] 0)
    (hedge_class : ∀ c γ, IsEdgeLine M c γ → (c 1 > 0 ∧ c 0 = -(2 * m : ℚ) * c 1 ∧ γ = 0) ∨ c 1 < 0)
    (hext_q10 : IsExtremePoint M ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • momentPt 2 (1 : ℚ) +
      (1 / (N : ℚ)) • momentPt 2 (0 : ℚ)))
    (hνM : ν.apply '' M = M) (hν0 : ν.apply (momentPt 2 (0 : ℚ)) = momentPt 2 (0 : ℚ))
    (hνM_pt : ν.apply (momentPt 2 ((2 * m : ℕ) : ℚ)) = momentPt 2 ((2 * m : ℕ) : ℚ)) : ν = idAffineAuto 2 := by
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) := div_pos (Nat.cast_pos.mpr (by omega)) hNpos
  have h1Npos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hNpos
  have hp0 : ∀ t : ℚ, momentPt 2 t 0 = t := fun t => by simp [momentPt]
  have hp1 : ∀ t : ℚ, momentPt 2 t 1 = t ^ 2 := fun t => by simp [momentPt]
  let q10 : Fin 2 → ℚ := (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • momentPt 2 (1 : ℚ) + (1 / (N : ℚ)) • momentPt 2 (0 : ℚ)
  have hq10_0 : q10 0 = ((N - 1 : ℕ) : ℚ) / (N : ℚ) := by simp [q10, hp0]
  have hq10_1 : q10 1 = ((N - 1 : ℕ) : ℚ) / (N : ℚ) := by simp [q10, hp1]
  have hpull_sec := isEdgeLine_pullback ν hνM hE_sec0
  have hγ_zero : 0 - ![1, -1] ⬝ᵥ ν.trans = 0 := by
    rw [vec2_dot]; have := affineAuto_pullback_dot ν ![1, -1] 0 (momentPt 2 (0 : ℚ))
    rw [hν0] at this; simp [dotProduct, Fin.sum_univ_two, hp0, hp1] at this; linarith
  set c' := ν.lin.valᵀ *ᵥ ![1, -1]
  have hc'1 : c' 1 < 0 := (hedge_class _ _ hpull_sec).resolve_left fun ⟨_, h0e, _⟩ => by
    have hM_on := affineAuto_pullback_dot ν ![1, -1] 0 (momentPt 2 ((2 * m : ℕ) : ℚ)); rw [hνM_pt] at hM_on
    have hL : c' ⬝ᵥ momentPt 2 ((2 * m : ℕ) : ℚ) = 0 := by simp [dotProduct, Fin.sum_univ_two, h0e, hp0, hp1]; ring
    have hR : ![1, -1] ⬝ᵥ momentPt 2 ((2 * m : ℕ) : ℚ) = (2 * m : ℚ) - (2 * m : ℚ) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, hp0, hp1]; ring
    have hm2q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    nlinarith [hγ_zero]
  have hc'_le : c' 0 ≤ -c' 1 := by
    have := hpull_sec.2.1 q10 hext_q10.1; rw [hγ_zero] at this
    simp only [dotProduct, Fin.sum_univ_two, hq10_0, hq10_1] at this
    have : (c' 0 + c' 1) * (((N - 1 : ℕ) : ℚ) / (N : ℚ)) ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_left this hN1pos]
  have hc'_eq : c' 0 = -c' 1 := by
    obtain ⟨u, v, huv, hu, hv, hcu, hcv⟩ := hpull_sec.2.2; rw [hγ_zero] at hcu hcv
    simp only [dotProduct, Fin.sum_univ_two] at hcu hcv
    have hstep : ∀ w ∈ M, 0 < w 0 → c' 0 * w 0 + c' 1 * w 1 = 0 → c' 0 = -c' 1 := fun w hw hw0 hcw => by
      have : c' 1 * w 1 ≤ c' 1 * w 0 := mul_le_mul_of_nonpos_left (hM_b w hw).2.2.2.1 (le_of_lt hc'1)
      linarith [nonneg_of_mul_nonneg_left (show 0 ≤ (c' 0 + c' 1) * w 0 by linarith) hw0]
    by_cases hu0 : u 0 = 0
    · refine hstep v hv.1 (lt_of_le_of_ne (hM_b v hv.1).1 fun h => huv ?_) hcv
      have hu1 : u 1 = 0 := (mul_eq_zero.mp (by rw [hu0, mul_zero, zero_add] at hcu; exact hcu)).resolve_left
        (ne_of_lt hc'1)
      have hv1 : v 1 = 0 := (mul_eq_zero.mp (by rw [h.symm, mul_zero, zero_add] at hcv; exact hcv)).resolve_left
        (ne_of_lt hc'1)
      ext i; fin_cases i; exact hu0.trans h; exact hu1.trans hv1.symm
    · exact hstep u hu.1 (lt_of_le_of_ne (hM_b u hu.1).1 (Ne.symm hu0)) hcu
  have hνq_on : ![1, -1] ⬝ᵥ ν.apply q10 = 0 := by
    have hd := affineAuto_pullback_dot ν ![1, -1] 0 q10
    have hL : c' ⬝ᵥ q10 = 0 := by simp [dotProduct, Fin.sum_univ_two, hc'_eq, hq10_0, hq10_1]
    linarith [hγ_zero]
  have hνq_gen := mem_of_isExtremePoint_convexHull (hM_hull ▸ (affineAuto_isExtremePoint_iff ν hνM _).mpr hext_q10)
  have hνq_ne0 : ν.apply q10 ≠ momentPt 2 (0 : ℚ) := fun h => by
    have := congrFun (ν.bijective.1 (h.trans hν0.symm)) 0; rw [hq10_0, hp0] at this; linarith
  have hνq_eq : ν.apply q10 = q10 := by
    rw [vec2_dot] at hνq_on
    have hnsq : ∀ n : ℕ, (n : ℚ) ≤ (n : ℚ) ^ 2 := fun n => by
      have hq : (n : ℚ) ≤ ((n * n : ℕ) : ℚ) := by exact_mod_cast Nat.le_mul_self n
      push_cast at hq; linarith [sq (n : ℚ)]
    rcases hνq_gen with ⟨e, he, heq⟩ | ⟨o, e, ho, he, heq⟩
    · exfalso; rw [heq] at hνq_on; simp only [hp0, hp1] at hνq_on
      rcases mul_eq_zero.mp (show (e.val : ℚ) * ((e.val : ℚ) - 1) = 0 by linarith) with h0 | h1
      · exact hνq_ne0 (heq.trans (by rw [h0]))
      · have : e.val = 1 := Nat.cast_injective (R := ℚ) (by push_cast; linarith); rcases he with ⟨r, hr⟩; omega
    · rw [heq] at hνq_on; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0, hp1] at hνq_on
      have h1 : 0 ≤ (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * ((o.val : ℚ) ^ 2 - (o.val : ℚ)) :=
        mul_nonneg (le_of_lt hN1pos) (by linarith [hnsq o.val])
      have h2 : 0 ≤ (1 / (N : ℚ)) * ((e.val : ℚ) ^ 2 - (e.val : ℚ)) :=
        mul_nonneg (le_of_lt h1Npos) (by linarith [hnsq e.val])
      have ho_eq : (o.val : ℚ) ^ 2 - (o.val : ℚ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hN1pos)
      have he_eq : (e.val : ℚ) ^ 2 - (e.val : ℚ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt h1Npos)
      have ho1 : (o.val : ℚ) = 1 := (mul_eq_zero.mp (show (o.val : ℚ) * ((o.val : ℚ) - 1) = 0 by linarith)).elim
        (fun h0 => by exfalso; have : o.val = 0 := Nat.cast_injective (R := ℚ) (by simpa using h0)
                      rcases ho with ⟨r, hr⟩; omega) (fun h1 => by linarith)
      have he0 : (e.val : ℚ) = 0 := (mul_eq_zero.mp (show (e.val : ℚ) * ((e.val : ℚ) - 1) = 0 by linarith)).elim id
        (fun h1 => by exfalso; have : e.val = 1 := Nat.cast_injective (R := ℚ) (by push_cast; linarith)
                      rcases he with ⟨r, hr⟩; omega)
      rw [heq, ho1, he0]
  have h3indep : AffineIndependent ℚ ![momentPt 2 (0 : ℚ), q10, momentPt 2 ((2 * m : ℕ) : ℚ)] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℚ _ (0 : Fin 3), Fintype.linearIndependent_iff]; intro g hg i
    have hsum : ∀ j : Fin 2, ∑ x : {y : Fin 3 // y ≠ 0},
        g x * (![momentPt 2 (0 : ℚ), q10, momentPt 2 ((2 * m : ℕ) : ℚ)] x.1 - momentPt 2 (0 : ℚ)) j = 0 := fun j => by
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        vsub_eq_sub, Matrix.cons_val_zero] using congrFun hg j
    have hs0 := hsum 0; have hs1 := hsum 1
    have huniv : (Finset.univ : Finset {y : Fin 3 // y ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} :=
      Finset.ext fun ⟨y, hy⟩ => by fin_cases y; exact absurd rfl hy; simp; simp
    rw [huniv, Finset.sum_pair (by decide)] at hs0 hs1
    simp [hq10_0, hq10_1, hp0, hp1] at hs0 hs1
    have hm2q : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp
      (show (2 * (m : ℚ) * (2 * (m : ℚ) - 1)) * g ⟨2, by decide⟩ = 0 by linarith)).resolve_left
      (ne_of_gt (mul_pos (by linarith) (by linarith)))
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      rw [hg2, zero_mul, add_zero] at hs0; exact (mul_eq_zero.mp hs0).resolve_right (ne_of_gt hN1pos)
    rcases i with ⟨y, hy⟩; fin_cases y; exact absurd rfl hy; exact hg1; exact hg2
  exact affineAuto_eq_of_eq_on_affIndep h3indep fun i => by
    fin_cases i; simpa [idAffineAuto_apply] using hν0; simpa [idAffineAuto_apply] using hνq_eq
    simpa [idAffineAuto_apply] using hνM_pt
end K2TrapezoidAndEdgeHelpers
end PNP.Rauh17ComplementSymmetryTheorem
