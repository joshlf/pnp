/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MVV87IsolationLemmaCore
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weighted Edmonds & Skew-Symmetric Tutte Matrices and Parallel Adjugate Edge Recovery (MVV 1987)

Formalizes the algebraic matching and parallel edge-recovery theorems of Ketan Mulmuley,
Umesh V. Vazirani, and Vijay V. Vazirani, *"Matching is as easy as matrix inversion"*,
*Combinatorica* **7**(1):105–113 (1987), `doi:10.1007/bf02579206` (conference version:
*19th ACM STOC '87*, `doi:10.1145/28395.383347`):

1. **Bipartite Perfect Matchings & Weighted Edmonds Matrix (`Section 1`):**
   - Represents bipartite graphs `G : Fin n → Fin n → Bool`, perfect matchings `π : Equiv.Perm (Fin n)`
     (`IsBipPerfectMatching`), and integer weighted Edmonds matrices
     `(edmondsMat G w) i j := if G i j then 2 ^ (w i j) else 0`.
   - Proves the Leibniz matching expansion (`edmondsMat_det_eq_sum_matchings`), bridges bipartite
     matchings to `MVV87IsolationLemmaCore` (`mvv87_bipartite_isolation_count`), and derives the
     exact `2`-adic determinant valuation (`mvv87_bipartite_det_valuation`).

2. **Flagship Theorem 2 — Bipartite Parallel Adjugate Edge-Recovery (`Section 2`):**
   - Expands `(2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i` directly over perfect matchings
     containing edge `(i, j)` (`edmondsMat_pow2_mul_adjugate_eq_sum`).
   - Proves `mvv87_bipartite_edge_recovery_iff`: under a unique minimum-weight perfect matching
     `π*` of weight `W*`, for every edge `(i, j)` with `G i j = true`,
     `π* i = j ↔ hasExactTwoPowDiv W* ((2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i)`
     (and equivalently `w i j ≤ W* ∧ hasExactTwoPowDiv (W* - w i j) ((edmondsMat G w).adjugate j i)`),
     plus the rational-inverse form over `ℚ` (`mvv87_bipartite_rat_inv_edge_recovery_iff`).

3. **General-Graph Perfect Matchings, Orbit Parity, and Odd-Cycle Cancellation (`Section 3`):**
   - Represents undirected simple graphs (`IsSimpleGraph`), symmetric edge weights (`IsSymWeight`),
     fixed-point-free involution perfect matchings (`IsGenPerfectMatching`), and the skew-symmetric
     weighted Tutte matrix `tutteMat G w`.
   - Proves by an explicit odd-cycle reversal involution (`revFirstOddCycle`, `Finset.sum_involution`)
     that all permutations containing an odd cycle cancel identically in `(tutteMat G w).det`
     (`tutteMat_det_eq_sum_evenCycles`), requiring no Pfaffian machinery.

4. **Even-Cycle Decomposition into Two Matchings & Tutte Determinant Valuation (`Section 4`):**
   - Decomposes every even-cycle cover `π` into two perfect matchings `M₁, M₂` with
     `doubleWeight w π = genMatchWeight w M₁ + genMatchWeight w M₂` and `M₁ = M₂ → π = M₁`
     (`evenCycle_decomp_matchings`).
   - Computes the exact term `tutteTerm G w M = 2 ^ (2 * genMatchWeight w M)` for every perfect
     matching `M` (`tutteTerm_of_genMatching`), yielding `mvv87_tutte_det_valuation`:
     when `M*` is the unique minimum-weight perfect matching of weight `W*`,
     `hasExactTwoPowDiv (2 * W*) (tutteMat G w).det` and `(tutteMat G w).det ≠ 0`.

5. **Desnanot–Jacobi Skew-Adjugate Identity & General-Graph Edge Recovery (`Section 5`):**
   - Proves over `ℤ` via block multiplication (`skew_adjugate_sq_eq_det_mul_submatrix`) that every
     even-order nonsingular skew-symmetric matrix `A` satisfies
     `(A.adjugate v u) ^ 2 = A.det * (A.submatrix (restEmb u v) (restEmb u v)).det` for `u ≠ v`.
   - Combines this with `mvv87_tutte_det_valuation` and `hasExactTwoPowDiv_sq_iff` to prove both
     the deleted-vertex minor criterion (`mvv87_tutte_minor_edge_recovery_iff`) and the single-call
     parallel adjugate criterion (`mvv87_tutte_edge_recovery_iff`):
     `M* u = v ↔ hasExactTwoPowDiv (2 * W*) ((2 : ℤ) ^ (w u v) * (tutteMat G w).adjugate v u)`.
-/

namespace PNP.MVV87EdmondsTutteAdjugate

open scoped BigOperators Matrix
open PNP.MVV87IsolationLemma

/-! ## Section 1: Bipartite Perfect Matchings and the Weighted Edmonds Matrix -/

/-- A permutation `π : Equiv.Perm (Fin n)` is a bipartite perfect matching of `G` iff every
pair `(i, π i)` is an edge of `G`. -/
def IsBipPerfectMatching {n : ℕ} (G : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, G i (π i) = true

/-- `IsBipPerfectMatching` is decidable. -/
instance instDecidableIsBipPerfectMatching {n : ℕ} (G : Fin n → Fin n → Bool)
    (π : Equiv.Perm (Fin n)) : Decidable (IsBipPerfectMatching G π) := by
  unfold IsBipPerfectMatching
  infer_instance

/-- The finset of all bipartite perfect matchings of `G : Fin n → Fin n → Bool`. -/
def bipPerfMatchings {n : ℕ} (G : Fin n → Fin n → Bool) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (IsBipPerfectMatching G)

/-- Membership in `bipPerfMatchings G` is equivalent to `IsBipPerfectMatching G`. -/
theorem mem_bipPerfMatchings_iff {n : ℕ} (G : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    π ∈ bipPerfMatchings G ↔ IsBipPerfectMatching G π := by
  simp [bipPerfMatchings]

/-- Total edge weight of a permutation `π` under bipartite edge weights `w : Fin n → Fin n → ℕ`. -/
def bipMatchWeight {n : ℕ} (w : Fin n → Fin n → ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, w i (π i)

/-- Predicate asserting that `πstar` is the unique minimum-weight bipartite perfect matching
of `G` under edge weights `w`. -/
def IsUniqueMinBipMatching {n : ℕ} (G : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℕ) (πstar : Equiv.Perm (Fin n)) : Prop :=
  IsBipPerfectMatching G πstar ∧
    ∀ π : Equiv.Perm (Fin n), IsBipPerfectMatching G π → π ≠ πstar →
      bipMatchWeight w πstar < bipMatchWeight w π

/-- `IsUniqueMinBipMatching` is decidable. -/
instance instDecidableIsUniqueMinBipMatching {n : ℕ} (G : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℕ) (πstar : Equiv.Perm (Fin n)) :
    Decidable (IsUniqueMinBipMatching G w πstar) := by
  unfold IsUniqueMinBipMatching
  infer_instance

/-- Flatten a bipartite edge `(i, j) : Fin n × Fin n` to an index in `Fin (n * n)`. -/
def bipEdgeIdx {n : ℕ} (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    nlinarith⟩

/-- `bipEdgeIdx` is injective. -/
theorem bipEdgeIdx_injective {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h : bipEdgeIdx i₁ j₁ = bipEdgeIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val * n + j₁.val = i₂.val * n + j₂.val := congrArg Fin.val h
  have hj₁ := j₁.isLt
  have hj₂ := j₂.isLt
  have hi : i₁.val = i₂.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.val + 1) * n ≤ i₂.val * n := Nat.mul_le_mul_right n hlt
      nlinarith
    · have : (i₂.val + 1) * n ≤ i₁.val * n := Nat.mul_le_mul_right n hgt
      nlinarith
  have hj : j₁.val = j₂.val := by nlinarith
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Convert a flattened edge-weight vector `wf : Fin (n * n) → ℕ` into an `n × n` matrix of
edge weights. -/
def unflatWeight {n : ℕ} (wf : Fin (n * n) → ℕ) : Fin n → Fin n → ℕ :=
  fun i j => wf (bipEdgeIdx i j)

/-- Map a permutation `π : Equiv.Perm (Fin n)` to its edge subset in `Finset (Fin (n * n))`. -/
def bipMatchToEdgeSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin (n * n)) :=
  Finset.univ.image (fun i : Fin n => bipEdgeIdx i (π i))

/-- `bipMatchToEdgeSet` is injective on permutations. -/
theorem bipMatchToEdgeSet_injective {n : ℕ} :
    Function.Injective (@bipMatchToEdgeSet n) := by
  intro π₁ π₂ hEq
  refine Equiv.ext fun i => ?_
  have hmem : bipEdgeIdx i (π₁ i) ∈ bipMatchToEdgeSet π₂ := by
    rw [← hEq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
  rcases bipEdgeIdx_injective hk with ⟨hki, hkj⟩
  subst hki
  exact hkj.symm

/-- Flattened subset weight equals `bipMatchWeight` on `unflatWeight`. -/
theorem setWeightNat_bipMatchToEdgeSet {n : ℕ} (wf : Fin (n * n) → ℕ)
    (π : Equiv.Perm (Fin n)) :
    setWeightNat wf (bipMatchToEdgeSet π) = bipMatchWeight (unflatWeight wf) π := by
  unfold setWeightNat bipMatchToEdgeSet bipMatchWeight unflatWeight
  rw [Finset.sum_image]
  intro i₁ _ i₂ _ hEq
  exact (bipEdgeIdx_injective hEq).1

/-- The set family of edge subsets of all bipartite perfect matchings of `G`. -/
def bipPerfMatchFamily {n : ℕ} (G : Fin n → Fin n → Bool) : Finset (Finset (Fin (n * n))) :=
  (bipPerfMatchings G).image bipMatchToEdgeSet

/-- `bipPerfMatchFamily G` is non-empty iff `G` has at least one bipartite perfect matching. -/
theorem bipPerfMatchFamily_nonempty_iff {n : ℕ} (G : Fin n → Fin n → Bool) :
    (bipPerfMatchFamily G).Nonempty ↔ (bipPerfMatchings G).Nonempty := by
  constructor
  · rintro ⟨S, hS⟩
    rcases Finset.mem_image.mp hS with ⟨π, hπ, _⟩
    exact ⟨π, hπ⟩
  · rintro ⟨π, hπ⟩
    exact ⟨bipMatchToEdgeSet π, Finset.mem_image_of_mem _ hπ⟩

/-- Isolation of `bipPerfMatchFamily G` under `wf` is equivalent to the existence of a unique
minimum-weight bipartite perfect matching of `G` under `unflatWeight wf`. -/
theorem hasUniqueMin_bipPerfMatchFamily_iff {n : ℕ} (G : Fin n → Fin n → Bool)
    (wf : Fin (n * n) → ℕ) :
    HasUniqueMin (bipPerfMatchFamily G) wf ↔
      ∃ πstar : Equiv.Perm (Fin n), IsUniqueMinBipMatching G (unflatWeight wf) πstar := by
  constructor
  · rintro ⟨Sstar, hmin, huniq⟩
    rcases Finset.mem_image.mp hmin.1 with ⟨πstar, hπstar, rfl⟩
    refine ⟨πstar, (mem_bipPerfMatchings_iff G πstar).mp hπstar, fun π hπ hne => ?_⟩
    have hmem : bipMatchToEdgeSet π ∈ bipPerfMatchFamily G :=
      Finset.mem_image_of_mem _ ((mem_bipPerfMatchings_iff G π).mpr hπ)
    have hS_ne : bipMatchToEdgeSet π ≠ bipMatchToEdgeSet πstar :=
      fun h => hne (bipMatchToEdgeSet_injective h)
    have hlt := lt_weight_of_unique_min hmin huniq hmem hS_ne
    rwa [setWeightNat_bipMatchToEdgeSet, setWeightNat_bipMatchToEdgeSet] at hlt
  · rintro ⟨πstar, hπstar, hstrict⟩
    refine ⟨bipMatchToEdgeSet πstar, ?_, ?_⟩
    · refine ⟨Finset.mem_image_of_mem _ ((mem_bipPerfMatchings_iff G πstar).mpr hπstar), ?_⟩
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨π, hπ, rfl⟩
      rw [setWeightNat_bipMatchToEdgeSet, setWeightNat_bipMatchToEdgeSet]
      by_cases hEq : π = πstar
      · subst hEq; exact le_rfl
      · exact le_of_lt (hstrict π ((mem_bipPerfMatchings_iff G π).mp hπ) hEq)
    · intro T hT
      rcases Finset.mem_image.mp hT.1 with ⟨π, hπ, rfl⟩
      by_cases hEq : π = πstar
      · subst hEq; rfl
      · exfalso
        have hlt := hstrict π ((mem_bipPerfMatchings_iff G π).mp hπ) hEq
        have hle := hT.2 (bipMatchToEdgeSet πstar)
          (Finset.mem_image_of_mem _ ((mem_bipPerfMatchings_iff G πstar).mpr hπstar))
        rw [setWeightNat_bipMatchToEdgeSet, setWeightNat_bipMatchToEdgeSet] at hle
        omega

/-- **MVV Bipartite Isolation Counting Theorem (`mvv87_bipartite_isolation_count`):**
Whenever `G` has a bipartite perfect matching, drawing edge weights uniformly from
`Fin (2 * (n * n))` produces a unique minimum-weight perfect matching on at least half of all
assignments. -/
theorem mvv87_bipartite_isolation_count {n : ℕ} (G : Fin n → Fin n → Bool)
    (hG : (bipPerfMatchings G).Nonempty) :
    (2 * (n * n)) ^ (n * n) ≤
      2 * (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ πstar, IsUniqueMinBipMatching G (unflatWeight (valWeight wf)) πstar)).card := by
  have hF : (bipPerfMatchFamily G).Nonempty := (bipPerfMatchFamily_nonempty_iff G).mpr hG
  have hhalf := mvv87_isolation_half_prob (bipPerfMatchFamily G) hF
  have hEq : isolatedSet (bipPerfMatchFamily G) (2 * (n * n)) =
      Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ πstar, IsUniqueMinBipMatching G (unflatWeight (valWeight wf)) πstar) := by
    ext wf
    simp [isolatedSet, HasUniqueMinFin, hasUniqueMin_bipPerfMatchFamily_iff]
  rwa [hEq] at hhalf

/-- **Weighted Bipartite Edmonds Matrix (`edmondsMat G w`):**
The `n × n` integer matrix with entry `(i, j)` equal to `2 ^ (w i j)` when `G i j = true` and
`0` otherwise. -/
def edmondsMat {n : ℕ} (G : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if G i j then (2 : ℤ) ^ (w i j) else 0

/-- Entry formula for `edmondsMat`. -/
theorem edmondsMat_apply {n : ℕ} (G : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ)
    (i j : Fin n) :
    edmondsMat G w i j = if G i j then (2 : ℤ) ^ (w i j) else 0 := rfl

/-- Product of `edmondsMat` entries along a permutation `π`: equals `2 ^ (bipMatchWeight w π)`
if `π` is a bipartite perfect matching, and `0` otherwise. -/
theorem prod_edmondsMat_perm {n : ℕ} (G : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) :
    (∏ i : Fin n, edmondsMat G w i (π i)) =
      if IsBipPerfectMatching G π then (2 : ℤ) ^ (bipMatchWeight w π) else 0 := by
  by_cases hπ : IsBipPerfectMatching G π
  · simp only [hπ, ↓reduceIte]
    have hcongr : (∏ i : Fin n, edmondsMat G w i (π i)) = ∏ i : Fin n, (2 : ℤ) ^ (w i (π i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [edmondsMat, hπ i]
    rw [hcongr, Finset.prod_pow_eq_pow_sum]
    rfl
  · simp only [hπ, ↓reduceIte]
    have hex : ∃ i : Fin n, G i (π i) = false := by
      by_contra hno
      apply hπ
      intro i
      cases h : G i (π i)
      · exact (hno ⟨i, h⟩).elim
      · rfl
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [edmondsMat, hi₀])

/-- **Leibniz Determinant Expansion of `edmondsMat` (`edmondsMat_det_eq_sum_matchings`):**
`det (edmondsMat G w) = ∑ π ∈ bipPerfMatchings G, (sign π : ℤ) * 2 ^ (bipMatchWeight w π)`. -/
theorem edmondsMat_det_eq_sum_matchings {n : ℕ} (G : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℕ) :
    (edmondsMat G w).det =
      ∑ π ∈ bipPerfMatchings G,
        (Equiv.Perm.sign π : ℤ) * (2 : ℤ) ^ (bipMatchWeight w π) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have h1 :
      (∑ π : Equiv.Perm (Fin n),
        Equiv.Perm.sign π • ∏ i : Fin n, (edmondsMat G w)ᵀ (π i) i) =
      ∑ π : Equiv.Perm (Fin n),
        if IsBipPerfectMatching G π then
          (Equiv.Perm.sign π : ℤ) * (2 : ℤ) ^ (bipMatchWeight w π)
        else 0 := by
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Matrix.transpose_apply, prod_edmondsMat_perm, Units.smul_def, zsmul_eq_mul,
      Int.cast_id]
    split_ifs <;> ring
  rw [h1, ← Finset.sum_filter]
  rfl

/-- If `G` has no bipartite perfect matching, then `det (edmondsMat G w) = 0` for every weight
assignment `w`. -/
theorem edmondsMat_det_eq_zero_of_no_matching {n : ℕ} (G : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℕ) (hno : bipPerfMatchings G = ∅) :
    (edmondsMat G w).det = 0 := by
  rw [edmondsMat_det_eq_sum_matchings, hno, Finset.sum_empty]

/-- **Bipartite Determinant Exact 2-Adic Valuation (`mvv87_bipartite_det_valuation`):**
Whenever `π*` is the unique minimum-weight bipartite perfect matching of `G` under `w` with
weight `W* = bipMatchWeight w π*`, `det (edmondsMat G w)` is divisible by `2 ^ W*`, not divisible
by `2 ^ (W* + 1)`, and nonzero. -/
theorem mvv87_bipartite_det_valuation {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} {πstar : Equiv.Perm (Fin n)}
    (huniq : IsUniqueMinBipMatching G w πstar) :
    hasExactTwoPowDiv (bipMatchWeight w πstar) (edmondsMat G w).det ∧
      (edmondsMat G w).det ≠ 0 := by
  rw [edmondsMat_det_eq_sum_matchings]
  have hsign : (Equiv.Perm.sign πstar : ℤ) = 1 ∨ (Equiv.Perm.sign πstar : ℤ) = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign πstar) with h | h <;> [left; right] <;> simp [h]
  have hval := unique_min_pow2_sum_odd_general (bipPerfMatchings G) (bipMatchWeight w)
    (fun π => (Equiv.Perm.sign π : ℤ))
    ((mem_bipPerfMatchings_iff G πstar).mpr huniq.1)
    hsign
    (fun π hπ hne => huniq.2 π ((mem_bipPerfMatchings_iff G π).mp hπ) hne)
  exact ⟨hval, hasExactTwoPowDiv_ne_zero hval⟩

/-! ## Section 2: Flagship Theorem 2 — Bipartite Parallel Adjugate Edge-Recovery -/

/-- **Adjugate Matching Expansion (`edmondsMat_pow2_mul_adjugate_eq_sum`):**
For every edge `(i, j)` of `G`, multiplying `(edmondsMat G w).adjugate j i` by `2 ^ (w i j)`
yields the exact signed power-of-two sum restricted to bipartite perfect matchings using `(i, j)`. -/
theorem edmondsMat_pow2_mul_adjugate_eq_sum {n : ℕ} (G : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℕ) {i j : Fin n} (hij : G i j = true) :
    (2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i =
      ∑ π ∈ (bipPerfMatchings G).filter (fun π => π i = j),
        (Equiv.Perm.sign π : ℤ) * (2 : ℤ) ^ (bipMatchWeight w π) := by
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  have hterm : ∀ π : Equiv.Perm (Fin n),
      (2 : ℤ) ^ (w i j) *
        (Equiv.Perm.sign π •
          ∏ r : Fin n, ((edmondsMat G w).updateRow i (Pi.single j 1))ᵀ (π r) r) =
      if IsBipPerfectMatching G π ∧ π i = j then
        (Equiv.Perm.sign π : ℤ) * (2 : ℤ) ^ (bipMatchWeight w π)
      else 0 := by
    intro π
    simp only [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul, Int.cast_id]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun r : Fin n => (edmondsMat G w).updateRow i (Pi.single j 1) r (π r)) (Finset.mem_univ i)]
    have hrow_i : (edmondsMat G w).updateRow i (Pi.single j 1) i (π i) =
        if π i = j then 1 else 0 := by
      simp [Matrix.updateRow_self, Pi.single_apply]
    have hrow_ne :
        (∏ r ∈ Finset.univ.erase i, (edmondsMat G w).updateRow i (Pi.single j 1) r (π r)) =
        ∏ r ∈ Finset.univ.erase i, edmondsMat G w r (π r) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ i := (Finset.mem_erase.mp hr).1
      simp [Matrix.updateRow_ne hne]
    rw [hrow_i, hrow_ne]
    by_cases hπij : π i = j
    · simp only [hπij, ↓reduceIte, one_mul]
      have hrecomb : (2 : ℤ) ^ (w i j) * ∏ r ∈ Finset.univ.erase i, edmondsMat G w r (π r) =
          ∏ r : Fin n, edmondsMat G w r (π r) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun r : Fin n => edmondsMat G w r (π r))
          (Finset.mem_univ i)]
        simp [edmondsMat, hπij, hij]
      have hmul : (2 : ℤ) ^ (w i j) *
          ((Equiv.Perm.sign π : ℤ) *
            ∏ r ∈ Finset.univ.erase i, edmondsMat G w r (π r)) =
          (Equiv.Perm.sign π : ℤ) * ∏ r : Fin n, edmondsMat G w r (π r) := by
        rw [← hrecomb]; ring
      rw [hmul, prod_edmondsMat_perm]
      by_cases hpm : IsBipPerfectMatching G π
      · simp [hpm]
      · simp [hpm]
    · simp [hπij]
  have hsum :
      (∑ π : Equiv.Perm (Fin n),
        (2 : ℤ) ^ (w i j) *
          (Equiv.Perm.sign π •
            ∏ r : Fin n, ((edmondsMat G w).updateRow i (Pi.single j 1))ᵀ (π r) r)) =
      ∑ π : Equiv.Perm (Fin n),
        if IsBipPerfectMatching G π ∧ π i = j then
          (Equiv.Perm.sign π : ℤ) * (2 : ℤ) ^ (bipMatchWeight w π)
        else 0 :=
    Finset.sum_congr rfl fun π _ => hterm π
  rw [hsum, ← Finset.sum_filter]
  congr 1
  ext π
  simp [bipPerfMatchings]

/-- **Flagship Theorem 2 — Parallel Bipartite Adjugate Edge-Recovery Criterion
(`mvv87_bipartite_edge_recovery_iff`):**
Under a unique minimum-weight bipartite perfect matching `π*` of weight `W* = bipMatchWeight w π*`,
for every edge `(i, j)` of `G`, `(i, j)` belongs to `π*` if and only if
`(2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i` has exact `2`-adic valuation `W*`
(equivalently, `w i j ≤ W*` and `(edmondsMat G w).adjugate j i` has exact `2`-adic valuation
`W* - w i j`). -/
theorem mvv87_bipartite_edge_recovery_iff {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} {πstar : Equiv.Perm (Fin n)}
    (huniq : IsUniqueMinBipMatching G w πstar) {i j : Fin n} (hij : G i j = true) :
    (πstar i = j ↔
      hasExactTwoPowDiv (bipMatchWeight w πstar)
        ((2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i)) ∧
    (πstar i = j ↔
      w i j ≤ bipMatchWeight w πstar ∧
        hasExactTwoPowDiv (bipMatchWeight w πstar - w i j)
          ((edmondsMat G w).adjugate j i)) := by
  have hpart1 : πstar i = j ↔
      hasExactTwoPowDiv (bipMatchWeight w πstar)
        ((2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i) := by
    rw [edmondsMat_pow2_mul_adjugate_eq_sum G w hij]
    constructor
    · intro hEq
      have hmem : πstar ∈ (bipPerfMatchings G).filter (fun π => π i = j) :=
        Finset.mem_filter.mpr ⟨(mem_bipPerfMatchings_iff G πstar).mpr huniq.1, hEq⟩
      have hsign : (Equiv.Perm.sign πstar : ℤ) = 1 ∨ (Equiv.Perm.sign πstar : ℤ) = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign πstar) with h | h <;> [left; right] <;> simp [h]
      exact unique_min_pow2_sum_odd_general
        ((bipPerfMatchings G).filter (fun π => π i = j)) (bipMatchWeight w)
        (fun π => (Equiv.Perm.sign π : ℤ))
        hmem hsign
        (fun π hπ hne => huniq.2 π ((mem_bipPerfMatchings_iff G π).mp (Finset.mem_filter.mp hπ).1) hne)
    · intro hval
      by_contra hne
      have hdvd : (2 : ℤ) ^ (bipMatchWeight w πstar + 1) ∣
          ∑ π ∈ (bipPerfMatchings G).filter (fun π => π i = j),
            (Equiv.Perm.sign π : ℤ) * (2 : ℤ) ^ (bipMatchWeight w π) := by
        apply pow2_sum_dvd_of_all_ge
        intro π hπ
        rcases Finset.mem_filter.mp hπ with ⟨hpm, hπij⟩
        have hπne : π ≠ πstar := fun h => hne (h ▸ hπij)
        exact huniq.2 π ((mem_bipPerfMatchings_iff G π).mp hpm) hπne
      exact not_hasExactTwoPowDiv_of_dvd_succ hdvd hval
  refine ⟨hpart1, ?_⟩
  constructor
  · intro hEq
    have hle : w i j ≤ bipMatchWeight w πstar := by
      have hterm : w i (πstar i) ≤ ∑ r : Fin n, w r (πstar r) :=
        Finset.single_le_sum (f := fun r => w r (πstar r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simpa [bipMatchWeight, hEq] using hterm
    refine ⟨hle, ?_⟩
    have hv := hpart1.mp hEq
    have hadd : bipMatchWeight w πstar - w i j + w i j = bipMatchWeight w πstar :=
      Nat.sub_add_cancel hle
    rw [← hadd] at hv
    exact hasExactTwoPowDiv_mul_pow2.mp hv
  · rintro ⟨hle, hv⟩
    apply hpart1.mpr
    have hadd : bipMatchWeight w πstar - w i j + w i j = bipMatchWeight w πstar :=
      Nat.sub_add_cancel hle
    rw [← hadd]
    exact hasExactTwoPowDiv_mul_pow2.mpr hv

/-- **Rational Inverse Form of Bipartite Edge-Recovery (`mvv87_bipartite_rat_inv_edge_recovery_iff`):**
Over `ℚ`, let `Bℚ := (edmondsMat G w).map Int.cast`. Under a unique minimum-weight matching `π*`,
`det(Bℚ) ≠ 0`, `det(Bℚ) * (Bℚ⁻¹)_{j, i} = (adjugate B)_{j, i}`, and therefore `2^{w i j} * det(B) *
(Bℚ⁻¹)_{j, i}` equals the integer `(2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i` whose exact
`2`-adic valuation is `W*` iff `π* i = j`. -/
theorem mvv87_bipartite_rat_inv_edge_recovery_iff {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} {πstar : Equiv.Perm (Fin n)}
    (huniq : IsUniqueMinBipMatching G w πstar) {i j : Fin n} (hij : G i j = true) :
    let B := edmondsMat G w
    let Bℚ : Matrix (Fin n) (Fin n) ℚ := B.map (Int.castRingHom ℚ)
    Bℚ.det ≠ 0 ∧
      (Bℚ.det * Bℚ⁻¹ j i = ((B.adjugate j i : ℤ) : ℚ)) ∧
      (πstar i = j ↔ hasExactTwoPowDiv (bipMatchWeight w πstar)
        ((2 : ℤ) ^ (w i j) * B.adjugate j i)) := by
  intro B Bℚ
  have hdet_ne : B.det ≠ 0 := (mvv87_bipartite_det_valuation huniq).2
  have hdet_map : Bℚ.det = (B.det : ℚ) := by
    simpa [Bℚ] using (RingHom.map_det (Int.castRingHom ℚ) B).symm
  have hdetQ_ne : Bℚ.det ≠ 0 := by
    rw [hdet_map]
    exact Int.cast_ne_zero.mpr hdet_ne
  have hadj_map : Bℚ.adjugate = B.adjugate.map (Int.castRingHom ℚ) := by
    simpa [Bℚ] using (RingHom.map_adjugate (Int.castRingHom ℚ) B).symm
  have hinv_entry : Bℚ.det * Bℚ⁻¹ j i = ((B.adjugate j i : ℤ) : ℚ) := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', ← mul_assoc,
      mul_inv_cancel₀ hdetQ_ne, one_mul, hadj_map, Matrix.map_apply]
    rfl
  exact ⟨hdetQ_ne, hinv_entry, (mvv87_bipartite_edge_recovery_iff huniq hij).1⟩

/-! ## Section 3: General-Graph Perfect Matchings, Orbit Parity, and Odd-Cycle Cancellation -/

/-- A Boolean adjacency matrix `G : Fin n → Fin n → Bool` is a simple undirected graph if it is
symmetric and loopless. -/
def IsSimpleGraph {n : ℕ} (G : Fin n → Fin n → Bool) : Prop :=
  (∀ u v : Fin n, G u v = G v u) ∧ (∀ u : Fin n, G u u = false)

/-- An edge weight matrix `w : Fin n → Fin n → ℕ` is symmetric if `w u v = w v u`. -/
def IsSymWeight {n : ℕ} (w : Fin n → Fin n → ℕ) : Prop :=
  ∀ u v : Fin n, w u v = w v u

/-- A general-graph perfect matching of `G` is a fixed-point-free involution `M : Equiv.Perm (Fin n)`
such that every matched pair `(u, M u)` is an edge of `G`. -/
def IsGenPerfectMatching {n : ℕ} (G : Fin n → Fin n → Bool) (M : Equiv.Perm (Fin n)) : Prop :=
  (∀ u : Fin n, M (M u) = u) ∧ (∀ u : Fin n, M u ≠ u) ∧ (∀ u : Fin n, G u (M u) = true)

/-- `IsGenPerfectMatching` is decidable. -/
instance instDecidableIsGenPerfectMatching {n : ℕ} (G : Fin n → Fin n → Bool)
    (M : Equiv.Perm (Fin n)) : Decidable (IsGenPerfectMatching G M) := by
  unfold IsGenPerfectMatching
  infer_instance

/-- The finset of all general-graph perfect matchings of `G`. -/
def genPerfMatchings {n : ℕ} (G : Fin n → Fin n → Bool) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (IsGenPerfectMatching G)

/-- Membership in `genPerfMatchings G` is equivalent to `IsGenPerfectMatching G`. -/
theorem mem_genPerfMatchings_iff {n : ℕ} (G : Fin n → Fin n → Bool) (M : Equiv.Perm (Fin n)) :
    M ∈ genPerfMatchings G ↔ IsGenPerfectMatching G M := by
  simp [genPerfMatchings]

/-- Sum of directed edge weights `∑ u, w u (π u)` for any permutation `π`. -/
def doubleWeight {n : ℕ} (w : Fin n → Fin n → ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ u : Fin n, w u (π u)

/-- Undirected edge weight of a general-graph matching `M`, counting each unordered edge
`{u, M u}` once via its canonical orientation `u < M u`. -/
def genMatchWeight {n : ℕ} (w : Fin n → Fin n → ℕ) (M : Equiv.Perm (Fin n)) : ℕ :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin n => u < M u), w u (M u)

/-- For any symmetric weight function `w` and fixed-point-free involution `M`,
`doubleWeight w M = 2 * genMatchWeight w M`. -/
theorem doubleWeight_eq_two_mul_genMatchWeight {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hw : IsSymWeight w) {M : Equiv.Perm (Fin n)}
    (hM : IsGenPerfectMatching G M) :
    doubleWeight w M = 2 * genMatchWeight w M := by
  let E := Finset.univ.filter (fun u : Fin n => u < M u)
  let F := Finset.univ.filter (fun u : Fin n => M u < u)
  have hdisj : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro u huE huF
    have h1 : u < M u := (Finset.mem_filter.mp huE).2
    have h2 : M u < u := (Finset.mem_filter.mp huF).2
    exact lt_asymm h1 h2
  have hunion : E ∪ F = Finset.univ := by
    ext u
    simp only [E, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (Ne.symm (hM.2.1 u))
  have hsumF : ∑ u ∈ F, w u (M u) = ∑ u ∈ E, w u (M u) := by
    refine Finset.sum_bij (fun u _ => M u) ?_ ?_ ?_ ?_
    · intro u hu
      have hlt : M u < u := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hM.1 u] using hlt⟩
    · intro u₁ _ u₂ _ hEq
      exact M.injective hEq
    · intro v hv
      have hlt : v < M v := (Finset.mem_filter.mp hv).2
      exact ⟨M v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hM.1 v] using hlt⟩, hM.1 v⟩
    · intro u _
      rw [hM.1 u, hw u (M u)]
  unfold doubleWeight genMatchWeight
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj, hsumF, two_mul]

/-- Predicate asserting that `Mstar` is the unique minimum-weight general-graph perfect matching
of `G` under weights `w`. -/
def IsUniqueMinGenMatching {n : ℕ} (G : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℕ) (Mstar : Equiv.Perm (Fin n)) : Prop :=
  IsGenPerfectMatching G Mstar ∧
    ∀ M : Equiv.Perm (Fin n), IsGenPerfectMatching G M → M ≠ Mstar →
      genMatchWeight w Mstar < genMatchWeight w M

/-- `IsUniqueMinGenMatching` is decidable. -/
instance instDecidableIsUniqueMinGenMatching {n : ℕ} (G : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℕ) (Mstar : Equiv.Perm (Fin n)) :
    Decidable (IsUniqueMinGenMatching G w Mstar) := by
  unfold IsUniqueMinGenMatching
  infer_instance

/-- Symmetrized edge-weight matrix derived from a flattened vector `wf : Fin (n * n) → ℕ`:
uses `wf (bipEdgeIdx u v)` when `u < v` and `wf (bipEdgeIdx v u)` otherwise. -/
def symUnflatWeight {n : ℕ} (wf : Fin (n * n) → ℕ) : Fin n → Fin n → ℕ :=
  fun u v => if u < v then wf (bipEdgeIdx u v) else wf (bipEdgeIdx v u)

/-- `symUnflatWeight wf` is always symmetric. -/
theorem symUnflatWeight_isSym {n : ℕ} (wf : Fin (n * n) → ℕ) :
    IsSymWeight (symUnflatWeight wf) := by
  intro u v
  unfold symUnflatWeight
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hnot : ¬ (v < u) := lt_asymm hlt
    simp [hlt, hnot]
  · simp
  · have hnot : ¬ (u < v) := lt_asymm hgt
    simp [hgt, hnot]

/-- Map a general-graph perfect matching `M` to its canonical undirected edge subset in
`Finset (Fin (n * n))`. -/
def genMatchToEdgeSet {n : ℕ} (M : Equiv.Perm (Fin n)) : Finset (Fin (n * n)) :=
  (Finset.univ.filter (fun u : Fin n => u < M u)).image (fun u => bipEdgeIdx u (M u))

/-- `genMatchToEdgeSet` is injective on `IsGenPerfectMatching G`. -/
theorem genMatchToEdgeSet_injOn {n : ℕ} {G : Fin n → Fin n → Bool}
    {M₁ M₂ : Equiv.Perm (Fin n)} (h₁ : IsGenPerfectMatching G M₁)
    (h₂ : IsGenPerfectMatching G M₂)
    (hEq : genMatchToEdgeSet M₁ = genMatchToEdgeSet M₂) : M₁ = M₂ := by
  refine Equiv.ext fun u => ?_
  rcases lt_or_gt_of_ne (Ne.symm (h₁.2.1 u)) with hlt | hgt
  · have hmem : bipEdgeIdx u (M₁ u) ∈ genMatchToEdgeSet M₂ := by
      rw [← hEq]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩)
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
    rcases bipEdgeIdx_injective hv with ⟨hvu, hvM⟩
    subst hvu
    exact hvM.symm
  · have hlt' : M₁ u < M₁ (M₁ u) := by simpa [h₁.1 u] using hgt
    have hmem : bipEdgeIdx (M₁ u) u ∈ genMatchToEdgeSet M₂ := by
      rw [← hEq]
      refine Finset.mem_image.mpr ⟨M₁ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, ?_⟩
      rw [h₁.1 u]
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
    rcases bipEdgeIdx_injective hv with ⟨hv1, hv2⟩
    have hM2 : M₂ (M₁ u) = u := by rw [← hv1, hv2]
    have := congrArg M₂ hM2
    rw [h₂.1] at this
    exact this

/-- Flattened subset weight of `genMatchToEdgeSet M` equals `genMatchWeight (symUnflatWeight wf) M`. -/
theorem setWeightNat_genMatchToEdgeSet {n : ℕ} (wf : Fin (n * n) → ℕ)
    (M : Equiv.Perm (Fin n)) :
    setWeightNat wf (genMatchToEdgeSet M) = genMatchWeight (symUnflatWeight wf) M := by
  unfold setWeightNat genMatchToEdgeSet genMatchWeight
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hlt : u < M u := (Finset.mem_filter.mp hu).2
    simp [symUnflatWeight, hlt]
  · intro u₁ _ u₂ _ hEq
    exact (bipEdgeIdx_injective hEq).1

/-- The set family of canonical edge subsets of all general-graph perfect matchings of `G`. -/
def genPerfMatchFamily {n : ℕ} (G : Fin n → Fin n → Bool) : Finset (Finset (Fin (n * n))) :=
  (genPerfMatchings G).image genMatchToEdgeSet

/-- Isolation of `genPerfMatchFamily G` is equivalent to a unique minimum-weight general-graph
perfect matching of `G` under `symUnflatWeight wf`. -/
theorem hasUniqueMin_genPerfMatchFamily_iff {n : ℕ} (G : Fin n → Fin n → Bool)
    (wf : Fin (n * n) → ℕ) :
    HasUniqueMin (genPerfMatchFamily G) wf ↔
      ∃ Mstar : Equiv.Perm (Fin n), IsUniqueMinGenMatching G (symUnflatWeight wf) Mstar := by
  constructor
  · rintro ⟨Sstar, hmin, huniq⟩
    rcases Finset.mem_image.mp hmin.1 with ⟨Mstar, hMstar, rfl⟩
    have hMstar' := (mem_genPerfMatchings_iff G Mstar).mp hMstar
    refine ⟨Mstar, hMstar', fun M hM hne => ?_⟩
    have hmem : genMatchToEdgeSet M ∈ genPerfMatchFamily G :=
      Finset.mem_image_of_mem _ ((mem_genPerfMatchings_iff G M).mpr hM)
    have hSne : genMatchToEdgeSet M ≠ genMatchToEdgeSet Mstar :=
      fun h => hne (genMatchToEdgeSet_injOn hM hMstar' h)
    have hlt := lt_weight_of_unique_min hmin huniq hmem hSne
    rwa [setWeightNat_genMatchToEdgeSet, setWeightNat_genMatchToEdgeSet] at hlt
  · rintro ⟨Mstar, hMstar, hstrict⟩
    refine ⟨genMatchToEdgeSet Mstar, ?_, ?_⟩
    · refine ⟨Finset.mem_image_of_mem _ ((mem_genPerfMatchings_iff G Mstar).mpr hMstar), ?_⟩
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨M, hM, rfl⟩
      rw [setWeightNat_genMatchToEdgeSet, setWeightNat_genMatchToEdgeSet]
      by_cases hEq : M = Mstar
      · subst hEq; exact le_rfl
      · exact le_of_lt (hstrict M ((mem_genPerfMatchings_iff G M).mp hM) hEq)
    · intro T hT
      rcases Finset.mem_image.mp hT.1 with ⟨M, hM, rfl⟩
      by_cases hEq : M = Mstar
      · subst hEq; rfl
      · exfalso
        have hlt := hstrict M ((mem_genPerfMatchings_iff G M).mp hM) hEq
        have hle := hT.2 (genMatchToEdgeSet Mstar)
          (Finset.mem_image_of_mem _ ((mem_genPerfMatchings_iff G Mstar).mpr hMstar))
        rw [setWeightNat_genMatchToEdgeSet, setWeightNat_genMatchToEdgeSet] at hle
        omega

/-- **MVV General-Graph Isolation Counting Theorem (`mvv87_general_isolation_count`):**
Whenever `G` has a general-graph perfect matching, drawing edge weights uniformly from
`Fin (2 * (n * n))` produces a unique minimum-weight general-graph perfect matching on at least
half of all assignments. -/
theorem mvv87_general_isolation_count {n : ℕ} (G : Fin n → Fin n → Bool)
    (hG : (genPerfMatchings G).Nonempty) :
    (2 * (n * n)) ^ (n * n) ≤
      2 * (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ Mstar, IsUniqueMinGenMatching G (symUnflatWeight (valWeight wf)) Mstar)).card := by
  have hF : (genPerfMatchFamily G).Nonempty := by
    rcases hG with ⟨M, hM⟩
    exact ⟨genMatchToEdgeSet M, Finset.mem_image_of_mem _ hM⟩
  have hhalf := mvv87_isolation_half_prob (genPerfMatchFamily G) hF
  have hEq : isolatedSet (genPerfMatchFamily G) (2 * (n * n)) =
      Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ Mstar, IsUniqueMinGenMatching G (symUnflatWeight (valWeight wf)) Mstar) := by
    ext wf
    simp [isolatedSet, HasUniqueMinFin, hasUniqueMin_genPerfMatchFamily_iff]
  rwa [hEq] at hhalf

/-- **Weighted Skew-Symmetric Tutte Matrix (`tutteMat G w`):**
For a simple undirected graph `G` and symmetric weights `w`, sets
`T u v = +2 ^ (w u v)` if `G u v = true ∧ u < v`, `-(2 ^ (w u v))` if `G u v = true ∧ v < u`,
and `0` otherwise. -/
def tutteMat {n : ℕ} (G : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun u v =>
    if G u v then (if u < v then (2 : ℤ) ^ (w u v) else -((2 : ℤ) ^ (w u v))) else 0

/-- `tutteMat G w` is skew-symmetric whenever `G` is simple and `w` is symmetric. -/
theorem tutteMat_skew {n : ℕ} {G : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℕ}
    (hG : IsSimpleGraph G) (hw : IsSymWeight w) (u v : Fin n) :
    tutteMat G w v u = -(tutteMat G w u v) := by
  unfold tutteMat
  simp only [Matrix.of_apply]
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hnot : ¬ (v < u) := lt_asymm hlt
    rw [hG.1 v u, hw v u]
    by_cases he : G u v = true
    · simp [he, hlt, hnot]
    · simp [he]
  · simp [hG.2 u]
  · have hnot : ¬ (u < v) := lt_asymm hgt
    rw [hG.1 v u, hw v u]
    by_cases he : G u v = true
    · simp [he, hgt, hnot]
    · simp [he]

/-- Matrix-level skew-symmetry `(tutteMat G w)ᵀ = -(tutteMat G w)`. -/
theorem tutteMat_transpose {n : ℕ} {G : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℕ}
    (hG : IsSimpleGraph G) (hw : IsSymWeight w) :
    (tutteMat G w)ᵀ = -(tutteMat G w) := by
  ext u v
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  exact tutteMat_skew hG hw u v

/-- Diagonal entries of `tutteMat G w` vanish for loopless graphs. -/
theorem tutteMat_diag {n : ℕ} {G : Fin n → Fin n → Bool} (hG : IsSimpleGraph G)
    (w : Fin n → Fin n → ℕ) (u : Fin n) :
    tutteMat G w u u = 0 := by
  simp [tutteMat, hG.2 u]

/-- For odd `n`, every skew-symmetric `n × n` Tutte matrix has determinant `0`. -/
theorem tutteMat_det_eq_zero_of_odd {n : ℕ} {G : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℕ}
    (hG : IsSimpleGraph G) (hw : IsSymWeight w) (hodd : Odd n) :
    (tutteMat G w).det = 0 := by
  have h1 : (tutteMat G w).det = (-(tutteMat G w)).det := by
    rw [← tutteMat_transpose hG hw, Matrix.det_transpose]
  rw [Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow] at h1
  omega

/-- The Leibniz determinant term of permutation `π` in `(tutteMat G w).det`. -/
def tutteTerm {n : ℕ} (G : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) : ℤ :=
  (Equiv.Perm.sign π : ℤ) * ∏ u : Fin n, tutteMat G w u (π u)

/-- `(tutteMat G w).det` is the sum of `tutteTerm G w π` over all permutations `π`. -/
theorem tutteMat_det_eq_sum_tutteTerm {n : ℕ} (G : Fin n → Fin n → Bool)
    (w : Fin n → Fin n → ℕ) :
    (tutteMat G w).det = ∑ π : Equiv.Perm (Fin n), tutteTerm G w π := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [tutteTerm, Matrix.transpose_apply, Units.smul_def]

/-- Any permutation with a fixed point has `tutteTerm G w π = 0`. -/
theorem tutteTerm_eq_zero_of_fixedPt {n : ℕ} {G : Fin n → Fin n → Bool} (hG : IsSimpleGraph G)
    (w : Fin n → Fin n → ℕ) {π : Equiv.Perm (Fin n)} {u : Fin n} (hfix : π u = u) :
    tutteTerm G w π = 0 := by
  unfold tutteTerm
  have h0 : (∏ v : Fin n, tutteMat G w v (π v)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ u) (by rw [hfix, tutteMat_diag hG w u])
  rw [h0, mul_zero]

/-- Orbit length `Function.minimalPeriod π u` of vertex `u` under permutation `π`. -/
noncomputable def orbitLen {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) : ℕ :=
  Function.minimalPeriod π u

/-- Every vertex `u : Fin n` is a periodic point of any permutation `π : Equiv.Perm (Fin n)`. -/
theorem mem_periodicPts_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    u ∈ Function.periodicPts π := by
  refine ⟨orderOf π, orderOf_pos π, ?_⟩
  change (π ^ orderOf π) u = u
  rw [pow_orderOf_eq_one]
  rfl

/-- `0 < orbitLen π u` for every permutation `π` and vertex `u`. -/
theorem orbitLen_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) : 0 < orbitLen π u :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_perm π u)

/-- Helper connecting `Equiv.Perm` power and function iteration. -/
theorem perm_pow_apply_eq_iterate {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (u : Fin n) :
    (π ^ k) u = (π^[k]) u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

/-- `(π ^ orbitLen π u) u = u`. -/
theorem perm_pow_orbitLen {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    (π ^ orbitLen π u) u = u := by
  rw [perm_pow_apply_eq_iterate]
  exact Function.iterate_minimalPeriod

/-- `(π ^ k) u = u` iff `orbitLen π u ∣ k`. -/
theorem perm_pow_eq_self_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) (k : ℕ) :
    (π ^ k) u = u ↔ orbitLen π u ∣ k := by
  rw [perm_pow_apply_eq_iterate]
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- `orbitLen π (π u) = orbitLen π u`. -/
theorem orbitLen_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    orbitLen π (π u) = orbitLen π u := by
  have h1 : orbitLen π (π u) ∣ orbitLen π u := by
    rw [← perm_pow_eq_self_iff]
    have hcomm : (π ^ orbitLen π u) (π u) = π ((π ^ orbitLen π u) u) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    rw [hcomm, perm_pow_orbitLen]
  have h2 : orbitLen π u ∣ orbitLen π (π u) := by
    rw [← perm_pow_eq_self_iff]
    have hcomm : π ((π ^ orbitLen π (π u)) u) = (π ^ orbitLen π (π u)) (π u) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
    exact π.injective (by rw [hcomm, perm_pow_orbitLen])
  exact Nat.dvd_antisymm h1 h2

/-- `orbitLen π ((π ^ k) u) = orbitLen π u`. -/
theorem orbitLen_pow {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (u : Fin n) :
    orbitLen π ((π ^ k) u) = orbitLen π u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, orbitLen_apply, ih]

/-- `orbitLen π⁻¹ u = orbitLen π u`. -/
theorem orbitLen_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    orbitLen π⁻¹ u = orbitLen π u := by
  have hiff : ∀ k, (π⁻¹ ^ k) u = u ↔ (π ^ k) u = u := by
    intro k
    constructor
    · intro h
      have h' := congrArg (π ^ k) h
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel] at h'
      exact h'.symm
    · intro h
      have h' := congrArg (π⁻¹ ^ k) h
      rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel] at h'
      exact h'.symm
  have h1 : orbitLen π⁻¹ u ∣ orbitLen π u := by
    rw [← perm_pow_eq_self_iff, hiff, perm_pow_eq_self_iff]
  have h2 : orbitLen π u ∣ orbitLen π⁻¹ u := by
    rw [← perm_pow_eq_self_iff, ← hiff, perm_pow_eq_self_iff]
  exact Nat.dvd_antisymm h1 h2

/-- The orbit finset `{(π ^ k) u | 0 ≤ k < orbitLen π u}` of vertex `u` under `π`. -/
noncomputable def orbitSet {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) : Finset (Fin n) :=
  (Finset.range (orbitLen π u)).image (fun k => (π ^ k) u)

/-- `u` always belongs to its own orbit `orbitSet π u`. -/
theorem self_mem_orbitSet {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) : u ∈ orbitSet π u :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (orbitLen_pos π u), rfl⟩

/-- `orbitSet π u` is non-empty. -/
theorem orbitSet_nonempty {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    (orbitSet π u).Nonempty := ⟨u, self_mem_orbitSet π u⟩

/-- Membership in `orbitSet π u` is equivalent to `∃ k, (π ^ k) u = x`. -/
theorem mem_orbitSet_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (u x : Fin n) :
    x ∈ orbitSet π u ↔ ∃ k : ℕ, (π ^ k) u = x := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨k % orbitLen π u,
      Finset.mem_range.mpr (Nat.mod_lt k (orbitLen_pos π u)), ?_⟩
    have hdiv : k = orbitLen π u * (k / orbitLen π u) + k % orbitLen π u :=
      (Nat.div_add_mod k (orbitLen π u)).symm
    conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply]
    have hper : (π ^ (orbitLen π u * (k / orbitLen π u))) u = u :=
      (perm_pow_eq_self_iff π u _).mpr (dvd_mul_right _ _)
    have hcomm : (π ^ (orbitLen π u * (k / orbitLen π u))) ((π ^ (k % orbitLen π u)) u) =
        (π ^ (k % orbitLen π u)) ((π ^ (orbitLen π u * (k / orbitLen π u))) u) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
    rw [hcomm, hper]

/-- The cardinality of `orbitSet π u` equals `orbitLen π u`. -/
theorem card_orbitSet {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n) :
    (orbitSet π u).card = orbitLen π u := by
  unfold orbitSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hEq
  have haL : a < orbitLen π u := Finset.mem_range.mp (Finset.mem_coe.mp ha)
  have hbL : b < orbitLen π u := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hpow : (π ^ (b - a)) u = u := by
      have h1 : (π ^ a) ((π ^ (b - a)) u) = (π ^ a) u := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hEq.symm
      exact (π ^ a).injective h1
    have hdvd : orbitLen π u ∣ b - a := (perm_pow_eq_self_iff π u _).mp hpow
    have hle : orbitLen π u ≤ b - a := Nat.le_of_dvd (by omega) hdvd
    omega
  · rfl
  · exfalso
    have hpow : (π ^ (a - b)) u = u := by
      have h1 : (π ^ b) ((π ^ (a - b)) u) = (π ^ b) u := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        exact hEq
      exact (π ^ b).injective h1
    have hdvd : orbitLen π u ∣ a - b := (perm_pow_eq_self_iff π u _).mp hpow
    have hle : orbitLen π u ≤ a - b := Nat.le_of_dvd (by omega) hdvd
    omega

/-- `orbitSet π u` is `π`-invariant: `π x ∈ orbitSet π u ↔ x ∈ orbitSet π u`. -/
theorem mem_orbitSet_apply_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (u x : Fin n) :
    π x ∈ orbitSet π u ↔ x ∈ orbitSet π u := by
  rw [mem_orbitSet_iff, mem_orbitSet_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpos : 0 < orbitLen π u := orbitLen_pos π u
    refine ⟨k + (orbitLen π u - 1), ?_⟩
    have h1 : π ((π ^ (k + (orbitLen π u - 1))) u) = (π ^ (k + orbitLen π u)) u := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show k + (orbitLen π u - 1) + 1 =
        k + orbitLen π u by omega]
    apply π.injective
    rw [h1, pow_add, Equiv.Perm.mul_apply, perm_pow_orbitLen, hk]
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩

/-- `orbitSet π u` is `π⁻¹`-invariant. -/
theorem mem_orbitSet_inv_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (u x : Fin n) :
    π⁻¹ x ∈ orbitSet π u ↔ x ∈ orbitSet π u := by
  have h := mem_orbitSet_apply_iff π u (π⁻¹ x)
  simpa using h.symm

/-- Every vertex `x ∈ orbitSet π u` has the same orbit as `u`. -/
theorem orbitSet_eq_of_mem {n : ℕ} (π : Equiv.Perm (Fin n)) {u x : Fin n}
    (hx : x ∈ orbitSet π u) : orbitSet π x = orbitSet π u := by
  rcases (mem_orbitSet_iff π u x).mp hx with ⟨k, rfl⟩
  ext y
  rw [mem_orbitSet_iff, mem_orbitSet_iff]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + k, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  · rintro ⟨j, rfl⟩
    have hpos := orbitLen_pos π u
    -- Choose `r` so that `k + r` is a multiple of `orbitLen π u`.
    let m := (k / orbitLen π u + 1) * orbitLen π u - k
    have hm : m + k = (k / orbitLen π u + 1) * orbitLen π u := by
      have hk_lt : k < (k / orbitLen π u + 1) * orbitLen π u := by
        have := Nat.div_add_mod k (orbitLen π u)
        have := Nat.mod_lt k hpos
        nlinarith
      omega
    refine ⟨j + m, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_assoc, hm, pow_add, Equiv.Perm.mul_apply]
    have hper : (π ^ ((k / orbitLen π u + 1) * orbitLen π u)) u = u :=
      (perm_pow_eq_self_iff π u _).mpr (dvd_mul_left _ _)
    rw [hper]

/-- Applying `π` after `π⁻¹` is the identity. -/
theorem perm_apply_inv_self {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : π (π⁻¹ x) = x := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl

/-- Applying `π⁻¹` after `π` is the identity. -/
theorem perm_inv_apply_self {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) : π⁻¹ (π x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl

/-- Reverse permutation `π` on a `π`-invariant subset `C`, leaving all other elements unchanged. -/
def revOn {n : ℕ} (π : Equiv.Perm (Fin n)) (C : Finset (Fin n))
    (hinv : ∀ x, π x ∈ C ↔ x ∈ C) : Equiv.Perm (Fin n) where
  toFun x := if x ∈ C then π⁻¹ x else π x
  invFun x := if x ∈ C then π x else π⁻¹ x
  left_inv x := by
    have hinv' : ∀ y, π⁻¹ y ∈ C ↔ y ∈ C := fun y => by simpa using (hinv (π⁻¹ y)).symm
    dsimp only
    by_cases hx : x ∈ C
    · have h1 : π⁻¹ x ∈ C := (hinv' x).mpr hx
      simp only [hx, ↓reduceIte, h1, perm_apply_inv_self]
    · have h1 : π x ∉ C := fun h => hx ((hinv x).mp h)
      simp only [hx, ↓reduceIte, h1, perm_inv_apply_self]
  right_inv x := by
    have hinv' : ∀ y, π⁻¹ y ∈ C ↔ y ∈ C := fun y => by simpa using (hinv (π⁻¹ y)).symm
    dsimp only
    by_cases hx : x ∈ C
    · have h1 : π x ∈ C := (hinv x).mpr hx
      simp only [hx, ↓reduceIte, h1, perm_inv_apply_self]
    · have h1 : π⁻¹ x ∉ C := fun h => hx ((hinv' x).mp h)
      simp only [hx, ↓reduceIte, h1, perm_apply_inv_self]

/-- Restrict `π` to a `π`-invariant subset `C` (identity outside `C`). -/
def restrictOn {n : ℕ} (π : Equiv.Perm (Fin n)) (C : Finset (Fin n))
    (hinv : ∀ x, π x ∈ C ↔ x ∈ C) : Equiv.Perm (Fin n) where
  toFun x := if x ∈ C then π x else x
  invFun x := if x ∈ C then π⁻¹ x else x
  left_inv x := by
    dsimp only
    by_cases hx : x ∈ C
    · have h1 : π x ∈ C := (hinv x).mpr hx
      simp only [hx, ↓reduceIte, h1, perm_inv_apply_self]
    · simp only [hx, ↓reduceIte]
  right_inv x := by
    have hinv' : ∀ y, π⁻¹ y ∈ C ↔ y ∈ C := fun y => by simpa using (hinv (π⁻¹ y)).symm
    dsimp only
    by_cases hx : x ∈ C
    · have h1 : π⁻¹ x ∈ C := (hinv' x).mpr hx
      simp only [hx, ↓reduceIte, h1, perm_apply_inv_self]
    · simp only [hx, ↓reduceIte]

/-- Reversing `π` on a `π`-invariant set `C` preserves the permutation sign:
`sign (revOn π C hinv) = sign π`. -/
theorem sign_revOn {n : ℕ} (π : Equiv.Perm (Fin n)) (C : Finset (Fin n))
    (hinv : ∀ x, π x ∈ C ↔ x ∈ C) :
    Equiv.Perm.sign (revOn π C hinv) = Equiv.Perm.sign π := by
  let πC := restrictOn π C hinv
  have hinvCompl : ∀ x, π x ∈ Cᶜ ↔ x ∈ Cᶜ := fun x => by simp [hinv x]
  let πR := restrictOn π Cᶜ hinvCompl
  have hπ : π = πC * πR := by
    refine Equiv.ext fun x => ?_
    rw [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ C
    · have hx' : x ∉ Cᶜ := by simp [hx]
      change π x = if (if x ∈ Cᶜ then π x else x) ∈ C then π (if x ∈ Cᶜ then π x else x)
        else (if x ∈ Cᶜ then π x else x)
      simp only [hx', hx, ↓reduceIte]
    · have hx' : x ∈ Cᶜ := by simp [hx]
      have h1 : π x ∉ C := fun h => hx ((hinv x).mp h)
      change π x = if (if x ∈ Cᶜ then π x else x) ∈ C then π (if x ∈ Cᶜ then π x else x)
        else (if x ∈ Cᶜ then π x else x)
      simp only [hx', h1, ↓reduceIte]
  have hrev : revOn π C hinv = πC⁻¹ * πR := by
    refine Equiv.ext fun x => ?_
    rw [Equiv.Perm.mul_apply]
    by_cases hx : x ∈ C
    · have hx' : x ∉ Cᶜ := by simp [hx]
      change (if x ∈ C then π⁻¹ x else π x) =
        if (if x ∈ Cᶜ then π x else x) ∈ C then π⁻¹ (if x ∈ Cᶜ then π x else x)
        else (if x ∈ Cᶜ then π x else x)
      simp only [hx', hx, ↓reduceIte]
    · have hx' : x ∈ Cᶜ := by simp [hx]
      have h1 : π x ∉ C := fun h => hx ((hinv x).mp h)
      change (if x ∈ C then π⁻¹ x else π x) =
        if (if x ∈ Cᶜ then π x else x) ∈ C then π⁻¹ (if x ∈ Cᶜ then π x else x)
        else (if x ∈ Cᶜ then π x else x)
      simp only [hx, hx', h1, ↓reduceIte]
  rw [hrev, hπ, map_mul, map_mul, Equiv.Perm.sign_inv]

/-- Powers of `revOn π C hinv` agree with `π⁻¹ ^ k` inside `C` and `π ^ k` outside `C`. -/
theorem revOn_pow_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (C : Finset (Fin n))
    (hinv : ∀ x, π x ∈ C ↔ x ∈ C) (k : ℕ) (x : Fin n) :
    ((revOn π C hinv) ^ k) x = if x ∈ C then (π⁻¹ ^ k) x else (π ^ k) x := by
  have hinv' : ∀ y, π⁻¹ y ∈ C ↔ y ∈ C := fun y => by simpa using (hinv (π⁻¹ y)).symm
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    by_cases hx : x ∈ C
    · have hmem : (π⁻¹ ^ k) x ∈ C := by
        clear ih
        induction k with
        | zero => simpa using hx
        | succ m ihm =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact (hinv' _).mpr ihm
      simp only [hx, ↓reduceIte]
      change (if (π⁻¹ ^ k) x ∈ C then π⁻¹ ((π⁻¹ ^ k) x) else π ((π⁻¹ ^ k) x)) = (π⁻¹ ^ (k + 1)) x
      simp only [hmem, ↓reduceIte, pow_succ', Equiv.Perm.mul_apply]
    · have hnot : (π ^ k) x ∉ C := by
        clear ih
        induction k with
        | zero => simpa using hx
        | succ m ihm =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact fun h => ihm ((hinv _).mp h)
      simp only [hx, ↓reduceIte]
      change (if (π ^ k) x ∈ C then π⁻¹ ((π ^ k) x) else π ((π ^ k) x)) = (π ^ (k + 1)) x
      simp only [hnot, ↓reduceIte, pow_succ', Equiv.Perm.mul_apply]

/-- `revOn π C hinv` has the exact same orbit length at every vertex `x : Fin n`. -/
theorem orbitLen_revOn {n : ℕ} (π : Equiv.Perm (Fin n)) (C : Finset (Fin n))
    (hinv : ∀ x, π x ∈ C ↔ x ∈ C) (x : Fin n) :
    orbitLen (revOn π C hinv) x = orbitLen π x := by
  by_cases hx : x ∈ C
  · have hiff : ∀ k, ((revOn π C hinv) ^ k) x = x ↔ (π⁻¹ ^ k) x = x := fun k => by
      rw [revOn_pow_apply]; simp only [hx, ↓reduceIte]
    have h1 : orbitLen (revOn π C hinv) x ∣ orbitLen π⁻¹ x := by
      rw [← perm_pow_eq_self_iff, hiff, perm_pow_eq_self_iff]
    have h2 : orbitLen π⁻¹ x ∣ orbitLen (revOn π C hinv) x := by
      rw [← perm_pow_eq_self_iff, ← hiff, perm_pow_eq_self_iff]
    rw [Nat.dvd_antisymm h1 h2, orbitLen_inv]
  · have hiff : ∀ k, ((revOn π C hinv) ^ k) x = x ↔ (π ^ k) x = x := fun k => by
      rw [revOn_pow_apply]; simp only [hx, ↓reduceIte]
    have h1 : orbitLen (revOn π C hinv) x ∣ orbitLen π x := by
      rw [← perm_pow_eq_self_iff, hiff, perm_pow_eq_self_iff]
    have h2 : orbitLen π x ∣ orbitLen (revOn π C hinv) x := by
      rw [← perm_pow_eq_self_iff, ← hiff, perm_pow_eq_self_iff]
    exact Nat.dvd_antisymm h1 h2

/-- Reversing `π` on a `π`-invariant set `C` preserves the orbit set of any `u ∈ C`. -/
theorem orbitSet_revOn_of_mem {n : ℕ} (π : Equiv.Perm (Fin n)) (C : Finset (Fin n))
    (hinv : ∀ x, π x ∈ C ↔ x ∈ C) {u : Fin n} (hu : u ∈ C) :
    orbitSet (revOn π C hinv) u = orbitSet π u := by
  ext x
  rw [mem_orbitSet_iff, mem_orbitSet_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [revOn_pow_apply]; simp only [hu, ↓reduceIte]
    have hpos := orbitLen_pos π u
    let m := (k / orbitLen π u + 1) * orbitLen π u - k
    have hm : m + k = (k / orbitLen π u + 1) * orbitLen π u := by
      have hk_lt : k < (k / orbitLen π u + 1) * orbitLen π u := by
        have := Nat.div_add_mod k (orbitLen π u)
        have := Nat.mod_lt k hpos
        nlinarith
      omega
    refine ⟨m, ?_⟩
    have h1 : (π ^ k) ((π ^ m) u) = u := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm k m, hm]
      exact (perm_pow_eq_self_iff π u _).mpr (dvd_mul_left _ _)
    have h2 := congrArg (π⁻¹ ^ k) h1
    rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel] at h2
    exact h2
  · rintro ⟨k, rfl⟩
    have hpos := orbitLen_pos π u
    let m := (k / orbitLen π u + 1) * orbitLen π u - k
    have hm : m + k = (k / orbitLen π u + 1) * orbitLen π u := by
      have hk_lt : k < (k / orbitLen π u + 1) * orbitLen π u := by
        have := Nat.div_add_mod k (orbitLen π u)
        have := Nat.mod_lt k hpos
        nlinarith
      omega
    refine ⟨m, ?_⟩
    rw [revOn_pow_apply]; simp only [hu, ↓reduceIte]
    have h1 : (π ^ m) ((π ^ k) u) = u := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, hm]
      exact (perm_pow_eq_self_iff π u _).mpr (dvd_mul_left _ _)
    have h2 := congrArg (π⁻¹ ^ m) h1
    rw [← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel] at h2
    exact h2.symm

/-- Reversing `π` on an odd-cardinality `π`-invariant subset `C` negates `tutteTerm G w π`. -/
theorem tutteTerm_revOn_odd {n : ℕ} {G : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℕ}
    (hG : IsSimpleGraph G) (hw : IsSymWeight w) (π : Equiv.Perm (Fin n))
    (C : Finset (Fin n)) (hinv : ∀ x, π x ∈ C ↔ x ∈ C) (hodd : Odd C.card) :
    tutteTerm G w (revOn π C hinv) = -(tutteTerm G w π) := by
  unfold tutteTerm
  rw [sign_revOn]
  have hsplit : ∀ f : Fin n → ℤ,
      (∏ u : Fin n, f u) = (∏ u ∈ C, f u) * (∏ u ∈ Cᶜ, f u) := fun f => by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit (fun u => tutteMat G w u (revOn π C hinv u)),
      hsplit (fun u => tutteMat G w u (π u))]
  have hcompl :
      (∏ u ∈ Cᶜ, tutteMat G w u (revOn π C hinv u)) = ∏ u ∈ Cᶜ, tutteMat G w u (π u) := by
    refine Finset.prod_congr rfl fun u hu => ?_
    have hnot : u ∉ C := Finset.mem_compl.mp hu
    simp [revOn, hnot]
  have hC :
      (∏ u ∈ C, tutteMat G w u (revOn π C hinv u)) = -(∏ u ∈ C, tutteMat G w u (π u)) := by
    have hstep1 :
        (∏ u ∈ C, tutteMat G w u (revOn π C hinv u)) = ∏ u ∈ C, tutteMat G w u (π⁻¹ u) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      simp [revOn, hu]
    rw [hstep1]
    have hbij :
        (∏ u ∈ C, tutteMat G w u (π⁻¹ u)) = ∏ v ∈ C, tutteMat G w (π v) v := by
      refine Finset.prod_bij (fun u _ => π⁻¹ u) ?_ ?_ ?_ ?_
      · intro u hu; exact (by simpa using (hinv (π⁻¹ u)).symm : π⁻¹ u ∈ C ↔ u ∈ C).mpr hu
      · intro u₁ _ u₂ _ hEq; exact π⁻¹.injective hEq
      · intro v hv; exact ⟨π v, (hinv v).mpr hv, by simp⟩
      · intro u _; simp
    rw [hbij]
    have hskew :
        (∏ v ∈ C, tutteMat G w (π v) v) = ∏ v ∈ C, (-(tutteMat G w v (π v))) :=
      Finset.prod_congr rfl fun v _ => tutteMat_skew hG hw v (π v)
    rw [hskew, Finset.prod_neg, hodd.neg_one_pow, neg_one_mul]
  rw [hcompl, hC]
  ring

/-- Predicate asserting that permutation `π` has only even-length cycles (no fixed points and
no odd cycles). -/
def AllCyclesEven {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ u : Fin n, Even (orbitLen π u)

/-- The finset of permutations of `Fin n` whose cycles all have even length and use edges of `G`. -/
noncomputable def evenCycleCovers {n : ℕ} (G : Fin n → Fin n → Bool) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
    AllCyclesEven π ∧ ∀ u : Fin n, G u (π u) = true)

/-- Membership characterization of `evenCycleCovers G`. -/
theorem mem_evenCycleCovers_iff {n : ℕ} (G : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    π ∈ evenCycleCovers G ↔ AllCyclesEven π ∧ ∀ u : Fin n, G u (π u) = true := by
  classical
  simp [evenCycleCovers]

/-- **Odd-Cycle Cancellation Theorem (`tutteMat_det_eq_sum_evenCycles`):**
In `(tutteMat G w).det`, every permutation containing an odd cycle cancels identically (fixed
points vanish directly; odd cycles of length `≥ 3` cancel in pairs by reversing the
lexicographically first odd cycle). Thus `(tutteMat G w).det` equals the sum of `tutteTerm G w π`
restricted to permutations whose cycles are all even and lie in `G`. -/
theorem tutteMat_det_eq_sum_evenCycles {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hG : IsSimpleGraph G) (hw : IsSymWeight w) :
    (tutteMat G w).det =
      ∑ π ∈ evenCycleCovers G, tutteTerm G w π := by
  classical
  rw [tutteMat_det_eq_sum_tutteTerm]
  let S_even := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => AllCyclesEven π)
  let S_odd := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ¬ AllCyclesEven π)
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro π h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S_even ∪ S_odd = Finset.univ := by
    ext π; simp [S_even, S_odd, em]
  rw [← hunion, Finset.sum_union hdisj]
  -- Show the sum over `S_odd` vanishes via `Finset.sum_involution`.
  have hodd_zero : ∑ π ∈ S_odd, tutteTerm G w π = 0 := by
    have hexOdd : ∀ π ∈ S_odd, (Finset.univ.filter (fun u : Fin n => Odd (orbitLen π u))).Nonempty := by
      intro π hπ
      have hnot : ¬ AllCyclesEven π := (Finset.mem_filter.mp hπ).2
      unfold AllCyclesEven at hnot
      push Not at hnot
      rcases hnot with ⟨u, hu⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Nat.not_even_iff_odd.mp hu⟩⟩
    let firstOdd : (π : Equiv.Perm (Fin n)) → π ∈ S_odd → Fin n :=
      fun π hπ => (Finset.univ.filter (fun u : Fin n => Odd (orbitLen π u))).min' (hexOdd π hπ)
    let g : (π : Equiv.Perm (Fin n)) → π ∈ S_odd → Equiv.Perm (Fin n) :=
      fun π hπ => revOn π (orbitSet π (firstOdd π hπ)) (mem_orbitSet_apply_iff π _)
    have hg_orbitLen : ∀ π (hπ : π ∈ S_odd) x, orbitLen (g π hπ) x = orbitLen π x :=
      fun π hπ x => orbitLen_revOn π _ _ x
    have hg_mem : ∀ π (hπ : π ∈ S_odd), g π hπ ∈ S_odd := by
      intro π hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hall => ?_⟩
      apply (Finset.mem_filter.mp hπ).2
      intro u
      rw [← hg_orbitLen π hπ u]
      exact hall u
    have hg_firstOdd : ∀ π (hπ : π ∈ S_odd), firstOdd (g π hπ) (hg_mem π hπ) = firstOdd π hπ := by
      intro π hπ
      simp only [firstOdd]
      congr 1
      ext u
      simp [hg_orbitLen π hπ u]
    have hg_orbit : ∀ π (hπ : π ∈ S_odd),
        orbitSet (g π hπ) (firstOdd (g π hπ) (hg_mem π hπ)) = orbitSet π (firstOdd π hπ) := by
      intro π hπ
      rw [hg_firstOdd π hπ]
      exact orbitSet_revOn_of_mem π (orbitSet π (firstOdd π hπ)) (mem_orbitSet_apply_iff π _)
        (self_mem_orbitSet π _)
    refine Finset.sum_involution g ?_ ?_ hg_mem ?_
    · intro π hπ
      have hodd_u : Odd (orbitLen π (firstOdd π hπ)) := by
        have hmem := Finset.min'_mem _ (hexOdd π hπ)
        exact (Finset.mem_filter.mp hmem).2
      have hodd_C : Odd (orbitSet π (firstOdd π hπ)).card := by
        rw [card_orbitSet]; exact hodd_u
      rw [tutteTerm_revOn_odd hG hw π _ _ hodd_C, add_neg_cancel]
    · intro π hπ hne_zero heq
      let u₀ := firstOdd π hπ
      have hmem_u₀ : u₀ ∈ orbitSet π u₀ := self_mem_orbitSet π u₀
      have hact := congrArg (fun σ : Equiv.Perm (Fin n) => σ u₀) heq
      have hact' : π⁻¹ u₀ = π u₀ := by
        change (if u₀ ∈ orbitSet π u₀ then π⁻¹ u₀ else π u₀) = π u₀ at hact
        simpa [hmem_u₀] using hact
      have hsq : (π ^ 2) u₀ = u₀ := by
        rw [pow_two, Equiv.Perm.mul_apply, ← hact', perm_apply_inv_self]
      have hdvd2 : orbitLen π u₀ ∣ 2 := (perm_pow_eq_self_iff π u₀ 2).mp hsq
      have hodd_u : Odd (orbitLen π u₀) :=
        (Finset.mem_filter.mp (Finset.min'_mem _ (hexOdd π hπ))).2
      have hlen1 : orbitLen π u₀ = 1 := by
        have hle : orbitLen π u₀ ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
        have hpos : 0 < orbitLen π u₀ := orbitLen_pos π u₀
        rcases hodd_u with ⟨k, hk⟩
        omega
      have hfix : π u₀ = u₀ := by
        have := perm_pow_orbitLen π u₀
        rw [hlen1, pow_one] at this
        exact this
      exact hne_zero (tutteTerm_eq_zero_of_fixedPt hG w hfix)
    · intro π hπ
      refine Equiv.ext fun x => ?_
      have hC := hg_orbit π hπ
      by_cases hx : x ∈ orbitSet π (firstOdd π hπ)
      · have hx' : x ∈ orbitSet (g π hπ) (firstOdd (g π hπ) (hg_mem π hπ)) := by
          rwa [hC]
        change (if x ∈ orbitSet (g π hπ) (firstOdd (g π hπ) (hg_mem π hπ))
          then (g π hπ)⁻¹ x else (g π hπ) x) = π x
        simp only [hx', ↓reduceIte]
        change (if x ∈ orbitSet π (firstOdd π hπ) then π x else π⁻¹ x) = π x
        simp only [hx, ↓reduceIte]
      · have hx' : x ∉ orbitSet (g π hπ) (firstOdd (g π hπ) (hg_mem π hπ)) := by
          rwa [hC]
        change (if x ∈ orbitSet (g π hπ) (firstOdd (g π hπ) (hg_mem π hπ))
          then (g π hπ)⁻¹ x else (g π hπ) x) = π x
        simp only [hx', ↓reduceIte]
        change (if x ∈ orbitSet π (firstOdd π hπ) then π⁻¹ x else π x) = π x
        simp only [hx, ↓reduceIte]
  rw [hodd_zero, add_zero]
  -- Drop permutations that use a non-edge (their `tutteTerm` is `0`).
  rw [← Finset.sum_subset]
  · intro π hπ
    rcases (mem_evenCycleCovers_iff G π).mp hπ with ⟨hall, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ π, hall⟩
  · intro π hπ hnot
    have hall : AllCyclesEven π := (Finset.mem_filter.mp hπ).2
    have hbad : ¬ (∀ u : Fin n, G u (π u) = true) := fun hgood =>
      hnot ((mem_evenCycleCovers_iff G π).mpr ⟨hall, hgood⟩)
    push Not at hbad
    rcases hbad with ⟨u₀, hu₀⟩
    have hfalse : G u₀ (π u₀) = false := Bool.eq_false_iff.mpr hu₀
    unfold tutteTerm
    have h0 : (∏ u : Fin n, tutteMat G w u (π u)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [tutteMat, hfalse])
    rw [h0, mul_zero]

/-! ## Section 4: Even-Cycle Decomposition into Two Matchings & Tutte Determinant Valuation -/

/-- For an even-cycle permutation `π`, decompose `π` into two general-graph perfect matchings
`M₁, M₂` of `G` such that `doubleWeight w π = genMatchWeight w M₁ + genMatchWeight w M₂`
and `M₁ = M₂ → π = M₁`. -/
theorem evenCycle_decomp_matchings {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hG : IsSimpleGraph G) (hw : IsSymWeight w)
    {π : Equiv.Perm (Fin n)} (heven : AllCyclesEven π)
    (hedge : ∀ u : Fin n, G u (π u) = true) :
    ∃ M₁ M₂ : Equiv.Perm (Fin n),
      IsGenPerfectMatching G M₁ ∧
      IsGenPerfectMatching G M₂ ∧
      doubleWeight w π = genMatchWeight w M₁ + genMatchWeight w M₂ ∧
      (M₁ = M₂ → π = M₁) := by
  -- Every vertex belongs to an orbit with a canonical minimum anchor `a = (orbitSet π u).min'`.
  let anchor : Fin n → Fin n := fun u => (orbitSet π u).min' (orbitSet_nonempty π u)
  have hanchor_mem : ∀ u, anchor u ∈ orbitSet π u := fun u => Finset.min'_mem _ _
  have hanchor_apply : ∀ u, anchor (π u) = anchor u := by
    intro u
    have hmem : π u ∈ orbitSet π u := (mem_orbitSet_apply_iff π u u).mpr (self_mem_orbitSet π u)
    simp only [anchor, orbitSet_eq_of_mem π hmem]
  have hu_in_anchor : ∀ u, u ∈ orbitSet π (anchor u) := by
    intro u
    rw [orbitSet_eq_of_mem π (hanchor_mem u)]
    exact self_mem_orbitSet π u
  have hexIdx : ∀ u, ∃ k < orbitLen π (anchor u), (π ^ k) (anchor u) = u := by
    intro u
    rcases Finset.mem_image.mp (hu_in_anchor u) with ⟨k, hk, hEq⟩
    exact ⟨k, Finset.mem_range.mp hk, hEq⟩
  let idx : Fin n → ℕ := fun u => Classical.choose (hexIdx u)
  have hidx_lt : ∀ u, idx u < orbitLen π (anchor u) := fun u => (Classical.choose_spec (hexIdx u)).1
  have hidx_eq : ∀ u, (π ^ idx u) (anchor u) = u := fun u => (Classical.choose_spec (hexIdx u)).2
  have hidx_unique : ∀ u k, k < orbitLen π (anchor u) → (π ^ k) (anchor u) = u → k = idx u := by
    intro u k hk hEq
    have hEq' : (π ^ k) (anchor u) = (π ^ idx u) (anchor u) := hEq.trans (hidx_eq u).symm
    rcases lt_trichotomy k (idx u) with hlt | rfl | hgt
    · exfalso
      have hpow : (π ^ (idx u - k)) (anchor u) = anchor u := by
        have h1 : (π ^ k) ((π ^ (idx u - k)) (anchor u)) = (π ^ k) (anchor u) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
          exact hEq'.symm
        exact (π ^ k).injective h1
      have hdvd := (perm_pow_eq_self_iff π (anchor u) _).mp hpow
      have hle := Nat.le_of_dvd (by omega) hdvd
      have := hidx_lt u
      omega
    · rfl
    · exfalso
      have hpow : (π ^ (k - idx u)) (anchor u) = anchor u := by
        have h1 : (π ^ idx u) ((π ^ (k - idx u)) (anchor u)) = (π ^ idx u) (anchor u) := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
          exact hEq'
        exact (π ^ idx u).injective h1
      have hdvd := (perm_pow_eq_self_iff π (anchor u) _).mp hpow
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  -- Advancing by `π` advances `idx` by `1 mod orbitLen`, which flips parity since `orbitLen` is even.
  let phase : Fin n → Bool := fun u => decide (idx u % 2 = 0)
  have hphase_step : ∀ u, phase (π u) = !(phase u) := by
    intro u
    let L := orbitLen π (anchor u)
    have hLpos : 0 < L := orbitLen_pos π (anchor u)
    have hLeven : Even L := heven (anchor u)
    have hstep_eq : (π ^ ((idx u + 1) % L)) (anchor (π u)) = π u := by
      rw [hanchor_apply u]
      have hdiv : idx u + 1 = L * ((idx u + 1) / L) + (idx u + 1) % L :=
        (Nat.div_add_mod (idx u + 1) L).symm
      have h1 : (π ^ (idx u + 1)) (anchor u) = π u := by
        rw [pow_succ', Equiv.Perm.mul_apply, hidx_eq u]
      rw [← h1]
      conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply]
      have hper : (π ^ (L * ((idx u + 1) / L))) (anchor u) = anchor u :=
        (perm_pow_eq_self_iff π (anchor u) _).mpr (dvd_mul_right L _)
      have hcomm : (π ^ (L * ((idx u + 1) / L))) ((π ^ ((idx u + 1) % L)) (anchor u)) =
          (π ^ ((idx u + 1) % L)) ((π ^ (L * ((idx u + 1) / L))) (anchor u)) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
      rw [hcomm, hper]
    have hidx_next : idx (π u) = (idx u + 1) % L :=
      (hidx_unique (π u) ((idx u + 1) % L) (by rw [hanchor_apply u]; exact Nat.mod_lt _ hLpos)
        hstep_eq).symm
    rcases hLeven with ⟨r, hr⟩
    have h2 : 2 ∣ L := ⟨r, by omega⟩
    have hmod2 : ((idx u + 1) % L) % 2 = (idx u + 1) % 2 := Nat.mod_mod_of_dvd (idx u + 1) h2
    simp only [phase, hidx_next, hmod2]
    rcases Nat.mod_two_eq_zero_or_one (idx u) with h0 | h1
    · simp [Nat.add_mod, h0]
    · simp [Nat.add_mod, h1]
  have hphase_inv : ∀ u, phase (π⁻¹ u) = !(phase u) := by
    intro u
    have h := hphase_step (π⁻¹ u)
    rw [perm_apply_inv_self] at h
    rw [h, Bool.not_not]
  -- Construct the two alternating involutions `M₁` and `M₂`.
  let f₁ : Fin n → Fin n := fun u => if phase u then π u else π⁻¹ u
  let f₂ : Fin n → Fin n := fun u => if phase u then π⁻¹ u else π u
  have hf₁_inv : ∀ u, f₁ (f₁ u) = u := by
    intro u
    cases hp : phase u
    · simp only [f₁, hp, Bool.false_eq_true, ↓reduceIte, hphase_inv u, Bool.not_false]
      exact Equiv.apply_symm_apply π u
    · simp only [f₁, hp, ↓reduceIte, hphase_step u, Bool.not_true, Bool.false_eq_true]
      exact Equiv.symm_apply_apply π u
  have hf₂_inv : ∀ u, f₂ (f₂ u) = u := by
    intro u
    cases hp : phase u
    · simp only [f₂, hp, Bool.false_eq_true, ↓reduceIte, hphase_step u, Bool.not_false]
      exact Equiv.symm_apply_apply π u
    · simp only [f₂, hp, ↓reduceIte, hphase_inv u, Bool.not_true, Bool.false_eq_true]
      exact Equiv.apply_symm_apply π u
  let M₁ : Equiv.Perm (Fin n) := ⟨f₁, f₁, hf₁_inv, hf₁_inv⟩
  let M₂ : Equiv.Perm (Fin n) := ⟨f₂, f₂, hf₂_inv, hf₂_inv⟩
  have hnofix : ∀ u, π u ≠ u := by
    intro u hfix
    have h1 : orbitLen π u ∣ 1 := (perm_pow_eq_self_iff π u 1).mp (by simpa using hfix)
    have hle := Nat.le_of_dvd (by decide) h1
    have hpos := orbitLen_pos π u
    rcases heven u with ⟨r, hr⟩
    omega
  have hnofix_inv : ∀ u, π⁻¹ u ≠ u := by
    intro u hfix
    apply hnofix u
    have := congrArg π hfix
    simpa using this.symm
  have hedge_inv : ∀ u, G u (π⁻¹ u) = true := by
    intro u
    rw [hG.1 u (π⁻¹ u)]
    simpa using hedge (π⁻¹ u)
  have hM₁ : IsGenPerfectMatching G M₁ := by
    refine ⟨hf₁_inv, ?_, ?_⟩
    · intro u; change f₁ u ≠ u; unfold f₁; split_ifs <;> [exact hnofix u; exact hnofix_inv u]
    · intro u; change G u (f₁ u) = true; unfold f₁; split_ifs <;> [exact hedge u; exact hedge_inv u]
  have hM₂ : IsGenPerfectMatching G M₂ := by
    refine ⟨hf₂_inv, ?_, ?_⟩
    · intro u; change f₂ u ≠ u; unfold f₂; split_ifs <;> [exact hnofix_inv u; exact hnofix u]
    · intro u; change G u (f₂ u) = true; unfold f₂; split_ifs <;> [exact hedge_inv u; exact hedge u]
  -- Weight identity: `2 * doubleWeight w π = doubleWeight w M₁ + doubleWeight w M₂`.
  have hwt : doubleWeight w π = genMatchWeight w M₁ + genMatchWeight w M₂ := by
    have hsum12 : doubleWeight w M₁ + doubleWeight w M₂ = 2 * doubleWeight w π := by
      unfold doubleWeight
      rw [← Finset.sum_add_distrib]
      have hpair : (∑ u : Fin n, (w u (M₁ u) + w u (M₂ u))) =
          (∑ u : Fin n, w u (π u)) + (∑ u : Fin n, w u (π⁻¹ u)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        change w u (f₁ u) + w u (f₂ u) = w u (π u) + w u (π⁻¹ u)
        unfold f₁ f₂
        cases phase u <;> simp [add_comm]
      have hinv_sum : (∑ u : Fin n, w u (π⁻¹ u)) = ∑ u : Fin n, w u (π u) := by
        refine Finset.sum_bij (fun u _ => π⁻¹ u) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => π⁻¹.injective h)
          (fun v _ => ⟨π v, Finset.mem_univ _, by simp⟩) ?_
        intro u _
        rw [perm_apply_inv_self, hw u (π⁻¹ u)]
      rw [hpair, hinv_sum, two_mul]
    rw [doubleWeight_eq_two_mul_genMatchWeight hw hM₁,
        doubleWeight_eq_two_mul_genMatchWeight hw hM₂] at hsum12
    omega
  refine ⟨M₁, M₂, hM₁, hM₂, hwt, ?_⟩
  intro hEq
  refine Equiv.ext fun u => ?_
  have hu : f₁ u = f₂ u := congrArg (fun σ : Equiv.Perm (Fin n) => σ u) hEq
  change π u = f₁ u
  dsimp only [f₁, f₂] at hu ⊢
  cases hp : phase u
  · simp [hp] at hu ⊢
    exact hu.symm
  · simp

/-- Sign of an involution `M` (every `M` with `M (M u) = u`) equals `(-1) ^ |{u | u < M u}|`. -/
theorem sign_involution {n : ℕ} (M : Equiv.Perm (Fin n)) (hinv : ∀ u, M (M u) = u) :
    (Equiv.Perm.sign M : ℤ) =
      (-1 : ℤ) ^ (Finset.univ.filter (fun u : Fin n => u < M u)).card := by
  suffices h : ∀ k : ℕ, ∀ σ : Equiv.Perm (Fin n), (∀ u, σ (σ u) = u) →
      (Finset.univ.filter (fun u : Fin n => u < σ u)).card = k →
      (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ k by
    exact h _ M hinv rfl
  intro k
  induction k with
  | zero =>
    intro σ hσ hcard
    have hempty : Finset.univ.filter (fun u : Fin n => u < σ u) = ∅ :=
      Finset.card_eq_zero.mp hcard
    have h1 : σ = 1 := by
      refine Equiv.ext fun u => ?_
      by_contra hne
      rcases lt_or_gt_of_ne (Ne.symm hne) with hlt | hgt
      · have hmem : u ∈ Finset.univ.filter (fun v : Fin n => v < σ v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty u hmem
      · have hmem : σ u ∈ Finset.univ.filter (fun v : Fin n => v < σ v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hσ u] using hgt⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
    subst h1
    simp
  | succ k ih =>
    intro σ hσ hcard
    have hne : (Finset.univ.filter (fun u : Fin n => u < σ u)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨u₀, hu₀⟩
    have hlt₀ : u₀ < σ u₀ := (Finset.mem_filter.mp hu₀).2
    let v₀ := σ u₀
    have huv : u₀ ≠ v₀ := ne_of_lt hlt₀
    let τ := Equiv.swap u₀ v₀ * σ
    have hτ_apply : ∀ x, τ x = if x = u₀ ∨ x = v₀ then x else σ x := by
      intro x
      by_cases hx1 : x = u₀
      · subst hx1; simp [τ, v₀]
      · by_cases hx2 : x = v₀
        · subst hx2; simp [τ, v₀, hσ u₀]
        · have hne1 : σ x ≠ u₀ := fun h => hx2 (by dsimp only [v₀]; rw [← h, hσ x])
          have hne2 : σ x ≠ v₀ := fun h => hx1 (by
            have h' := congrArg σ h
            dsimp only [v₀] at h'
            rw [hσ x, hσ u₀] at h'
            exact h')
          simp [τ, hx1, hx2, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hτ_inv : ∀ x, τ (τ x) = x := by
      intro x
      by_cases hx : x = u₀ ∨ x = v₀
      · simp [hτ_apply, hx]
      · push Not at hx
        have hne1 : σ x ≠ u₀ := fun h => hx.2 (by dsimp only [v₀]; rw [← h, hσ x])
        have hne2 : σ x ≠ v₀ := fun h => hx.1 (by
          have h' := congrArg σ h
          dsimp only [v₀] at h'
          rw [hσ x, hσ u₀] at h'
          exact h')
        have hnot1 : ¬ (x = u₀ ∨ x = v₀) := by tauto
        have hnot2 : ¬ (σ x = u₀ ∨ σ x = v₀) := by tauto
        rw [hτ_apply x]; simp only [hnot1, ↓reduceIte]
        rw [hτ_apply (σ x)]; simp only [hnot2, ↓reduceIte, hσ x]
    have hfilter : Finset.univ.filter (fun u : Fin n => u < τ u) =
        (Finset.univ.filter (fun u : Fin n => u < σ u)).erase u₀ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hx1 : x = u₀
      · subst hx1; simp [hτ_apply]
      · by_cases hx2 : x = v₀
        · subst hx2
          have hnot : ¬ (v₀ < σ v₀) := by
            simpa [v₀, hσ u₀] using lt_asymm hlt₀
          simp [hτ_apply, hnot]
        · simp [hτ_apply, hx1, hx2]
    have hτ_card : (Finset.univ.filter (fun u : Fin n => u < τ u)).card = k := by
      rw [hfilter, Finset.card_erase_of_mem hu₀, hcard]
      omega
    have hσ_eq : σ = Equiv.swap u₀ v₀ * τ := by
      simp [τ, ← mul_assoc]
    rw [hσ_eq, map_mul, Equiv.Perm.sign_swap huv]
    have hih := ih τ hτ_inv hτ_card
    simp only [Units.val_mul, Units.val_neg, Units.val_one, hih, pow_succ]
    ring

/-- **Exact Tutte Term of a General-Graph Perfect Matching (`tutteTerm_of_genMatching`):**
Every perfect matching `M` of `G` contributes `+(2 : ℤ) ^ (2 * genMatchWeight w M)` to
`(tutteMat G w).det` (the sign `(-1) ^ k` of the involution cancels `(-1) ^ k` from skew-symmetry). -/
theorem tutteTerm_of_genMatching {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hG : IsSimpleGraph G) (hw : IsSymWeight w)
    {M : Equiv.Perm (Fin n)} (hM : IsGenPerfectMatching G M) :
    tutteTerm G w M = (2 : ℤ) ^ (2 * genMatchWeight w M) := by
  let E := Finset.univ.filter (fun u : Fin n => u < M u)
  let F := Finset.univ.filter (fun u : Fin n => M u < u)
  have hdisj : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro u huE huF
    exact lt_asymm (Finset.mem_filter.mp huE).2 (Finset.mem_filter.mp huF).2
  have hunion : E ∪ F = Finset.univ := by
    ext u
    simp only [E, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (Ne.symm (hM.2.1 u))
  have hprodF : (∏ u ∈ F, tutteMat G w u (M u)) = ∏ u ∈ E, tutteMat G w (M u) u := by
    refine Finset.prod_bij (fun u _ => M u) ?_ ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hM.1 u] using (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ hEq; exact M.injective hEq
    · intro v hv
      exact ⟨M v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [hM.1 v] using (Finset.mem_filter.mp hv).2⟩, hM.1 v⟩
    · intro u _; rw [hM.1 u]
  have hprodAll :
      (∏ u : Fin n, tutteMat G w u (M u)) =
      (-1 : ℤ) ^ E.card * (2 : ℤ) ^ (2 * genMatchWeight w M) := by
    rw [← hunion, Finset.prod_union hdisj, hprodF, ← Finset.prod_mul_distrib]
    have hpair :
        (∏ u ∈ E, tutteMat G w u (M u) * tutteMat G w (M u) u) =
        ∏ u ∈ E, ((-1 : ℤ) * (2 : ℤ) ^ (2 * w u (M u))) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      have hlt : u < M u := (Finset.mem_filter.mp hu).2
      rw [tutteMat_skew hG hw u (M u)]
      have hT : tutteMat G w u (M u) = (2 : ℤ) ^ (w u (M u)) := by
        simp [tutteMat, hM.2.2 u, hlt]
      rw [hT, two_mul, pow_add]
      ring
    rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    congr 1
    unfold genMatchWeight
    rw [← Finset.mul_sum]
  unfold tutteTerm
  rw [sign_involution M hM.1, hprodAll, ← mul_assoc, ← mul_pow]
  simp

/-- Magnitude of `tutteTerm G w π` when every `(u, π u)` is an edge of `G`: equals
`± 2 ^ (doubleWeight w π)`. -/
theorem tutteTerm_eq_sign_mul_pow2 {n : ℕ} {G : Fin n → Fin n → Bool}
    (w : Fin n → Fin n → ℕ) {π : Equiv.Perm (Fin n)}
    (hedge : ∀ u : Fin n, G u (π u) = true) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ tutteTerm G w π = s * (2 : ℤ) ^ (doubleWeight w π) := by
  have hfactor : ∀ u : Fin n,
      tutteMat G w u (π u) = (if u < π u then (1 : ℤ) else -1) * (2 : ℤ) ^ (w u (π u)) := by
    intro u
    unfold tutteMat
    simp only [Matrix.of_apply, hedge u, ↓reduceIte]
    split_ifs <;> ring
  have hprod : (∏ u : Fin n, tutteMat G w u (π u)) =
      (∏ u : Fin n, (if u < π u then (1 : ℤ) else -1)) * (2 : ℤ) ^ (doubleWeight w π) := by
    conv_lhs => arg 2; ext u; rw [hfactor u]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  have hsign1 : ∀ S : Finset (Fin n),
      (∏ u ∈ S, (if u < π u then (1 : ℤ) else -1)) = 1 ∨
      (∏ u ∈ S, (if u < π u then (1 : ℤ) else -1)) = -1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => left; simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases ih with h1 | h1 <;> split_ifs <;> simp [h1]
  refine ⟨(Equiv.Perm.sign π : ℤ) * ∏ u : Fin n, (if u < π u then (1 : ℤ) else -1), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
      rcases hsign1 Finset.univ with h2 | h2 <;> simp [h1, h2]
  · unfold tutteTerm
    rw [hprod, mul_assoc]

/-- **Tutte Determinant Exact 2-Adic Valuation Theorem (`mvv87_tutte_det_valuation`):**
For a simple undirected graph `G` with symmetric weights `w`, if `M*` is the unique minimum-weight
general-graph perfect matching of `G` with weight `W* = genMatchWeight w M*`, then
`(tutteMat G w).det` has exact `2`-adic valuation `2 * W*` and is nonzero. -/
theorem mvv87_tutte_det_valuation {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hG : IsSimpleGraph G) (hw : IsSymWeight w)
    {Mstar : Equiv.Perm (Fin n)} (huniq : IsUniqueMinGenMatching G w Mstar) :
    hasExactTwoPowDiv (2 * genMatchWeight w Mstar) (tutteMat G w).det ∧
      (tutteMat G w).det ≠ 0 := by
  rw [tutteMat_det_eq_sum_evenCycles hG hw]
  let A := evenCycleCovers G
  have hMstar_even : AllCyclesEven Mstar := by
    intro u
    have hsq : (Mstar ^ 2) u = u := by
      rw [pow_two, Equiv.Perm.mul_apply, huniq.1.1 u]
    have hdvd : orbitLen Mstar u ∣ 2 := (perm_pow_eq_self_iff Mstar u 2).mp hsq
    have hpos : 0 < orbitLen Mstar u := orbitLen_pos Mstar u
    have hne1 : orbitLen Mstar u ≠ 1 := by
      intro h1
      have hfix := perm_pow_orbitLen Mstar u
      rw [h1, pow_one] at hfix
      exact huniq.1.2.1 u hfix
    have hle : orbitLen Mstar u ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2 : orbitLen Mstar u = 2 := by omega
    rw [h2]; exact even_two
  have hmem : Mstar ∈ A := (mem_evenCycleCovers_iff G Mstar).mpr ⟨hMstar_even, huniq.1.2.2⟩
  rw [← Finset.add_sum_erase A (tutteTerm G w) hmem, tutteTerm_of_genMatching hG hw huniq.1]
  have hrest : (2 : ℤ) ^ (2 * genMatchWeight w Mstar + 1) ∣
      ∑ π ∈ A.erase Mstar, tutteTerm G w π := by
    refine Finset.dvd_sum fun π hπ => ?_
    rcases Finset.mem_erase.mp hπ with ⟨hne, hπA⟩
    rcases (mem_evenCycleCovers_iff G π).mp hπA with ⟨heven, hedge⟩
    rcases evenCycle_decomp_matchings hG hw heven hedge with ⟨M₁, M₂, hM₁, hM₂, hwt, hEq⟩
    have hgt : 2 * genMatchWeight w Mstar + 1 ≤ doubleWeight w π := by
      have hle₁ : genMatchWeight w Mstar ≤ genMatchWeight w M₁ := by
        by_cases h1 : M₁ = Mstar
        · subst h1; exact le_rfl
        · exact le_of_lt (huniq.2 M₁ hM₁ h1)
      have hle₂ : genMatchWeight w Mstar ≤ genMatchWeight w M₂ := by
        by_cases h2 : M₂ = Mstar
        · subst h2; exact le_rfl
        · exact le_of_lt (huniq.2 M₂ hM₂ h2)
      by_cases h1 : M₁ = Mstar
      · by_cases h2 : M₂ = Mstar
        · exfalso
          exact hne (hEq (h1.trans h2.symm) |>.trans h1)
        · have hlt₂ := huniq.2 M₂ hM₂ h2
          omega
      · have hlt₁ := huniq.2 M₁ hM₁ h1
        omega
    rcases tutteTerm_eq_sign_mul_pow2 w hedge with ⟨s, _, hterm⟩
    rw [hterm]
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hgt) s
  rcases hrest with ⟨q, hq⟩
  rw [hq, pow_succ]
  have hfactor : (2 : ℤ) ^ (2 * genMatchWeight w Mstar) +
      (2 : ℤ) ^ (2 * genMatchWeight w Mstar) * 2 * q =
      (2 : ℤ) ^ (2 * genMatchWeight w Mstar) * (1 + 2 * q) := by ring
  rw [hfactor]
  have hval : hasExactTwoPowDiv (2 * genMatchWeight w Mstar)
      ((2 : ℤ) ^ (2 * genMatchWeight w Mstar) * (1 + 2 * q)) := by
    constructor
    · exact dvd_mul_right _ _
    · intro hdvd
      rw [pow_succ] at hdvd
      have hne0 : (2 : ℤ) ^ (2 * genMatchWeight w Mstar) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact not_two_dvd_unit_add_two_mul (Or.inl rfl) ((mul_dvd_mul_iff_left hne0).mp hdvd)
  exact ⟨hval, hasExactTwoPowDiv_ne_zero hval⟩

/-- If `G` has no general-graph perfect matching, then `(tutteMat G w).det = 0`. -/
theorem tutteMat_det_eq_zero_of_no_matching {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hG : IsSimpleGraph G) (hw : IsSymWeight w)
    (hno : genPerfMatchings G = ∅) :
    (tutteMat G w).det = 0 := by
  rw [tutteMat_det_eq_sum_evenCycles hG hw]
  refine Finset.sum_eq_zero fun π hπ => ?_
  rcases (mem_evenCycleCovers_iff G π).mp hπ with ⟨heven, hedge⟩
  rcases evenCycle_decomp_matchings hG hw heven hedge with ⟨M₁, _, hM₁, _, _, _⟩
  have hmem : M₁ ∈ genPerfMatchings G := (mem_genPerfMatchings_iff G M₁).mpr hM₁
  rw [hno] at hmem
  exact (Finset.notMem_empty M₁ hmem).elim

/-! ## Section 5: Desnanot–Jacobi Skew-Adjugate Identity & General-Graph Edge Recovery -/

/-- For any equivalence `e : m ≃ n`, taking the adjugate commutes with symmetric re-indexing
`A.submatrix e e`. -/
theorem adjugate_submatrix_equiv {m n R : Type*} [DecidableEq m] [Fintype m]
    [DecidableEq n] [Fintype n] [CommRing R] (e : m ≃ n) (A : Matrix n n R) :
    (A.submatrix e e).adjugate = A.adjugate.submatrix e e := by
  ext i j
  rw [Matrix.submatrix_apply, Matrix.adjugate_apply, Matrix.adjugate_apply]
  have hsub : (A.submatrix e e).updateRow j (Pi.single i 1) =
      (A.updateRow (e j) (Pi.single (e i) 1)).submatrix e e := by
    ext r c
    by_cases hr : r = j
    · subst hr
      simp [Matrix.updateRow_self, Pi.single_apply, e.injective.eq_iff]
    · have her : e r ≠ e j := fun h => hr (e.injective h)
      simp [Matrix.updateRow_ne hr, Matrix.updateRow_ne her]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- The adjugate of an even-order skew-symmetric matrix is skew-symmetric. -/
theorem adjugate_skew_of_even {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hskew : Aᵀ = -A) (heven : Even n) :
    A.adjugateᵀ = -A.adjugate := by
  rcases heven with ⟨k, hk⟩
  cases k with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    ext i; exact Fin.elim0 i
  | succ k =>
    have hodd : Odd (n - 1) := ⟨k, by omega⟩
    have h1 : A.adjugateᵀ = (-A).adjugate := by rw [Matrix.adjugate_transpose, hskew]
    rw [h1, ← neg_one_smul ℤ A, Matrix.adjugate_smul, Fintype.card_fin, hodd.neg_one_pow,
      neg_one_smul]

/-- The subtype of vertices remaining after deleting `u` and `v`. -/
abbrev RestVerts {n : ℕ} (u v : Fin n) := {x : Fin n // x ≠ u ∧ x ≠ v}

/-- Inclusion of `RestVerts u v` back into `Fin n`. -/
def restEmb {n : ℕ} (u v : Fin n) : RestVerts u v → Fin n := Subtype.val

/-- Equivalence partitioning `Fin n` into `Fin 2 ⊕ RestVerts u v` for distinct vertices `u ≠ v`. -/
def splitTwoEquiv {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    Fin 2 ⊕ RestVerts u v ≃ Fin n where
  toFun
    | Sum.inl ⟨0, _⟩ => u
    | Sum.inl ⟨1, _⟩ => v
    | Sum.inr x => x.val
  invFun x :=
    if h1 : x = u then Sum.inl ⟨0, by decide⟩
    else if h2 : x = v then Sum.inl ⟨1, by decide⟩
    else Sum.inr ⟨x, h1, h2⟩
  left_inv
    | Sum.inl ⟨0, _⟩ => by simp
    | Sum.inl ⟨1, _⟩ => by simp [huv.symm]
    | Sum.inr ⟨x, h1, h2⟩ => by simp [h1, h2]
  right_inv x := by
    dsimp only
    by_cases h1 : x = u
    · subst h1; simp
    · by_cases h2 : x = v
      · subst h2; simp [h1]
      · simp [h1, h2]

/-- **Desnanot–Jacobi Identity for Skew-Symmetric Matrices over `ℤ`
(`skew_adjugate_sq_eq_det_mul_submatrix`):**
For every even-order skew-symmetric integer matrix `A` with `A.det ≠ 0` and every distinct pair
`u ≠ v`, `(A.adjugate v u) ^ 2 = A.det * (A.submatrix (restEmb u v) (restEmb u v)).det`.
Proved purely over `ℤ` by block-matrix multiplication with `A * A.adjugate = A.det • 1`. -/
theorem skew_adjugate_sq_eq_det_mul_submatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hskew : Aᵀ = -A) (heven : Even n) (hdet : A.det ≠ 0) {u v : Fin n} (huv : u ≠ v) :
    (A.adjugate v u) ^ 2 = A.det * (A.submatrix (restEmb u v) (restEmb u v)).det := by
  let e := splitTwoEquiv huv
  let M : Matrix (Fin 2 ⊕ RestVerts u v) (Fin 2 ⊕ RestVerts u v) ℤ := A.submatrix e e
  have hMdet : M.det = A.det := Matrix.det_submatrix_equiv_self e A
  have hMadj : M.adjugate = A.adjugate.submatrix e e := adjugate_submatrix_equiv e A
  let A11 := M.toBlocks₁₁; let A12 := M.toBlocks₁₂
  let A21 := M.toBlocks₂₁; let A22 := M.toBlocks₂₂
  let J11 := M.adjugate.toBlocks₁₁; let J12 := M.adjugate.toBlocks₁₂
  let J21 := M.adjugate.toBlocks₂₁; let J22 := M.adjugate.toBlocks₂₂
  have hMA : M * M.adjugate = M.det • (1 : Matrix (Fin 2 ⊕ RestVerts u v) _ ℤ) :=
    Matrix.mul_adjugate M
  have hblock_eq :
      Matrix.fromBlocks A11 A12 A21 A22 *
        Matrix.fromBlocks J11 0 J21 (1 : Matrix (RestVerts u v) _ ℤ) =
      Matrix.fromBlocks (M.det • (1 : Matrix (Fin 2) (Fin 2) ℤ)) A12 0 A22 := by
    rw [Matrix.fromBlocks_multiply]
    have hmul_blocks :
        Matrix.fromBlocks (A11 * J11 + A12 * J21) (A11 * J12 + A12 * J22)
          (A21 * J11 + A22 * J21) (A21 * J12 + A22 * J22) =
        M.det • (1 : Matrix (Fin 2 ⊕ RestVerts u v) _ ℤ) := by
      rw [← Matrix.fromBlocks_multiply, Matrix.fromBlocks_toBlocks, Matrix.fromBlocks_toBlocks]
      exact hMA
    have h11 : A11 * J11 + A12 * J21 = M.det • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j
      have := congrArg (fun X => X (Sum.inl i) (Sum.inl j)) hmul_blocks
      simpa [Matrix.fromBlocks_apply₁₁, Matrix.one_apply] using this
    have h21 : A21 * J11 + A22 * J21 = 0 := by
      ext i j
      have := congrArg (fun X => X (Sum.inr i) (Sum.inl j)) hmul_blocks
      simpa [Matrix.fromBlocks_apply₂₁, Matrix.one_apply] using this
    rw [h11, h21]
    simp
  have hdet_eq := congrArg Matrix.det hblock_eq
  rw [Matrix.det_mul, Matrix.fromBlocks_toBlocks,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet_eq
  have hcancel : J11.det = M.det * A22.det := by
    have hne : M.det ≠ 0 := by rwa [hMdet]
    apply mul_left_cancel₀ hne
    rw [hdet_eq]; ring
  -- Evaluate `J11.det` using skew-symmetry of `A.adjugate`.
  have hadj_skew := adjugate_skew_of_even A hskew heven
  have hskew_pt : ∀ x y, A.adjugate y x = -(A.adjugate x y) := fun x y => by
    have := congrArg (fun X => X x y) hadj_skew
    simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ x, A.adjugate x x = 0 := fun x => by
    have h := hskew_pt x x; omega
  have hJ11 : J11.det = (A.adjugate v u) ^ 2 := by
    rw [Matrix.det_fin_two]
    have h00 : J11 0 0 = A.adjugate u u := by
      simp [J11, Matrix.toBlocks₁₁, hMadj, e, splitTwoEquiv]
    have h11 : J11 1 1 = A.adjugate v v := by
      simp [J11, Matrix.toBlocks₁₁, hMadj, e, splitTwoEquiv]
    have h01 : J11 0 1 = A.adjugate u v := by
      simp [J11, Matrix.toBlocks₁₁, hMadj, e, splitTwoEquiv]
    have h10 : J11 1 0 = A.adjugate v u := by
      simp [J11, Matrix.toBlocks₁₁, hMadj, e, splitTwoEquiv]
    rw [h00, h11, h01, h10, hdiag u, hdiag v, hskew_pt v u]
    ring
  have hA22 : A22 = A.submatrix (restEmb u v) (restEmb u v) := by
    ext x y
    simp [A22, Matrix.toBlocks₂₂, M, e, splitTwoEquiv, restEmb]
  rw [hJ11, hMdet, hA22] at hcancel
  exact hcancel

/-- The `(n - 2) × (n - 2)` principal submatrix of `tutteMat G w` obtained by deleting vertices
`u` and `v`. -/
def tutteSubmatrix {n : ℕ} (G : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ)
    (u v : Fin n) : Matrix (RestVerts u v) (RestVerts u v) ℤ :=
  (tutteMat G w).submatrix (restEmb u v) (restEmb u v)

/-- **Deleted-Vertex Minor Criterion (`mvv87_tutte_minor_edge_recovery_iff`):**
For a simple graph `G` with symmetric weights `w` and a unique minimum-weight general-graph
perfect matching `M*` of weight `W*`, for every edge `{u, v}` (`G u v = true`, `u ≠ v`),
`M* u = v` if and only if `(2 : ℤ) ^ (2 * w u v) * (tutteSubmatrix G w u v).det` has exact
`2`-adic valuation `2 * W*`. -/
theorem mvv87_tutte_minor_edge_recovery_iff {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hG : IsSimpleGraph G) (hw : IsSymWeight w)
    {Mstar : Equiv.Perm (Fin n)} (huniq : IsUniqueMinGenMatching G w Mstar)
    {u v : Fin n} (huv : u ≠ v) (hGuv : G u v = true) :
    Mstar u = v ↔
      hasExactTwoPowDiv (2 * genMatchWeight w Mstar)
        ((2 : ℤ) ^ (2 * w u v) * (tutteSubmatrix G w u v).det) := by
  -- Transport `RestVerts u v` via an order-preserving bijection to `Fin k` so that `tutteSubmatrix`
  -- is literally a `tutteMat` on `Fin k`!
  let k := Fintype.card (RestVerts u v)
  let e : Fin k ≃o RestVerts u v := Fintype.orderIsoFinOfCardEq (RestVerts u v) rfl
  let emb : Fin k → Fin n := fun i => (e i).val
  have hemb_lt : ∀ i j : Fin k, emb i < emb j ↔ i < j := fun i j => by
    show (e i).val < (e j).val ↔ i < j
    exact e.lt_iff_lt
  let G' : Fin k → Fin k → Bool := fun i j => G (emb i) (emb j)
  let w' : Fin k → Fin k → ℕ := fun i j => w (emb i) (emb j)
  have hG' : IsSimpleGraph G' := ⟨fun i j => hG.1 _ _, fun i => hG.2 _⟩
  have hw' : IsSymWeight w' := fun i j => hw _ _
  have hsub_eq : (tutteSubmatrix G w u v).submatrix e.toEquiv e.toEquiv = tutteMat G' w' := by
    ext i j
    simp only [tutteSubmatrix, Matrix.submatrix_apply, restEmb, tutteMat, Matrix.of_apply,
      G', w', emb, OrderIso.coe_toEquiv, hemb_lt]
  have hdet_eq : (tutteSubmatrix G w u v).det = (tutteMat G' w').det := by
    rw [← hsub_eq, Matrix.det_submatrix_equiv_self]
  -- Helper: extend any perfect matching `M'` on `G'` to a perfect matching on `G` using `{u, v}`.
  let extendMatch : Equiv.Perm (Fin k) → Equiv.Perm (Fin n) := fun M' =>
    { toFun := fun x =>
        if h1 : x = u then v
        else if h2 : x = v then u
        else emb (M' (e.symm ⟨x, h1, h2⟩))
      invFun := fun x =>
        if h1 : x = u then v
        else if h2 : x = v then u
        else emb (M'⁻¹ (e.symm ⟨x, h1, h2⟩))
      left_inv := fun x => by
        dsimp only
        by_cases h1 : x = u
        · subst h1; simp [huv.symm]
        · by_cases h2 : x = v
          · subst h2; simp [h1]
          · have hmem := (e (M' (e.symm ⟨x, h1, h2⟩))).property
            simp only [h1, h2, ↓reduceDIte, emb, hmem.1, hmem.2]
            have hsub : (⟨(e (M' (e.symm ⟨x, h1, h2⟩))).val, hmem.1, hmem.2⟩ : RestVerts u v) =
                e (M' (e.symm ⟨x, h1, h2⟩)) := Subtype.ext rfl
            rw [hsub, OrderIso.symm_apply_apply, perm_inv_apply_self,
              OrderIso.apply_symm_apply]
      right_inv := fun x => by
        dsimp only
        by_cases h1 : x = u
        · subst h1; simp [huv.symm]
        · by_cases h2 : x = v
          · subst h2; simp [h1]
          · have hmem := (e (M'⁻¹ (e.symm ⟨x, h1, h2⟩))).property
            simp only [h1, h2, ↓reduceDIte, emb, hmem.1, hmem.2]
            have hsub : (⟨(e (M'⁻¹ (e.symm ⟨x, h1, h2⟩))).val, hmem.1, hmem.2⟩ : RestVerts u v) =
                e (M'⁻¹ (e.symm ⟨x, h1, h2⟩)) := Subtype.ext rfl
            rw [hsub, OrderIso.symm_apply_apply, perm_apply_inv_self,
              OrderIso.apply_symm_apply] }
  have hext_pm : ∀ M', IsGenPerfectMatching G' M' → IsGenPerfectMatching G (extendMatch M') := by
    intro M' hM'
    refine ⟨?_, ?_, ?_⟩
    · intro x
      change (if h1 : extendMatch M' x = u then v
        else if h2 : extendMatch M' x = v then u
        else emb (M' (e.symm ⟨extendMatch M' x, h1, h2⟩))) = x
      by_cases h1 : x = u
      · have hx : extendMatch M' x = v := by simp [extendMatch, h1]
        rw [hx, h1]
        simp [huv.symm]
      · by_cases h2 : x = v
        · have hx : extendMatch M' x = u := by simp [extendMatch, h2, huv.symm]
          rw [hx, h2]
          simp
        · have hx : extendMatch M' x = emb (M' (e.symm ⟨x, h1, h2⟩)) := by
            simp [extendMatch, h1, h2]
          have hmem := (e (M' (e.symm ⟨x, h1, h2⟩))).property
          simp only [hx, emb, hmem.1, hmem.2, ↓reduceDIte]
          have hsub : (⟨(e (M' (e.symm ⟨x, h1, h2⟩))).val, hmem.1, hmem.2⟩ : RestVerts u v) =
              e (M' (e.symm ⟨x, h1, h2⟩)) := Subtype.ext rfl
          rw [hsub, OrderIso.symm_apply_apply, hM'.1, OrderIso.apply_symm_apply]
    · intro x
      by_cases h1 : x = u
      · subst h1; simp [extendMatch, huv.symm]
      · by_cases h2 : x = v
        · subst h2; simp [extendMatch, h1, huv]
        · intro heq
          simp only [extendMatch, h1, h2, ↓reduceDIte, Equiv.coe_fn_mk] at heq
          have heq' : M' (e.symm ⟨x, h1, h2⟩) = e.symm ⟨x, h1, h2⟩ := by
            apply e.injective
            apply Subtype.ext
            simpa [emb] using heq
          exact hM'.2.1 _ heq'
    · intro x
      by_cases h1 : x = u
      · subst h1; simp [extendMatch, hGuv]
      · by_cases h2 : x = v
        · simp only [h2, extendMatch, huv.symm, ↓reduceDIte, Equiv.coe_fn_mk]
          rw [hG.1 v u]; exact hGuv
        · simp only [extendMatch, h1, h2, ↓reduceDIte, Equiv.coe_fn_mk]
          have h := hM'.2.2 (e.symm ⟨x, h1, h2⟩)
          simpa [G', emb] using h
  have hext_wt : ∀ M', IsGenPerfectMatching G' M' →
      genMatchWeight w (extendMatch M') = genMatchWeight w' M' + w u v := by
    intro M' hM'
    have h2 : doubleWeight w (extendMatch M') = doubleWeight w' M' + 2 * w u v := by
      unfold doubleWeight
      let e2 := splitTwoEquiv huv
      rw [← Equiv.sum_comp e2]
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      have h0 : w (e2 (Sum.inl 0)) (extendMatch M' (e2 (Sum.inl 0))) = w u v := by
        simp [e2, splitTwoEquiv, extendMatch]
      have h1 : w (e2 (Sum.inl 1)) (extendMatch M' (e2 (Sum.inl 1))) = w v u := by
        simp [e2, splitTwoEquiv, extendMatch, huv.symm]
      have hrest :
          (∑ x : RestVerts u v, w (e2 (Sum.inr x)) (extendMatch M' (e2 (Sum.inr x)))) =
          ∑ i : Fin k, w' i (M' i) := by
        rw [← Equiv.sum_comp e.toEquiv]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hprop := (e i).property
        simp [e2, splitTwoEquiv, extendMatch, hprop.1, hprop.2, w', emb]
      rw [h0, h1, hrest, hw v u]
      ring
    rw [doubleWeight_eq_two_mul_genMatchWeight hw (hext_pm M' hM'),
        doubleWeight_eq_two_mul_genMatchWeight hw' hM'] at h2
    omega
  rw [hdet_eq]
  constructor
  · intro hMuv
    have hMvu : Mstar v = u := by rw [← hMuv, huniq.1.1 u]
    have hclosed : ∀ x : RestVerts u v, Mstar x.val ≠ u ∧ Mstar x.val ≠ v := by
      intro x
      refine ⟨fun h => x.property.2 ?_, fun h => x.property.1 ?_⟩
      · have h1 := congrArg Mstar h
        rw [huniq.1.1, hMuv] at h1
        exact h1
      · have h1 := congrArg Mstar h
        rw [huniq.1.1, hMvu] at h1
        exact h1
    let Mstar' : Equiv.Perm (Fin k) :=
      { toFun := fun i => e.symm ⟨Mstar (emb i), hclosed (e i)⟩
        invFun := fun i => e.symm ⟨Mstar (emb i), hclosed (e i)⟩
        left_inv := fun i => by
          apply e.injective; apply Subtype.ext; simp [emb, huniq.1.1]
        right_inv := fun i => by
          apply e.injective; apply Subtype.ext; simp [emb, huniq.1.1] }
    have hMstar'_pm : IsGenPerfectMatching G' Mstar' := by
      refine ⟨fun i => by apply e.injective; apply Subtype.ext; simp [Mstar', emb, huniq.1.1],
              fun i h => huniq.1.2.1 (emb i) (by
                have := congrArg (fun j => (e j).val) h
                simpa [Mstar', emb] using this),
              fun i => by simpa [G', Mstar', emb] using huniq.1.2.2 (emb i)⟩
    have hext_star : extendMatch Mstar' = Mstar := by
      refine Equiv.ext fun x => ?_
      by_cases h1 : x = u
      · subst h1; simp [extendMatch, hMuv]
      · by_cases h2 : x = v
        · subst h2; simp [extendMatch, h1, hMvu]
        · simp [extendMatch, h1, h2, Mstar', emb]
    have huniq' : IsUniqueMinGenMatching G' w' Mstar' := by
      refine ⟨hMstar'_pm, fun M' hM' hne => ?_⟩
      have hext_ne : extendMatch M' ≠ Mstar := by
        intro hEq
        apply hne
        refine Equiv.ext fun i => ?_
        have hi := congrArg (fun σ : Equiv.Perm (Fin n) => σ (emb i)) hEq
        have hprop := (e i).property
        simp only [extendMatch, hprop.1, hprop.2, ↓reduceDIte, Equiv.coe_fn_mk, emb] at hi
        have h1 : (e (M' i)).val = (e (Mstar' i)).val := by
          simpa [Mstar', emb] using hi
        exact e.injective (Subtype.ext h1)
      have hlt := huniq.2 (extendMatch M') (hext_pm M' hM') hext_ne
      rw [hext_wt M' hM', ← hext_star, hext_wt Mstar' hMstar'_pm] at hlt
      omega
    have hval' := (mvv87_tutte_det_valuation hG' hw' huniq').1
    have hwt_eq : genMatchWeight w Mstar = genMatchWeight w' Mstar' + w u v := by
      rw [← hext_star]; exact hext_wt Mstar' hMstar'_pm
    rw [hwt_eq, mul_add]
    exact hasExactTwoPowDiv_mul_pow2.mpr hval'
  · intro hval
    by_contra hne
    have hdvd : (2 : ℤ) ^ (2 * genMatchWeight w Mstar + 1) ∣
        (2 : ℤ) ^ (2 * w u v) * (tutteMat G' w').det := by
      rw [tutteMat_det_eq_sum_evenCycles hG' hw', Finset.mul_sum]
      refine Finset.dvd_sum fun π hπ => ?_
      rcases (mem_evenCycleCovers_iff G' π).mp hπ with ⟨heven, hedge⟩
      rcases evenCycle_decomp_matchings hG' hw' heven hedge with ⟨M₁', M₂', hM₁', hM₂', hwt, _⟩
      have hne₁ : extendMatch M₁' ≠ Mstar := fun h => hne (by
        have := congrArg (fun σ : Equiv.Perm (Fin n) => σ u) h
        simpa [extendMatch] using this.symm)
      have hne₂ : extendMatch M₂' ≠ Mstar := fun h => hne (by
        have := congrArg (fun σ : Equiv.Perm (Fin n) => σ u) h
        simpa [extendMatch] using this.symm)
      have hlt₁ := huniq.2 (extendMatch M₁') (hext_pm M₁' hM₁') hne₁
      have hlt₂ := huniq.2 (extendMatch M₂') (hext_pm M₂' hM₂') hne₂
      rw [hext_wt M₁' hM₁'] at hlt₁
      rw [hext_wt M₂' hM₂'] at hlt₂
      rcases tutteTerm_eq_sign_mul_pow2 w' hedge with ⟨s, _, hterm⟩
      rw [hterm]
      have hmul : (2 : ℤ) ^ (2 * w u v) * (s * (2 : ℤ) ^ (doubleWeight w' π)) =
          s * (2 : ℤ) ^ (2 * w u v + doubleWeight w' π) := by rw [pow_add]; ring
      rw [hmul]
      have hge : 2 * genMatchWeight w Mstar + 1 ≤ 2 * w u v + doubleWeight w' π := by omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) hge) s
    exact not_hasExactTwoPowDiv_of_dvd_succ hdvd hval

/-- **Flagship General-Graph Parallel Adjugate Edge-Recovery Theorem
(`mvv87_tutte_edge_recovery_iff`):**
For any simple undirected graph `G` on an even number of vertices (`Even n`), symmetric weights
`w`, and unique minimum-weight general-graph perfect matching `M*` of weight `W*`, for every
edge `{u, v}` of `G` (`G u v = true`),
`M* u = v ↔ hasExactTwoPowDiv (2 * W*) ((2 : ℤ) ^ (w u v) * (tutteMat G w).adjugate v u)`
(and equivalently `w u v ≤ 2 * W* ∧ hasExactTwoPowDiv (2 * W* - w u v) ((tutteMat G w).adjugate v u)`).
Thus ALL `n^2` edges of `M*` are recovered simultaneously from a SINGLE matrix inversion /
adjugate computation of `tutteMat G w`. -/
theorem mvv87_tutte_edge_recovery_iff {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hG : IsSimpleGraph G) (hw : IsSymWeight w)
    (heven : Even n) {Mstar : Equiv.Perm (Fin n)} (huniq : IsUniqueMinGenMatching G w Mstar)
    {u v : Fin n} (hGuv : G u v = true) :
    (Mstar u = v ↔
      hasExactTwoPowDiv (2 * genMatchWeight w Mstar)
        ((2 : ℤ) ^ (w u v) * (tutteMat G w).adjugate v u)) ∧
    (Mstar u = v ↔
      w u v ≤ 2 * genMatchWeight w Mstar ∧
        hasExactTwoPowDiv (2 * genMatchWeight w Mstar - w u v)
          ((tutteMat G w).adjugate v u)) := by
  have huv : u ≠ v := by
    intro h; subst h; rw [hG.2 u] at hGuv; exact Bool.false_ne_true hGuv
  have hdet_spec := mvv87_tutte_det_valuation hG hw huniq
  have hdj := skew_adjugate_sq_eq_det_mul_submatrix (tutteMat G w)
    (tutteMat_transpose hG hw) heven hdet_spec.2 huv
  have hsq_eq :
      ((2 : ℤ) ^ (w u v) * (tutteMat G w).adjugate v u) ^ 2 =
      (tutteMat G w).det * ((2 : ℤ) ^ (2 * w u v) * (tutteSubmatrix G w u v).det) := by
    have hpow : ((2 : ℤ) ^ (w u v)) ^ 2 = (2 : ℤ) ^ (2 * w u v) := by
      rw [← pow_mul, mul_comm]
    rw [mul_pow, hpow, hdj]
    unfold tutteSubmatrix
    ring
  have hpart1 : Mstar u = v ↔
      hasExactTwoPowDiv (2 * genMatchWeight w Mstar)
        ((2 : ℤ) ^ (w u v) * (tutteMat G w).adjugate v u) := by
    rw [mvv87_tutte_minor_edge_recovery_iff hG hw huniq huv hGuv]
    constructor
    · intro hminor
      rw [← hasExactTwoPowDiv_sq_iff, hsq_eq,
        show 2 * (2 * genMatchWeight w Mstar) =
          2 * genMatchWeight w Mstar + 2 * genMatchWeight w Mstar by omega]
      exact hasExactTwoPowDiv_mul hdet_spec.1 hminor
    · intro hadj
      have hsq : hasExactTwoPowDiv (2 * (2 * genMatchWeight w Mstar))
          ((tutteMat G w).det * ((2 : ℤ) ^ (2 * w u v) * (tutteSubmatrix G w u v).det)) := by
        rw [← hsq_eq]
        exact hasExactTwoPowDiv_sq_iff.mpr hadj
      -- Factor out `(tutteMat G w).det = 2 ^ (2 W*) * d_odd` to deduce the valuation of the minor.
      rcases hdet_spec.1.1 with ⟨d, hd⟩
      have hd_odd : ¬ ((2 : ℤ) ∣ d) := by
        intro h2d; apply hdet_spec.1.2
        rw [hd, pow_succ]; exact mul_dvd_mul_left _ h2d
      let K := 2 * genMatchWeight w Mstar
      have hneK : (2 : ℤ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
      constructor
      · have h1 : (2 : ℤ) ^ (K + K) ∣ (2 : ℤ) ^ K * (d * ((2 : ℤ) ^ (2 * w u v) *
            (tutteSubmatrix G w u v).det)) := by
          have hEq : (2 : ℤ) ^ K * (d * ((2 : ℤ) ^ (2 * w u v) * (tutteSubmatrix G w u v).det)) =
              (tutteMat G w).det * ((2 : ℤ) ^ (2 * w u v) * (tutteSubmatrix G w u v).det) := by
            rw [hd]; ring
          rw [hEq, show K + K = 2 * K by omega]
          exact hsq.1
        rw [pow_add] at h1
        have h2 : (2 : ℤ) ^ K ∣ d * ((2 : ℤ) ^ (2 * w u v) * (tutteSubmatrix G w u v).det) :=
          (mul_dvd_mul_iff_left hneK).mp h1
        -- Since `d` is odd, `2 ^ K ∣ d * y → 2 ^ K ∣ y` by induction on `K`.
        have hodd_cancel : ∀ (r : ℕ) (y : ℤ), (2 : ℤ) ^ r ∣ d * y → (2 : ℤ) ^ r ∣ y := by
          intro r
          induction r with
          | zero => intro y _; simp
          | succ r ih =>
            intro y hy
            have h2dy : (2 : ℤ) ∣ d * y :=
              dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) hy
            have h2y : (2 : ℤ) ∣ y := by
              rcases two_dvd_mul_int h2dy with h2d | h2y
              · exact (hd_odd h2d).elim
              · exact h2y
            rcases h2y with ⟨z, rfl⟩
            have hz : (2 : ℤ) ^ r ∣ d * z := by
              have hEq : d * (2 * z) = 2 * (d * z) := by ring
              rw [hEq, pow_succ, mul_comm ((2 : ℤ) ^ r) 2] at hy
              exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hy
            rcases ih z hz with ⟨q, rfl⟩
            refine ⟨q, ?_⟩; rw [pow_succ]; ring
        exact hodd_cancel K _ h2
      · intro hdvd_succ
        apply hsq.2
        rcases hdvd_succ with ⟨q, hq⟩
        refine ⟨d * q, ?_⟩
        rw [hd, hq, show 2 * K + 1 = K + (K + 1) by omega, pow_add]
        ring
  refine ⟨hpart1, ?_⟩
  constructor
  · intro hMuv
    have hle : w u v ≤ 2 * genMatchWeight w Mstar := by
      have h1 : w u (Mstar u) ≤ doubleWeight w Mstar :=
        Finset.single_le_sum (f := fun r => w r (Mstar r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      rw [hMuv, doubleWeight_eq_two_mul_genMatchWeight hw huniq.1] at h1
      exact h1
    refine ⟨hle, ?_⟩
    have hv := hpart1.mp hMuv
    have hadd : 2 * genMatchWeight w Mstar - w u v + w u v = 2 * genMatchWeight w Mstar :=
      Nat.sub_add_cancel hle
    rw [← hadd] at hv
    exact hasExactTwoPowDiv_mul_pow2.mp hv
  · rintro ⟨hle, hv⟩
    apply hpart1.mpr
    have hadd : 2 * genMatchWeight w Mstar - w u v + w u v = 2 * genMatchWeight w Mstar :=
      Nat.sub_add_cancel hle
    rw [← hadd]
    exact hasExactTwoPowDiv_mul_pow2.mpr hv

end PNP.MVV87EdmondsTutteAdjugate
