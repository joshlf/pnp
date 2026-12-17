/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BogomolovFM14GaleEvennessAndCyclicCore
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
/-!
# Graph Degree Distributions, `k`-Star Densities, and Cyclic Equivalence (`Rauh17`)

Formalizes Sections 1–3 (up to Theorem 5), Theorem 3, and the polyhedral bridge of Johannes Rauh,
*"The Polytope of `k`-star Densities"*, *The Electronic Journal of Combinatorics* **24**(1) (2017),
`#P1.4`, pp. 1–21 (`doi:10.37236/4471`), strictly over exact `ℚ` / `ℤ` / `ℕ` (zero black boxes):

1. **Simple Graphs & `k`-Star Densities (`Section 1`):** `fallingFact`, `kStarDensity`, `kStarVec`,
   `degDist`, `starMat`, `starCol` (`n^d`), `starPairPt` (`n^{d,d'}`), Eq. (1), and polytopes `D_N`,
   `P_{k;N}`, `P̃_{k;N}`, `P̃_{k;N;even}`.
2. **Constructive Realizability (`Section 3`):** Explicit Harary circulant (`hararyGraph`) and
   antipodal matching-deletion (`almostRegGraph`) simple graphs, plus odd-`N` parity bound.
3. **Repaired `Eq. (4)`, Repaired `Proposition 4`, and `Theorem 5` (`Section 3`):** Exact Minkowski
   sum `D_N = ((N-1)/N) Δ_{N-1} + (1/N) Δ_{N-1,even}` (refuting `(1/N)+(1/N)`), rescaled bijection
   `D_{2m+1} ≅ Δ_m × Δ_m`, and `Theorem 5` H-rep, vertices, `N + 1` facets, and `N = 1` guard.
4. **Stirling Equivalence (`Theorem 3`) and Polyhedral Bridge (`Section 2`):** `stirlingS1`,
   `thm3_kStarRelax_affEquiv_cyclicPoly` onto `BogomolovFM14.cyclicPoly`, and extremality helpers.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.Rauh17GraphDegreePolytopeCore

open Polynomial
open PNP.RationalPolyhedronBitSizeCore
open PNP.FMP18TwoLevelConfigAndSimplicialCore
open PNP.Pashkovich14SymExtensionStructCore
open PNP.BogomolovFM14GaleEvennessAndCyclicCore
/-- **Divide a finite sum of rationals by a scalar.** -/
theorem sum_div_eq {α : Type*} (s : Finset α) (f : α → ℚ) (c : ℚ) : (∑ a ∈ s, f a) / c = ∑ a ∈ s, f a / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-! ## Section 1: Falling Factorials, Simple Graphs, and `k`-Star Densities -/

section FallingFactorialsAndGraphs
/-- **Falling factorial `[x]_j = x (x - 1) ⋯ (x - j + 1)` over `ℚ`.** -/
def fallingFact (x : ℚ) (j : ℕ) : ℚ := ∏ r ∈ Finset.range j, (x - (r : ℚ))
/-- **Zero-order falling factorial equals `1`.** -/
@[simp] theorem fallingFact_zero (x : ℚ) : fallingFact x 0 = 1 := by simp [fallingFact]
/-- **First-order falling factorial equals `x`.** -/
@[simp] theorem fallingFact_one (x : ℚ) : fallingFact x 1 = x := by simp [fallingFact]
/-- **Successor recurrence `[x]_{j+1} = [x]_j · (x - j)`.** -/
theorem fallingFact_succ (x : ℚ) (j : ℕ) : fallingFact x (j + 1) = fallingFact x j * (x - (j : ℚ)) := by
  simp [fallingFact, Finset.prod_range_succ]
/-- **Leading-factor recurrence `[x]_{j+1} = x · [x - 1]_j`.** -/
theorem fallingFact_succ_left (x : ℚ) (j : ℕ) : fallingFact x (j + 1) = x * fallingFact (x - 1) j := by
  unfold fallingFact; rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]; rw [mul_comm]
  congr 1; exact Finset.prod_congr rfl fun _ _ => by ring
/-- **Agreement of `fallingFact` on natural numbers with `Nat.descFactorial`.** -/
theorem fallingFact_natCast (d j : ℕ) : fallingFact (d : ℚ) j = (Nat.descFactorial d j : ℚ) := by
  induction j with
  | zero => simp [fallingFact]
  | succ j ih =>
    rw [fallingFact_succ, ih, Nat.descFactorial_succ]
    by_cases h : j ≤ d
    · rw [Nat.cast_mul, Nat.cast_sub h]; ring
    · have hlt : d < j := Nat.lt_of_not_ge h
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.sub_eq_zero_of_le (le_of_lt hlt)]
/-- **Positivity of `[d]_j` whenever `j ≤ d`.** -/
theorem fallingFact_pos_of_le {d j : ℕ} (h : j ≤ d) : 0 < fallingFact (d : ℚ) j :=
  Finset.prod_pos fun r hr => by
    have : (r : ℚ) < (d : ℚ) := Nat.cast_lt.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr) h); linarith
/-- **Nonnegativity of `[d]_j` for all natural numbers `d, j`.** -/
theorem fallingFact_nonneg (d j : ℕ) : 0 ≤ fallingFact (d : ℚ) j := by
  rw [fallingFact_natCast]; exact Nat.cast_nonneg _
/-- **Monotonicity of `[d]_j` in `d : ℕ`.** -/
theorem fallingFact_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (j : ℕ) : fallingFact (d₁ : ℚ) j ≤ fallingFact (d₂ : ℚ) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j + 1 ≤ d₁
    · rw [fallingFact_succ, fallingFact_succ]
      have h1 : (j : ℚ) ≤ (d₁ : ℚ) := Nat.cast_le.mpr (by omega)
      have h2 : (d₁ : ℚ) ≤ (d₂ : ℚ) := Nat.cast_le.mpr h
      exact mul_le_mul ih (by linarith) (by linarith) (fallingFact_nonneg d₂ j)
    · rw [fallingFact_natCast, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      exact fallingFact_nonneg d₂ (j + 1)
/-- **Vanishing of `[d]_j` whenever `d < j`.** -/
theorem fallingFact_eq_zero_of_lt {d j : ℕ} (h : d < j) : fallingFact (d : ℚ) j = 0 := by
  rw [fallingFact_natCast, Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero]
/-- **Zero-denominator guard witness: `[N - 1]_k = 0` whenever `N ≤ k` (`1 ≤ N`).** -/
theorem fallingFact_pred_eq_zero_of_le {k N : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) :
    fallingFact ((N - 1 : ℕ) : ℚ) k = 0 := fallingFact_eq_zero_of_lt (by omega)
/-- **Relation between `fallingFact` and binomial coefficients on `ℕ`.** -/
theorem fallingFact_eq_factorial_mul_choose (d j : ℕ) :
    fallingFact (d : ℚ) j = (Nat.factorial j : ℚ) * (d.choose j : ℚ) := by
  rw [fallingFact_natCast, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]
/-- **Degree of a node `x` in a finite simple graph `G` on `Fin N`.** -/
def nodeDegree {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (x : Fin N) : ℕ :=
  (Finset.univ.filter fun y : Fin N => G.Adj x y).card
/-- **Every node degree in a simple graph on `N` nodes is strictly less than `N`.** -/
theorem nodeDegree_lt {N : ℕ} (hN : 1 ≤ N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin N) : nodeDegree G x < N := by
  have hle : nodeDegree G x ≤ (Finset.univ.erase x).card := Finset.card_le_card fun y hy => by
    rw [Finset.mem_filter] at hy; rw [Finset.mem_erase]
    exact ⟨fun hxy => G.loopless.irrefl x (hxy ▸ hy.2), Finset.mem_univ y⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hle; omega
/-- **Number of `j`-stars `N_j(G) = ∑_x C(d_x, j)` in a simple graph `G`.** -/
def kStarCount {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (j : ℕ) : ℕ :=
  ∑ x : Fin N, (nodeDegree G x).choose j
/-- **`j`-star density `n_j(G) = (1 / (N [N - 1]_j)) ∑_x [d_x]_j`.** -/
def kStarDensity {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (j : ℕ) : ℚ :=
  (∑ x : Fin N, fallingFact (nodeDegree G x : ℚ) j) / ((N : ℚ) * fallingFact ((N - 1 : ℕ) : ℚ) j)
/-- **Identity relating `kStarCount` and `kStarDensity` (`Section 1`).** -/
theorem kStarDensity_eq_count {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (j : ℕ) :
    kStarDensity G j = (kStarCount G j : ℚ) / ((N : ℚ) * ((N - 1).choose j : ℚ)) := by
  unfold kStarDensity kStarCount; rw [Nat.cast_sum]
  have hnum : (∑ x : Fin N, fallingFact (nodeDegree G x : ℚ) j) =
      (Nat.factorial j : ℚ) * ∑ x : Fin N, ((nodeDegree G x).choose j : ℚ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => fallingFact_eq_factorial_mul_choose _ j
  have hden : (N : ℚ) * fallingFact ((N - 1 : ℕ) : ℚ) j =
      (Nat.factorial j : ℚ) * ((N : ℚ) * ((N - 1).choose j : ℚ)) := by
    rw [fallingFact_eq_factorial_mul_choose]; ring
  rw [hnum, hden]; exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
/-- **Vector `n⃗_k(G) = (n_1(G), ..., n_k(G)) ∈ ℚ^k` of `i`-star densities.** -/
def kStarVec (k : ℕ) {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : Fin k → ℚ :=
  fun i => kStarDensity G (i.val + 1)
/-- **Degree distribution `p(G) ∈ ℚ^N` with `p_d = |{x : d_x = d}| / N`.** -/
def degDist {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : Fin N → ℚ :=
  fun d => ((Finset.univ.filter fun x : Fin N => nodeDegree G x = d.val).card : ℚ) / (N : ℚ)
/-- **The `k × N` falling-factorial density matrix `D_{i,d} = [d]_{i+1} / [N - 1]_{i+1}`.** -/
def starMat (k N : ℕ) : Matrix (Fin k) (Fin N) ℚ :=
  fun i d => fallingFact (d.val : ℚ) (i.val + 1) / fallingFact ((N - 1 : ℕ) : ℚ) (i.val + 1)
/-- **The `d`-th column `n^d` of `D` (`starMat k N`).** -/
def starCol (k N : ℕ) (d : Fin N) : Fin k → ℚ := fun i => starMat k N i d
/-- **Standard basis distribution `δ^d ∈ ℚ^N` concentrated at degree `d`.** -/
def deltaPt (N : ℕ) (d : Fin N) : Fin N → ℚ := fun i => if i = d then 1 else 0
/-- **Almost-regular degree distribution `δ^{d,d'} = ((N-1)/N) δ^d + (1/N) δ^{d'}`.** -/
def deltaPairPt (N : ℕ) (d d' : Fin N) : Fin N → ℚ :=
  (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • deltaPt N d + (1 / (N : ℚ)) • deltaPt N d'
/-- **Image point `n^{d,d'} = D δ^{d,d'} = ((N-1)/N) n^d + (1/N) n^{d'}`.** -/
def starPairPt (k N : ℕ) (d d' : Fin N) : Fin k → ℚ :=
  (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • starCol k N d + (1 / (N : ℚ)) • starCol k N d'
/-- **`D *ᵥ δ^d = n^d`.** -/
theorem starMat_mulVec_deltaPt (k N : ℕ) (d : Fin N) : starMat k N *ᵥ deltaPt N d = starCol k N d := by
  ext i; simp [Matrix.mulVec, dotProduct, deltaPt, starCol]
/-- **`D *ᵥ δ^{d,d'} = n^{d,d'}`.** -/
theorem starMat_mulVec_deltaPairPt (k N : ℕ) (d d' : Fin N) :
    starMat k N *ᵥ deltaPairPt N d d' = starPairPt k N d d' := by
  unfold deltaPairPt starPairPt
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, starMat_mulVec_deltaPt, starMat_mulVec_deltaPt]
/-- **Equation (1): `D *ᵥ p(G) = n⃗_k(G)` for every simple graph `G` on `N ≥ 1` nodes.** -/
theorem starMat_mulVec_degDist {k N : ℕ} (hN : 1 ≤ N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    starMat k N *ᵥ degDist G = kStarVec k G := by
  ext i; simp only [Matrix.mulVec, dotProduct, starMat, degDist, kStarVec, kStarDensity]
  have hfiber : ∑ x : Fin N, fallingFact (nodeDegree G x : ℚ) (i.val + 1) = ∑ d : Fin N,
      ((Finset.univ.filter fun x : Fin N => nodeDegree G x = d.val).card : ℚ) *
        fallingFact (d.val : ℚ) (i.val + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin N =>
      (⟨nodeDegree G x, nodeDegree_lt hN G x⟩ : Fin N)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hfilt : (Finset.univ.filter fun x : Fin N => (⟨nodeDegree G x, nodeDegree_lt hN G x⟩ : Fin N) = d) =
        (Finset.univ.filter fun x : Fin N => nodeDegree G x = d.val) := by ext x; simp [Fin.ext_iff]
    rw [hfilt]; trans ∑ _x ∈ (Finset.univ.filter fun x : Fin N => nodeDegree G x = d.val),
        fallingFact (d.val : ℚ) (i.val + 1)
    · exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    · rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber, sum_div_eq]; exact Finset.sum_congr rfl fun _ _ => by ring
/-- **Graphical degree distribution predicate on `Fin N`.** -/
def IsGraphicalDist (N : ℕ) (p : Fin N → ℚ) : Prop :=
  ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), degDist G = p
/-- **Polytope `D_N` of graphical degree distributions on `N` nodes.** -/
def degPolytope (N : ℕ) : Set (Fin N → ℚ) := convexHull ℚ {p | IsGraphicalDist N p}
/-- **`k`-star density polytope `P_{k;N} = conv{n⃗_k(G) : G graph on N nodes}`.** -/
def kStarPolytope (k N : ℕ) : Set (Fin k → ℚ) :=
  convexHull ℚ {v | ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), kStarVec k G = v}
/-- **Cyclic relaxation `P̃_{k;N} = conv{n^0, ..., n^{N-1}}` (convex hull of columns of `D`).** -/
def kStarRelaxPolytope (k N : ℕ) : Set (Fin k → ℚ) := convexHull ℚ (Set.range (starCol k N))
/-- **Even-degree cyclic subpolytope `P̃_{k;N;even} = conv{n^d : Even d}`.** -/
def kStarEvenPolytope (k N : ℕ) : Set (Fin k → ℚ) := convexHull ℚ {v | ∃ d : Fin N, Even d.val ∧ starCol k N d = v}
/-- **Projection identity `P_{k;N} = D '' D_N` for all `N ≥ 1`.** -/
theorem kStarPolytope_eq_image_degPolytope {k N : ℕ} (hN : 1 ≤ N) :
    kStarPolytope k N = (fun p => starMat k N *ᵥ p) '' degPolytope N := by
  let L : (Fin N → ℚ) →ₗ[ℚ] (Fin k → ℚ) := Matrix.mulVecLin (starMat k N)
  change kStarPolytope k N = L '' convexHull ℚ {p | IsGraphicalDist N p}
  rw [LinearMap.image_convexHull L]; unfold kStarPolytope; congr 1; ext v
  exact ⟨fun ⟨G, i, h⟩ => ⟨degDist G, ⟨G, i, rfl⟩, h ▸ starMat_mulVec_degDist hN G⟩,
         fun ⟨_, ⟨G, i, rfl⟩, h⟩ => ⟨G, i, (starMat_mulVec_degDist hN G).symm.trans h⟩⟩
/-- **Probability simplex `Δ_{N-1} = {p : p ≥ 0, ∑ p = 1}` in `ℚ^N`.** -/
def probSimplex (N : ℕ) : Set (Fin N → ℚ) := {p | (∀ d, 0 ≤ p d) ∧ ∑ d, p d = 1}
/-- **Even-degree face `Δ_{N-1,even} ⊆ Δ_{N-1}` supported on even indices.** -/
def evenProbSimplex (N : ℕ) : Set (Fin N → ℚ) := {p ∈ probSimplex N | ∀ d : Fin N, Odd d.val → p d = 0}
/-- **Every graphical degree distribution lies in the probability simplex `Δ_{N-1}`.** -/
theorem degDist_mem_probSimplex {N : ℕ} (hN : 1 ≤ N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : degDist G ∈ probSimplex N := by
  refine ⟨fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩; unfold degDist; rw [← sum_div_eq]
  have hsum : (∑ d : Fin N, (Finset.univ.filter fun x : Fin N => nodeDegree G x = d.val).card) = N := by
    have hcard := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin N)))
      (f := fun x : Fin N => (⟨nodeDegree G x, nodeDegree_lt hN G x⟩ : Fin N))
      (fun _ _ => Finset.mem_univ _)
    calc _ = ∑ d : Fin N, (Finset.univ.filter fun x : Fin N =>
            (⟨nodeDegree G x, nodeDegree_lt hN G x⟩ : Fin N) = d).card :=
          Finset.sum_congr rfl fun _ _ => by congr 1; ext x; simp [Fin.ext_iff]
      _ = (Finset.univ : Finset (Fin N)).card := hcard.symm
      _ = N := by simp
  rw [← Nat.cast_sum, hsum, div_self (Nat.cast_ne_zero.mpr (by omega))]
/-- **`probSimplex N` equals the convex hull of the standard basis vectors `{δ^d}`.** -/
theorem probSimplex_eq_convexHull_deltaPt (N : ℕ) : probSimplex N = convexHull ℚ (Set.range (deltaPt N)) := by
  ext p; constructor
  · rintro ⟨hnn, hsum⟩
    have hmem := Finset.centerMass_mem_convexHull Finset.univ (fun d _ => hnn d) (by linarith)
      (fun d _ => Set.mem_range_self (f := deltaPt N) d)
    have heq : Finset.univ.centerMass p (deltaPt N) = p := by
      ext i; simp only [Finset.centerMass, hsum, inv_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, deltaPt]
      rw [Finset.sum_eq_single i (fun _ _ hdi => by simp [Ne.symm hdi])
        (fun hi => absurd (Finset.mem_univ i) hi)]; simp
    rwa [heq] at hmem
  · intro hp
    have hconv : Convex ℚ (probSimplex N) := fun x hx y hy a b ha hb hab =>
      ⟨fun d => add_nonneg (mul_nonneg ha (hx.1 d)) (mul_nonneg hb (hy.1 d)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2, hy.2, mul_one]; exact hab⟩
    exact convexHull_min (by rintro _ ⟨d, rfl⟩; exact
      ⟨fun _ => by unfold deltaPt; split_ifs <;> norm_num, by simp [deltaPt]⟩) hconv hp
/-- **`D_N ⊆ Δ_{N-1}` for all `N ≥ 1`.** -/
theorem degPolytope_subset_probSimplex {N : ℕ} (hN : 1 ≤ N) : degPolytope N ⊆ probSimplex N := by
  rw [probSimplex_eq_convexHull_deltaPt]
  exact convexHull_min (by rintro _ ⟨G, _, rfl⟩; rw [← probSimplex_eq_convexHull_deltaPt]
                           exact degDist_mem_probSimplex hN G) (convex_convexHull ℚ _)
/-- **`P_{k;N} ⊆ P̃_{k;N}` for all `N ≥ 1`.** -/
theorem kStarPolytope_subset_relax {k N : ℕ} (hN : 1 ≤ N) : kStarPolytope k N ⊆ kStarRelaxPolytope k N := by
  rw [kStarPolytope_eq_image_degPolytope hN]; rintro _ ⟨p, hp, rfl⟩
  let L : (Fin N → ℚ) →ₗ[ℚ] (Fin k → ℚ) := Matrix.mulVecLin (starMat k N)
  have hmem : L p ∈ L '' convexHull ℚ (Set.range (deltaPt N)) :=
    ⟨p, (probSimplex_eq_convexHull_deltaPt N) ▸ degPolytope_subset_probSimplex hN hp, rfl⟩
  rw [LinearMap.image_convexHull] at hmem
  have hrange : L '' Set.range (deltaPt N) = Set.range (starCol k N) := by
    ext v; exact ⟨fun ⟨_, ⟨d, rfl⟩, h⟩ => ⟨d, h ▸ (starMat_mulVec_deltaPt k N d).symm⟩,
                  fun ⟨d, h⟩ => ⟨deltaPt N d, ⟨d, rfl⟩, (starMat_mulVec_deltaPt k N d).trans h⟩⟩
  rwa [hrange] at hmem
/-- **Every `k`-star density satisfies `0 ≤ n_j(G) ≤ 1` when `j < N`.** -/
theorem kStarDensity_bounds {N j : ℕ} (hN : 1 ≤ N) (hj : j < N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    0 ≤ kStarDensity G j ∧ kStarDensity G j ≤ 1 := by
  have hden : 0 < (N : ℚ) * fallingFact ((N - 1 : ℕ) : ℚ) j :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (fallingFact_pos_of_le (by omega))
  unfold kStarDensity
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => fallingFact_nonneg _ _) (le_of_lt hden), (div_le_one hden).mpr ?_⟩
  calc ∑ x : Fin N, fallingFact (nodeDegree G x : ℚ) j
      ≤ ∑ _x : Fin N, fallingFact ((N - 1 : ℕ) : ℚ) j :=
        Finset.sum_le_sum fun x _ => fallingFact_mono (Nat.le_sub_one_of_lt (nodeDegree_lt hN G x)) j
    _ = (N : ℚ) * fallingFact ((N - 1 : ℕ) : ℚ) j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end FallingFactorialsAndGraphs
/-! ## Section 2: Constructive Harary Circulant & Matching-Deletion Realizability (`0`-BB) -/
section ConstructiveGraphRealizability
/-- **Cyclic distance on `ℤ / N ℤ` between `x, y : Fin N`.** -/
def circDist {N : ℕ} (x y : Fin N) : ℕ :=
  min ((x.val + N - y.val) % N) ((y.val + N - x.val) % N)
/-- **Symmetry of cyclic distance.** -/
theorem circDist_comm {N : ℕ} (x y : Fin N) : circDist x y = circDist y x := min_comm _ _
/-- **Cyclic distance to oneself is zero.** -/
theorem circDist_self {N : ℕ} (x : Fin N) : circDist x x = 0 := by simp [circDist]
/-- **Cyclic shift on `Fin N` by offset `s`.** -/
def circShift {N : ℕ} (hN : 1 ≤ N) (x : Fin N) (s : ℕ) : Fin N :=
  ⟨(x.val + s) % N, Nat.mod_lt _ (by omega)⟩
private theorem add_sub_mod_cancel {N a s : ℕ} (ha : a < N) (hs : s < N) : ((a + s) % N + N - a) % N = s := by
  by_cases h : a + s < N
  · rw [Nat.mod_eq_of_lt h, show a + s + N - a = s + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hs]
  · have hge : N ≤ a + s := Nat.le_of_not_lt h
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : a + s - N < N),
      show a + s - N + N - a = s by omega, Nat.mod_eq_of_lt hs]
private theorem shift_mod_cancel {N a b : ℕ} (ha : a < N) (hb : b < N) : (a + (b + N - a) % N) % N = b := by
  by_cases h : a ≤ b
  · rw [show b + N - a = (b - a) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : b - a < N), show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b + N - a < N),
      show a + (b + N - a) = b + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
/-- **Cyclic distance from `x` to `circShift hN x s` equals `min s (N - s)` for `s < N`.** -/
theorem circDist_circShift {N : ℕ} (hN : 1 ≤ N) (x : Fin N) {s : ℕ} (hs : s < N) :
    circDist x (circShift hN x s) = min s (N - s) := by
  unfold circDist circShift; dsimp only; rw [add_sub_mod_cancel x.isLt hs]
  by_cases hs0 : s = 0
  · subst hs0; simp [Nat.mod_eq_of_lt x.isLt]
  · have h2 : (x.val + N - (x.val + s) % N) % N = N - s := by
      by_cases hxs : x.val + s < N
      · rw [Nat.mod_eq_of_lt hxs, show x.val + N - (x.val + s) = N - s by omega,
          Nat.mod_eq_of_lt (by omega)]
      · have hge : N ≤ x.val + s := Nat.le_of_not_lt hxs
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : x.val + s - N < N),
          show x.val + N - (x.val + s - N) = (N - s) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [h2, min_comm]
/-- **Harary circulant adjacency relation for degree `d` on `N` nodes.** -/
def hararyAdj (N d : ℕ) (x y : Fin N) : Prop := (1 ≤ circDist x y ∧ circDist x y ≤ d / 2) ∨
    (Odd d ∧ Even N ∧ circDist x y = N / 2 ∧ 1 ≤ N / 2)
/-- **Decidability of `hararyAdj`.** -/
instance hararyAdjDecidable (N d : ℕ) : DecidableRel (hararyAdj N d) := fun _ _ => by
  unfold hararyAdj; infer_instance
/-- **Constructive Harary circulant simple graph on `Fin N`.** -/
def hararyGraph (N d : ℕ) : SimpleGraph (Fin N) where
  Adj := hararyAdj N d
  symm := ⟨fun _ _ h => by unfold hararyAdj at h ⊢; rwa [circDist_comm]⟩
  loopless := ⟨fun x h => by unfold hararyAdj at h; rw [circDist_self] at h; omega⟩
/-- **Decidability instance for `hararyGraph`.** -/
instance hararyGraphDecidable (N d : ℕ) : DecidableRel (hararyGraph N d).Adj := hararyAdjDecidable N d
/-- **The Harary circulant graph is `d`-regular whenever `d < N` and (`Even N ∨ Even d`).** -/
theorem hararyGraph_nodeDegree {N d : ℕ} (hN : 2 ≤ N) (hdN : d < N)
    (hpar : Even N ∨ Even d) (x : Fin N) : nodeDegree (hararyGraph N d) x = d := by
  have hN1 : 1 ≤ N := by omega
  let S_even : Finset ℕ := (Finset.Icc 1 (d / 2)) ∪ (Finset.Icc (N - d / 2) (N - 1))
  let S : Finset ℕ := if Odd d then insert (N / 2) S_even else S_even
  have hS_lt : ∀ t ∈ S, t < N := fun t ht => by
    by_cases hodd : Odd d <;> (simp only [S, hodd, ↓reduceIte, Finset.mem_insert, S_even,
      Finset.mem_union, Finset.mem_Icc] at ht; omega)
  have hbij : Finset.univ.filter (fun y : Fin N => (hararyGraph N d).Adj x y) =
      S.image (fun s => circShift hN1 x s) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    let s := (y.val + N - x.val) % N
    have hshift_y : circShift hN1 x s = y := Fin.ext (shift_mod_cancel x.isLt y.isLt); constructor
    · intro hadj; refine ⟨s, ?_, hshift_y⟩
      have hdist_s : circDist x y = min s (N - s) := by
        rw [← hshift_y]; exact circDist_circShift hN1 x (Nat.mod_lt _ (by omega))
      have hadj' : (1 ≤ min s (N - s) ∧ min s (N - s) ≤ d / 2) ∨
          (Odd d ∧ Even N ∧ min s (N - s) = N / 2 ∧ 1 ≤ N / 2) := by simpa [hararyGraph, hararyAdj, hdist_s] using hadj
      by_cases hodd : Odd d
      · simp only [S, hodd, ↓reduceIte, Finset.mem_insert, S_even, Finset.mem_union, Finset.mem_Icc]
        exact hadj'.elim (fun _ => Or.inr (by omega)) (fun ⟨_, ⟨m, hm⟩, _, _⟩ => Or.inl (by omega))
      · simp only [S, hodd, ↓reduceIte, S_even, Finset.mem_union, Finset.mem_Icc]
        exact hadj'.elim (fun _ => by omega) (fun ⟨hodd', _⟩ => absurd hodd' hodd)
    · rintro ⟨t, htS, hty⟩
      have hdist_t : circDist x y = min t (N - t) := by rw [← hty]; exact circDist_circShift hN1 x (hS_lt t htS)
      change (1 ≤ circDist x y ∧ circDist x y ≤ d / 2) ∨
        (Odd d ∧ Even N ∧ circDist x y = N / 2 ∧ 1 ≤ N / 2); rw [hdist_t]
      by_cases hodd : Odd d
      · simp only [S, hodd, ↓reduceIte, Finset.mem_insert, S_even, Finset.mem_union, Finset.mem_Icc] at htS
        rcases htS with rfl | h
        · rcases hpar.resolve_right (Nat.not_even_iff_odd.mpr hodd) with ⟨m, hm⟩
          exact Or.inr ⟨hodd, ⟨m, hm⟩, by omega, by omega⟩
        · exact Or.inl (by omega)
      · simp only [S, hodd, ↓reduceIte, S_even, Finset.mem_union, Finset.mem_Icc] at htS; exact Or.inl (by omega)
  unfold nodeDegree
  rw [hbij, Finset.card_image_of_injOn (fun s₁ hs₁ s₂ hs₂ heq => by
    have hmod := congrArg (fun v => (v + N - x.val) % N) (congrArg Fin.val heq); dsimp only [circShift] at hmod
    rwa [add_sub_mod_cancel x.isLt (hS_lt s₁ hs₁), add_sub_mod_cancel x.isLt (hS_lt s₂ hs₂)] at hmod)]
  have hcard_even : S_even.card = 2 * (d / 2) := by
    have hdisj : Disjoint (Finset.Icc 1 (d / 2)) (Finset.Icc (N - d / 2) (N - 1)) :=
      Finset.disjoint_left.mpr fun _ ha hb => by simp only [Finset.mem_Icc] at ha hb; omega
    simp only [S_even, Finset.card_union_of_disjoint hdisj, Nat.card_Icc]; omega
  by_cases hodd : Odd d
  · simp only [S, hodd, ↓reduceIte]; rcases hpar.resolve_right (Nat.not_even_iff_odd.mpr hodd) with ⟨m, hm⟩
    rcases hodd with ⟨r, hr⟩
    rw [Finset.card_insert_of_notMem (by simp only [S_even, Finset.mem_union, Finset.mem_Icc]; omega), hcard_even]
    omega
  · simp only [S, hodd, ↓reduceIte, hcard_even]; rcases Nat.not_odd_iff_even.mp hodd with ⟨r, hr⟩; omega
/-- **Degree distribution of a `d`-regular graph equals `δ^d`.** -/
theorem degDist_of_regular {N : ℕ} (hN : 1 ≤ N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (d : Fin N) (hreg : ∀ x, nodeDegree G x = d.val) : degDist G = deltaPt N d := by
  ext i; unfold degDist deltaPt; split_ifs with h
  · subst h; rw [show (Finset.univ.filter fun x : Fin N => nodeDegree G x = i.val) = Finset.univ by
      ext x; simp [hreg x], Finset.card_univ, Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr (by omega))]
  · rw [show (Finset.univ.filter fun x : Fin N => nodeDegree G x = i.val) = ∅ by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hreg x]
      exact fun heq => h (Fin.ext heq.symm), Finset.card_empty, Nat.cast_zero, zero_div]
/-- **Constructive existence of a `d`-regular graph whenever `N ≥ 2`, `d < N`, and
`Even N ∨ Even d`.** -/
theorem deltaPt_isGraphical {N : ℕ} (hN : 2 ≤ N) (d : Fin N) (hpar : Even N ∨ Even d.val) :
    IsGraphicalDist N (deltaPt N d) :=
  ⟨hararyGraph N d.val, hararyGraphDecidable N d.val, degDist_of_regular (by omega) (hararyGraph N d.val) d
      (hararyGraph_nodeDegree hN d.isLt hpar)⟩
/-- **Adjacency of the almost-regular matching-deletion graph on `N = 2m + 1` nodes.** -/
def almostRegAdj (N d d' : ℕ) (x y : Fin N) : Prop := let m := (N - 1) / 2; let s := d' / 2
  if hx : x.val < N - 1 then if hy : y.val < N - 1 then hararyAdj (N - 1) d ⟨x.val, hx⟩ ⟨y.val, hy⟩ ∧
        ¬ ((x.val < s ∧ y.val = x.val + m) ∨ (y.val < s ∧ x.val = y.val + m))
    else x.val < s ∨ (m ≤ x.val ∧ x.val < m + s)
  else if y.val < N - 1 then y.val < s ∨ (m ≤ y.val ∧ y.val < m + s) else False
/-- **Decidability of `almostRegAdj`.** -/
instance almostRegAdjDecidable (N d d' : ℕ) : DecidableRel (almostRegAdj N d d') := fun _ _ => by
  unfold almostRegAdj; infer_instance
/-- **Constructive almost-regular simple graph realizing `(d, ..., d, d')` for odd `N ≥ 3`,
odd `d < N`, and even `d' < N`.** -/
def almostRegGraph (N d d' : ℕ) : SimpleGraph (Fin N) where
  Adj := almostRegAdj N d d'
  symm := ⟨fun x y h => by
    unfold almostRegAdj at h ⊢; by_cases hx : x.val < N - 1 <;> by_cases hy : y.val < N - 1 <;>
      simp only [hx, hy, ↓reduceDIte, ↓reduceIte] at h ⊢
    exact ⟨(hararyGraph (N - 1) d).symm.symm _ _ h.1, fun hd => h.2 hd.symm⟩; exact h; exact h⟩
  loopless := ⟨fun x h => by
    unfold almostRegAdj at h; by_cases hx : x.val < N - 1 <;> simp only [hx, ↓reduceDIte, ↓reduceIte] at h
    · exact (hararyGraph (N - 1) d).loopless.irrefl ⟨x.val, hx⟩ h.1⟩
/-- **Decidability instance for `almostRegGraph`.** -/
instance almostRegGraphDecidable (N d d' : ℕ) : DecidableRel (almostRegGraph N d d').Adj := almostRegAdjDecidable N d d'
/-- **Degree verification for `almostRegGraph`: node `N - 1` has degree `d'` and all other
`N - 1` nodes have degree `d`.** -/
theorem almostRegGraph_nodeDegree {N d d' : ℕ} (hN : 3 ≤ N) (hNodd : Odd N)
    (hdN : d < N) (hdodd : Odd d) (hd'N : d' < N) (hd'even : Even d') (x : Fin N) :
    nodeDegree (almostRegGraph N d d') x = if x.val < N - 1 then d else d' := by
  rcases hNodd with ⟨m, hm⟩; rcases hd'even with ⟨s, hs⟩
  have hdivN : (N - 1) / 2 = m := by omega
  have hdivd' : d' / 2 = s := by omega
  have hdM : d < N - 1 := by rcases hdodd with ⟨r, hr⟩; omega
  have hMev : Even (N - 1) := ⟨m, by omega⟩
  let last : Fin N := ⟨N - 1, by omega⟩; let lift : Fin (N - 1) → Fin N := fun y => ⟨y.val, by omega⟩
  have hlift_inj : Function.Injective lift := fun _ _ h => Fin.ext (by have hv := congrArg Fin.val h; exact hv)
  by_cases hx : x.val < N - 1
  · simp only [hx, ↓reduceIte]; let x' : Fin (N - 1) := ⟨x.val, hx⟩
    let Hnbrs : Finset (Fin N) :=
      (Finset.univ.filter fun y : Fin (N - 1) => (hararyGraph (N - 1) d).Adj x' y).image lift
    have hHcard : Hnbrs.card = d := by
      rw [Finset.card_image_of_injective _ hlift_inj]; exact hararyGraph_nodeDegree (by omega) hdM (Or.inl hMev) x'
    by_cases hmatch : x.val < s ∨ (m ≤ x.val ∧ x.val < m + s)
    · let partnerVal : ℕ := if x.val < s then x.val + m else x.val - m
      have hp_lt : partnerVal < N - 1 := by dsimp only [partnerVal]; split_ifs <;> omega
      let partner : Fin N := ⟨partnerVal, by omega⟩
      have hpartner_mem : partner ∈ Hnbrs := by
        simp only [Hnbrs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨partnerVal, hp_lt⟩, Or.inr ⟨hdodd, hMev, ?_, by omega⟩, rfl⟩
        have hp_shift : (⟨partnerVal, hp_lt⟩ : Fin (N - 1)) = circShift (by omega : 1 ≤ N - 1) x' m := Fin.ext (by
          dsimp only [circShift, x', partnerVal]; split_ifs with hxs
          · rw [Nat.mod_eq_of_lt (by omega)]
          · rw [Nat.mod_eq_sub_mod (by omega : N - 1 ≤ x.val + m), Nat.mod_eq_of_lt (by omega)]; omega)
        rw [hp_shift, circDist_circShift (by omega) x' (by omega : m < N - 1), hdivN]; omega
      have hlast_notmem : last ∉ Hnbrs := by
        simp only [Hnbrs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro _ _ heq; have := congrArg Fin.val heq; dsimp only [lift, last] at this; omega
      have hset : (Finset.univ.filter fun y : Fin N => (almostRegGraph N d d').Adj x y) =
          insert last (Hnbrs.erase partner) := Finset.ext fun y => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, Hnbrs, Finset.mem_image]
        change almostRegAdj N d d' x y ↔ _; unfold almostRegAdj; simp only [hx, ↓reduceDIte, hdivN, hdivd']
        by_cases hy : y.val < N - 1
        · simp only [hy, ↓reduceDIte, show y ≠ last from fun h => by
            have := congrArg Fin.val h; dsimp [last] at this; omega, false_or]
          refine ⟨fun ⟨hadj, hnotdel⟩ => ⟨fun hyp => hnotdel ?_, ⟨⟨y.val, hy⟩, hadj, Fin.ext rfl⟩⟩,
            fun ⟨hne, ⟨z, hzadj, hzy⟩⟩ =>
              ⟨(Fin.ext (by have hv := congrArg Fin.val hzy; exact hv) : z = ⟨y.val, hy⟩) ▸ hzadj,
               fun hdel => hne (Fin.ext ?_)⟩⟩
          · have hyval : y.val = partnerVal := congrArg Fin.val hyp
            dsimp only [partnerVal] at hyval; split_ifs at hyval with hxs
            exact Or.inl ⟨hxs, hyval⟩; exact Or.inr ⟨by omega, by omega⟩
          · dsimp only [partner, partnerVal]; rcases hdel with ⟨h1, h2⟩ | ⟨h1, h2⟩
            simp only [h1, ↓reduceIte]; exact h2; simp only [show ¬ x.val < s by omega, ↓reduceIte]; omega
        · simp only [hy, ↓reduceDIte]; rw [show y = last from Fin.ext (by dsimp [last]; omega)]; simp [hmatch]
      unfold nodeDegree; rw [hset, Finset.card_insert_of_notMem (fun h => hlast_notmem (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hpartner_mem, hHcard]; rcases hdodd with ⟨r, hr⟩; omega
    · have hset : (Finset.univ.filter fun y : Fin N => (almostRegGraph N d d').Adj x y) = Hnbrs := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hnbrs, Finset.mem_image]
        change almostRegAdj N d d' x y ↔ _; unfold almostRegAdj; simp only [hx, ↓reduceDIte, hdivN, hdivd']
        by_cases hy : y.val < N - 1
        · simp only [hy, ↓reduceDIte]
          have hnotdel : ¬ ((x.val < s ∧ y.val = x.val + m) ∨ (y.val < s ∧ x.val = y.val + m)) := fun hdel =>
            hmatch (hdel.elim (fun ⟨h1, _⟩ => Or.inl h1) (fun ⟨h1, h2⟩ => Or.inr ⟨by omega, by omega⟩))
          exact ⟨fun ⟨hadj, _⟩ => ⟨⟨y.val, hy⟩, hadj, Fin.ext rfl⟩,
            fun ⟨z, hzadj, hzy⟩ =>
              ⟨(Fin.ext (by have hv := congrArg Fin.val hzy; exact hv) : z = ⟨y.val, hy⟩) ▸ hzadj, hnotdel⟩⟩
        · simp only [hy, ↓reduceDIte]; exact ⟨fun h => absurd h hmatch,
            fun ⟨_, _, hzy⟩ => by have := congrArg Fin.val hzy; dsimp [lift] at this; omega⟩
      unfold nodeDegree; rw [hset, hHcard]
  · simp only [hx, ↓reduceIte]; let A : Finset ℕ := (Finset.range s) ∪ (Finset.Ico m (m + s))
    have hset : (Finset.univ.filter fun y : Fin N => (almostRegGraph N d d').Adj x y) =
        A.attach.image (fun a => ⟨a.val, by
          have ha := a.property; simp only [A, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ha; omega⟩) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      change almostRegAdj N d d' x y ↔ _; unfold almostRegAdj; simp only [hx, ↓reduceDIte, hdivN, hdivd']
      by_cases hy : y.val < N - 1
      · simp only [hy, ↓reduceIte]
        exact ⟨fun h => ⟨y.val, by simpa [A] using h, Fin.ext rfl⟩,
          fun ⟨a, ha, hay⟩ => by
            have hya : a = y.val := congrArg Fin.val hay
            simp only [A, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ha; rwa [← hya]⟩
      · simp only [hy, ↓reduceIte, false_iff, not_exists]; intro a ha hay
        have hya : a = y.val := congrArg Fin.val hay; simp [A] at ha; omega
    unfold nodeDegree
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr fun a ha hb => by simp at ha hb; omega),
      Finset.card_range, Nat.card_Ico]; omega
/-- **Constructive realizability of `δ^{d,d'}` for every odd `N ≥ 3`, odd `d < N`,
even `d' < N` (zero Erdős–Gallai black box).** -/
theorem deltaPairPt_isGraphical {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N)
    (d d' : Fin N) (hdodd : Odd d.val) (hd'even : Even d'.val) :
    IsGraphicalDist N (deltaPairPt N d d') := by
  refine ⟨almostRegGraph N d.val d'.val, almostRegGraphDecidable N d.val d'.val, ?_⟩
  ext i; unfold degDist deltaPairPt deltaPt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdd' : d ≠ d' := fun h => (Nat.not_even_iff_odd.mpr (congrArg Fin.val h ▸ hdodd)) hd'even
  have hdeg := fun x => almostRegGraph_nodeDegree hN hNodd d.isLt hdodd d'.isLt hd'even x
  by_cases hid : i = d
  · subst hid; simp only [↓reduceIte, hdd', mul_one, mul_zero, add_zero]
    have hfilt : (Finset.univ.filter fun x : Fin N =>
        nodeDegree (almostRegGraph N i.val d'.val) x = i.val) = Finset.univ.erase ⟨N - 1, by omega⟩ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hdeg x]
      exact ⟨fun h => ⟨fun heq => by
          have hxv : x.val = N - 1 := congrArg Fin.val heq
          simp only [show ¬ x.val < N - 1 by omega, ↓reduceIte] at h; exact hdd' (Fin.ext h.symm),
        trivial⟩,
        fun ⟨h, _⟩ => by
          have hx : x.val < N - 1 := by have := x.isLt; have hne' : x.val ≠ N - 1 := fun hv => h (Fin.ext hv); omega
          simp only [hx, ↓reduceIte]⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  · by_cases hid' : i = d'
    · subst hid'; simp only [hid, ↓reduceIte, mul_zero, zero_add, mul_one]
      have hfilt : (Finset.univ.filter fun x : Fin N =>
          nodeDegree (almostRegGraph N d.val i.val) x = i.val) = {⟨N - 1, by omega⟩} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hdeg x]
        exact ⟨fun h => by
          split_ifs at h with hx
          · exact absurd (Fin.ext h.symm) hid
          · exact Fin.ext (by have := x.isLt; dsimp; omega), fun h => by subst h; simp⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · simp only [hid, hid', ↓reduceIte, mul_zero, add_zero]
      have hfilt : (Finset.univ.filter fun x : Fin N =>
          nodeDegree (almostRegGraph N d.val d'.val) x = i.val) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hdeg x]
        split_ifs <;> [exact fun h => hid (Fin.ext h.symm); exact fun h => hid' (Fin.ext h.symm)]
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
/-- **Handshaking lemma: the sum of all node degrees in a finite simple graph is even.** -/
theorem even_sum_nodeDegree {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    Even (∑ x : Fin N, nodeDegree G x) := by
  let pairs := (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter fun p => G.Adj p.1 p.2
  have hsum : ∑ x : Fin N, nodeDegree G x = pairs.card := by
    unfold nodeDegree pairs; rw [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
  rw [hsum]; let ltP := pairs.filter fun p => p.1.val < p.2.val; let gtP := pairs.filter fun p => p.2.val < p.1.val
  have hunion : pairs = ltP ∪ gtP := by
    ext p; simp only [ltP, gtP, pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    exact ⟨fun h => by
      have hne : p.1.val ≠ p.2.val := fun heq => G.loopless.irrefl p.1 (Fin.ext heq ▸ h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj : Disjoint ltP gtP := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [ltP, gtP, Finset.mem_filter] at h1 h2; omega
  have hcard : gtP.card = ltP.card := Finset.card_bij (fun p _ => (p.2, p.1))
    (fun p hp => by simp only [gtP, ltP, pairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hp ⊢; exact ⟨G.symm.symm _ _ hp.1, hp.2⟩)
    (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq => ⟨(q.2, q.1), by simp only [gtP, ltP, pairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hq ⊢; exact ⟨G.symm.symm _ _ hq.1, hq.2⟩, rfl⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard]; exact ⟨ltP.card, rfl⟩
/-- **Parity bound for odd `N`: every simple graph on odd `N` nodes satisfies
`∑_{d odd} p_d ≤ (N - 1) / N`.** -/
theorem degDist_odd_sum_le {N : ℕ} (hN : 1 ≤ N) (hNodd : Odd N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    (∑ d : Fin N with Odd d.val, degDist G d) ≤ ((N - 1 : ℕ) : ℚ) / (N : ℚ) := by
  have hex_even : ∃ x : Fin N, Even (nodeDegree G x) := by
    by_contra hall; push Not at hall
    have hsum_odd : Odd (∑ x : Fin N, nodeDegree G x) := by
      rw [Nat.odd_iff, Finset.sum_nat_mod, Finset.sum_congr rfl fun x _ =>
        Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hall x))]
      simpa using Nat.odd_iff.mp hNodd
    exact (Nat.not_even_iff_odd.mpr hsum_odd) (even_sum_nodeDegree G)
  obtain ⟨x₀, hx₀even⟩ := hex_even
  have hcard_le : (Finset.univ.filter fun x : Fin N => Odd (nodeDegree G x)).card ≤ N - 1 := by
    have hle := Finset.card_le_card (s := Finset.univ.filter fun x : Fin N => Odd (nodeDegree G x))
      (t := Finset.univ.erase x₀) fun x hx => by
        rw [Finset.mem_filter] at hx; rw [Finset.mem_erase]
        exact ⟨fun h => (Nat.not_even_iff_odd.mpr hx.2) (h ▸ hx₀even), Finset.mem_univ x⟩
    rwa [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin] at hle
  have hsum_eq : (∑ d : Fin N with Odd d.val, (Finset.univ.filter fun x : Fin N => nodeDegree G x = d.val).card) =
      (Finset.univ.filter fun x : Fin N => Odd (nodeDegree G x)).card := by
    symm; rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x : Fin N => (⟨nodeDegree G x, nodeDegree_lt hN G x⟩ : Fin N))
      (t := Finset.univ.filter fun d : Fin N => Odd d.val)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)]
    refine Finset.sum_congr rfl fun d hd => ?_; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ (Finset.mem_filter.mp hd).2, h⟩⟩
  unfold degDist; rw [← sum_div_eq, ← Nat.cast_sum, hsum_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg N)
end ConstructiveGraphRealizability
/-! ## Section 3: Repaired `Eq. (4)`, Repaired `Proposition 4`, and `Theorem 5` -/
section DegreePolytopeStructure
/-- **H-representation of `D_N` for odd `N`: probability distributions with
`∑_{d odd} p_d ≤ (N - 1) / N`.** -/
def degPolytopeHRep (N : ℕ) : Set (Fin N → ℚ) :=
  {p ∈ probSimplex N | (∑ d : Fin N with Odd d.val, p d) ≤ ((N - 1 : ℕ) : ℚ) / (N : ℚ)}
/-- **Even `N ≥ 2`: `D_N = Δ_{N-1}` (the full simplex).** -/
theorem degPolytope_eq_probSimplex_of_even {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) :
    degPolytope N = probSimplex N := by
  apply Set.Subset.antisymm (degPolytope_subset_probSimplex (by omega))
  rw [probSimplex_eq_convexHull_deltaPt]; refine convexHull_min ?_ (convex_convexHull ℚ _); rintro _ ⟨d, rfl⟩
  exact subset_convexHull ℚ _ (deltaPt_isGraphical hN d (Or.inl hNeven))
/-- **Even `N ≥ 2`: `P_{k;N} = P̃_{k;N}`.** -/
theorem kStarPolytope_eq_relax_of_even {k N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) :
    kStarPolytope k N = kStarRelaxPolytope k N := by
  rw [kStarPolytope_eq_image_degPolytope (by omega), degPolytope_eq_probSimplex_of_even hN hNeven,
    probSimplex_eq_convexHull_deltaPt]
  let L : (Fin N → ℚ) →ₗ[ℚ] (Fin k → ℚ) := Matrix.mulVecLin (starMat k N)
  change L '' convexHull ℚ (Set.range (deltaPt N)) = kStarRelaxPolytope k N; rw [LinearMap.image_convexHull]
  unfold kStarRelaxPolytope; congr 1; ext v; constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d, (starMat_mulVec_deltaPt k N d).symm⟩
  · rintro ⟨d, rfl⟩; exact ⟨deltaPt N d, ⟨d, rfl⟩, starMat_mulVec_deltaPt k N d⟩
/-- **Split sum over `Fin N` into even and odd indices.** -/
theorem sum_even_add_odd (N : ℕ) (f : Fin N → ℚ) :
    (∑ d : Fin N with Even d.val, f d) + (∑ d : Fin N with Odd d.val, f d) = ∑ d : Fin N, f d := by
  have hcompl : (Finset.univ.filter fun d : Fin N => Odd d.val) =
      (Finset.univ.filter fun d : Fin N => ¬ Even d.val) := by
    ext d; simp [Nat.not_even_iff_odd]
  rw [hcompl]; exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : Fin N => Even d.val) f
/-- **Explicit Minkowski sum decomposition of `degPolytopeHRep N` (`N ≥ 3`):**
`p ∈ degPolytopeHRep N ↔ ∃ q ∈ Δ_{N-1}, r ∈ Δ_{N-1,even}, p = ((N-1)/N) q + (1/N) r`. -/
theorem mem_degPolytopeHRep_iff_minkowski {N : ℕ} (hN : 3 ≤ N) (p : Fin N → ℚ) : p ∈ degPolytopeHRep N ↔
      ∃ q ∈ probSimplex N, ∃ r ∈ evenProbSimplex N, p = (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • q + (1 / (N : ℚ)) • r := by
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN1q : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN1eq : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  constructor
  · rintro ⟨⟨hpnn, hpsum⟩, hodd_le⟩
    set Peven := ∑ d : Fin N with Even d.val, p d; set Podd := ∑ d : Fin N with Odd d.val, p d
    have hPeven_add : Peven + Podd = 1 := by rw [sum_even_add_odd, hpsum]
    have hPeven_ge : (1 : ℚ) / (N : ℚ) ≤ Peven := by
      have hdiv : ((N - 1 : ℕ) : ℚ) / (N : ℚ) = 1 - 1 / (N : ℚ) := by rw [hN1eq]; field_simp [ne_of_gt hNq]
      linarith
    have hPeven_pos : 0 < Peven := lt_of_lt_of_le (by positivity) hPeven_ge
    have hNP_ge : 0 ≤ (N : ℚ) * Peven - 1 := by have := (div_le_iff₀ hNq).mp hPeven_ge; linarith
    let r : Fin N → ℚ := fun d => if Even d.val then p d / Peven else 0
    let q : Fin N → ℚ := fun d => if Even d.val then ((N : ℚ) * Peven - 1) / (((N - 1 : ℕ) : ℚ) * Peven) * p d
      else ((N : ℚ) / ((N - 1 : ℕ) : ℚ)) * p d
    refine ⟨q, ⟨fun d => by
      dsimp only [q]; split_ifs
      · exact mul_nonneg (div_nonneg hNP_ge (le_of_lt (mul_pos hN1q hPeven_pos))) (hpnn d)
      · exact mul_nonneg (by positivity) (hpnn d), ?_⟩,
      r, ⟨⟨fun d => by
        dsimp only [r]; split_ifs; exact div_nonneg (hpnn d) (le_of_lt hPeven_pos); exact le_refl 0, ?_⟩,
        fun d hd => by simp [r, Nat.not_even_iff_odd.mpr hd]⟩, ?_⟩
    · rw [← sum_even_add_odd]
      have h1 : (∑ d : Fin N with Even d.val, q d) = ((N : ℚ) * Peven - 1) / ((N - 1 : ℕ) : ℚ) := by
        rw [show (∑ d : Fin N with Even d.val, q d) =
          ((N : ℚ) * Peven - 1) / (((N - 1 : ℕ) : ℚ) * Peven) * Peven by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ hd => by simp [q, (Finset.mem_filter.mp hd).2]]
        field_simp [ne_of_gt hPeven_pos, ne_of_gt hN1q]
      have h2 : (∑ d : Fin N with Odd d.val, q d) = (N : ℚ) * Podd / ((N - 1 : ℕ) : ℚ) := by
        rw [show (∑ d : Fin N with Odd d.val, q d) = ((N : ℚ) / ((N - 1 : ℕ) : ℚ)) * Podd by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ hd => by
            simp [q, Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hd).2]]; ring
      rw [h1, h2, ← add_div, hN1eq, show (N : ℚ) * Peven - 1 + (N : ℚ) * Podd = (N : ℚ) - 1 by
          linear_combination (N : ℚ) * hPeven_add, div_self (by linarith)]
    · rw [← sum_even_add_odd, show (∑ d : Fin N with Even d.val, r d) = 1 by
        rw [show (∑ d : Fin N with Even d.val, r d) = ∑ d : Fin N with Even d.val, p d / Peven from
          Finset.sum_congr rfl fun _ hd => by simp [r, (Finset.mem_filter.mp hd).2],
          ← sum_div_eq, div_self (ne_of_gt hPeven_pos)],
        Finset.sum_eq_zero fun _ hd => by simp [r, Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hd).2], add_zero]
    · ext d; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q, r]; split_ifs
      · field_simp [ne_of_gt hNq, ne_of_gt hN1q, ne_of_gt hPeven_pos]; ring
      · field_simp [ne_of_gt hNq, ne_of_gt hN1q]; ring
  · rintro ⟨q, hq, r, ⟨hr, hr_odd⟩, rfl⟩
    refine ⟨⟨fun d => add_nonneg (mul_nonneg (by positivity) (hq.1 d)) (mul_nonneg (by positivity) (hr.1 d)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hq.2, hr.2, mul_one, hN1eq]; field_simp [ne_of_gt hNq]; ring⟩, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_eq_zero (fun d hd => hr_odd d (Finset.mem_filter.mp hd).2), mul_zero, add_zero]
    have hqle : (∑ d : Fin N with Odd d.val, q d) ≤ 1 := by rw [← hq.2]; exact Finset.sum_le_univ_sum_of_nonneg hq.1
    simpa using mul_le_mul_of_nonneg_left hqle (show (0 : ℚ) ≤ ((N - 1 : ℕ) : ℚ) / (N : ℚ) by positivity)
/-- **Generating vertex set of `D_N` for odd `N`: `{δ^d : Even d} ∪ {δ^{d,d'} : Odd d, Even d'}`.** -/
def degPolytopeVerts (N : ℕ) : Set (Fin N → ℚ) := {p | (∃ d : Fin N, Even d.val ∧ p = deltaPt N d) ∨
       (∃ d d' : Fin N, Odd d.val ∧ Even d'.val ∧ p = deltaPairPt N d d')}
/-- **Repaired `Eq. (4)` and H-representation of `D_N` for odd `N ≥ 3` (`Theorem 5`):**
`D_N = degPolytopeHRep N = convexHull ℚ (degPolytopeVerts N)`. -/
theorem degPolytope_eq_hrep_and_hull_verts {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    degPolytope N = degPolytopeHRep N ∧ degPolytope N = convexHull ℚ (degPolytopeVerts N) := by
  have hVsub : degPolytopeVerts N ⊆ {p | IsGraphicalDist N p} := by
    rintro p (⟨d, hdev, rfl⟩ | ⟨d, d', hdodd, hd'ev, rfl⟩)
    · exact deltaPt_isGraphical (by omega) d (Or.inr hdev)
    · exact deltaPairPt_isGraphical hN hNodd d d' hdodd hd'ev
  have hconvH : Convex ℚ (degPolytopeHRep N) := fun x hx y hy a b ha hb hab =>
    ⟨⟨fun d => add_nonneg (mul_nonneg ha (hx.1.1 d)) (mul_nonneg hb (hy.1.1 d)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.1.2, hy.1.2, mul_one]; exact hab⟩, by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left hx.2 ha; have h2 := mul_le_mul_of_nonneg_left hy.2 hb
      have h3 : a * (((N - 1 : ℕ) : ℚ) / (N : ℚ)) + b * (((N - 1 : ℕ) : ℚ) / (N : ℚ)) =
          ((N - 1 : ℕ) : ℚ) / (N : ℚ) := by linear_combination (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * hab
      linarith⟩
  have hDH : degPolytope N ⊆ degPolytopeHRep N := convexHull_min (by
    rintro _ ⟨G, _, rfl⟩; exact ⟨degDist_mem_probSimplex (by omega) G, degDist_odd_sum_le (by omega) hNodd G⟩) hconvH
  have hHV : degPolytopeHRep N ⊆ convexHull ℚ (degPolytopeVerts N) := fun p hp => by
    obtain ⟨q, hq, r, ⟨hr, hr_odd⟩, rfl⟩ := (mem_degPolytopeHRep_iff_minkowski hN p).mp hp
    let w : Fin N × Fin N → ℚ := fun x => q x.1 * r x.2
    let pt : Fin N × Fin N → Fin N → ℚ := fun x =>
      if Even x.2.val then deltaPairPt N x.1 x.2 else deltaPt N ⟨0, by omega⟩
    have hpt_mem : ∀ x : Fin N × Fin N, pt x ∈ convexHull ℚ (degPolytopeVerts N) := fun ⟨d, d'⟩ => by
      dsimp only [pt]; split_ifs with hd'ev
      · by_cases hdev : Even d.val
        · have hsum1 : ((N - 1 : ℕ) : ℚ) / (N : ℚ) + 1 / (N : ℚ) = 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [show (N : ℚ) ≠ 0 by positivity]; ring
          exact convex_convexHull ℚ (degPolytopeVerts N) (subset_convexHull ℚ _ (Or.inl ⟨d, hdev, rfl⟩))
            (subset_convexHull ℚ _ (Or.inl ⟨d', hd'ev, rfl⟩)) (by positivity) (by positivity) hsum1
        · exact subset_convexHull ℚ _ (Or.inr ⟨d, d', Nat.not_even_iff_odd.mp hdev, hd'ev, rfl⟩)
      · exact subset_convexHull ℚ _ (Or.inl ⟨⟨0, by omega⟩, ⟨0, rfl⟩, rfl⟩)
    have hw_sum : ∑ x : Fin N × Fin N, w x = 1 := by
      rw [Fintype.sum_prod_type]; simp only [w, ← Finset.mul_sum, hr.2, mul_one, hq.2]
    have hcm : Finset.univ.centerMass w pt ∈ convexHull ℚ (degPolytopeVerts N) :=
      (convex_convexHull ℚ (degPolytopeVerts N)).centerMass_mem
        (fun x _ => mul_nonneg (hq.1 x.1) (hr.1 x.2)) (by simp [hw_sum]) (fun x _ => hpt_mem x)
    have hcm_eq : Finset.univ.centerMass w pt = (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • q + (1 / (N : ℚ)) • r := by
      ext i; simp only [Finset.centerMass, hw_sum, inv_one, Finset.sum_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, Fintype.sum_prod_type, one_mul]
      have hterm : ∀ d d' : Fin N, w (d, d') * pt (d, d') i = q d * r d' *
          ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) * deltaPt N d i + (1 / (N : ℚ)) * deltaPt N d' i) := fun d d' => by
        dsimp only [w, pt]; split_ifs with hd'ev
        · simp [deltaPairPt]
        · simp [hr_odd d' (Nat.not_even_iff_odd.mp hd'ev)]
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      have hA : (∑ d : Fin N, ∑ d' : Fin N, q d * r d' * ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) * deltaPt N d i)) =
          (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * q i := by
        rw [show _ = ∑ d : Fin N, q d * ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) * deltaPt N d i) * ∑ d' : Fin N, r d' from
          Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
          hr.2, Finset.sum_eq_single i (fun _ _ hdi => by simp [deltaPt, Ne.symm hdi])
            (fun h => absurd (Finset.mem_univ i) h)]; simp [deltaPt]; ring
      have hB : (∑ d : Fin N, ∑ d' : Fin N, q d * r d' * ((1 / (N : ℚ)) * deltaPt N d' i)) = (1 / (N : ℚ)) * r i := by
        rw [show (∑ d : Fin N, ∑ d' : Fin N, q d * r d' * ((1 / (N : ℚ)) * deltaPt N d' i)) =
          (∑ d : Fin N, q d) * ∑ d' : Fin N, r d' * ((1 / (N : ℚ)) * deltaPt N d' i) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hq.2, one_mul,
          Finset.sum_eq_single i (fun _ _ hdi => by simp [deltaPt, Ne.symm hdi])
            (fun h => absurd (Finset.mem_univ i) h)]; simp [deltaPt]; ring
      rw [hA, hB]
    rwa [hcm_eq] at hcm
  have hVD : convexHull ℚ (degPolytopeVerts N) ⊆ degPolytope N := convexHull_mono hVsub
  exact ⟨Set.Subset.antisymm hDH (hHV.trans hVD), Set.Subset.antisymm (hDH.trans hHV) hVD⟩
/-- **`D_N = degPolytopeHRep N` for odd `N ≥ 3`.** -/
theorem degPolytope_eq_hrep {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) : degPolytope N = degPolytopeHRep N :=
  (degPolytope_eq_hrep_and_hull_verts hN hNodd).1
/-- **Repaired `Eq. (4)` Minkowski sum for `D_N` (odd `N ≥ 3`):**
`D_N = ((N - 1)/N) Δ_{N-1} + (1/N) Δ_{N-1,even}`. -/
theorem degPolytope_eq_minkowskiSum_repaired {N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) : degPolytope N =
      ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • probSimplex N) + ((1 / (N : ℚ)) • evenProbSimplex N) := by
  rw [degPolytope_eq_hrep hN hNodd]; ext p; rw [mem_degPolytopeHRep_iff_minkowski hN, Set.mem_add]
  exact ⟨fun ⟨q, hq, r, hr, hp⟩ => ⟨_, ⟨q, hq, rfl⟩, _, ⟨r, hr, rfl⟩, hp.symm⟩,
         fun ⟨_, ⟨q, hq, rfl⟩, _, ⟨r, hr, rfl⟩, hp⟩ => ⟨q, hq, r, hr, hp.symm⟩⟩
/-- **Refutation of the literal published `Eq. (4)` typo (`(1/N) Δ_{N-1} + (1/N) Δ_{N-1,even}`):**
for all `N ≥ 3`, every point in `(1/N) Δ_{N-1} + (1/N) Δ_{N-1,even}` has coordinate sum
`2 / N ≠ 1`, hence does not belong to `probSimplex N`. -/
theorem published_eq4_typo_refutation {N : ℕ} (hN : 3 ≤ N)
    {q r : Fin N → ℚ} (hq : q ∈ probSimplex N) (hr : r ∈ evenProbSimplex N) :
    (∑ d : Fin N, ((1 / (N : ℚ)) • q + (1 / (N : ℚ)) • r) d) = 2 / (N : ℚ) ∧
      ((1 / (N : ℚ)) • q + (1 / (N : ℚ)) • r) ∉ probSimplex N := by
  have hsum : (∑ d : Fin N, ((1 / (N : ℚ)) • q + (1 / (N : ℚ)) • r) d) = 2 / (N : ℚ) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hq.2, hr.1.2, mul_one]; ring
  refine ⟨hsum, fun hmem => ?_⟩; have hNq : (3 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  have := (div_eq_iff (show (N : ℚ) ≠ 0 by linarith)).mp (hsum.symm.trans hmem.2); linarith
/-- **Sum over even indices of `Fin (2m + 1)` equals sum over `Fin (m + 1)`.** -/
theorem sum_even_fin_odd (m : ℕ) (f : Fin (2 * m + 1) → ℚ) : (∑ d : Fin (2 * m + 1) with Even d.val, f d) =
      ∑ i : Fin (m + 1), f ⟨2 * i.val, by omega⟩ := by
  refine Finset.sum_bij (fun d _ => ⟨d.val / 2, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun d₁ hd₁ d₂ hd₂ h => by
      rcases (Finset.mem_filter.mp hd₁).2 with ⟨a, ha⟩; rcases (Finset.mem_filter.mp hd₂).2 with ⟨b, hb⟩
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
    (fun i _ => ⟨⟨2 * i.val, by omega⟩, by simp [Finset.mem_filter], Fin.ext (by dsimp; omega)⟩)
    (fun d hd => by
      rcases (Finset.mem_filter.mp hd).2 with ⟨a, ha⟩; congr 1; exact Fin.ext (by dsimp; omega))
/-- **Sum over odd indices of `Fin (2m + 1)` equals sum over `Fin m`.** -/
theorem sum_odd_fin_m (m : ℕ) (f : Fin (2 * m + 1) → ℚ) : (∑ d : Fin (2 * m + 1) with Odd d.val, f d) =
      ∑ i : Fin m, f ⟨2 * i.val + 1, by omega⟩ := by
  refine Finset.sum_bij
    (fun d hd => ⟨d.val / 2, by rcases (Finset.mem_filter.mp hd).2 with ⟨a, ha⟩; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun d₁ hd₁ d₂ hd₂ h => by
      rcases (Finset.mem_filter.mp hd₁).2 with ⟨a, ha⟩; rcases (Finset.mem_filter.mp hd₂).2 with ⟨b, hb⟩
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
    (fun i _ => ⟨⟨2 * i.val + 1, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.val, rfl⟩⟩, Fin.ext (by simp; omega)⟩)
    (fun d hd => by
      rcases (Finset.mem_filter.mp hd).2 with ⟨a, ha⟩; congr 1; exact Fin.ext (by simp; omega))
/-- **Repaired `Proposition 4` forward rational map `D_{2m+1} → Δ_m × Δ_m` (rescaling the
second simplex factor so the map is surjective).** -/
def prop4Forward (m : ℕ) (p : Fin (2 * m + 1) → ℚ) : (Fin (m + 1) → ℚ) × (Fin (m + 1) → ℚ) :=
  let Peven := ∑ i : Fin (m + 1), p ⟨2 * i.val, by omega⟩
  (fun i => p ⟨2 * i.val, by omega⟩ / Peven,
   fun j => if hj : j.val = 0 then (((2 * m + 1 : ℕ) : ℚ) * Peven - 1) / ((2 * m : ℕ) : ℚ)
     else (((2 * m + 1 : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ)) * p ⟨2 * j.val - 1, by omega⟩)
/-- **Repaired `Proposition 4` inverse map `Δ_m × Δ_m → D_{2m+1}`.** -/
def prop4Backward (m : ℕ) (ru : (Fin (m + 1) → ℚ) × (Fin (m + 1) → ℚ)) : Fin (2 * m + 1) → ℚ :=
  let Peven := (((2 * m : ℕ) : ℚ) * ru.2 0 + 1) / ((2 * m + 1 : ℕ) : ℚ)
  fun d => if hdev : Even d.val then Peven * ru.1 ⟨d.val / 2, by omega⟩
    else (((2 * m : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ)) *
      ru.2 ⟨d.val / 2 + 1, by rcases Nat.not_even_iff_odd.mp hdev with ⟨a, ha⟩; omega⟩
/-- **Repaired `Proposition 4` (odd `N = 2m + 1 ≥ 3`):** `prop4Forward` and `prop4Backward` form
an exact mutually inverse rational bijection between `D_{2m+1}` and `Δ_m × Δ_m`. -/
theorem prop4_degPolytope_rational_bijection {m : ℕ} (hm : 1 ≤ m) : (∀ p ∈ degPolytope (2 * m + 1),
      (prop4Forward m p).1 ∈ probSimplex (m + 1) ∧ (prop4Forward m p).2 ∈ probSimplex (m + 1) ∧
      prop4Backward m (prop4Forward m p) = p) ∧
    (∀ r ∈ probSimplex (m + 1), ∀ u ∈ probSimplex (m + 1), prop4Backward m (r, u) ∈ degPolytope (2 * m + 1) ∧
      prop4Forward m (prop4Backward m (r, u)) = (r, u)) := by
  have h2m_pos : (0 : ℚ) < ((2 * m : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have h2m1_pos : (0 : ℚ) < ((2 * m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have h2m1_eq : ((2 * m + 1 : ℕ) : ℚ) = ((2 * m : ℕ) : ℚ) + 1 := by push_cast; ring
  refine ⟨fun p hp => ?_, fun r hr u hu => ?_⟩
  · rw [degPolytope_eq_hrep (by omega) ⟨m, by omega⟩] at hp; rcases hp with ⟨⟨hpnn, hpsum⟩, hodd_le⟩
    set Peven := ∑ i : Fin (m + 1), p ⟨2 * i.val, by omega⟩
    set Podd := ∑ d : Fin (2 * m + 1) with Odd d.val, p d
    have hPeven_add : Peven + Podd = 1 := by
      have := sum_even_add_odd (2 * m + 1) p; rw [sum_even_fin_odd] at this; linarith
    have hNP_ge : 0 ≤ ((2 * m + 1 : ℕ) : ℚ) * Peven - 1 := by
      have h1 := (le_div_iff₀ h2m1_pos).mp
        (show Podd ≤ ((2 * m : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ) by simpa using hodd_le)
      nlinarith [h2m1_eq, hPeven_add]
    have hPeven_pos : 0 < Peven := by nlinarith
    refine ⟨⟨fun i => div_nonneg (hpnn _) (le_of_lt hPeven_pos), by
      simp only [prop4Forward, ← sum_div_eq]; exact div_self (ne_of_gt hPeven_pos)⟩,
      ⟨fun j => by
        dsimp only [prop4Forward]; split_ifs
        · exact div_nonneg hNP_ge (le_of_lt h2m_pos)
        · exact mul_nonneg (by positivity) (hpnn _),
       by dsimp only [prop4Forward]; rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero]
          have htail : (∑ i : Fin m, (((2 * m + 1 : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ)) *
              p ⟨2 * (i.val + 1) - 1, by omega⟩) = (((2 * m + 1 : ℕ) : ℚ) / ((2 * m : ℕ) : ℚ)) * Podd := by
            rw [← Finset.mul_sum, show Podd = ∑ i : Fin m, p ⟨2 * i.val + 1, by omega⟩ from sum_odd_fin_m m p]; rfl
          rw [htail]; field_simp [ne_of_gt h2m_pos]
          linear_combination ((2 * m + 1 : ℕ) : ℚ) * hPeven_add + h2m1_eq⟩, ?_⟩
    ext d; simp only [prop4Backward, prop4Forward, Fin.val_zero, ↓reduceDIte]
    have hPback : (((2 * m : ℕ) : ℚ) * ((((2 * m + 1 : ℕ) : ℚ) * Peven - 1) / ((2 * m : ℕ) : ℚ)) + 1) /
        ((2 * m + 1 : ℕ) : ℚ) = Peven := by field_simp [ne_of_gt h2m_pos, ne_of_gt h2m1_pos]; ring
    by_cases hdev : Even d.val
    · simp only [hdev, ↓reduceDIte]; rw [hPback, mul_div_cancel₀ _ (ne_of_gt hPeven_pos)]
      rcases hdev with ⟨a, ha⟩; congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [hdev, ↓reduceDIte]; rcases Nat.not_even_iff_odd.mp hdev with ⟨a, ha⟩
      simp only [show (⟨d.val / 2 + 1, by omega⟩ : Fin (m + 1)).val ≠ 0 by simp, ↓reduceDIte]
      rw [show (⟨2 * (d.val / 2 + 1) - 1, by omega⟩ : Fin (2 * m + 1)) = d from Fin.ext (by dsimp; omega)]
      field_simp [ne_of_gt h2m_pos, ne_of_gt h2m1_pos]
  · set Peven := (((2 * m : ℕ) : ℚ) * u 0 + 1) / ((2 * m + 1 : ℕ) : ℚ)
    have hPeven_pos : 0 < Peven := div_pos (by nlinarith [hu.1 0]) h2m1_pos
    have hsum_even : (∑ i : Fin (m + 1), prop4Backward m (r, u) ⟨2 * i.val, by omega⟩) = Peven := by
      rw [← mul_one Peven, ← hr.2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [prop4Backward, show Even (2 * i.val) from ⟨i.val, by omega⟩, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    have hsum_odd : (∑ d : Fin (2 * m + 1) with Odd d.val, prop4Backward m (r, u) d) =
        (((2 * m : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ)) * (1 - u 0) := by
      rw [sum_odd_fin_m, show 1 - u 0 = ∑ i : Fin m, u i.succ by have := hu.2; rw [Fin.sum_univ_succ] at this; linarith,
        Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ Even (2 * i.val + 1) := Nat.not_even_iff_odd.mpr ⟨i.val, by omega⟩
      simp only [prop4Backward, hnot, ↓reduceDIte]; congr 2; exact Fin.ext (by dsimp; omega)
    refine ⟨?_, ?_⟩
    · rw [degPolytope_eq_hrep (by omega) ⟨m, by omega⟩]
      refine ⟨⟨fun d => by
        dsimp only [prop4Backward]; split_ifs
        exact mul_nonneg (le_of_lt hPeven_pos) (hr.1 _); exact mul_nonneg (by positivity) (hu.1 _),
        by rw [← sum_even_add_odd, sum_even_fin_odd, hsum_even, hsum_odd]; dsimp only [Peven]
           field_simp [ne_of_gt h2m1_pos]; linarith⟩,
        by rw [hsum_odd]; simpa using (show (((2 * m : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ)) * (1 - u 0) ≤
            ((2 * m : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ) by
              nlinarith [hu.1 0, div_nonneg (le_of_lt h2m_pos) (le_of_lt h2m1_pos)])⟩
    · ext i
      · simp only [prop4Forward, hsum_even]
        simp only [prop4Backward, show Even (2 * i.val) from ⟨i.val, by omega⟩, ↓reduceDIte]
        rw [show (⟨2 * i.val / 2, by omega⟩ : Fin (m + 1)) = i from Fin.ext (by dsimp; omega),
          mul_div_cancel_left₀ _ (ne_of_gt hPeven_pos)]
      · simp only [prop4Forward, hsum_even]; split_ifs with hj0
        · rw [show i = 0 from Fin.ext hj0]; dsimp only [Peven]; field_simp [ne_of_gt h2m_pos, ne_of_gt h2m1_pos]; ring
        · have hnot : ¬ Even (2 * i.val - 1) := Nat.not_even_iff_odd.mpr ⟨i.val - 1, by omega⟩
          simp only [prop4Backward, hnot, ↓reduceDIte]
          rw [show (⟨(2 * i.val - 1) / 2 + 1, by omega⟩ : Fin (m + 1)) = i from Fin.ext (by dsimp; omega)]
          field_simp [ne_of_gt h2m_pos, ne_of_gt h2m1_pos]
/-- **Refutation of the unrescaled published `Proposition 4` map (`N ≥ 3` odd):** every
`p ∈ D_N` satisfies `∑_{d even} p_d ≥ 1/N > 0`, so the unrescaled map misses `p_even = 0`. -/
theorem published_prop4_non_surjective {m : ℕ} (hm : 1 ≤ m) : ∀ p ∈ degPolytope (2 * m + 1),
      (1 : ℚ) / ((2 * m + 1 : ℕ) : ℚ) ≤ ∑ i : Fin (m + 1), p ⟨2 * i.val, by omega⟩ := by
  intro p hp
  rw [degPolytope_eq_hrep (by omega) ⟨m, by omega⟩] at hp
  have h1 : (∑ i : Fin (m + 1), p ⟨2 * i.val, by omega⟩) +
      (∑ d : Fin (2 * m + 1) with Odd d.val, p d) = 1 := by
    rw [← sum_even_fin_odd, sum_even_add_odd, hp.1.2]
  have hNpos : (0 : ℚ) < ((2 * m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hsplit : (((2 * m + 1 - 1 : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ)) = 1 - 1 / ((2 * m + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [ne_of_gt hNpos]
  linarith [hp.2]
/-- **The special facet `H = {p ∈ D_N | ∑_{d odd} p_d = (N - 1) / N}` of `D_N` (odd `N ≥ 3`).** -/
def degPolytopeSpecialFacet (N : ℕ) : Set (Fin N → ℚ) :=
  {p ∈ degPolytope N | (∑ d : Fin N with Odd d.val, p d) = ((N - 1 : ℕ) : ℚ) / (N : ℚ)}
/-- **`Theorem 5` (odd `N = 2m + 1 ≥ 3`):** `D_N` has `N + 1` pairwise-distinct nonempty exposed
facets (`p_i = 0` for `i : Fin N`, plus `H`), `H` contains every `δ^{d,d'}`, and `H` is affinely
equivalent to `Δ_{m - 1} × Δ_m` (dimensions `(N - 3)/2` and `(N - 1)/2`). -/
theorem thm5_degPolytope_facets {m : ℕ} (hm : 1 ≤ m) : degPolytope (2 * m + 1) = degPolytopeHRep (2 * m + 1) ∧
    (∀ i : Fin (2 * m + 1), IsExposedFace (degPolytope (2 * m + 1)) {p ∈ degPolytope (2 * m + 1) | p i = 0} ∧
      ({p ∈ degPolytope (2 * m + 1) | p i = 0}).Nonempty) ∧
    IsExposedFace (degPolytope (2 * m + 1)) (degPolytopeSpecialFacet (2 * m + 1)) ∧
    (∀ d d' : Fin (2 * m + 1), Odd d.val → Even d'.val →
      deltaPairPt (2 * m + 1) d d' ∈ degPolytopeSpecialFacet (2 * m + 1)) ∧
    (∀ i : Fin (2 * m + 1), {p ∈ degPolytope (2 * m + 1) | p i = 0} ≠ degPolytopeSpecialFacet (2 * m + 1)) ∧
    (∀ i j : Fin (2 * m + 1), i ≠ j →
      {p ∈ degPolytope (2 * m + 1) | p i = 0} ≠ {p ∈ degPolytope (2 * m + 1) | p j = 0}) ∧
    (∃ f : (Fin m → ℚ) × (Fin (m + 1) → ℚ) → (Fin (2 * m + 1) → ℚ),
      (∀ u v, u ∈ probSimplex m → v ∈ probSimplex (m + 1) → f (u, v) ∈ degPolytopeSpecialFacet (2 * m + 1)) ∧
      (∀ p ∈ degPolytopeSpecialFacet (2 * m + 1), ∃! uv : (Fin m → ℚ) × (Fin (m + 1) → ℚ),
          uv.1 ∈ probSimplex m ∧ uv.2 ∈ probSimplex (m + 1) ∧ f uv = p) ∧
      (∀ (a b : ℚ) uv₁ uv₂, a + b = 1 →
        f (a • uv₁.1 + b • uv₂.1, a • uv₁.2 + b • uv₂.2) = a • f uv₁ + b • f uv₂)) := by
  have hN3 : 3 ≤ 2 * m + 1 := by omega
  have hNodd : Odd (2 * m + 1) := ⟨m, by omega⟩
  have hNq : (0 : ℚ) < ((2 * m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℚ) < ((2 * m : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN1_eq : ((2 * m + 1 - 1 : ℕ) : ℚ) = ((2 * m : ℕ) : ℚ) := by simp
  have hpos : (0 : ℚ) < ((2 * m + 1 - 1 : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ) := by rw [hN1_eq]; exact div_pos h2m_pos hNq
  have pickEvenNe : ∀ i : Fin (2 * m + 1), ∃ e : Fin (2 * m + 1), Even e.val ∧ i ≠ e := fun i => by
    by_cases h0 : i.val = 0
    · exact ⟨⟨2, by omega⟩, ⟨1, rfl⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, ⟨0, rfl⟩, fun h => h0 (congrArg Fin.val h)⟩
  refine ⟨degPolytope_eq_hrep hN3 hNodd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; obtain ⟨e, hev, hne⟩ := pickEvenNe i
    have hdot : ∀ p : Fin (2 * m + 1) → ℚ,
        (fun j => if j = i then (-1 : ℚ) else 0) ⬝ᵥ p = -p i := fun p => by simp [dotProduct]
    exact ⟨⟨fun j => if j = i then -1 else 0, 0,
      fun p hp => by rw [hdot]; linarith [(degPolytope_subset_probSimplex (by omega) hp).1 i],
      by ext p; simp only [Set.mem_ofPred_eq, hdot]
         exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith⟩⟩⟩,
      ⟨deltaPt (2 * m + 1) e, subset_convexHull ℚ _ (deltaPt_isGraphical (by omega) e (Or.inr hev)),
        by simp [deltaPt, hne]⟩⟩
  · have hdot : ∀ p : Fin (2 * m + 1) → ℚ, (fun d : Fin (2 * m + 1) => if Odd d.val then (1 : ℚ) else 0) ⬝ᵥ p =
        ∑ d : Fin (2 * m + 1) with Odd d.val, p d := fun p => by simp [dotProduct, Finset.sum_filter]
    exact ⟨fun d => if Odd d.val then 1 else 0, ((2 * m + 1 - 1 : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ),
      fun p hp => by rw [hdot]; exact (degPolytope_eq_hrep hN3 hNodd ▸ hp).2,
      by ext p; simp only [degPolytopeSpecialFacet, Set.mem_ofPred_eq, hdot]⟩
  · intro d d' hdodd hd'ev; refine ⟨subset_convexHull ℚ _ (deltaPairPt_isGraphical hN3 hNodd d d' hdodd hd'ev), ?_⟩
    have hdd' : d ≠ d' := fun h => (Nat.not_even_iff_odd.mpr (h ▸ hdodd)) hd'ev
    rw [Finset.sum_eq_single d (fun x hx hxd => by
        have hne : x ≠ d' := fun h => (Nat.not_even_iff_odd.mpr (h ▸ (Finset.mem_filter.mp hx).2)) hd'ev
        simp [deltaPairPt, deltaPt, hxd, hne])
      (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdodd⟩) h)]; simp [deltaPairPt, deltaPt, hdd']
  · intro i heq; obtain ⟨e, hev, hne⟩ := pickEvenNe i
    have hmem : deltaPt (2 * m + 1) e ∈ degPolytopeSpecialFacet (2 * m + 1) :=
      heq ▸ ⟨subset_convexHull ℚ _ (deltaPt_isGraphical (by omega) e (Or.inr hev)), by simp [deltaPt, hne]⟩
    have hsum0 : (∑ d : Fin (2 * m + 1) with Odd d.val, deltaPt (2 * m + 1) e d) = 0 :=
      Finset.sum_eq_zero fun _ hd => by
        simp [deltaPt, show _ ≠ e from fun h => (Nat.not_even_iff_odd.mpr (h ▸ (Finset.mem_filter.mp hd).2)) hev]
    linarith [hmem.2]
  · intro i j hij heq
    by_cases hjev : Even j.val
    · have hmem : deltaPt (2 * m + 1) j ∈ {p ∈ degPolytope (2 * m + 1) | p j = 0} :=
        heq ▸ ⟨subset_convexHull ℚ _ (deltaPt_isGraphical (by omega) j (Or.inr hjev)), by simp [deltaPt, hij]⟩
      simp [deltaPt] at hmem
    · have hjodd := Nat.not_even_iff_odd.mp hjev; obtain ⟨e, hev, hie⟩ := pickEvenNe i
      have hje : j ≠ e := fun h => (Nat.not_even_iff_odd.mpr (h ▸ hjodd)) hev
      have hval := ((Set.ext_iff.mp heq (deltaPairPt (2 * m + 1) j e)).mp
        ⟨subset_convexHull ℚ _ (deltaPairPt_isGraphical hN3 hNodd j e hjodd hev),
          by simp [deltaPairPt, deltaPt, hij, hie]⟩).2
      simp only [deltaPairPt, deltaPt, ↓reduceIte, hje, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one, mul_zero, add_zero] at hval; linarith
  · let f : (Fin m → ℚ) × (Fin (m + 1) → ℚ) → (Fin (2 * m + 1) → ℚ) := fun uv => prop4Backward m (uv.2, Fin.cons 0 uv.1)
    have hcons_simp : ∀ u : Fin m → ℚ, u ∈ probSimplex m → Fin.cons (0 : ℚ) u ∈ probSimplex (m + 1) :=
      fun u hu => ⟨fun i => Fin.cases (le_refl 0) (fun j => hu.1 j) i, by rw [Fin.sum_univ_succ]; simp [hu.2]⟩
    have hbij := prop4_degPolytope_rational_bijection hm
    have hf_odd : ∀ u v, u ∈ probSimplex m → (∑ d : Fin (2 * m + 1) with Odd d.val, f (u, v) d) =
        ((2 * m + 1 - 1 : ℕ) : ℚ) / ((2 * m + 1 : ℕ) : ℚ) := fun u v hu => by
      rw [hN1_eq, sum_odd_fin_m, ← mul_one (((2 * m : ℕ) : ℚ) / _), ← hu.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬ Even (2 * i.val + 1) := Nat.not_even_iff_odd.mpr ⟨i.val, by omega⟩
      simp only [f, prop4Backward, hnot, ↓reduceDIte]
      rw [show (⟨(2 * i.val + 1) / 2 + 1, by omega⟩ : Fin (m + 1)) = i.succ from Fin.ext (by dsimp; omega)]; simp
    refine ⟨f, fun u v hu hv => ⟨(hbij.2 v hv _ (hcons_simp u hu)).1, hf_odd u v hu⟩, ?_, fun a b uv₁ uv₂ hab => by
      ext d; simp only [f, prop4Backward, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hdev
      · ring
      · rcases Nat.not_even_iff_odd.mp hdev with ⟨r, hr⟩
        have hidx : (⟨d.val / 2 + 1, by omega⟩ : Fin (m + 1)) =
          (⟨r, by omega⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
        simp only [hidx, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
    intro p ⟨hpD, hpodd⟩; obtain ⟨hr1, hu1, hback⟩ := hbij.1 p hpD
    have hu0 : (prop4Forward m p).2 0 = 0 := by
      have hpH := degPolytope_eq_hrep hN3 hNodd ▸ hpD; have h1 := sum_even_add_odd (2 * m + 1) p
      rw [sum_even_fin_odd, hpH.1.2, hpodd, hN1_eq] at h1
      have hN_eq : ((2 * m + 1 : ℕ) : ℚ) = ((2 * m : ℕ) : ℚ) + 1 := by push_cast; ring
      simp only [prop4Forward, Fin.val_zero, ↓reduceDIte]; field_simp [ne_of_gt hNq, ne_of_gt h2m_pos] at h1 ⊢; linarith
    let u : Fin m → ℚ := fun i => (prop4Forward m p).2 i.succ; let v : Fin (m + 1) → ℚ := (prop4Forward m p).1
    have hcons_eq : Fin.cons 0 u = (prop4Forward m p).2 := by
      ext j; refine Fin.cases (by simp [hu0]) (fun i => by simp [u]) j
    refine ⟨(u, v), ⟨⟨fun i => hu1.1 i.succ, by
        have := hu1.2; rw [Fin.sum_univ_succ, hu0, zero_add] at this; exact this⟩,
      hr1, by dsimp only [f]; rw [hcons_eq]; exact hback⟩, fun ⟨u', v'⟩ ⟨hu', hv', hfeq⟩ => ?_⟩
    have hfwd : prop4Forward m (f (u', v')) = (v', Fin.cons 0 u') := (hbij.2 v' hv' _ (hcons_simp u' hu')).2
    rw [hfeq] at hfwd
    exact Prod.ext (funext fun i => by simpa [u] using (congrFun (congrArg Prod.snd hfwd) i.succ).symm)
      (congrArg Prod.fst hfwd).symm
/-- **Boundary guard witness (`N = 1`):** `D_1` has `0` odd degrees, so the "`N + 1` facets"
claim of `Theorem 5` strictly requires odd `N ≥ 3`. -/
theorem degPolytope_one_no_odd_degrees : (Finset.univ.filter fun d : Fin 1 => Odd d.val) = ∅ := by
  ext d; fin_cases d; simp
end DegreePolytopeStructure
/-! ## Section 4: Signed Stirling Numbers and `Theorem 3` Cyclic Equivalence -/
section StirlingAndTheorem3
/-- **Signed Stirling numbers of the first kind `s(j, i)` satisfying
`[x]_j = ∑_{i=0}^j s(j, i) x^i`.** -/
def stirlingS1 : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | j + 1, i + 1 => stirlingS1 j i - (j : ℤ) * stirlingS1 j (i + 1)
/-- **Upper-triangular vanishing `s(j, i) = 0` for `j < i`.** -/
theorem stirlingS1_eq_zero_of_lt {j i : ℕ} (h : j < i) : stirlingS1 j i = 0 := by
  induction j generalizing i with
  | zero => cases i with | zero => omega | succ i => rfl
  | succ j ih => cases i with
    | zero => omega
    | succ i => simp [stirlingS1, ih (by omega : j < i), ih (by omega : j < i + 1)]
/-- **Diagonal Stirling number `s(j, j) = 1`.** -/
theorem stirlingS1_self (j : ℕ) : stirlingS1 j j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [stirlingS1, ih, stirlingS1_eq_zero_of_lt (by omega : j < j + 1)]
/-- **Constant-term vanishing `s(j + 1, 0) = 0`.** -/
@[simp] theorem stirlingS1_succ_zero (j : ℕ) : stirlingS1 (j + 1) 0 = 0 := rfl
/-- **Falling-factorial Stirling expansion `[x]_j = ∑_{i=0}^j s(j, i) x^i` over `ℚ`.** -/
theorem fallingFact_eq_sum_stirlingS1 (x : ℚ) (j : ℕ) :
    fallingFact x j = ∑ i ∈ Finset.range (j + 1), (stirlingS1 j i : ℚ) * x ^ i := by
  induction j with
  | zero => simp [stirlingS1]
  | succ j ih =>
    rw [fallingFact_succ, ih, Finset.sum_mul]
    have hsplit : (∑ i ∈ Finset.range (j + 1), (stirlingS1 j i : ℚ) * x ^ i * (x - (j : ℚ))) =
        (∑ i ∈ Finset.range (j + 1), (stirlingS1 j i : ℚ) * x ^ (i + 1)) -
        (∑ i ∈ Finset.range (j + 1), ((j : ℚ) * (stirlingS1 j i : ℚ)) * x ^ i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [pow_succ]; ring
    rw [hsplit, Finset.sum_range_succ' (fun i => (stirlingS1 (j + 1) i : ℚ) * x ^ i) (j + 1)]
    simp only [stirlingS1_succ_zero, Int.cast_zero, zero_mul, add_zero]
    have h1 : (∑ i ∈ Finset.range (j + 1), (stirlingS1 (j + 1) (i + 1) : ℚ) * x ^ (i + 1)) =
        (∑ i ∈ Finset.range (j + 1), (stirlingS1 j i : ℚ) * x ^ (i + 1)) -
        (∑ i ∈ Finset.range (j + 1), ((j : ℚ) * (stirlingS1 j (i + 1) : ℚ)) * x ^ (i + 1)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [stirlingS1, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; ring
    rw [h1]; congr 1
    rw [Finset.sum_range_succ' (fun i => ((j : ℚ) * (stirlingS1 j i : ℚ)) * x ^ i) j,
      Finset.sum_range_succ (fun i => ((j : ℚ) * (stirlingS1 j (i + 1) : ℚ)) * x ^ (i + 1)) j,
      stirlingS1_eq_zero_of_lt (by omega : j < j + 1), Int.cast_zero, mul_zero, zero_mul, add_zero]
    cases j with | zero => simp | succ j' => simp [stirlingS1_succ_zero]
/-- **Stirling-scaled lower-triangular matrix `L_{k;N}` mapping `(t, t^2, ..., t^k)` to
`([t]_1/[N-1]_1, ..., [t]_k/[N-1]_k)`.** -/
def stirlingScaleMat (k N : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  fun j i => (stirlingS1 (j.val + 1) (i.val + 1) : ℚ) / fallingFact ((N - 1 : ℕ) : ℚ) (j.val + 1)
/-- **`stirlingScaleMat` is lower-triangular (`BlockTriangular OrderDual.toDual`).** -/
theorem stirlingScaleMat_lowerTriangular (k N : ℕ) :
    (stirlingScaleMat k N).BlockTriangular OrderDual.toDual := fun j i hij => by
  have hlt : j.val < i.val := hij; unfold stirlingScaleMat
  rw [stirlingS1_eq_zero_of_lt (by omega : j.val + 1 < i.val + 1), Int.cast_zero, zero_div]
/-- **Determinant of `stirlingScaleMat k N` equals `∏_{j=1}^k 1 / [N - 1]_j`.** -/
theorem stirlingScaleMat_det (k N : ℕ) :
    (stirlingScaleMat k N).det = ∏ j : Fin k, (fallingFact ((N - 1 : ℕ) : ℚ) (j.val + 1))⁻¹ := by
  rw [Matrix.det_of_isLowerTriangular (stirlingScaleMat k N) (stirlingScaleMat_lowerTriangular k N)]
  exact Finset.prod_congr rfl fun _ _ => by simp [stirlingScaleMat, stirlingS1_self, div_eq_mul_inv]
/-- **Positivity of `det (stirlingScaleMat k N)` whenever `k < N`.** -/
theorem stirlingScaleMat_det_pos {k N : ℕ} (hkN : k < N) : 0 < (stirlingScaleMat k N).det := by
  rw [stirlingScaleMat_det]
  exact Finset.prod_pos fun _ _ => inv_pos.mpr (fallingFact_pos_of_le (by omega))
/-- **Action of `stirlingScaleMat k N` on `momentPt k t`.** -/
theorem stirlingScaleMat_mulVec_momentPt (k N : ℕ) (t : ℚ) : (stirlingScaleMat k N *ᵥ momentPt k t) =
      fun j => fallingFact t (j.val + 1) / fallingFact ((N - 1 : ℕ) : ℚ) (j.val + 1) := by
  ext j; simp only [Matrix.mulVec, dotProduct, stirlingScaleMat, momentPt]
  rw [fallingFact_eq_sum_stirlingS1 t (j.val + 1), Finset.sum_range_succ', stirlingS1_succ_zero,
    Int.cast_zero, zero_mul, add_zero, sum_div_eq]
  have hrange : ∑ i : Fin k, (stirlingS1 (j.val + 1) (i.val + 1) : ℚ) /
      fallingFact ((N - 1 : ℕ) : ℚ) (j.val + 1) * t ^ (i.val + 1) =
      ∑ i ∈ Finset.range k, (stirlingS1 (j.val + 1) (i + 1) : ℚ) * t ^ (i + 1) /
        fallingFact ((N - 1 : ℕ) : ℚ) (j.val + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (stirlingS1 (j.val + 1) (i + 1) : ℚ) /
      fallingFact ((N - 1 : ℕ) : ℚ) (j.val + 1) * t ^ (i + 1))]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrange]; symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
  have hlt : j.val + 1 < i + 1 := by simp only [Finset.mem_range] at hi hnot; omega
  rw [stirlingS1_eq_zero_of_lt hlt, Int.cast_zero, zero_mul, zero_div]
/-- **Action of `stirlingScaleMat k N` on integer moment points equals `starCol k N d`.** -/
theorem stirlingScaleMat_mulVec_momentPt_fin (k N : ℕ) (d : Fin N) :
    stirlingScaleMat k N *ᵥ momentPt k (d.val : ℚ) = starCol k N d := by
  rw [stirlingScaleMat_mulVec_momentPt]; rfl
/-- **Invertible linear equivalence `ϕ_{k;N} : ℚ^k ≃ₗ ℚ^k` given by `stirlingScaleMat k N`
for `k < N`.** -/
noncomputable def stirlingLinearEquiv (k N : ℕ) (hkN : k < N) : (Fin k → ℚ) ≃ₗ[ℚ] (Fin k → ℚ) :=
  LinearEquiv.ofLinearMap (Matrix.mulVecLin (stirlingScaleMat k N))
    (Matrix.mulVecLin (stirlingScaleMat k N)⁻¹)
    (by ext x i; simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
          Matrix.mulVec_mulVec]
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt (stirlingScaleMat_det_pos hkN))),
          Matrix.one_mulVec])
    (by ext x i; simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
          Matrix.mulVec_mulVec]
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt (stirlingScaleMat_det_pos hkN))),
          Matrix.one_mulVec])
/-- **Evaluation of `stirlingLinearEquiv` on `momentPt k (d.val : ℚ)` gives `starCol k N d`.** -/
theorem stirlingLinearEquiv_momentPt {k N : ℕ} (hkN : k < N) (d : Fin N) :
    stirlingLinearEquiv k N hkN (momentPt k (d.val : ℚ)) = starCol k N d :=
  stirlingScaleMat_mulVec_momentPt_fin k N d
/-- **Image of `cyclicPolyIcc 0 (N - 1) k` under `stirlingLinearEquiv` is `P̃_{k;N}`.** -/
theorem stirlingLinearEquiv_image_cyclicPolyIcc {k N : ℕ} (hN : 1 ≤ N) (hkN : k < N) :
    (stirlingLinearEquiv k N hkN : (Fin k → ℚ) → (Fin k → ℚ)) '' cyclicPolyIcc 0 (N - 1 : ℕ) k =
      kStarRelaxPolytope k N := by
  unfold cyclicPolyIcc kStarRelaxPolytope; change (stirlingLinearEquiv k N hkN).toLinearMap '' _ = _
  rw [LinearMap.image_convexHull (stirlingLinearEquiv k N hkN).toLinearMap]; congr 1; ext v; constructor
  · rintro ⟨_, hx, rfl⟩; simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc] at hx
    rcases hx with ⟨i, ⟨hi0, hiN⟩, rfl⟩
    let d : Fin N := ⟨i.toNat, by omega⟩
    have hi_eq : (i : ℚ) = (d.val : ℚ) := by
      have : (d.val : ℤ) = i := Int.toNat_of_nonneg hi0; exact_mod_cast this.symm
    exact ⟨d, by rw [hi_eq]; exact (stirlingLinearEquiv_momentPt hkN d).symm⟩
  · rintro ⟨d, rfl⟩; refine ⟨momentPt k (d.val : ℚ), ?_, stirlingLinearEquiv_momentPt hkN d⟩
    simp only [Finset.mem_coe, cyclicVertsIcc, Finset.mem_image, Finset.mem_Icc]
    exact ⟨(d.val : ℤ), ⟨Int.natCast_nonneg _, by omega⟩, by norm_cast⟩
/-- **`Theorem 3` (`P̃_{k;N}` cyclic equivalence):** For `k < N` (`1 ≤ N`), `P̃_{k;N}` is affinely
equivalent to `BogomolovFM14.cyclicPoly N k`. -/
theorem thm3_kStarRelax_affEquiv_cyclicPoly {k N : ℕ} (hN : 1 ≤ N) (hkN : k < N) :
    AffEquivSet (cyclicPoly N k) (kStarRelaxPolytope k N) := by
  obtain ⟨μ, hμ⟩ := eq2_cyclicPolyIcc_affEquiv (t₁ := 1) (t₂ := (N : ℤ))
    (k₁ := 0) (k₂ := ((N - 1 : ℕ) : ℤ)) (by omega) k
  refine ⟨μ.trans (stirlingLinearEquiv k N hkN).toAffineEquiv, ?_⟩
  have hcomp : ((μ.trans (stirlingLinearEquiv k N hkN).toAffineEquiv : (Fin k → ℚ) → (Fin k → ℚ)) '' cyclicPoly N k) =
      (stirlingLinearEquiv k N hkN : (Fin k → ℚ) → (Fin k → ℚ)) '' (μ '' cyclicPoly N k) := by
    ext y; simp [AffineEquiv.trans_apply]
  rw [hcomp, show μ '' cyclicPoly N k = cyclicPolyIcc 0 (N - 1 : ℕ) k from hμ]
  exact stirlingLinearEquiv_image_cyclicPolyIcc hN hkN
/-- **`Theorem 3` (even `N`):** For even `N ≥ 2` and `k < N`, `P_{k;N}` is affinely equivalent
to `BogomolovFM14.cyclicPoly N k`. -/
theorem thm3_kStarPolytope_affEquiv_cyclicPoly_of_even {k N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    (hkN : k < N) : AffEquivSet (cyclicPoly N k) (kStarPolytope k N) := by
  rw [kStarPolytope_eq_relax_of_even hN hNeven]; exact thm3_kStarRelax_affEquiv_cyclicPoly (by omega) hkN
/-- **Full-dimensionality of `P̃_{k;N}` for `k < N`.** -/
theorem kStarRelaxPolytope_fullDim {k N : ℕ} (hN : 1 ≤ N) (hkN : k < N) : FullDim (kStarRelaxPolytope k N) := by
  have hfull : FullDim (cyclicPolyIcc 0 (N - 1 : ℕ) k) := cyclicPolyIcc_fullDim k (by omega)
  unfold FullDim at hfull ⊢; rw [← stirlingLinearEquiv_image_cyclicPolyIcc hN hkN]
  change affineSpan ℚ
    ((stirlingLinearEquiv k N hkN).toAffineEquiv.toAffineMap '' cyclicPolyIcc 0 (N - 1 : ℕ) k) = ⊤
  rw [← AffineSubspace.map_span, hfull]
  ext x; simp only [AffineSubspace.mem_map, AffineSubspace.mem_top, true_and, iff_true]
  exact ⟨(stirlingLinearEquiv k N hkN).symm x, by simp⟩
end StirlingAndTheorem3
/-! ## Section 5: Extremality Helpers, Projected Minkowski Sum, and Polynomial Functionals -/
section PolyhedralBridge
private lemma one_sub_pred_div {N : ℕ} (hN : 1 ≤ N) : 1 - ((N - 1 : ℕ) : ℚ) / (N : ℚ) = 1 / (N : ℚ) := by
  have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hNq]; ring
/-- **Identity `((N - 1) : ℚ) / N + 1 / N = 1` for `N ≥ 1`.** -/
lemma pred_div_add_inv_eq_one {N : ℕ} (hN : 1 ≤ N) : ((N - 1 : ℕ) : ℚ) / (N : ℚ) + 1 / (N : ℚ) = 1 := by
  linarith [one_sub_pred_div hN]
/-- **Sublevel sets `{x | c ⬝ᵥ x ≤ γ}` are convex.** -/
lemma convex_le_dot {k : ℕ} (c : Fin k → ℚ) (γ : ℚ) :
    Convex ℚ {x : Fin k → ℚ | c ⬝ᵥ x ≤ γ} := fun u hu v hv a b ha hb hab => by
  change c ⬝ᵥ u ≤ γ at hu; change c ⬝ᵥ v ≤ γ at hv; change c ⬝ᵥ _ ≤ γ
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hu ha; have h2 := mul_le_mul_of_nonneg_left hv hb
  have hγ : a * γ + b * γ = γ := by rw [← add_mul, hab, one_mul]
  linarith
private lemma convex_eq_dot {k : ℕ} (c : Fin k → ℚ) (γ : ℚ) :
    Convex ℚ {x : Fin k → ℚ | c ⬝ᵥ x = γ} := fun u hu v hv a b _ _ hab => by
  change c ⬝ᵥ u = γ at hu; change c ⬝ᵥ v = γ at hv; change c ⬝ᵥ _ = γ
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination γ * hab + a * hu + b * hv
/-- **Every exposed face of `convexHull ℚ S` equals the convex hull of the maximizing generators.** -/
theorem exposedFace_convexHull_eq {d : ℕ} {S : Set (Fin d → ℚ)} {c : Fin d → ℚ} {γ : ℚ}
    (hvalid : ∀ v ∈ S, c ⬝ᵥ v ≤ γ) :
    {x ∈ convexHull ℚ S | c ⬝ᵥ x = γ} = convexHull ℚ {v ∈ S | c ⬝ᵥ v = γ} := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxeq⟩; rw [convexHull_eq] at hx; rcases hx with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
    let t' := t.filter fun i => 0 < w i
    have h0w : ∀ i ∈ t, i ∉ t' → w i = 0 := fun i hi hi' =>
      le_antisymm (not_lt.mp (by simpa [t', hi] using hi')) (hw0 i hi)
    have ht'_sum : ∑ i ∈ t', w i = 1 := hw1 ▸ Finset.sum_subset (Finset.filter_subset _ t) h0w
    have hcm : t.centerMass w z = t'.centerMass w z := by
      simp only [Finset.centerMass, hw1, ht'_sum, inv_one, one_smul]
      exact (Finset.sum_subset (Finset.filter_subset _ t) fun i hi hi' => by rw [h0w i hi hi', zero_smul]).symm
    rw [hcm] at hxeq ⊢
    refine Finset.centerMass_mem_convexHull t' (fun _ hi => le_of_lt (Finset.mem_filter.mp hi).2) (by linarith)
      fun i hi => ⟨hzS i (Finset.mem_filter.mp hi).1, ?_⟩
    have h1 : c ⬝ᵥ t'.centerMass w z = ∑ j ∈ t', w j * (c ⬝ᵥ z j) := by
      simp only [Finset.centerMass, ht'_sum, inv_one, one_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    have hsum0 : ∑ j ∈ t', w j * (γ - c ⬝ᵥ z j) = 0 := by
      rw [h1] at hxeq
      calc _ = (∑ j ∈ t', w j) * γ - ∑ j ∈ t', w j * (c ⬝ᵥ z j) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [ht'_sum, one_mul, hxeq, sub_self]
    have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (le_of_lt (Finset.mem_filter.mp hj).2)
        (by linarith [hvalid (z j) (hzS j (Finset.mem_filter.mp hj).1)])).mp hsum0 i hi
    have := (mul_eq_zero.mp ht0).resolve_left (ne_of_gt (Finset.mem_filter.mp hi).2); linarith
  · exact convexHull_min (fun v ⟨hvS, hveq⟩ => ⟨subset_convexHull ℚ S hvS, hveq⟩)
      ((convex_convexHull ℚ S).inter (convex_eq_dot c γ))
/-- **Extreme points of an exposed face are extreme points of the ambient set.** -/
lemma isExtremePoint_of_exposedFace {d : ℕ} {P : Set (Fin d → ℚ)} {c : Fin d → ℚ} {γ : ℚ}
    (hvalid : ∀ x ∈ P, c ⬝ᵥ x ≤ γ) {v : Fin d → ℚ}
    (hv : IsExtremePoint {x ∈ P | c ⬝ᵥ x = γ} v) : IsExtremePoint P v :=
  ⟨hv.1.1, fun y hy z hz t ht0 ht1 hcomb => by
    have hd : c ⬝ᵥ v = t * (c ⬝ᵥ y) + (1 - t) * (c ⬝ᵥ z) := by
      rw [hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact hv.2 y ⟨hy, by nlinarith [hv.1.2, hvalid y hy, hvalid z hz]⟩
      z ⟨hz, by nlinarith [hv.1.2, hvalid y hy, hvalid z hz]⟩ t ht0 ht1 hcomb⟩
/-- **Both endpoints of a non-degenerate segment `conv{a, b}` are extreme points.** -/
lemma isExtremePoint_convexHull_pair {d : ℕ} {a b : Fin d → ℚ} (hab : a ≠ b) :
    IsExtremePoint (convexHull ℚ ({a, b} : Set (Fin d → ℚ))) a := by
  have hseg : ∀ w ∈ convexHull ℚ ({a, b} : Set (Fin d → ℚ)),
      ∃ α : ℚ, 0 ≤ α ∧ α ≤ 1 ∧ w = α • a + (1 - α) • b := fun w hw => by
    have hconv : Convex ℚ {w | ∃ α : ℚ, 0 ≤ α ∧ α ≤ 1 ∧ w = α • a + (1 - α) • b} := by
      rintro _ ⟨α, hα0, hα1, rfl⟩ _ ⟨β, hβ0, hβ1, rfl⟩ s t hs ht hst
      refine ⟨s * α + t * β, by nlinarith, by nlinarith, ?_⟩
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (b i) * hst
    exact convexHull_min (fun x hx => by
      rcases hx with rfl | rfl
      · exact ⟨1, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, by norm_num, by norm_num, by simp⟩) hconv hw
  refine ⟨subset_convexHull ℚ _ (Or.inl rfl), fun y hy z hz t ht0 ht1 hcomb => ?_⟩
  obtain ⟨α, hα0, hα1, rfl⟩ := hseg y hy; obtain ⟨β, hβ0, hβ1, rfl⟩ := hseg z hz
  have hdiff : (1 - (t * α + (1 - t) * β)) • (a - b) = 0 := by
    ext i; have hi := congrFun hcomb i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢; linarith
  have hcoeff := (smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hab); have hαeq : α = 1 := by nlinarith
  have hβeq : β = 1 := by nlinarith
  simp [hαeq, hβeq]
/-- **Every extreme point of `convexHull ℚ S` belongs to `S`.** -/
theorem mem_of_isExtremePoint_convexHull {d : ℕ} {S : Set (Fin d → ℚ)} {v : Fin d → ℚ}
    (hv : IsExtremePoint (convexHull ℚ S) v) : v ∈ S := by
  classical
  have hmem := hv.1; rw [convexHull_eq] at hmem; rcases hmem with ⟨ι, t, w, z, hw0, hw1, hzS, rfl⟩
  let t' := t.filter fun i => 0 < w i
  have h0w : ∀ i ∈ t, i ∉ t' → w i = 0 := fun i hi hi' =>
    le_antisymm (not_lt.mp (by simpa [t', hi] using hi')) (hw0 i hi)
  have ht'_sum : ∑ i ∈ t', w i = 1 := hw1 ▸ Finset.sum_subset (Finset.filter_subset _ t) h0w
  have ht'_cm : t.centerMass w z = t'.centerMass w z := by
    simp only [Finset.centerMass, hw1, ht'_sum, inv_one, one_smul]
    exact (Finset.sum_subset (Finset.filter_subset _ t) fun i hi hi' => by rw [h0w i hi hi', zero_smul]).symm
  obtain ⟨i₀, hi₀⟩ : t'.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at ht'_sum
  have hi₀_t := (Finset.mem_filter.mp hi₀).1; have hwi₀ := (Finset.mem_filter.mp hi₀).2
  have hle1 : w i₀ ≤ 1 := ht'_sum ▸ Finset.single_le_sum (fun _ hi => le_of_lt (Finset.mem_filter.mp hi).2) hi₀
  by_cases hwi1 : w i₀ = 1
  · have hrest : ∀ i ∈ t', i ≠ i₀ → w i = 0 := fun i hi hne => by
      have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i₀, i}) (t := t') (f := w)
        (fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx; exact hi₀; rwa [Finset.mem_singleton.mp hx])
        (fun _ hj _ => le_of_lt (Finset.mem_filter.mp hj).2)
      rw [Finset.sum_pair hne.symm] at this; linarith [(Finset.mem_filter.mp hi).2]
    rw [ht'_cm]; simp only [Finset.centerMass, ht'_sum, inv_one, one_smul]
    rw [Finset.sum_eq_single i₀ (fun i hi hne => by rw [hrest i hi hne, zero_smul]) (fun h => absurd hi₀ h),
      hwi1, one_smul]; exact hzS i₀ hi₀_t
  · let rest := t'.erase i₀; have hlt1 : w i₀ < 1 := lt_of_le_of_ne hle1 hwi1
    have hrest_sum : ∑ i ∈ rest, w i = 1 - w i₀ := by linarith [Finset.add_sum_erase t' w hi₀]
    have hcomb : t.centerMass w z = w i₀ • z i₀ + (1 - w i₀) • rest.centerMass w z := by
      rw [ht'_cm]; simp only [Finset.centerMass, ht'_sum, inv_one, one_smul, hrest_sum]
      rw [← Finset.add_sum_erase t' (fun i => w i • z i) hi₀, smul_smul,
        mul_inv_cancel₀ (by linarith : (1 - w i₀) ≠ 0), one_smul]
    obtain ⟨heq, _⟩ := hv.2 (z i₀) (subset_convexHull ℚ S (hzS i₀ hi₀_t)) (rest.centerMass w z)
      (Finset.centerMass_mem_convexHull rest
        (fun _ hi => le_of_lt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2)
        (by linarith) (fun i hi => hzS i (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).1))
      (w i₀) hwi₀ hlt1 hcomb
    rw [← heq]; exact hzS i₀ hi₀_t
/-- **Generating set `{n^d : Even d} ∪ {n^{d,d'} : Odd d, Even d'}` of `P_{k;N}` for odd `N`.** -/
def kStarGenSet (k N : ℕ) : Set (Fin k → ℚ) := {v | (∃ d : Fin N, Even d.val ∧ v = starCol k N d) ∨
       (∃ d d' : Fin N, Odd d.val ∧ Even d'.val ∧ v = starPairPt k N d d')}
/-- **`P_{k;N} = convexHull ℚ (kStarGenSet k N)` for odd `N ≥ 3`.** -/
theorem kStarPolytope_eq_convexHull_gen {k N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    kStarPolytope k N = convexHull ℚ (kStarGenSet k N) := by
  rw [kStarPolytope_eq_image_degPolytope (by omega), (degPolytope_eq_hrep_and_hull_verts hN hNodd).2]
  let L : (Fin N → ℚ) →ₗ[ℚ] (Fin k → ℚ) := Matrix.mulVecLin (starMat k N)
  change L '' convexHull ℚ (degPolytopeVerts N) = convexHull ℚ (kStarGenSet k N)
  rw [LinearMap.image_convexHull L]; congr 1; ext v
  exact ⟨fun ⟨_, h, hv⟩ => hv ▸ h.elim (fun ⟨d, hd, h'⟩ => h' ▸ Or.inl ⟨d, hd, starMat_mulVec_deltaPt k N d⟩)
      (fun ⟨d, d', ho, he, h'⟩ => h' ▸ Or.inr ⟨d, d', ho, he, starMat_mulVec_deltaPairPt k N d d'⟩),
    fun h => h.elim (fun ⟨d, hd, hv⟩ => ⟨deltaPt N d, Or.inl ⟨d, hd, rfl⟩, hv ▸ starMat_mulVec_deltaPt k N d⟩)
      (fun ⟨d, d', ho, he, hv⟩ =>
        ⟨deltaPairPt N d d', Or.inr ⟨d, d', ho, he, rfl⟩, hv ▸ starMat_mulVec_deltaPairPt k N d d'⟩)⟩
/-- **Projected Minkowski sum for `P_{k;N}` (odd `N ≥ 3`, p. 10):**
`P_{k;N} = ((N - 1)/N) P̃_{k;N} + (1/N) P̃_{k;N;even}`. -/
theorem kStarPolytope_eq_minkowskiSum {k N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N) :
    kStarPolytope k N = ((((N - 1 : ℕ) : ℚ) / (N : ℚ)) • kStarRelaxPolytope k N) +
        ((1 / (N : ℚ)) • kStarEvenPolytope k N) := by
  rw [kStarPolytope_eq_convexHull_gen hN hNodd]; unfold kStarRelaxPolytope kStarEvenPolytope
  rw [← convexHull_smul, ← convexHull_smul, ← convexHull_add]; apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℚ _); rintro _ (⟨d, hdev, rfl⟩ | ⟨d, d', _, hd'ev, rfl⟩)
    · refine subset_convexHull ℚ _ (Set.mem_add.mpr ⟨_, ⟨starCol k N d, ⟨d, rfl⟩, rfl⟩,
        _, ⟨starCol k N d, ⟨d, hdev, rfl⟩, rfl⟩, ?_⟩)
      rw [← add_smul, pred_div_add_inv_eq_one (by omega), one_smul]
    · exact subset_convexHull ℚ _ (Set.mem_add.mpr ⟨_, ⟨starCol k N d, ⟨d, rfl⟩, rfl⟩,
        _, ⟨starCol k N d', ⟨d', hd'ev, rfl⟩, rfl⟩, rfl⟩)
  · refine convexHull_min ?_ (convex_convexHull ℚ (kStarGenSet k N))
    rintro _ ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, _, ⟨_, ⟨d', hd'ev, rfl⟩, rfl⟩, rfl⟩
    by_cases hdev : Even d.val
    · exact convex_convexHull ℚ (kStarGenSet k N) (subset_convexHull ℚ _ (Or.inl ⟨d, hdev, rfl⟩))
        (subset_convexHull ℚ _ (Or.inl ⟨d', hd'ev, rfl⟩))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg zero_le_one (Nat.cast_nonneg _)) (pred_div_add_inv_eq_one (by omega : 1 ≤ N))
    · exact subset_convexHull ℚ (kStarGenSet k N) (Or.inr ⟨d, d', Nat.not_even_iff_odd.mp hdev, hd'ev, rfl⟩)
/-- **Full-dimensionality of `P_{k;N}` for `k < N` (`N ≥ 2`).** -/
theorem kStarPolytope_fullDim {k N : ℕ} (hN : 2 ≤ N) (hkN : k < N) : FullDim (kStarPolytope k N) := by
  rcases Nat.even_or_odd N with hNeven | hNodd
  · rw [kStarPolytope_eq_relax_of_even hN hNeven]
    exact kStarRelaxPolytope_fullDim (by omega) hkN
  · have hN3 : 3 ≤ N := by rcases hNodd with ⟨m, hm⟩; omega
    let c : ℚ := ((N - 1 : ℕ) : ℚ) / (N : ℚ)
    have hc0 : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    let shift : Fin k → ℚ := (1 / (N : ℚ)) • starCol k N ⟨0, by omega⟩; let μ : (Fin k → ℚ) ≃ᵃ[ℚ] (Fin k → ℚ) :=
      (LinearEquiv.smulOfNeZero ℚ (Fin k → ℚ) c hc0).toAffineEquiv.trans (AffineEquiv.vaddConst ℚ shift)
    have hsub : μ.toAffineMap '' kStarRelaxPolytope k N ⊆ kStarPolytope k N := by
      rw [kStarPolytope_eq_minkowskiSum hN3 hNodd]; rintro _ ⟨x, hx, rfl⟩
      refine Set.mem_add.mpr ⟨c • x, ⟨x, hx, rfl⟩, shift,
        ⟨starCol k N ⟨0, by omega⟩, subset_convexHull ℚ _ ⟨⟨0, by omega⟩, ⟨0, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      simp [μ, vadd_eq_add]
    have hμfull : affineSpan ℚ (μ.toAffineMap '' kStarRelaxPolytope k N) = ⊤ := by
      rw [← AffineSubspace.map_span μ.toAffineMap, kStarRelaxPolytope_fullDim (by omega) hkN]
      ext x; simp only [AffineSubspace.mem_map, AffineSubspace.mem_top, true_and, iff_true]; exact ⟨μ.symm x, by simp⟩
    exact top_unique (hμfull ▸ affineSpan_mono ℚ hsub)
/-- **Linear normal vector `a_p` on `ℚ^k` corresponding to a polynomial `p : ℚ[X]` via
`stirlingLinearEquiv.symm`, satisfying `p₀ - a_p ⬝ᵥ x = polyEvalVec p (ϕ⁻¹ x)`.** -/
noncomputable def polyStarNormal (k N : ℕ) (p : ℚ[X]) : Fin k → ℚ := (stirlingScaleMat k N)⁻¹ᵀ *ᵥ polyCoeffsVec k p
/-- **Affine evaluation `p₀ - polyStarNormal k N p ⬝ᵥ x` equals `polyEvalVec p (ϕ⁻¹ x)`.** -/
theorem polyStarNormal_dot_eq {k N : ℕ} (hkN : k < N) (p : ℚ[X]) (x : Fin k → ℚ) :
    p.coeff 0 - polyStarNormal k N p ⬝ᵥ x = polyEvalVec p ((stirlingLinearEquiv k N hkN).symm x) := by
  have hdot : polyStarNormal k N p ⬝ᵥ x = polyCoeffsVec k p ⬝ᵥ ((stirlingScaleMat k N)⁻¹ *ᵥ x) := by
    unfold polyStarNormal; rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [hdot]; change p.coeff 0 - polyCoeffsVec k p ⬝ᵥ ((stirlingScaleMat k N)⁻¹ *ᵥ x) =
    polyEvalVec p ((stirlingScaleMat k N)⁻¹ *ᵥ x)
  simp only [polyEvalVec, polyCoeffsVec, dotProduct, neg_mul, Finset.sum_neg_distrib]; ring
/-- **On `starCol k N d`, `p₀ - polyStarNormal k N p ⬝ᵥ n^d = p.eval d` whenever `deg p ≤ k`.** -/
theorem polyStarNormal_eval_starCol {k N : ℕ} (hkN : k < N) {p : ℚ[X]} (hdeg : p.natDegree ≤ k) (d : Fin N) :
    p.coeff 0 - polyStarNormal k N p ⬝ᵥ starCol k N d = p.eval (d.val : ℚ) := by
  rw [polyStarNormal_dot_eq hkN, ← stirlingLinearEquiv_momentPt hkN d,
    LinearEquiv.symm_apply_apply, polyEvalVec_momentPt hdeg]
/-- **Injectivity of `starCol k N` for `1 ≤ k < N`.** -/
theorem starCol_injective {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    Function.Injective (starCol k N) := fun d₁ d₂ h => by
  have hm : momentPt k (d₁.val : ℚ) = momentPt k (d₂.val : ℚ) := (stirlingLinearEquiv k N hkN).injective (by
      rw [stirlingLinearEquiv_momentPt hkN d₁, stirlingLinearEquiv_momentPt hkN d₂, h])
  exact Fin.ext (Nat.cast_injective (momentPt_injective hk1 hm))
/-- **Every column `n^d` is an extreme point of `P̃_{k;N}` for `2 ≤ k < N`.** -/
theorem starCol_isExtremePoint_relax {k N : ℕ} (hk2 : 2 ≤ k) (hkN : k < N) (d : Fin N) :
    IsExtremePoint (kStarRelaxPolytope k N) (starCol k N d) := by
  let p : ℚ[X] := (X - C (d.val : ℚ)) ^ 2; have hdeg : p.natDegree ≤ k := by
    have : p.natDegree ≤ 2 := by
      dsimp only [p]; rw [sq]; exact le_trans natDegree_mul_le (by have := natDegree_X_sub_C_le (d.val : ℚ); omega)
    omega
  have hgen : ∀ v ∈ Set.range (starCol k N), polyStarNormal k N p ⬝ᵥ v ≤ p.coeff 0 := by
    rintro _ ⟨e, rfl⟩; have h0 := polyStarNormal_eval_starCol hkN hdeg e
    simp only [p, eval_pow, eval_sub, eval_X, eval_C] at h0; nlinarith [sq_nonneg ((e.val : ℚ) - (d.val : ℚ))]
  refine isExtremePoint_of_exposedFace (convexHull_min hgen (convex_le_dot _ _)) ?_
  rw [exposedFace_convexHull_eq hgen]
  have hsing : {v ∈ Set.range (starCol k N) | polyStarNormal k N p ⬝ᵥ v = p.coeff 0} = {starCol k N d} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_singleton_iff]; constructor
    · rintro ⟨⟨e, rfl⟩, heq⟩; have h0 := polyStarNormal_eval_starCol hkN hdeg e
      simp only [p, eval_pow, eval_sub, eval_X, eval_C, heq, sub_self] at h0
      rw [Fin.ext (Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp h0.symm)))]
    · rintro rfl; refine ⟨⟨d, rfl⟩, ?_⟩
      have h0 := polyStarNormal_eval_starCol hkN hdeg d; have hp0 : p.eval (d.val : ℚ) = 0 := by simp [p]
      linarith
  rw [hsing, convexHull_singleton]; exact ⟨rfl, fun _ hy _ hz _ _ _ _ => ⟨hy, hz⟩⟩
/-- **No pure column `starCol k N e` equals a proper pair point `starPairPt k N o d'` (`o ≠ d'`).** -/
lemma starCol_ne_starPairPt {k N : ℕ} (hk2 : 2 ≤ k) (hkN : k < N)
    {e o d' : Fin N} (ho : o ≠ d') : starCol k N e ≠ starPairPt k N o d' := fun h => by
  have hN1 : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hNq : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hcomb : starCol k N e = (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • starCol k N o +
      (1 - ((N - 1 : ℕ) : ℚ) / (N : ℚ)) • starCol k N d' := by rw [one_sub_pred_div (by omega)]; exact h
  obtain ⟨h1, h2⟩ := (starCol_isExtremePoint_relax hk2 hkN e).2 _ (subset_convexHull ℚ _ (Set.mem_range_self o))
    _ (subset_convexHull ℚ _ (Set.mem_range_self d')) _ (div_pos hN1 hNq)
    (by rw [div_lt_one hNq]; exact Nat.cast_lt.mpr (by omega)) hcomb
  exact ho (starCol_injective (by omega) hkN (h1.trans h2.symm))
/-- **For odd `N ≥ 3` and `2 ≤ k < N`, every even column `n^d` is an extreme point of `P_{k;N}`.** -/
theorem starCol_isExtremePoint_of_even {k N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N)
    (hk2 : 2 ≤ k) (hkN : k < N) (d : Fin N) (hdev : Even d.val) :
    IsExtremePoint (kStarPolytope k N) (starCol k N d) :=
  ⟨by rw [kStarPolytope_eq_convexHull_gen hN hNodd]; exact subset_convexHull ℚ _ (Or.inl ⟨d, hdev, rfl⟩),
   fun y hy z hz t ht0 ht1 hcomb => (starCol_isExtremePoint_relax hk2 hkN d).2
     y (kStarPolytope_subset_relax (by omega) hy) z (kStarPolytope_subset_relax (by omega) hz)
     t ht0 ht1 hcomb⟩
/-- **For odd `N ≥ 3` and `2 ≤ k < N`, no odd column `n^d` lies in `P_{k;N}`.** -/
theorem starCol_not_mem_kStarPolytope_of_odd {k N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N)
    (hk2 : 2 ≤ k) (hkN : k < N) (d : Fin N) (hdodd : Odd d.val) :
    starCol k N d ∉ kStarPolytope k N := fun hmem => by
  have hext : IsExtremePoint (kStarPolytope k N) (starCol k N d) :=
    ⟨hmem, fun y hy z hz t ht0 ht1 hcomb => (starCol_isExtremePoint_relax hk2 hkN d).2
      y (kStarPolytope_subset_relax (by omega) hy) z (kStarPolytope_subset_relax (by omega) hz)
      t ht0 ht1 hcomb⟩
  rw [kStarPolytope_eq_convexHull_gen hN hNodd] at hext
  rcases mem_of_isExtremePoint_convexHull hext with ⟨e, heev, heq⟩ | ⟨o, e, hoodd, heev, heq⟩
  · exact (Nat.not_even_iff_odd.mpr ((starCol_injective (by omega) hkN heq) ▸ hdodd)) heev
  · exact starCol_ne_starPairPt hk2 hkN (fun h => (Nat.not_even_iff_odd.mpr (h ▸ hoodd)) heev) heq
/-- **Upper bound on `c ⬝ᵥ starPairPt` from column bounds.** -/
lemma dot_starPairPt_le {k N : ℕ} (hN : 2 ≤ N) {c : Fin k → ℚ} {γ : ℚ} {o e : Fin N}
    (ho : c ⬝ᵥ starCol k N o ≤ γ) (he : c ⬝ᵥ starCol k N e ≤ γ) :
    c ⬝ᵥ starPairPt k N o e ≤ γ := by
  have h1 : (0 : ℚ) ≤ ((N - 1 : ℕ) : ℚ) / (N : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2 : (0 : ℚ) ≤ 1 / (N : ℚ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  unfold starPairPt; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have ha := mul_le_mul_of_nonneg_left ho h1; have hb := mul_le_mul_of_nonneg_left he h2
  have hγ : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * γ + (1 / (N : ℚ)) * γ = γ := by
    rw [← add_mul, pred_div_add_inv_eq_one (by omega : 1 ≤ N), one_mul]
  linarith
/-- **Equality characterization for `c ⬝ᵥ starPairPt` when both columns satisfy `≤ γ`.** -/
lemma dot_starPairPt_eq_iff {k N : ℕ} (hN : 2 ≤ N) {c : Fin k → ℚ} {γ : ℚ} {o e : Fin N}
    (ho : c ⬝ᵥ starCol k N o ≤ γ) (he : c ⬝ᵥ starCol k N e ≤ γ)
    (heq : c ⬝ᵥ starPairPt k N o e = γ) :
    c ⬝ᵥ starCol k N o = γ ∧ c ⬝ᵥ starCol k N e = γ := by
  have h1 : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have h2 : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
  unfold starPairPt at heq; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at heq
  have hγ : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * γ + (1 / (N : ℚ)) * γ = γ := by
    rw [← add_mul, pred_div_add_inv_eq_one (by omega : 1 ≤ N), one_mul]
  have ha : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * (c ⬝ᵥ starCol k N o) = (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * γ := by
    have := mul_le_mul_of_nonneg_left ho (le_of_lt h1); have := mul_le_mul_of_nonneg_left he (le_of_lt h2); linarith
  have hb : (1 / (N : ℚ)) * (c ⬝ᵥ starCol k N e) = (1 / (N : ℚ)) * γ := by linarith
  exact ⟨mul_left_cancel₀ (ne_of_gt h1) ha, mul_left_cancel₀ (ne_of_gt h2) hb⟩
/-- **Polynomial edge-extremality criterion:** if `p : ℚ[X]` of degree `≤ k` is nonnegative on
`{0, ..., N - 1}` and vanishes exclusively at `{d, d'}` (`d` odd, `d'` even), then `n^{d,d'}`
is an extreme point of `P_{k;N}`. -/
theorem starPairPt_isExtremePoint_of_edgePoly {k N : ℕ} (hN : 3 ≤ N) (hNodd : Odd N)
    (hk1 : 1 ≤ k) (hkN : k < N) (d d' : Fin N) (hdodd : Odd d.val) (hd'ev : Even d'.val)
    (p : ℚ[X]) (hdeg : p.natDegree ≤ k)
    (hnn : ∀ e : Fin N, 0 ≤ p.eval (e.val : ℚ))
    (hzero : ∀ e : Fin N, p.eval (e.val : ℚ) = 0 → e = d ∨ e = d')
    (hzd : p.eval (d.val : ℚ) = 0) (hzd' : p.eval (d'.val : ℚ) = 0) :
    IsExtremePoint (kStarPolytope k N) (starPairPt k N d d') := by
  have hdd' : d ≠ d' := fun h => (Nat.not_even_iff_odd.mpr (h ▸ hdodd)) hd'ev
  have hsumN := pred_div_add_inv_eq_one (by omega : 1 ≤ N); have hN1pos : (0 : ℚ) < ((N - 1 : ℕ) : ℚ) / (N : ℚ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hle_col : ∀ e : Fin N, polyStarNormal k N p ⬝ᵥ starCol k N e ≤ p.coeff 0 := fun e => by
    linarith [polyStarNormal_eval_starCol hkN hdeg e, hnn e]
  have hgen : ∀ v ∈ kStarGenSet k N, polyStarNormal k N p ⬝ᵥ v ≤ p.coeff 0 := by
    rintro _ (⟨e, _, rfl⟩ | ⟨o, e, _, _, rfl⟩)
    · exact hle_col e
    · exact dot_starPairPt_le (by omega) (hle_col o) (hle_col e)
  rw [kStarPolytope_eq_convexHull_gen hN hNodd]
  refine isExtremePoint_of_exposedFace (convexHull_min hgen (convex_le_dot _ _)) ?_
  rw [exposedFace_convexHull_eq hgen]
  have hpair : {v ∈ kStarGenSet k N | polyStarNormal k N p ⬝ᵥ v = p.coeff 0} =
      {starPairPt k N d d', starCol k N d'} := Set.ext fun v => by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨⟨e, heev, rfl⟩ | ⟨o, e, ho, heev, rfl⟩, hveq⟩
      · rcases hzero e (by linarith [polyStarNormal_eval_starCol hkN hdeg e]) with rfl | rfl
        · exact absurd heev (Nat.not_even_iff_odd.mpr hdodd)
        · exact Or.inr rfl
      · obtain ⟨ho_eq, he_eq⟩ := dot_starPairPt_eq_iff (by omega) (hle_col o) (hle_col e) hveq
        have hdo : o = d := (hzero o (by linarith [polyStarNormal_eval_starCol hkN hdeg o])).resolve_right
          fun h => (Nat.not_even_iff_odd.mpr (h ▸ ho)) hd'ev
        have hde : e = d' := (hzero e (by linarith [polyStarNormal_eval_starCol hkN hdeg e])).resolve_left
          fun h => (Nat.not_even_iff_odd.mpr (h ▸ hdodd)) heev
        subst hdo; subst hde; exact Or.inl rfl
    · rintro (rfl | rfl)
      · refine ⟨Or.inr ⟨d, d', hdodd, hd'ev, rfl⟩, ?_⟩
        unfold starPairPt; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 := polyStarNormal_eval_starCol hkN hdeg d; have h2 := polyStarNormal_eval_starCol hkN hdeg d'
        rw [hzd] at h1; rw [hzd'] at h2; linear_combination p.coeff 0 * hsumN -
          (((N - 1 : ℕ) : ℚ) / (N : ℚ)) * h1 - (1 / (N : ℚ)) * h2
      · exact ⟨Or.inl ⟨d', hd'ev, rfl⟩, by linarith [polyStarNormal_eval_starCol hkN hdeg d', hzd']⟩
  rw [hpair]; exact isExtremePoint_convexHull_pair fun h => by
    have hdiff : (((N - 1 : ℕ) : ℚ) / (N : ℚ)) • (starCol k N d - starCol k N d') = 0 := funext fun i => by
      have hi := congrFun h i
      simp only [starPairPt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linear_combination hi - (starCol k N d' i) * hsumN
    exact hdd' (starCol_injective hk1 hkN (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left (ne_of_gt hN1pos))))
end PolyhedralBridge
end PNP.Rauh17GraphDegreePolytopeCore
