/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FMP18TwoLevelConfigAndSimplicialCore
import PNP.FMP18BipartiteStabLowerBoundCore
import PNP.FMP18CorrConeAndLatticeUpperTheorem

/-!
# Bounds on the Number of 2-Level Polytopes, Cones, and Configurations — Complete Atlas (FMP18)

This zero-`Mathlib`-import atlas unifies the self-contained formalization over `ℚ`, `ℤ`, and `ℕ`
(zero `Real`, zero `MeasureTheory`, zero black-box external theorems) of Samuel Fiorini, Marco
Macchia, and Kanstantsin Pashkovich, *Bounds on the Number of 2-Level Polytopes, Cones, and
Configurations*, *Discrete & Computational Geometry* **65**(2):463–474 (2021),
`doi:10.1007/s00454-020-00181-4` (`arXiv:1806.06011`).

## Modules & Anchors

* `PNP.FMP18TwoLevelConfigAndSimplicialCore` (Section 2, anchored on
  `PNP.RationalPolyhedronBitSizeCore`): 2-level polytopes, cones, and configurations, Remark 3
  and its converse (`slackMatrix_isMaximalMd`, `exists_config_of_isMaximalMd`), Lemmas 4–6,
  Corollary 7, Lemmas 8–9, and Lemmas 10–11 via an inline flag-induction simplicial core and
  unit lower-triangular unimodularity, plus the `d + 1` homogenized-cone dimension witness.
* `PNP.FMP18BipartiteStabLowerBoundCore` (Section 3): inline bipartite `STAB(G)` integrality
  (equation (4)), facet-definingness with the `K₃` edge-facet witness, repaired Claim 12 and
  Lemma 14 (explicit bipartiteness hypothesis plus `K₃` refutation of the unguarded claim),
  Claim 13, inline balanced-bipartition counting (`d ≥ 17`, sharpness at `d = 16`), Theorem 15,
  and Corollary 16.
* `PNP.FMP18CorrConeAndLatticeUpperTheorem` (Sections 4–7): quadratic lift and Theorem 17
  (`2^{O(d³)}`), correlation cone and tightened Theorem 18 (`(D + 1)^D`, `D = d (d + 1) / 2`),
  Theorem 1 (`2^{O(d² log d)}` for 2-level polytopes and cones), inline lattice-index chain and
  Theorems 19 / 2 (`2^{O(d² log³ d)}`), and Section 7 (`k`-level upper bounds, exact monomial-span
  dimension `C(d + k + 1, k + 1) - d - 1` via Combinatorial Nullstellensatz refuting the
  printed `C(d + k + 1, k)`, and the infinite `d = 2, k = 3` trapezoid family).

## Literal `M_d` Corollaries & Unified Package

This module translates Theorems 17, 19, 2 and Corollary 16 into literal statements about
maximal elements of `M_d` (`IsMaximalMd` up to `PermEquiv`), and bundles every result of
Sections 1–7 into `FMP18TwoLevelPolytopeBoundsPackage`.
-/

set_option autoImplicit false

namespace PNP.FMP18TwoLevelPolytopeBoundsAtlas

open PNP.FMP18TwoLevelConfigAndSimplicialCore
open PNP.FMP18BipartiteStabLowerBoundCore
open PNP.FMP18CorrConeAndLatticeUpperTheorem

section MdBridges

/-- Reindexing rows and columns by bijections preserves `InMd`. -/
theorem inMd_submatrix {d : ℕ} {R C R' C' : Type*} [Fintype R] [Fintype C] [Fintype R']
    [Fintype C'] {S : Matrix R C ℚ} (hS : InMd d S) (eR : R' ≃ R) (eC : C' ≃ C) :
    InMd d (S.submatrix eR eC) := by
  refine ⟨fun i j => hS.zero_one (eR i) (eC j), ?_, fun i i' hii => ?_, fun j j' hjj => ?_⟩
  · rw [Matrix.rank_submatrix]
    exact hS.rank_eq
  · exact eR.injective (hS.row_inj (eR i) (eR i') fun j => by
      simpa using hii (eC.symm j))
  · exact eC.injective (hS.col_inj (eC j) (eC j') fun i => by
      simpa using hjj (eR.symm i))

/-- Reindexing rows and columns by bijections preserves `IsMaximalMd`. -/
theorem isMaximalMd_submatrix {d : ℕ} {R C R' C' : Type*} [Fintype R] [Fintype C] [Fintype R']
    [Fintype C'] {S : Matrix R C ℚ} (hS : IsMaximalMd d S) (eR : R' ≃ R) (eC : C' ≃ C) :
    IsMaximalMd d (S.submatrix eR eC) := by
  refine ⟨inMd_submatrix hS.1 eR eC, fun m n S' hS' f g hf hg hemb => ?_⟩
  have hsub := hS.2 m n S' hS' (f ∘ eR.symm) (g ∘ eC.symm)
    (hf.comp eR.symm.injective) (hg.comp eC.symm.injective) fun i j => by
      simpa using hemb (eR.symm i) (eC.symm j)
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := hsub.1 y
    exact ⟨eR.symm x, rfl⟩
  · intro z
    obtain ⟨w, rfl⟩ := hsub.2 z
    exact ⟨eC.symm w, rfl⟩

/-- **Theorem 17 for maximal elements of `M_d`.** Pairwise permutation-inequivalent maximal
`0/1` matrices of rank `d` number at most `2^{d · d(d+1)/2} ≤ 2^{d³}`. -/
theorem maximalMd_card_le_two_pow_cubic (d : ℕ) (I : Type) [Fintype I] (m n : I → ℕ)
    (S : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ) (hS : ∀ i, IsMaximalMd d (S i))
    (hne : ∀ i j, i ≠ j → ¬ PermEquiv (S i) (S j)) :
    Fintype.card I ≤ 2 ^ (d * (d * (d + 1) / 2)) ∧ Fintype.card I ≤ 2 ^ d ^ 3 := by
  choose A B hcfg hrest using fun i => exists_config_of_isMaximalMd (hS i)
  choose σ τ hdot using hrest
  exact theorem17 d I A B hcfg fun i j hij hle =>
    hne i j hij (permEquiv_of_linEquivConfig (σ i) (τ i) (hdot i) (σ j) (τ j) (hdot j) hle)

/-- **Theorems 19 and 2 for maximal elements of `M_d`.** Pairwise permutation-inequivalent
maximal `0/1` matrices of rank `d` number at most `2^{K d} · (K(K+1)/2 + 1)^{K(K+1)/2}` where
`K = d + ⌊log₂ d!⌋`, and at most `2^{5 d² (⌊log₂ d⌋ + 2)³} = 2^{O(d² log³ d)}`. -/
theorem maximalMd_card_le_latticeBound (d : ℕ) (I : Type) [Fintype I] (m n : I → ℕ)
    (S : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ) (hS : ∀ i, IsMaximalMd d (S i))
    (hne : ∀ i j, i ≠ j → ¬ PermEquiv (S i) (S j)) :
    Fintype.card I ≤ 2 ^ ((d + Nat.log 2 d.factorial) * d) *
      ((d + Nat.log 2 d.factorial) * (d + Nat.log 2 d.factorial + 1) / 2 + 1) ^
        ((d + Nat.log 2 d.factorial) * (d + Nat.log 2 d.factorial + 1) / 2) ∧
      Fintype.card I ≤ 2 ^ (5 * d ^ 2 * (Nat.log 2 d + 2) ^ 3) := by
  choose A B hcfg hrest using fun i => exists_config_of_isMaximalMd (hS i)
  choose σ τ hdot using hrest
  have hneq : ∀ i j, i ≠ j → ¬ LinEquivConfig (A i) (B i) (A j) (B j) := fun i j hij hle =>
    hne i j hij (permEquiv_of_linEquivConfig (σ i) (τ i) (hdot i) (σ j) (τ j) (hdot j) hle)
  exact ⟨theorem19 d I A B hcfg hneq, theorem2 d I A B hcfg hneq⟩

/-- **Corollary 16 for maximal elements of `M_d`.** For every `d ≥ 18`, there are at least
`2^{⌊(d-1)²/4⌋} / (2 · (d-1)!) = 2^{Ω(d²)}` pairwise permutation-inequivalent maximal elements
of `M_d`. -/
theorem maximalMd_exists_many_inequiv (d : ℕ) (hd : 18 ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (m n : I → ℕ)
      (S : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ),
      (∀ i, IsMaximalMd d (S i)) ∧ (∀ i j, i ≠ j → ¬ PermEquiv (S i) (S j)) ∧
      2 ^ ((d - 1) ^ 2 / 4) ≤ 2 * (d - 1).factorial * Fintype.card I := by
  classical
  obtain ⟨I, hI, A, B, hcfg, hneq, hcard⟩ := corollary16 d hd
  have hfinA : ∀ i, Fintype (A i) := fun i => (hcfg i).finite_left.fintype
  have hfinB : ∀ i, Fintype (B i) := fun i => (hcfg i).finite_right.fintype
  let eA : ∀ i, Fin (Fintype.card (A i)) ≃ A i := fun i => (Fintype.equivFin (A i)).symm
  let eB : ∀ i, Fin (Fintype.card (B i)) ≃ B i := fun i => (Fintype.equivFin (B i)).symm
  let S : ∀ i, Matrix (Fin (Fintype.card (A i))) (Fin (Fintype.card (B i))) ℚ :=
    fun i => (slackMatrix (A i) (B i)).submatrix (eA i) (eB i)
  refine ⟨I, hI, fun i => Fintype.card (A i), fun i => Fintype.card (B i), S, fun i => ?_,
    fun i j hij hp => ?_, hcard⟩
  · simpa using isMaximalMd_submatrix ((hcfg i).slackMatrix_isMaximalMd) (eA i) (eB i)
  · exact hneq i j hij (linEquivConfig_of_permEquiv (hcfg i) (hcfg j) (eA i) (eB i)
      (fun _ _ => rfl) (eA j) (eB j) (fun _ _ => rfl) hp)

end MdBridges

section AtlasPackage

/-- **Complete formalization bundle for FMP18.** Collects the main theorems from Sections 2–7
together with all formalized counterexamples and refutations (`K₃` non-bipartiteness for
Claim 12 / Lemma 14 and edge-facetness, `d = 16` threshold sharpness, `d + 1` homogenized-cone
dimension witness, Section 7 monomial-exponent refutation at `(d, k) = (4, 1)` and `d ≥ 4`, and
the infinite `d = 2, k = 3` trapezoid family). -/
structure FMP18TwoLevelPolytopeBoundsPackage : Prop where
  -- Remark 3: slack matrices of 2-level d-configurations are maximal in M_d
  remark3_forward : ∀ (d : ℕ) (A B : Set (Fin d → ℚ)) [Fintype A] [Fintype B],
    IsTwoLevelConfig A B → IsMaximalMd d (slackMatrix A B)
  -- Converse of Remark 3: maximal elements of M_d are slack matrices of 2-level d-configurations
  remark3_converse : ∀ (d : ℕ) (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℚ),
    IsMaximalMd d S → ∃ A B : Set (Fin d → ℚ), IsTwoLevelConfig A B ∧
      ∃ (σ : Fin m ≃ A) (τ : Fin n ≃ B),
        ∀ i j, (σ i : Fin d → ℚ) ⬝ᵥ (τ j : Fin d → ℚ) = S i j
  -- Lemma 4: maximal pair of a 2-level cone yields a 2-level configuration
  lemma4 : ∀ (d : ℕ) (A V K : Set (Fin d → ℚ)),
    IsMaxTwoLevelConePair A V K → IsPointedFullDim K → IsTwoLevelConfig A V
  -- Lemma 5 and its (d + 1)-dimensional homogenized-cone witness
  lemma5 : ∀ (d : ℕ) (H : Set ((Fin d → ℚ) × ℚ)) (V P : Set (Fin d → ℚ)),
    IsMaxTwoLevelPair H V P → FullDim P →
    IsTwoLevelConfig (homogRows H) (homogPts V) ∧
      Module.finrank ℚ (Submodule.span ℚ (homogPts V)) = d + 1
  -- Lemma 6: identical slack matrices up to permutations imply linear equivalence
  lemma6 : ∀ (d : ℕ) (A B A' B' : Set (Fin d → ℚ)),
    IsTwoLevelConfig A B → IsTwoLevelConfig A' B' → SameSlack A B A' B' →
    LinEquivConfig A B A' B'
  -- Corollary 7 (polytopes and cones)
  cor7_polytope : ∀ (d : ℕ) (H₁ H₂ : Set ((Fin d → ℚ) × ℚ)) (V₁ V₂ P₁ P₂ : Set (Fin d → ℚ)),
    IsMaxTwoLevelPair H₁ V₁ P₁ → FullDim P₁ → IsMaxTwoLevelPair H₂ V₂ P₂ → FullDim P₂ →
    LinEquivConfig (homogRows H₁) (homogPts V₁) (homogRows H₂) (homogPts V₂) →
    AffEquivSet P₁ P₂
  cor7_cone : ∀ (d : ℕ) (A V K A' V' K' : Set (Fin d → ℚ)),
    K = conicHull V → K' = conicHull V' → LinEquivConfig A V A' V' → LinEquivSet K K'
  -- Lemmas 8 and 9: normalization to 0/1 row or column vectors
  lemma8 : ∀ (d : ℕ) (A B : Set (Fin d → ℚ)), IsTwoLevelConfig A B →
    ∃ A' B', LinEquivConfig A B A' B' ∧ IsTwoLevelConfig A' B' ∧ A' ⊆ zeroOneVectors (Fin d)
  lemma9 : ∀ (d : ℕ) (A B : Set (Fin d → ℚ)), IsTwoLevelConfig A B →
    ∃ A' B', LinEquivConfig A B A' B' ∧ IsTwoLevelConfig A' B' ∧ B' ⊆ zeroOneVectors (Fin d)
  -- Lemmas 10 and 11: 0/1-against-ℤ normalizations via the inline flag core
  lemma10 : ∀ (d : ℕ) (H : Set ((Fin d → ℚ) × ℚ)) (V P : Set (Fin d → ℚ)),
    IsMaxTwoLevelPair H V P → FullDim P →
    ∃ C D : Set (Fin d ⊕ Unit → ℚ), LinEquivConfig (homogRows H) (homogPts V) C D ∧
      IsTwoLevelConfig C D ∧ C ⊆ zeroOneVectors (Fin d ⊕ Unit) ∧ D ⊆ intVectors (Fin d ⊕ Unit)
  lemma11 : ∀ (d : ℕ) (A V K : Set (Fin d → ℚ)),
    IsMaxTwoLevelConePair A V K → IsPointedFullDim K →
    ∃ C D, LinEquivConfig A V C D ∧ IsTwoLevelConfig C D ∧
      C ⊆ zeroOneVectors (Fin d) ∧ D ⊆ intVectors (Fin d)
  -- Equation (4): bipartite STAB(G) integrality and 2-levelness
  stab_integrality : ∀ (d : ℕ) (G : SimpleGraph (Fin d)) (side : Fin d → Bool),
    IsSideMap G side → (∀ v, ∃ u, G.Adj v u) →
    STAB G = edgePolytope G ∧ IsTwoLevelPolytope (STAB G)
  -- Repaired Claim 12 and K₃ refutation of the unguarded statement
  claim12_repaired : ∀ (d : ℕ) (G : SimpleGraph (Fin d)) (side : Fin d → Bool),
    IsSideMap G side → MinDegTwo G → ∀ x : Fin d → ℚ, IsSimpleVertex (STAB G) x ↔ x = 0
  claim12_triangle_counterexample :
    MinDegTwo (⊤ : SimpleGraph (Fin 3)) ∧
      (∃ x : Fin 3 → ℚ, x ≠ 0 ∧ IsSimpleVertex (STAB (⊤ : SimpleGraph (Fin 3))) x) ∧
      ¬IsFacetDefining (STAB (⊤ : SimpleGraph (Fin 3))) (edgeFn 0 1)
  -- Claim 13 and repaired Lemma 14
  claim13 : ∀ (d : ℕ) (G : SimpleGraph (Fin d)) {x : Fin d → ℚ},
    x ∈ stabVerts G → x ≠ 0 → (SpansEdge (STAB G) 0 x ↔ ∃ v, x = unitVec v)
  lemma14_repaired : ∀ (d : ℕ) (G₁ G₂ : SimpleGraph (Fin d)) (side₂ : Fin d → Bool),
    IsSideMap G₂ side₂ → MinDegTwo G₂ → (AffEquivSet (STAB G₁) (STAB G₂) ↔ Nonempty (G₁ ≃g G₂))
  -- Theorem 15, Corollary 16, and M_d lower bound (plus d = 16 threshold sharpness)
  theorem15 : ∀ d : ℕ, 17 ≤ d →
    ∃ (I : Type) (_ : Fintype I) (P : I → Set (Fin d → ℚ)),
      (∀ i, IsTwoLevelPolytope (P i)) ∧ (∀ i j, i ≠ j → ¬AffEquivSet (P i) (P j)) ∧
      2 ^ (d ^ 2 / 4) ≤ 2 * d.factorial * Fintype.card I
  corollary16_configs : ∀ d : ℕ, 18 ≤ d →
    ∃ (I : Type) (_ : Fintype I) (A B : I → Set (Fin d → ℚ)),
      (∀ i, IsTwoLevelConfig (A i) (B i)) ∧
      (∀ i j, i ≠ j → ¬LinEquivConfig (A i) (B i) (A j) (B j)) ∧
      2 ^ ((d - 1) ^ 2 / 4) ≤ 2 * (d - 1).factorial * Fintype.card I
  corollary16_Md : ∀ d : ℕ, 18 ≤ d →
    ∃ (I : Type) (_ : Fintype I) (m n : I → ℕ) (S : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ),
      (∀ i, IsMaximalMd d (S i)) ∧ (∀ i j, i ≠ j → ¬PermEquiv (S i) (S j)) ∧
      2 ^ ((d - 1) ^ 2 / 4) ≤ 2 * (d - 1).factorial * Fintype.card I
  -- Theorem 17 (configs and M_d)
  theorem17_configs : ∀ (d : ℕ) (I : Type) [Fintype I] (A B : I → Set (Fin d → ℚ)),
    (∀ i, IsTwoLevelConfig (A i) (B i)) →
    (∀ i j, i ≠ j → ¬LinEquivConfig (A i) (B i) (A j) (B j)) →
    Fintype.card I ≤ 2 ^ (d * (d * (d + 1) / 2)) ∧ Fintype.card I ≤ 2 ^ d ^ 3
  theorem17_Md : ∀ (d : ℕ) (I : Type) [Fintype I] (m n : I → ℕ)
    (S : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ), (∀ i, IsMaximalMd d (S i)) →
    (∀ i j, i ≠ j → ¬PermEquiv (S i) (S j)) →
    Fintype.card I ≤ 2 ^ (d * (d * (d + 1) / 2)) ∧ Fintype.card I ≤ 2 ^ d ^ 3
  -- Theorem 18 and Theorem 1 (polytopes and cones)
  theorem18 : ∀ (d : ℕ) (I : Type) [Fintype I] (A B : I → Set (Fin d → ℚ)),
    (∀ i, IsTwoLevelConfig (A i) (B i)) → (∀ i, A i ⊆ zeroOneVectors (Fin d)) →
    (∀ i, B i ⊆ intVectors (Fin d)) → (∀ i j, i ≠ j → ¬SameSlack (A i) (B i) (A j) (B j)) →
    Fintype.card I ≤ (d * (d + 1) / 2 + 1) ^ (d * (d + 1) / 2) ∧
      Fintype.card I ≤ 2 ^ (d ^ 2 * (2 * Nat.log 2 d + 2))
  theorem1_polytopes : ∀ (d : ℕ) (I : Type) [Fintype I] (P : I → Set (Fin d → ℚ)),
    (∀ i, IsTwoLevelPolytope (P i)) → (∀ i j, i ≠ j → ¬AffEquivSet (P i) (P j)) →
    Fintype.card I ≤ ((d + 1) * (d + 2) / 2 + 1) ^ ((d + 1) * (d + 2) / 2) ∧
      Fintype.card I ≤ 2 ^ ((d + 1) ^ 2 * (2 * Nat.log 2 (d + 1) + 2))
  theorem1_cones : ∀ (d : ℕ) (I : Type) [Fintype I] (K : I → Set (Fin d → ℚ)),
    (∀ i, IsTwoLevelCone (K i)) → (∀ i j, i ≠ j → ¬LinEquivSet (K i) (K j)) →
    Fintype.card I ≤ (d * (d + 1) / 2 + 1) ^ (d * (d + 1) / 2) ∧
      Fintype.card I ≤ 2 ^ (d ^ 2 * (2 * Nat.log 2 d + 2))
  -- Theorems 19 and 2 (configs and M_d)
  theorem19_and_2_configs : ∀ (d : ℕ) (I : Type) [Fintype I] (A B : I → Set (Fin d → ℚ)),
    (∀ i, IsTwoLevelConfig (A i) (B i)) →
    (∀ i j, i ≠ j → ¬LinEquivConfig (A i) (B i) (A j) (B j)) →
    Fintype.card I ≤ 2 ^ ((d + Nat.log 2 d.factorial) * d) *
      ((d + Nat.log 2 d.factorial) * (d + Nat.log 2 d.factorial + 1) / 2 + 1) ^
        ((d + Nat.log 2 d.factorial) * (d + Nat.log 2 d.factorial + 1) / 2) ∧
      Fintype.card I ≤ 2 ^ (5 * d ^ 2 * (Nat.log 2 d + 2) ^ 3)
  theorem19_and_2_Md : ∀ (d : ℕ) (I : Type) [Fintype I] (m n : I → ℕ)
    (S : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ), (∀ i, IsMaximalMd d (S i)) →
    (∀ i j, i ≠ j → ¬PermEquiv (S i) (S j)) →
    Fintype.card I ≤ 2 ^ ((d + Nat.log 2 d.factorial) * d) *
      ((d + Nat.log 2 d.factorial) * (d + Nat.log 2 d.factorial + 1) / 2 + 1) ^
        ((d + Nat.log 2 d.factorial) * (d + Nat.log 2 d.factorial + 1) / 2) ∧
      Fintype.card I ≤ 2 ^ (5 * d ^ 2 * (Nat.log 2 d + 2) ^ 3)
  -- Section 7: corrected k-level upper bounds, exact dimension, refutation, and trapezoids
  sec7_kLevel_configs : ∀ (d k : ℕ) (I : Type) [Fintype I] (A B : I → Set (Fin d → ℚ)),
    (∀ i, KLevelConfig k (A i) (B i)) →
    (∀ i j, i ≠ j → ¬LinEquivConfig (A i) (B i) (A j) (B j)) →
    Fintype.card I ≤ ((k + 1) ^ d) ^ ((d + k + 1).choose (k + 1) - d - 1)
  sec7_kLevel_polytopes : ∀ (d k : ℕ), 1 ≤ k → ∀ (I : Type) [Fintype I]
    (P : I → Set (Fin d → ℚ)), (∀ i, KLevelPolytope k (P i)) →
    (∀ i j, i ≠ j → ¬AffEquivSet (P i) (P j)) →
    Fintype.card I ≤ ((k + 1) ^ (d + 1)) ^ ((d + k + 2).choose (k + 1) - d - 2)
  sec7_monomial_dim_and_erratum :
    (∀ d k : ℕ, Module.finrank ℚ
      (Submodule.span ℚ (kLevelMonomialVec k '' kLevelVectors k (Fin d))) =
        (d + k + 1).choose (k + 1) - d - 1) ∧
      (∀ d : ℕ, 4 ≤ d → (d + 2).choose 1 < (d + 2).choose 2 - d - 1)
  sec7_infinite_trapezoids : ∀ N : ℕ,
    ∃ (P : Fin N → Set (Fin 2 → ℚ)) (H : Fin N → Set ((Fin 2 → ℚ) × ℚ))
      (V : Fin N → Set (Fin 2 → ℚ)),
      (∀ i, (H i).Finite ∧ (V i).Finite ∧ FullDim (P i) ∧
        P i = polyhedronOf (H i) ∧ P i = convexHull ℚ (V i) ∧
        ({q | ∃ h ∈ H i, ∃ v ∈ V i, q = slackAt h v}).Finite ∧
        ({q | ∃ h ∈ H i, ∃ v ∈ V i, q = slackAt h v}).ncard ≤ 3) ∧
      (∀ i j, i ≠ j → ¬AffEquivSet (P i) (P j))

/-- Canonical proof witness of `FMP18TwoLevelPolytopeBoundsPackage`. -/
theorem fmp18TwoLevelPolytopeBoundsPackage : FMP18TwoLevelPolytopeBoundsPackage where
  remark3_forward d A B _ _ h := by simpa using h.slackMatrix_isMaximalMd
  remark3_converse d m n S hS := exists_config_of_isMaximalMd hS
  lemma4 _ A V K h hK := h.isTwoLevelConfig hK
  lemma5 _ H V P h hfd :=
    ⟨h.homog_isTwoLevelConfig hfd, by simpa using (lemma5_homogCone_finrank_and_witness h hfd).1⟩
  lemma6 _ _ _ _ _ h h' hs := linEquivConfig_of_sameSlack h h' hs
  cor7_polytope _ _ _ _ _ _ _ h₁ hf₁ h₂ hf₂ he :=
    affEquivSet_of_linEquivConfig_homog h₁ hf₁ h₂ hf₂ he
  cor7_cone _ _ _ _ _ _ _ hK hK' he := linEquivSet_of_linEquivConfig hK hK' he
  lemma8 _ _ _ h := by
    obtain ⟨A', B', h1, h2, h3, -⟩ := h.exists_linEquiv_zeroOne_left
    exact ⟨A', B', h1, h2, h3⟩
  lemma9 _ _ _ h := by
    obtain ⟨A', B', h1, h2, h3, -⟩ := h.exists_linEquiv_zeroOne_right
    exact ⟨A', B', h1, h2, h3⟩
  lemma10 _ _ _ _ h hfd := h.exists_zeroOne_int_config hfd
  lemma11 _ _ _ _ h hK := h.exists_zeroOne_int_config hK
  stab_integrality _ G side hside hadj :=
    ⟨STAB_eq_edgePolytope G hside hadj, isTwoLevelPolytope_STAB G hside⟩
  claim12_repaired _ G side hside hmin x := isSimpleVertex_STAB_iff G hside hmin x
  claim12_triangle_counterexample :=
    ⟨claim12_fails_for_triangle.1, claim12_fails_for_triangle.2, not_isFacetDefining_edgeFn_triangle⟩
  claim13 _ G _ hx hne := spansEdge_zero_iff G hx hne
  lemma14_repaired _ _ _ _ h₂ m₂ := affEquivSet_STAB_iff_iso h₂ m₂
  theorem15 d hd := theorem15 d hd
  corollary16_configs d hd := corollary16 d hd
  corollary16_Md d hd := maximalMd_exists_many_inequiv d hd
  theorem17_configs d I _ A B hcfg hne := theorem17 d I A B hcfg hne
  theorem17_Md d I _ m n S hS hne := maximalMd_card_le_two_pow_cubic d I m n S hS hne
  theorem18 d I _ A B hcfg hA hB hne := theorem18 d I A B hcfg hA hB hne
  theorem1_polytopes d I _ P hP hne := theorem1_polytope d I P hP hne
  theorem1_cones d I _ K hK hne := theorem1_cone d I K hK hne
  theorem19_and_2_configs d I _ A B hcfg hne :=
    ⟨theorem19 d I A B hcfg hne, theorem2 d I A B hcfg hne⟩
  theorem19_and_2_Md d I _ m n S hS hne := maximalMd_card_le_latticeBound d I m n S hS hne
  sec7_kLevel_configs d k I _ A B hcfg hne := kLevelConfig_card_le_fin d k I A B hcfg hne
  sec7_kLevel_polytopes d k hk I _ P hP hne := kLevelPolytope_card_le_fin d hk I P hP hne
  sec7_monomial_dim_and_erratum :=
    ⟨fun d k => kLevel_finrank_span_monomialVec d k, fun _ hd => sec7_printed_exponent_lt_actual_at_one hd⟩
  sec7_infinite_trapezoids N := trapezoid_exists_arbitrary_many N

end AtlasPackage

end PNP.FMP18TwoLevelPolytopeBoundsAtlas
