/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Simplicial `𝔽₂`-Coboundary & Cosystolic Expansion Core

This module formalizes finite pure `d`-dimensional simplicial complexes, Garland-weighted face
probability measures, `𝔽₂`-cochains, the augmented simplicial coboundary operator `δ^k`,
nilpotency `δ^{k+1} ∘ δ^k = 0`, normalized coboundary expansion `h^k(X; 𝔽₂)`, and
`(ε, μ)`-cosystolic expansion:

1. **Pure Simplicial Complexes & Garland Face Measures (`PureSimplicialComplex n d`):**
   - Represents a pure `d`-dimensional simplicial complex on `Fin n` by its nonempty `Finset` of
     `(d + 1)`-element top-simplices (`topFaces`), deriving `k`-faces (`faces X k`), top-face
     incidence multiplicities (`rawWeight X σ`), and normalized Garland face probabilities
     (`faceProb X k σ`).
   - Proves exact double-counting (`sum_rawWeight_eq`), probability normalization
     (`sum_faceProb_eq_one`), and the upward incidence marginal law (`sum_rawWeight_supset`).
2. **`𝔽₂`-Cochains, Augmented Coboundary `δ^k`, & `δ^{k+1} ∘ δ^k = 0`:**
   - Defines `Cochain n := Finset (Fin n) → ZMod 2`, the augmented `(-1)`-coboundary
     `augCoboundary`, and the `k`-coboundary `coboundary X k` (`δ^k`).
   - Proves additivity (`coboundary_add`), augmentation vanishing
     (`coboundary_augCoboundary_eq_zero`), general nilpotency `δ^{k+1} ∘ δ^k = 0`
     (`coboundary_coboundary_eq_zero`), and `B^k ⊆ Z^k` (`isCoboundary_imp_isCocycle`).
3. **Coboundary vs. Cosystolic Expansion (`HasCoboundaryExpansion`, `HasCosystolicExpansion`):**
   - Defines normalized cochain norm (`cochainNorm`), coboundary distance (`coboundaryDist`),
     cocycle distance (`cocycleDist`), coboundary expansion `HasCoboundaryExpansion X k β`, and
     cosystolic expansion `HasCosystolicExpansion X k ε μ`.
   - Proves that positive coboundary expansion implies vanishing cohomology `H^k(X; 𝔽₂) = 0`
     (`vanishing_cohomology_of_coboundaryExpansion`) and cosystolic expansion for every systole
     parameter (`hasCosystolicExpansion_of_coboundaryExpansion`), with converse under vanishing
     cohomology (`hasCoboundaryExpansion_of_cosystolic_and_vanishing`).
4. **Meshulam–Wallach Complete-Complex Bound (`h^k(K_n^{(d)}; 𝔽₂) ≥ n / (n - k - 1)`) & Strict
   `K_4` Witness:**
   - Proves the general Meshulam–Wallach (*Random Structures & Algorithms* 2009) cone-contraction
     lower bound on `K_n^{(d)}` for all `0 ≤ k < d` and `d + 1 ≤ n`: unnormalized
     `n · dist_H(f, B^k) ≤ (k + 2) · |δ^k f|` (`meshulam_wallach_unnormalized`) and normalized
     `HasCoboundaryExpansion (completeComplex n d h) k (n / (n - k - 1))`
     (`meshulam_wallach_completeComplex_coboundaryExpansion`).
   - Proves by choice-free `decide` that the lower bound is **strict** in general: on `K_4^{(2)}`
     at `k = 1`, exact normalized coboundary expansion is `3 > 2 = 4 / (4 - 1 - 1)`
     (`k4_k1_exact_coboundary_gt_mw_bound`).
5. **Triangulated Cylinder `S^1 × I` Guard & Coboundary-vs-Cosystolic Separation:**
   - Constructs the finite 6-vertex, 12-edge, 6-triangle triangulated cylinder `cylinderComplex`
     (`S^1 × I`), proving by `decide` that it has positive `0`-coboundary expansion `h^0 ≥ 8 / 9`
     (`cylinderComplex_h0_expansion`), non-vanishing `H^1(S^1 × I; 𝔽₂) ≠ 0`
     (`cylinderComplex_nonvanishing_H1`), hence `h^1 = 0` (`cylinderComplex_h1_eq_zero`), while
     still being a `(3, 2 / 9)`-cosystolic expander in dimension `1`
     (`cylinderComplex_cosystolic_separation`).

## Prior-Art Attribution & Scope

This formalization extends high-dimensional expander coboundary/cosystolic theory over arbitrary
dimension `d` and `𝔽₂` coefficients. We explicitly acknowledge prior Lean 4 formalizations of
1-cochain group-norm coboundary Cheeger constants and the Kozlov staircase in
`https://github.com/TauCetiProject/TauCeti` (`CoboundaryExpansion/*`) and weighted simplicial
face/coset-complex definitions in `https://github.com/facebookresearch/atlas-lean`
(`CosetComplex.lean`, `WeightedSimplicialFaceLaws.lean`).

## References

- Nathan Linial and Roy Meshulam (2006), *Homological connectivity of random 2-complexes*,
  *Combinatorica* 26(4):475–487, `doi:10.1007/s00493-006-0027-9`.
- Roy Meshulam and Nathan Wallach (2009), *Homological connectivity of random k-dimensional
  complexes*, *Random Structures & Algorithms* 34(3):408–417, `doi:10.1002/rsa.20238`.
- Mikhail Gromov (2010), *Singularities, expanders and topology of maps. Part 2: from
  combinatorics to topology via algebraic isoperimetry*, *Geom. Funct. Anal.* 20(2):416–526,
  `doi:10.1007/s00039-010-0073-8`.
- Tali Kaufman, David Kazhdan, and Alexander Lubotzky (2016), *Isoperimetric inequalities for
  Ramanujan complexes and topological expanders*, *Geom. Funct. Anal.* 26(1):250–287,
  `doi:10.1007/s00039-016-0362-y`.
- Shai Evra and Tali Kaufman (2016 / 2023), *Bounded degree cosystolic expanders of every
  dimension*, *STOC 2016*, pp. 36–48, `doi:10.1145/2897518.2897543`; *J. Amer. Math. Soc.*
  36(1):141–194 (2023), `doi:10.1090/jams/1019`.
-/

set_option autoImplicit false

namespace PNP.SimplicialCoboundaryExpansionCore

open scoped BigOperators

/-! ## Section 1: Pure `d`-Dimensional Simplicial Complexes and Garland Face Weights -/

/-- A finite pure `d`-dimensional simplicial complex on vertex set `Fin n`, specified by its
nonempty finite set `topFaces` of `(d + 1)`-element top-dimensional simplices. -/
structure PureSimplicialComplex (n d : Nat) where
  -- The top-dimensional `d`-simplices (each of cardinality `d + 1`).
  topFaces : Finset (Finset (Fin n))
  -- At least one top-dimensional simplex exists.
  topFaces_nonempty : topFaces.Nonempty
  -- Every top-dimensional simplex has cardinality `d + 1`.
  topFaces_card : ∀ τ ∈ topFaces, τ.card = d + 1

/-- The `k`-dimensional faces (cardinality `k + 1`) of a pure `d`-dimensional simplicial complex,
obtained by downward closure of `X.topFaces`. -/
def faces {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) : Finset (Finset (Fin n)) :=
  X.topFaces.biUnion (fun τ => τ.powersetCard (k + 1))

/-- Characterization of membership in `faces X k`: cardinality `k + 1` and containment in some
top-dimensional simplex of `X`. -/
theorem mem_faces_iff {n d k : Nat} (X : PureSimplicialComplex n d) (σ : Finset (Fin n)) :
    σ ∈ faces X k ↔ σ.card = k + 1 ∧ ∃ τ ∈ X.topFaces, σ ⊆ τ := by
  unfold faces
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨τ, hτ, hsub, hcard⟩
    exact ⟨hcard, τ, hτ, hsub⟩
  · rintro ⟨hcard, τ, hτ, hsub⟩
    exact ⟨τ, hτ, hsub, hcard⟩

/-- Every face in `faces X k` has cardinality `k + 1`. -/
theorem card_of_mem_faces {n d k : Nat} (X : PureSimplicialComplex n d) {σ : Finset (Fin n)}
    (hσ : σ ∈ faces X k) : σ.card = k + 1 :=
  ((mem_faces_iff X σ).mp hσ).1

/-- Downward closure of simplicial faces: any `(j + 1)`-element subset of a `k`-face is a
`j`-face. -/
theorem faces_down_closed {n d j k : Nat} (X : PureSimplicialComplex n d) {σ ρ : Finset (Fin n)}
    (hσ : σ ∈ faces X k) (hsub : ρ ⊆ σ) (hcard : ρ.card = j + 1) : ρ ∈ faces X j := by
  rw [mem_faces_iff] at hσ ⊢
  rcases hσ with ⟨_, τ, hτ, hστ⟩
  exact ⟨hcard, τ, hτ, Finset.Subset.trans hsub hστ⟩

/-- Deleting a vertex from a `(k + 1)`-face yields a `k`-face. -/
theorem erase_mem_faces {n d k : Nat} (X : PureSimplicialComplex n d) {τ : Finset (Fin n)}
    {v : Fin n} (hτ : τ ∈ faces X (k + 1)) (hv : v ∈ τ) : τ.erase v ∈ faces X k := by
  apply faces_down_closed X hτ (Finset.erase_subset v τ)
  rw [Finset.card_erase_of_mem hv, card_of_mem_faces X hτ]
  omega

/-- The `d`-faces of a pure `d`-dimensional complex coincide with `X.topFaces`. -/
theorem faces_top {n d : Nat} (X : PureSimplicialComplex n d) : faces X d = X.topFaces := by
  ext σ
  rw [mem_faces_iff]
  constructor
  · rintro ⟨hcard, τ, hτ, hsub⟩
    have heq : σ = τ := Finset.eq_of_subset_of_card_le hsub (by rw [X.topFaces_card τ hτ, hcard])
    simpa [heq] using hτ
  · intro hσ
    exact ⟨X.topFaces_card σ hσ, σ, hσ, Finset.Subset.refl σ⟩

/-- Raw top-face multiplicity `w(σ)`: the number of top-simplices of `X` containing `σ`. -/
def rawWeight {n d : Nat} (X : PureSimplicialComplex n d) (σ : Finset (Fin n)) : Nat :=
  (X.topFaces.filter (fun τ => σ ⊆ τ)).card

/-- Every `k`-face of a pure simplicial complex has strictly positive raw weight. -/
theorem rawWeight_pos_of_mem_faces {n d k : Nat} (X : PureSimplicialComplex n d)
    {σ : Finset (Fin n)} (hσ : σ ∈ faces X k) : 0 < rawWeight X σ := by
  rcases ((mem_faces_iff X σ).mp hσ).2 with ⟨τ, hτ, hsub⟩
  exact Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr ⟨hτ, hsub⟩⟩

/-- Every top-face has raw weight `1`. -/
theorem rawWeight_topFace {n d : Nat} (X : PureSimplicialComplex n d) {τ : Finset (Fin n)}
    (hτ : τ ∈ X.topFaces) : rawWeight X τ = 1 := by
  unfold rawWeight
  have hfilt : X.topFaces.filter (fun τ' => τ ⊆ τ') = {τ} := by
    ext τ'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hτ', hsub⟩
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [X.topFaces_card τ hτ, X.topFaces_card τ' hτ'])).symm
    · intro heq
      rw [heq]
      exact ⟨hτ, Finset.Subset.refl τ⟩
  rw [hfilt, Finset.card_singleton]

/-- Exact double-counting identity for raw weights across all `k`-faces:
`∑_{σ ∈ X(k)} w(σ) = C(d + 1, k + 1) · |X(d)|`. -/
theorem sum_rawWeight_eq {n d k : Nat} (X : PureSimplicialComplex n d) :
    ∑ σ ∈ faces X k, rawWeight X σ = Nat.choose (d + 1) (k + 1) * X.topFaces.card := by
  have hstep1 :
      ∑ σ ∈ faces X k, rawWeight X σ =
        ∑ σ ∈ faces X k, ∑ τ ∈ X.topFaces, if σ ⊆ τ then (1 : Nat) else 0 := by
    apply Finset.sum_congr rfl
    intro σ _
    unfold rawWeight
    rw [Finset.card_filter]
  rw [hstep1, Finset.sum_comm]
  have hstep2 :
      ∀ τ ∈ X.topFaces,
        (∑ σ ∈ faces X k, if σ ⊆ τ then (1 : Nat) else 0) = Nat.choose (d + 1) (k + 1) := by
    intro τ hτ
    rw [← Finset.card_filter]
    have hfilt : (faces X k).filter (fun σ => σ ⊆ τ) = τ.powersetCard (k + 1) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_powersetCard, mem_faces_iff]
      constructor
      · rintro ⟨⟨hcard, _⟩, hsub⟩
        exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨hcard, τ, hτ, hsub⟩, hsub⟩
    rw [hfilt, Finset.card_powersetCard, X.topFaces_card τ hτ]
  calc
    ∑ τ ∈ X.topFaces, ∑ σ ∈ faces X k, (if σ ⊆ τ then (1 : Nat) else 0)
        = ∑ _τ ∈ X.topFaces, Nat.choose (d + 1) (k + 1) := Finset.sum_congr rfl hstep2
    _ = X.topFaces.card * Nat.choose (d + 1) (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose (d + 1) (k + 1) * X.topFaces.card := Nat.mul_comm _ _

/-- Upward incidence marginal identity: for `k < d` and any `k`-face `σ`, summing `rawWeight` over
all `(k + 1)`-faces `τ ⊇ σ` yields `(d - k) · rawWeight X σ`. -/
theorem sum_rawWeight_supset {n d k : Nat} (X : PureSimplicialComplex n d) (hk : k < d)
    {σ : Finset (Fin n)} (hσ : σ ∈ faces X k) :
    ∑ τ ∈ (faces X (k + 1)).filter (fun τ => σ ⊆ τ), rawWeight X τ = (d - k) * rawWeight X σ := by
  have hσ_card : σ.card = k + 1 := card_of_mem_faces X hσ
  have hstep1 :
      ∑ τ ∈ (faces X (k + 1)).filter (fun τ => σ ⊆ τ), rawWeight X τ =
        ∑ τ ∈ (faces X (k + 1)).filter (fun τ => σ ⊆ τ),
          ∑ ω ∈ X.topFaces, if τ ⊆ ω then (1 : Nat) else 0 := by
    apply Finset.sum_congr rfl
    intro τ _
    unfold rawWeight
    rw [Finset.card_filter]
  rw [hstep1, Finset.sum_comm]
  have hinner :
      ∀ ω ∈ X.topFaces,
        (∑ τ ∈ (faces X (k + 1)).filter (fun τ => σ ⊆ τ), if τ ⊆ ω then (1 : Nat) else 0) =
          if σ ⊆ ω then d - k else 0 := by
    intro ω hω
    rw [← Finset.card_filter]
    by_cases hσω : σ ⊆ ω
    · simp only [hσω, ↓reduceIte]
      have hcard_eq :
          (ω \ σ).card =
            (((faces X (k + 1)).filter (fun τ => σ ⊆ τ)).filter (fun τ => τ ⊆ ω)).card := by
        apply Finset.card_bij (fun v _ => insert v σ)
        · intro v hv
          rw [Finset.mem_sdiff] at hv
          simp only [Finset.mem_filter, mem_faces_iff]
          refine ⟨⟨⟨?_, ω, hω, ?_⟩, Finset.subset_insert v σ⟩, ?_⟩
          · rw [Finset.card_insert_of_notMem hv.2, hσ_card]
          · exact Finset.insert_subset hv.1 hσω
          · exact Finset.insert_subset hv.1 hσω
        · intro v₁ hv₁ v₂ hv₂ heq
          rw [Finset.mem_sdiff] at hv₁ hv₂
          have hv1_in : v₁ ∈ insert v₂ σ := by rw [← heq]; exact Finset.mem_insert_self v₁ σ
          rcases Finset.mem_insert.mp hv1_in with rfl | hmem
          · rfl
          · exact False.elim (hv₁.2 hmem)
        · intro τ hτ
          simp only [Finset.mem_filter] at hτ
          have hτ_card : τ.card = k + 2 := card_of_mem_faces X hτ.1.1
          have hsdiff_card : (τ \ σ).card = 1 := by
            rw [Finset.card_sdiff_of_subset hτ.1.2, hτ_card, hσ_card]
            omega
          rcases Finset.card_eq_one.mp hsdiff_card with ⟨v, hv⟩
          have hv_in_sdiff : v ∈ τ \ σ := by rw [hv]; exact Finset.mem_singleton_self v
          rw [Finset.mem_sdiff] at hv_in_sdiff
          refine ⟨v, Finset.mem_sdiff.mpr ⟨hτ.2 hv_in_sdiff.1, hv_in_sdiff.2⟩, ?_⟩
          ext x
          simp only [Finset.mem_insert]
          constructor
          · rintro (rfl | hx)
            · exact hv_in_sdiff.1
            · exact hτ.1.2 hx
          · intro hx
            by_cases hxσ : x ∈ σ
            · exact Or.inr hxσ
            · left
              have hx_in : x ∈ τ \ σ := Finset.mem_sdiff.mpr ⟨hx, hxσ⟩
              rw [hv] at hx_in
              exact Finset.mem_singleton.mp hx_in
      rw [← hcard_eq, Finset.card_sdiff_of_subset hσω, X.topFaces_card ω hω, hσ_card]
      omega
    · simp only [hσω, ↓reduceIte]
      apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro τ hτ hτω
      simp only [Finset.mem_filter] at hτ
      exact hσω (Finset.Subset.trans hτ.2 hτω)
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  unfold rawWeight
  exact Nat.mul_comm _ _

/-- Total raw weight denominator `C(d + 1, k + 1) · |X(d)|` normalizing `faceProb X k`. -/
def totalRawWeight {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) : Nat :=
  Nat.choose (d + 1) (k + 1) * X.topFaces.card

/-- The normalization denominator `totalRawWeight X k` is strictly positive whenever `k ≤ d`. -/
theorem totalRawWeight_pos {n d k : Nat} (X : PureSimplicialComplex n d) (hk : k ≤ d) :
    0 < totalRawWeight X k := by
  unfold totalRawWeight
  exact Nat.mul_pos (Nat.choose_pos (by omega)) X.topFaces_nonempty.card_pos

/-- Garland normalized probability weight on `k`-faces:
`μ_k(σ) = w(σ) / (C(d + 1, k + 1) · |X(d)|)`. -/
noncomputable def faceProb {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (σ : Finset (Fin n)) : ℝ :=
  (rawWeight X σ : ℝ) / (totalRawWeight X k : ℝ)

/-- Garland face probabilities are nonnegative. -/
theorem faceProb_nonneg {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (σ : Finset (Fin n)) : 0 ≤ faceProb X k σ := by
  unfold faceProb
  positivity

/-- Garland face probabilities are strictly positive on `k`-faces (`k ≤ d`). -/
theorem faceProb_pos {n d k : Nat} (X : PureSimplicialComplex n d) (hk : k ≤ d)
    {σ : Finset (Fin n)} (hσ : σ ∈ faces X k) : 0 < faceProb X k σ := by
  unfold faceProb
  have hnum : (0 : ℝ) < (rawWeight X σ : ℝ) := by exact_mod_cast rawWeight_pos_of_mem_faces X hσ
  have hden : (0 : ℝ) < (totalRawWeight X k : ℝ) := by exact_mod_cast totalRawWeight_pos X hk
  exact div_pos hnum hden

/-- Garland face probabilities sum to `1` over all `k`-faces (`k ≤ d`). -/
theorem sum_faceProb_eq_one {n d k : Nat} (X : PureSimplicialComplex n d) (hk : k ≤ d) :
    ∑ σ ∈ faces X k, faceProb X k σ = 1 := by
  unfold faceProb
  rw [← Finset.sum_div]
  have hnum : (∑ σ ∈ faces X k, (rawWeight X σ : ℝ)) = (totalRawWeight X k : ℝ) := by
    unfold totalRawWeight
    exact_mod_cast sum_rawWeight_eq X
  rw [hnum]
  have hden : (totalRawWeight X k : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (totalRawWeight X k : ℝ) := by exact_mod_cast totalRawWeight_pos X hk
    exact ne_of_gt hpos
  exact div_self hden

/-- Normalized probability of every top-face equals `1 / |X.topFaces|`. -/
theorem faceProb_topFace {n d : Nat} (X : PureSimplicialComplex n d) {τ : Finset (Fin n)}
    (hτ : τ ∈ X.topFaces) : faceProb X d τ = 1 / (X.topFaces.card : ℝ) := by
  unfold faceProb totalRawWeight
  rw [rawWeight_topFace X hτ, Nat.choose_self, one_mul]
  simp

/-! ## Section 2: `𝔽₂`-Cochains, Augmented Coboundary `δ^k`, and `δ^{k+1} ∘ δ^k = 0` -/

/-- An `𝔽₂`-valued cochain on finite subsets of `Fin n`. -/
abbrev Cochain (n : Nat) := Finset (Fin n) → ZMod 2

/-- Characteristic-2 self-cancellation in `ZMod 2`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

/-- Characteristic-2 negation identity `-a = a` in `ZMod 2`. -/
theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

/-- Characteristic-2 involution `a + b + b = a` in `ZMod 2`. -/
theorem zmod2_add_cancel_right (a b : ZMod 2) : a + b + b = a := by
  rw [add_assoc, zmod2_add_self, add_zero]

/-- Augmented `(-1)`-coboundary `δ⁻¹ : 𝔽₂ → C^0(X; 𝔽₂)` producing constant `0`-cochains on
`X.faces 0`. -/
def augCoboundary {n d : Nat} (X : PureSimplicialComplex n d) (c : ZMod 2) : Cochain n :=
  fun σ => if σ ∈ faces X 0 then c else 0

/-- The simplicial `k`-coboundary operator `δ^k : C^k(X; 𝔽₂) → C^{k+1}(X; 𝔽₂)` defined by
`(δ^k f)(τ) = ∑_{v ∈ τ} f(τ \ {v})` on `τ ∈ X.faces (k + 1)` and `0` outside. -/
def coboundary {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) (f : Cochain n) : Cochain n :=
  fun τ => if τ ∈ faces X (k + 1) then ∑ v ∈ τ, f (τ.erase v) else 0

/-- `δ^k 0 = 0`. -/
theorem coboundary_zero {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) :
    coboundary X k 0 = 0 := by
  funext τ
  unfold coboundary
  simp

/-- `δ^k` is `𝔽₂`-linear (`δ^k (f + g) = δ^k f + δ^k g`). -/
theorem coboundary_add {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f g : Cochain n) :
    coboundary X k (f + g) = coboundary X k f + coboundary X k g := by
  funext τ
  unfold coboundary
  simp only [Pi.add_apply]
  split_ifs
  · exact Finset.sum_add_distrib
  · simp

/-- `δ^k` commutes with finite sums of cochains. -/
theorem coboundary_sum {n d : Nat} {ι : Type*} (X : PureSimplicialComplex n d) (k : Nat)
    (s : Finset ι) (F : ι → Cochain n) :
    coboundary X k (∑ i ∈ s, F i) = ∑ i ∈ s, coboundary X k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coboundary_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, coboundary_add, ih, Finset.sum_insert ha]

/-- Augmentation nilpotency: `δ^0 (δ⁻¹ c) = 0` (every constant `0`-cochain is a `0`-cocycle). -/
theorem coboundary_augCoboundary_eq_zero {n d : Nat} (X : PureSimplicialComplex n d) (c : ZMod 2) :
    coboundary X 0 (augCoboundary X c) = 0 := by
  funext τ
  unfold coboundary
  simp only [Pi.zero_apply]
  split_ifs with hτ
  · have hsum : ∑ v ∈ τ, augCoboundary X c (τ.erase v) = ∑ _v ∈ τ, c := by
      apply Finset.sum_congr rfl
      intro v hv
      unfold augCoboundary
      simp [erase_mem_faces X hτ hv]
    rw [hsum, Finset.sum_const, card_of_mem_faces X hτ]
    change (2 : Nat) • c = 0
    rw [two_nsmul, zmod2_add_self]
  · rfl

/-- Auxiliary symmetric double-sum cancellation in `ZMod 2`: for any finite set `s` and symmetric
function `F : α → α → ZMod 2` vanishing on the diagonal, `∑ u ∈ s, ∑ v ∈ s, F u v = 0`. -/
theorem zmod2_double_sum_symm_eq_zero {α : Type*} [DecidableEq α] (s : Finset α)
    (F : α → α → ZMod 2) (hsym : ∀ u v, F u v = F v u) (hdiag : ∀ u, F u u = 0) :
    ∑ u ∈ s, ∑ v ∈ s, F u v = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have hrow : ∑ v ∈ insert a t, F a v = ∑ v ∈ t, F a v := by
        rw [Finset.sum_insert ha, hdiag a, zero_add]
      have hrest : ∑ u ∈ t, ∑ v ∈ insert a t, F u v =
          (∑ u ∈ t, F u a) + ∑ u ∈ t, ∑ v ∈ t, F u v := by
        calc
          ∑ u ∈ t, ∑ v ∈ insert a t, F u v
              = ∑ u ∈ t, (F u a + ∑ v ∈ t, F u v) := by
                  apply Finset.sum_congr rfl
                  intro u _
                  exact Finset.sum_insert ha
          _ = (∑ u ∈ t, F u a) + ∑ u ∈ t, ∑ v ∈ t, F u v := Finset.sum_add_distrib
      rw [hrow, hrest, ih, add_zero]
      have hmatch : ∑ u ∈ t, F u a = ∑ v ∈ t, F a v := by
        apply Finset.sum_congr rfl
        intro u _
        exact hsym u a
      rw [hmatch, zmod2_add_self]

/-- **Fundamental Cochain Complex Identity (`δ^{k+1} ∘ δ^k = 0`):** for every pure simplicial
complex `X`, every dimension `k`, and every `𝔽₂`-cochain `f`, `δ^{k+1}(δ^k f) = 0`. -/
theorem coboundary_coboundary_eq_zero {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) :
    coboundary X (k + 1) (coboundary X k f) = 0 := by
  funext ω
  unfold coboundary
  simp only [Pi.zero_apply]
  split_ifs with hω
  · have hrew :
        ∑ u ∈ ω, (if ω.erase u ∈ faces X (k + 1) then ∑ v ∈ ω.erase u, f ((ω.erase u).erase v)
          else 0) =
        ∑ u ∈ ω, ∑ v ∈ ω, if u = v then (0 : ZMod 2) else f ((ω.erase u).erase v) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hmem : ω.erase u ∈ faces X (k + 1) := erase_mem_faces X hω hu
      simp only [hmem, ↓reduceIte]
      have hsplit :
          ∑ v ∈ ω, (if u = v then (0 : ZMod 2) else f ((ω.erase u).erase v)) =
            (if u = u then (0 : ZMod 2) else f ((ω.erase u).erase u)) +
              ∑ v ∈ ω.erase u, (if u = v then (0 : ZMod 2) else f ((ω.erase u).erase v)) := by
        rw [← Finset.add_sum_erase _ _ hu]
      rw [hsplit]
      simp only [↓reduceIte, zero_add]
      apply Finset.sum_congr rfl
      intro v hv
      have hne : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      simp [hne]
    rw [hrew]
    apply zmod2_double_sum_symm_eq_zero ω
      (fun u v => if u = v then (0 : ZMod 2) else f ((ω.erase u).erase v))
    · intro u v
      by_cases huv : u = v
      · subst huv; simp
      · have hvu : v ≠ u := Ne.symm huv
        simp [huv, hvu, Finset.erase_right_comm]
    · intro u; simp
  · rfl

/-- `f` is a `k`-cocycle (`f ∈ Z^k(X; 𝔽₂)`) if `δ^k f = 0`. -/
def IsCocycle {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) (f : Cochain n) : Prop :=
  coboundary X k f = 0

/-- `f` is a `k`-coboundary (`f ∈ B^k(X; 𝔽₂)`) if it agrees on `X.faces k` with `δ^{k-1} g`
(for `k = 0`, with a constant `0`-cochain `δ⁻¹ c`). -/
def IsCoboundary {n d : Nat} (X : PureSimplicialComplex n d) : Nat → Cochain n → Prop
  | 0, f => ∃ c : ZMod 2, ∀ σ ∈ faces X 0, f σ = augCoboundary X c σ
  | k + 1, f => ∃ g : Cochain n, ∀ σ ∈ faces X (k + 1), f σ = coboundary X k g σ

/-- `coboundary X k` depends only on the values of `f` on `X.faces k`. -/
theorem coboundary_congr_on_faces {n d k : Nat} (X : PureSimplicialComplex n d)
    {f g : Cochain n} (h : ∀ σ ∈ faces X k, f σ = g σ) :
    coboundary X k f = coboundary X k g := by
  funext τ
  unfold coboundary
  split_ifs with hτ
  · apply Finset.sum_congr rfl
    intro v hv
    exact h (τ.erase v) (erase_mem_faces X hτ hv)
  · rfl

/-- Every `k`-coboundary is a `k`-cocycle (`B^k ⊆ Z^k`). -/
theorem isCoboundary_imp_isCocycle {n d k : Nat} (X : PureSimplicialComplex n d)
    {f : Cochain n} (hf : IsCoboundary X k f) : IsCocycle X k f := by
  cases k with
  | zero =>
      rcases hf with ⟨c, hc⟩
      unfold IsCocycle
      rw [coboundary_congr_on_faces X hc]
      exact coboundary_augCoboundary_eq_zero X c
  | succ m =>
      rcases hf with ⟨g, hg⟩
      unfold IsCocycle
      rw [coboundary_congr_on_faces X hg]
      exact coboundary_coboundary_eq_zero X m g

/-- Zero is a `k`-coboundary. -/
theorem isCoboundary_zero {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) :
    IsCoboundary X k 0 := by
  cases k with
  | zero =>
      refine ⟨0, fun σ hσ => ?_⟩
      simp [augCoboundary, hσ]
  | succ m =>
      refine ⟨0, fun σ _ => ?_⟩
      simp [coboundary_zero]

/-- Coboundaries are closed under `𝔽₂` addition. -/
theorem isCoboundary_add {n d k : Nat} (X : PureSimplicialComplex n d)
    {f g : Cochain n} (hf : IsCoboundary X k f) (hg : IsCoboundary X k g) :
    IsCoboundary X k (f + g) := by
  cases k with
  | zero =>
      rcases hf with ⟨c₁, hc₁⟩
      rcases hg with ⟨c₂, hc₂⟩
      refine ⟨c₁ + c₂, fun σ hσ => ?_⟩
      simp [augCoboundary, hσ, hc₁ σ hσ, hc₂ σ hσ]
  | succ m =>
      rcases hf with ⟨u, hu⟩
      rcases hg with ⟨v, hv⟩
      refine ⟨u + v, fun σ hσ => ?_⟩
      rw [coboundary_add]
      simp [hu σ hσ, hv σ hσ]

/-- Zero is a `k`-cocycle. -/
theorem isCocycle_zero {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) :
    IsCocycle X k 0 :=
  coboundary_zero X k

/-- Cocycles are closed under `𝔽₂` addition. -/
theorem isCocycle_add {n d k : Nat} (X : PureSimplicialComplex n d)
    {f g : Cochain n} (hf : IsCocycle X k f) (hg : IsCocycle X k g) :
    IsCocycle X k (f + g) := by
  unfold IsCocycle at hf hg ⊢
  rw [coboundary_add, hf, hg, add_zero]

/-! ## Section 3: Cochain Norms, Coset Distances, Coboundary & Cosystolic Expansion -/

/-- Unweighted Hamming weight `|supp(f) ∩ X(k)|` of a `k`-cochain. -/
def hammingWeight {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) (f : Cochain n) : Nat :=
  ((faces X k).filter (fun σ => f σ ≠ 0)).card

/-- Garland-normalized cochain norm `‖f‖_k = ∑_{σ ∈ X(k), f(σ) ≠ 0} μ_k(σ)`. -/
noncomputable def cochainNorm {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) : ℝ :=
  ∑ σ ∈ faces X k, if f σ ≠ 0 then faceProb X k σ else 0

/-- Cochain norm is nonnegative. -/
theorem cochainNorm_nonneg {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) (f : Cochain n) :
    0 ≤ cochainNorm X k f := by
  unfold cochainNorm
  apply Finset.sum_nonneg
  intro σ _
  split_ifs
  · exact faceProb_nonneg X k σ
  · exact le_refl 0

/-- Cochain norm is at most `1` whenever `k ≤ d`. -/
theorem cochainNorm_le_one {n d k : Nat} (X : PureSimplicialComplex n d) (hk : k ≤ d)
    (f : Cochain n) : cochainNorm X k f ≤ 1 := by
  rw [← sum_faceProb_eq_one X hk]
  unfold cochainNorm
  apply Finset.sum_le_sum
  intro σ _
  split_ifs
  · exact le_refl _
  · exact faceProb_nonneg X k σ

/-- The zero cochain has norm `0`. -/
theorem cochainNorm_zero {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) :
    cochainNorm X k 0 = 0 := by
  unfold cochainNorm
  simp

/-- Cochain norm vanishes iff `f` vanishes identically on `X.faces k` (when `k ≤ d`). -/
theorem cochainNorm_eq_zero_iff {n d k : Nat} (X : PureSimplicialComplex n d) (hk : k ≤ d)
    (f : Cochain n) : cochainNorm X k f = 0 ↔ ∀ σ ∈ faces X k, f σ = 0 := by
  unfold cochainNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => by
    split_ifs
    · exact faceProb_nonneg X k σ
    · exact le_refl 0)]
  constructor
  · intro h σ hσ
    have h1 := h σ hσ
    split_ifs at h1 with hne
    · exact False.elim (ne_of_gt (faceProb_pos X hk hσ) h1)
    · exact not_not.mp hne
  · intro h σ hσ
    have hz : f σ = 0 := h σ hσ
    simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte]

/-- Triangle inequality for the normalized cochain norm: `‖f + g‖_k ≤ ‖f‖_k + ‖g‖_k`. -/
theorem cochainNorm_add_le {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f g : Cochain n) : cochainNorm X k (f + g) ≤ cochainNorm X k f + cochainNorm X k g := by
  unfold cochainNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro σ _
  have hp : 0 ≤ faceProb X k σ := faceProb_nonneg X k σ
  by_cases hf : f σ = 0 <;> by_cases hg : g σ = 0
  · simp [Pi.add_apply, hf, hg]
  · simp [Pi.add_apply, hf, hg]
  · simp [Pi.add_apply, hf, hg]
  · simp only [Pi.add_apply]
    split_ifs <;> linarith

/-- Subadditivity of `cochainNorm` over finite sums of cochains. -/
theorem cochainNorm_sum_le {n d : Nat} {ι : Type*} (X : PureSimplicialComplex n d) (k : Nat)
    (s : Finset ι) (F : ι → Cochain n) :
    cochainNorm X k (∑ i ∈ s, F i) ≤ ∑ i ∈ s, cochainNorm X k (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cochainNorm_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have h1 := cochainNorm_add_le X k (F a) (∑ i ∈ s, F i)
      linarith

/-- Cochain norm depends only on values on `X.faces k`. -/
theorem cochainNorm_congr_on_faces {n d k : Nat} (X : PureSimplicialComplex n d)
    {f g : Cochain n} (h : ∀ σ ∈ faces X k, f σ = g σ) :
    cochainNorm X k f = cochainNorm X k g := by
  unfold cochainNorm
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [h σ hσ]

/-- Normalized distance `dist(f, B^k)` from `f` to the subspace of `k`-coboundaries. -/
noncomputable def coboundaryDist {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) : ℝ :=
  sInf { r : ℝ | ∃ b : Cochain n, IsCoboundary X k b ∧ r = cochainNorm X k (f + b) }

/-- Normalized distance `dist(f, Z^k)` from `f` to the subspace of `k`-cocycles. -/
noncomputable def cocycleDist {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) : ℝ :=
  sInf { r : ℝ | ∃ z : Cochain n, IsCocycle X k z ∧ r = cochainNorm X k (f + z) }

/-- Unweighted Hamming distance from `f` to `B^k(X; 𝔽₂)`. -/
noncomputable def hammingCoboundaryDist {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) : Nat :=
  sInf { w : Nat | ∃ b : Cochain n, IsCoboundary X k b ∧ w = hammingWeight X k (f + b) }

/-- Helper: any nonempty predicate on cochains admits a minimizer of `cochainNorm X k (f + ·)`
because `cochainNorm` depends only on the finite restriction to `X.faces k`. -/
private theorem exists_min_cochainNorm_add {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) (P : Cochain n → Prop) (hP0 : P 0) :
    ∃ c : Cochain n, P c ∧ ∀ c' : Cochain n, P c' →
      cochainNorm X k (f + c) ≤ cochainNorm X k (f + c') := by
  classical
  let Dom := { σ // σ ∈ faces X k } → ZMod 2
  let restrict : Cochain n → Dom := fun g s => g s.1
  let S : Finset Dom := Finset.univ.filter (fun h => ∃ c : Cochain n, P c ∧ restrict c = h)
  have hS_ne : S.Nonempty := ⟨restrict 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hP0, rfl⟩⟩
  let val : Dom → ℝ :=
    fun h => ∑ σ ∈ (faces X k).attach, if f σ.1 + h σ ≠ 0 then faceProb X k σ.1 else 0
  have hval_eq : ∀ c : Cochain n, val (restrict c) = cochainNorm X k (f + c) := by
    intro c
    unfold val restrict cochainNorm
    simpa [Pi.add_apply] using
      (Finset.sum_attach (faces X k) (fun σ => if f σ + c σ ≠ 0 then faceProb X k σ else 0))
  rcases Finset.exists_min_image S val hS_ne with ⟨hmin, hmin_mem, hmin_le⟩
  rcases (Finset.mem_filter.mp hmin_mem).2 with ⟨c, hcP, hcrestr⟩
  refine ⟨c, hcP, fun c' hc'P => ?_⟩
  rw [← hval_eq c, ← hval_eq c', hcrestr]
  exact hmin_le (restrict c') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c', hc'P, rfl⟩)

/-- Upper bound `coboundaryDist X k f ≤ ‖f + b‖_k` for every `k`-coboundary `b`. -/
theorem coboundaryDist_le {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f b : Cochain n) (hb : IsCoboundary X k b) :
    coboundaryDist X k f ≤ cochainNorm X k (f + b) := by
  unfold coboundaryDist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨b', _, rfl⟩
    exact cochainNorm_nonneg X k (f + b')
  · exact ⟨b, hb, rfl⟩

/-- Upper bound `cocycleDist X k f ≤ ‖f + z‖_k` for every `k`-cocycle `z`. -/
theorem cocycleDist_le {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f z : Cochain n) (hz : IsCocycle X k z) :
    cocycleDist X k f ≤ cochainNorm X k (f + z) := by
  unfold cocycleDist
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨z', _, rfl⟩
    exact cochainNorm_nonneg X k (f + z')
  · exact ⟨z, hz, rfl⟩

/-- There exists a `k`-coboundary `b` achieving `coboundaryDist X k f = ‖f + b‖_k`. -/
theorem exists_coboundary_achieving_dist {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) :
    ∃ b : Cochain n, IsCoboundary X k b ∧ coboundaryDist X k f = cochainNorm X k (f + b) := by
  rcases exists_min_cochainNorm_add X k f (IsCoboundary X k) (isCoboundary_zero X k) with
    ⟨b, hb, hmin⟩
  refine ⟨b, hb, le_antisymm (coboundaryDist_le X k f b hb) ?_⟩
  unfold coboundaryDist
  apply le_csInf
  · exact ⟨cochainNorm X k (f + b), b, hb, rfl⟩
  · rintro r ⟨b', hb', rfl⟩
    exact hmin b' hb'

/-- There exists a `k`-cocycle `z` achieving `cocycleDist X k f = ‖f + z‖_k`. -/
theorem exists_cocycle_achieving_dist {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) :
    ∃ z : Cochain n, IsCocycle X k z ∧ cocycleDist X k f = cochainNorm X k (f + z) := by
  rcases exists_min_cochainNorm_add X k f (IsCocycle X k) (isCocycle_zero X k) with
    ⟨z, hz, hmin⟩
  refine ⟨z, hz, le_antisymm (cocycleDist_le X k f z hz) ?_⟩
  unfold cocycleDist
  apply le_csInf
  · exact ⟨cochainNorm X k (f + z), z, hz, rfl⟩
  · rintro r ⟨z', hz', rfl⟩
    exact hmin z' hz'

/-- `coboundaryDist X k f ≥ 0`. -/
theorem coboundaryDist_nonneg {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) : 0 ≤ coboundaryDist X k f := by
  rcases exists_coboundary_achieving_dist X k f with ⟨b, _, heq⟩
  rw [heq]
  exact cochainNorm_nonneg X k (f + b)

/-- `cocycleDist X k f ≥ 0`. -/
theorem cocycleDist_nonneg {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) : 0 ≤ cocycleDist X k f := by
  rcases exists_cocycle_achieving_dist X k f with ⟨z, _, heq⟩
  rw [heq]
  exact cochainNorm_nonneg X k (f + z)

/-- Since `B^k ⊆ Z^k`, cocycle distance never exceeds coboundary distance. -/
theorem cocycleDist_le_coboundaryDist {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f : Cochain n) : cocycleDist X k f ≤ coboundaryDist X k f := by
  rcases exists_coboundary_achieving_dist X k f with ⟨b, hb, heq⟩
  rw [heq]
  exact cocycleDist_le X k f b (isCoboundary_imp_isCocycle X hb)

/-- `hammingCoboundaryDist X k f ≤ hammingWeight X k (f + b)` for every coboundary `b`. -/
theorem hammingCoboundaryDist_le {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (f b : Cochain n) (hb : IsCoboundary X k b) :
    hammingCoboundaryDist X k f ≤ hammingWeight X k (f + b) :=
  Nat.sInf_le ⟨b, hb, rfl⟩

/-- There exists a coboundary `b` achieving `hammingCoboundaryDist X k f`. -/
theorem exists_coboundary_achieving_hammingDist {n d : Nat} (X : PureSimplicialComplex n d)
    (k : Nat) (f : Cochain n) :
    ∃ b : Cochain n, IsCoboundary X k b ∧ hammingCoboundaryDist X k f = hammingWeight X k (f + b) :=
  Nat.sInf_mem (⟨hammingWeight X k (f + 0), 0, isCoboundary_zero X k, rfl⟩ :
    { w : Nat | ∃ b : Cochain n, IsCoboundary X k b ∧ w = hammingWeight X k (f + b) }.Nonempty)

/-- `X` is a `β`-coboundary expander in dimension `k` (`h^k(X; 𝔽₂) ≥ β`) if every `k`-cochain `f`
satisfies `β · dist(f, B^k) ≤ ‖δ^k f‖_{k+1}`. -/
def HasCoboundaryExpansion {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat) (β : ℝ) : Prop :=
  ∀ f : Cochain n, β * coboundaryDist X k f ≤ cochainNorm X (k + 1) (coboundary X k f)

/-- `X` is an `(ε, μ)`-cosystolic expander in dimension `k` if:
1. every `k`-cochain `f` satisfies `ε · dist(f, Z^k) ≤ ‖δ^k f‖_{k+1}` (coboundary expansion modulo
   cocycles), and
2. every non-coboundary `k`-cocycle `z ∈ Z^k \ B^k` satisfies `‖z‖_k ≥ μ` (cosystole lower bound). -/
def HasCosystolicExpansion {n d : Nat} (X : PureSimplicialComplex n d) (k : Nat)
    (ε μ : ℝ) : Prop :=
  (∀ f : Cochain n, ε * cocycleDist X k f ≤ cochainNorm X (k + 1) (coboundary X k f)) ∧
  (∀ z : Cochain n, IsCocycle X k z → ¬ IsCoboundary X k z → μ ≤ cochainNorm X k z)

/-- Monotonicity of coboundary expansion in `β`. -/
theorem hasCoboundaryExpansion_mono {n d k : Nat} (X : PureSimplicialComplex n d) {β₁ β₂ : ℝ}
    (hβ : β₁ ≤ β₂) (hexp : HasCoboundaryExpansion X k β₂) :
    HasCoboundaryExpansion X k β₁ := by
  intro f
  have h1 : β₁ * coboundaryDist X k f ≤ β₂ * coboundaryDist X k f :=
    mul_le_mul_of_nonneg_right hβ (coboundaryDist_nonneg X k f)
  exact le_trans h1 (hexp f)

/-- Monotonicity of cosystolic expansion in both `ε` and `μ`. -/
theorem hasCosystolicExpansion_mono {n d k : Nat} (X : PureSimplicialComplex n d)
    {ε₁ ε₂ μ₁ μ₂ : ℝ} (hε : ε₁ ≤ ε₂) (hμ : μ₁ ≤ μ₂)
    (hcos : HasCosystolicExpansion X k ε₂ μ₂) :
    HasCosystolicExpansion X k ε₁ μ₁ := by
  refine ⟨fun f => ?_, fun z hz hnb => le_trans hμ (hcos.2 z hz hnb)⟩
  have h1 : ε₁ * cocycleDist X k f ≤ ε₂ * cocycleDist X k f :=
    mul_le_mul_of_nonneg_right hε (cocycleDist_nonneg X k f)
  exact le_trans h1 (hcos.1 f)

/-- Positive coboundary expansion in dimension `k ≤ d` implies vanishing `k`-th cohomology
`H^k(X; 𝔽₂) = 0` (`Z^k = B^k`). -/
theorem vanishing_cohomology_of_coboundaryExpansion {n d k : Nat} (X : PureSimplicialComplex n d)
    (hk : k ≤ d) {β : ℝ} (hβ : 0 < β) (hexp : HasCoboundaryExpansion X k β)
    {z : Cochain n} (hz : IsCocycle X k z) : IsCoboundary X k z := by
  have hle : β * coboundaryDist X k z ≤ 0 := by
    have h1 := hexp z
    rw [hz, cochainNorm_zero] at h1
    exact h1
  have hdist0 : coboundaryDist X k z = 0 := by
    have hnn := coboundaryDist_nonneg X k z
    nlinarith
  rcases exists_coboundary_achieving_dist X k z with ⟨b, hb, heq⟩
  rw [hdist0] at heq
  have hagree : ∀ σ ∈ faces X k, (z + b) σ = 0 :=
    (cochainNorm_eq_zero_iff X hk (z + b)).mp heq.symm
  have hzb : ∀ σ ∈ faces X k, z σ = b σ := by
    intro σ hσ
    have hsum : z σ + b σ = 0 := hagree σ hσ
    calc
      z σ = z σ + b σ + b σ := (zmod2_add_cancel_right (z σ) (b σ)).symm
      _ = 0 + b σ := by rw [hsum]
      _ = b σ := zero_add _
  cases k with
  | zero =>
      rcases hb with ⟨c, hc⟩
      exact ⟨c, fun σ hσ => by rw [hzb σ hσ, hc σ hσ]⟩
  | succ m =>
      rcases hb with ⟨g, hg⟩
      exact ⟨g, fun σ hσ => by rw [hzb σ hσ, hg σ hσ]⟩

/-- Every `β`-coboundary expander (`β > 0`, `k ≤ d`) is automatically a `(β, μ)`-cosystolic
expander for every systole parameter `μ` (because `Z^k = B^k`). -/
theorem hasCosystolicExpansion_of_coboundaryExpansion {n d k : Nat}
    (X : PureSimplicialComplex n d) (hk : k ≤ d) {β : ℝ} (hβ : 0 < β)
    (hexp : HasCoboundaryExpansion X k β) (μ : ℝ) :
    HasCosystolicExpansion X k β μ := by
  refine ⟨fun f => ?_, fun z hz hnb =>
    False.elim (hnb (vanishing_cohomology_of_coboundaryExpansion X hk hβ hexp hz))⟩
  have hle := mul_le_mul_of_nonneg_left (cocycleDist_le_coboundaryDist X k f) (le_of_lt hβ)
  exact le_trans hle (hexp f)

/-- Conversely, cosystolic expansion plus vanishing cohomology `H^k(X; 𝔽₂) = 0` yields coboundary
expansion with the same constant `ε`. -/
theorem hasCoboundaryExpansion_of_cosystolic_and_vanishing {n d k : Nat}
    (X : PureSimplicialComplex n d) {ε μ : ℝ} (hε : 0 ≤ ε)
    (hcos : HasCosystolicExpansion X k ε μ)
    (hvan : ∀ z : Cochain n, IsCocycle X k z → IsCoboundary X k z) :
    HasCoboundaryExpansion X k ε := by
  intro f
  have hdist_eq : coboundaryDist X k f ≤ cocycleDist X k f := by
    rcases exists_cocycle_achieving_dist X k f with ⟨z, hz, heq⟩
    rw [heq]
    exact coboundaryDist_le X k f z (hvan z hz)
  exact le_trans (mul_le_mul_of_nonneg_left hdist_eq hε) (hcos.1 f)

/-! ## Section 4: Meshulam–Wallach Complete-Complex Theorem (`h^k(K_n^{(d)}; 𝔽₂) ≥ n / (n - k - 1)`) -/

/-- The complete `d`-dimensional simplicial complex `K_n^{(d)}` on `n` vertices (`d + 1 ≤ n`). -/
def completeComplex (n d : Nat) (h : d + 1 ≤ n) : PureSimplicialComplex n d where
  topFaces := (Finset.univ : Finset (Fin n)).powersetCard (d + 1)
  topFaces_nonempty := by
    have hcard : 0 < ((Finset.univ : Finset (Fin n)).powersetCard (d + 1)).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos h
    exact Finset.card_pos.mp hcard
  topFaces_card := fun _ hτ => (Finset.mem_powersetCard.mp hτ).2

/-- The `k`-faces of `K_n^{(d)}` (for `k ≤ d`) are precisely all `(k + 1)`-element subsets of
`Fin n`. -/
theorem completeComplex_faces {n d k : Nat} (h : d + 1 ≤ n) (hk : k ≤ d) :
    faces (completeComplex n d h) k = (Finset.univ : Finset (Fin n)).powersetCard (k + 1) := by
  ext σ
  rw [mem_faces_iff, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hcard, _⟩
    exact ⟨Finset.subset_univ σ, hcard⟩
  · rintro ⟨_, hcard⟩
    refine ⟨hcard, ?_⟩
    have hrem : d - k ≤ ((Finset.univ : Finset (Fin n)) \ σ).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ σ), Finset.card_univ,
        Fintype.card_fin, hcard]
      omega
    rcases Finset.exists_subset_card_eq hrem with ⟨t, ht_sub, ht_card⟩
    have hdisj : Disjoint σ t := Finset.disjoint_left.mpr (fun x hx hxt =>
      (Finset.mem_sdiff.mp (ht_sub hxt)).2 hx)
    refine ⟨σ ∪ t, ?_, Finset.subset_union_left⟩
    show σ ∪ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (d + 1)
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, hcard, ht_card]
    omega

/-- In `K_n^{(d)}`, every `k`-face (`k ≤ d`) has the exact same raw weight `C(n - k - 1, d - k)`. -/
theorem completeComplex_rawWeight {n d k : Nat} (h : d + 1 ≤ n) (hk : k ≤ d)
    {σ : Finset (Fin n)} (hσ : σ ∈ faces (completeComplex n d h) k) :
    rawWeight (completeComplex n d h) σ = Nat.choose (n - (k + 1)) (d - k) := by
  have hcard : σ.card = k + 1 := card_of_mem_faces _ hσ
  unfold rawWeight completeComplex
  dsimp only
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard (d + 1)).filter (fun τ => σ ⊆ τ)).card =
        (((Finset.univ : Finset (Fin n)) \ σ).powersetCard (d - k)).card := by
    apply Finset.card_bij (fun τ _ => τ \ σ)
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hτ ⊢
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ τ) (Finset.Subset.refl σ), ?_⟩
      rw [Finset.card_sdiff_of_subset hτ.2, hτ.1.2, hcard]
      omega
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      simp only [Finset.mem_filter] at hτ₁ hτ₂
      rw [← Finset.union_sdiff_of_subset hτ₁.2, ← Finset.union_sdiff_of_subset hτ₂.2, heq]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hdisj : Disjoint σ t := Finset.disjoint_left.mpr (fun x hx hxt =>
        (Finset.mem_sdiff.mp (ht.1 hxt)).2 hx)
      refine ⟨σ ∪ t, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hcard, ht.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ σ),
    Finset.card_univ, Fintype.card_fin, hcard]

/-- In `K_n^{(d)}`, Garland probability is uniform: `μ_k(σ) = 1 / C(n, k + 1)` for every
`k`-face (`k ≤ d`). -/
theorem completeComplex_faceProb_eq {n d k : Nat} (h : d + 1 ≤ n) (hk : k ≤ d)
    {σ : Finset (Fin n)} (hσ : σ ∈ faces (completeComplex n d h) k) :
    faceProb (completeComplex n d h) k σ = 1 / (Nat.choose n (k + 1) : ℝ) := by
  have hsum_nat :
      (faces (completeComplex n d h) k).card * Nat.choose (n - (k + 1)) (d - k) =
        totalRawWeight (completeComplex n d h) k := by
    have h1 := sum_rawWeight_eq (completeComplex n d h) (k := k)
    have h2 : ∑ τ ∈ faces (completeComplex n d h) k, rawWeight (completeComplex n d h) τ =
        (faces (completeComplex n d h) k).card * Nat.choose (n - (k + 1)) (d - k) := by
      calc
        ∑ τ ∈ faces (completeComplex n d h) k, rawWeight (completeComplex n d h) τ
            = ∑ _τ ∈ faces (completeComplex n d h) k, Nat.choose (n - (k + 1)) (d - k) :=
                Finset.sum_congr rfl (fun τ hτ => completeComplex_rawWeight h hk hτ)
        _ = (faces (completeComplex n d h) k).card * Nat.choose (n - (k + 1)) (d - k) := by
            rw [Finset.sum_const, smul_eq_mul]
    unfold totalRawWeight
    omega
  have hfaces_card : (faces (completeComplex n d h) k).card = Nat.choose n (k + 1) := by
    rw [completeComplex_faces h hk, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hw_pos : (0 : ℝ) < (Nat.choose (n - (k + 1)) (d - k) : ℝ) := by
    have : 0 < Nat.choose (n - (k + 1)) (d - k) := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hch_pos : (0 : ℝ) < (Nat.choose n (k + 1) : ℝ) := by
    have : 0 < Nat.choose n (k + 1) := Nat.choose_pos (by omega)
    exact_mod_cast this
  unfold faceProb
  rw [completeComplex_rawWeight h hk hσ]
  have htot : (totalRawWeight (completeComplex n d h) k : ℝ) =
      (Nat.choose n (k + 1) : ℝ) * (Nat.choose (n - (k + 1)) (d - k) : ℝ) := by
    rw [← hsum_nat, hfaces_card]
    push_cast
    rfl
  rw [htot]
  field_simp

/-- On `K_n^{(d)}`, normalized cochain norm equals `hammingWeight / C(n, k + 1)`. -/
theorem completeComplex_cochainNorm_eq {n d k : Nat} (h : d + 1 ≤ n) (hk : k ≤ d)
    (f : Cochain n) :
    cochainNorm (completeComplex n d h) k f =
      (hammingWeight (completeComplex n d h) k f : ℝ) / (Nat.choose n (k + 1) : ℝ) := by
  unfold cochainNorm hammingWeight
  have hcongr :
      ∑ σ ∈ faces (completeComplex n d h) k,
        (if f σ ≠ 0 then faceProb (completeComplex n d h) k σ else 0) =
      ∑ σ ∈ faces (completeComplex n d h) k,
        (if f σ ≠ 0 then (1 : ℝ) / (Nat.choose n (k + 1) : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro σ hσ
    split_ifs
    · exact completeComplex_faceProb_eq h hk hσ
    · rfl
  rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Vertex cone contraction `g_v` used in the Meshulam–Wallach (`2009`) coboundary lower bound:
for `k = m + 1`, sends an `m`-face `ρ` to `f(insert v ρ)` when `v ∉ ρ` and `0` when `v ∈ ρ`. -/
def coneContract {n : Nat} (v : Fin n) (f : Cochain n) : Cochain n :=
  fun ρ => if v ∈ ρ then 0 else f (insert v ρ)

/-- Exact cone-contraction identity on `K_n^{(d)}`: for every `k < d`, vertex `v`, and `k`-face
`σ`, adding the coboundary of `coneContract v f` to `f` kills `σ` when `v ∈ σ` and equals
`(δ^k f)(insert v σ)` when `v ∉ σ`. -/
theorem completeComplex_coneContract_identity {n d k : Nat} (h : d + 1 ≤ n) (hk : k < d)
    (f : Cochain n) (v : Fin n) :
    ∃ b : Cochain n, IsCoboundary (completeComplex n d h) k b ∧
      ∀ σ ∈ faces (completeComplex n d h) k,
        (f + b) σ = if v ∈ σ then 0 else coboundary (completeComplex n d h) k f (insert v σ) := by
  cases k with
  | zero =>
      refine ⟨augCoboundary (completeComplex n d h) (f {v}), ⟨f {v}, fun _ _ => rfl⟩, ?_⟩
      intro σ hσ
      have hσ_card : σ.card = 1 := card_of_mem_faces _ hσ
      rcases Finset.card_eq_one.mp hσ_card with ⟨u, rfl⟩
      simp only [Pi.add_apply, augCoboundary, hσ, ↓reduceIte, Finset.mem_singleton]
      by_cases hvu : v = u
      · subst hvu
        simp [zmod2_add_self]
      · simp only [hvu, ↓reduceIte]
        have hins_mem : insert v ({u} : Finset (Fin n)) ∈ faces (completeComplex n d h) 1 := by
          rw [completeComplex_faces h (by omega), Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_insert_of_notMem (by simp [hvu]), Finset.card_singleton]
        unfold coboundary
        simp only [hins_mem, ↓reduceIte]
        rw [Finset.sum_insert (by simp [hvu]), Finset.sum_singleton]
        have he1 : (insert v ({u} : Finset (Fin n))).erase v = {u} :=
          Finset.erase_insert (by simp [hvu])
        have he2 : (insert v ({u} : Finset (Fin n))).erase u = {v} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxu, rfl | rfl⟩
            · rfl
            · exact False.elim (hxu rfl)
          · rintro rfl
            exact ⟨hvu, Or.inl rfl⟩
        rw [he1, he2]
  | succ m =>
      refine ⟨coboundary (completeComplex n d h) m (coneContract v f),
        ⟨coneContract v f, fun _ _ => rfl⟩, ?_⟩
      intro σ hσ
      have hσ_card : σ.card = m + 2 := card_of_mem_faces _ hσ
      simp only [Pi.add_apply]
      unfold coboundary
      simp only [hσ, ↓reduceIte]
      by_cases hv : v ∈ σ
      · simp only [hv, ↓reduceIte]
        have hsplit :
            ∑ u ∈ σ, coneContract v f (σ.erase u) =
              coneContract v f (σ.erase v) + ∑ u ∈ σ.erase v, coneContract v f (σ.erase u) :=
          (Finset.add_sum_erase σ (fun u => coneContract v f (σ.erase u)) hv).symm
        rw [hsplit]
        have hfirst : coneContract v f (σ.erase v) = f σ := by
          unfold coneContract
          have hnm : v ∉ σ.erase v := Finset.notMem_erase v σ
          simp only [hnm, ↓reduceIte, Finset.insert_erase hv]
        have hrest : ∑ u ∈ σ.erase v, coneContract v f (σ.erase u) = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          unfold coneContract
          have hv_in : v ∈ σ.erase u :=
            Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hu).symm, hv⟩
          simp [hv_in]
        rw [hfirst, hrest, add_zero, zmod2_add_self]
      · simp only [hv, ↓reduceIte]
        have hins_mem : insert v σ ∈ faces (completeComplex n d h) (m + 2) := by
          rw [completeComplex_faces h (by omega), Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_insert_of_notMem hv, hσ_card]
        simp only [hins_mem, ↓reduceIte]
        rw [Finset.sum_insert hv, Finset.erase_insert hv]
        congr 1
        apply Finset.sum_congr rfl
        intro u hu
        unfold coneContract
        have hv_not : v ∉ σ.erase u := fun hmem => hv (Finset.mem_of_mem_erase hmem)
        simp only [hv_not, ↓reduceIte]
        have hne : v ≠ u := fun hvu => hv (hvu ▸ hu)
        have heq : insert v (σ.erase u) = (insert v σ).erase u := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hxu, hxσ⟩)
            · exact ⟨hne, Or.inl rfl⟩
            · exact ⟨hxu, Or.inr hxσ⟩
          · rintro ⟨hxu, rfl | hxσ⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxu, hxσ⟩
        rw [heq]

/-- **Meshulam–Wallach (`2009`) Unnormalized Coboundary Lower Bound on `K_n^{(d)}`:**
for all `0 ≤ k < d`, `d + 1 ≤ n`, and every `k`-cochain `f`,
`n · dist_H(f, B^k) ≤ (k + 2) · |δ^k f|`. -/
theorem meshulam_wallach_unnormalized {n d k : Nat} (h : d + 1 ≤ n) (hk : k < d)
    (f : Cochain n) :
    n * hammingCoboundaryDist (completeComplex n d h) k f ≤
      (k + 2) * hammingWeight (completeComplex n d h) (k + 1)
        (coboundary (completeComplex n d h) k f) := by
  let X := completeComplex n d h
  have hv_bound : ∀ v : Fin n,
      hammingCoboundaryDist X k f ≤
        ((faces X k).filter (fun σ =>
          v ∉ σ ∧ coboundary X k f (insert v σ) ≠ 0)).card := by
    intro v
    rcases completeComplex_coneContract_identity h hk f v with ⟨b, hb, hid⟩
    have hle := hammingCoboundaryDist_le X k f b hb
    refine le_trans hle ?_
    unfold hammingWeight
    apply Finset.card_le_card
    intro σ hσ
    simp only [Finset.mem_filter] at hσ ⊢
    refine ⟨hσ.1, ?_⟩
    have hval := hid σ hσ.1
    rw [hval] at hσ
    by_cases hv : v ∈ σ
    · simp only [hv, ↓reduceIte] at hσ
      exact False.elim (hσ.2 rfl)
    · simp only [hv, ↓reduceIte] at hσ
      exact ⟨hv, hσ.2⟩
  have hsum_le :
      n * hammingCoboundaryDist X k f ≤
        ∑ v : Fin n, ((faces X k).filter (fun σ =>
          v ∉ σ ∧ coboundary X k f (insert v σ) ≠ 0)).card := by
    calc
      n * hammingCoboundaryDist X k f
          = ∑ _v : Fin n, hammingCoboundaryDist X k f := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ v : Fin n, ((faces X k).filter (fun σ =>
            v ∉ σ ∧ coboundary X k f (insert v σ) ≠ 0)).card :=
            Finset.sum_le_sum (fun v _ => hv_bound v)
  have hdouble :
      (∑ v : Fin n, ((faces X k).filter (fun σ =>
        v ∉ σ ∧ coboundary X k f (insert v σ) ≠ 0)).card) =
      (k + 2) * hammingWeight X (k + 1) (coboundary X k f) := by
    let S := (faces X (k + 1)).filter (fun τ => coboundary X k f τ ≠ 0)
    have hrewrite_rhs :
        (k + 2) * hammingWeight X (k + 1) (coboundary X k f) =
          ∑ τ ∈ S, τ.card := by
      unfold hammingWeight
      calc
        (k + 2) * S.card = S.card * (k + 2) := Nat.mul_comm _ _
        _ = ∑ _τ ∈ S, (k + 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ τ ∈ S, τ.card := by
            apply Finset.sum_congr rfl
            intro τ hτ
            exact (card_of_mem_faces X (Finset.mem_filter.mp hτ).1).symm
    rw [hrewrite_rhs]
    have hsigma_eq :
        (∑ v : Fin n, ((faces X k).filter (fun σ =>
          v ∉ σ ∧ coboundary X k f (insert v σ) ≠ 0)).card) =
        ((Finset.univ : Finset (Fin n)).sigma (fun v =>
          (faces X k).filter (fun σ => v ∉ σ ∧ coboundary X k f (insert v σ) ≠ 0))).card := by
      rw [Finset.card_sigma]
    have hsigma_rhs :
        (∑ τ ∈ S, τ.card) = (S.sigma (fun τ => τ)).card := by
      rw [Finset.card_sigma]
    rw [hsigma_eq, hsigma_rhs]
    apply Finset.card_bij
      (fun (p : (_ : Fin n) × Finset (Fin n)) _ =>
        (⟨insert p.1 p.2, p.1⟩ : (_ : Finset (Fin n)) × Fin n))
    · intro p hp
      dsimp only [S]
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      refine ⟨⟨?_, hp.2.2⟩, Finset.mem_insert_self p.1 p.2⟩
      rw [completeComplex_faces h (by omega), Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hp.2.1, card_of_mem_faces X hp.1]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp₁ hp₂
      have hv_eq : p₁.1 = p₂.1 := congrArg Sigma.snd heq
      have hins_eq : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := congrArg Sigma.fst heq
      have hσ_eq : p₁.2 = p₂.2 := by
        have h1 := congrArg (fun s => s.erase p₁.1) hins_eq
        rw [Finset.erase_insert hp₁.2.1, hv_eq, Finset.erase_insert hp₂.2.1] at h1
        exact h1
      rcases p₁ with ⟨v₁, σ₁⟩
      rcases p₂ with ⟨v₂, σ₂⟩
      dsimp only at hv_eq hσ_eq
      subst hv_eq; subst hσ_eq; rfl
    · intro q hq
      dsimp only [S] at hq
      simp only [Finset.mem_sigma, Finset.mem_filter] at hq
      refine ⟨⟨q.2, q.1.erase q.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
        refine ⟨erase_mem_faces X hq.1.1 hq.2, Finset.notMem_erase q.2 q.1, ?_⟩
        rw [Finset.insert_erase hq.2]
        exact hq.1.2
      · simp only [Finset.insert_erase hq.2]
  exact hdouble ▸ hsum_le

/-- **Meshulam–Wallach (`2009`) Normalized Coboundary Expansion Theorem on `K_n^{(d)}`:**
for all `0 ≤ k < d` and `d + 1 ≤ n`, the complete complex `K_n^{(d)}` satisfies
`h^k(K_n^{(d)}; 𝔽₂) ≥ n / (n - k - 1)`. -/
theorem meshulam_wallach_completeComplex_coboundaryExpansion {n d k : Nat} (h : d + 1 ≤ n)
    (hk : k < d) :
    HasCoboundaryExpansion (completeComplex n d h) k
      ((n : ℝ) / ((n - k - 1 : Nat) : ℝ)) := by
  intro f
  let X := completeComplex n d h
  rcases exists_coboundary_achieving_hammingDist X k f with ⟨b, hb, hdist_eq⟩
  have hdist_le : coboundaryDist X k f ≤
      (hammingCoboundaryDist X k f : ℝ) / (Nat.choose n (k + 1) : ℝ) := by
    have h1 := coboundaryDist_le X k f b hb
    rw [completeComplex_cochainNorm_eq h (by omega) (f + b), ← hdist_eq] at h1
    exact h1
  have hnorm_eq : cochainNorm X (k + 1) (coboundary X k f) =
      (hammingWeight X (k + 1) (coboundary X k f) : ℝ) / (Nat.choose n (k + 2) : ℝ) :=
    completeComplex_cochainNorm_eq h (by omega) (coboundary X k f)
  rw [hnorm_eq]
  have hchoose_id : (n - k - 1) * Nat.choose n (k + 1) = (k + 2) * Nat.choose n (k + 2) := by
    have h1 := Nat.choose_succ_right_eq n (k + 1)
    have hsub : n - (k + 1) = n - k - 1 := by omega
    have hsucc : k + 1 + 1 = k + 2 := by omega
    rw [hsub, hsucc] at h1
    calc
      (n - k - 1) * Nat.choose n (k + 1) = Nat.choose n (k + 1) * (n - k - 1) := Nat.mul_comm _ _
      _ = Nat.choose n (k + 2) * (k + 2) := h1.symm
      _ = (k + 2) * Nat.choose n (k + 2) := Nat.mul_comm _ _
  have hmw : ((n : ℝ) * (hammingCoboundaryDist X k f : ℝ)) ≤
      ((k + 2 : Nat) : ℝ) * (hammingWeight X (k + 1) (coboundary X k f) : ℝ) := by
    exact_mod_cast meshulam_wallach_unnormalized h hk f
  have hden1 : (0 : ℝ) < ((n - k - 1 : Nat) : ℝ) := by
    have : 0 < n - k - 1 := by omega
    exact_mod_cast this
  have hden2 : (0 : ℝ) < (Nat.choose n (k + 1) : ℝ) := by
    have : 0 < Nat.choose n (k + 1) := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hden3 : (0 : ℝ) < (Nat.choose n (k + 2) : ℝ) := by
    have : 0 < Nat.choose n (k + 2) := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hch_real : ((n - k - 1 : Nat) : ℝ) * (Nat.choose n (k + 1) : ℝ) =
      ((k + 2 : Nat) : ℝ) * (Nat.choose n (k + 2) : ℝ) := by
    exact_mod_cast hchoose_id
  have hmul : ((n : ℝ) / ((n - k - 1 : Nat) : ℝ)) * coboundaryDist X k f ≤
      ((n : ℝ) / ((n - k - 1 : Nat) : ℝ)) *
        ((hammingCoboundaryDist X k f : ℝ) / (Nat.choose n (k + 1) : ℝ)) :=
    mul_le_mul_of_nonneg_left hdist_le (by positivity)
  refine le_trans hmul ?_
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
  calc
    (n : ℝ) * (hammingCoboundaryDist X k f : ℝ) * (Nat.choose n (k + 2) : ℝ)
        ≤ (((k + 2 : Nat) : ℝ) * (hammingWeight X (k + 1) (coboundary X k f) : ℝ)) *
            (Nat.choose n (k + 2) : ℝ) := mul_le_mul_of_nonneg_right hmw (le_of_lt hden3)
    _ = (hammingWeight X (k + 1) (coboundary X k f) : ℝ) *
          (((k + 2 : Nat) : ℝ) * (Nat.choose n (k + 2) : ℝ)) := by ring
    _ = (hammingWeight X (k + 1) (coboundary X k f) : ℝ) *
          (((n - k - 1 : Nat) : ℝ) * (Nat.choose n (k + 1) : ℝ)) := by rw [← hch_real]

/-! ## Section 5: Strict `K_4` Witness (`h^1(K_4^{(2)}; 𝔽₂) = 3 > 2 = 4 / (4 - 1 - 1)`) -/

/-- Helper: balanced binary-tree universal quantifier over `[base, base + 2^k)`, keeping
kernel reduction depth `O(k)` instead of `O(2^k)`. -/
def allBitmasks (base : Nat) : Nat → (Nat → Bool) → Bool
  | 0, p => p base
  | k + 1, p => allBitmasks base k p && allBitmasks (base + 2 ^ k) k p

/-- Helper: balanced binary-tree existential quantifier over `[base, base + 2^k)`. -/
def anyBitmasks (base : Nat) : Nat → (Nat → Bool) → Bool
  | 0, p => p base
  | k + 1, p => anyBitmasks base k p || anyBitmasks (base + 2 ^ k) k p

/-- Correctness of `allBitmasks`: holds iff `p m = true` for all `base ≤ m < base + 2 ^ k`. -/
private theorem allBitmasks_iff (base k : Nat) (p : Nat → Bool) :
    allBitmasks base k p = true ↔ ∀ m, base ≤ m → m < base + 2 ^ k → p m = true := by
  induction k generalizing base with
  | zero =>
      simp only [allBitmasks, Nat.pow_zero]
      constructor
      · intro h m hlo hhi
        have heq : m = base := by omega
        subst heq; exact h
      · intro h; exact h base (le_refl _) (by omega)
  | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      simp only [allBitmasks, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hL, hR⟩ m hlo hhi
        by_cases hmid : m < base + 2 ^ k
        · exact hL m hlo hmid
        · exact hR m (by omega) (by omega)
      · intro h
        exact ⟨fun m hlo hhi => h m hlo (by omega), fun m hlo hhi => h m (by omega) (by omega)⟩

/-- Correctness of `anyBitmasks`: holds iff `∃ m, base ≤ m < base + 2 ^ k ∧ p m = true`. -/
private theorem anyBitmasks_iff (base k : Nat) (p : Nat → Bool) :
    anyBitmasks base k p = true ↔ ∃ m, base ≤ m ∧ m < base + 2 ^ k ∧ p m = true := by
  induction k generalizing base with
  | zero =>
      simp only [anyBitmasks, Nat.pow_zero]
      constructor
      · intro h; exact ⟨base, le_refl _, by omega, h⟩
      · rintro ⟨m, hlo, hhi, hm⟩
        have heq : m = base := by omega
        subst heq
        exact hm
  | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      simp only [anyBitmasks, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨m, hlo, hhi, hm⟩ | ⟨m, hlo, hhi, hm⟩)
        · exact ⟨m, hlo, by omega, hm⟩
        · exact ⟨m, by omega, by omega, hm⟩
      · rintro ⟨m, hlo, hhi, hm⟩
        by_cases hmid : m < base + 2 ^ k
        · exact Or.inl ⟨m, hlo, hmid, hm⟩
        · exact Or.inr ⟨m, by omega, by omega, hm⟩

/-- Helper: `1 <<< k < 2 ^ m` whenever `k < m`. -/
private theorem one_shiftLeft_lt_two_pow {m k : Nat} (hk : k < m) : 1 <<< k < 2 ^ m := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by decide) hk

/-- Helper: sum of Boolean indicators over `Fin m` equals `List.countP` over `List.finRange m`. -/
private theorem sum_fin_ite_eq_countP_nat {m : Nat} (p : Fin m → Bool) :
    (∑ i : Fin m, if p i = true then (1 : Nat) else 0) = (List.finRange m).countP p := by
  have hl : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
    ext i
    simp
  rw [← hl, List.sum_toFinset _ (List.nodup_finRange m)]
  induction (List.finRange m) with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
      cases p x
      · simp [ih]
      · simp [ih]; omega

/-- Helper: real-valued sum of Boolean indicators over `Fin m` equals `((List.finRange m).countP p : ℝ)`. -/
private theorem sum_fin_ite_eq_countP_real {m : Nat} (p : Fin m → Bool) :
    (∑ i : Fin m, if p i = true then (1 : ℝ) else 0) = ((List.finRange m).countP p : ℝ) := by
  have hnat := sum_fin_ite_eq_countP_nat p
  have hcast : ((∑ i : Fin m, if p i = true then (1 : Nat) else 0 : Nat) : ℝ) =
      ((List.finRange m).countP p : ℝ) := by exact_mod_cast hnat
  rw [← hcast, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases p i <;> simp

/-- Helper: generic bit-test identity for foldl bitmask encoders over `Fin m`. -/
private theorem foldl_encode_testBit {m : Nat} (p : Fin m → Bool) (i : Fin m) :
    ((List.finRange m).foldl (fun a x => if p x then a ||| (1 <<< x.val) else a) 0).testBit i.val =
      p i := by
  have hstep : ∀ (l : List (Fin m)) (acc : Nat), l.Nodup →
      (l.foldl (fun a x => if p x then a ||| (1 <<< x.val) else a) acc).testBit i.val =
        (acc.testBit i.val || (decide (i ∈ l) && p i)) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons x xs ih =>
        intro acc hnd
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, ih _ hnd.2]
        by_cases hxi : i = x
        · subst hxi
          have hnot : i ∉ xs := hnd.1
          simp only [List.mem_cons, true_or, decide_true, Bool.true_and, hnot,
            decide_false, Bool.false_and, Bool.or_false]
          cases hp : p i
          · simp
          · simp [Nat.testBit_or, Nat.testBit_shiftLeft]
        · have hne : x.val ≠ i.val := fun h => hxi (Fin.ext h.symm)
          simp only [List.mem_cons, hxi, false_or]
          cases hp : p x
          · simp
          · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have hbit : ((i.val ≥ x.val) && (1 : Nat).testBit (i.val - x.val)) = false := by
              by_cases hge : i.val ≥ x.val
              · have hpos : 0 < i.val - x.val := by omega
                have ht : (1 : Nat).testBit (i.val - x.val) = false :=
                  Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
                    (Nat.pow_le_pow_right (by omega : 0 < 2) hpos))
                simp [hge, ht]
              · simp [hge]
            rw [hbit, Bool.or_false]
  rw [hstep (List.finRange m) 0 (List.nodup_finRange m)]
  simp [List.mem_finRange]

/-- Helper: generic upper bound `< 2 ^ m` for foldl bitmask encoders over `Fin m`. -/
private theorem foldl_encode_lt {m : Nat} (p : Fin m → Bool) :
    (List.finRange m).foldl (fun a x => if p x then a ||| (1 <<< x.val) else a) 0 < 2 ^ m := by
  have hstep : ∀ (l : List (Fin m)) (acc : Nat), acc < 2 ^ m →
      l.foldl (fun a x => if p x then a ||| (1 <<< x.val) else a) acc < 2 ^ m := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x xs ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        split_ifs
        · exact Nat.or_lt_two_pow h (one_shiftLeft_lt_two_pow x.isLt)
        · exact h
  exact hstep (List.finRange m) 0 (Nat.two_pow_pos m)

/-- The 6 canonical edges of `K_4`, indexed by `Fin 6`. -/
def k4Edge : Fin 6 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {0, 3}
  | ⟨3, _⟩ => {1, 2}
  | ⟨4, _⟩ => {1, 3}
  | ⟨5, _⟩ => {2, 3}

/-- The 4 triangles of `K_4`, indexed by `Fin 4`. -/
def k4Tri : Fin 4 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {0, 1, 3}
  | ⟨2, _⟩ => {0, 2, 3}
  | ⟨3, _⟩ => {1, 2, 3}

/-- The 4 triangles of `K_4`, each specified as the 3 edge indices of its boundary. -/
def k4TriEdges : Fin 4 → Fin 6 × Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 1, 3)
  | ⟨1, _⟩ => (0, 2, 4)
  | ⟨2, _⟩ => (1, 2, 5)
  | ⟨3, _⟩ => (3, 4, 5)

/-- Endpoints `(u, v)` of each of the 6 edges of `K_4`. -/
def k4EdgeVerts : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

/-- Bitmask evaluation of `δ^1` weight on a `6`-bit edge cochain of `K_4`. -/
def k4CoboundaryWeight (mask : Nat) : Nat :=
  (List.finRange 4).countP fun t =>
    let (e1, e2, e3) := k4TriEdges t
    xor (xor (mask.testBit e1.val) (mask.testBit e2.val)) (mask.testBit e3.val)

/-- Bitmask cut coboundary `δ^0 g` of a `4`-bit vertex cochain `g` on `K_4`. -/
def k4CutMask (vmask : Nat) : Nat :=
  (List.finRange 6).foldl (fun acc e =>
    let (u, v) := k4EdgeVerts e
    if xor (vmask.testBit u.val) (vmask.testBit v.val) then acc ||| (1 <<< e.val) else acc) 0

/-- Bitmask Hamming weight over `Fin m`. -/
def bitWeight (m mask : Nat) : Nat :=
  (List.finRange m).countP fun i => mask.testBit i.val

/-- Choice-free finite verification on `K_4` (`k = 1`): for every 6-bit 1-cochain `m`, there
exists a 4-bit vertex cochain `g` such that `2 · wt(m ⊕ δ^0 g) ≤ |δ^1 m|`, with exact tightness
`wt = 1, |δ^1| = 2` on a single edge (normalized ratio `(2/4)/(1/6) = 3 > 2 = 4/(4-1-1)`). -/
theorem k4_k1_bitmask_ratio_decide :
    ((List.range 64).all fun m =>
      (List.range 16).any fun g =>
        2 * bitWeight 6 (m ^^^ k4CutMask g) ≤ k4CoboundaryWeight m) = true ∧
    k4CoboundaryWeight 1 = 2 ∧
    ((List.range 16).all fun g => 1 ≤ bitWeight 6 (1 ^^^ k4CutMask g)) = true := by
  decide

/-- Encode a `Cochain 4` on the 6 edges of `K_4` as a `Nat` bitmask `< 64`. -/
def encodeK4Cochain (f : Cochain 4) : Nat :=
  (List.finRange 6).foldl (fun acc e =>
    if decide (f (k4Edge e) ≠ 0) then acc ||| (1 <<< e.val) else acc) 0

/-- Decode a `4`-bit vertex mask to a `0`-cochain on `Fin 4`. -/
def decodeK4VertexCochain (vmask : Nat) : Cochain 4 :=
  fun σ =>
    if h : σ.card = 1 then
      if vmask.testBit (σ.min' (Finset.card_pos.mp (by omega))).val then 1 else 0
    else 0

/-- Helper: bit test of `encodeK4Cochain f`. -/
private theorem encodeK4Cochain_testBit (f : Cochain 4) (e : Fin 6) :
    (encodeK4Cochain f).testBit e.val = decide (f (k4Edge e) ≠ 0) :=
  foldl_encode_testBit (fun x => decide (f (k4Edge x) ≠ 0)) e

/-- Helper: `encodeK4Cochain f < 64`. -/
private theorem encodeK4Cochain_lt (f : Cochain 4) : encodeK4Cochain f < 64 :=
  foldl_encode_lt (fun x => decide (f (k4Edge x) ≠ 0))

/-- Helper: bit test of `k4CutMask g` equals `xor` of the endpoint bits. -/
private theorem k4CutMask_testBit (g : Nat) (e : Fin 6) :
    (k4CutMask g).testBit e.val =
      xor (g.testBit (k4EdgeVerts e).1.val) (g.testBit (k4EdgeVerts e).2.val) :=
  foldl_encode_testBit (fun x => xor (g.testBit (k4EdgeVerts x).1.val) (g.testBit (k4EdgeVerts x).2.val)) e

/-- Helper: 2-element sum on a pair `{a, b}` (`a ≠ b`). -/
private theorem sum_pair_erase {n : Nat} (f : Cochain n) {a b : Fin n} (hab : a ≠ b) :
    ∑ v ∈ ({a, b} : Finset (Fin n)), f (({a, b} : Finset (Fin n)).erase v) = f {b} + f {a} := by
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton, Finset.erase_insert (by simp [hab])]
  have he : ({a, b} : Finset (Fin n)).erase b = {a} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxb, rfl | rfl⟩; exact rfl; exact False.elim (hxb rfl)
    · rintro rfl; exact ⟨hab, Or.inl rfl⟩
  rw [he]

/-- Helper: 3-element sum on a triple `{a, b, c}` (pairwise distinct). -/
private theorem sum_triple_erase {n : Nat} (f : Cochain n) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ v ∈ ({a, b, c} : Finset (Fin n)), f (({a, b, c} : Finset (Fin n)).erase v) =
      f {a, b} + f {a, c} + f {b, c} := by
  have h1 : ({a, b, c} : Finset (Fin n)).erase a = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxa, rfl | rfl | rfl⟩; exact False.elim (hxa rfl); exact Or.inl rfl; exact Or.inr rfl
    · rintro (rfl | rfl); exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hac.symm, Or.inr (Or.inr rfl)⟩
  have h2 : ({a, b, c} : Finset (Fin n)).erase b = {a, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxb, rfl | rfl | rfl⟩; exact Or.inl rfl; exact False.elim (hxb rfl); exact Or.inr rfl
    · rintro (rfl | rfl); exact ⟨hab, Or.inl rfl⟩; exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩
  have h3 : ({a, b, c} : Finset (Fin n)).erase c = {a, b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxc, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact False.elim (hxc rfl)
    · rintro (rfl | rfl); exact ⟨hac, Or.inl rfl⟩; exact ⟨hbc, Or.inr (Or.inl rfl)⟩
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton, h1, h2, h3]
  ring

/-- Helper: `coboundary K_4 0 (decodeK4VertexCochain g)` on edge `e` matches `k4CutMask g`. -/
private theorem k4_coboundary0_decode_ne_zero (g : Nat) (e : Fin 6) :
    decide (coboundary (completeComplex 4 2 (by decide)) 0 (decodeK4VertexCochain g) (k4Edge e) ≠ 0) =
      (k4CutMask g).testBit e.val := by
  have hmem : k4Edge e ∈ faces (completeComplex 4 2 (by decide)) 1 := by
    rw [completeComplex_faces (by decide) (by decide)]
    fin_cases e <;> decide
  rw [k4CutMask_testBit]
  unfold coboundary
  simp only [hmem, ↓reduceIte]
  fin_cases e
  all_goals
    unfold k4Edge k4EdgeVerts
    rw [sum_pair_erase _ (by decide)]
    unfold decodeK4VertexCochain
    simp only [Finset.card_singleton, ↓reduceDIte, Finset.min'_singleton]
    cases g.testBit _ <;> cases g.testBit _ <;> decide

/-- Helper: `k4CoboundaryWeight (encodeK4Cochain f)` equals `hammingWeight K_4 2 (δ^1 f)`. -/
private theorem k4_coboundaryWeight_eq_hammingWeight (f : Cochain 4) :
    k4CoboundaryWeight (encodeK4Cochain f) =
      hammingWeight (completeComplex 4 2 (by decide)) 2
        (coboundary (completeComplex 4 2 (by decide)) 1 f) := by
  let X := completeComplex 4 2 (by decide)
  have htri_val : ∀ (a b c : ZMod 2),
      decide (a + b + c ≠ 0) = xor (xor (decide (a ≠ 0)) (decide (b ≠ 0))) (decide (c ≠ 0)) := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have hmatch : ∀ t : Fin 4,
      (let (e1, e2, e3) := k4TriEdges t
       xor (xor ((encodeK4Cochain f).testBit e1.val) ((encodeK4Cochain f).testBit e2.val))
         ((encodeK4Cochain f).testBit e3.val)) =
      decide (coboundary X 1 f (k4Tri t) ≠ 0) := by
    intro t
    have hmem : k4Tri t ∈ faces X 2 := by
      rw [completeComplex_faces (by decide) (by decide)]
      fin_cases t <;> decide
    unfold coboundary
    simp only [hmem, ↓reduceIte]
    fin_cases t
    · simp only [k4TriEdges, k4Tri, encodeK4Cochain_testBit]
      unfold k4Edge
      exact (htri_val _ _ _).symm.trans (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)).symm)
    · simp only [k4TriEdges, k4Tri, encodeK4Cochain_testBit]
      unfold k4Edge
      exact (htri_val _ _ _).symm.trans (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)).symm)
    · simp only [k4TriEdges, k4Tri, encodeK4Cochain_testBit]
      unfold k4Edge
      exact (htri_val _ _ _).symm.trans (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)).symm)
    · simp only [k4TriEdges, k4Tri, encodeK4Cochain_testBit]
      unfold k4Edge
      exact (htri_val _ _ _).symm.trans (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)).symm)
  unfold k4CoboundaryWeight hammingWeight
  have hfaces : faces X 2 = Finset.univ.image k4Tri := by
    rw [completeComplex_faces (by decide) (by decide)]
    decide
  have hinj : Function.Injective k4Tri := by decide
  rw [hfaces, Finset.card_filter, Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [show (fun t : Fin 4 =>
      let (e1, e2, e3) := k4TriEdges t
      xor (xor ((encodeK4Cochain f).testBit e1.val) ((encodeK4Cochain f).testBit e2.val))
        ((encodeK4Cochain f).testBit e3.val)) =
      (fun t : Fin 4 => decide (coboundary X 1 f (k4Tri t) ≠ 0)) from funext hmatch]
  rw [← sum_fin_ite_eq_countP_nat]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : coboundary X 1 f (k4Tri t) ≠ 0
  · simp [h, X]
  · simp [h, X]

/-- Helper: `hammingWeight K_4 1 (f + δ^0 (decodeK4VertexCochain g))` matches
`bitWeight 6 (encodeK4Cochain f ^^^ k4CutMask g)`. -/
private theorem k4_hammingWeight_add_eq_bitWeight (f : Cochain 4) (g : Nat) :
    hammingWeight (completeComplex 4 2 (by decide)) 1
        (f + coboundary (completeComplex 4 2 (by decide)) 0 (decodeK4VertexCochain g)) =
      bitWeight 6 (encodeK4Cochain f ^^^ k4CutMask g) := by
  let X := completeComplex 4 2 (by decide)
  let b := coboundary X 0 (decodeK4VertexCochain g)
  have hxor : ∀ e : Fin 6,
      decide ((f + b) (k4Edge e) ≠ 0) = (encodeK4Cochain f ^^^ k4CutMask g).testBit e.val := by
    intro e
    rw [Nat.testBit_xor, encodeK4Cochain_testBit f e, ← k4_coboundary0_decode_ne_zero g e]
    simp only [Pi.add_apply]
    change decide (f (k4Edge e) + b (k4Edge e) ≠ 0) =
      xor (decide (f (k4Edge e) ≠ 0)) (decide (b (k4Edge e) ≠ 0))
    generalize f (k4Edge e) = a
    generalize b (k4Edge e) = c
    fin_cases a <;> fin_cases c <;> decide
  unfold hammingWeight bitWeight
  have hfaces : faces X 1 = Finset.univ.image k4Edge := by
    rw [completeComplex_faces (by decide) (by decide)]
    decide
  have hinj : Function.Injective k4Edge := by decide
  rw [hfaces, Finset.card_filter, Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [← sum_fin_ite_eq_countP_nat]
  apply Finset.sum_congr rfl
  intro e _
  rw [← hxor e]
  change (if (f + b) (k4Edge e) ≠ 0 then 1 else 0) =
    if decide ((f + b) (k4Edge e) ≠ 0) = true then 1 else 0
  by_cases h : (f + b) (k4Edge e) = 0 <;> simp [h]

/-- **Sharp `K_4, k = 1` Witness (`h^1(K_4^{(2)}; 𝔽₂) = 3 > 2 = 4 / (4 - 1 - 1)`):**
demonstrates that the Meshulam–Wallach formula `n / (n - k - 1)` is a **lower bound (`≥`)**, not
an equality, with a concrete single-edge cochain achieving the exact normalized ratio `3`. -/
theorem k4_k1_exact_coboundary_gt_mw_bound :
    HasCoboundaryExpansion (completeComplex 4 2 (by decide)) 1 3 ∧
    ((4 : ℝ) / ((4 - 1 - 1 : Nat) : ℝ) < 3) ∧
    ∃ f : Cochain 4,
      coboundaryDist (completeComplex 4 2 (by decide)) 1 f = 1 / 6 ∧
      cochainNorm (completeComplex 4 2 (by decide)) 2
        (coboundary (completeComplex 4 2 (by decide)) 1 f) = 1 / 2 := by
  let X := completeComplex 4 2 (by decide)
  have hc2_nat : Nat.choose 4 2 = 6 := by decide
  have hc3_nat : Nat.choose 4 3 = 4 := by decide
  have hexp3 : HasCoboundaryExpansion X 1 3 := by
    intro f
    have hdec := List.all_eq_true.mp k4_k1_bitmask_ratio_decide.1 (encodeK4Cochain f)
      (List.mem_range.mpr (encodeK4Cochain_lt f))
    rcases List.any_eq_true.mp hdec with ⟨g, _, hg_le_b⟩
    have hg_le : 2 * bitWeight 6 (encodeK4Cochain f ^^^ k4CutMask g) ≤
        k4CoboundaryWeight (encodeK4Cochain f) := of_decide_eq_true hg_le_b
    rw [← k4_hammingWeight_add_eq_bitWeight f g, k4_coboundaryWeight_eq_hammingWeight f] at hg_le
    let b := coboundary X 0 (decodeK4VertexCochain g)
    have hb : IsCoboundary X 1 b := ⟨decodeK4VertexCochain g, fun _ _ => rfl⟩
    have hdist_le : coboundaryDist X 1 f ≤ cochainNorm X 1 (f + b) := coboundaryDist_le X 1 f b hb
    rw [completeComplex_cochainNorm_eq (by decide) (by decide) (f + b), hc2_nat] at hdist_le
    rw [completeComplex_cochainNorm_eq (by decide) (by decide) (coboundary X 1 f), hc3_nat]
    have hg_real : 2 * (hammingWeight X 1 (f + b) : ℝ) ≤
        (hammingWeight X 2 (coboundary X 1 f) : ℝ) := by exact_mod_cast hg_le
    have h6 : ((6 : Nat) : ℝ) = 6 := by norm_num
    have h4 : ((4 : Nat) : ℝ) = 4 := by norm_num
    rw [h6] at hdist_le
    rw [h4]
    linarith
  refine ⟨hexp3, by norm_num, ?_⟩
  let f0 : Cochain 4 := fun σ => if σ = {0, 1} then 1 else 0
  have henc0 : encodeK4Cochain f0 = 1 := by decide
  have hdf : cochainNorm X 2 (coboundary X 1 f0) = 1 / 2 := by
    rw [completeComplex_cochainNorm_eq (by decide) (by decide) (coboundary X 1 f0), hc3_nat]
    rw [← k4_coboundaryWeight_eq_hammingWeight f0, henc0, k4_k1_bitmask_ratio_decide.2.1]
    norm_num
  have hdist_le : coboundaryDist X 1 f0 ≤ 1 / 6 := by
    have h0 := coboundaryDist_le X 1 f0 0 (isCoboundary_zero X 1)
    rw [add_zero, completeComplex_cochainNorm_eq (by decide) (by decide) f0, hc2_nat] at h0
    have hw : hammingWeight X 1 f0 = 1 := by
      have h := k4_hammingWeight_add_eq_bitWeight f0 0
      have hb0 : coboundary X 0 (decodeK4VertexCochain 0) = 0 := by
        funext τ
        unfold coboundary decodeK4VertexCochain
        simp
      rw [hb0, add_zero, henc0] at h
      have hbw : bitWeight 6 (1 ^^^ k4CutMask 0) = 1 := by decide
      rw [hbw] at h
      exact h
    rw [hw] at h0
    norm_num at h0
    exact h0
  have hdist_ge : 1 / 6 ≤ coboundaryDist X 1 f0 := by
    rcases exists_coboundary_achieving_dist X 1 f0 with ⟨b, hb, heq⟩
    rw [heq]
    rcases hb with ⟨u, hu⟩
    let vmask : Nat :=
      (if u {0} ≠ 0 then 1 else 0) + (if u {1} ≠ 0 then 2 else 0) +
      (if u {2} ≠ 0 then 4 else 0) + (if u {3} ≠ 0 then 8 else 0)
    have hvm_lt : vmask < 16 := by
      dsimp only [vmask]; split_ifs <;> omega
    have hu_eq : ∀ σ ∈ faces X 0, u σ = decodeK4VertexCochain vmask σ := by
      intro σ hσ
      have hcard : σ.card = 1 := card_of_mem_faces X hσ
      rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
      unfold decodeK4VertexCochain
      simp only [Finset.card_singleton, ↓reduceDIte, Finset.min'_singleton]
      have hbit_u : ∀ (i : Fin 4) (a0 a1 a2 a3 : ZMod 2),
          (if ((if a0 ≠ 0 then 1 else 0) + (if a1 ≠ 0 then 2 else 0) +
               (if a2 ≠ 0 then 4 else 0) + (if a3 ≠ 0 then 8 else 0)).testBit i.val
           then (1 : ZMod 2) else 0) =
          match i with | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 := by
        intro i a0 a1 a2 a3
        fin_cases i <;> fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> decide
      have hres := hbit_u v (u {0}) (u {1}) (u {2}) (u {3})
      dsimp only [vmask]
      rw [hres]
      fin_cases v <;> rfl
    have hb_eq : ∀ σ ∈ faces X 1, b σ = coboundary X 0 (decodeK4VertexCochain vmask) σ := by
      intro σ hσ
      rw [hu σ hσ, coboundary_congr_on_faces X hu_eq]
    have hnorm_eq : cochainNorm X 1 (f0 + b) =
        cochainNorm X 1 (f0 + coboundary X 0 (decodeK4VertexCochain vmask)) := by
      apply cochainNorm_congr_on_faces X
      intro σ hσ
      simp only [Pi.add_apply, hb_eq σ hσ]
    rw [hnorm_eq, completeComplex_cochainNorm_eq (by decide) (by decide), hc2_nat,
      k4_hammingWeight_add_eq_bitWeight f0 vmask, henc0]
    have hge1 : 1 ≤ bitWeight 6 (1 ^^^ k4CutMask vmask) :=
      of_decide_eq_true (List.all_eq_true.mp k4_k1_bitmask_ratio_decide.2.2 vmask
        (List.mem_range.mpr hvm_lt))
    have hge1_real : (1 : ℝ) ≤ (bitWeight 6 (1 ^^^ k4CutMask vmask) : ℝ) := by exact_mod_cast hge1
    norm_num
    linarith
  exact ⟨f0, le_antisymm hdist_le hdist_ge, hdf⟩

/-! ## Section 6: Triangulated Cylinder `S^1 × I` Guard & Coboundary-vs-Cosystolic Separation -/

/-- A 6-vertex, 12-edge, 6-triangle pure `2`-dimensional simplicial complex homeomorphic to the
triangulated cylinder `S^1 × I` (lateral boundary of a triangular prism with bottom cycle
`0 - 1 - 2 - 0` and top cycle `3 - 4 - 5 - 3`). -/
def cylinderComplex : PureSimplicialComplex 6 2 where
  topFaces := {{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {0, 2, 5}, {0, 3, 5}}
  topFaces_nonempty := ⟨{0, 1, 3}, by decide⟩
  topFaces_card := by decide

/-- The 12 canonical edges of `cylinderComplex`, indexed by `Fin 12`. -/
def cylEdge : Fin 12 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {0, 3}
  | ⟨3, _⟩ => {0, 5}
  | ⟨4, _⟩ => {1, 2}
  | ⟨5, _⟩ => {1, 3}
  | ⟨6, _⟩ => {1, 4}
  | ⟨7, _⟩ => {2, 4}
  | ⟨8, _⟩ => {2, 5}
  | ⟨9, _⟩ => {3, 4}
  | ⟨10, _⟩ => {3, 5}
  | ⟨11, _⟩ => {4, 5}

/-- Endpoints `(u, v)` of each edge of `cylinderComplex`. -/
def cylEdgeVerts : Fin 12 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (0, 5)
  | ⟨4, _⟩ => (1, 2)
  | ⟨5, _⟩ => (1, 3)
  | ⟨6, _⟩ => (1, 4)
  | ⟨7, _⟩ => (2, 4)
  | ⟨8, _⟩ => (2, 5)
  | ⟨9, _⟩ => (3, 4)
  | ⟨10, _⟩ => (3, 5)
  | ⟨11, _⟩ => (4, 5)

/-- Raw top-face multiplicity of each edge of `cylinderComplex` (`1` on boundary cycles, `2` on
interior edges). -/
def cylEdgeRawWeight : Fin 12 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 1

/-- The 6 triangles of `cylinderComplex`, indexed by `Fin 6`. -/
def cylTri : Fin 6 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 1, 3}
  | ⟨1, _⟩ => {1, 3, 4}
  | ⟨2, _⟩ => {1, 2, 4}
  | ⟨3, _⟩ => {2, 4, 5}
  | ⟨4, _⟩ => {0, 2, 5}
  | ⟨5, _⟩ => {0, 3, 5}

/-- The 6 triangles of `cylinderComplex`, represented by the 3 edge indices of their boundary. -/
def cylTriEdges : Fin 6 → Fin 12 × Fin 12 × Fin 12
  | ⟨0, _⟩ => (0, 2, 5)
  | ⟨1, _⟩ => (5, 6, 9)
  | ⟨2, _⟩ => (4, 6, 7)
  | ⟨3, _⟩ => (7, 8, 11)
  | ⟨4, _⟩ => (1, 3, 8)
  | ⟨5, _⟩ => (2, 3, 10)

/-- Explicit transverse `1`-cocycle `z_cyl` supported on the 3 edges `{{0, 2}, {2, 5}, {4, 5}}`
cutting across the cylinder `S^1 × I`. -/
def cylinderCocycle : Cochain 6 :=
  fun σ => if σ = {0, 2} ∨ σ = {2, 5} ∨ σ = {4, 5} then 1 else 0

/-- Bitmask cut coboundary `δ^0 g` on `cylinderComplex`. -/
def cylCutMask (vmask : Nat) : Nat :=
  (List.finRange 12).foldl (fun acc e =>
    let (u, v) := cylEdgeVerts e
    if xor (vmask.testBit u.val) (vmask.testBit v.val) then acc ||| (1 <<< e.val) else acc) 0

/-- Raw weighted `1`-cochain weight on `cylinderComplex` (denominator `18`). -/
def cylEdgeMaskWeight (emask : Nat) : Nat :=
  (List.finRange 12).foldl (fun acc e =>
    if emask.testBit e.val then acc + cylEdgeRawWeight e else acc) 0

/-- `6`-bit syndrome mask of `δ^1` on `cylinderComplex`. -/
def cylSyndromeMask (emask : Nat) : Nat :=
  (List.finRange 6).foldl (fun acc t =>
    let (e1, e2, e3) := cylTriEdges t
    if xor (xor (emask.testBit e1.val) (emask.testBit e2.val)) (emask.testBit e3.val)
    then acc ||| (1 <<< t.val) else acc) 0

/-- Number of triangles in `cylinderComplex` where `δ^1` is nonzero for a `12`-bit edge mask. -/
def cylCoboundary1Count (emask : Nat) : Nat :=
  (List.finRange 6).countP fun t =>
    let (e1, e2, e3) := cylTriEdges t
    xor (xor (emask.testBit e1.val) (emask.testBit e2.val)) (emask.testBit e3.val)

/-- Minimum-weight `12`-bit edge-mask representative for each of the `64` `6`-bit syndromes on
`cylinderComplex`. -/
def cylSyndromeRep (s : Nat) : Nat :=
  ([0, 1, 512, 32, 16, 17, 64, 48, 2048, 2049, 2560, 2080, 128, 129, 640, 160,
    2, 3, 514, 34, 18, 19, 66, 50, 256, 257, 768, 288, 130, 131, 320, 162,
    1024, 4, 1536, 516, 1040, 20, 1088, 68, 3072, 2052, 3584, 2564, 1152, 132, 1664, 644,
    8, 6, 520, 40, 24, 22, 72, 56, 1280, 260, 1792, 772, 136, 134, 648, 168].getD s 0)

/-- Spanning-tree vertex potential (`6`-bit mask) determined by tree edges
`{0,1}`, `{1,2}`, `{0,3}`, `{3,4}`, `{4,5}` (indices `0, 4, 2, 9, 11`) of `cylinderComplex`. -/
def cylTreePotential (m : Nat) : Nat :=
  let b1 := m.testBit 0
  let b2 := xor b1 (m.testBit 4)
  let b3 := m.testBit 2
  let b4 := xor b3 (m.testBit 9)
  let b5 := xor b4 (m.testBit 11)
  (if b1 then 2 else 0) ||| (if b2 then 4 else 0) ||| (if b3 then 8 else 0) |||
    (if b4 then 16 else 0) ||| (if b5 then 32 else 0)

/-- Choice-free `O(64)` finite certificate for `cylinderComplex` (`S^1 × I`):
1. `0`-coboundary expansion `h^0 ≥ 8 / 9` (`9 · rawWt(δ^0 g) ≥ 8 · min(3·|g|, 18 - 3·|g|)`),
2. `z_cyl` (bitmask `2306`) is a `1`-cocycle not in `B^1`,
3. every shifted cocycle `cylCutMask v ^^^ 1034` (`v < 64`) has raw edge weight `≥ 4` (systole
   `≥ 4 / 18 = 2 / 9`),
4. every `6`-bit syndrome `s < 64` has representative `r = cylSyndromeRep s < 4096` with exact
   syndrome `s` and raw edge weight `≤ bitWeight 6 s` (normalized cosystolic expansion `ε = 3`). -/
theorem cylinder_finite_certificates_decide :
    allBitmasks 0 6 (fun v =>
      decide (8 * min (3 * bitWeight 6 v) (18 - 3 * bitWeight 6 v) ≤
        9 * cylEdgeMaskWeight (cylCutMask v))) = true ∧
    cylCoboundary1Count 2306 = 0 ∧
    allBitmasks 0 6 (fun v => cylCutMask v != 2306) = true ∧
    allBitmasks 0 6 (fun v => decide (4 ≤ cylEdgeMaskWeight (cylCutMask v ^^^ 1034))) = true ∧
    allBitmasks 0 6 (fun s =>
      let r := cylSyndromeRep s
      decide (r < 4096) && (cylSyndromeMask r == s) &&
        decide (cylEdgeMaskWeight r ≤ bitWeight 6 s)) = true := by
  decide

/-- The `0`-faces of `cylinderComplex` are the 6 singletons `{0}, ..., {5}`. -/
theorem cylinderComplex_faces0 :
    faces cylinderComplex 0 = Finset.univ.image (fun v : Fin 6 => ({v} : Finset (Fin 6))) := by
  decide

/-- Every vertex of `cylinderComplex` has raw weight `3` (`totalRawWeight = 18`). -/
theorem cylinderComplex_rawWeight0 (v : Fin 6) :
    rawWeight cylinderComplex {v} = 3 := by
  fin_cases v <;> decide

/-- The `1`-faces of `cylinderComplex` are the 12 edges `cylEdge 0 .. cylEdge 11`. -/
theorem cylinderComplex_faces1 :
    faces cylinderComplex 1 = Finset.univ.image cylEdge := by
  decide

/-- Every edge `cylEdge e` has raw weight `cylEdgeRawWeight e`. -/
theorem cylinderComplex_rawWeight1 (e : Fin 12) :
    rawWeight cylinderComplex (cylEdge e) = cylEdgeRawWeight e := by
  fin_cases e <;> decide

/-- Encode a `0`-cochain on `cylinderComplex` as a `6`-bit `Nat`. -/
def encodeCyl0 (f : Cochain 6) : Nat :=
  (List.finRange 6).foldl (fun acc v =>
    if decide (f {v} ≠ 0) then acc ||| (1 <<< v.val) else acc) 0

/-- Encode a `1`-cochain on `cylinderComplex` as a `12`-bit `Nat`. -/
def encodeCyl1 (f : Cochain 6) : Nat :=
  (List.finRange 12).foldl (fun acc e =>
    if decide (f (cylEdge e) ≠ 0) then acc ||| (1 <<< e.val) else acc) 0

/-- Decode a `12`-bit edge mask to a `1`-cochain supported on `cylinderComplex`'s edges. -/
def decodeCyl1 (emask : Nat) : Cochain 6 :=
  fun σ =>
    if (List.finRange 12).any (fun e => decide (σ = cylEdge e) && emask.testBit e.val)
    then 1 else 0

/-- Helper: bit test of `encodeCyl0 f`. -/
private theorem encodeCyl0_testBit (f : Cochain 6) (v : Fin 6) :
    (encodeCyl0 f).testBit v.val = decide (f {v} ≠ 0) :=
  foldl_encode_testBit (fun x => decide (f {x} ≠ 0)) v

/-- Helper: `encodeCyl0 f < 64`. -/
private theorem encodeCyl0_lt (f : Cochain 6) : encodeCyl0 f < 64 :=
  foldl_encode_lt (fun x => decide (f {x} ≠ 0))

/-- Helper: bit test of `encodeCyl1 f`. -/
private theorem encodeCyl1_testBit (f : Cochain 6) (e : Fin 12) :
    (encodeCyl1 f).testBit e.val = decide (f (cylEdge e) ≠ 0) :=
  foldl_encode_testBit (fun x => decide (f (cylEdge x) ≠ 0)) e

/-- Helper: `encodeCyl1 f < 4096`. -/
private theorem encodeCyl1_lt (f : Cochain 6) : encodeCyl1 f < 4096 :=
  foldl_encode_lt (fun x => decide (f (cylEdge x) ≠ 0))

/-- Helper: `cylEdge` is injective on `Fin 12`. -/
private theorem cylEdge_injective : Function.Injective cylEdge := by
  decide

/-- Helper: `decodeCyl1 m` on `cylEdge e` tests bit `e` of `m`. -/
private theorem decodeCyl1_cylEdge (m : Nat) (e : Fin 12) :
    decide (decodeCyl1 m (cylEdge e) ≠ 0) = m.testBit e.val := by
  unfold decodeCyl1
  have hany : (List.finRange 12).any (fun x => decide (cylEdge e = cylEdge x) && m.testBit x.val) =
      m.testBit e.val := by
    cases hb : m.testBit e.val
    · rw [Bool.eq_false_iff]
      intro htrue
      rcases List.any_eq_true.mp htrue with ⟨x, _, hx⟩
      rw [Bool.and_eq_true, decide_eq_true_eq] at hx
      have heq : e = x := cylEdge_injective hx.1
      subst heq
      rw [hb] at hx
      exact Bool.false_ne_true hx.2
    · apply List.any_eq_true.mpr
      exact ⟨e, List.mem_finRange e, by simp [hb]⟩
  rw [hany]
  cases m.testBit e.val <;> decide

/-- Helper: bit test of `cylSyndromeMask m` at triangle `t`. -/
private theorem cylSyndromeMask_testBit (m : Nat) (t : Fin 6) :
    (cylSyndromeMask m).testBit t.val =
      let (e1, e2, e3) := cylTriEdges t
      xor (xor (m.testBit e1.val) (m.testBit e2.val)) (m.testBit e3.val) :=
  foldl_encode_testBit
    (fun x =>
      let (e1, e2, e3) := cylTriEdges x
      xor (xor (m.testBit e1.val) (m.testBit e2.val)) (m.testBit e3.val)) t

/-- Helper: `cylSyndromeMask m < 64`. -/
private theorem cylSyndromeMask_lt (m : Nat) : cylSyndromeMask m < 64 :=
  foldl_encode_lt
    (fun x =>
      let (e1, e2, e3) := cylTriEdges x
      xor (xor (m.testBit e1.val) (m.testBit e2.val)) (m.testBit e3.val))

/-- Helper: `bitWeight 6 (cylSyndromeMask m) = cylCoboundary1Count m`. -/
private theorem bitWeight_cylSyndromeMask (m : Nat) :
    bitWeight 6 (cylSyndromeMask m) = cylCoboundary1Count m := by
  unfold bitWeight cylCoboundary1Count
  congr 1
  funext t
  exact cylSyndromeMask_testBit m t

/-- Helper: `cylSyndromeMask` is `𝔽₂`-linear (`cylSyndromeMask (a ^^^ b) = cylSyndromeMask a ^^^ cylSyndromeMask b`). -/
private theorem cylSyndromeMask_xor (a b : Nat) :
    cylSyndromeMask (a ^^^ b) = cylSyndromeMask a ^^^ cylSyndromeMask b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · rw [Nat.testBit_xor, cylSyndromeMask_testBit (a ^^^ b) ⟨i, hi⟩,
      cylSyndromeMask_testBit a ⟨i, hi⟩, cylSyndromeMask_testBit b ⟨i, hi⟩]
    simp only [Nat.testBit_xor]
    cases a.testBit (cylTriEdges ⟨i, hi⟩).1.val <;>
      cases b.testBit (cylTriEdges ⟨i, hi⟩).1.val <;>
      cases a.testBit (cylTriEdges ⟨i, hi⟩).2.1.val <;>
      cases b.testBit (cylTriEdges ⟨i, hi⟩).2.1.val <;>
      cases a.testBit (cylTriEdges ⟨i, hi⟩).2.2.val <;>
      cases b.testBit (cylTriEdges ⟨i, hi⟩).2.2.val <;>
      rfl
  · have hpow : 64 ≤ 2 ^ i := by
      have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ i)
      simpa using this
    rw [Nat.testBit_xor,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (cylSyndromeMask_lt (a ^^^ b)) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (cylSyndromeMask_lt a) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (cylSyndromeMask_lt b) hpow)]
    rfl

/-- Helper: `encodeCyl1 (a + b) = encodeCyl1 a ^^^ encodeCyl1 b`. -/
private theorem encodeCyl1_add (a b : Cochain 6) :
    encodeCyl1 (a + b) = encodeCyl1 a ^^^ encodeCyl1 b := by
  have hbit : ∀ x y : ZMod 2, decide (x + y ≠ 0) = xor (decide (x ≠ 0)) (decide (y ≠ 0)) := by
    intro x y; fin_cases x <;> fin_cases y <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · rw [encodeCyl1_testBit (a + b) ⟨i, hi⟩, Nat.testBit_xor,
      encodeCyl1_testBit a ⟨i, hi⟩, encodeCyl1_testBit b ⟨i, hi⟩]
    exact hbit (a (cylEdge ⟨i, hi⟩)) (b (cylEdge ⟨i, hi⟩))
  · have hpow : 4096 ≤ 2 ^ i := by
      have : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 12 ≤ i)
      simpa using this
    rw [Nat.testBit_xor,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeCyl1_lt (a + b)) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeCyl1_lt a) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeCyl1_lt b) hpow)]
    rfl

/-- Helper: `encodeCyl1 (decodeCyl1 m) = m` for `m < 4096`. -/
private theorem encodeCyl1_decodeCyl1 {m : Nat} (hm : m < 4096) :
    encodeCyl1 (decodeCyl1 m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · rw [encodeCyl1_testBit (decodeCyl1 m) ⟨i, hi⟩, decodeCyl1_cylEdge m ⟨i, hi⟩]
  · have hpow : 4096 ≤ 2 ^ i := by
      have : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 12 ≤ i)
      simpa using this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeCyl1_lt _) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow)]

/-- Helper: bit test of `cylCutMask m`. -/
private theorem cylCutMask_testBit (m : Nat) (e : Fin 12) :
    (cylCutMask m).testBit e.val =
      xor (m.testBit (cylEdgeVerts e).1.val) (m.testBit (cylEdgeVerts e).2.val) :=
  foldl_encode_testBit
    (fun x => xor (m.testBit (cylEdgeVerts x).1.val) (m.testBit (cylEdgeVerts x).2.val)) e

/-- Helper: `cylCutMask m < 4096`. -/
private theorem cylCutMask_lt (m : Nat) : cylCutMask m < 4096 :=
  foldl_encode_lt
    (fun x => xor (m.testBit (cylEdgeVerts x).1.val) (m.testBit (cylEdgeVerts x).2.val))

/-- Helper: `cylTreePotential m < 64`. -/
private theorem cylTreePotential_lt (m : Nat) : cylTreePotential m < 64 := by
  unfold cylTreePotential
  dsimp only
  cases m.testBit 0 <;> cases m.testBit 4 <;> cases m.testBit 2 <;>
    cases m.testBit 9 <;> cases m.testBit 11 <;> decide

/-- Exact spanning-tree classification of `1`-cocycles on `cylinderComplex`: every `12`-bit mask
`m < 4096` with `cylCoboundary1Count m = 0` equals either `cylCutMask v` or `cylCutMask v ^^^ 1034`
for `v = cylTreePotential m`. Verified via `O(4096)` balanced binary-tree `decide`. -/
private theorem cyl_cocycle_classification {m : Nat} (hm : m < 4096)
    (hcoc : cylCoboundary1Count m = 0) :
    m = cylCutMask (cylTreePotential m) ∨ m = cylCutMask (cylTreePotential m) ^^^ 1034 := by
  have hall : allBitmasks 0 12 (fun x =>
      (cylCoboundary1Count x != 0) ||
      (x == cylCutMask (cylTreePotential x)) ||
      (x == (cylCutMask (cylTreePotential x) ^^^ 1034))) = true := by
    decide
  have hx := (allBitmasks_iff 0 12 _).mp hall m (Nat.zero_le _) (by simpa using hm)
  rw [hcoc] at hx
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hx
  exact hx

/-- Helper: `encodeCyl1 (coboundary cylinderComplex 0 g) = cylCutMask (encodeCyl0 g)`. -/
private theorem encodeCyl1_coboundary0 (g : Cochain 6) :
    encodeCyl1 (coboundary cylinderComplex 0 g) = cylCutMask (encodeCyl0 g) := by
  have hbit : ∀ e : Fin 12,
      (encodeCyl1 (coboundary cylinderComplex 0 g)).testBit e.val =
        (cylCutMask (encodeCyl0 g)).testBit e.val := by
    intro e
    have hmem : cylEdge e ∈ faces cylinderComplex 1 := by fin_cases e <;> decide
    rw [encodeCyl1_testBit, cylCutMask_testBit _ e, encodeCyl0_testBit, encodeCyl0_testBit]
    unfold coboundary
    simp only [hmem, ↓reduceIte]
    fin_cases e
    all_goals
      unfold cylEdge cylEdgeVerts
      rw [sum_pair_erase _ (by decide)]
      generalize g _ = x; generalize g _ = y
      fin_cases x <;> fin_cases y <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · exact hbit ⟨i, hi⟩
  · have hpow : 4096 ≤ 2 ^ i := by
      have : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 12 ≤ i)
      simpa using this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeCyl1_lt _) hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (cylCutMask_lt _) hpow)]

/-- Helper: `cochainNorm cylinderComplex 1 f = cylEdgeMaskWeight (encodeCyl1 f) / 18`. -/
private theorem cylinder_cochainNorm1_eq (f : Cochain 6) :
    cochainNorm cylinderComplex 1 f = (cylEdgeMaskWeight (encodeCyl1 f) : ℝ) / 18 := by
  have htot : totalRawWeight cylinderComplex 1 = 18 := by decide
  unfold cochainNorm faceProb
  have hdiv :
      (∑ σ ∈ faces cylinderComplex 1,
        if f σ ≠ 0 then (rawWeight cylinderComplex σ : ℝ) / (totalRawWeight cylinderComplex 1 : ℝ) else 0) =
      (∑ σ ∈ faces cylinderComplex 1,
        if f σ ≠ 0 then (rawWeight cylinderComplex σ : ℝ) else 0) / 18 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    rw [htot]
    split_ifs <;> norm_num
  rw [hdiv, cylinderComplex_faces1]
  congr 1
  have hfold : ∀ (l : List (Fin 12)) (acc : Nat),
      l.foldl (fun a e => if (encodeCyl1 f).testBit e.val then a + cylEdgeRawWeight e else a) acc =
        acc + (l.map (fun e => if f (cylEdge e) ≠ 0 then cylEdgeRawWeight e else 0)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
        intro acc
        rw [List.foldl_cons, List.map_cons, List.sum_cons, ih]
        rw [encodeCyl1_testBit]
        by_cases hf : f (cylEdge x) = 0
        · simp [hf]
        · simp [hf]; omega
  have hwt : cylEdgeMaskWeight (encodeCyl1 f) =
      ((List.finRange 12).map (fun e =>
        if f (cylEdge e) ≠ 0 then cylEdgeRawWeight e else 0)).sum := by
    unfold cylEdgeMaskWeight
    rw [hfold, zero_add]
  rw [Finset.sum_image (fun a _ b _ h => cylEdge_injective h), hwt]
  have hfin_sum : (∑ e : Fin 12, (if f (cylEdge e) ≠ 0 then cylEdgeRawWeight e else 0)) =
      ((List.finRange 12).map (fun e =>
        if f (cylEdge e) ≠ 0 then cylEdgeRawWeight e else 0)).sum := by
    have hl : (List.finRange 12).toFinset = (Finset.univ : Finset (Fin 12)) := by
      ext i; simp
    rw [← hl, List.sum_toFinset _ (List.nodup_finRange 12)]
  rw [← hfin_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [cylinderComplex_rawWeight1 e]
  split_ifs <;> simp

/-- Helper: `cochainNorm cylinderComplex 2 (δ^1 f) = cylCoboundary1Count (encodeCyl1 f) / 6`. -/
private theorem cylinder_cochainNorm2_coboundary1_eq (f : Cochain 6) :
    cochainNorm cylinderComplex 2 (coboundary cylinderComplex 1 f) =
      (cylCoboundary1Count (encodeCyl1 f) : ℝ) / 6 := by
  have htri_val : ∀ (a b c : ZMod 2),
      decide (a + b + c ≠ 0) = xor (xor (decide (a ≠ 0)) (decide (b ≠ 0))) (decide (c ≠ 0)) := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have hmatch : ∀ t : Fin 6,
      decide (coboundary cylinderComplex 1 f (cylTri t) ≠ 0) =
        let (e1, e2, e3) := cylTriEdges t
        xor (xor ((encodeCyl1 f).testBit e1.val) ((encodeCyl1 f).testBit e2.val))
          ((encodeCyl1 f).testBit e3.val) := by
    intro t
    have hmem : cylTri t ∈ faces cylinderComplex 2 := by fin_cases t <;> decide
    unfold coboundary
    simp only [hmem, ↓reduceIte]
    fin_cases t
    · simp only [cylTri, cylTriEdges, encodeCyl1_testBit]
      unfold cylEdge
      exact (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide))).trans
        (htri_val _ _ _)
    · simp only [cylTri, cylTriEdges, encodeCyl1_testBit]
      unfold cylEdge
      exact (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 1) (b := 3) (c := 4) (by decide) (by decide) (by decide))).trans
        (htri_val _ _ _)
    · simp only [cylTri, cylTriEdges, encodeCyl1_testBit]
      unfold cylEdge
      exact (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 1) (b := 2) (c := 4) (by decide) (by decide) (by decide))).trans
        (htri_val _ _ _)
    · simp only [cylTri, cylTriEdges, encodeCyl1_testBit]
      unfold cylEdge
      exact (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 2) (b := 4) (c := 5) (by decide) (by decide) (by decide))).trans
        (htri_val _ _ _)
    · simp only [cylTri, cylTriEdges, encodeCyl1_testBit]
      unfold cylEdge
      exact (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 0) (b := 2) (c := 5) (by decide) (by decide) (by decide))).trans
        (htri_val _ _ _)
    · simp only [cylTri, cylTriEdges, encodeCyl1_testBit]
      unfold cylEdge
      exact (congrArg (fun x => decide (x ≠ 0))
        (sum_triple_erase f (a := 0) (b := 3) (c := 5) (by decide) (by decide) (by decide))).trans
        (htri_val _ _ _)
  unfold cochainNorm
  have hfaces2 : faces cylinderComplex 2 = Finset.univ.image cylTri := by decide
  have hinj : Function.Injective cylTri := by decide
  rw [hfaces2, Finset.sum_image (fun a _ b _ h => hinj h)]
  have hfp : ∀ t : Fin 6, faceProb cylinderComplex 2 (cylTri t) = 1 / 6 := by
    intro t
    have hmem : cylTri t ∈ cylinderComplex.topFaces := by fin_cases t <;> decide
    rw [faceProb_topFace cylinderComplex hmem]
    have hcard : cylinderComplex.topFaces.card = 6 := by decide
    rw [hcard]
    norm_num
  have hsum :
      ∑ t : Fin 6, (if coboundary cylinderComplex 1 f (cylTri t) ≠ 0 then
          faceProb cylinderComplex 2 (cylTri t) else 0) =
      (∑ t : Fin 6, if decide (coboundary cylinderComplex 1 f (cylTri t) ≠ 0) = true then
        (1 : ℝ) else 0) / 6 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    rw [hfp t]
    by_cases h : coboundary cylinderComplex 1 f (cylTri t) ≠ 0 <;> simp [h]
  rw [hsum, sum_fin_ite_eq_countP_real]
  unfold cylCoboundary1Count
  rw [show (fun t : Fin 6 => decide (coboundary cylinderComplex 1 f (cylTri t) ≠ 0)) =
      (fun t : Fin 6 =>
        let (e1, e2, e3) := cylTriEdges t
        xor (xor ((encodeCyl1 f).testBit e1.val) ((encodeCyl1 f).testBit e2.val))
          ((encodeCyl1 f).testBit e3.val)) from funext hmatch]

/-- **Triangulated Cylinder `S^1 × I` Positive `0`-Coboundary Expansion (`h^0 ≥ 8 / 9`):**
`cylinderComplex` is a connected `0`-coboundary expander with `h^0(S^1 × I; 𝔽₂) ≥ 8 / 9`. -/
theorem cylinderComplex_h0_expansion :
    HasCoboundaryExpansion cylinderComplex 0 (8 / 9) := by
  intro f
  have hdec_b := (allBitmasks_iff 0 6 _).mp cylinder_finite_certificates_decide.1 (encodeCyl0 f)
    (Nat.zero_le _) (by simpa using encodeCyl0_lt f)
  have hdec : 8 * min (3 * bitWeight 6 (encodeCyl0 f)) (18 - 3 * bitWeight 6 (encodeCyl0 f)) ≤
      9 * cylEdgeMaskWeight (cylCutMask (encodeCyl0 f)) := of_decide_eq_true hdec_b
  have hnorm_df : cochainNorm cylinderComplex 1 (coboundary cylinderComplex 0 f) =
      (cylEdgeMaskWeight (cylCutMask (encodeCyl0 f)) : ℝ) / 18 := by
    rw [cylinder_cochainNorm1_eq, encodeCyl1_coboundary0]
  rw [hnorm_df]
  have htot : totalRawWeight cylinderComplex 0 = 18 := by decide
  have hwt_f : cochainNorm cylinderComplex 0 f = ((3 * bitWeight 6 (encodeCyl0 f) : Nat) : ℝ) / 18 := by
    unfold cochainNorm faceProb
    have hdiv :
        (∑ σ ∈ faces cylinderComplex 0,
          if f σ ≠ 0 then (rawWeight cylinderComplex σ : ℝ) / (totalRawWeight cylinderComplex 0 : ℝ) else 0) =
        (∑ σ ∈ faces cylinderComplex 0,
          if f σ ≠ 0 then (rawWeight cylinderComplex σ : ℝ) else 0) / 18 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro σ _
      rw [htot]
      split_ifs <;> norm_num
    rw [hdiv, cylinderComplex_faces0,
      Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    congr 1
    have hsum3 : (∑ v : Fin 6, if f {v} ≠ 0 then (rawWeight cylinderComplex {v} : ℝ) else 0) =
        3 * ∑ v : Fin 6, if (encodeCyl0 f).testBit v.val = true then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [cylinderComplex_rawWeight0 v, encodeCyl0_testBit]
      by_cases hf : f {v} ≠ 0 <;> simp [hf]
    rw [hsum3, sum_fin_ite_eq_countP_real]
    unfold bitWeight
    push_cast
    rfl
  have hwt_f1 : cochainNorm cylinderComplex 0 (f + augCoboundary cylinderComplex 1) =
      ((18 - 3 * bitWeight 6 (encodeCyl0 f) : Nat) : ℝ) / 18 := by
    have hle6 : bitWeight 6 (encodeCyl0 f) ≤ 6 := by
      unfold bitWeight
      exact le_trans List.countP_le_length (by decide)
    unfold cochainNorm faceProb
    have hdiv :
        (∑ σ ∈ faces cylinderComplex 0,
          if (f + augCoboundary cylinderComplex 1) σ ≠ 0 then
            (rawWeight cylinderComplex σ : ℝ) / (totalRawWeight cylinderComplex 0 : ℝ) else 0) =
        (∑ σ ∈ faces cylinderComplex 0,
          if (f + augCoboundary cylinderComplex 1) σ ≠ 0 then
            (rawWeight cylinderComplex σ : ℝ) else 0) / 18 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro σ _
      rw [htot]
      split_ifs <;> norm_num
    rw [hdiv, cylinderComplex_faces0,
      Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
    congr 1
    have hpt : ∀ a : ZMod 2,
        (if a + 1 ≠ 0 then (3 : ℝ) else 0) = 3 * (1 - if decide (a ≠ 0) = true then (1 : ℝ) else 0) := by
      intro a
      by_cases ha : a = 0
      · subst ha
        have h01 : (0 : ZMod 2) + 1 ≠ 0 := by decide
        simp only [h01, ne_eq, not_false_eq_true, ↓reduceIte, not_true_eq_false, decide_false,
          Bool.false_eq_true]
        norm_num
      · have ha1 : a = 1 := by
          fin_cases a
          · exact False.elim (ha rfl)
          · rfl
        subst ha1
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [h11, ne_eq, not_true_eq_false, ↓reduceIte, h10, not_false_eq_true, decide_true]
        norm_num
    have hsum3 : (∑ v : Fin 6, if (f + augCoboundary cylinderComplex 1) {v} ≠ 0 then
          (rawWeight cylinderComplex {v} : ℝ) else 0) =
        3 * (6 - ∑ v : Fin 6, if (encodeCyl0 f).testBit v.val = true then (1 : ℝ) else 0) := by
      have h6 : (6 : ℝ) = ∑ _v : Fin 6, (1 : ℝ) := by simp
      rw [h6, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [cylinderComplex_rawWeight0 v, encodeCyl0_testBit]
      have hv0 : ({v} : Finset (Fin 6)) ∈ faces cylinderComplex 0 := by fin_cases v <;> decide
      simp only [Pi.add_apply, augCoboundary, hv0, ↓reduceIte]
      exact hpt (f {v})
    rw [hsum3, sum_fin_ite_eq_countP_real]
    have hsub_le : 3 * bitWeight 6 (encodeCyl0 f) ≤ 18 := by omega
    rw [Nat.cast_sub hsub_le]
    unfold bitWeight
    push_cast
    ring
  have hdist_le_min : coboundaryDist cylinderComplex 0 f ≤
      ((min (3 * bitWeight 6 (encodeCyl0 f)) (18 - 3 * bitWeight 6 (encodeCyl0 f)) : Nat) : ℝ) / 18 := by
    have h0 := coboundaryDist_le cylinderComplex 0 f 0 (isCoboundary_zero cylinderComplex 0)
    rw [add_zero, hwt_f] at h0
    have h1 := coboundaryDist_le cylinderComplex 0 f (augCoboundary cylinderComplex 1)
      ⟨1, fun _ _ => rfl⟩
    rw [hwt_f1] at h1
    rcases le_total (3 * bitWeight 6 (encodeCyl0 f)) (18 - 3 * bitWeight 6 (encodeCyl0 f)) with hle | hle
    · rw [Nat.min_eq_left hle]; exact h0
    · rw [Nat.min_eq_right hle]; exact h1
  have hdec_real : (8 : ℝ) * ((min (3 * bitWeight 6 (encodeCyl0 f))
        (18 - 3 * bitWeight 6 (encodeCyl0 f)) : Nat) : ℝ) ≤
      9 * (cylEdgeMaskWeight (cylCutMask (encodeCyl0 f)) : ℝ) := by exact_mod_cast hdec
  linarith

/-- **Non-Vanishing `H^1(S^1 × I; 𝔽₂) ≠ 0`:** the transverse 3-edge `1`-cochain `cylinderCocycle`
is a genuine `1`-cocycle (`δ^1 z_cyl = 0`) that is NOT a `1`-coboundary (`z_cyl ∉ B^1`). -/
theorem cylinderComplex_nonvanishing_H1 :
    IsCocycle cylinderComplex 1 cylinderCocycle ∧
    ¬ IsCoboundary cylinderComplex 1 cylinderCocycle := by
  have henc : encodeCyl1 cylinderCocycle = 2306 := by decide
  constructor
  · have hnorm0 : cochainNorm cylinderComplex 2 (coboundary cylinderComplex 1 cylinderCocycle) = 0 := by
      rw [cylinder_cochainNorm2_coboundary1_eq, henc, cylinder_finite_certificates_decide.2.1]
      norm_num
    have hvan := (cochainNorm_eq_zero_iff cylinderComplex (by decide) _).mp hnorm0
    funext τ
    by_cases hτ : τ ∈ faces cylinderComplex 2
    · exact hvan τ hτ
    · unfold coboundary
      simp [hτ]
  · rintro ⟨g, hg⟩
    have heq : encodeCyl1 cylinderCocycle = encodeCyl1 (coboundary cylinderComplex 0 g) := by
      unfold encodeCyl1
      have hcongr : ∀ (l : List (Fin 12)) (acc : Nat),
          l.foldl (fun a e =>
            if decide (cylinderCocycle (cylEdge e) ≠ 0) then a ||| (1 <<< e.val) else a) acc =
          l.foldl (fun a e =>
            if decide (coboundary cylinderComplex 0 g (cylEdge e) ≠ 0) then
              a ||| (1 <<< e.val) else a) acc := by
        intro l
        induction l with
        | nil => intro acc; rfl
        | cons e es ih =>
            intro acc
            have hmem : cylEdge e ∈ faces cylinderComplex 1 := by fin_cases e <;> decide
            simp only [List.foldl_cons, hg (cylEdge e) hmem]
            exact ih _
      exact hcongr (List.finRange 12) 0
    rw [henc, encodeCyl1_coboundary0] at heq
    have hneq := (allBitmasks_iff 0 6 _).mp cylinder_finite_certificates_decide.2.2.1 (encodeCyl0 g)
      (Nat.zero_le _) (by simpa using encodeCyl0_lt g)
    rw [bne_iff_ne] at hneq
    exact hneq heq.symm

/-- **Mandatory `S^1 × I` Full-Skeleton Guard (`cylinderComplex_h1_eq_zero`):**
even though `h^0(S^1 × I; 𝔽₂) ≥ 8 / 9 > 0`, non-vanishing `H^1(S^1 × I; 𝔽₂) ≠ 0` forces
`h^1(S^1 × I; 𝔽₂) = 0` (no positive `1`-coboundary expansion constant exists). -/
theorem cylinderComplex_h1_eq_zero :
    HasCoboundaryExpansion cylinderComplex 0 (8 / 9) ∧
    ∀ β : ℝ, 0 < β → ¬ HasCoboundaryExpansion cylinderComplex 1 β := by
  refine ⟨cylinderComplex_h0_expansion, fun β hβ hexp => ?_⟩
  exact cylinderComplex_nonvanishing_H1.2
    (vanishing_cohomology_of_coboundaryExpansion cylinderComplex (by decide) hβ hexp
      cylinderComplex_nonvanishing_H1.1)

/-- **Strict Coboundary-vs-Cosystolic Separation on `S^1 × I`:**
`cylinderComplex` has `h^1 = 0` yet is a `(3, 2 / 9)`-cosystolic expander in dimension `1`,
separating cosystolic expansion from strict coboundary expansion. -/
theorem cylinderComplex_cosystolic_separation :
    HasCosystolicExpansion cylinderComplex 1 3 (2 / 9) ∧
    ∀ β : ℝ, 0 < β → ¬ HasCoboundaryExpansion cylinderComplex 1 β := by
  refine ⟨⟨?_, ?_⟩, cylinderComplex_h1_eq_zero.2⟩
  · intro f
    let s := cylSyndromeMask (encodeCyl1 f)
    let r := cylSyndromeRep s
    have hs_lt : s < 64 := cylSyndromeMask_lt (encodeCyl1 f)
    have hrep := (allBitmasks_iff 0 6 _).mp cylinder_finite_certificates_decide.2.2.2.2 s
      (Nat.zero_le _) (by simpa using hs_lt)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrep
    rcases hrep with ⟨⟨hr_lt, hr_synd⟩, hr_wt⟩
    let rc : Cochain 6 := decodeCyl1 r
    let zc : Cochain 6 := f + rc
    have henc_rc : encodeCyl1 rc = r := encodeCyl1_decodeCyl1 hr_lt
    have henc_zc : encodeCyl1 zc = encodeCyl1 f ^^^ r := by
      dsimp only [zc]
      rw [encodeCyl1_add, henc_rc]
    have hzc_synd : cylSyndromeMask (encodeCyl1 zc) = 0 := by
      rw [henc_zc, cylSyndromeMask_xor, hr_synd, Nat.xor_self]
    have hzc_cnt : cylCoboundary1Count (encodeCyl1 zc) = 0 := by
      rw [← bitWeight_cylSyndromeMask, hzc_synd]
      decide
    have hzc_isCoc : IsCocycle cylinderComplex 1 zc := by
      have hnorm0 : cochainNorm cylinderComplex 2 (coboundary cylinderComplex 1 zc) = 0 := by
        rw [cylinder_cochainNorm2_coboundary1_eq, hzc_cnt]
        norm_num
      have hvan := (cochainNorm_eq_zero_iff cylinderComplex (by decide) _).mp hnorm0
      funext τ
      by_cases hτ : τ ∈ faces cylinderComplex 2
      · exact hvan τ hτ
      · unfold coboundary; simp [hτ]
    have hfz_eq : encodeCyl1 (f + zc) = r := by
      rw [encodeCyl1_add, henc_zc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hdist_le : cocycleDist cylinderComplex 1 f ≤ cochainNorm cylinderComplex 1 (f + zc) :=
      cocycleDist_le cylinderComplex 1 f zc hzc_isCoc
    rw [cylinder_cochainNorm1_eq, hfz_eq] at hdist_le
    rw [cylinder_cochainNorm2_coboundary1_eq, ← bitWeight_cylSyndromeMask]
    have hwt_real : (cylEdgeMaskWeight r : ℝ) ≤ (bitWeight 6 s : ℝ) := by exact_mod_cast hr_wt
    linarith
  · intro z hz hnb
    have hcount0 : cylCoboundary1Count (encodeCyl1 z) = 0 := by
      have hnorm0 : cochainNorm cylinderComplex 2 (coboundary cylinderComplex 1 z) = 0 := by
        rw [hz, cochainNorm_zero]
      rw [cylinder_cochainNorm2_coboundary1_eq] at hnorm0
      have hR : (cylCoboundary1Count (encodeCyl1 z) : ℝ) = 0 := by linarith
      exact_mod_cast hR
    rcases cyl_cocycle_classification (encodeCyl1_lt z) hcount0 with hcut | hshift
    · exfalso
      let v := cylTreePotential (encodeCyl1 z)
      have hv_lt : v < 64 := cylTreePotential_lt (encodeCyl1 z)
      let g : Cochain 6 := fun σ =>
        if h : σ.card = 1 then
          if v.testBit (σ.min' (Finset.card_pos.mp (by omega))).val then 1 else 0
        else 0
      have henc_g : encodeCyl0 g = v := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < 6
        · rw [encodeCyl0_testBit g ⟨i, hi⟩]
          dsimp only [g]
          simp only [Finset.card_singleton, ↓reduceDIte, Finset.min'_singleton]
          cases v.testBit i <;> decide
        · have hpow : 64 ≤ 2 ^ i := by
            have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 6 ≤ i)
            simpa using this
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encodeCyl0_lt g) hpow),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hv_lt hpow)]
      have heq_mask : encodeCyl1 z = encodeCyl1 (coboundary cylinderComplex 0 g) := by
        rw [encodeCyl1_coboundary0, henc_g, ← hcut]
      apply hnb
      refine ⟨g, fun σ hσ => ?_⟩
      rw [cylinderComplex_faces1] at hσ
      rcases Finset.mem_image.mp hσ with ⟨e, _, rfl⟩
      have htb := congrArg (fun m => m.testBit e.val) heq_mask
      rw [encodeCyl1_testBit, encodeCyl1_testBit] at htb
      have hzeq : ∀ x y : ZMod 2, decide (x ≠ 0) = decide (y ≠ 0) → x = y := by
        intro x y h; fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)
      exact hzeq _ _ htb
    · rw [cylinder_cochainNorm1_eq, hshift]
      have hv_lt : cylTreePotential (encodeCyl1 z) < 64 := cylTreePotential_lt (encodeCyl1 z)
      have hge4 := of_decide_eq_true ((allBitmasks_iff 0 6 _).mp
        cylinder_finite_certificates_decide.2.2.2.1 (cylTreePotential (encodeCyl1 z))
        (Nat.zero_le _) (by simpa using hv_lt))
      have hge4_real : (4 : ℝ) ≤ (cylEdgeMaskWeight (cylCutMask (cylTreePotential (encodeCyl1 z)) ^^^ 1034) : ℝ) := by
        exact_mod_cast hge4
      linarith

end PNP.SimplicialCoboundaryExpansionCore
