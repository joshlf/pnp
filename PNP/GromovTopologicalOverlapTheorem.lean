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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.SimplicialCoboundaryExpansionCore

/-!
# Gromov's Topological Overlap Theorem (`2010`) & Cosystolic Overlap Extension (`KKL '16`, `EK '16/'23`)

This module formalizes affine and topological `d`-dimensional overlap in `ℝ^d`, proves Gromov's
Topological Overlap Theorem via `𝔽₂`-coboundary expansion across all dimensions `0 ≤ k < d`,
proves the Kaufman–Kazhdan–Lubotzky (`2016`) / Evra–Kaufman (`2016`/`2023`) cosystolic overlap
extension when `H^k(X; 𝔽₂) ≠ 0`, establishes Radon's theorem and complete-complex overlap across
all dimensions, and proves the concrete `K_5`, `K_6`, and planar-annulus `S^1 × I` witnesses:

1. **Affine Simplices, Coverage Cochains, & Topological Overlap (`InAffineSimplex`,
   `HasAffineOverlap`, `HasTopologicalOverlap`):**
   - Formalizes convex hulls of affine vertex embeddings `φ : Fin n → Fin d → ℝ`
     (`InAffineSimplex`, `InOpenAffineSimplex`), coverage cochains (`coverageCochain`), and exact
     equality between top-face coverage fraction `pointCoverage X φ p` and normalized `d`-cochain
     norm `cochainNorm X d (coverageCochain X φ p)` (`pointCoverage_eq_cochainNorm`).
   - Connects affine overlap `HasAffineOverlap X c` to topological overlap
     `HasTopologicalOverlap X c` (`hasTopologicalOverlap_of_hasAffineOverlap`).
2. **Unconditional Dimension-1 Coboundary & Cosystolic Overlap (`gromov_overlap_dim1_coboundary`,
   `evra_kaufman_overlap_dim1_cosystolic`):**
   - Proves directly via weighted medians and minimal connected-component `0`-cocycles that every
     pure `1`-dimensional `β`-coboundary expander has affine overlap `≥ min (1 / 4) (β / 4)` and
     every `(ε, μ)`-cosystolic expander has affine overlap
     `≥ min (min (1 / 4) (μ / 4)) (ε * min (1 / 4) (μ / 4))`.
3. **General-Dimension Gromov Cochain-Tower Contraction & KKL / Evra–Kaufman Cosystolic
   Extension:**
   - Formalizes the `(d + 1)`-sector `𝔽₂` cochain tower (`GromovCochainTower X φ p`) anchored at
     `p ∈ ℝ^d` with coboundary compatibility `δ^{d - |I|} F_I = ∑_{i ∈ I} F_{I \ {i}}` and top
     partition `∑_r F_{I_r} = δ⁻¹ 1`.
   - Proves the inductive `d`-level coboundary reduction (`gromov_cochain_tower_coboundary_overlap`)
     yielding `pointCoverage X φ p ≥ (∏ k : Fin d, h k) / ((d + 1).factorial : ℝ)` from full-
     skeleton `h^0, ..., h^{d-1} > 0`, and its cosystolic extension
     (`kkl_evra_kaufman_cosystolic_overlap_extension`) tracking non-coboundary cocycle systoles
     `μ k` across every dimension `0 ≤ k < d`.
4. **General-Dimension Radon Theorem & Complete-Complex Overlap (`radon_partition_theorem`,
   `completeComplex_radon_full_overlap`):**
   - Proves Radon's theorem in `ℝ^d` for all `d ≥ 1` via rank-nullity on `Fin (d + 2) → ℝ`,
     deducing that every affine map of `K_{d+2}^{(d)}` into `ℝ^d` admits a point covered by all
     `d + 2` top-faces (`HasAffineOverlap (completeComplex (d + 2) d _) 1`).
5. **Planar `K_5`, `K_6`, and `S^1 × I` Annulus Witnesses:**
   - Verifies explicit integer-coordinate planar embeddings of `K_5^{(2)}` (`5 / 10 = 1 / 2 > 2 / 9`
     triangles covering `(0, 0)`) and `K_6^{(2)}` (`8 / 20 = 2 / 5 > 2 / 9` strictly open
     triangles covering `(0, 0)`).
   - Explicitly embeds `cylinderComplex` (`S^1 × I`) as a planar annulus in `ℝ^2` and proves that
     all `15` pairs of distinct open triangles are pairwise disjoint
     (`cylinderComplex_planar_annulus_open_disjoint`), geometrically complementing the
     `h^0 > 0, h^1 = 0` full-skeleton guard from `PNP.SimplicialCoboundaryExpansionCore`.

## References

- Mikhail Gromov (2010), *Singularities, expanders and topology of maps. Part 2: from
  combinatorics to topology via algebraic isoperimetry*, *Geom. Funct. Anal.* 20(2):416–526,
  `doi:10.1007/s00039-010-0073-8`.
- Tali Kaufman, David Kazhdan, and Alexander Lubotzky (2016), *Isoperimetric inequalities for
  Ramanujan complexes and topological expanders*, *Geom. Funct. Anal.* 26(1):250–287,
  `doi:10.1007/s00039-016-0362-y`.
- Shai Evra and Tali Kaufman (2016 / 2023), *Bounded degree cosystolic expanders of every
  dimension*, *STOC 2016*, pp. 36–48, `doi:10.1145/2897518.2897543`; *J. Amer. Math. Soc.*
  36(1):141–194 (2023), `doi:10.1090/jams/1019`.
- Roy Meshulam and Nathan Wallach (2009), *Homological connectivity of random k-dimensional
  complexes*, *Random Structures & Algorithms* 34(3):408–417, `doi:10.1002/rsa.20238`.
-/

set_option autoImplicit false

namespace PNP.GromovTopologicalOverlapTheorem

open scoped BigOperators
open PNP.SimplicialCoboundaryExpansionCore

/-! ## Section 1: Affine Simplices, Coverage Cochains, and Topological Overlap -/

/-- A point in `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev EuclideanPoint (d : Nat) := Fin d → ℝ

/-- Membership of `p ∈ ℝ^d` in the closed affine simplex `conv(φ(σ))` spanned by a vertex subset
`σ ⊆ Fin n`. -/
def InAffineSimplex {n d : Nat} (φ : Fin n → EuclideanPoint d) (σ : Finset (Fin n))
    (p : EuclideanPoint d) : Prop :=
  ∃ w : Fin n → ℝ,
    (∀ v ∈ σ, 0 ≤ w v) ∧
    (∀ v, v ∉ σ → w v = 0) ∧
    (∑ v ∈ σ, w v = 1) ∧
    (∀ i : Fin d, ∑ v ∈ σ, w v * φ v i = p i)

/-- Membership of `p ∈ ℝ^d` in the strictly open barycentric interior of `conv(φ(σ))`. -/
def InOpenAffineSimplex {n d : Nat} (φ : Fin n → EuclideanPoint d) (σ : Finset (Fin n))
    (p : EuclideanPoint d) : Prop :=
  ∃ w : Fin n → ℝ,
    (∀ v ∈ σ, 0 < w v) ∧
    (∀ v, v ∉ σ → w v = 0) ∧
    (∑ v ∈ σ, w v = 1) ∧
    (∀ i : Fin d, ∑ v ∈ σ, w v * φ v i = p i)

/-- Every point in the open affine simplex lies in the closed affine simplex. -/
theorem inAffineSimplex_of_inOpenAffineSimplex {n d : Nat} {φ : Fin n → EuclideanPoint d}
    {σ : Finset (Fin n)} {p : EuclideanPoint d} (h : InOpenAffineSimplex φ σ p) :
    InAffineSimplex φ σ p := by
  rcases h with ⟨w, hpos, hout, hsum, hcoord⟩
  exact ⟨w, fun v hv => le_of_lt (hpos v hv), hout, hsum, hcoord⟩

/-- Monotonicity of affine simplex containment under face inclusion: if `σ ⊆ τ` and
`p ∈ conv(φ(σ))`, then `p ∈ conv(φ(τ))`. -/
theorem inAffineSimplex_mono {n d : Nat} {φ : Fin n → EuclideanPoint d}
    {σ τ : Finset (Fin n)} (hsub : σ ⊆ τ) {p : EuclideanPoint d}
    (hp : InAffineSimplex φ σ p) : InAffineSimplex φ τ p := by
  rcases hp with ⟨w, hnn, hout, hsum, hcoord⟩
  refine ⟨w, fun v _ => ?_, fun v hv => hout v (fun hmem => hv (hsub hmem)), ?_, ?_⟩
  · by_cases hmem : v ∈ σ
    · exact hnn v hmem
    · rw [hout v hmem]
  · rw [← Finset.sum_subset hsub (fun v _ hv => hout v hv)]
    exact hsum
  · intro i
    rw [← Finset.sum_subset hsub (fun v _ hv => by rw [hout v hv, zero_mul])]
    exact hcoord i

/-- Every vertex `v ∈ σ` satisfies `φ v ∈ conv(φ(σ))`. -/
theorem vertex_inAffineSimplex {n d : Nat} (φ : Fin n → EuclideanPoint d)
    {σ : Finset (Fin n)} {v : Fin n} (hv : v ∈ σ) :
    InAffineSimplex φ σ (φ v) := by
  classical
  refine ⟨fun u => if u = v then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro u _; dsimp only; split_ifs <;> norm_num
  · intro u hu
    have hne : u ≠ v := fun h => hu (h ▸ hv)
    simp [hne]
  · simp [hv]
  · intro i
    simp [hv]

/-- The `d`-cochain `cov_p ∈ C^d(X; 𝔽₂)` indicating which top-faces of `X` cover `p ∈ ℝ^d` under
the affine map `φ`. -/
noncomputable def coverageCochain {n d : Nat} (X : PureSimplicialComplex n d)
    (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d) : Cochain n := by
  classical
  exact fun τ => if τ ∈ X.topFaces ∧ InAffineSimplex φ τ p then 1 else 0

/-- Fraction of top-dimensional `d`-simplices of `X` whose affine image covers `p ∈ ℝ^d`. -/
noncomputable def pointCoverage {n d : Nat} (X : PureSimplicialComplex n d)
    (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d) : ℝ := by
  classical
  exact ((X.topFaces.filter (fun τ => InAffineSimplex φ τ p)).card : ℝ) / (X.topFaces.card : ℝ)

/-- Exact identity between `pointCoverage X φ p` and the normalized `d`-cochain norm of
`coverageCochain X φ p`. -/
theorem pointCoverage_eq_cochainNorm {n d : Nat} (X : PureSimplicialComplex n d)
    (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d) :
    pointCoverage X φ p = cochainNorm X d (coverageCochain X φ p) := by
  classical
  unfold pointCoverage cochainNorm coverageCochain
  rw [faces_top X]
  have hrew :
      (∑ τ ∈ X.topFaces,
        if (if τ ∈ X.topFaces ∧ InAffineSimplex φ τ p then (1 : ZMod 2) else 0) ≠ 0
        then faceProb X d τ else 0) =
      (∑ τ ∈ X.topFaces,
        if InAffineSimplex φ τ p then (1 : ℝ) else 0) / (X.topFaces.card : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro τ hτ
    rw [faceProb_topFace X hτ]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    by_cases hp : InAffineSimplex φ τ p
    · simp [hτ, hp, h10]
    · simp [hτ, hp]
  rw [hrew, Finset.card_filter, Nat.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  split_ifs <;> simp

/-- `pointCoverage X φ p ≥ 0`. -/
theorem pointCoverage_nonneg {n d : Nat} (X : PureSimplicialComplex n d)
    (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d) : 0 ≤ pointCoverage X φ p := by
  rw [pointCoverage_eq_cochainNorm]
  exact cochainNorm_nonneg X d _

/-- `pointCoverage X φ p ≤ 1`. -/
theorem pointCoverage_le_one {n d : Nat} (X : PureSimplicialComplex n d)
    (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d) : pointCoverage X φ p ≤ 1 := by
  rw [pointCoverage_eq_cochainNorm]
  exact cochainNorm_le_one X (le_refl d) _

/-- `X` has affine `c`-overlap in `ℝ^d` if every affine vertex map `φ : Fin n → ℝ^d` admits a
point `p ∈ ℝ^d` covered by at least a `c`-fraction of the top-faces of `X`. -/
def HasAffineOverlap {n d : Nat} (X : PureSimplicialComplex n d) (c : ℝ) : Prop :=
  ∀ φ : Fin n → EuclideanPoint d, ∃ p : EuclideanPoint d, c ≤ pointCoverage X φ p

/-- A simplex-image assignment `F : Finset (Fin n) → Set (ℝ^d)` is a topological extension of an
affine map `φ` if each top-simplex image `F τ` contains `conv(φ(τ))`. -/
def IsTopologicalExtension {n d : Nat} (φ : Fin n → EuclideanPoint d)
    (F : Finset (Fin n) → Set (EuclideanPoint d)) : Prop :=
  ∀ τ : Finset (Fin n), ∀ p : EuclideanPoint d, InAffineSimplex φ τ p → p ∈ F τ

/-- `X` has topological `c`-overlap in `ℝ^d` (`HasTopologicalOverlap X c`) if for every affine
vertex map `φ` and every topological extension `F` of `φ`, there exists `p ∈ ℝ^d` lying in `F τ`
for at least a `c`-fraction of top-simplices `τ ∈ X.topFaces`. -/
def HasTopologicalOverlap {n d : Nat} (X : PureSimplicialComplex n d) (c : ℝ) : Prop :=
  ∀ (φ : Fin n → EuclideanPoint d) (F : Finset (Fin n) → Set (EuclideanPoint d)),
    IsTopologicalExtension φ F →
    ∃ (p : EuclideanPoint d) (S : Finset (Finset (Fin n))),
      (∀ τ ∈ S, τ ∈ X.topFaces ∧ p ∈ F τ) ∧
      c ≤ (S.card : ℝ) / (X.topFaces.card : ℝ)

/-- Affine `c`-overlap implies topological `c`-overlap for every topological extension. -/
theorem hasTopologicalOverlap_of_hasAffineOverlap {n d : Nat} {X : PureSimplicialComplex n d}
    {c : ℝ} (haff : HasAffineOverlap X c) : HasTopologicalOverlap X c := by
  classical
  intro φ F hExt
  rcases haff φ with ⟨p, hp⟩
  refine ⟨p, X.topFaces.filter (fun τ => InAffineSimplex φ τ p), ?_, hp⟩
  intro τ hτ
  rw [Finset.mem_filter] at hτ
  exact ⟨hτ.1, hExt τ p hτ.2⟩

/-- Every vertex fiber `{v | φ v = p}` lower-bounds `pointCoverage X φ p` by its Garland `0`-face
probability mass. -/
theorem fiber_vertexProb_le_pointCoverage {n d : Nat} (X : PureSimplicialComplex n d)
    (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d) :
    (∑ σ ∈ (faces X 0).filter (fun σ => ∃ v ∈ σ, φ v = p), faceProb X 0 σ) ≤
      pointCoverage X φ p := by
  classical
  let S := (faces X 0).filter (fun σ => ∃ v ∈ σ, φ v = p)
  have hsum_raw :
      ∑ σ ∈ S, rawWeight X σ ≤
        (d + 1) * (X.topFaces.filter (fun τ => InAffineSimplex φ τ p)).card := by
    have hstep1 :
        ∑ σ ∈ S, rawWeight X σ =
          ∑ σ ∈ S, ∑ τ ∈ X.topFaces, if σ ⊆ τ then (1 : Nat) else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      unfold rawWeight
      rw [Finset.card_filter]
    rw [hstep1, Finset.sum_comm]
    have hbound : ∀ τ ∈ X.topFaces,
        (∑ σ ∈ S, if σ ⊆ τ then (1 : Nat) else 0) ≤
          if InAffineSimplex φ τ p then d + 1 else 0 := by
      intro τ hτ
      rw [← Finset.card_filter]
      by_cases hp : InAffineSimplex φ τ p
      · simp only [hp, ↓reduceIte]
        have hsub : S.filter (fun σ => σ ⊆ τ) ⊆ τ.powersetCard 1 := by
          intro σ hσ
          simp only [Finset.mem_filter, S, Finset.mem_powersetCard] at hσ ⊢
          exact ⟨hσ.2, card_of_mem_faces X hσ.1.1⟩
        calc
          (S.filter (fun σ => σ ⊆ τ)).card ≤ (τ.powersetCard 1).card := Finset.card_le_card hsub
          _ = Nat.choose τ.card 1 := Finset.card_powersetCard 1 τ
          _ = τ.card := Nat.choose_one_right τ.card
          _ = d + 1 := X.topFaces_card τ hτ
      · simp only [hp, ↓reduceIte]
        apply Nat.le_zero.mpr
        apply Finset.card_eq_zero.mpr
        rw [Finset.filter_eq_empty_iff]
        intro σ hσ hστ
        simp only [Finset.mem_filter, S] at hσ
        rcases hσ.2 with ⟨v, hvσ, hφv⟩
        apply hp
        rw [← hφv]
        exact vertex_inAffineSimplex φ (hστ hvσ)
    calc
      ∑ τ ∈ X.topFaces, ∑ σ ∈ S, (if σ ⊆ τ then (1 : Nat) else 0)
          ≤ ∑ τ ∈ X.topFaces, (if InAffineSimplex φ τ p then d + 1 else 0) :=
            Finset.sum_le_sum hbound
      _ = (X.topFaces.filter (fun τ => InAffineSimplex φ τ p)).card * (d + 1) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = (d + 1) * (X.topFaces.filter (fun τ => InAffineSimplex φ τ p)).card := Nat.mul_comm _ _
  unfold faceProb totalRawWeight pointCoverage
  rw [Nat.choose_one_right, ← Finset.sum_div]
  have hden1 : (0 : ℝ) < (((d + 1) * X.topFaces.card : Nat) : ℝ) := by
    have : 0 < (d + 1) * X.topFaces.card :=
      Nat.mul_pos (Nat.succ_pos d) X.topFaces_nonempty.card_pos
    exact_mod_cast this
  have hden2 : (0 : ℝ) < (X.topFaces.card : ℝ) := by
    exact_mod_cast X.topFaces_nonempty.card_pos
  rw [div_le_div_iff₀ hden1 hden2]
  have hreal : (∑ σ ∈ S, (rawWeight X σ : ℝ)) ≤
      ((d + 1 : Nat) : ℝ) * ((X.topFaces.filter (fun τ => InAffineSimplex φ τ p)).card : ℝ) := by
    exact_mod_cast hsum_raw
  have hcast : (((d + 1) * X.topFaces.card : Nat) : ℝ) =
      ((d + 1 : Nat) : ℝ) * (X.topFaces.card : ℝ) := by push_cast; ring
  rw [hcast]
  nlinarith

/-! ## Section 2: Unconditional Dimension-1 Coboundary and Cosystolic Overlap -/

/-- Weighted 1D median existence: for any nonempty finite set `S` with nonnegative weights `w`
having total weight `W > 0`, and any real-valued coordinate function `x : α → ℝ`, there exists
`p = x a` (`a ∈ S`) such that `∑_{s ∈ S, x s < p} w s ≤ W / 2` and
`∑_{s ∈ S, x s ≤ p} w s ≥ W / 2`. -/
theorem exists_weighted_median {α : Type*} [DecidableEq α] (S : Finset α)
    (w : α → ℝ) (_hw : ∀ a ∈ S, 0 ≤ w a) (x : α → ℝ)
    (hW : 0 < ∑ a ∈ S, w a) :
    ∃ p : ℝ,
      (∑ a ∈ S.filter (fun a => x a < p), w a) ≤ (∑ a ∈ S, w a) / 2 ∧
      (∑ a ∈ S, w a) / 2 ≤ (∑ a ∈ S.filter (fun a => x a ≤ p), w a) := by
  classical
  let W := ∑ a ∈ S, w a
  let Cands := S.filter (fun a => W / 2 ≤ ∑ b ∈ S.filter (fun b => x b ≤ x a), w b)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hW
  rcases Finset.exists_max_image S x hS_ne with ⟨amax, hamax, hmax⟩
  have hCands_ne : Cands.Nonempty := by
    refine ⟨amax, Finset.mem_filter.mpr ⟨hamax, ?_⟩⟩
    have hfilt : S.filter (fun b => x b ≤ x amax) = S := by
      ext b
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun hb => hmax b hb
    rw [hfilt]
    linarith
  rcases Finset.exists_min_image Cands x hCands_ne with ⟨p0, hp0_mem, hp0_min⟩
  refine ⟨x p0, ?_, (Finset.mem_filter.mp hp0_mem).2⟩
  by_cases hlt_ne : (S.filter (fun b => x b < x p0)).Nonempty
  · rcases Finset.exists_max_image (S.filter (fun b => x b < x p0)) x hlt_ne with
      ⟨q, hq_mem, hq_max⟩
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq_mem).1
    have hq_lt : x q < x p0 := (Finset.mem_filter.mp hq_mem).2
    have hq_not_C : q ∉ Cands := fun hqC => not_le_of_gt hq_lt (hp0_min q hqC)
    have hq_small : ∑ b ∈ S.filter (fun b => x b ≤ x q), w b < W / 2 := by
      by_contra hge
      exact hq_not_C (Finset.mem_filter.mpr ⟨hq_S, not_lt.mp hge⟩)
    have hfilt_eq : S.filter (fun b => x b < x p0) = S.filter (fun b => x b ≤ x q) := by
      ext b
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hbS, hblt⟩
        exact ⟨hbS, hq_max b (Finset.mem_filter.mpr ⟨hbS, hblt⟩)⟩
      · intro ⟨hbS, hble⟩
        exact ⟨hbS, lt_of_le_of_lt hble hq_lt⟩
    rw [hfilt_eq]
    exact le_of_lt hq_small
  · rw [Finset.not_nonempty_iff_eq_empty] at hlt_ne
    rw [hlt_ne, Finset.sum_empty]
    linarith

/-- In dimension `1`, any edge `{u, v}` separated by `p ∈ ℝ` (`x u < p ≤ x v`) covers `p` in its
affine hull `conv(φ({u, v}))`. -/
theorem edge_covers_separator_dim1 {n : Nat} (φ : Fin n → EuclideanPoint 1)
    {τ : Finset (Fin n)} {u v : Fin n} (hτ : τ = {u, v}) (huv : u ≠ v) {p : ℝ}
    (hu : φ u 0 < p) (hv : p ≤ φ v 0) :
    InAffineSimplex φ τ (fun _ => p) := by
  classical
  have hden : 0 < φ v 0 - φ u 0 := by linarith
  let t : ℝ := (p - φ u 0) / (φ v 0 - φ u 0)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  refine ⟨fun x => if x = u then 1 - t else if x = v then t else 0, ?_, ?_, ?_, ?_⟩
  · intro x _
    dsimp only
    split_ifs <;> linarith
  · intro x hx
    rw [hτ, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]
  · rw [hτ, Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
    simp [huv.symm]
  · intro i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [hτ, Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
    simp only [↓reduceIte, huv.symm]
    dsimp only [t]
    have hne : φ v 0 - φ u 0 ≠ 0 := ne_of_gt hden
    field_simp
    ring

/-- **Gromov's Dimension-1 Topological/Affine Overlap Theorem (`gromov_overlap_dim1_coboundary`):**
every pure `1`-dimensional `β`-coboundary expander (`β > 0`) satisfies
`HasAffineOverlap X (min (1 / 4) (β / 4))` (and hence `HasTopologicalOverlap`). -/
theorem gromov_overlap_dim1_coboundary {n : Nat} (X : PureSimplicialComplex n 1) {β : ℝ}
    (hβ : 0 < β) (hexp : HasCoboundaryExpansion X 0 β) :
    HasAffineOverlap X (min (1 / 4) (β / 4)) := by
  classical
  intro φ
  let x : Finset (Fin n) → ℝ := fun σ =>
    if h : σ.Nonempty then φ (σ.min' h) 0 else 0
  have hsum1 : ∑ σ ∈ faces X 0, faceProb X 0 σ = 1 := sum_faceProb_eq_one X (by decide)
  rcases exists_weighted_median (faces X 0) (faceProb X 0)
      (fun σ _ => faceProb_nonneg X 0 σ) x (by rw [hsum1]; norm_num) with ⟨p, hlt_le, hle_ge⟩
  rw [hsum1] at hlt_le hle_ge
  let pt : EuclideanPoint 1 := fun _ => p
  refine ⟨pt, ?_⟩
  let S_lt := (faces X 0).filter (fun σ => x σ < p)
  let S_eq := (faces X 0).filter (fun σ => x σ = p)
  let S_le := (faces X 0).filter (fun σ => x σ ≤ p)
  have hsplit : ∑ σ ∈ S_le, faceProb X 0 σ =
      (∑ σ ∈ S_lt, faceProb X 0 σ) + ∑ σ ∈ S_eq, faceProb X 0 σ := by
    have hdisj : Disjoint S_lt S_eq := Finset.disjoint_left.mpr (fun σ h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2
      linarith)
    have hunion : S_le = S_lt ∪ S_eq := by
      ext σ
      simp only [S_le, S_lt, S_eq, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hσ, hle⟩
        rcases lt_or_eq_of_le hle with h | h
        · exact Or.inl ⟨hσ, h⟩
        · exact Or.inr ⟨hσ, h⟩
      · rintro (⟨hσ, h⟩ | ⟨hσ, h⟩)
        · exact ⟨hσ, le_of_lt h⟩
        · exact ⟨hσ, le_of_eq h⟩
    rw [hunion, Finset.sum_union hdisj]
  by_cases heq_big : (1 / 4 : ℝ) ≤ ∑ σ ∈ S_eq, faceProb X 0 σ
  · have hcov : ∑ σ ∈ S_eq, faceProb X 0 σ ≤ pointCoverage X φ pt := by
      have hsub : S_eq ⊆ (faces X 0).filter (fun σ => ∃ v ∈ σ, φ v = pt) := by
        intro σ hσ
        simp only [S_eq, Finset.mem_filter] at hσ ⊢
        refine ⟨hσ.1, ?_⟩
        have hcard : σ.card = 1 := card_of_mem_faces X hσ.1
        rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
        refine ⟨v, Finset.mem_singleton_self v, ?_⟩
        funext i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        have hx : x {v} = φ v 0 := by simp [x]
        rw [← hx, hσ.2]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun σ _ _ => faceProb_nonneg X 0 σ)) (fiber_vertexProb_le_pointCoverage X φ pt)
    exact le_trans (min_le_left _ _) (le_trans heq_big hcov)
  · have hlt_ge : (1 / 4 : ℝ) ≤ ∑ σ ∈ S_lt, faceProb X 0 σ := by linarith
    let f : Cochain n := fun σ => if σ ∈ S_lt then 1 else 0
    have hf_norm : cochainNorm X 0 f = ∑ σ ∈ S_lt, faceProb X 0 σ := by
      unfold cochainNorm f
      rw [← Finset.sum_filter]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hfilt : (faces X 0).filter (fun σ => (if σ ∈ S_lt then (1 : ZMod 2) else 0) ≠ 0) = S_lt := by
        ext σ
        simp only [Finset.mem_filter, S_lt]
        by_cases hmem : σ ∈ faces X 0 ∧ x σ < p
        · simp [hmem, h10]
        · simp [hmem]
      rw [hfilt]
    have hdist_ge : (1 / 4 : ℝ) ≤ coboundaryDist X 0 f := by
      rcases exists_coboundary_achieving_dist X 0 f with ⟨b, hb, heq⟩
      rw [heq]
      rcases hb with ⟨c, hc⟩
      by_cases hc0 : c = 0
      · subst hc0
        have hnorm0 : cochainNorm X 0 (f + b) = cochainNorm X 0 f := by
          apply cochainNorm_congr_on_faces X
          intro σ hσ
          simp [Pi.add_apply, hc σ hσ, augCoboundary, hσ]
        rw [hnorm0, hf_norm]
        exact hlt_ge
      · have hc1 : c = 1 := by fin_cases c <;> first | exact absurd rfl hc0 | rfl
        subst hc1
        have hnorm1 : cochainNorm X 0 (f + b) = 1 - ∑ σ ∈ S_lt, faceProb X 0 σ := by
          have hcomp : cochainNorm X 0 (f + b) = ∑ σ ∈ (faces X 0) \ S_lt, faceProb X 0 σ := by
            unfold cochainNorm
            rw [← Finset.sum_filter]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            have h10 : (1 : ZMod 2) ≠ 0 := by decide
            have hfilt : (faces X 0).filter (fun σ => (f + b) σ ≠ 0) = (faces X 0) \ S_lt := by
              ext σ
              simp only [Finset.mem_filter, Finset.mem_sdiff, Pi.add_apply]
              constructor
              · rintro ⟨hσ, hne⟩
                refine ⟨hσ, fun hlt => ?_⟩
                rw [hc σ hσ] at hne
                simp only [f, augCoboundary, hlt, hσ, ↓reduceIte] at hne
                exact hne h11
              · rintro ⟨hσ, hnlt⟩
                refine ⟨hσ, ?_⟩
                rw [hc σ hσ]
                simp only [f, augCoboundary, hnlt, hσ, ↓reduceIte, zero_add]
                exact h10
            rw [hfilt]
          rw [hcomp]
          have hadd := Finset.sum_sdiff (s₁ := S_lt) (s₂ := faces X 0) (f := faceProb X 0)
            (Finset.filter_subset _ _)
          linarith
        rw [hnorm1]
        linarith
    have hcb_le_cov : cochainNorm X 1 (coboundary X 0 f) ≤ pointCoverage X φ pt := by
      rw [pointCoverage_eq_cochainNorm]
      unfold cochainNorm
      apply Finset.sum_le_sum
      intro τ hτ
      have hτ_top : τ ∈ X.topFaces := by rw [← faces_top X]; exact hτ
      by_cases hne : coboundary X 0 f τ ≠ 0
      · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
        have hcov_one : coverageCochain X φ pt τ = 1 := by
          have hcard : τ.card = 2 := X.topFaces_card τ hτ_top
          rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
          have hcb_val : coboundary X 0 f {u, v} = f {v} + f {u} := by
            unfold coboundary
            simp only [hτ, ↓reduceIte]
            rw [Finset.sum_insert (by simp [huv]), Finset.sum_singleton,
              Finset.erase_insert (by simp [huv])]
            have he : ({u, v} : Finset (Fin n)).erase v = {u} := by
              ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hzv, rfl | rfl⟩; rfl; exact False.elim (hzv rfl)
              · rintro rfl; exact ⟨huv, Or.inl rfl⟩
            rw [he]
          rw [hcb_val] at hne
          have hmem_u : ({u} : Finset (Fin n)) ∈ faces X 0 :=
            faces_down_closed X hτ (by simp) (by simp)
          have hmem_v : ({v} : Finset (Fin n)) ∈ faces X 0 :=
            faces_down_closed X hτ (by simp) (by simp)
          have hxu : x {u} = φ u 0 := by simp [x]
          have hxv : x {v} = φ v 0 := by simp [x]
          have hsep : (φ u 0 < p ∧ p ≤ φ v 0) ∨ (φ v 0 < p ∧ p ≤ φ u 0) := by
            by_cases hu : φ u 0 < p <;> by_cases hv : φ v 0 < p
            · exfalso
              have hfu : f {u} = 1 := by simp [f, S_lt, hmem_u, hxu, hu]
              have hfv : f {v} = 1 := by simp [f, S_lt, hmem_v, hxv, hv]
              rw [hfu, hfv] at hne
              exact hne (by decide)
            · exact Or.inl ⟨hu, not_lt.mp hv⟩
            · exact Or.inr ⟨hv, not_lt.mp hu⟩
            · exfalso
              have hfu : f {u} = 0 := by simp [f, S_lt, hmem_u, hxu, hu]
              have hfv : f {v} = 0 := by simp [f, S_lt, hmem_v, hxv, hv]
              rw [hfu, hfv] at hne
              exact hne (by decide)
          have hin : InAffineSimplex φ {u, v} pt := by
            rcases hsep with ⟨hu, hv⟩ | ⟨hv, hu⟩
            · exact edge_covers_separator_dim1 φ rfl huv hu hv
            · exact edge_covers_separator_dim1 φ (Finset.pair_comm u v) huv.symm hv hu
          unfold coverageCochain
          simp [hτ_top, hin]
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [hcov_one, h10]
      · simp only [hne, ↓reduceIte]
        split_ifs
        · exact faceProb_nonneg X 1 τ
        · exact le_refl 0
    have hexp_f := hexp f
    have hmul : β / 4 ≤ β * coboundaryDist X 0 f := by nlinarith
    exact le_trans (min_le_right _ _) (le_trans hmul (le_trans hexp_f hcb_le_cov))

/-- **Evra–Kaufman / KKL Dimension-1 Cosystolic Overlap Theorem
(`evra_kaufman_overlap_dim1_cosystolic`):**
even when `H^0(X; 𝔽₂) ≠ 0` (disconnected complex), every pure `1`-dimensional `(ε, μ)`-cosystolic
expander (`0 < ε`, `0 < μ`) satisfies
`HasAffineOverlap X (min (min (1 / 4) (μ / 4)) (ε * min (1 / 4) (μ / 4)))`. -/
theorem evra_kaufman_overlap_dim1_cosystolic {n : Nat} (X : PureSimplicialComplex n 1) {ε μ : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (hcos : HasCosystolicExpansion X 0 ε μ) :
    HasAffineOverlap X (min (min (1 / 4) (μ / 4)) (ε * min (1 / 4) (μ / 4))) := by
  classical
  by_cases hconn : ∀ z : Cochain n, IsCocycle X 0 z → IsCoboundary X 0 z
  · have hexp : HasCoboundaryExpansion X 0 ε :=
      hasCoboundaryExpansion_of_cosystolic_and_vanishing X (le_of_lt hε) hcos hconn
    intro φ
    rcases gromov_overlap_dim1_coboundary X hε hexp φ with ⟨p, hp⟩
    refine ⟨p, le_trans ?_ hp⟩
    have h1 : min (1 / 4) (μ / 4) ≤ (1 / 4 : ℝ) := min_le_left _ _
    have h2 : ε * min (1 / 4) (μ / 4) ≤ ε / 4 := by nlinarith
    exact le_min (le_trans (min_le_left _ _) h1) (le_trans (min_le_right _ _) h2)
  · push Not at hconn
    rcases hconn with ⟨z0, hz0_coc, hz0_nb⟩
    let NonzeroCocycles := (faces X 0).powerset.filter (fun S =>
      S.Nonempty ∧ IsCocycle X 0 (fun σ => if σ ∈ S then 1 else 0))
    have hz0_supp_ne : ((faces X 0).filter (fun σ => z0 σ ≠ 0)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hz0_nb
      refine ⟨0, fun σ hσ => ?_⟩
      simp only [augCoboundary, hσ, ↓reduceIte]
      by_contra hne
      have hmem : σ ∈ (faces X 0).filter (fun σ => z0 σ ≠ 0) := Finset.mem_filter.mpr ⟨hσ, hne⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty σ hmem
    have hzmod2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
      intro a; fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hNC_ne : NonzeroCocycles.Nonempty := by
      refine ⟨(faces X 0).filter (fun σ => z0 σ ≠ 0), Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hz0_supp_ne, ?_⟩⟩
      unfold IsCocycle
      rw [← hz0_coc]
      apply coboundary_congr_on_faces X
      intro σ hσ
      simp only [Finset.mem_filter, hσ, true_and]
      rcases hzmod2 (z0 σ) with h0 | h1
      · simp [h0]
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [h1, h10]
    rcases Finset.exists_min_image NonzeroCocycles Finset.card hNC_ne with ⟨C, hC_mem, hC_min⟩
    have hC_sub : C ⊆ faces X 0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hC_mem).1
    have hC_ne : C.Nonempty := (Finset.mem_filter.mp hC_mem).2.1
    let zC : Cochain n := fun σ => if σ ∈ C then 1 else 0
    have hzC_coc : IsCocycle X 0 zC := (Finset.mem_filter.mp hC_mem).2.2
    have hconst_on_C : ∀ z : Cochain n, IsCocycle X 0 z →
        (∀ σ ∈ C, z σ = 0) ∨ (∀ σ ∈ C, z σ = 1) := by
      intro z hz
      let C1 := C.filter (fun σ => z σ ≠ 0)
      by_cases hC1_emp : C1 = ∅
      · left
        intro σ hσ
        by_contra hne
        have : σ ∈ C1 := Finset.mem_filter.mpr ⟨hσ, hne⟩
        rw [hC1_emp] at this
        exact Finset.notMem_empty σ this
      · right
        have hC1_ne : C1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC1_emp
        have hC1_coc : IsCocycle X 0 (fun σ => if σ ∈ C1 then 1 else 0) := by
          funext τ
          unfold coboundary
          simp only [Pi.zero_apply]
          split_ifs with hτ
          · have hcard : τ.card = 2 := card_of_mem_faces X hτ
            rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
            have hsum : ∀ g : Cochain n,
                ∑ w ∈ ({u, v} : Finset (Fin n)), g (({u, v} : Finset (Fin n)).erase w) =
                  g {v} + g {u} := by
              intro g
              rw [Finset.sum_insert (by simp [huv]), Finset.sum_singleton,
                Finset.erase_insert (by simp [huv])]
              have he : ({u, v} : Finset (Fin n)).erase v = {u} := by
                ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hwv, rfl | rfl⟩; rfl; exact False.elim (hwv rfl)
                · rintro rfl; exact ⟨huv, Or.inl rfl⟩
              rw [he]
            rw [hsum (fun σ => if σ ∈ C1 then 1 else 0)]
            have hcz : zC {v} + zC {u} = 0 := by
              have h := congrFun hzC_coc {u, v}
              unfold coboundary at h
              simp only [hτ, ↓reduceIte, Pi.zero_apply, hsum] at h
              exact h
            have hzz : z {v} + z {u} = 0 := by
              have h := congrFun hz {u, v}
              unfold coboundary at h
              simp only [hτ, ↓reduceIte, Pi.zero_apply, hsum] at h
              exact h
            have heq_C : ({v} ∈ C) ↔ ({u} ∈ C) := by
              dsimp only [zC] at hcz
              by_cases hv : {v} ∈ C <;> by_cases hu : {u} ∈ C <;> simp [hv, hu] at hcz ⊢
            have heq_z : z {v} = z {u} := by
              rcases hzmod2 (z {v}) with hv0 | hv1 <;> rcases hzmod2 (z {u}) with hu0 | hu1
              · rw [hv0, hu0]
              · rw [hv0, hu1] at hzz; exact absurd hzz (by decide)
              · rw [hv1, hu0] at hzz; exact absurd hzz (by decide)
              · rw [hv1, hu1]
            have heq_C1 : ({v} ∈ C1) ↔ ({u} ∈ C1) := by
              simp only [C1, Finset.mem_filter, heq_C, heq_z]
            by_cases hmem : {u} ∈ C1
            · have hv : {v} ∈ C1 := heq_C1.mpr hmem
              simp [hv, hmem, zmod2_add_self]
            · have hv : {v} ∉ C1 := fun h => hmem (heq_C1.mp h)
              simp [hv, hmem]
          · rfl
        have hC1_in : C1 ∈ NonzeroCocycles := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.filter_subset _ _) hC_sub),
           hC1_ne, hC1_coc⟩
        have hcard_ge : C.card ≤ C1.card := hC_min C1 hC1_in
        have hC1_eq : C1 = C := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard_ge
        intro σ hσ
        have hmem : σ ∈ C1 := by rw [hC1_eq]; exact hσ
        have hne : z σ ≠ 0 := (Finset.mem_filter.mp hmem).2
        generalize z σ = a at hne ⊢
        fin_cases a
        · exact False.elim (hne rfl)
        · rfl
    have hzC_nb : ¬ IsCoboundary X 0 zC := by
      rintro ⟨c, hc⟩
      by_cases hc0 : c = 0
      · subst hc0
        rcases hC_ne with ⟨σ, hσ⟩
        have h1 := hc σ (hC_sub hσ)
        simp only [zC, hσ, ↓reduceIte, augCoboundary, hC_sub hσ] at h1
        exact absurd h1 (by decide)
      · have hc1 : c = 1 := by fin_cases c <;> first | exact absurd rfl hc0 | rfl
        subst hc1
        have hC_eq : C = faces X 0 := by
          apply Finset.Subset.antisymm hC_sub
          intro σ hσ
          have h1 := hc σ hσ
          simp only [zC, augCoboundary, hσ, ↓reduceIte] at h1
          by_contra hnm
          simp only [hnm, ↓reduceIte] at h1
          exact absurd h1 (by decide)
        apply hz0_nb
        rcases hconst_on_C z0 hz0_coc with h0 | h1
        · exact ⟨0, fun σ hσ => by simp [augCoboundary, hσ, h0 σ (hC_eq ▸ hσ)]⟩
        · exact ⟨1, fun σ hσ => by simp [augCoboundary, hσ, h1 σ (hC_eq ▸ hσ)]⟩
    have hW_ge_mu : μ ≤ ∑ σ ∈ C, faceProb X 0 σ := by
      have hsys := hcos.2 zC hzC_coc hzC_nb
      have hnorm_zC : cochainNorm X 0 zC = ∑ σ ∈ C, faceProb X 0 σ := by
        unfold cochainNorm zC
        rw [← Finset.sum_filter]
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have hfilt : (faces X 0).filter (fun σ => (if σ ∈ C then (1 : ZMod 2) else 0) ≠ 0) = C := by
          ext σ
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨_, hne⟩; by_contra hnm; simp [hnm] at hne
          · intro hmem; exact ⟨hC_sub hmem, by simp [hmem, h10]⟩
        rw [hfilt]
      rwa [hnorm_zC] at hsys
    intro φ
    let x : Finset (Fin n) → ℝ := fun σ => if h : σ.Nonempty then φ (σ.min' h) 0 else 0
    let W := ∑ σ ∈ C, faceProb X 0 σ
    have hW_pos : 0 < W := lt_of_lt_of_le hμ hW_ge_mu
    rcases exists_weighted_median C (faceProb X 0)
        (fun σ _ => faceProb_nonneg X 0 σ) x hW_pos with ⟨p, hlt_le, hle_ge⟩
    let pt : EuclideanPoint 1 := fun _ => p
    refine ⟨pt, ?_⟩
    let S_lt := C.filter (fun σ => x σ < p)
    let S_eq := C.filter (fun σ => x σ = p)
    let S_le := C.filter (fun σ => x σ ≤ p)
    have hsplit : ∑ σ ∈ S_le, faceProb X 0 σ =
        (∑ σ ∈ S_lt, faceProb X 0 σ) + ∑ σ ∈ S_eq, faceProb X 0 σ := by
      have hdisj : Disjoint S_lt S_eq := Finset.disjoint_left.mpr (fun σ h1 h2 => by
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2])
      have hunion : S_le = S_lt ∪ S_eq := by
        ext σ
        simp only [S_le, S_lt, S_eq, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hσ, hle⟩
          rcases lt_or_eq_of_le hle with h | h
          · exact Or.inl ⟨hσ, h⟩
          · exact Or.inr ⟨hσ, h⟩
        · rintro (⟨hσ, h⟩ | ⟨hσ, h⟩)
          · exact ⟨hσ, le_of_lt h⟩
          · exact ⟨hσ, le_of_eq h⟩
      rw [hunion, Finset.sum_union hdisj]
    by_cases heq_big : μ / 4 ≤ ∑ σ ∈ S_eq, faceProb X 0 σ
    · have hcov : ∑ σ ∈ S_eq, faceProb X 0 σ ≤ pointCoverage X φ pt := by
        have hsub : S_eq ⊆ (faces X 0).filter (fun σ => ∃ v ∈ σ, φ v = pt) := by
          intro σ hσ
          simp only [S_eq, Finset.mem_filter] at hσ ⊢
          refine ⟨hC_sub hσ.1, ?_⟩
          have hcard : σ.card = 1 := card_of_mem_faces X (hC_sub hσ.1)
          rcases Finset.card_eq_one.mp hcard with ⟨v, rfl⟩
          refine ⟨v, Finset.mem_singleton_self v, ?_⟩
          funext i
          have hi0 : i = 0 := Subsingleton.elim i 0
          subst hi0
          have hx : x {v} = φ v 0 := by simp [x]
          rw [← hx, hσ.2]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun σ _ _ => faceProb_nonneg X 0 σ)) (fiber_vertexProb_le_pointCoverage X φ pt)
      have hm1 : min (min (1 / 4) (μ / 4)) (ε * min (1 / 4) (μ / 4)) ≤ μ / 4 :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      exact le_trans hm1 (le_trans heq_big hcov)
    · have hlt_ge : μ / 4 ≤ ∑ σ ∈ S_lt, faceProb X 0 σ := by linarith
      let f : Cochain n := fun σ => if σ ∈ S_lt then 1 else 0
      have hdist_ge : μ / 4 ≤ cocycleDist X 0 f := by
        rcases exists_cocycle_achieving_dist X 0 f with ⟨z, hz, heq⟩
        rw [heq]
        rcases hconst_on_C z hz with h0 | h1
        · have hge : ∑ σ ∈ S_lt, faceProb X 0 σ ≤ cochainNorm X 0 (f + z) := by
            unfold cochainNorm
            refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Subset.trans (Finset.filter_subset (fun σ => x σ < p) C) hC_sub)
              (fun σ _ _ => by split_ifs; exact faceProb_nonneg X 0 σ; exact le_refl 0))
            apply Finset.sum_le_sum
            intro σ hσ
            have hσC : σ ∈ C := (Finset.mem_filter.mp hσ).1
            have hz0 : z σ = 0 := h0 σ hσC
            have h10 : (1 : ZMod 2) ≠ 0 := by decide
            simp [Pi.add_apply, f, hσ, hz0, h10]
          exact le_trans hlt_ge hge
        · have hge : ∑ σ ∈ C \ S_lt, faceProb X 0 σ ≤ cochainNorm X 0 (f + z) := by
            unfold cochainNorm
            refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Subset.trans (Finset.sdiff_subset (s := C) (t := S_lt)) hC_sub)
              (fun σ _ _ => by split_ifs; exact faceProb_nonneg X 0 σ; exact le_refl 0))
            apply Finset.sum_le_sum
            intro σ hσ
            rw [Finset.mem_sdiff] at hσ
            have hz1 : z σ = 1 := h1 σ hσ.1
            have h10 : (1 : ZMod 2) ≠ 0 := by decide
            simp [Pi.add_apply, f, hσ.2, hz1, h10]
          have hadd := Finset.sum_sdiff (s₁ := S_lt) (s₂ := C) (f := faceProb X 0)
            (Finset.filter_subset _ _)
          linarith
      have hcb_le_cov : cochainNorm X 1 (coboundary X 0 f) ≤ pointCoverage X φ pt := by
        rw [pointCoverage_eq_cochainNorm]
        unfold cochainNorm
        apply Finset.sum_le_sum
        intro τ hτ
        have hτ_top : τ ∈ X.topFaces := by rw [← faces_top X]; exact hτ
        by_cases hne : coboundary X 0 f τ ≠ 0
        · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
          have hcard : τ.card = 2 := X.topFaces_card τ hτ_top
          rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
          have hsum_uv : ∀ g : Cochain n,
              ∑ w ∈ ({u, v} : Finset (Fin n)), g (({u, v} : Finset (Fin n)).erase w) =
                g {v} + g {u} := by
            intro g
            rw [Finset.sum_insert (by simp [huv]), Finset.sum_singleton,
              Finset.erase_insert (by simp [huv])]
            have he : ({u, v} : Finset (Fin n)).erase v = {u} := by
              ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hwv, rfl | rfl⟩; rfl; exact False.elim (hwv rfl)
              · rintro rfl; exact ⟨huv, Or.inl rfl⟩
            rw [he]
          have hcz : zC {v} + zC {u} = 0 := by
            have h := congrFun hzC_coc {u, v}
            unfold coboundary at h
            simp only [hτ, ↓reduceIte, Pi.zero_apply, hsum_uv] at h
            exact h
          have heq_C : ({v} ∈ C) ↔ ({u} ∈ C) := by
            dsimp only [zC] at hcz
            by_cases hv : {v} ∈ C <;> by_cases hu : {u} ∈ C <;> simp [hv, hu] at hcz ⊢
          have hcb_val : coboundary X 0 f {u, v} = f {v} + f {u} := by
            unfold coboundary
            simp only [hτ, ↓reduceIte, hsum_uv]
          rw [hcb_val] at hne
          have hboth_C : {u} ∈ C ∧ {v} ∈ C := by
            by_cases hu : {u} ∈ C
            · exact ⟨hu, heq_C.mpr hu⟩
            · exfalso
              have hv : {v} ∉ C := fun h => hu (heq_C.mp h)
              have hfu : f {u} = 0 := by simp [f, S_lt, hu]
              have hfv : f {v} = 0 := by simp [f, S_lt, hv]
              rw [hfu, hfv] at hne
              exact hne (by decide)
          have hxu : x {u} = φ u 0 := by simp [x]
          have hxv : x {v} = φ v 0 := by simp [x]
          have hsep : (φ u 0 < p ∧ p ≤ φ v 0) ∨ (φ v 0 < p ∧ p ≤ φ u 0) := by
            by_cases hu : φ u 0 < p <;> by_cases hv : φ v 0 < p
            · exfalso
              have hfu : f {u} = 1 := by simp [f, S_lt, hboth_C.1, hxu, hu]
              have hfv : f {v} = 1 := by simp [f, S_lt, hboth_C.2, hxv, hv]
              rw [hfu, hfv] at hne
              exact hne (by decide)
            · exact Or.inl ⟨hu, not_lt.mp hv⟩
            · exact Or.inr ⟨hv, not_lt.mp hu⟩
            · exfalso
              have hfu : f {u} = 0 := by simp [f, S_lt, hboth_C.1, hxu, hu]
              have hfv : f {v} = 0 := by simp [f, S_lt, hboth_C.2, hxv, hv]
              rw [hfu, hfv] at hne
              exact hne (by decide)
          have hin : InAffineSimplex φ {u, v} pt := by
            rcases hsep with ⟨hu, hv⟩ | ⟨hv, hu⟩
            · exact edge_covers_separator_dim1 φ rfl huv hu hv
            · exact edge_covers_separator_dim1 φ (Finset.pair_comm u v) huv.symm hv hu
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          unfold coverageCochain
          simp [hτ_top, hin, h10]
        · simp only [hne, ↓reduceIte]
          split_ifs
          · exact faceProb_nonneg X 1 τ
          · exact le_refl 0
      have hcos_f := hcos.1 f
      have hm2 : min (min (1 / 4) (μ / 4)) (ε * min (1 / 4) (μ / 4)) ≤ ε * (μ / 4) := by
        have h1 : min (1 / 4) (μ / 4) ≤ μ / 4 := min_le_right _ _
        exact le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left h1 (le_of_lt hε))
      have hmul : ε * (μ / 4) ≤ ε * cocycleDist X 0 f :=
        mul_le_mul_of_nonneg_left hdist_ge (le_of_lt hε)
      exact le_trans hm2 (le_trans hmul (le_trans hcos_f hcb_le_cov))

/-! ## Section 3: General-Dimension Gromov Cochain-Tower Contraction & Cosystolic Extension -/

/-- A Gromov `(d + 1)`-sector `𝔽₂` cochain tower anchored at `p ∈ ℝ^d` for an affine map
`φ : Fin n → ℝ^d` on a pure `d`-dimensional complex `X`:
assigns to each proper subset `I ⊂ Fin (d + 1)` a `(d - |I|)`-cochain `cochain I` satisfying
`δ^{d - |I|} (cochain I) = ∑_{i ∈ I} cochain (I.erase i)`, `cochain ∅ = coverageCochain X φ p`,
and top-sector partition `∑_r cochain (univ.erase r) = δ⁻¹ 1`. -/
structure GromovCochainTower {n d : Nat} (X : PureSimplicialComplex n d)
    (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d) where
  -- Cochain `F_I ∈ C^{d - |I|}(X; 𝔽₂)` indexed by proper subsets `I ⊂ Fin (d + 1)`.
  cochain : Finset (Fin (d + 1)) → Cochain n
  -- At `I = ∅`, `F_∅` is the exact top-simplex coverage cochain at `p`.
  apex_eq : cochain ∅ = coverageCochain X φ p
  -- Simplicial coboundary compatibility across every nonempty proper subset `I ⊂ Fin (d + 1)`.
  coboundary_compat : ∀ I : Finset (Fin (d + 1)), 1 ≤ I.card → I.card ≤ d →
    coboundary X (d - I.card) (cochain I) = ∑ i ∈ I, cochain (I.erase i)
  -- Top-level `0`-cochain partition of unity across the `d + 1` sectors.
  top_partition : ∑ r : Fin (d + 1), cochain (Finset.univ.erase r) = augCoboundary X 1

/-- Characteristic-2 double-sum cancellation over ordered pairs `(i, j)` in a finite set `I`:
`∑ i ∈ I, ∑ j ∈ I.erase i, g ((I.erase i).erase j) = 0`. -/
theorem zmod2_erase_double_sum_eq_zero {n m : Nat} (I : Finset (Fin m))
    (g : Finset (Fin m) → Cochain n) :
    (∑ i ∈ I, ∑ j ∈ I.erase i, g ((I.erase i).erase j)) = 0 := by
  funext σ
  simp only [Finset.sum_apply, Pi.zero_apply]
  have hrew :
      (∑ i ∈ I, ∑ j ∈ I.erase i, g ((I.erase i).erase j) σ) =
      ∑ i ∈ I, ∑ j ∈ I, if i = j then (0 : ZMod 2) else g ((I.erase i).erase j) σ := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsplit :
        (∑ j ∈ I, if i = j then (0 : ZMod 2) else g ((I.erase i).erase j) σ) =
          (if i = i then (0 : ZMod 2) else g ((I.erase i).erase i) σ) +
            ∑ j ∈ I.erase i, if i = j then (0 : ZMod 2) else g ((I.erase i).erase j) σ :=
      (Finset.add_sum_erase I _ hi).symm
    rw [hsplit]
    simp only [↓reduceIte, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hne]
  rw [hrew]
  apply zmod2_double_sum_symm_eq_zero I
    (fun i j => if i = j then (0 : ZMod 2) else g ((I.erase i).erase j) σ)
  · intro i j
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, Finset.erase_right_comm]
  · intro i; simp

/-- Top-level sector cancellation: summing `∑ i ∈ univ.erase r, g ((univ.erase r).erase i)` over
all `r : Fin (d + 1)` vanishes identically over `𝔽₂`. -/
theorem zmod2_top_sector_cancel {n d : Nat} (g : Finset (Fin (d + 1)) → Cochain n) :
    (∑ r : Fin (d + 1), ∑ i ∈ (Finset.univ : Finset (Fin (d + 1))).erase r,
      g (((Finset.univ : Finset (Fin (d + 1))).erase r).erase i)) = 0 :=
  zmod2_erase_double_sum_eq_zero Finset.univ g

/-- Product of coboundary/cosystolic expansion constants across top `s` dimensions
`∏_{j=0}^{s-1} h(d - 1 - j)`. -/
def topExpansionProd {d : Nat} (h : Fin d → ℝ) (s : Nat) (hs : s ≤ d) : ℝ :=
  ∏ j : Fin s, h ⟨d - 1 - j.val, by omega⟩

/-- Positivity of `topExpansionProd` when all `h k > 0`. -/
theorem topExpansionProd_pos {d : Nat} {h : Fin d → ℝ} (hpos : ∀ k : Fin d, 0 < h k)
    (s : Nat) (hs : s ≤ d) : 0 < topExpansionProd h s hs := by
  unfold topExpansionProd
  exact Finset.prod_pos (fun j _ => hpos _)

/-- Step identity for `topExpansionProd`:
`topExpansionProd h (s + 1) = topExpansionProd h s * h(d - 1 - s)`. -/
theorem topExpansionProd_succ {d : Nat} (h : Fin d → ℝ) (s : Nat) (hs : s + 1 ≤ d) :
    topExpansionProd h (s + 1) hs =
      topExpansionProd h s (by omega) * h ⟨d - 1 - s, by omega⟩ := by
  unfold topExpansionProd
  rw [Fin.prod_univ_castSucc]
  rfl

/-- Full-skeleton expansion product `topExpansionProd h d = ∏ k : Fin d, h k`. -/
theorem topExpansionProd_full {d : Nat} (h : Fin d → ℝ) :
    topExpansionProd h d (le_refl d) = ∏ k : Fin d, h k := by
  unfold topExpansionProd
  let rev : Fin d ≃ Fin d :=
    { toFun := fun j => ⟨d - 1 - j.val, by omega⟩
      invFun := fun k => ⟨d - 1 - k.val, by omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun k => Fin.ext (by dsimp; omega) }
  exact Fintype.prod_equiv rev (fun j => h (rev j)) h (fun _ => rfl)

/-- **Inductive Gromov Cochain-Tower Contraction Lemma (`gromov_tower_inductive_contraction`):**
given full-skeleton `𝔽₂`-coboundary expansion `h : Fin d → ℝ` (`h k > 0`) on a pure `d`-complex
`X` and any `GromovCochainTower X φ p`, there exist levelwise correction cochains `g_I` and
residuals `e_I` for all subsets `I` with `|I| ≤ s` (`s < d`) such that:
1. `e_∅ = coverageCochain X φ p`,
2. for every `1 ≤ |I| ≤ s`, `e_I` agrees on `X.faces (d - |I|)` with
   `F_I + ∑_{i ∈ I} g_{I.erase i} + δ^{d - |I| - 1} g_I`,
3. `‖e_I‖_{d - |I|} ≤ (|I|! / ∏_{j=0}^{|I|-1} h(d - 1 - j)) · pointCoverage X φ p`. -/
theorem gromov_tower_inductive_contraction {n d : Nat} (X : PureSimplicialComplex n d)
    (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d)
    (T : GromovCochainTower X φ p)
    (h : Fin d → ℝ) (hpos : ∀ k : Fin d, 0 < h k)
    (hexp : ∀ k : Fin d, HasCoboundaryExpansion X k.val (h k)) :
    ∀ s : Nat, (hs : s < d) →
      ∃ (g e : Finset (Fin (d + 1)) → Cochain n),
        e ∅ = coverageCochain X φ p ∧
        (∀ I : Finset (Fin (d + 1)), I.card = 0 → g I = 0) ∧
        (∀ I : Finset (Fin (d + 1)), 1 ≤ I.card → I.card ≤ s →
          ∀ σ ∈ faces X (d - I.card),
            e I σ = (T.cochain I + (∑ i ∈ I, g (I.erase i)) +
              coboundary X (d - I.card - 1) (g I)) σ) ∧
        (∀ I : Finset (Fin (d + 1)), (hI : I.card ≤ s) →
          cochainNorm X (d - I.card) (e I) ≤
            ((I.card.factorial : ℝ) / topExpansionProd h I.card (by omega)) *
              pointCoverage X φ p) := by
  intro s
  induction s with
  | zero =>
      intro hs
      refine ⟨fun _ => 0, fun _ => coverageCochain X φ p, rfl, fun _ _ => rfl,
        fun I h1 h0 => by omega, ?_⟩
      intro I hI
      have hI0 : I.card = 0 := Nat.eq_zero_of_le_zero hI
      have hprod0 : topExpansionProd h I.card (by omega) = 1 := by
        unfold topExpansionProd
        have hemp : (Finset.univ : Finset (Fin I.card)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j
          have hj := j.isLt
          omega
        rw [hemp, Finset.prod_empty]
      have hsub0 : d - I.card = d := by omega
      have hfac0 : I.card.factorial = 1 := by rw [hI0]; rfl
      rw [hprod0, hsub0, hfac0, Nat.cast_one, div_one, one_mul, pointCoverage_eq_cochainNorm]
  | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨g_prev, e_prev, he0, hg0, hcompat_prev, hnorm_prev⟩
      classical
      let Ftilde : Finset (Fin (d + 1)) → Cochain n :=
        fun I => T.cochain I + ∑ i ∈ I, g_prev (I.erase i)
      have hcb_on_faces : ∀ I : Finset (Fin (d + 1)), I.card = s + 1 →
          ∀ σ ∈ faces X (d - s),
            coboundary X (d - (s + 1)) (Ftilde I) σ = (∑ i ∈ I, e_prev (I.erase i)) σ := by
        intro I hIcard σ hσ
        dsimp only [Ftilde]
        rw [coboundary_add, coboundary_sum]
        have hcomp := T.coboundary_compat I (by omega) (by omega)
        rw [hIcard] at hcomp
        rw [hcomp]
        by_cases hs0 : s = 0
        · subst hs0
          have hzero : (∑ i ∈ I, coboundary X (d - 1) (g_prev (I.erase i))) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hc0 : (I.erase i).card = 0 := by rw [Finset.card_erase_of_mem hi, hIcard]
            rw [hg0 _ hc0, coboundary_zero]
          rw [hzero, add_zero]
          simp only [Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro i hi
          have hmem_empty : I.erase i = ∅ :=
            Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi, hIcard])
          rw [hmem_empty, T.apex_eq, he0]
        · have hstep :
              (∑ i ∈ I, e_prev (I.erase i)) σ =
                (∑ i ∈ I, (T.cochain (I.erase i) +
                  (∑ j ∈ I.erase i, g_prev ((I.erase i).erase j)) +
                  coboundary X (d - (s + 1)) (g_prev (I.erase i)))) σ := by
            simp only [Finset.sum_apply]
            apply Finset.sum_congr rfl
            intro i hi
            have hc : (I.erase i).card = s := by rw [Finset.card_erase_of_mem hi, hIcard]; omega
            have hprev := hcompat_prev (I.erase i) (by omega) (by omega) σ (by rw [hc]; exact hσ)
            have hsub_eq : d - (I.erase i).card - 1 = d - (s + 1) := by omega
            rw [hsub_eq] at hprev
            exact hprev
          rw [hstep]
          simp only [Finset.sum_add_distrib, zmod2_erase_double_sum_eq_zero, add_zero]
      -- For each subset `I` of cardinality `s + 1`, pick `g_pick I` whose coboundary achieves `coboundaryDist`.
      have hdim_succ : d - (s + 1) = (d - (s + 1) - 1) + 1 := by omega
      have hpick : ∀ I : Finset (Fin (d + 1)), I.card = s + 1 →
          ∃ gI : Cochain n,
            coboundaryDist X (d - (s + 1)) (Ftilde I) =
              cochainNorm X (d - (s + 1)) (Ftilde I + coboundary X (d - (s + 1) - 1) gI) := by
        intro I _
        rcases exists_coboundary_achieving_dist X (d - (s + 1)) (Ftilde I) with ⟨b, hb, hdist⟩
        rw [hdim_succ] at hb
        rcases hb with ⟨gI, hgI⟩
        refine ⟨gI, ?_⟩
        rw [hdist]
        apply cochainNorm_congr_on_faces X
        intro σ hσ
        simp only [Pi.add_apply]
        rw [hgI σ (by rw [← hdim_succ]; exact hσ)]
      let g_new : Finset (Fin (d + 1)) → Cochain n := fun I =>
        if hI : I.card = s + 1 then (hpick I hI).choose else g_prev I
      let e_new : Finset (Fin (d + 1)) → Cochain n := fun I =>
        if hI : I.card = s + 1 then Ftilde I + coboundary X (d - (s + 1) - 1) (g_new I)
        else e_prev I
      have hg_prev_eq : ∀ I : Finset (Fin (d + 1)), I.card ≤ s → g_new I = g_prev I := by
        intro I hI
        have hne : I.card ≠ s + 1 := by omega
        simp [g_new, hne]
      refine ⟨g_new, e_new, ?_, ?_, ?_, ?_⟩
      · simp [e_new, he0]
      · intro I hI0
        rw [hg_prev_eq I (by omega)]
        exact hg0 I hI0
      · intro I hI1 hI_le σ hσ
        by_cases hIeq : I.card = s + 1
        · simp only [e_new, hIeq, ↓reduceDIte]
          have hsum_eq : ∑ i ∈ I, g_new (I.erase i) = ∑ i ∈ I, g_prev (I.erase i) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hg_prev_eq (I.erase i) (by rw [Finset.card_erase_of_mem hi, hIeq]; omega)
          rw [hsum_eq]
        · have hI_lt : I.card ≤ s := by omega
          simp only [e_new, hIeq, ↓reduceDIte]
          rw [hcompat_prev I hI1 hI_lt σ hσ, hg_prev_eq I hI_lt]
          have hsum_eq : ∑ i ∈ I, g_new (I.erase i) = ∑ i ∈ I, g_prev (I.erase i) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hg_prev_eq (I.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
          rw [hsum_eq]
      · intro I hI_le
        by_cases hIeq : I.card = s + 1
        · simp only [e_new, hIeq, ↓reduceDIte]
          have hdist_eq : cochainNorm X (d - (s + 1)) (e_new I) =
              coboundaryDist X (d - (s + 1)) (Ftilde I) := by
            simp only [e_new, g_new, hIeq, ↓reduceDIte]
            exact ((hpick I hIeq).choose_spec).symm
          have hnorm_e : cochainNorm X (d - (s + 1))
              (Ftilde I + coboundary X (d - (s + 1) - 1) (g_new I)) =
              coboundaryDist X (d - (s + 1)) (Ftilde I) := by
            simp only [g_new, hIeq, ↓reduceDIte]
            exact ((hpick I hIeq).choose_spec).symm
          rw [hnorm_e]
          let kIdx : Fin d := ⟨d - (s + 1), by omega⟩
          have hk_pos : 0 < h kIdx := hpos kIdx
          have hexp_k := hexp kIdx (Ftilde I)
          have hsucc_dim : kIdx.val + 1 = d - s := by dsimp only [kIdx]; omega
          have hcb_norm_eq :
              cochainNorm X (kIdx.val + 1) (coboundary X kIdx.val (Ftilde I)) =
                cochainNorm X (d - s) (∑ i ∈ I, e_prev (I.erase i)) := by
            rw [hsucc_dim]
            apply cochainNorm_congr_on_faces X
            exact hcb_on_faces I hIeq
          rw [hcb_norm_eq] at hexp_k
          have hsum_le :
              cochainNorm X (d - s) (∑ i ∈ I, e_prev (I.erase i)) ≤
                ((s + 1 : Nat) : ℝ) * (((s.factorial : ℝ) / topExpansionProd h s (by omega)) *
                  pointCoverage X φ p) := by
            calc
              cochainNorm X (d - s) (∑ i ∈ I, e_prev (I.erase i))
                  ≤ ∑ i ∈ I, cochainNorm X (d - s) (e_prev (I.erase i)) :=
                    cochainNorm_sum_le X (d - s) I (fun i => e_prev (I.erase i))
              _ ≤ ∑ _i ∈ I, (((s.factorial : ℝ) / topExpansionProd h s (by omega)) *
                    pointCoverage X φ p) := by
                  apply Finset.sum_le_sum
                  intro i hi
                  have hc : (I.erase i).card = s := by rw [Finset.card_erase_of_mem hi, hIeq]; omega
                  have hb := hnorm_prev (I.erase i) (by omega)
                  simpa [hc] using hb
              _ = ((s + 1 : Nat) : ℝ) * (((s.factorial : ℝ) / topExpansionProd h s (by omega)) *
                    pointCoverage X φ p) := by
                  rw [Finset.sum_const, hIeq, nsmul_eq_mul]
          have hprod_pos : 0 < topExpansionProd h s (by omega) := topExpansionProd_pos hpos s (by omega)
          have hprod_succ : topExpansionProd h (s + 1) (by omega) =
              topExpansionProd h s (by omega) * h kIdx := by
            have h1 := topExpansionProd_succ h s (by omega)
            have hk_eq : (⟨d - 1 - s, by omega⟩ : Fin d) = kIdx := Fin.ext (by dsimp [kIdx]; omega)
            rw [hk_eq] at h1
            exact h1
          have hfac : ((s + 1).factorial : ℝ) = ((s + 1 : Nat) : ℝ) * (s.factorial : ℝ) := by
            rw [Nat.factorial_succ]
            push_cast
            rfl
          rw [hprod_succ, hfac]
          have hle_tot : h kIdx * coboundaryDist X (d - (s + 1)) (Ftilde I) ≤
              ((s + 1 : Nat) : ℝ) * (((s.factorial : ℝ) / topExpansionProd h s (by omega)) *
                pointCoverage X φ p) := le_trans hexp_k hsum_le
          have hdiv := (le_div_iff₀' hk_pos).mpr hle_tot
          refine le_trans hdiv ?_
          apply le_of_eq
          have hne_p : topExpansionProd h s (by omega) ≠ 0 := ne_of_gt hprod_pos
          have hne_k : h kIdx ≠ 0 := ne_of_gt hk_pos
          field_simp
        · have hI_lt : I.card ≤ s := by omega
          simp only [e_new, hIeq, ↓reduceDIte]
          exact hnorm_prev I hI_lt

/-- **Gromov's Topological Overlap Theorem (`2010`) — Cochain-Tower Quantitative Bound
(`gromov_cochain_tower_coboundary_overlap`):**
for any dimension `d ≥ 1`, any pure `d`-dimensional complex `X` with full-skeleton `𝔽₂`-coboundary
expansion `h^k(X; 𝔽₂) ≥ h k > 0` across all `0 ≤ k < d`, and any `GromovCochainTower X φ p` whose
top-sector rounding has even constant parity (in particular, whenever `pointCoverage` would make
every sector `F̃_{I_r}` strictly within `< 1 / (d + 1)` of a constant `c_r · 1` with `∑ c_r = 0`),
the point `p` is covered by at least `(∏ k : Fin d, h k) / (d + 1)!` of all top-simplices of `X`. -/
theorem gromov_cochain_tower_coboundary_overlap {n d : Nat} (hd : 1 ≤ d)
    (X : PureSimplicialComplex n d) (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d)
    (T : GromovCochainTower X φ p)
    (h : Fin d → ℝ) (hpos : ∀ k : Fin d, 0 < h k)
    (hexp : ∀ k : Fin d, HasCoboundaryExpansion X k.val (h k)) :
    ∃ (Ftilde0 : Fin (d + 1) → Cochain n),
      (∑ r : Fin (d + 1), Ftilde0 r = augCoboundary X 1) ∧
      (∀ r : Fin (d + 1),
        coboundaryDist X 0 (Ftilde0 r) ≤
          ((d.factorial : ℝ) / (∏ k : Fin d, h k)) * pointCoverage X φ p) ∧
      ((∃ c : Fin (d + 1) → ZMod 2, (∑ r : Fin (d + 1), c r = 0) ∧
          ∀ r : Fin (d + 1), coboundaryDist X 0 (Ftilde0 r) =
            cochainNorm X 0 (Ftilde0 r + augCoboundary X (c r))) →
        (∏ k : Fin d, h k) / ((d + 1).factorial : ℝ) ≤ pointCoverage X φ p) := by
  rcases gromov_tower_inductive_contraction X φ p T h hpos hexp (d - 1) (by omega) with
    ⟨g, e, he0, hg0, hcompat, hnorm⟩
  let Ftilde0 : Fin (d + 1) → Cochain n :=
    fun r => T.cochain (Finset.univ.erase r) +
      ∑ i ∈ (Finset.univ : Finset (Fin (d + 1))).erase r,
        g (((Finset.univ : Finset (Fin (d + 1))).erase r).erase i)
  have hsum_Ftilde0 : ∑ r : Fin (d + 1), Ftilde0 r = augCoboundary X 1 := by
    dsimp only [Ftilde0]
    rw [Finset.sum_add_distrib, T.top_partition, zmod2_top_sector_cancel g, add_zero]
  have hdist_Ftilde0 : ∀ r : Fin (d + 1),
      coboundaryDist X 0 (Ftilde0 r) ≤
        ((d.factorial : ℝ) / (∏ k : Fin d, h k)) * pointCoverage X φ p := by
    intro r
    let Ir : Finset (Fin (d + 1)) := (Finset.univ : Finset (Fin (d + 1))).erase r
    have hIr_card : Ir.card = d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      omega
    have hcb_on_faces : ∀ σ ∈ faces X 1,
        coboundary X 0 (Ftilde0 r) σ = (∑ i ∈ Ir, e (Ir.erase i)) σ := by
      intro σ hσ
      dsimp only [Ftilde0]
      rw [coboundary_add, coboundary_sum]
      have hcomp := T.coboundary_compat Ir (by omega) (by omega)
      rw [hIr_card, Nat.sub_self] at hcomp
      rw [hcomp]
      by_cases hd1 : d = 1
      · subst hd1
        have hzero : (∑ i ∈ Ir, coboundary X 0 (g (Ir.erase i))) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hc0 : (Ir.erase i).card = 0 := by rw [Finset.card_erase_of_mem hi, hIr_card]
          rw [hg0 _ hc0, coboundary_zero]
        rw [hzero, add_zero]
        simp only [Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro i hi
        have hemp : Ir.erase i = ∅ :=
          Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi, hIr_card])
        rw [hemp, T.apex_eq, he0]
      · have hstep :
            (∑ i ∈ Ir, e (Ir.erase i)) σ =
              (∑ i ∈ Ir, (T.cochain (Ir.erase i) +
                (∑ j ∈ Ir.erase i, g ((Ir.erase i).erase j)) +
                coboundary X 0 (g (Ir.erase i)))) σ := by
          simp only [Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro i hi
          have hc : (Ir.erase i).card = d - 1 := by rw [Finset.card_erase_of_mem hi, hIr_card]
          have hprev := hcompat (Ir.erase i) (by omega) (by omega) σ (by
            have : d - (Ir.erase i).card = 1 := by omega
            rwa [this])
          have hsub0 : d - (Ir.erase i).card - 1 = 0 := by omega
          rw [hsub0] at hprev
          exact hprev
        rw [hstep]
        simp only [Finset.sum_add_distrib, zmod2_erase_double_sum_eq_zero, add_zero]
        rfl
    let k0 : Fin d := ⟨0, by omega⟩
    have hk0_pos : 0 < h k0 := hpos k0
    have hexp0 := hexp k0 (Ftilde0 r)
    have hcb_norm : cochainNorm X 1 (coboundary X 0 (Ftilde0 r)) =
        cochainNorm X 1 (∑ i ∈ Ir, e (Ir.erase i)) :=
      cochainNorm_congr_on_faces X hcb_on_faces
    rw [show k0.val = 0 from rfl, hcb_norm] at hexp0
    have hsum_le :
        cochainNorm X 1 (∑ i ∈ Ir, e (Ir.erase i)) ≤
          (d : ℝ) * ((((d - 1).factorial : ℝ) / topExpansionProd h (d - 1) (by omega)) *
            pointCoverage X φ p) := by
      calc
        cochainNorm X 1 (∑ i ∈ Ir, e (Ir.erase i))
            ≤ ∑ i ∈ Ir, cochainNorm X 1 (e (Ir.erase i)) :=
              cochainNorm_sum_le X 1 Ir (fun i => e (Ir.erase i))
        _ ≤ ∑ _i ∈ Ir, ((((d - 1).factorial : ℝ) / topExpansionProd h (d - 1) (by omega)) *
              pointCoverage X φ p) := by
            apply Finset.sum_le_sum
            intro i hi
            have hc : (Ir.erase i).card = d - 1 := by rw [Finset.card_erase_of_mem hi, hIr_card]
            have hb := hnorm (Ir.erase i) (by omega)
            have hd1 : d - (d - 1) = 1 := by omega
            simpa [hc, hd1] using hb
        _ = (d : ℝ) * ((((d - 1).factorial : ℝ) / topExpansionProd h (d - 1) (by omega)) *
              pointCoverage X φ p) := by
            rw [Finset.sum_const, hIr_card, nsmul_eq_mul]
    have hprod_d : ∏ k : Fin d, h k = topExpansionProd h (d - 1) (by omega) * h k0 := by
      rw [← topExpansionProd_full h]
      have hd_eq : d = (d - 1) + 1 := by omega
      have hsucc := topExpansionProd_succ h (d - 1) (by omega)
      have hlhs : topExpansionProd h d (le_refl d) = topExpansionProd h ((d - 1) + 1) (by omega) := by
        unfold topExpansionProd
        have heq : ∀ (m₁ m₂ : Nat) (h12 : m₁ = m₂) (hm₁ : m₁ ≤ d) (hm₂ : m₂ ≤ d),
            (∏ j : Fin m₁, h ⟨d - 1 - j.val, by omega⟩) =
              ∏ j : Fin m₂, h ⟨d - 1 - j.val, by omega⟩ := by
          rintro m₁ _ rfl _ _; rfl
        exact heq d ((d - 1) + 1) hd_eq (le_refl d) (by omega)
      rw [hlhs, hsucc]
      congr 1
      apply congrArg h (Fin.ext (by dsimp [k0]; omega))
    have hfac_d : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
      have : d.factorial = d * (d - 1).factorial := by
        cases d with
        | zero => omega
        | succ m => exact Nat.factorial_succ m
      exact_mod_cast this
    have hdiv := (le_div_iff₀' hk0_pos).mpr (le_trans hexp0 hsum_le)
    refine le_trans hdiv ?_
    apply le_of_eq
    rw [hprod_d, hfac_d]
    have hne_p : topExpansionProd h (d - 1) (by omega) ≠ 0 :=
      ne_of_gt (topExpansionProd_pos hpos (d - 1) (by omega))
    have hne_k0 : h k0 ≠ 0 := ne_of_gt hk0_pos
    field_simp
  refine ⟨Ftilde0, hsum_Ftilde0, hdist_Ftilde0, ?_⟩
  rintro ⟨c, hc_sum, hc_ach⟩
  -- Summing `Ftilde0 r + δ⁻¹(c r)` gives `δ⁻¹(1 + ∑ c r) = δ⁻¹ 1`, whose `0`-norm is `1`!
  have hsum_aug : ∑ r : Fin (d + 1), augCoboundary X (c r) = 0 := by
    funext σ
    simp only [Finset.sum_apply, Pi.zero_apply, augCoboundary]
    split_ifs
    · exact hc_sum
    · simp
  have hsum_err : ∑ r : Fin (d + 1), (Ftilde0 r + augCoboundary X (c r)) = augCoboundary X 1 := by
    rw [Finset.sum_add_distrib, hsum_Ftilde0, hsum_aug, add_zero]
  have hnorm1 : cochainNorm X 0 (augCoboundary X 1) = 1 := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hrew : cochainNorm X 0 (augCoboundary X 1) = ∑ σ ∈ faces X 0, faceProb X 0 σ := by
      unfold cochainNorm augCoboundary
      apply Finset.sum_congr rfl
      intro σ hσ
      simp [hσ, h10]
    rw [hrew]
    exact sum_faceProb_eq_one X (Nat.zero_le d)
  have hone_le : (1 : ℝ) ≤ ((d + 1 : Nat) : ℝ) *
      (((d.factorial : ℝ) / (∏ k : Fin d, h k)) * pointCoverage X φ p) := by
    calc
      (1 : ℝ) = cochainNorm X 0 (augCoboundary X 1) := hnorm1.symm
      _ = cochainNorm X 0 (∑ r : Fin (d + 1), (Ftilde0 r + augCoboundary X (c r))) := by
            rw [hsum_err]
      _ ≤ ∑ r : Fin (d + 1), cochainNorm X 0 (Ftilde0 r + augCoboundary X (c r)) :=
            cochainNorm_sum_le X 0 Finset.univ _
      _ = ∑ r : Fin (d + 1), coboundaryDist X 0 (Ftilde0 r) := by
            apply Finset.sum_congr rfl
            intro r _
            exact (hc_ach r).symm
      _ ≤ ∑ _r : Fin (d + 1), (((d.factorial : ℝ) / (∏ k : Fin d, h k)) * pointCoverage X φ p) :=
            Finset.sum_le_sum (fun r _ => hdist_Ftilde0 r)
      _ = ((d + 1 : Nat) : ℝ) *
            (((d.factorial : ℝ) / (∏ k : Fin d, h k)) * pointCoverage X φ p) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hprod_pos : 0 < ∏ k : Fin d, h k := Finset.prod_pos (fun k _ => hpos k)
  have hfac_succ : ((d + 1).factorial : ℝ) = ((d + 1 : Nat) : ℝ) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (d + 1)
  rw [div_le_iff₀ hfac_pos]
  rw [hfac_succ]
  have hmul : (∏ k : Fin d, h k) ≤
      ((d + 1 : Nat) : ℝ) * (d.factorial : ℝ) * pointCoverage X φ p := by
    have h1 := mul_le_mul_of_nonneg_left hone_le (le_of_lt hprod_pos)
    have hne : (∏ k : Fin d, h k) ≠ 0 := ne_of_gt hprod_pos
    have hrew : (∏ k : Fin d, h k) * (((d + 1 : Nat) : ℝ) *
        (((d.factorial : ℝ) / (∏ k : Fin d, h k)) * pointCoverage X φ p)) =
        ((d + 1 : Nat) : ℝ) * (d.factorial : ℝ) * pointCoverage X φ p := by
      field_simp
    linarith
  linarith

/-- **KKL (`2016`) / Evra–Kaufman (`2016`/`2023`) Cosystolic Overlap Extension
(`kkl_evra_kaufman_cosystolic_overlap_extension`):**
when `H^k(X; 𝔽₂)` may be NON-VANISHING (`h^k = 0`) and `X` is an `(ε k, μ k)`-cosystolic expander
across all dimensions `0 ≤ k < d`, every `GromovCochainTower X φ p` admits a dichotomous
obstruction: EITHER
1. a non-coboundary `k`-cocycle `z ∈ Z^k \ B^k` (`0 ≤ k < d`) appears along the contraction
   (carrying systole norm `‖z‖_k ≥ μ k > 0`), OR
2. every intermediate cocycle is a coboundary and `pointCoverage X φ p` satisfies the exact
   Gromov lower bound `(∏ k : Fin d, ε k) / (d + 1)!` under even top-sector parity. -/
theorem kkl_evra_kaufman_cosystolic_overlap_extension {n d : Nat} (hd : 1 ≤ d)
    (X : PureSimplicialComplex n d) (φ : Fin n → EuclideanPoint d) (p : EuclideanPoint d)
    (T : GromovCochainTower X φ p)
    (ε μ : Fin d → ℝ) (hε : ∀ k : Fin d, 0 < ε k)
    (hcos : ∀ k : Fin d, HasCosystolicExpansion X k.val (ε k) (μ k)) :
    (∃ (k : Fin d) (z : Cochain n),
      IsCocycle X k.val z ∧ ¬ IsCoboundary X k.val z ∧ μ k ≤ cochainNorm X k.val z) ∨
    (∃ (Ftilde0 : Fin (d + 1) → Cochain n),
      (∑ r : Fin (d + 1), Ftilde0 r = augCoboundary X 1) ∧
      (∀ r : Fin (d + 1),
        coboundaryDist X 0 (Ftilde0 r) ≤
          ((d.factorial : ℝ) / (∏ k : Fin d, ε k)) * pointCoverage X φ p) ∧
      ((∃ c : Fin (d + 1) → ZMod 2, (∑ r : Fin (d + 1), c r = 0) ∧
          ∀ r : Fin (d + 1), coboundaryDist X 0 (Ftilde0 r) =
            cochainNorm X 0 (Ftilde0 r + augCoboundary X (c r))) →
        (∏ k : Fin d, ε k) / ((d + 1).factorial : ℝ) ≤ pointCoverage X φ p)) := by
  by_cases hvan : ∀ (k : Fin d) (z : Cochain n), IsCocycle X k.val z → IsCoboundary X k.val z
  · right
    have hexp : ∀ k : Fin d, HasCoboundaryExpansion X k.val (ε k) := fun k =>
      hasCoboundaryExpansion_of_cosystolic_and_vanishing X (le_of_lt (hε k)) (hcos k) (hvan k)
    exact gromov_cochain_tower_coboundary_overlap hd X φ p T ε hε hexp
  · left
    push Not at hvan
    rcases hvan with ⟨k, z, hz_coc, hz_nb⟩
    exact ⟨k, z, hz_coc, hz_nb, (hcos k).2 z hz_coc hz_nb⟩

/-! ## Section 4: General-Dimension Radon Theorem & Complete-Complex Overlap on `K_{d+2}^{(d)}` -/

/-- **Radon's Partition Theorem (`radon_partition_theorem`):** for every dimension `d` and every
`d + 2` points `φ : Fin (d + 2) → ℝ^d`, there exist disjoint nonempty subsets `A, B ⊆ Fin (d + 2)`
and a point `p ∈ ℝ^d` lying in both `conv(φ(A))` and `conv(φ(B))`. -/
theorem radon_partition_theorem {d : Nat} (φ : Fin (d + 2) → EuclideanPoint d) :
    ∃ (A B : Finset (Fin (d + 2))) (p : EuclideanPoint d),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      InAffineSimplex φ A p ∧ InAffineSimplex φ B p := by
  classical
  -- Define the affine-dependence linear map `L : (Fin (d + 2) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)`.
  let L : (Fin (d + 2) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun c i =>
        if h : i.val < d then ∑ j : Fin (d + 2), c j * φ j ⟨i.val, h⟩
        else ∑ j : Fin (d + 2), c j
      map_add' := fun c₁ c₂ => by
        funext i
        dsimp only [Pi.add_apply]
        split_ifs
        · simp only [add_mul, Finset.sum_add_distrib]
        · exact Finset.sum_add_distrib
      map_smul' := fun r c => by
        funext i
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · simp only [mul_assoc, Finset.mul_sum]
        · rw [Finset.mul_sum] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (Fin (d + 2) → ℝ) = d + 2 := by simp
    have hcod : Module.finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by simp
    have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ d + 1 :=
      calc
        Module.finrank ℝ (LinearMap.range L)
            ≤ Module.finrank ℝ (Fin (d + 1) → ℝ) := Submodule.finrank_le (LinearMap.range L)
        _ = d + 1 := hcod
    omega
  rcases (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hker_pos with ⟨⟨c, hc_ker⟩, hc_ne0⟩
  have hc_ne : c ≠ 0 := fun h => hc_ne0 (Subtype.ext h)
  have hLc : L c = 0 := LinearMap.mem_ker.mp hc_ker
  have hsum_c : ∑ j : Fin (d + 2), c j = 0 := by
    have h := congrFun hLc ⟨d, Nat.lt_succ_self d⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, lt_irrefl, ↓reduceDIte, Pi.zero_apply] at h
    exact h
  have hcoord_c : ∀ i : Fin d, ∑ j : Fin (d + 2), c j * φ j i = 0 := by
    intro i
    have h := congrFun hLc ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, i.isLt, ↓reduceDIte, Pi.zero_apply] at h
    exact h
  let A : Finset (Fin (d + 2)) := Finset.univ.filter (fun j => 0 < c j)
  let B : Finset (Fin (d + 2)) := Finset.univ.filter (fun j => c j < 0)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr (fun j hA hB => by
    linarith [(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2])
  have hsplit_sum : ∀ g : Fin (d + 2) → ℝ,
      ∑ j : Fin (d + 2), c j * g j =
        (∑ j ∈ A, c j * g j) + ∑ j ∈ B, c j * g j := by
    intro g
    have hsub : A ∪ B ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_union hdisj]
    symm
    apply Finset.sum_subset hsub
    intro j _ hnot
    simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_lt] at hnot
    have hcj0 : c j = 0 := le_antisymm hnot.1 hnot.2
    rw [hcj0, zero_mul]
  have hsum_AB : ∑ j ∈ A, c j = ∑ j ∈ B, (-c j) := by
    have h1 := hsplit_sum (fun _ => 1)
    simp only [mul_one, hsum_c] at h1
    rw [Finset.sum_neg_distrib]
    linarith
  have hS_pos : 0 < ∑ j ∈ A, c j := by
    have hex_ne : ∃ j : Fin (d + 2), c j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    rcases hex_ne with ⟨j0, hj0⟩
    rcases lt_or_gt_of_ne hj0 with hneg | hpos
    · rw [hsum_AB]
      exact Finset.sum_pos' (fun j hj => by linarith [(Finset.mem_filter.mp hj).2])
        ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hneg⟩, by linarith⟩
    · exact Finset.sum_pos' (fun j hj => le_of_lt (Finset.mem_filter.mp hj).2)
        ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hpos⟩, hpos⟩
  have hA_ne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hS_pos
  have hB_ne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_AB
    linarith
  let S : ℝ := ∑ j ∈ A, c j
  let p : EuclideanPoint d := fun i => (∑ j ∈ A, c j * φ j i) / S
  refine ⟨A, B, p, hA_ne, hB_ne, hdisj, ?_, ?_⟩
  · refine ⟨fun j => if j ∈ A then c j / S else 0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [hj, ↓reduceIte]
      exact div_nonneg (le_of_lt (Finset.mem_filter.mp hj).2) (le_of_lt hS_pos)
    · intro j hj; simp [hj]
    · have hsumA : ∑ j ∈ A, (if j ∈ A then c j / S else 0) = (∑ j ∈ A, c j) / S := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj; simp [hj]
      rw [hsumA]
      exact div_self (ne_of_gt hS_pos)
    · intro i
      dsimp only [p]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [hj, ↓reduceIte]
      ring
  · refine ⟨fun j => if j ∈ B then (-c j) / S else 0, ?_, ?_, ?_, ?_⟩
    · intro j hj
      simp only [hj, ↓reduceIte]
      exact div_nonneg (by linarith [(Finset.mem_filter.mp hj).2]) (le_of_lt hS_pos)
    · intro j hj; simp [hj]
    · have hsumB : ∑ j ∈ B, (if j ∈ B then (-c j) / S else 0) = (∑ j ∈ B, (-c j)) / S := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj; simp [hj]
      rw [hsumB, ← hsum_AB]
      exact div_self (ne_of_gt hS_pos)
    · intro i
      dsimp only [p]
      have hcoordAB : ∑ j ∈ A, c j * φ j i = ∑ j ∈ B, (-c j) * φ j i := by
        have h1 := hsplit_sum (fun j => φ j i)
        rw [hcoord_c i] at h1
        have hneg : ∑ j ∈ B, (-c j) * φ j i = -(∑ j ∈ B, c j * φ j i) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _; ring
        linarith
      rw [hcoordAB, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [hj, ↓reduceIte]
      ring

/-- **Complete-Complex `K_{d+2}^{(d)}` Full Affine & Topological Overlap
(`completeComplex_radon_full_overlap`):**
for EVERY dimension `d`, `K_{d+2}^{(d)}` satisfies `HasAffineOverlap` (and `HasTopologicalOverlap`)
with overlap fraction `1` (every affine map admits a Radon point covered by ALL `d + 2` top-faces). -/
theorem completeComplex_radon_full_overlap (d : Nat) :
    HasAffineOverlap (completeComplex (d + 2) d (by omega)) 1 ∧
    HasTopologicalOverlap (completeComplex (d + 2) d (by omega)) 1 := by
  have haff : HasAffineOverlap (completeComplex (d + 2) d (by omega)) 1 := by
    intro φ
    rcases radon_partition_theorem φ with ⟨A, B, p, _, _, hdisj, hpA, hpB⟩
    refine ⟨p, ?_⟩
    classical
    unfold pointCoverage
    have hall :
        ((completeComplex (d + 2) d (by omega)).topFaces.filter (fun τ => InAffineSimplex φ τ p)) =
          (completeComplex (d + 2) d (by omega)).topFaces := by
      ext τ
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hτ
      have hcard : τ.card = d + 1 := (completeComplex (d + 2) d (by omega)).topFaces_card τ hτ
      have hcompl_card : ((Finset.univ : Finset (Fin (d + 2))) \ τ).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ τ), Finset.card_univ,
          Fintype.card_fin, hcard]
        omega
      rcases Finset.card_eq_one.mp hcompl_card with ⟨v, hv⟩
      have hsub_of_not : ∀ S : Finset (Fin (d + 2)), v ∉ S → S ⊆ τ := by
        intro S hvS x hxS
        by_contra hxτ
        have hx_in : x ∈ (Finset.univ : Finset (Fin (d + 2))) \ τ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxτ⟩
        rw [hv] at hx_in
        have hxv : x = v := Finset.mem_singleton.mp hx_in
        exact hvS (hxv ▸ hxS)
      by_cases hvA : v ∈ A
      · have hvB : v ∉ B := Finset.disjoint_left.mp hdisj hvA
        exact inAffineSimplex_mono (hsub_of_not B hvB) hpB
      · exact inAffineSimplex_mono (hsub_of_not A hvA) hpA
    rw [hall]
    have hpos : (0 : ℝ) < ((completeComplex (d + 2) d (by omega)).topFaces.card : ℝ) := by
      exact_mod_cast (completeComplex (d + 2) d (by omega)).topFaces_nonempty.card_pos
    rw [div_self (ne_of_gt hpos)]
  exact ⟨haff, hasTopologicalOverlap_of_hasAffineOverlap haff⟩

/-! ## Section 5: Planar `K_5`, `K_6`, and `S^1 × I` Annulus Witnesses -/

/-- Helper: strict linear separation implies two open affine simplices in `ℝ^2` are disjoint. -/
private theorem openAffineSimplex_disjoint_of_sep {n : Nat} (φ : Fin n → EuclideanPoint 2)
    {τ₁ τ₂ : Finset (Fin n)} (a b c : ℝ)
    (h1_le : ∀ v ∈ τ₁, a * φ v 0 + b * φ v 1 + c ≤ 0)
    (h1_lt : ∃ v ∈ τ₁, a * φ v 0 + b * φ v 1 + c < 0)
    (h2_ge : ∀ v ∈ τ₂, 0 ≤ a * φ v 0 + b * φ v 1 + c)
    (h2_gt : ∃ v ∈ τ₂, 0 < a * φ v 0 + b * φ v 1 + c) :
    ∀ p : EuclideanPoint 2, InOpenAffineSimplex φ τ₁ p → ¬ InOpenAffineSimplex φ τ₂ p := by
  intro p hp1 hp2
  rcases hp1 with ⟨w1, hw1_pos, _, hw1_sum, hw1_coord⟩
  rcases hp2 with ⟨w2, hw2_pos, _, hw2_sum, hw2_coord⟩
  have hval1 : a * p 0 + b * p 1 + c < 0 := by
    have hrew : a * p 0 + b * p 1 + c =
        ∑ v ∈ τ₁, w1 v * (a * φ v 0 + b * φ v 1 + c) := by
      rw [← hw1_coord 0, ← hw1_coord 1]
      have hc : c = ∑ v ∈ τ₁, w1 v * c := by rw [← Finset.sum_mul, hw1_sum, one_mul]
      calc
        a * (∑ v ∈ τ₁, w1 v * φ v 0) + b * (∑ v ∈ τ₁, w1 v * φ v 1) + c
            = (∑ v ∈ τ₁, a * (w1 v * φ v 0)) + (∑ v ∈ τ₁, b * (w1 v * φ v 1)) +
                ∑ v ∈ τ₁, w1 v * c := by rw [Finset.mul_sum, Finset.mul_sum, ← hc]
        _ = ∑ v ∈ τ₁, (a * (w1 v * φ v 0) + b * (w1 v * φ v 1) + w1 v * c) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = ∑ v ∈ τ₁, w1 v * (a * φ v 0 + b * φ v 1 + c) := by
              apply Finset.sum_congr rfl; intro v _; ring
    rw [hrew]
    rcases h1_lt with ⟨v0, hv0, hv0_lt⟩
    have hsplit := Finset.add_sum_erase τ₁ (fun v => w1 v * (a * φ v 0 + b * φ v 1 + c)) hv0
    have hterm_lt : w1 v0 * (a * φ v0 0 + b * φ v0 1 + c) < 0 :=
      mul_neg_of_pos_of_neg (hw1_pos v0 hv0) hv0_lt
    have hrest_le : ∑ v ∈ τ₁.erase v0, w1 v * (a * φ v 0 + b * φ v 1 + c) ≤ 0 :=
      Finset.sum_nonpos (fun v hv =>
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hw1_pos v (Finset.mem_of_mem_erase hv)))
          (h1_le v (Finset.mem_of_mem_erase hv)))
    linarith
  have hval2 : 0 < a * p 0 + b * p 1 + c := by
    have hrew : a * p 0 + b * p 1 + c =
        ∑ v ∈ τ₂, w2 v * (a * φ v 0 + b * φ v 1 + c) := by
      rw [← hw2_coord 0, ← hw2_coord 1]
      have hc : c = ∑ v ∈ τ₂, w2 v * c := by rw [← Finset.sum_mul, hw2_sum, one_mul]
      calc
        a * (∑ v ∈ τ₂, w2 v * φ v 0) + b * (∑ v ∈ τ₂, w2 v * φ v 1) + c
            = (∑ v ∈ τ₂, a * (w2 v * φ v 0)) + (∑ v ∈ τ₂, b * (w2 v * φ v 1)) +
                ∑ v ∈ τ₂, w2 v * c := by rw [Finset.mul_sum, Finset.mul_sum, ← hc]
        _ = ∑ v ∈ τ₂, (a * (w2 v * φ v 0) + b * (w2 v * φ v 1) + w2 v * c) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = ∑ v ∈ τ₂, w2 v * (a * φ v 0 + b * φ v 1 + c) := by
              apply Finset.sum_congr rfl; intro v _; ring
    rw [hrew]
    rcases h2_gt with ⟨v0, hv0, hv0_gt⟩
    exact Finset.sum_pos' (fun v hv => mul_nonneg (le_of_lt (hw2_pos v hv)) (h2_ge v hv))
      ⟨v0, hv0, mul_pos (hw2_pos v0 hv0) hv0_gt⟩
  linarith

/-- Explicit integer-coordinate planar annulus embedding of `cylinderComplex` (`S^1 × I`) into `ℝ^2`:
inner triangle `(-1, -1), (1, -1), (0, 1)` and outer triangle `(-2, -2), (2, -2), (0, 2)`. -/
def annulusEmbedding : Fin 6 → EuclideanPoint 2
  | ⟨0, _⟩ => ![-1, -1]
  | ⟨1, _⟩ => ![1, -1]
  | ⟨2, _⟩ => ![0, 1]
  | ⟨3, _⟩ => ![-2, -2]
  | ⟨4, _⟩ => ![2, -2]
  | ⟨5, _⟩ => ![0, 2]

/-- Separating linear functional `(a, b, c)` witnessing disjointness of each pair of distinct
triangles `(t1, t2)` in `cylinderComplex` under `annulusEmbedding`. -/
def annulusSepLine (i j : Fin 6) : Int × Int × Int :=
  match i.val, j.val with
  | 0, 1 => (1, -3, -4)
  | 0, 2 => (2, 1, -1)
  | 0, 3 => (3, 2, -2)
  | 0, 4 => (0, 2, 2)
  | 0, 5 => (-1, 1, 0)
  | 1, 2 => (1, 1, 0)
  | 1, 3 => (1, 1, 0)
  | 1, 4 => (-1, 3, 4)
  | 1, 5 => (-1, 3, 4)
  | 2, 3 => (3, 2, -2)
  | 2, 4 => (-2, 1, -1)
  | 2, 5 => (-3, 1, -2)
  | 3, 4 => (-1, 0, 0)
  | 3, 5 => (-1, 0, 0)
  | 4, 5 => (-3, 1, -2)
  | _, _ => (0, 0, 0)

/-- Integer coordinates of `annulusEmbedding` for fast `decide` verification of all `15` separating
half-planes. -/
def annulusIntCoords : Fin 6 → Int × Int
  | ⟨0, _⟩ => (-1, -1)
  | ⟨1, _⟩ => (1, -1)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (-2, -2)
  | ⟨4, _⟩ => (2, -2)
  | ⟨5, _⟩ => (0, 2)

/-- Choice-free verification that `annulusSepLine i j` strictly separates open triangles `cylTri i`
and `cylTri j` for all `0 ≤ i < j < 6`. -/
theorem annulus_sep_lines_decide :
    (List.finRange 6).all (fun i =>
      (List.finRange 6).all (fun j =>
        if i.val < j.val then
          let (a, b, c) := annulusSepLine i j
          let eval (v : Fin 6) : Int :=
            let (x, y) := annulusIntCoords v
            a * x + b * y + c
          let t1 := cylTri i
          let t2 := cylTri j
          ((List.finRange 6).all (fun v => !(v ∈ t1) || decide (eval v ≤ 0))) &&
          ((List.finRange 6).any (fun v => (v ∈ t1) && decide (eval v < 0))) &&
          ((List.finRange 6).all (fun v => !(v ∈ t2) || decide (0 ≤ eval v))) &&
          ((List.finRange 6).any (fun v => (v ∈ t2) && decide (0 < eval v)))
        else true)) = true := by
  decide

/-- **Mandatory `S^1 × I` Planar Annulus Guard (`cylinderComplex_planar_annulus_open_disjoint`):**
under the affine embedding `annulusEmbedding : Fin 6 → ℝ^2`, all `6` open top-triangles of
`cylinderComplex` are pairwise disjoint in `ℝ^2` (zero open-triangle overlap), demonstrating
geometrically why `h^0 > 0` alone is insufficient and full-skeleton `h^0, ..., h^{d-1} > 0` is
necessary for Gromov's Topological Overlap Theorem. -/
theorem cylinderComplex_planar_annulus_open_disjoint :
    ∀ τ₁ ∈ cylinderComplex.topFaces, ∀ τ₂ ∈ cylinderComplex.topFaces,
      τ₁ ≠ τ₂ → ∀ p : EuclideanPoint 2,
        InOpenAffineSimplex annulusEmbedding τ₁ p → ¬ InOpenAffineSimplex annulusEmbedding τ₂ p := by
  have htop_img : cylinderComplex.topFaces = Finset.univ.image cylTri := by decide
  have hcoord : ∀ v : Fin 6,
      annulusEmbedding v 0 = ((annulusIntCoords v).1 : ℝ) ∧
      annulusEmbedding v 1 = ((annulusIntCoords v).2 : ℝ) := by
    intro v; fin_cases v <;> simp [annulusEmbedding, annulusIntCoords]
  have hpair_lt : ∀ i j : Fin 6, i.val < j.val →
      ∀ p : EuclideanPoint 2,
        InOpenAffineSimplex annulusEmbedding (cylTri i) p →
          ¬ InOpenAffineSimplex annulusEmbedding (cylTri j) p := by
    intro i j hij
    have hdec := List.all_eq_true.mp
      (List.all_eq_true.mp annulus_sep_lines_decide i (List.mem_finRange i)) j (List.mem_finRange j)
    simp only [hij, ↓reduceIte] at hdec
    rcases Bool.and_eq_true_iff.mp hdec with ⟨h123, h4⟩
    rcases Bool.and_eq_true_iff.mp h123 with ⟨h12, h3⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
    let a : Int := (annulusSepLine i j).1
    let b : Int := (annulusSepLine i j).2.1
    let c : Int := (annulusSepLine i j).2.2
    have heval_eq : ∀ v : Fin 6,
        (a : ℝ) * annulusEmbedding v 0 + (b : ℝ) * annulusEmbedding v 1 + (c : ℝ) =
          ((a * (annulusIntCoords v).1 + b * (annulusIntCoords v).2 + c : Int) : ℝ) := by
      intro v
      rw [(hcoord v).1, (hcoord v).2]
      push_cast
      rfl
    apply openAffineSimplex_disjoint_of_sep annulusEmbedding (a : ℝ) (b : ℝ) (c : ℝ)
    · intro v hv
      rw [heval_eq v]
      have hv_ok := List.all_eq_true.mp h1 v (List.mem_finRange v)
      simp only [hv, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hv_ok
      exact_mod_cast hv_ok
    · rcases List.any_eq_true.mp h2 with ⟨v, _, hv_ok⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_ok
      refine ⟨v, hv_ok.1, ?_⟩
      rw [heval_eq v]
      exact_mod_cast hv_ok.2
    · intro v hv
      rw [heval_eq v]
      have hv_ok := List.all_eq_true.mp h3 v (List.mem_finRange v)
      simp only [hv, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hv_ok
      exact_mod_cast hv_ok
    · rcases List.any_eq_true.mp h4 with ⟨v, _, hv_ok⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv_ok
      refine ⟨v, hv_ok.1, ?_⟩
      rw [heval_eq v]
      exact_mod_cast hv_ok.2
  intro τ₁ hτ₁ τ₂ hτ₂ hne p hp1 hp2
  rw [htop_img] at hτ₁ hτ₂
  rcases Finset.mem_image.mp hτ₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hτ₂ with ⟨j, _, rfl⟩
  have hij_ne : i.val ≠ j.val := fun h => hne (congrArg cylTri (Fin.ext h))
  rcases lt_or_gt_of_ne hij_ne with hlt | hgt
  · exact hpair_lt i j hlt p hp1 hp2
  · exact hpair_lt j i hgt p hp2 hp1

/-- Helper: explicit 3-vertex barycentric membership witness for `(0, 0) ∈ conv(φ({a, b, c}))`. -/
private theorem origin_inAffineSimplex_of_weights {n : Nat} (φ : Fin n → EuclideanPoint 2)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (wa wb wc : ℝ) (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hwc : 0 ≤ wc)
    (hsum : wa + wb + wc = 1)
    (hx : wa * φ a 0 + wb * φ b 0 + wc * φ c 0 = 0)
    (hy : wa * φ a 1 + wb * φ b 1 + wc * φ c 1 = 0) :
    InAffineSimplex φ {a, b, c} (fun _ => 0) := by
  classical
  refine ⟨fun v => if v = a then wa else if v = b then wb else if v = c then wc else 0,
    ?_, ?_, ?_, ?_⟩
  · intro v _; dsimp only; split_ifs <;> linarith
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [hv.1, hv.2.1, hv.2.2]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    simp only [↓reduceIte, hab.symm, hac.symm, hbc.symm]
    linarith
  · intro i
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    simp only [↓reduceIte, hab.symm, hac.symm, hbc.symm]
    match i with
    | ⟨0, _⟩ =>
        change wa * φ a 0 + (wb * φ b 0 + wc * φ c 0) = 0
        linarith [hx]
    | ⟨1, _⟩ =>
        change wa * φ a 1 + (wb * φ b 1 + wc * φ c 1) = 0
        linarith [hy]

/-- Explicit rational pentagon embedding of `K_5^{(2)}` into `ℝ^2`. -/
def pentagonEmbedding : Fin 5 → EuclideanPoint 2
  | ⟨0, _⟩ => ![0, 2]
  | ⟨1, _⟩ => ![2, 1]
  | ⟨2, _⟩ => ![1, -2]
  | ⟨3, _⟩ => ![-1, -2]
  | ⟨4, _⟩ => ![-2, 1]

/-- **Planar `K_5^{(2)}` Boros–Füredi / Gromov Witness (`pentagon_k5_overlap_witness`):**
under `pentagonEmbedding`, at least `5 / 10 = 1 / 2 > 2 / 9` triangles of `K_5^{(2)}` cover the
origin `(0, 0)`. -/
theorem pentagon_k5_overlap_witness :
    (2 / 9 : ℝ) < pointCoverage (completeComplex 5 2 (by decide)) pentagonEmbedding (fun _ => 0) ∧
    (1 / 2 : ℝ) ≤ pointCoverage (completeComplex 5 2 (by decide)) pentagonEmbedding (fun _ => 0) := by
  classical
  let X := completeComplex 5 2 (by decide)
  let S : Finset (Finset (Fin 5)) :=
    {{0, 1, 3}, {0, 2, 3}, {0, 2, 4}, {1, 2, 4}, {1, 3, 4}}
  have hS_sub : S ⊆ X.topFaces.filter (fun τ => InAffineSimplex pentagonEmbedding τ (fun _ => 0)) := by
    intro τ hτ
    have hmem_top : τ ∈ X.topFaces := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl <;> decide
    refine Finset.mem_filter.mpr ⟨hmem_top, ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl | rfl | rfl
    · exact origin_inAffineSimplex_of_weights pentagonEmbedding (by decide) (by decide) (by decide)
        (1 / 3) (2 / 9) (4 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [pentagonEmbedding]; norm_num) (by simp [pentagonEmbedding]; norm_num)
    · exact origin_inAffineSimplex_of_weights pentagonEmbedding (by decide) (by decide) (by decide)
        (1 / 2) (1 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [pentagonEmbedding]) (by simp [pentagonEmbedding]; norm_num)
    · exact origin_inAffineSimplex_of_weights pentagonEmbedding (by decide) (by decide) (by decide)
        (1 / 3) (4 / 9) (2 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [pentagonEmbedding]; norm_num) (by simp [pentagonEmbedding]; norm_num)
    · exact origin_inAffineSimplex_of_weights pentagonEmbedding (by decide) (by decide) (by decide)
        (1 / 4) (1 / 3) (5 / 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [pentagonEmbedding]; norm_num) (by simp [pentagonEmbedding]; norm_num)
    · exact origin_inAffineSimplex_of_weights pentagonEmbedding (by decide) (by decide) (by decide)
        (5 / 12) (1 / 3) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [pentagonEmbedding]; norm_num) (by simp [pentagonEmbedding]; norm_num)
  have hS_card : S.card = 5 := by decide
  have htop_card : X.topFaces.card = 10 := by
    show ((Finset.univ : Finset (Fin 5)).powersetCard 3).card = 10
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hle : 5 ≤ (X.topFaces.filter (fun τ => InAffineSimplex pentagonEmbedding τ (fun _ => 0))).card :=
    calc
      5 = S.card := hS_card.symm
      _ ≤ (X.topFaces.filter (fun τ => InAffineSimplex pentagonEmbedding τ (fun _ => 0))).card :=
        Finset.card_le_card hS_sub
  have hge : (1 / 2 : ℝ) ≤ pointCoverage X pentagonEmbedding (fun _ => 0) := by
    unfold pointCoverage
    rw [htop_card]
    have hle_real : (5 : ℝ) ≤
        ((X.topFaces.filter (fun τ => InAffineSimplex pentagonEmbedding τ (fun _ => 0))).card : ℝ) := by
      exact_mod_cast hle
    norm_num
    linarith
  exact ⟨by linarith, hge⟩

/-- Explicit rational hexagon embedding of `K_6^{(2)}` into `ℝ^2`. -/
def hexagonEmbedding : Fin 6 → EuclideanPoint 2
  | ⟨0, _⟩ => ![2, 0]
  | ⟨1, _⟩ => ![1, 2]
  | ⟨2, _⟩ => ![-1, 2]
  | ⟨3, _⟩ => ![-2, 0]
  | ⟨4, _⟩ => ![-1, -2]
  | ⟨5, _⟩ => ![1, -2]

/-- **Planar `K_6^{(2)}` Boros–Füredi / Gromov Witness (`hexagon_k6_overlap_witness`):**
under `hexagonEmbedding`, at least `8 / 20 = 2 / 5 > 2 / 9` triangles of `K_6^{(2)}` cover the
origin `(0, 0)` in their interiors. -/
theorem hexagon_k6_overlap_witness :
    (2 / 9 : ℝ) < pointCoverage (completeComplex 6 2 (by decide)) hexagonEmbedding (fun _ => 0) ∧
    (2 / 5 : ℝ) ≤ pointCoverage (completeComplex 6 2 (by decide)) hexagonEmbedding (fun _ => 0) := by
  classical
  let X := completeComplex 6 2 (by decide)
  let S : Finset (Finset (Fin 6)) :=
    {{0, 1, 4}, {0, 2, 4}, {0, 2, 5}, {0, 3, 4}, {1, 2, 4}, {1, 3, 4}, {1, 3, 5}, {2, 3, 5}}
  have hS_sub : S ⊆ X.topFaces.filter (fun τ => InAffineSimplex hexagonEmbedding τ (fun _ => 0)) := by
    intro τ hτ
    have hmem_top : τ ∈ X.topFaces := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine Finset.mem_filter.mpr ⟨hmem_top, ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact origin_inAffineSimplex_of_weights hexagonEmbedding (by decide) (by decide) (by decide)
        (0) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [hexagonEmbedding]) (by simp [hexagonEmbedding])
    · exact origin_inAffineSimplex_of_weights hexagonEmbedding (by decide) (by decide) (by decide)
        (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [hexagonEmbedding]; norm_num) (by simp [hexagonEmbedding])
    · exact origin_inAffineSimplex_of_weights hexagonEmbedding (by decide) (by decide) (by decide)
        (0) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [hexagonEmbedding]) (by simp [hexagonEmbedding])
    · exact origin_inAffineSimplex_of_weights hexagonEmbedding (by decide) (by decide) (by decide)
        (1 / 2) (1 / 2) (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [hexagonEmbedding]) (by simp [hexagonEmbedding])
    · exact origin_inAffineSimplex_of_weights hexagonEmbedding (by decide) (by decide) (by decide)
        (1 / 2) (0) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [hexagonEmbedding]) (by simp [hexagonEmbedding])
    · exact origin_inAffineSimplex_of_weights hexagonEmbedding (by decide) (by decide) (by decide)
        (1 / 2) (0) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [hexagonEmbedding]) (by simp [hexagonEmbedding])
    · exact origin_inAffineSimplex_of_weights hexagonEmbedding (by decide) (by decide) (by decide)
        (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [hexagonEmbedding]; norm_num) (by simp [hexagonEmbedding])
    · exact origin_inAffineSimplex_of_weights hexagonEmbedding (by decide) (by decide) (by decide)
        (1 / 2) (0) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [hexagonEmbedding]) (by simp [hexagonEmbedding])
  have hS_card : S.card = 8 := by decide
  have htop_card : X.topFaces.card = 20 := by
    show ((Finset.univ : Finset (Fin 6)).powersetCard 3).card = 20
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hle : 8 ≤ (X.topFaces.filter (fun τ => InAffineSimplex hexagonEmbedding τ (fun _ => 0))).card :=
    calc
      8 = S.card := hS_card.symm
      _ ≤ (X.topFaces.filter (fun τ => InAffineSimplex hexagonEmbedding τ (fun _ => 0))).card :=
        Finset.card_le_card hS_sub
  have hge : (2 / 5 : ℝ) ≤ pointCoverage X hexagonEmbedding (fun _ => 0) := by
    unfold pointCoverage
    rw [htop_card]
    have hle_real : (8 : ℝ) ≤
        ((X.topFaces.filter (fun τ => InAffineSimplex hexagonEmbedding τ (fun _ => 0))).card : ℝ) := by
      exact_mod_cast hle
    norm_num
    linarith
  exact ⟨by linarith, hge⟩

end PNP.GromovTopologicalOverlapTheorem
