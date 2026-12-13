/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import PNP.DeterministicQueryLiftingCore
import PNP.LovettDiscrepancyAndRankCore

/-!
# Bounded-Integral Matrix Rank, Deduplication, Rank-Halving Protocols, and Cleaning

This module develops the linear-algebraic and deterministic communication-protocol foundations for
Sally Dong and Thomas Rothvoss, *Polytopes with Bounded Integral Slack Matrices Have Sub-Exponential
Extension Complexity* (*IPCO* 2024, `doi:10.1007/978-3-031-59835-7_9`, `arXiv:2307.16159`):

1. **Bounded-Integral Matrix Rank (`Section 1`):**
   - Defines `natToRealMat`, `natMatRank`, `subNatMatRank`, and `IsBoundedIntegralOn`, proving
     `subNatMatRank_univ`, `subNatMatRank_mono`, `subNatMatRank_transpose`, and
     `subNatMatRank_eq_zero_iff`.
2. **Rank Halving & `(Δ + 1)^r` Row/Column Deduplication (`Section 2`):**
   - Proves tight monochromatic sub-rectangle rank halving `subNatMatRank_mono_rect_sum_le`
     (`rank(A', B) + rank(A, B') ≤ rank(A, B) + 1`, and `+ 0` when `v = 0`) via rank-nullity,
     together with the paper's `+ 3` corollary (`lemma5_rank_halving_plus_three`).
   - Proves Lemma 6 (`lemma6_dedup_rows_cols_bounded`): any `{0, ..., Δ}`-valued submatrix of
     rank `r` has at most `(Δ + 1) ^ r` distinct rows and `(Δ + 1) ^ r` distinct columns.
3. **Basis-Column Base Protocol & Repaired Rank-Halving Protocol (`Section 3`):**
   - Constructs a direct basis-column protocol `detComm_bounded_of_subMatRank_le` costing `0` bits
     when `r = 0` or `Δ = 0` and at most `(r + 1) * Nat.clog 2 (Δ + 1)` bits generally (repairing
     the `r ≤ 5` base case where the paper's `(r + 3) / 2` recursion stalls at `r = 3`).
   - Proves both the tight Nisan–Wigderson rank-halving protocol theorem for bounded-integral
     matrices (`nisan_wigderson_bounded_protocol`, preserving the `O(√r · log r)` communication
     budget without extra `log r` loss) and the explicit `r ≥ 6` shifted-halving protocol under
     `+ 3` rank decay (`defect1_shifted_halving_protocol`).
4. **Almost-Monochromatic Cleanup (`Section 4`):**
   - Proves Lemma 7 (`lemma7_mono_of_almost_mono`): every `(1 - 1/(16r))`-monochromatic submatrix
     of rank `≤ r` (`r ≥ 1`) contains a strictly monochromatic rectangle of density at least `1/8`.
-/

set_option autoImplicit false

namespace PNP.BoundedSlackRankAndProtocolCore

open scoped BigOperators
open Matrix
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.LovettDiscrepancyAndRankCore (detProtoComap detProtoComap_eval detProtoComap_ccCost
  matrix_rank_add_le matrix_rank_neg matrix_rank_allOnes_le_one)

/-! ## Section 1: Bounded-Integral Matrix Rank and Submatrix Monotonicity -/

/-- Real-valued matrix induced by a natural-number matrix `M : X → Y → Nat`. -/
def natToRealMat {X Y : Type*} (M : X → Y → Nat) : Matrix X Y ℝ :=
  Matrix.of fun x y => (M x y : ℝ)

/-- Real matrix rank of a natural-number matrix `M : X → Y → Nat`. -/
noncomputable def natMatRank {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Nat) : Nat :=
  (natToRealMat M).rank

/-- Real rank of the submatrix of `M : X → Y → Nat` restricted to `A × B`. -/
noncomputable def subNatMatRank {X Y : Type*} (M : X → Y → Nat)
    (A : Finset X) (B : Finset Y) : Nat :=
  ((natToRealMat M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)).rank

/-- Bounded integrality predicate: all entries of `M` on `A × B` lie in `{0, ..., Δ}`. -/
def IsBoundedIntegralOn {X Y : Type*} (M : X → Y → Nat) (Δ : Nat)
    (A : Finset X) (B : Finset Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, M x y ≤ Δ

/-- `IsBoundedIntegralOn` is hereditary under passing to subsets `A' ⊆ A`, `B' ⊆ B`. -/
theorem isBoundedIntegralOn_mono {X Y : Type*} {M : X → Y → Nat} {Δ : Nat}
    {A' A : Finset X} {B' B : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (h : IsBoundedIntegralOn M Δ A B) : IsBoundedIntegralOn M Δ A' B' :=
  fun x hx y hy => h x (hA hx) y (hB hy)

/-- `subNatMatRank` agrees with `natMatRank` on `Finset.univ × Finset.univ`. -/
theorem subNatMatRank_univ {X Y : Type*} [Fintype X] [Fintype Y] (M : X → Y → Nat) :
    subNatMatRank M Finset.univ Finset.univ = natMatRank M := by
  classical
  let eX : (Finset.univ : Finset X) ≃ X := Equiv.subtypeUnivEquiv Finset.mem_univ
  let eY : (Finset.univ : Finset Y) ≃ Y := Equiv.subtypeUnivEquiv Finset.mem_univ
  have h1 : ((natToRealMat M).submatrix (Subtype.val : Finset.univ → X)
      (Subtype.val : Finset.univ → Y)) = (natToRealMat M).submatrix eX eY := by
    ext x y; rfl
  unfold subNatMatRank natMatRank
  rw [h1]
  refine le_antisymm (Matrix.rank_submatrix_le _ _ _) ?_
  have hback : ((natToRealMat M).submatrix eX eY).submatrix eX.symm eY.symm =
      natToRealMat M := by
    ext x y; simp
  conv_lhs => rw [← hback]
  exact Matrix.rank_submatrix_le _ _ _

/-- `subNatMatRank` is monotone under inclusion `A' ⊆ A` and `B' ⊆ B`. -/
theorem subNatMatRank_mono {X Y : Type*} (M : X → Y → Nat)
    {A' A : Finset X} {B' B : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    subNatMatRank M A' B' ≤ subNatMatRank M A B := by
  let fA : A' → A := fun x => ⟨x.1, hA x.2⟩
  let fB : B' → B := fun y => ⟨y.1, hB y.2⟩
  have hsub : ((natToRealMat M).submatrix (Subtype.val : A' → X) (Subtype.val : B' → Y)) =
      (((natToRealMat M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)).submatrix
        fA fB) := by
    ext x y; rfl
  unfold subNatMatRank
  rw [hsub]
  exact Matrix.rank_submatrix_le _ fA fB

/-- Transposing `M` preserves `subNatMatRank`. -/
theorem subNatMatRank_transpose {X Y : Type*} (M : X → Y → Nat)
    (A : Finset X) (B : Finset Y) :
    subNatMatRank (fun y x => M x y) B A = subNatMatRank M A B := by
  unfold subNatMatRank
  have heq : (natToRealMat fun y x => M x y).submatrix
      (Subtype.val : B → Y) (Subtype.val : A → X) =
      ((natToRealMat M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y))ᵀ := by
    ext y x; rfl
  rw [heq, Matrix.rank_transpose]

/-- Characterization of rank-`0` submatrices: `subNatMatRank M A B = 0` iff `M` vanishes on
`A × B`. -/
theorem subNatMatRank_eq_zero_iff {X Y : Type*} (M : X → Y → Nat)
    (A : Finset X) (B : Finset Y) :
    subNatMatRank M A B = 0 ↔ ∀ x ∈ A, ∀ y ∈ B, M x y = 0 := by
  classical
  unfold subNatMatRank
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h x hx y hy
    have h0 : ((natToRealMat M).submatrix (Subtype.val : A → X)
        (Subtype.val : B → Y)).mulVec (Pi.single ⟨y, hy⟩ 1) ⟨x, hx⟩ = 0 := by
      have := congrFun
        (congrArg (fun f : (B → ℝ) →ₗ[ℝ] (A → ℝ) => f (Pi.single ⟨y, hy⟩ 1)) h) ⟨x, hx⟩
      simpa using this
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, natToRealMat, Matrix.of_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h0
    exact Nat.cast_eq_zero.mp h0
  · intro h
    ext v ⟨x, hx⟩
    dsimp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      natToRealMat, Matrix.of_apply, LinearMap.zero_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun ⟨y, hy⟩ _ => ?_
    simp [h x hx y hy]

/-! ## Section 2: Lemma 5 Rank Halving & Lemma 6 `(Δ + 1)^r` Row/Column Deduplication -/

/-- **Tight Monochromatic Sub-Rectangle Rank Halving:**
If `A' ⊆ A` and `B' ⊆ B` are nonempty and `M` takes constant value `v : Nat` on `A' × B'`, then
`subNatMatRank M A' B + subNatMatRank M A B' ≤ subNatMatRank M A B + if v = 0 then 0 else 1`. -/
theorem subNatMatRank_mono_rect_sum_le {X Y : Type*} (M : X → Y → Nat)
    {A' A : Finset X} {B' B : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hAne : A'.Nonempty) (_hBne : B'.Nonempty) {v : Nat}
    (hmono : ∀ x ∈ A', ∀ y ∈ B', M x y = v) :
    subNatMatRank M A' B + subNatMatRank M A B' ≤
      subNatMatRank M A B + if v = 0 then 0 else 1 := by
  classical
  let SA := (natToRealMat M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
  let SA' := (natToRealMat M).submatrix (Subtype.val : A' → X) (Subtype.val : B → Y)
  let SB' := (natToRealMat M).submatrix (Subtype.val : A → X) (Subtype.val : B' → Y)
  let W : Submodule ℝ (B → ℝ) := Submodule.span ℝ (Set.range SA.row)
  let W₁ : Submodule ℝ (B → ℝ) := Submodule.span ℝ (Set.range SA'.row)
  let W₂ : Submodule ℝ (B' → ℝ) := Submodule.span ℝ (Set.range SB'.row)
  let π : (B → ℝ) →ₗ[ℝ] (B' → ℝ) :=
    { toFun := fun f y => f ⟨y.1, hB y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hW_dim : Module.finrank ℝ W = subNatMatRank M A B := (Matrix.rank_eq_finrank_span_row SA).symm
  have hW₁_dim : Module.finrank ℝ W₁ = subNatMatRank M A' B :=
    (Matrix.rank_eq_finrank_span_row SA').symm
  have hW₂_dim : Module.finrank ℝ W₂ = subNatMatRank M A B' :=
    (Matrix.rank_eq_finrank_span_row SB').symm
  have hW₁_le_W : W₁ ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨x, hA hx⟩, rfl⟩
  have hmap_W : W.map π = W₂ := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨SA.row x, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict W)
  have hrange_eq : LinearMap.range (π.domRestrict W) = W₂ := by
    rw [← hmap_W]
    ext f
    simp [Submodule.mem_map]
  have hker_iso : Module.finrank ℝ (LinearMap.ker (π.domRestrict W)) =
      Module.finrank ℝ (W ⊓ LinearMap.ker π : Submodule ℝ (B → ℝ)) := by
    let e : LinearMap.ker (π.domRestrict W) ≃ₗ[ℝ]
        (W ⊓ LinearMap.ker π : Submodule ℝ (B → ℝ)) :=
      { toFun := fun f => ⟨f.1.1, f.1.2, f.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨⟨f.1, f.2.1⟩, f.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [hrange_eq, hW₂_dim, hker_iso] at hrn
  by_cases hv : v = 0
  · subst hv
    have hW₁_ker : W₁ ≤ LinearMap.ker π := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      ext ⟨y, hy⟩
      simp [π, SA', natToRealMat, hmono x hx y hy]
    have hker_lb : subNatMatRank M A' B ≤
        Module.finrank ℝ (W ⊓ LinearMap.ker π : Submodule ℝ (B → ℝ)) := by
      rw [← hW₁_dim]
      exact Submodule.finrank_mono (le_inf hW₁_le_W hW₁_ker)
    simp only [↓reduceIte, Nat.add_zero]
    omega
  · obtain ⟨x₀, hx₀⟩ := hAne
    let W' : Submodule ℝ (B → ℝ) :=
      Submodule.span ℝ (Set.range fun x : A' => SA'.row x - SA'.row ⟨x₀, hx₀⟩)
    have hW'_le_W : W' ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨x, hA hx⟩, rfl⟩)
        (Submodule.subset_span ⟨⟨x₀, hA hx₀⟩, rfl⟩)
    have hW'_ker : W' ≤ LinearMap.ker π := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      ext ⟨y, hy⟩
      simp [π, SA', natToRealMat, hmono x hx y hy, hmono x₀ hx₀ y hy]
    have hW₁_sub : W₁ ≤ W' ⊔ Submodule.span ℝ {SA'.row ⟨x₀, hx₀⟩} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      have heq : SA'.row x = (SA'.row x - SA'.row ⟨x₀, hx₀⟩) + SA'.row ⟨x₀, hx₀⟩ := by
        abel
      rw [heq]
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨x, rfl⟩)
        (Submodule.subset_span (Set.mem_singleton _))
    have hdim_sup : Module.finrank ℝ W₁ ≤ Module.finrank ℝ W' + 1 := by
      have hmono_w : Module.finrank ℝ W₁ ≤
          Module.finrank ℝ (W' ⊔ Submodule.span ℝ {SA'.row ⟨x₀, hx₀⟩} : Submodule ℝ (B → ℝ)) :=
        Submodule.finrank_mono hW₁_sub
      have hadd_w := Submodule.finrank_sup_add_finrank_inf_eq W'
        (Submodule.span ℝ {SA'.row ⟨x₀, hx₀⟩})
      have h1 : Module.finrank ℝ (Submodule.span ℝ {SA'.row ⟨x₀, hx₀⟩}) ≤ 1 := by
        by_cases h0 : SA'.row ⟨x₀, hx₀⟩ = 0
        · rw [h0, Set.singleton_zero, Submodule.span_zero]; simp
        · rw [finrank_span_singleton h0]
      omega
    have hker_lb : subNatMatRank M A' B ≤
        Module.finrank ℝ (W ⊓ LinearMap.ker π : Submodule ℝ (B → ℝ)) + 1 := by
      rw [← hW₁_dim]
      exact hdim_sup.trans
        (Nat.add_le_add_right (Submodule.finrank_mono (le_inf hW'_le_W hW'_ker)) 1)
    simp only [hv, ↓reduceIte]
    omega

/-- **Lemma 5 (Dong–Rothvoss, `+ 3` Rank-Halving Form):**
If `A' ⊆ A` and `B' ⊆ B` are nonempty and `M` is constant on `A' × B'`, then
`subNatMatRank M A' B + subNatMatRank M A B' ≤ subNatMatRank M A B + 3`. -/
theorem lemma5_rank_halving_plus_three {X Y : Type*} (M : X → Y → Nat)
    {A' A : Finset X} {B' B : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hAne : A'.Nonempty) (hBne : B'.Nonempty) {v : Nat}
    (hmono : ∀ x ∈ A', ∀ y ∈ B', M x y = v) :
    subNatMatRank M A' B + subNatMatRank M A B' ≤ subNatMatRank M A B + 3 := by
  have h := subNatMatRank_mono_rect_sum_le M hA hB hAne hBne hmono
  split_ifs at h <;> omega

/-- Tight rank-halving branch (`≤ (r + 1) / 2`) for any nonempty monochromatic rectangle. -/
theorem mono_rect_halves_natRank {X Y : Type*} (M : X → Y → Nat)
    {A' A : Finset X} {B' B : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hAne : A'.Nonempty) (hBne : B'.Nonempty) {v : Nat}
    (hmono : ∀ x ∈ A', ∀ y ∈ B', M x y = v) :
    subNatMatRank M A' B ≤ (subNatMatRank M A B + 1) / 2 ∨
      subNatMatRank M A B' ≤ (subNatMatRank M A B + 1) / 2 := by
  have hsum := subNatMatRank_mono_rect_sum_le M hA hB hAne hBne hmono
  split_ifs at hsum <;> omega

/-- Arithmetic check for the repaired Lemma 5 recurrence: for all `r ≥ 6`, `(r + 3) / 2` strictly
decreases (`< r`), satisfies shifted halving `(r + 3) / 2 - 3 ≤ (r - 3) / 2`, and obeys
`(r + 3) / 2 ≤ 3 * r / 4`. -/
theorem lemma5_shifted_halving_arith (r : Nat) (hr : 6 ≤ r) :
    (r + 3) / 2 < r ∧ (r + 3) / 2 - 3 ≤ (r - 3) / 2 ∧ (r + 3) / 2 ≤ (3 * r) / 4 := by
  omega

/-- Row deduplication (`Lemma 6`, row half): any `{0, ..., Δ}`-valued submatrix `A × B` contains a
subset `A₀ ⊆ A` of at most `(Δ + 1) ^ subNatMatRank M A B` rows representing every row of `A`. -/
theorem dedup_rows_bounded {X Y : Type*} (M : X → Y → Nat) (Δ : Nat)
    (A : Finset X) (B : Finset Y) (hbd : IsBoundedIntegralOn M Δ A B) :
    ∃ (A₀ : Finset X) (repA : X → X),
      A₀ ⊆ A ∧
      (∀ x ∈ A, repA x ∈ A₀ ∧ ∀ y ∈ B, M (repA x) y = M x y) ∧
      A₀.card ≤ (Δ + 1) ^ subNatMatRank M A B := by
  classical
  let rowSig : A → (B → Nat) := fun x y => M x.1 y.1
  let imgSig : Finset (B → Nat) := Finset.univ.image rowSig
  have hex_rep : ∀ s ∈ imgSig, ∃ x ∈ A, ∀ y : B, M x y.1 = s y := by
    intro s hs
    obtain ⟨x, _, hxs⟩ := Finset.mem_image.mp hs
    refine ⟨x.1, x.2, fun y => ?_⟩
    exact congrFun hxs y
  choose pick hpickA hpickEq using hex_rep
  let A₀ : Finset X := imgSig.attach.image fun s => pick s.1 s.2
  have hA₀_sub : A₀ ⊆ A := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact hpickA s.1 s.2
  let repA : X → X := fun x =>
    if hx : x ∈ A then
      pick (rowSig ⟨x, hx⟩) (Finset.mem_image_of_mem rowSig (Finset.mem_univ _))
    else x
  have hrep_prop : ∀ x ∈ A, repA x ∈ A₀ ∧ ∀ y ∈ B, M (repA x) y = M x y := by
    intro x hx
    simp only [repA, hx, ↓reduceDIte]
    set sig := rowSig ⟨x, hx⟩
    have hmem : sig ∈ imgSig := Finset.mem_image_of_mem rowSig (Finset.mem_univ _)
    refine ⟨Finset.mem_image.mpr ⟨⟨sig, hmem⟩, Finset.mem_attach _ _, rfl⟩, fun y hy => ?_⟩
    exact hpickEq sig hmem ⟨y, hy⟩
  let S := (natToRealMat M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
  obtain ⟨κ, colIdx, hinj, hspan, hli⟩ := exists_linearIndependent' ℝ (fun j : B => S.col j)
  have hfin_κ : Finite κ := Finite.of_injective colIdx hinj
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_κ : Fintype.card κ = subNatMatRank M A B := by
    have hdim := (finrank_span_eq_card hli).symm
    have hsp : Submodule.span ℝ (Set.range (S.col ∘ colIdx)) =
        Submodule.span ℝ (Set.range S.col) := hspan
    have hrk : subNatMatRank M A B = Module.finrank ℝ (Submodule.span ℝ (Set.range S.col)) :=
      Matrix.rank_eq_finrank_span_cols S
    rw [hrk, ← hsp]
    exact hdim
  have hsig_le : ∀ s : imgSig, ∀ k : κ, s.1 (colIdx k) < Δ + 1 := by
    intro s k
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp s.2
    rw [← hx]
    exact Nat.lt_succ_of_le (hbd x.1 x.2 (colIdx k).1 (colIdx k).2)
  let proj : imgSig → (κ → Fin (Δ + 1)) := fun s k => ⟨s.1 (colIdx k), hsig_le s k⟩
  have hproj_inj : Function.Injective proj := by
    intro s₁ s₂ heq
    apply Subtype.ext
    ext ⟨y, hy⟩
    obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp s₁.2
    obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp s₂.2
    have hcol_mem : S.col ⟨y, hy⟩ ∈ Submodule.span ℝ (Set.range (S.col ∘ colIdx)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hcol_mem
    have h1 := congrFun hc x₁
    have h2 := congrFun hc x₂
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, Matrix.col_apply] at h1 h2
    have hagree : ∀ k ∈ c.support, S x₁ (colIdx k) = S x₂ (colIdx k) := by
      intro k _
      have hk := congrArg Fin.val (congrFun heq k)
      dsimp only [proj] at hk
      rw [← hx₁, ← hx₂] at hk
      simp only [rowSig] at hk
      simp only [S, natToRealMat, Matrix.submatrix_apply, Matrix.of_apply, hk]
    have hsum_eq : (∑ k ∈ c.support, c k * S x₁ (colIdx k)) =
        ∑ k ∈ c.support, c k * S x₂ (colIdx k) :=
      Finset.sum_congr rfl fun k hk => by rw [hagree k hk]
    have hS_eq : S x₁ ⟨y, hy⟩ = S x₂ ⟨y, hy⟩ := by rw [← h1, ← h2, hsum_eq]
    simp only [S, natToRealMat, Matrix.submatrix_apply, Matrix.of_apply] at hS_eq
    rw [← hx₁, ← hx₂]
    exact Nat.cast_injective hS_eq
  have hcard_img : imgSig.card ≤ (Δ + 1) ^ subNatMatRank M A B := by
    calc imgSig.card
        = Fintype.card imgSig := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (κ → Fin (Δ + 1)) := Fintype.card_le_of_injective proj hproj_inj
      _ = (Δ + 1) ^ Fintype.card κ := by simp [Fintype.card_fin]
      _ = (Δ + 1) ^ subNatMatRank M A B := by rw [hcard_κ]
  have hcard_A₀ : A₀.card ≤ imgSig.card :=
    (Finset.card_image_le).trans (by simp)
  exact ⟨A₀, repA, hA₀_sub, hrep_prop, hcard_A₀.trans hcard_img⟩

/-- **Lemma 6 (`lemma6_dedup_rows_cols_bounded`):**
Any `{0, ..., Δ}`-valued submatrix `A × B` of rank `r` deduplicates to `A₀ × B₀` with
`A₀.card ≤ (Δ + 1) ^ r` and `B₀.card ≤ (Δ + 1) ^ r`. -/
theorem lemma6_dedup_rows_cols_bounded {X Y : Type*} (M : X → Y → Nat) (Δ : Nat)
    (A : Finset X) (B : Finset Y) (hbd : IsBoundedIntegralOn M Δ A B) :
    ∃ (A₀ : Finset X) (B₀ : Finset Y) (repA : X → X) (repB : Y → Y),
      A₀ ⊆ A ∧ B₀ ⊆ B ∧
      (∀ x ∈ A, repA x ∈ A₀) ∧ (∀ y ∈ B, repB y ∈ B₀) ∧
      (∀ x ∈ A, ∀ y ∈ B, M (repA x) (repB y) = M x y) ∧
      A₀.card ≤ (Δ + 1) ^ subNatMatRank M A B ∧
      B₀.card ≤ (Δ + 1) ^ subNatMatRank M A B := by
  obtain ⟨A₀, repA, hA₀_sub, hA₀_prop, hA₀_card⟩ := dedup_rows_bounded M Δ A B hbd
  have hbdT : IsBoundedIntegralOn (fun y x => M x y) Δ B A := fun y hy x hx => hbd x hx y hy
  obtain ⟨B₀, repB, hB₀_sub, hB₀_prop, hB₀_card⟩ :=
    dedup_rows_bounded (fun y x => M x y) Δ B A hbdT
  rw [subNatMatRank_transpose] at hB₀_card
  refine ⟨A₀, B₀, repA, repB, hA₀_sub, hB₀_sub, fun x hx => (hA₀_prop x hx).1,
    fun y hy => (hB₀_prop y hy).1, fun x hx y hy => ?_, hA₀_card, hB₀_card⟩
  have h1 := (hA₀_prop x hx).2 (repB y) (hB₀_sub (hB₀_prop y hy).1)
  have h2 := (hB₀_prop y hy).2 x hx
  exact h1.trans h2

/-! ## Section 3: Direct Basis-Column Base Protocol & Repaired Rank-Halving Protocol -/

private def aliceSendBitsNat {X Y α : Type} (f : X → Nat) :
    Nat → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, leaf => leaf 0
  | j + 1, leaf =>
      .alice (fun x => Nat.testBit (f x) j)
        (aliceSendBitsNat f j leaf)
        (aliceSendBitsNat f j (fun low => leaf (2 ^ j + low)))

private theorem aliceSendBitsNat_eval {X Y α : Type} (f : X → Nat) (x : X) (y : Y) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α),
      (aliceSendBitsNat f j leaf).eval x y = (leaf (f x % 2 ^ j)).eval x y
  | 0, leaf => by simp [aliceSendBitsNat, Nat.mod_one]
  | j + 1, leaf => by
      dsimp only [aliceSendBitsNat, DetCommProtocol.eval]
      have hdiv : (f x / 2 ^ j) % 2 = if Nat.testBit (f x) j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hmod : (f x / 2 ^ j) % 2 == 1 with
        | true => simp [eq_of_beq hmod]
        | false =>
            have h2 : (f x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hne : (f x / 2 ^ j) % 2 ≠ 1 := fun h => by
              have : (((f x / 2 ^ j) % 2 == 1) = true) := beq_iff_eq.mpr h
              rw [this] at hmod; cases hmod
            have h0 : (f x / 2 ^ j) % 2 = 0 := by omega
            simp [h0]
      have hsplit : f x % 2 ^ (j + 1) =
          f x % 2 ^ j + 2 ^ j * ((f x / 2 ^ j) % 2) := by
        have hdm := (Nat.div_add_mod (f x % 2 ^ (j + 1)) (2 ^ j)).symm
        have hmod : (f x % 2 ^ (j + 1)) % 2 ^ j = f x % 2 ^ j := by
          rw [Nat.pow_succ]; exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
        have hdiv' : (f x % 2 ^ (j + 1)) / 2 ^ j = (f x / 2 ^ j) % 2 := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self (f x) (2 ^ j) 2
        rw [hdiv', hmod, Nat.add_comm (2 ^ j * (f x / 2 ^ j % 2))] at hdm
        exact hdm
      by_cases htb : Nat.testBit (f x) j = true
      · simp only [htb, ↓reduceIte]
        rw [aliceSendBitsNat_eval f x y j (fun low => leaf (2 ^ j + low))]
        rw [htb] at hdiv; simp only [↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_one] at hsplit; rw [hsplit, Nat.add_comm]
      · have htbf : Nat.testBit (f x) j = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendBitsNat_eval f x y j leaf]
        rw [htbf] at hdiv; simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_zero] at hsplit; rw [hsplit, Nat.add_zero]

private theorem aliceSendBitsNat_ccCost_le {X Y α : Type} (f : X → Nat) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α) (d : Nat),
      (∀ k, (leaf k).ccCost ≤ d) → (aliceSendBitsNat f j leaf).ccCost ≤ d + j
  | 0, leaf, d, h => h 0
  | j + 1, leaf, d, h => by
      dsimp only [aliceSendBitsNat, DetCommProtocol.ccCost]
      have hL := aliceSendBitsNat_ccCost_le f j leaf d h
      have hR := aliceSendBitsNat_ccCost_le f j (fun low => leaf (2 ^ j + low)) d
        fun k => h (2 ^ j + k)
      omega

private def bobSendBitsNat {X Y α : Type} (g : Y → Nat) :
    Nat → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, leaf => leaf 0
  | j + 1, leaf =>
      .bob (fun y => Nat.testBit (g y) j)
        (bobSendBitsNat g j leaf)
        (bobSendBitsNat g j (fun low => leaf (2 ^ j + low)))

private theorem bobSendBitsNat_eval {X Y α : Type} (g : Y → Nat) (x : X) (y : Y) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α),
      (bobSendBitsNat g j leaf).eval x y = (leaf (g y % 2 ^ j)).eval x y
  | 0, leaf => by simp [bobSendBitsNat, Nat.mod_one]
  | j + 1, leaf => by
      dsimp only [bobSendBitsNat, DetCommProtocol.eval]
      have hdiv : (g y / 2 ^ j) % 2 = if Nat.testBit (g y) j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hmod : (g y / 2 ^ j) % 2 == 1 with
        | true => simp [eq_of_beq hmod]
        | false =>
            have h2 : (g y / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hne : (g y / 2 ^ j) % 2 ≠ 1 := fun h => by
              have : (((g y / 2 ^ j) % 2 == 1) = true) := beq_iff_eq.mpr h
              rw [this] at hmod; cases hmod
            have h0 : (g y / 2 ^ j) % 2 = 0 := by omega
            simp [h0]
      have hsplit : g y % 2 ^ (j + 1) =
          g y % 2 ^ j + 2 ^ j * ((g y / 2 ^ j) % 2) := by
        have hdm := (Nat.div_add_mod (g y % 2 ^ (j + 1)) (2 ^ j)).symm
        have hmod : (g y % 2 ^ (j + 1)) % 2 ^ j = g y % 2 ^ j := by
          rw [Nat.pow_succ]; exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
        have hdiv' : (g y % 2 ^ (j + 1)) / 2 ^ j = (g y / 2 ^ j) % 2 := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self (g y) (2 ^ j) 2
        rw [hdiv', hmod, Nat.add_comm (2 ^ j * (g y / 2 ^ j % 2))] at hdm
        exact hdm
      by_cases htb : Nat.testBit (g y) j = true
      · simp only [htb, ↓reduceIte]
        rw [bobSendBitsNat_eval g x y j (fun low => leaf (2 ^ j + low))]
        rw [htb] at hdiv; simp only [↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_one] at hsplit; rw [hsplit, Nat.add_comm]
      · have htbf : Nat.testBit (g y) j = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [bobSendBitsNat_eval g x y j leaf]
        rw [htbf] at hdiv; simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_zero] at hsplit; rw [hsplit, Nat.add_zero]

private theorem bobSendBitsNat_ccCost_le {X Y α : Type} (g : Y → Nat) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α) (d : Nat),
      (∀ k, (leaf k).ccCost ≤ d) → (bobSendBitsNat g j leaf).ccCost ≤ d + j
  | 0, leaf, d, h => h 0
  | j + 1, leaf, d, h => by
      dsimp only [bobSendBitsNat, DetCommProtocol.ccCost]
      have hL := bobSendBitsNat_ccCost_le g j leaf d h
      have hR := bobSendBitsNat_ccCost_le g j (fun low => leaf (2 ^ j + low)) d
        fun k => h (2 ^ j + k)
      omega

private def encodeTuple (b : Nat) : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f 0 + 2 ^ b * encodeTuple b k (Fin.tail f)

private theorem encodeTuple_lt (b : Nat) :
    ∀ (k : Nat) (f : Fin k → Nat), (∀ i, f i < 2 ^ b) → encodeTuple b k f < 2 ^ (k * b)
  | 0, _, _ => by simp [encodeTuple]
  | k + 1, f, hf => by
      have h0 : f 0 < 2 ^ b := hf 0
      have htail : encodeTuple b k (Fin.tail f) < 2 ^ (k * b) :=
        encodeTuple_lt b k (Fin.tail f) fun i => hf i.succ
      have hb_pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
      have hmul : 2 ^ b * encodeTuple b k (Fin.tail f) + 2 ^ b ≤ 2 ^ b * 2 ^ (k * b) := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ htail
      have hexp : 2 ^ b * 2 ^ (k * b) = 2 ^ ((k + 1) * b) := by
        rw [← pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm b]
      dsimp only [encodeTuple]
      omega

private theorem encodeTuple_inj (b : Nat) :
    ∀ (k : Nat) (f g : Fin k → Nat),
      (∀ i, f i < 2 ^ b) → (∀ i, g i < 2 ^ b) →
      encodeTuple b k f = encodeTuple b k g → f = g
  | 0, f, g, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, f, g, hf, hg, heq => by
      have hb_pos : 0 < 2 ^ b := Nat.pow_pos (by decide)
      dsimp only [encodeTuple] at heq
      have hmod := congrArg (· % 2 ^ b) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hmod
      have hdiv := congrArg (· / 2 ^ b) heq
      rw [Nat.add_mul_div_left _ _ hb_pos, Nat.add_mul_div_left _ _ hb_pos,
        Nat.div_eq_of_lt (hf 0), Nat.div_eq_of_lt (hg 0), Nat.zero_add, Nat.zero_add] at hdiv
      have htail : Fin.tail f = Fin.tail g :=
        encodeTuple_inj b k (Fin.tail f) (Fin.tail g) (fun i => hf i.succ)
          (fun i => hg i.succ) hdiv
      ext i
      refine Fin.cases hmod (fun j => congrFun htail j) i

/-- **Direct Basis-Column Protocol (`detComm_bounded_of_subMatRank_le`):**
If `M` takes values in `{0, ..., Δ}` on `A × B` and `subNatMatRank M A B ≤ s`, then `M` has a
deterministic protocol on `A × B` of cost `0` when `s = 0` or `Δ = 0`, and at most
`(s + 1) * Nat.clog 2 (Δ + 1)` bits in general. -/
theorem detComm_bounded_of_subMatRank_le {X Y : Type} (M : X → Y → Nat) (Δ s : Nat)
    (A : Finset X) (B : Finset Y) (hbd : IsBoundedIntegralOn M Δ A B)
    (hr : subNatMatRank M A B ≤ s) :
    ∃ π : DetCommProtocol X Y Nat,
      π.ccCost ≤ (if s = 0 then 0 else (s + 1) * Nat.clog 2 (Δ + 1)) ∧
      ∀ x ∈ A, ∀ y ∈ B, π.eval x y = M x y := by
  classical
  by_cases hΔ0 : Δ = 0
  · refine ⟨.leaf 0, by simp [DetCommProtocol.ccCost], fun x hx y hy => ?_⟩
    have hle := hbd x hx y hy
    have h0 : M x y = 0 := Nat.le_zero.mp (by omega)
    simp [DetCommProtocol.eval, h0]
  · by_cases hr0 : subNatMatRank M A B = 0
    · have hz := (subNatMatRank_eq_zero_iff M A B).mp hr0
      refine ⟨.leaf 0, by simp [DetCommProtocol.ccCost], fun x hx y hy => (hz x hx y hy).symm⟩
    · have hs_ne : s ≠ 0 := by omega
      let b : Nat := Nat.clog 2 (Δ + 1)
      have hb_lt : Δ + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide) (Δ + 1)
      let S := (natToRealMat M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
      obtain ⟨κ, colIdx, hinj, hspan, hli⟩ := exists_linearIndependent' ℝ (fun j : B => S.col j)
      have hfin_κ : Finite κ := Finite.of_injective colIdx hinj
      let : Fintype κ := Fintype.ofFinite κ
      have hcard_κ : Fintype.card κ = subNatMatRank M A B := by
        have hdim := (finrank_span_eq_card hli).symm
        have hsp : Submodule.span ℝ (Set.range (S.col ∘ colIdx)) =
            Submodule.span ℝ (Set.range S.col) := hspan
        have hrk : subNatMatRank M A B = Module.finrank ℝ (Submodule.span ℝ (Set.range S.col)) :=
          Matrix.rank_eq_finrank_span_cols S
        rw [hrk, ← hsp]
        exact hdim
      let r_cur := subNatMatRank M A B
      let eκ : Fin r_cur ≃ κ := (finCongr hcard_κ.symm).trans (Fintype.equivFin κ).symm
      let rowCode : X → Nat := fun x =>
        encodeTuple b r_cur fun k => M x (colIdx (eκ k)).1
      let bobOut : Nat → Y → Nat := fun code y =>
        if h : ∃ a ∈ A, rowCode a = code then M h.choose y else 0
      let π : DetCommProtocol X Y Nat :=
        aliceSendBitsNat rowCode (r_cur * b) fun code =>
          bobSendBitsNat (bobOut code) b (.leaf : Nat → DetCommProtocol X Y Nat)
      refine ⟨π, ?_, ?_⟩
      · have hbob_cost : ∀ code,
            (bobSendBitsNat (bobOut code) b (.leaf : Nat → DetCommProtocol X Y Nat)).ccCost ≤ b :=
          fun code => by
          simpa using bobSendBitsNat_ccCost_le (bobOut code) b
            (.leaf : Nat → DetCommProtocol X Y Nat) 0 (fun _ => Nat.le_refl 0)
        have htop := aliceSendBitsNat_ccCost_le rowCode (r_cur * b) _ b hbob_cost
        have hle_s : b + r_cur * b ≤ (s + 1) * b := by
          have hr' : r_cur ≤ s := hr
          have := Nat.mul_le_mul_right b hr'
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega
        simp only [hs_ne, ↓reduceIte]
        exact htop.trans hle_s
      · intro x hx y hy
        have hrow_lt : rowCode x < 2 ^ (r_cur * b) := by
          refine encodeTuple_lt b r_cur _ fun k => ?_
          have hm := hbd x hx (colIdx (eκ k)).1 (colIdx (eκ k)).2
          omega
        dsimp only [π]
        rw [aliceSendBitsNat_eval, Nat.mod_eq_of_lt hrow_lt, bobSendBitsNat_eval]
        dsimp only [DetCommProtocol.eval]
        have hex : ∃ a ∈ A, rowCode a = rowCode x := ⟨x, hx, rfl⟩
        have hdef : bobOut (rowCode x) y = M hex.choose y := by
          dsimp only [bobOut]
          split_ifs
          rfl
        have ha_mem : hex.choose ∈ A := hex.choose_spec.1
        have ha_code : rowCode hex.choose = rowCode x := hex.choose_spec.2
        have htup_eq : (fun k : Fin r_cur => M hex.choose (colIdx (eκ k)).1) =
            (fun k : Fin r_cur => M x (colIdx (eκ k)).1) := by
          refine encodeTuple_inj b r_cur _ _ (fun k => ?_) (fun k => ?_) ha_code
          · have := hbd hex.choose ha_mem (colIdx (eκ k)).1 (colIdx (eκ k)).2; omega
          · have := hbd x hx (colIdx (eκ k)).1 (colIdx (eκ k)).2; omega
        have hagree_cols : ∀ k : κ,
            S ⟨hex.choose, ha_mem⟩ (colIdx k) = S ⟨x, hx⟩ (colIdx k) := by
          intro k
          have hk := congrFun htup_eq (eκ.symm k)
          simp only [Equiv.apply_symm_apply] at hk
          simp only [S, natToRealMat, Matrix.submatrix_apply, Matrix.of_apply, hk]
        have hcol_mem : S.col ⟨y, hy⟩ ∈ Submodule.span ℝ (Set.range (S.col ∘ colIdx)) := by
          rw [hspan]
          exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
        obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hcol_mem
        have h1 := congrFun hc ⟨hex.choose, ha_mem⟩
        have h2 := congrFun hc ⟨x, hx⟩
        simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Function.comp_apply, Matrix.col_apply] at h1 h2
        have hsum_eq : (∑ k ∈ c.support, c k * S ⟨hex.choose, ha_mem⟩ (colIdx k)) =
            ∑ k ∈ c.support, c k * S ⟨x, hx⟩ (colIdx k) :=
          Finset.sum_congr rfl fun k _ => by rw [hagree_cols k]
        have hS_eq : S ⟨hex.choose, ha_mem⟩ ⟨y, hy⟩ = S ⟨x, hx⟩ ⟨y, hy⟩ := by
          rw [← h1, ← h2, hsum_eq]
        simp only [S, natToRealMat, Matrix.submatrix_apply, Matrix.of_apply] at hS_eq
        have hMeq : M hex.choose y = M x y := Nat.cast_injective hS_eq
        have hout_lt : bobOut (rowCode x) y < 2 ^ b := by
          rw [hdef, hMeq]
          have := hbd x hx y hy
          omega
        rw [Nat.mod_eq_of_lt hout_lt, hdef, hMeq]

private theorem two_mul_pred_pow_le_pow (K : Nat) (hK : 1 ≤ K) :
    2 * (K - 1) ^ K ≤ K ^ K := by
  cases K with
  | zero => omega
  | succ m =>
      simp only [Nat.succ_sub_one]
      have hbin : ∀ t : Nat, m ^ t + t * m ^ (t - 1) ≤ (m + 1) ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ j ih =>
            cases j with
            | zero => simp
            | succ k =>
                have ih' : m ^ (k + 1) + (k + 1) * m ^ k ≤ (m + 1) ^ (k + 1) := by
                  simpa only [Nat.add_sub_cancel] using ih
                have hexp : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) =
                    m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k := by
                  rw [pow_succ', pow_succ']
                  ring
                have hmul : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) ≤ (m + 1) ^ (k + 2) := by
                  rw [pow_succ' (m + 1) (k + 1)]
                  exact Nat.mul_le_mul_left (m + 1) ih'
                simp only [Nat.add_sub_cancel]
                calc m ^ (k + 2) + (k + 2) * m ^ (k + 1)
                    ≤ m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k :=
                      Nat.le_add_right _ _
                  _ = (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) := hexp.symm
                  _ ≤ (m + 1) ^ (k + 2) := hmul
      have hb := hbin (m + 1)
      have hle : m ^ (m + 1) ≤ (m + 1) * m ^ m := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.le_succ m)
      simp only [Nat.add_sub_cancel] at hb
      omega

private structure BoundedHalvingPiece (X Y : Type*) where
  isAlice : Bool
  A_piece : Finset X
  B_piece : Finset Y

private structure BoundedHalvingDecomp {X Y : Type*} (M : X → Y → Nat)
    (A : Finset X) (B : Finset Y) (nextRank : Nat) where
  pieces : List (BoundedHalvingPiece X Y)
  sub : ∀ p ∈ pieces, p.A_piece ⊆ A ∧ p.B_piece ⊆ B
  rank_le : ∀ p ∈ pieces, subNatMatRank M p.A_piece p.B_piece ≤ nextRank
  covers : ∀ x ∈ A, ∀ y ∈ B, ∃ p ∈ pieces, x ∈ p.A_piece ∧ y ∈ p.B_piece
  disjoint : ∀ (i j : Nat) (hi : i < pieces.length) (hj : j < pieces.length), i ≠ j →
    ∀ x y, ¬ ((x ∈ (pieces[i]'hi).A_piece ∧ y ∈ (pieces[i]'hi).B_piece) ∧
      (x ∈ (pieces[j]'hj).A_piece ∧ y ∈ (pieces[j]'hj).B_piece))
  early_disj : ∀ (i j : Nat) (hi : i < pieces.length) (hj : j < pieces.length), i < j →
    ((pieces[i]'hi).isAlice = true → Disjoint (pieces[i]'hi).A_piece (pieces[j]'hj).A_piece) ∧
    ((pieces[i]'hi).isAlice = false → Disjoint (pieces[i]'hi).B_piece (pieces[j]'hj).B_piece)

private theorem boundedHalvingDecomp_build {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Nat) (Δ : Nat) (φ : Nat → Nat) (hφ_mono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (nextRank : Nat)
    (s : Nat) (hs : 2 ≤ s) (hNext_ge1 : (s + 1) / 2 ≤ nextRank)
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subNatMatRank M A B → ∃ (A' : Finset X) (B' : Finset Y) (v : Nat),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ (φ (subNatMatRank M A B)))
    (A : Finset X) (B : Finset Y)
    (hA_card : A.card ≤ (Δ + 1) ^ s) (hB_card : B.card ≤ (Δ + 1) ^ s)
    (hrk : subNatMatRank M A B ≤ s) :
    ∃ D : BoundedHalvingDecomp M A B nextRank,
      D.pieces.length ≤ 2 ^ (φ s) * (2 * s * Nat.clog 2 (Δ + 1) + 1) := by
  classical
  let b := Nat.clog 2 (Δ + 1)
  have hb_pow : Δ + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide) (Δ + 1)
  let K := 2 ^ (φ s)
  have hK : 1 ≤ K := Nat.one_le_pow _ _ (by decide)
  have hfuel : ∀ (n t : Nat) (A_cur : Finset X) (B_cur : Finset Y),
      A_cur ⊆ A → B_cur ⊆ B →
      t + n = K * (2 * s * b + 1) →
      K ^ t * (A_cur.card * B_cur.card) ≤ (K - 1) ^ t * 2 ^ (2 * s * b) →
      ∃ D : BoundedHalvingDecomp M A_cur B_cur nextRank, D.pieces.length ≤ n := by
    intro n
    induction n with
    | zero =>
        intro t A_cur B_cur _ _ htn hpot
        have ht_eq : t = K * (2 * s * b + 1) := by omega
        subst ht_eq
        have hpow_le :
            2 ^ (2 * s * b + 1) * (K - 1) ^ (K * (2 * s * b + 1)) ≤
              K ^ (K * (2 * s * b + 1)) := by
          rw [pow_mul, pow_mul, ← mul_pow]
          exact Nat.pow_le_pow_left (two_mul_pred_pow_le_pow K hK) (2 * s * b + 1)
        have h2s : 2 * 2 ^ (2 * s * b) = 2 ^ (2 * s * b + 1) := by
          rw [pow_succ, mul_comm]
        have hzero : A_cur.card * B_cur.card = 0 := by
          by_contra hnz
          have hge1 : 1 ≤ A_cur.card * B_cur.card := Nat.pos_of_ne_zero hnz
          have hbad : 2 * K ^ (K * (2 * s * b + 1)) ≤ K ^ (K * (2 * s * b + 1)) := by
            have h1 : K ^ (K * (2 * s * b + 1)) ≤
                K ^ (K * (2 * s * b + 1)) * (A_cur.card * B_cur.card) :=
              Nat.le_mul_of_pos_right _ hge1
            calc 2 * K ^ (K * (2 * s * b + 1))
                ≤ 2 * (K ^ (K * (2 * s * b + 1)) * (A_cur.card * B_cur.card)) :=
                  Nat.mul_le_mul_left 2 h1
              _ = (K ^ (K * (2 * s * b + 1)) * (A_cur.card * B_cur.card)) * 2 := by ring
              _ ≤ ((K - 1) ^ (K * (2 * s * b + 1)) * 2 ^ (2 * s * b)) * 2 :=
                  Nat.mul_le_mul_right 2 hpot
              _ = 2 ^ (2 * s * b + 1) * (K - 1) ^ (K * (2 * s * b + 1)) := by rw [← h2s]; ring
              _ ≤ K ^ (K * (2 * s * b + 1)) := hpow_le
          have hK_pow_pos : 0 < K ^ (K * (2 * s * b + 1)) := Nat.pow_pos hK
          omega
        rcases Nat.mul_eq_zero.mp hzero with hA0 | hB0
        · have hAe : A_cur = ∅ := Finset.card_eq_zero.mp hA0
          exact ⟨{
            pieces := []
            sub := by simp
            rank_le := by simp
            covers := fun x hx => by simp [hAe] at hx
            disjoint := by simp
            early_disj := by simp
          }, by simp⟩
        · have hBe : B_cur = ∅ := Finset.card_eq_zero.mp hB0
          exact ⟨{
            pieces := []
            sub := by simp
            rank_le := by simp
            covers := fun _ _ y hy => by simp [hBe] at hy
            disjoint := by simp
            early_disj := by simp
          }, by simp⟩
    | succ n' ih =>
        intro t A_cur B_cur hAc hBc htn hpot
        by_cases hAne : A_cur.Nonempty
        · by_cases hBne : B_cur.Nonempty
          · have hr_cur : subNatMatRank M A_cur B_cur ≤ s :=
              (subNatMatRank_mono M hAc hBc).trans hrk
            by_cases hr2 : subNatMatRank M A_cur B_cur ≤ 1
            · have hr_half : subNatMatRank M A_cur B_cur ≤ nextRank :=
                hr2.trans (le_trans (by omega) hNext_ge1)
              exact ⟨{
                pieces := [⟨true, A_cur, B_cur⟩]
                sub := fun p hp => by
                  simp at hp; subst hp; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
                rank_le := fun p hp => by simp at hp; subst hp; exact hr_half
                covers := fun x hx y hy => ⟨⟨true, A_cur, B_cur⟩, by simp, hx, hy⟩
                disjoint := fun i j hi hj hne => by simp at hi hj; omega
                early_disj := fun i j hi hj hij => by simp at hi hj; omega
              }, by simp⟩
            · have hge2 : 2 ≤ subNatMatRank M A_cur B_cur := by omega
              obtain ⟨A', B', v, hA'sub, hB'sub, hA'ne, hB'ne, hmono, hdens⟩ :=
                hRect A_cur B_cur hAne hBne hge2
              have hφ_le : 2 ^ (φ (subNatMatRank M A_cur B_cur)) ≤ K :=
                Nat.pow_le_pow_right (by decide) (hφ_mono _ _ hr_cur)
              have hdensK : A_cur.card * B_cur.card ≤ A'.card * B'.card * K :=
                hdens.trans (Nat.mul_le_mul_left _ hφ_le)
              have hA'_bound : A_cur.card ≤ A'.card * K := by
                have hBpos : 0 < B_cur.card := hBne.card_pos
                have hB'le : B'.card ≤ B_cur.card := Finset.card_le_card hB'sub
                have hmul : A_cur.card * B_cur.card ≤ (A'.card * K) * B_cur.card := by
                  calc A_cur.card * B_cur.card
                      ≤ A'.card * B'.card * K := hdensK
                    _ ≤ A'.card * B_cur.card * K := by gcongr
                    _ = (A'.card * K) * B_cur.card := by ring
                exact Nat.le_of_mul_le_mul_right hmul hBpos
              have hB'_bound : B_cur.card ≤ B'.card * K := by
                have hApos : 0 < A_cur.card := hAne.card_pos
                have hA'le : A'.card ≤ A_cur.card := Finset.card_le_card hA'sub
                have hmul : A_cur.card * B_cur.card ≤ A_cur.card * (B'.card * K) := by
                  calc A_cur.card * B_cur.card
                      ≤ A'.card * B'.card * K := hdensK
                    _ ≤ A_cur.card * B'.card * K := by gcongr
                    _ = A_cur.card * (B'.card * K) := by ring
                exact Nat.le_of_mul_le_mul_left hmul hApos
              rcases mono_rect_halves_natRank M hA'sub hB'sub hA'ne hB'ne hmono with hL | hR
              · have hrL : subNatMatRank M A' B_cur ≤ nextRank :=
                  (hL.trans (Nat.div_le_div_right (Nat.add_le_add_right hr_cur 1))).trans hNext_ge1
                let A_rem := A_cur \ A'
                have hrem_pot : K ^ (t + 1) * (A_rem.card * B_cur.card) ≤
                    (K - 1) ^ (t + 1) * 2 ^ (2 * s * b) := by
                  have hA_rem : K * A_rem.card ≤ (K - 1) * A_cur.card := by
                    have hdiff : A_rem.card = A_cur.card - A'.card :=
                      Finset.card_sdiff_of_subset hA'sub
                    have hA'le : A'.card ≤ A_cur.card := Finset.card_le_card hA'sub
                    rw [hdiff]
                    zify [hA'le, hK]
                    nlinarith
                  calc K ^ (t + 1) * (A_rem.card * B_cur.card)
                      = K ^ t * ((K * A_rem.card) * B_cur.card) := by rw [pow_succ]; ring
                    _ ≤ K ^ t * (((K - 1) * A_cur.card) * B_cur.card) := by gcongr
                    _ = (K - 1) * (K ^ t * (A_cur.card * B_cur.card)) := by ring
                    _ ≤ (K - 1) * ((K - 1) ^ t * 2 ^ (2 * s * b)) := Nat.mul_le_mul_left _ hpot
                    _ = (K - 1) ^ (t + 1) * 2 ^ (2 * s * b) := by rw [pow_succ]; ring
                obtain ⟨D', hD'len⟩ := ih (t + 1) A_rem B_cur
                  (Finset.sdiff_subset.trans hAc) hBc (by omega) hrem_pot
                let head : BoundedHalvingPiece X Y := ⟨true, A', B_cur⟩
                refine ⟨{
                  pieces := head :: D'.pieces
                  sub := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨hA'sub, Finset.Subset.rfl⟩
                    · have hpD := D'.sub p hp'
                      exact ⟨hpD.1.trans Finset.sdiff_subset, hpD.2⟩
                  rank_le := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact hrL
                    · exact D'.rank_le p hp'
                  covers := fun x hx y hy => by
                    by_cases hxA' : x ∈ A'
                    · exact ⟨head, List.mem_cons_self, hxA', hy⟩
                    · obtain ⟨p, hp, hxp, hyp⟩ :=
                        D'.covers x (Finset.mem_sdiff.mpr ⟨hx, hxA'⟩) y hy
                      exact ⟨p, List.mem_cons_of_mem head hp, hxp, hyp⟩
                  disjoint := fun i j hi hj hne x y ⟨⟨hxi, hyi⟩, ⟨hxj, hyj⟩⟩ => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => exact hne rfl
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            have hnot : x ∉ A' := (Finset.mem_sdiff.mp (hp.1 hxj)).2
                            exact hnot hxi
                    | succ i' =>
                        cases j with
                        | zero =>
                            have hp := D'.sub (D'.pieces[i']'(by simpa using hi))
                              (List.getElem_mem _)
                            have hnot : x ∉ A' := (Finset.mem_sdiff.mp (hp.1 hxi)).2
                            exact hnot hxj
                        | succ j' =>
                            exact D'.disjoint i' j' (by simpa using hi) (by simpa using hj)
                              (by omega) x y ⟨⟨hxi, hyi⟩, ⟨hxj, hyj⟩⟩
                  early_disj := fun i j hi hj hij => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            refine ⟨fun _ => Finset.disjoint_left.mpr fun x hxA' hx_rem => ?_,
                              fun h => by simp [head] at h⟩
                            exact (Finset.mem_sdiff.mp (hp.1 hx_rem)).2 hxA'
                    | succ i' =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            exact D'.early_disj i' j' (by simpa using hi) (by simpa using hj)
                              (by omega)
                }, by simp; omega⟩
              · have hrR : subNatMatRank M A_cur B' ≤ nextRank :=
                  (hR.trans (Nat.div_le_div_right (Nat.add_le_add_right hr_cur 1))).trans hNext_ge1
                let B_rem := B_cur \ B'
                have hrem_pot : K ^ (t + 1) * (A_cur.card * B_rem.card) ≤
                    (K - 1) ^ (t + 1) * 2 ^ (2 * s * b) := by
                  have hB_rem : K * B_rem.card ≤ (K - 1) * B_cur.card := by
                    have hdiff : B_rem.card = B_cur.card - B'.card :=
                      Finset.card_sdiff_of_subset hB'sub
                    have hB'le : B'.card ≤ B_cur.card := Finset.card_le_card hB'sub
                    rw [hdiff]
                    zify [hB'le, hK]
                    nlinarith
                  calc K ^ (t + 1) * (A_cur.card * B_rem.card)
                      = K ^ t * (A_cur.card * (K * B_rem.card)) := by rw [pow_succ]; ring
                    _ ≤ K ^ t * (A_cur.card * ((K - 1) * B_cur.card)) := by gcongr
                    _ = (K - 1) * (K ^ t * (A_cur.card * B_cur.card)) := by ring
                    _ ≤ (K - 1) * ((K - 1) ^ t * 2 ^ (2 * s * b)) := Nat.mul_le_mul_left _ hpot
                    _ = (K - 1) ^ (t + 1) * 2 ^ (2 * s * b) := by rw [pow_succ]; ring
                obtain ⟨D', hD'len⟩ := ih (t + 1) A_cur B_rem
                  hAc (Finset.sdiff_subset.trans hBc) (by omega) hrem_pot
                let head : BoundedHalvingPiece X Y := ⟨false, A_cur, B'⟩
                refine ⟨{
                  pieces := head :: D'.pieces
                  sub := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨Finset.Subset.rfl, hB'sub⟩
                    · have hpD := D'.sub p hp'
                      exact ⟨hpD.1, hpD.2.trans Finset.sdiff_subset⟩
                  rank_le := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact hrR
                    · exact D'.rank_le p hp'
                  covers := fun x hx y hy => by
                    by_cases hyB' : y ∈ B'
                    · exact ⟨head, List.mem_cons_self, hx, hyB'⟩
                    · obtain ⟨p, hp, hxp, hyp⟩ :=
                        D'.covers x hx y (Finset.mem_sdiff.mpr ⟨hy, hyB'⟩)
                      exact ⟨p, List.mem_cons_of_mem head hp, hxp, hyp⟩
                  disjoint := fun i j hi hj hne x y ⟨⟨hxi, hyi⟩, ⟨hxj, hyj⟩⟩ => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => exact hne rfl
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            have hnot : y ∉ B' := (Finset.mem_sdiff.mp (hp.2 hyj)).2
                            exact hnot hyi
                    | succ i' =>
                        cases j with
                        | zero =>
                            have hp := D'.sub (D'.pieces[i']'(by simpa using hi))
                              (List.getElem_mem _)
                            have hnot : y ∉ B' := (Finset.mem_sdiff.mp (hp.2 hyi)).2
                            exact hnot hyj
                        | succ j' =>
                            exact D'.disjoint i' j' (by simpa using hi) (by simpa using hj)
                              (by omega) x y ⟨⟨hxi, hyi⟩, ⟨hxj, hyj⟩⟩
                  early_disj := fun i j hi hj hij => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            refine ⟨fun h => by simp [head] at h,
                              fun _ => Finset.disjoint_left.mpr fun y hyB' hy_rem => ?_⟩
                            exact (Finset.mem_sdiff.mp (hp.2 hy_rem)).2 hyB'
                    | succ i' =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            exact D'.early_disj i' j' (by simpa using hi) (by simpa using hj)
                              (by omega)
                }, by simp; omega⟩
          · have hBe : B_cur = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
            exact ⟨{
              pieces := []
              sub := by simp
              rank_le := by simp
              covers := fun _ _ y hy => by simp [hBe] at hy
              disjoint := by simp
              early_disj := by simp
            }, Nat.zero_le _⟩
        · have hAe : A_cur = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
          exact ⟨{
            pieces := []
            sub := by simp
            rank_le := by simp
            covers := fun x hx => by simp [hAe] at hx
            disjoint := by simp
            early_disj := by simp
          }, Nat.zero_le _⟩
  have hinit : K ^ 0 * (A.card * B.card) ≤ (K - 1) ^ 0 * 2 ^ (2 * s * b) := by
    simp only [pow_zero, one_mul]
    have hA_pow : A.card ≤ (2 ^ b) ^ s := hA_card.trans (Nat.pow_le_pow_left hb_pow s)
    have hB_pow : B.card ≤ (2 ^ b) ^ s := hB_card.trans (Nat.pow_le_pow_left hb_pow s)
    calc A.card * B.card ≤ (2 ^ b) ^ s * (2 ^ b) ^ s := Nat.mul_le_mul hA_pow hB_pow
      _ = 2 ^ (s * b) * 2 ^ (s * b) := by rw [← pow_mul, Nat.mul_comm b s]
      _ = 2 ^ (2 * s * b) := by rw [← pow_add, Nat.mul_assoc 2 s b, two_mul]
  exact hfuel (K * (2 * s * b + 1)) 0 A B Finset.Subset.rfl Finset.Subset.rfl (Nat.zero_add _) hinit

private def findAliceBounded {X Y : Type*} [DecidableEq X] :
    List (BoundedHalvingPiece X Y) → X → Nat
  | [], _ => 0
  | p :: ps, x =>
      if p.isAlice && decide (x ∈ p.A_piece) then 0 else findAliceBounded ps x + 1

private def findBobBounded {X Y : Type*} [DecidableEq Y] :
    List (BoundedHalvingPiece X Y) → Y → Nat
  | [], _ => 0
  | p :: ps, y =>
      if !p.isAlice && decide (y ∈ p.B_piece) then 0 else findBobBounded ps y + 1

private theorem findAliceBounded_le {X Y : Type*} [DecidableEq X] (x : X) :
    ∀ ps : List (BoundedHalvingPiece X Y), findAliceBounded ps x ≤ ps.length
  | [] => Nat.le_refl 0
  | p :: ps => by
      dsimp only [findAliceBounded]
      split_ifs <;> simp [findAliceBounded_le x ps]

private theorem findBobBounded_le {X Y : Type*} [DecidableEq Y] (y : Y) :
    ∀ ps : List (BoundedHalvingPiece X Y), findBobBounded ps y ≤ ps.length
  | [] => Nat.le_refl 0
  | p :: ps => by
      dsimp only [findBobBounded]
      split_ifs <;> simp [findBobBounded_le y ps]

private theorem findAliceBounded_eq_of_mem {X Y : Type*} [DecidableEq X]
    (ps : List (BoundedHalvingPiece X Y)) (x : X) (k : Nat) (hk : k < ps.length)
    (hA : (ps[k]'hk).isAlice = true) (hmem : x ∈ (ps[k]'hk).A_piece)
    (hnone : ∀ j : Nat, (hj : j < k) → (ps[j]'(hj.trans hk)).isAlice = true →
      x ∉ (ps[j]'(hj.trans hk)).A_piece) :
    findAliceBounded ps x = k := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero] at hA hmem
          simp [findAliceBounded, hA, hmem]
      | succ k' =>
          have h0 : ¬ (p.isAlice = true ∧ x ∈ p.A_piece) := by
            intro ⟨hpa, hpx⟩
            exact hnone 0 (Nat.zero_lt_succ k') hpa hpx
          have hcond : (p.isAlice && decide (x ∈ p.A_piece)) = false := by
            cases ha : p.isAlice <;> simp_all
          dsimp only [findAliceBounded]
          rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ihk := ih k' (by simpa using hk) (by simpa using hA) (by simpa using hmem)
            (fun j hj hja => hnone (j + 1) (Nat.succ_lt_succ hj) (by simpa using hja))
          omega

private theorem findAliceBounded_gt_of_none {X Y : Type*} [DecidableEq X]
    (ps : List (BoundedHalvingPiece X Y)) (x : X) (k : Nat) (hk : k < ps.length)
    (hnone : ∀ j : Nat, (hj : j ≤ k) →
      (ps[j]'(Nat.lt_of_le_of_lt hj hk)).isAlice = true →
      x ∉ (ps[j]'(Nat.lt_of_le_of_lt hj hk)).A_piece) :
    k < findAliceBounded ps x := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      have h0 : (p.isAlice && decide (x ∈ p.A_piece)) = false := by
        by_contra hne
        have ht : p.isAlice = true ∧ x ∈ p.A_piece := by
          simpa [Bool.and_eq_true] using Bool.eq_true_of_not_eq_false hne
        exact hnone 0 (Nat.zero_le k) ht.1 ht.2
      dsimp only [findAliceBounded]
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => omega
      | succ k' =>
          have ihk := ih k' (by simpa using hk) fun j hj hja =>
            hnone (j + 1) (Nat.succ_le_succ hj) (by simpa using hja)
          omega

private theorem findBobBounded_eq_of_mem {X Y : Type*} [DecidableEq Y]
    (ps : List (BoundedHalvingPiece X Y)) (y : Y) (k : Nat) (hk : k < ps.length)
    (hB : (ps[k]'hk).isAlice = false) (hmem : y ∈ (ps[k]'hk).B_piece)
    (hnone : ∀ j : Nat, (hj : j < k) → (ps[j]'(hj.trans hk)).isAlice = false →
      y ∉ (ps[j]'(hj.trans hk)).B_piece) :
    findBobBounded ps y = k := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero] at hB hmem
          simp [findBobBounded, hB, hmem]
      | succ k' =>
          have h0 : ¬ (p.isAlice = false ∧ y ∈ p.B_piece) := by
            intro ⟨hpb, hpy⟩
            exact hnone 0 (Nat.zero_lt_succ k') hpb hpy
          have hcond : (!p.isAlice && decide (y ∈ p.B_piece)) = false := by
            cases ha : p.isAlice <;> simp_all
          dsimp only [findBobBounded]
          rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ihk := ih k' (by simpa using hk) (by simpa using hB) (by simpa using hmem)
            (fun j hj hjb => hnone (j + 1) (Nat.succ_lt_succ hj) (by simpa using hjb))
          omega

private theorem findBobBounded_gt_of_none {X Y : Type*} [DecidableEq Y]
    (ps : List (BoundedHalvingPiece X Y)) (y : Y) (k : Nat) (hk : k < ps.length)
    (hnone : ∀ j : Nat, (hj : j ≤ k) →
      (ps[j]'(Nat.lt_of_le_of_lt hj hk)).isAlice = false →
      y ∉ (ps[j]'(Nat.lt_of_le_of_lt hj hk)).B_piece) :
    k < findBobBounded ps y := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      have h0 : (!p.isAlice && decide (y ∈ p.B_piece)) = false := by
        by_contra hne
        have ht : p.isAlice = false ∧ y ∈ p.B_piece := by
          simpa [Bool.and_eq_true] using Bool.eq_true_of_not_eq_false hne
        exact hnone 0 (Nat.zero_le k) ht.1 ht.2
      dsimp only [findBobBounded]
      rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => omega
      | succ k' =>
          have ihk := ih k' (by simpa using hk) fun j hj hjb =>
            hnone (j + 1) (Nat.succ_le_succ hj) (by simpa using hjb)
          omega

private theorem min_findAlice_findBob_bounded_eq {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {M : X → Y → Nat} {A : Finset X} {B : Finset Y} {nextRank : Nat}
    (D : BoundedHalvingDecomp M A B nextRank) {x : X} {y : Y} (hx : x ∈ A) (hy : y ∈ B) :
    ∃ (hk : min (findAliceBounded D.pieces x) (findBobBounded D.pieces y) < D.pieces.length),
      x ∈ (D.pieces[min (findAliceBounded D.pieces x) (findBobBounded D.pieces y)]'hk).A_piece ∧
      y ∈ (D.pieces[min (findAliceBounded D.pieces x) (findBobBounded D.pieces y)]'hk).B_piece := by
  obtain ⟨p, hp, hxp, hyp⟩ := D.covers x hx y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hnoA : ∀ j : Nat, (hj : j < k) → (D.pieces[j]'(hj.trans hk)).isAlice = true →
      x ∉ (D.pieces[j]'(hj.trans hk)).A_piece := by
    intro j hj hja hxj
    have hdisj := (D.early_disj j k (hj.trans hk) hk hj).1 hja
    exact Finset.disjoint_left.mp hdisj hxj hxp
  have hnoB : ∀ j : Nat, (hj : j < k) → (D.pieces[j]'(hj.trans hk)).isAlice = false →
      y ∉ (D.pieces[j]'(hj.trans hk)).B_piece := by
    intro j hj hjb hyj
    have hdisj := (D.early_disj j k (hj.trans hk) hk hj).2 hjb
    exact Finset.disjoint_left.mp hdisj hyj hyp
  cases hpk : (D.pieces[k]'hk).isAlice
  · have hb_eq := findBobBounded_eq_of_mem D.pieces y k hk hpk hyp hnoB
    have ha_gt := findAliceBounded_gt_of_none D.pieces x k hk fun j hj hja => by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hnoA j hlt hja
      · simp [hpk] at hja
    have hmin : min (findAliceBounded D.pieces x) (findBobBounded D.pieces y) = k := by omega
    refine ⟨by omega, ?_, ?_⟩ <;> simp [hmin, hxp, hyp]
  · have ha_eq := findAliceBounded_eq_of_mem D.pieces x k hk hpk hxp hnoA
    have hb_gt := findBobBounded_gt_of_none D.pieces y k hk fun j hj hjb => by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hnoB j hlt hjb
      · simp [hpk] at hjb
    have hmin : min (findAliceBounded D.pieces x) (findBobBounded D.pieces y) = k := by omega
    refine ⟨by omega, ?_, ?_⟩ <;> simp [hmin, hxp, hyp]

/-- Recursive rank-halving communication budget for `{0, ..., Δ}`-valued matrices under tight
`(r + 1) / 2` halving with density exponent `φ`. -/
def boundedHalvingCCBound (φ : Nat → Nat) (Δ : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 2 * Nat.clog 2 (Δ + 1)
  | s + 2 =>
      let r := s + 2
      boundedHalvingCCBound φ Δ ((r + 1) / 2) +
        2 * (φ r + Nat.clog 2 (2 * r * Nat.clog 2 (Δ + 1) + 2))
termination_by s => s
decreasing_by
  omega

/-- Shifted rank-halving communication budget matching Dong–Rothvoss Lemma 4 + Defect 1 repair:
direct basis-column protocol for `r ≤ 5` and `(r + 3) / 2` halving for `r ≥ 6`. -/
def shiftedHalvingCCBound (φ : Nat → Nat) (Δ : Nat) (s : Nat) : Nat :=
  if s ≤ 5 then (if s = 0 then 0 else (s + 1) * Nat.clog 2 (Δ + 1))
  else
    shiftedHalvingCCBound φ Δ ((s + 3) / 2) +
      2 * (φ s + Nat.clog 2 (2 * s * Nat.clog 2 (Δ + 1) + 2))
termination_by s
decreasing_by
  omega

/-- Monotonicity of `boundedHalvingCCBound` in `s` when `φ` is monotone. -/
theorem boundedHalvingCCBound_mono (φ : Nat → Nat) (hφ : ∀ a b, a ≤ b → φ a ≤ φ b)
    (Δ : Nat) : ∀ {a b : Nat}, a ≤ b → boundedHalvingCCBound φ Δ a ≤ boundedHalvingCCBound φ Δ b := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · rcases b with _ | _ | b'
        · omega
        · obtain rfl : a = 0 := by omega
          simp [boundedHalvingCCBound]
        · let r := b' + 2
          by_cases ha1 : a ≤ 1
          · have h1 : boundedHalvingCCBound φ Δ a ≤ boundedHalvingCCBound φ Δ 1 := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with rfl | rfl
              · simp [boundedHalvingCCBound]
              · exact le_rfl
            have hstep : boundedHalvingCCBound φ Δ 1 ≤
                boundedHalvingCCBound φ Δ ((r + 1) / 2) :=
              ih ((r + 1) / 2) (by dsimp [r]; omega) (by dsimp [r]; omega)
            rw [boundedHalvingCCBound]
            change boundedHalvingCCBound φ Δ a ≤
              boundedHalvingCCBound φ Δ ((r + 1) / 2) +
                2 * (φ r + Nat.clog 2 (2 * r * Nat.clog 2 (Δ + 1) + 2))
            omega
          · have hr1 : a ≤ r - 1 := by dsimp [r]; omega
            have _ := ih (r - 1) (by dsimp [r]; omega) hr1
            -- Direct comparison when `a ≤ (r + 1) / 2` or via induction on `a`:
            by_cases ha_half : a ≤ (r + 1) / 2
            · have hle := ih ((r + 1) / 2) (by dsimp [r]; omega) ha_half
              rw [boundedHalvingCCBound]
              change boundedHalvingCCBound φ Δ a ≤
                boundedHalvingCCBound φ Δ ((r + 1) / 2) +
                  2 * (φ r + Nat.clog 2 (2 * r * Nat.clog 2 (Δ + 1) + 2))
              omega
            · rcases a with _ | _ | a'
              · omega
              · omega
              · let ra := a' + 2
                have hra_half : (ra + 1) / 2 ≤ (r + 1) / 2 := by dsimp [ra, r]; omega
                have hih_half := ih ((r + 1) / 2) (by dsimp [r]; omega) hra_half
                have hφ_le : φ ra ≤ φ r := hφ ra r (by dsimp [ra, r]; omega)
                have hclog_le : Nat.clog 2 (2 * ra * Nat.clog 2 (Δ + 1) + 2) ≤
                    Nat.clog 2 (2 * r * Nat.clog 2 (Δ + 1) + 2) :=
                  Nat.clog_mono_right 2 (by
                    have := Nat.mul_le_mul_right (Nat.clog 2 (Δ + 1)) (by dsimp [ra, r]; omega : 2 * ra ≤ 2 * r)
                    omega)
                have hA_eq : boundedHalvingCCBound φ Δ ra =
                    boundedHalvingCCBound φ Δ ((ra + 1) / 2) +
                      2 * (φ ra + Nat.clog 2 (2 * ra * Nat.clog 2 (Δ + 1) + 2)) := by
                  dsimp only [ra]; rw [boundedHalvingCCBound]
                have hB_eq : boundedHalvingCCBound φ Δ r =
                    boundedHalvingCCBound φ Δ ((r + 1) / 2) +
                      2 * (φ r + Nat.clog 2 (2 * r * Nat.clog 2 (Δ + 1) + 2)) := by
                  dsimp only [r]; rw [boundedHalvingCCBound]
                change boundedHalvingCCBound φ Δ ra ≤ boundedHalvingCCBound φ Δ r
                rw [hA_eq, hB_eq]
                have hle_sub : boundedHalvingCCBound φ Δ ((ra + 1) / 2) ≤
                    boundedHalvingCCBound φ Δ ((r + 1) / 2) :=
                  ih ((r + 1) / 2) (by dsimp [r]; omega) hra_half
                omega

/-- **Lemma 4 (Tight Nisan–Wigderson Bounded-Integral Protocol Theorem):**
If every rank-`≥ 2` submatrix `A × B` of `M : X → Y → Nat` (`≤ Δ`) contains a monochromatic rectangle
of density `≥ 2 ^ (-φ (subNatMatRank M A B))`, then
`HasCCCost M (boundedHalvingCCBound φ Δ (natMatRank M))`. -/
theorem nisan_wigderson_bounded_protocol {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Nat) (Δ : Nat) (hbd : ∀ x y, M x y ≤ Δ)
    (φ : Nat → Nat) (hφ_mono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subNatMatRank M A B → ∃ (A' : Finset X) (B' : Finset Y) (v : Nat),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ (φ (subNatMatRank M A B))) :
    HasCCCost M (boundedHalvingCCBound φ Δ (natMatRank M)) := by
  classical
  have hbuild : ∀ (s : Nat) (A : Finset X) (B : Finset Y),
      subNatMatRank M A B ≤ s →
      ∃ π : DetCommProtocol X Y Nat,
        π.ccCost ≤ boundedHalvingCCBound φ Δ s ∧
        ∀ x ∈ A, ∀ y ∈ B, π.eval x y = M x y := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
        intro A B hrAB
        by_cases hs1 : s ≤ 1
        · obtain ⟨π, hcost, heval⟩ := detComm_bounded_of_subMatRank_le M Δ s A B
            (fun x _ y _ => hbd x y) hrAB
          refine ⟨π, hcost.trans ?_, heval⟩
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with rfl | rfl
          · simp [boundedHalvingCCBound]
          · simp [boundedHalvingCCBound]
        · have hs2 : 2 ≤ s := by omega
          obtain ⟨A₀, B₀, repA, repB, hA₀sub, hB₀sub, hrepA, hrepB, hMeq, hA₀c, hB₀c⟩ :=
            lemma6_dedup_rows_cols_bounded M Δ A B (fun x _ y _ => hbd x y)
          have hr₀ : subNatMatRank M A₀ B₀ ≤ s := (subNatMatRank_mono M hA₀sub hB₀sub).trans hrAB
          have hA₀cs : A₀.card ≤ (Δ + 1) ^ s :=
            hA₀c.trans (Nat.pow_le_pow_right (Nat.succ_pos Δ) hrAB)
          have hB₀cs : B₀.card ≤ (Δ + 1) ^ s :=
            hB₀c.trans (Nat.pow_le_pow_right (Nat.succ_pos Δ) hrAB)
          let s' := (s + 1) / 2
          obtain ⟨D, hDlen⟩ := boundedHalvingDecomp_build M Δ φ hφ_mono s'
            s hs2 (le_refl s') hRect A₀ B₀ hA₀cs hB₀cs hr₀
          have hs'_lt : s' < s := by dsimp [s']; omega
          have hsub_proto : ∀ (k : Nat) (hk : k < D.pieces.length),
              ∃ π : DetCommProtocol X Y Nat,
                π.ccCost ≤ boundedHalvingCCBound φ Δ s' ∧
                ∀ x ∈ (D.pieces[k]'hk).A_piece, ∀ y ∈ (D.pieces[k]'hk).B_piece,
                  π.eval x y = M x y :=
            fun k hk => ih s' hs'_lt (D.pieces[k]'hk).A_piece (D.pieces[k]'hk).B_piece
              (D.rank_le _ (List.getElem_mem hk))
          choose subP hsubCost hsubEval using hsub_proto
          let L := φ s + Nat.clog 2 (2 * s * Nat.clog 2 (Δ + 1) + 2)
          have hlen_lt : D.pieces.length < 2 ^ L := by
            have h3 : 2 * s * Nat.clog 2 (Δ + 1) + 1 < 2 * s * Nat.clog 2 (Δ + 1) + 2 := by omega
            have h4 : 2 * s * Nat.clog 2 (Δ + 1) + 2 ≤
                2 ^ Nat.clog 2 (2 * s * Nat.clog 2 (Δ + 1) + 2) :=
              Nat.le_pow_clog (by decide) _
            calc D.pieces.length
                ≤ 2 ^ φ s * (2 * s * Nat.clog 2 (Δ + 1) + 1) := hDlen
              _ < 2 ^ φ s * (2 * s * Nat.clog 2 (Δ + 1) + 2) := by
                  have hpos : 0 < 2 ^ φ s := Nat.pow_pos (by decide)
                  nlinarith
              _ ≤ 2 ^ φ s * 2 ^ Nat.clog 2 (2 * s * Nat.clog 2 (Δ + 1) + 2) :=
                  Nat.mul_le_mul_left _ h4
              _ = 2 ^ L := by rw [← pow_add]
          let leafProto : Nat → Nat → DetCommProtocol X Y Nat := fun iA iB =>
            let idx := min iA iB
            if hk : idx < D.pieces.length then subP idx hk else .leaf 0
          let π₀ : DetCommProtocol X Y Nat :=
            aliceSendBitsNat (findAliceBounded D.pieces) L fun iA =>
              bobSendBitsNat (findBobBounded D.pieces) L fun iB => leafProto iA iB
          refine ⟨detProtoComap repA repB π₀, ?_, ?_⟩
          · rw [detProtoComap_ccCost]
            have hcost_leaf : ∀ iA iB, (leafProto iA iB).ccCost ≤
                boundedHalvingCCBound φ Δ s' := by
              intro iA iB
              dsimp only [leafProto]
              split_ifs with hk
              · exact hsubCost _ hk
              · simp [DetCommProtocol.ccCost]
            have hcost_bob : ∀ iA,
                (bobSendBitsNat (findBobBounded D.pieces) L (leafProto iA)).ccCost ≤
                boundedHalvingCCBound φ Δ s' + L :=
              fun iA => bobSendBitsNat_ccCost_le _ L _ _ (hcost_leaf iA)
            have hcost_top := aliceSendBitsNat_ccCost_le (findAliceBounded D.pieces) L _ _ hcost_bob
            rcases Nat.exists_eq_add_of_le' hs2 with ⟨m, hm⟩
            have hrec_eq : boundedHalvingCCBound φ Δ s =
                boundedHalvingCCBound φ Δ s' +
                  2 * (φ s + Nat.clog 2 (2 * s * Nat.clog 2 (Δ + 1) + 2)) := by
              rw [hm, boundedHalvingCCBound]
              dsimp only [s']
              rw [← hm]
            rw [hrec_eq]
            dsimp only [π₀]
            exact hcost_top.trans (by dsimp only [L]; omega)
          · intro x hx y hy
            rw [detProtoComap_eval]
            have hx₀ : repA x ∈ A₀ := hrepA x hx
            have hy₀ : repB y ∈ B₀ := hrepB y hy
            have ha_lt : findAliceBounded D.pieces (repA x) < 2 ^ L :=
              (findAliceBounded_le (repA x) D.pieces).trans_lt hlen_lt
            have hb_lt : findBobBounded D.pieces (repB y) < 2 ^ L :=
              (findBobBounded_le (repB y) D.pieces).trans_lt hlen_lt
            dsimp only [π₀]
            rw [aliceSendBitsNat_eval, bobSendBitsNat_eval, Nat.mod_eq_of_lt ha_lt,
              Nat.mod_eq_of_lt hb_lt]
            obtain ⟨hk, hmemA, hmemB⟩ := min_findAlice_findBob_bounded_eq D hx₀ hy₀
            simp only [leafProto, hk, ↓reduceDIte]
            exact (hsubEval _ hk (repA x) hmemA (repB y) hmemB).trans (hMeq x hx y hy)
  obtain ⟨π, hcost, heval⟩ :=
    hbuild (natMatRank M) Finset.univ Finset.univ (by rw [subNatMatRank_univ])
  exact ⟨π, hcost, fun x y => heval x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- **Defect 1 Repaired Shifted-Halving Protocol (`defect1_shifted_halving_protocol`):**
Using the paper's `+ 3` rank halving (`lemma5_rank_halving_plus_three`) together with the repaired
`r ≤ 5` basis-column base case (`detComm_bounded_of_subMatRank_le`), `HasCCCost M
(shiftedHalvingCCBound φ Δ (natMatRank M))` holds without the `r = 3` stall. -/
theorem defect1_shifted_halving_protocol {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Nat) (Δ : Nat) (hbd : ∀ x y, M x y ≤ Δ)
    (φ : Nat → Nat) (hφ_mono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subNatMatRank M A B → ∃ (A' : Finset X) (B' : Finset Y) (v : Nat),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ (φ (subNatMatRank M A B))) :
    HasCCCost M (shiftedHalvingCCBound φ Δ (natMatRank M)) := by
  classical
  have hbuild : ∀ (s : Nat) (A : Finset X) (B : Finset Y),
      subNatMatRank M A B ≤ s →
      ∃ π : DetCommProtocol X Y Nat,
        π.ccCost ≤ shiftedHalvingCCBound φ Δ s ∧
        ∀ x ∈ A, ∀ y ∈ B, π.eval x y = M x y := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
        intro A B hrAB
        by_cases hs5 : s ≤ 5
        · obtain ⟨π, hcost, heval⟩ := detComm_bounded_of_subMatRank_le M Δ s A B
            (fun x _ y _ => hbd x y) hrAB
          refine ⟨π, hcost.trans ?_, heval⟩
          rw [shiftedHalvingCCBound]
          simp [hs5]
        · have hs6 : 6 ≤ s := by omega
          have hs2 : 2 ≤ s := by omega
          obtain ⟨A₀, B₀, repA, repB, hA₀sub, hB₀sub, hrepA, hrepB, hMeq, hA₀c, hB₀c⟩ :=
            lemma6_dedup_rows_cols_bounded M Δ A B (fun x _ y _ => hbd x y)
          have hr₀ : subNatMatRank M A₀ B₀ ≤ s := (subNatMatRank_mono M hA₀sub hB₀sub).trans hrAB
          have hA₀cs : A₀.card ≤ (Δ + 1) ^ s :=
            hA₀c.trans (Nat.pow_le_pow_right (Nat.succ_pos Δ) hrAB)
          have hB₀cs : B₀.card ≤ (Δ + 1) ^ s :=
            hB₀c.trans (Nat.pow_le_pow_right (Nat.succ_pos Δ) hrAB)
          let s' := (s + 3) / 2
          obtain ⟨D, hDlen⟩ := boundedHalvingDecomp_build M Δ φ hφ_mono s'
            s hs2 (by dsimp [s']; omega) hRect A₀ B₀
            hA₀cs hB₀cs hr₀
          have hs'_lt : s' < s := (lemma5_shifted_halving_arith s hs6).1
          have hsub_proto : ∀ (k : Nat) (hk : k < D.pieces.length),
              ∃ π : DetCommProtocol X Y Nat,
                π.ccCost ≤ shiftedHalvingCCBound φ Δ s' ∧
                ∀ x ∈ (D.pieces[k]'hk).A_piece, ∀ y ∈ (D.pieces[k]'hk).B_piece,
                  π.eval x y = M x y :=
            fun k hk => ih s' hs'_lt (D.pieces[k]'hk).A_piece (D.pieces[k]'hk).B_piece
              (D.rank_le _ (List.getElem_mem hk))
          choose subP hsubCost hsubEval using hsub_proto
          let L := φ s + Nat.clog 2 (2 * s * Nat.clog 2 (Δ + 1) + 2)
          have hlen_lt : D.pieces.length < 2 ^ L := by
            have h3 : 2 * s * Nat.clog 2 (Δ + 1) + 1 < 2 * s * Nat.clog 2 (Δ + 1) + 2 := by omega
            have h4 : 2 * s * Nat.clog 2 (Δ + 1) + 2 ≤
                2 ^ Nat.clog 2 (2 * s * Nat.clog 2 (Δ + 1) + 2) :=
              Nat.le_pow_clog (by decide) _
            calc D.pieces.length
                ≤ 2 ^ φ s * (2 * s * Nat.clog 2 (Δ + 1) + 1) := hDlen
              _ < 2 ^ φ s * (2 * s * Nat.clog 2 (Δ + 1) + 2) := by
                  have hpos : 0 < 2 ^ φ s := Nat.pow_pos (by decide)
                  nlinarith
              _ ≤ 2 ^ φ s * 2 ^ Nat.clog 2 (2 * s * Nat.clog 2 (Δ + 1) + 2) :=
                  Nat.mul_le_mul_left _ h4
              _ = 2 ^ L := by rw [← pow_add]
          let leafProto : Nat → Nat → DetCommProtocol X Y Nat := fun iA iB =>
            let idx := min iA iB
            if hk : idx < D.pieces.length then subP idx hk else .leaf 0
          let π₀ : DetCommProtocol X Y Nat :=
            aliceSendBitsNat (findAliceBounded D.pieces) L fun iA =>
              bobSendBitsNat (findBobBounded D.pieces) L fun iB => leafProto iA iB
          refine ⟨detProtoComap repA repB π₀, ?_, ?_⟩
          · rw [detProtoComap_ccCost]
            have hcost_leaf : ∀ iA iB, (leafProto iA iB).ccCost ≤
                shiftedHalvingCCBound φ Δ s' := by
              intro iA iB
              dsimp only [leafProto]
              split_ifs with hk
              · exact hsubCost _ hk
              · simp [DetCommProtocol.ccCost]
            have hcost_bob : ∀ iA,
                (bobSendBitsNat (findBobBounded D.pieces) L (leafProto iA)).ccCost ≤
                shiftedHalvingCCBound φ Δ s' + L :=
              fun iA => bobSendBitsNat_ccCost_le _ L _ _ (hcost_leaf iA)
            have hcost_top := aliceSendBitsNat_ccCost_le (findAliceBounded D.pieces) L _ _ hcost_bob
            have hrec_eq : shiftedHalvingCCBound φ Δ s =
                shiftedHalvingCCBound φ Δ s' +
                  2 * (φ s + Nat.clog 2 (2 * s * Nat.clog 2 (Δ + 1) + 2)) := by
              rw [shiftedHalvingCCBound]
              simp [hs5, s']
            rw [hrec_eq]
            dsimp only [π₀]
            exact hcost_top.trans (by dsimp only [L]; omega)
          · intro x hx y hy
            rw [detProtoComap_eval]
            have hx₀ : repA x ∈ A₀ := hrepA x hx
            have hy₀ : repB y ∈ B₀ := hrepB y hy
            have ha_lt : findAliceBounded D.pieces (repA x) < 2 ^ L :=
              (findAliceBounded_le (repA x) D.pieces).trans_lt hlen_lt
            have hb_lt : findBobBounded D.pieces (repB y) < 2 ^ L :=
              (findBobBounded_le (repB y) D.pieces).trans_lt hlen_lt
            dsimp only [π₀]
            rw [aliceSendBitsNat_eval, bobSendBitsNat_eval, Nat.mod_eq_of_lt ha_lt,
              Nat.mod_eq_of_lt hb_lt]
            obtain ⟨hk, hmemA, hmemB⟩ := min_findAlice_findBob_bounded_eq D hx₀ hy₀
            simp only [leafProto, hk, ↓reduceDIte]
            exact (hsubEval _ hk (repA x) hmemA (repB y) hmemB).trans (hMeq x hx y hy)
  obtain ⟨π, hcost, heval⟩ :=
    hbuild (natMatRank M) Finset.univ Finset.univ (by rw [subNatMatRank_univ])
  exact ⟨π, hcost, fun x y => heval x (Finset.mem_univ x) y (Finset.mem_univ y)⟩

/-- Helper bound `5 * Nat.sqrt ((r + 1) / 2) ≤ 4 * Nat.sqrt r + 3` for all `r ≥ 2`. -/
private theorem five_sqrt_half_le (r : Nat) (hr : 2 ≤ r) :
    5 * Nat.sqrt ((r + 1) / 2) ≤ 4 * Nat.sqrt r + 3 := by
  by_cases hr4 : r < 4
  · have hsq1 : Nat.sqrt 1 = 1 := by
      have ha := Nat.sqrt_le 1
      have hb := Nat.lt_succ_sqrt 1
      nlinarith
    have hsq2 : Nat.sqrt 2 = 1 := by
      have ha := Nat.sqrt_le 2
      have hb := Nat.lt_succ_sqrt 2
      nlinarith
    have hsq3 : Nat.sqrt 3 = 1 := by
      have ha := Nat.sqrt_le 3
      have hb := Nat.lt_succ_sqrt 3
      nlinarith
    have hr_cases : r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl
    · have hhalf : (2 + 1) / 2 = 1 := rfl
      rw [hhalf, hsq1, hsq2]
      omega
    · have hhalf : (3 + 1) / 2 = 2 := rfl
      rw [hhalf, hsq2, hsq3]
      omega
  · have h25s' : 25 * ((r + 1) / 2) ≤ 16 * r := by omega
    have hsq_s' : (Nat.sqrt ((r + 1) / 2)) ^ 2 ≤ (r + 1) / 2 := by
      simpa [sq] using Nat.sqrt_le ((r + 1) / 2)
    have hlt_r : r < (Nat.sqrt r + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt r
    have hsq_lt : (5 * Nat.sqrt ((r + 1) / 2)) ^ 2 < (4 * Nat.sqrt r + 4) ^ 2 := by
      calc (5 * Nat.sqrt ((r + 1) / 2)) ^ 2
          = 25 * (Nat.sqrt ((r + 1) / 2)) ^ 2 := by ring
        _ ≤ 25 * ((r + 1) / 2) := Nat.mul_le_mul_left 25 hsq_s'
        _ ≤ 16 * r := h25s'
        _ < 16 * (Nat.sqrt r + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hlt_r (by decide)
        _ = (4 * Nat.sqrt r + 4) ^ 2 := by ring
    have hlt_lin : 5 * Nat.sqrt ((r + 1) / 2) < 4 * Nat.sqrt r + 4 := by nlinarith
    omega

/-- Upper bound on `Nat.clog 2 (2 * r * b + 2)` separating `r` from `b = Nat.clog 2 (Δ + 1)`. -/
theorem clog2_two_mul_add_two_le (r b : Nat) :
    Nat.clog 2 (2 * r * b + 2) ≤ Nat.clog 2 (r + 2) + Nat.clog 2 (b + 1) + 2 := by
  refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
  have hr : r + 2 ≤ 2 ^ Nat.clog 2 (r + 2) := Nat.le_pow_clog (by decide) (r + 2)
  have hb : b + 1 ≤ 2 ^ Nat.clog 2 (b + 1) := Nat.le_pow_clog (by decide) (b + 1)
  have hmul : (r + 2) * (b + 1) ≤ 2 ^ Nat.clog 2 (r + 2) * 2 ^ Nat.clog 2 (b + 1) :=
    Nat.mul_le_mul hr hb
  calc 2 * r * b + 2 ≤ 4 * ((r + 2) * (b + 1)) := by nlinarith
    _ ≤ 4 * (2 ^ Nat.clog 2 (r + 2) * 2 ^ Nat.clog 2 (b + 1)) := Nat.mul_le_mul_left 4 hmul
    _ = 2 ^ (Nat.clog 2 (r + 2) + Nat.clog 2 (b + 1) + 2) := by
        rw [pow_add, pow_add]; ring

/-- Closed-form potential bound for `boundedHalvingCCBound`: if
`φ s ≤ C₁ * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2)` for all `s`, then `boundedHalvingCCBound φ Δ r`
is bounded by `O((C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 1) * (Nat.sqrt r + 1) *
(Nat.clog 2 (r + 2) + 1) + Nat.clog 2 (Δ + 1))` with **zero** extra `log r` factor. -/
theorem boundedHalvingCCBound_le_of_phi_bound (φ : Nat → Nat) (C₁ Δ : Nat)
    (hφ : ∀ s, φ s ≤ C₁ * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2)) :
    ∀ r : Nat, boundedHalvingCCBound φ Δ r ≤
      40 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.sqrt r * Nat.clog 2 (r + 2) +
      84 * (C₁ + Nat.clog 2 (Nat.clog 2 (Δ + 1) + 1) + 3) * Nat.clog 2 r +
      2 * Nat.clog 2 (Δ + 1) := by
  let b := Nat.clog 2 (Δ + 1)
  let C₂ := Nat.clog 2 (b + 1) + 2
  let M := C₁ + C₂ + 1
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
      rcases r with _ | _ | r'
      · simp [boundedHalvingCCBound]
      · simp [boundedHalvingCCBound]
      · let s := r' + 2
        let s' := (s + 1) / 2
        have hs2 : 2 ≤ s := by dsimp [s]; omega
        have hs'_lt : s' < s := by dsimp [s, s']; omega
        have hih := ih s' hs'_lt
        have hclog_s' : Nat.clog 2 (s' + 2) ≤ Nat.clog 2 (s + 2) :=
          Nat.clog_mono_right 2 (by dsimp [s, s']; omega)
        have hclog_step : Nat.clog 2 s = Nat.clog 2 s' + 1 := by
          rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < s)]
          have : (s + 2 - 1) / 2 = s' := by dsimp [s, s']
          rw [this]
        have hstep_cost :
            2 * (φ s + Nat.clog 2 (2 * s * b + 2)) ≤
              2 * C₁ * Nat.sqrt s * Nat.clog 2 (s + 2) + 2 * (C₁ + C₂) * Nat.clog 2 (s + 2) := by
          have h1 := hφ s
          have h2 := clog2_two_mul_add_two_le s b
          have h3 : 2 ≤ Nat.clog 2 (s + 2) := by
            by_contra hlt
            have hle1 : Nat.clog 2 (s + 2) ≤ 1 := by omega
            have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle1
            omega
          have h4 : Nat.clog 2 (s + 2) + C₂ ≤ C₂ * Nat.clog 2 (s + 2) := by
            have h2c : 2 ≤ C₂ := by dsimp [C₂]; omega
            nlinarith
          have h5 : φ s + Nat.clog 2 (2 * s * b + 2) ≤
              C₁ * Nat.sqrt s * Nat.clog 2 (s + 2) + (C₁ + C₂) * Nat.clog 2 (s + 2) := by
            calc φ s + Nat.clog 2 (2 * s * b + 2)
                ≤ C₁ * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) + (Nat.clog 2 (s + 2) + C₂) :=
                  Nat.add_le_add h1 h2
              _ ≤ C₁ * (Nat.sqrt s + 1) * Nat.clog 2 (s + 2) + C₂ * Nat.clog 2 (s + 2) :=
                  Nat.add_le_add_left h4 _
              _ = C₁ * Nat.sqrt s * Nat.clog 2 (s + 2) + (C₁ + C₂) * Nat.clog 2 (s + 2) := by
                  ring
          nlinarith
        have hrec_eq : boundedHalvingCCBound φ Δ s =
            boundedHalvingCCBound φ Δ s' + 2 * (φ s + Nat.clog 2 (2 * s * b + 2)) := by
          dsimp [s, s', b]
          rw [boundedHalvingCCBound]
        rw [hrec_eq]
        change boundedHalvingCCBound φ Δ s' + 2 * (φ s + Nat.clog 2 (2 * s * b + 2)) ≤
          40 * M * Nat.sqrt s * Nat.clog 2 (s + 2) + 84 * M * Nat.clog 2 s + 2 * b
        have hM_def : M = C₁ + Nat.clog 2 (b + 1) + 3 := by dsimp [M, C₂]; omega
        change boundedHalvingCCBound φ Δ s' ≤
          40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) + 84 * M * Nat.clog 2 s' + 2 * b at hih
        by_cases hs36 : 36 ≤ s
        · have hsqrt_ge6 : 6 ≤ Nat.sqrt s := by
            rw [Nat.le_sqrt]
            omega
          have h10 : 10 * Nat.sqrt s' ≤ 9 * Nat.sqrt s := by
            have h5 := five_sqrt_half_le s hs2
            dsimp [s'] at h5 ⊢
            omega
          have hclog_s'_le : Nat.clog 2 s' ≤ Nat.clog 2 s := by omega
          have hmain_term :
              40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) ≤
                36 * M * Nat.sqrt s * Nat.clog 2 (s + 2) := by
            calc 40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2)
                = 4 * M * (10 * Nat.sqrt s') * Nat.clog 2 (s' + 2) := by ring
              _ ≤ 4 * M * (9 * Nat.sqrt s) * Nat.clog 2 (s + 2) := by gcongr
              _ = 36 * M * Nat.sqrt s * Nat.clog 2 (s + 2) := by ring
          have hadd_term :
              2 * (C₁ + C₂) * Nat.clog 2 (s + 2) ≤ M * Nat.sqrt s * Nat.clog 2 (s + 2) := by
            have hcc : 2 * (C₁ + C₂) ≤ 6 * M := by dsimp [M]; omega
            calc 2 * (C₁ + C₂) * Nat.clog 2 (s + 2)
                ≤ (6 * M) * Nat.clog 2 (s + 2) := Nat.mul_le_mul_right _ hcc
              _ = M * 6 * Nat.clog 2 (s + 2) := by ring
              _ ≤ M * Nat.sqrt s * Nat.clog 2 (s + 2) := by gcongr
          have h2c1 : 2 * C₁ * Nat.sqrt s * Nat.clog 2 (s + 2) ≤
              2 * M * Nat.sqrt s * Nat.clog 2 (s + 2) := by
            have hc1m : C₁ ≤ M := by dsimp [M]; omega
            gcongr
          have h84_le : 84 * M * Nat.clog 2 s' ≤ 84 * M * Nat.clog 2 s :=
            Nat.mul_le_mul_left _ hclog_s'_le
          have hsum_main :
              40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) +
                2 * (φ s + Nat.clog 2 (2 * s * b + 2)) ≤
                40 * M * Nat.sqrt s * Nat.clog 2 (s + 2) := by
            calc 40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) +
                  2 * (φ s + Nat.clog 2 (2 * s * b + 2))
                ≤ 36 * M * Nat.sqrt s * Nat.clog 2 (s + 2) +
                    (2 * C₁ * Nat.sqrt s * Nat.clog 2 (s + 2) +
                      2 * (C₁ + C₂) * Nat.clog 2 (s + 2)) :=
                  Nat.add_le_add hmain_term hstep_cost
              _ ≤ 36 * M * Nat.sqrt s * Nat.clog 2 (s + 2) +
                    (2 * M * Nat.sqrt s * Nat.clog 2 (s + 2) +
                      M * Nat.sqrt s * Nat.clog 2 (s + 2)) :=
                  Nat.add_le_add_left (Nat.add_le_add h2c1 hadd_term) _
              _ = 39 * M * Nat.sqrt s * Nat.clog 2 (s + 2) := by ring
              _ ≤ 40 * M * Nat.sqrt s * Nat.clog 2 (s + 2) := by
                  have : 39 ≤ 40 := by decide
                  gcongr
          omega
        · have hs_lt36 : s ≤ 35 := by omega
          have hsqrt_s : Nat.sqrt s ≤ 5 := by
            by_contra hgt
            have h6 : 6 ≤ Nat.sqrt s := by omega
            rw [Nat.le_sqrt] at h6
            omega
          have hclog_s38 : Nat.clog 2 (s + 2) ≤ 6 := by
            have hle : s + 2 ≤ 2 ^ 6 := by omega
            exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle
          have hstep_small : 2 * (φ s + Nat.clog 2 (2 * s * b + 2)) ≤ 84 * M := by
            have hc1m : C₁ ≤ M := by dsimp [M]; omega
            have hc2m : C₁ + C₂ ≤ M := by dsimp [M]; omega
            calc 2 * (φ s + Nat.clog 2 (2 * s * b + 2))
                ≤ 2 * C₁ * Nat.sqrt s * Nat.clog 2 (s + 2) +
                    2 * (C₁ + C₂) * Nat.clog 2 (s + 2) := hstep_cost
              _ ≤ 2 * M * 5 * 6 + 2 * M * 6 := by gcongr
              _ = 72 * M := by ring
              _ ≤ 84 * M := by omega
          have hmain_mono :
              40 * M * Nat.sqrt s' * Nat.clog 2 (s' + 2) ≤
                40 * M * Nat.sqrt s * Nat.clog 2 (s + 2) := by
            have hsq : Nat.sqrt s' ≤ Nat.sqrt s := Nat.sqrt_le_sqrt (by omega)
            gcongr
          have h84_eq : 84 * M * Nat.clog 2 s' + 84 * M = 84 * M * Nat.clog 2 s := by
            rw [hclog_step]; ring
          omega

/-! ## Section 4: Lemma 7 (Almost-Monochromatic to Strictly Monochromatic Rectangle) -/

/-- **Lemma 7 (`lemma7_mono_of_almost_mono`):**
If a submatrix `M[A, B]` (`A, B` nonempty) has rank at most `r` (`1 ≤ r`) and at most
`(|A| |B|) / (16 r)` entries distinct from `α`, then `M[A, B]` contains a strictly `α`-monochromatic
rectangle `A' × B'` with `8 * |A'| * |B'| ≥ |A| * |B|`. -/
theorem lemma7_mono_of_almost_mono {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Nat) (A : Finset X) (B : Finset Y) (r α : Nat) (hr : 1 ≤ r)
    (hrk : subNatMatRank M A B ≤ r) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (halmost : ((A ×ˢ B).filter (fun p => M p.1 p.2 ≠ α)).card * (16 * r) ≤
      A.card * B.card) :
    ∃ (A' : Finset X) (B' : Finset Y),
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      A.card * B.card ≤ 8 * (A'.card * B'.card) ∧
      ∀ x ∈ A', ∀ y ∈ B', M x y = α := by
  classical
  let colBadCount : Y → Nat := fun y => (A.filter (fun x => M x y ≠ α)).card
  let B₁ : Finset Y := B.filter (fun y => colBadCount y * (8 * r) ≤ A.card)
  have hB₁_sub : B₁ ⊆ B := Finset.filter_subset _ _
  have htotal_bad : ∑ y ∈ B, colBadCount y =
      ((A ×ˢ B).filter (fun p => M p.1 p.2 ≠ α)).card := by
    simp only [colBadCount, Finset.card_filter, Finset.sum_product_right]
  have hB_bad_card : 2 * (B \ B₁).card < B.card := by
    by_cases hbad_empty : B \ B₁ = ∅
    · rw [hbad_empty, Finset.card_empty, Nat.mul_zero]
      exact hBne.card_pos
    · have hbad_ne : (B \ B₁).Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad_empty
      have hterm : ∀ y ∈ B \ B₁, 2 * A.card < colBadCount y * (16 * r) := by
        intro y hy
        have hyB := (Finset.mem_sdiff.mp hy).1
        have hyNot := (Finset.mem_sdiff.mp hy).2
        simp only [B₁, Finset.mem_filter, hyB, true_and, not_le] at hyNot
        have heq16 : colBadCount y * (16 * r) = 2 * (colBadCount y * (8 * r)) := by ring
        omega
      have hsum_lt : ∑ _y ∈ B \ B₁, 2 * A.card < ∑ y ∈ B \ B₁, colBadCount y * (16 * r) :=
        Finset.sum_lt_sum_of_nonempty hbad_ne hterm
      have hsum_sub : ∑ y ∈ B \ B₁, colBadCount y * (16 * r) ≤
          ((A ×ˢ B).filter (fun p => M p.1 p.2 ≠ α)).card * (16 * r) := by
        rw [← Finset.sum_mul, ← htotal_bad]
        exact Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset Finset.sdiff_subset)
      have h1 : (B \ B₁).card * (2 * A.card) < A.card * B.card := by
        calc (B \ B₁).card * (2 * A.card)
            = ∑ _y ∈ B \ B₁, 2 * A.card := by simp [Finset.sum_const]
          _ < ∑ y ∈ B \ B₁, colBadCount y * (16 * r) := hsum_lt
          _ ≤ ((A ×ˢ B).filter (fun p => M p.1 p.2 ≠ α)).card * (16 * r) := hsum_sub
          _ ≤ A.card * B.card := halmost
      have hApos : 0 < A.card := hAne.card_pos
      nlinarith
  have hB₁_card : B.card + 1 ≤ 2 * B₁.card := by
    have hsplit := Finset.card_sdiff_add_card_inter B B₁
    rw [Finset.inter_eq_right.mpr hB₁_sub] at hsplit
    omega
  have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (by omega)
  let S₁ := (natToRealMat M).submatrix (Subtype.val : A → X) (Subtype.val : B₁ → Y)
  obtain ⟨κ, colIdx, hinj, hspan, hli⟩ := exists_linearIndependent' ℝ S₁.col
  have hfin_κ : Finite κ := Finite.of_injective colIdx hinj
  let : Fintype κ := Fintype.ofFinite κ
  have hcard_κ_le : Fintype.card κ ≤ r := by
    have hdim := (finrank_span_eq_card hli).symm
    have hsp : Submodule.span ℝ (Set.range (S₁.col ∘ colIdx)) =
        Submodule.span ℝ (Set.range S₁.col) := hspan
    have hrk₁ : S₁.rank = Module.finrank ℝ (Submodule.span ℝ (Set.range S₁.col)) :=
      Matrix.rank_eq_finrank_span_cols S₁
    have hrk₁_le : S₁.rank ≤ r := (subNatMatRank_mono M Finset.Subset.rfl hB₁_sub).trans hrk
    rw [hdim, hsp, ← hrk₁]
    exact hrk₁_le
  let A' : Finset X := A.filter (fun x => ∀ k : κ, M x (colIdx k).1 = α)
  have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
  have hA_bad_card : 8 * (A \ A').card ≤ A.card := by
    have hsub_union : A \ A' ⊆ Finset.univ.biUnion
        (fun k : κ => A.filter (fun x => M x (colIdx k).1 ≠ α)) := by
      intro x hx
      have hxA := (Finset.mem_sdiff.mp hx).1
      have hxNot := (Finset.mem_sdiff.mp hx).2
      simp only [A', Finset.mem_filter, hxA, true_and, not_forall] at hxNot
      obtain ⟨k, hk⟩ := hxNot
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hxA, hk⟩⟩
    have hcard_bi : (A \ A').card ≤
        ∑ k : κ, (A.filter (fun x => M x (colIdx k).1 ≠ α)).card :=
      (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
    have hmul_8r : 8 * r * (A \ A').card ≤ r * A.card := by
      calc 8 * r * (A \ A').card
          ≤ 8 * r * ∑ k : κ, colBadCount (colIdx k).1 :=
            Nat.mul_le_mul_left _ hcard_bi
        _ = ∑ k : κ, colBadCount (colIdx k).1 * (8 * r) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => Nat.mul_comm _ _
        _ ≤ ∑ _k : κ, A.card := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk_mem : (colIdx k).1 ∈ B₁ := (colIdx k).2
            exact (Finset.mem_filter.mp hk_mem).2
        _ = Fintype.card κ * A.card := by simp [Finset.sum_const]
        _ ≤ r * A.card := Nat.mul_le_mul_right _ hcard_κ_le
    have hmul_comm : r * (8 * (A \ A').card) ≤ r * A.card := by
      calc r * (8 * (A \ A').card) = 8 * r * (A \ A').card := by ring
        _ ≤ r * A.card := hmul_8r
    exact Nat.le_of_mul_le_mul_left hmul_comm hr
  have hA'_card : 7 * A.card ≤ 8 * A'.card := by
    have hsplit := Finset.card_sdiff_add_card_inter A A'
    rw [Finset.inter_eq_right.mpr hA'_sub] at hsplit
    omega
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by have := hAne.card_pos; omega)
  have hcol_const : ∀ (y : Y) (hy : y ∈ B₁), ∃ β : ℝ, ∀ x ∈ A', (M x y : ℝ) = β := by
    intro y hy
    have hcol_mem : S₁.col ⟨y, hy⟩ ∈ Submodule.span ℝ (Set.range (S₁.col ∘ colIdx)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hcol_mem
    refine ⟨(∑ k ∈ c.support, c k) * (α : ℝ), fun x hx => ?_⟩
    have hpt := congrFun hc ⟨x, hA'_sub hx⟩
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, Matrix.col_apply, S₁, natToRealMat,
      Matrix.submatrix_apply, Matrix.of_apply] at hpt
    have hx_eq := (Finset.mem_filter.mp hx).2
    rw [← hpt]
    calc ∑ k ∈ c.support, c k * (M x (colIdx k).1 : ℝ)
        = ∑ k ∈ c.support, c k * (α : ℝ) :=
          Finset.sum_congr rfl fun k _ => by rw [hx_eq k]
      _ = (∑ k ∈ c.support, c k) * (α : ℝ) := (Finset.sum_mul _ _ _).symm
  let B' : Finset Y := B₁.filter (fun y => ∀ x ∈ A', M x y = α)
  have hB'_sub : B' ⊆ B := (Finset.filter_subset _ _).trans hB₁_sub
  have hbad_cols_B1 : (B₁ \ B').card * A'.card ≤
      ((A ×ˢ B).filter (fun p => M p.1 p.2 ≠ α)).card := by
    have hterm : ∀ y ∈ B₁ \ B', A'.card ≤ (A.filter (fun x => M x y ≠ α)).card := by
      intro y hy
      have hyB₁ := (Finset.mem_sdiff.mp hy).1
      have hyNot := (Finset.mem_sdiff.mp hy).2
      simp only [B', Finset.mem_filter, hyB₁, true_and, not_forall] at hyNot
      obtain ⟨x₀, hx₀, hne₀⟩ := hyNot
      obtain ⟨β, hβ⟩ := hcol_const y hyB₁
      have hβ_eq : β = (M x₀ y : ℝ) := (hβ x₀ hx₀).symm
      refine Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨hA'_sub hx, fun heq => ?_⟩
      have h1 : (M x y : ℝ) = β := hβ x hx
      rw [hβ_eq, heq] at h1
      exact hne₀ (Nat.cast_injective h1.symm)
    calc (B₁ \ B').card * A'.card
        = ∑ _y ∈ B₁ \ B', A'.card := by simp [Finset.sum_const]
      _ ≤ ∑ y ∈ B₁ \ B', colBadCount y := Finset.sum_le_sum hterm
      _ ≤ ∑ y ∈ B, colBadCount y :=
          Finset.sum_le_sum_of_subset (Finset.sdiff_subset.trans hB₁_sub)
      _ = ((A ×ˢ B).filter (fun p => M p.1 p.2 ≠ α)).card := htotal_bad
  have hB_diff_le : 14 * (B₁ \ B').card ≤ B.card := by
    have h14 : 14 * A.card ≤ 16 * r * A'.card := by
      have h16 : 16 * A'.card ≤ 16 * r * A'.card := by nlinarith [hA'_ne.card_pos]
      omega
    have hmul : 14 * (B₁ \ B').card * A.card ≤ B.card * A.card := by
      calc 14 * (B₁ \ B').card * A.card
          = (B₁ \ B').card * (14 * A.card) := by ring
        _ ≤ (B₁ \ B').card * (16 * r * A'.card) := Nat.mul_le_mul_left _ h14
        _ = (B₁ \ B').card * A'.card * (16 * r) := by ring
        _ ≤ ((A ×ˢ B).filter (fun p => M p.1 p.2 ≠ α)).card * (16 * r) :=
            Nat.mul_le_mul_right _ hbad_cols_B1
        _ ≤ A.card * B.card := halmost
        _ = B.card * A.card := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul hAne.card_pos
  have hB'_card : 3 * B.card ≤ 7 * B'.card := by
    have hsplit := Finset.card_sdiff_add_card_inter B₁ B'
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hsplit
    change (B₁ \ B').card + B'.card = B₁.card at hsplit
    omega
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by have := hBne.card_pos; omega)
  refine ⟨A', B', hA'_sub, hB'_sub, hA'_ne, hB'_ne, ?_, fun x hx y hy =>
    (Finset.mem_filter.mp hy).2 x hx⟩
  have h56 : 21 * (A.card * B.card) ≤ 56 * (A'.card * B'.card) := by
    calc 21 * (A.card * B.card)
        = (7 * A.card) * (3 * B.card) := by ring
      _ ≤ (8 * A'.card) * (7 * B'.card) := Nat.mul_le_mul hA'_card hB'_card
      _ = 56 * (A'.card * B'.card) := by ring
  omega

end PNP.BoundedSlackRankAndProtocolCore
