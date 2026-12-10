/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSSY25AdaptiveBernsteinAndSubcubeCore
import PNP.Sokolov24BottleneckCountingLB
import Mathlib.Tactic.FieldSimp

/-!
# RSSY25 Expander Closure and Bipartite CNF Lower Bound (`Lemma 22–23` and `Theorem 7`)

This module formalizes Sections 3.2 and 3.3 of:
- Artur Riazanov, Anastasia Sofronova, Dmitry Sokolov, and Weiqiang Yuan (2025),
  *Searching for Falsified Clause in Random `(log n)`-CNFs is Hard for Randomized Communication*,
  ECCC Report TR25-096 (`https://eccc.weizmann.ac.il/report/2025/096/`,
  `https://doi.org/10.48550/arXiv.2507.12124`).

It provides the greedy expander-closure construction on `SubcubeNode` trees and the resulting
lower bound against low-communication protocols solving bipartite expanding CNF search:

1. **Abstract Bipartite Expanders and Instances (Section 1):**
   - Defines `IsBipartiteGraphExpander` over any finite variable type `V`, `residualNbrs`
     after removing clause closure `T`, its neighbors `N(T)`, and fixed variables `S`, and
     `BipartiteCNFInstance` packaging Alice/Bob neighborhoods `nbrsX`, `nbrsY` together with
     coordinate-constant falsifying rectangles `rectX`, `rectY`.
   - Connects `Sokolov24BottleneckCountingLB.IsBipartiteExpander` and subset projections on
     `XDom` / `YDom`.

2. **Monotone Expander Closure (`Lemma 22` / `Lemma 26`, Section 2):**
   - Defines greedy closure `closureStep` (`argmax |B|` over subsets violating residual
     `β Δ`-expansion) and proves `closureStep_inv` directly for arbitrary monotone variable
     sets `S_u ⊆ S_v` without chain-of-singletons edge subdivision (maintaining the residual
     boundary invariant `|N(T_u) \ S_u| ≤ β Δ |T_u|` so `|T_u| ≤ |S_u| / ((α - β) Δ)`).
   - Annotates any valid `SubcubeNode` via `annotateClosure` into `ClosedSubcubeNode`,
     carrying `clX u ⊆ clX w`, `clY u ⊆ clY w`, idle preservation (`w.I = u.I → w.clX = u.clX`
     and `w.J = u.J → w.clY = u.clY`), `(r, β Δ)` residual expansion, and `|clX|, |clY|` bounds.

3. **Bipartite Subcube-Like Lower Bound (`Claims 24–25`, `Lemma 23`, Section 3):**
   - Proves `Claim 24` (`not_in_closure_falsify_le_X` / `_Y`): outside `clX` (resp. `clY`),
     residual expansion leaves at least `α Δ / 2` unfixed spread coordinates in `nbrsX i` (resp.
     `nbrsY i`), bounding falsification density on `u.X × u.Y` by `2 ^ (-γ α Δ / 2)`.
   - Proves `Claim 25` cleanly by structural induction on `ClosedSubcubeNode` via
     `inClFalsifiedCount` and `inClCoverCount` without constructing global antichain covers.
   - Combines both cases into `subcube_bipartite_cnf_error_le` (`Lemma 23`), keeping the
     explicit factor `((4 * C / (α * Δ)) + 1) * 2 ^ (-γ * α * Δ / 2)`.

4. **Main Bipartite CNF Theorem (`Theorem 7`, Section 4):**
   - Proves `exp_neg_five_lt` (`Real.exp (-5) < 1 / 140`) and combines `Lemma 17` (padded at
     `d' = max d 5`) with `Lemma 23` into `bipartite_cnf_comm_error_le` (`Theorem 7`) for
     arbitrary `VX, VY` and `γ ∈ (0, 1)` (plus specialization `γ = α`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.RSSY25ExpanderClosureAndBipartiteCore

open scoped BigOperators
open scoped Classical
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.RSSY25AdaptiveBernsteinAndSubcubeCore

/-! ## Section 1: Bipartite Graph Expanders, Residual Neighborhoods, and CNF Instances -/

section BipartiteExpanderCore

/-- Boundary expansion predicate for a bipartite graph `(Fin m, V, nbrs)`: every vertex set
`nbrs i` has cardinality at most `Δ`, and every clause subset `U` of size at most `r` has total
neighborhood of size at least `c_exp * |U|`. -/
structure IsBipartiteGraphExpander {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (r Δ : Nat) (c_exp : ℝ) : Prop where
  -- Left-degree bound `|nbrs i| ≤ Δ` for all `i : Fin m`.
  deg_le : ∀ i : Fin m, (nbrs i).card ≤ Δ
  -- Boundary expansion `c_exp * |U| ≤ |⋃_{i ∈ U} nbrs i|` whenever `|U| ≤ r`.
  expands : ∀ U : Finset (Fin m), U.card ≤ r →
    c_exp * (U.card : ℝ) ≤ ((U.biUnion nbrs).card : ℝ)

/-- Residual neighborhood of clause subset `B` after deleting clause set `T`, its neighborhood
`N(T)`, and fixed variables `S`. -/
def residualNbrs {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (T : Finset (Fin m)) (S : Finset V)
    (B : Finset (Fin m)) : Finset V :=
  (B.biUnion nbrs) \ (T.biUnion nbrs ∪ S)

/-- Two-step decomposition: deleting `(T_u, S_v)` from `B_v ∪ T` decomposes into `residualNbrs`
of `B_v` relative to `(T_u, S_v)` union `residualNbrs` of `T` relative to `(T_u ∪ B_v, S_v)`. -/
theorem residualNbrs_union_subset {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (T_u B_v T : Finset (Fin m)) (S_v : Finset V) :
    residualNbrs nbrs T_u S_v (B_v ∪ T) ⊆
      residualNbrs nbrs T_u S_v B_v ∪ residualNbrs nbrs (T_u ∪ B_v) S_v T := by
  intro x hx
  have hun : (B_v ∪ T).biUnion nbrs = B_v.biUnion nbrs ∪ T.biUnion nbrs := by
    ext v; simp [or_and_right, exists_or]
  have hun2 : (T_u ∪ B_v).biUnion nbrs = T_u.biUnion nbrs ∪ B_v.biUnion nbrs := by
    ext v; simp [or_and_right, exists_or]
  simp only [residualNbrs, Finset.mem_sdiff, hun, Finset.mem_union] at hx ⊢
  rcases hx with ⟨hxB | hxT, hnot⟩
  · exact Or.inl ⟨hxB, hnot⟩
  · by_cases hxB : x ∈ B_v.biUnion nbrs
    · exact Or.inl ⟨hxB, hnot⟩
    · exact Or.inr ⟨hxT, fun h => hnot (by
        rw [hun2, Finset.mem_union] at h
        rcases h with (hTu | hBv) | hSv
        · exact Or.inl hTu
        · exact absurd hBv hxB
        · exact Or.inr hSv)⟩

/-- Monotone exterior bound on `N(T_u ∪ B_v) \ S_v` when `S_u ⊆ S_v`. -/
theorem biUnion_union_sdiff_subset {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (T_u B_v : Finset (Fin m)) {S_u S_v : Finset V}
    (hS : S_u ⊆ S_v) :
    ((T_u ∪ B_v).biUnion nbrs) \ S_v ⊆
      (T_u.biUnion nbrs \ S_u) ∪ residualNbrs nbrs T_u S_v B_v := by
  intro x hx
  have hun : (T_u ∪ B_v).biUnion nbrs = T_u.biUnion nbrs ∪ B_v.biUnion nbrs := by
    ext v; simp [or_and_right, exists_or]
  simp only [residualNbrs, Finset.mem_sdiff, hun, Finset.mem_union] at hx ⊢
  rcases hx with ⟨hxTu | hxBv, hxSv⟩
  · exact Or.inl ⟨hxTu, fun hxSu => hxSv (hS hxSu)⟩
  · by_cases hxTu : x ∈ T_u.biUnion nbrs
    · exact Or.inl ⟨hxTu, fun hxSu => hxSv (hS hxSu)⟩
    · exact Or.inr ⟨hxBv, fun h => h.elim hxTu hxSv⟩

/-- Disjoint union upper bound on `|(T_u.biUnion nbrs) ∪ S_v|` when `S_u ⊆ S_v`. -/
theorem card_biUnion_union_le {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (T_u : Finset (Fin m)) {S_u S_v : Finset V}
    (hS : S_u ⊆ S_v) :
    (T_u.biUnion nbrs ∪ S_v).card ≤ (T_u.biUnion nbrs \ S_u).card + S_v.card := by
  have hsub : T_u.biUnion nbrs ∪ S_v ⊆ (T_u.biUnion nbrs \ S_u) ∪ S_v := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxT | hxS
    · by_cases hxSu : x ∈ S_u
      · exact Finset.mem_union_right _ (hS hxSu)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxT, hxSu⟩)
    · exact Finset.mem_union_right _ hxS
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Bipartite CNF search instance on Alice domain `VX → Bool` and Bob domain `VY → Bool`
indexed by `m` clauses: each clause `i : Fin m` carries variable neighborhoods `nbrsX i`,
`nbrsY i` together with falsifying rectangles `rectX i`, `rectY i` constant on `nbrsX i`,
`nbrsY i`. -/
structure BipartiteCNFInstance (VX VY : Type) [Fintype VX] [Fintype VY] (m : Nat) where
  -- Alice-side variable neighborhood of clause `i`.
  nbrsX : Fin m → Finset VX
  -- Bob-side variable neighborhood of clause `i`.
  nbrsY : Fin m → Finset VY
  -- Alice-side falsifying assignments of clause `i`.
  rectX : Fin m → Finset (VX → Bool)
  -- Bob-side falsifying assignments of clause `i`.
  rectY : Fin m → Finset (VY → Bool)
  -- Every assignment in `rectX i` agrees on all variables in `nbrsX i`.
  rectX_const : ∀ i : Fin m, ∀ x₁ ∈ rectX i, ∀ x₂ ∈ rectX i, ∀ v ∈ nbrsX i, x₁ v = x₂ v
  -- Every assignment in `rectY i` agrees on all variables in `nbrsY i`.
  rectY_const : ∀ i : Fin m, ∀ y₁ ∈ rectY i, ∀ y₂ ∈ rectY i, ∀ w ∈ nbrsY i, y₁ w = y₂ w

/-- Boolean falsification predicate of clause `i` in `inst` on pair `(x, y)`. -/
def BipartiteCNFInstance.falsifies {VX VY : Type} [Fintype VX] [Fintype VY] {m : Nat}
    (inst : BipartiteCNFInstance VX VY m) (x : VX → Bool) (y : VY → Bool) (i : Fin m) : Bool :=
  decide (x ∈ inst.rectX i ∧ y ∈ inst.rectY i)

/-- Equivalence for `BipartiteCNFInstance.falsifies`. -/
theorem BipartiteCNFInstance.falsifies_eq_true_iff {VX VY : Type} [Fintype VX] [Fintype VY]
    {m : Nat} (inst : BipartiteCNFInstance VX VY m) (x : VX → Bool) (y : VY → Bool)
    (i : Fin m) :
    inst.falsifies x y i = true ↔ x ∈ inst.rectX i ∧ y ∈ inst.rectY i := by
  simp [BipartiteCNFInstance.falsifies]

/-- Lift an `IsBipartiteGraphExpander` along an injection into a possibly larger variable
type `V'` without changing clause neighborhoods or sizes. -/
theorem isBipartiteGraphExpander_map {V V' : Type} [DecidableEq V] [DecidableEq V'] {m : Nat}
    {nbrs : Fin m → Finset V} {r Δ : Nat} {c_exp : ℝ}
    (hexp : IsBipartiteGraphExpander nbrs r Δ c_exp) (f : V ↪ V') :
    IsBipartiteGraphExpander (fun i => (nbrs i).map f) r Δ c_exp where
  deg_le i := by simpa using hexp.deg_le i
  expands U hU := by
    have heq : (U.biUnion (fun i => (nbrs i).map f)) = (U.biUnion nbrs).map f := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨i, hiU, w, hw, rfl⟩
        exact ⟨w, ⟨i, hiU, hw⟩, rfl⟩
      · rintro ⟨w, ⟨i, hiU, hw⟩, rfl⟩
        exact ⟨i, hiU, w, hw, rfl⟩
    rw [heq, Finset.card_map]
    exact hexp.expands U hU

end BipartiteExpanderCore

/-! ## Section 2: Monotone Expander Closure (`Lemma 22` / `Lemma 26`) -/

section ExpanderClosure

private noncomputable def badCloseCands {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (r Δ : Nat) (β : ℝ)
    (T_u : Finset (Fin m)) (S_v : Finset V) : Finset (Finset (Fin m)) :=
  (Finset.univ \ T_u).powerset.filter (fun B =>
    B.card ≤ r ∧ ((residualNbrs nbrs T_u S_v B).card : ℝ) ≤ β * (Δ : ℝ) * (B.card : ℝ))

private theorem empty_mem_badCloseCands {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (r Δ : Nat) (β : ℝ)
    (T_u : Finset (Fin m)) (S_v : Finset V) :
    ∅ ∈ badCloseCands nbrs r Δ β T_u S_v := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le r, ?_⟩
  simp [residualNbrs]

private noncomputable def maxBadClosePiece {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (r Δ : Nat) (β : ℝ)
    (T_u : Finset (Fin m)) (S_v : Finset V) : Finset (Fin m) :=
  Classical.choose
    (Finset.exists_max_image (badCloseCands nbrs r Δ β T_u S_v) Finset.card
      ⟨∅, empty_mem_badCloseCands nbrs r Δ β T_u S_v⟩)

private theorem maxBadClosePiece_spec {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (r Δ : Nat) (β : ℝ)
    (T_u : Finset (Fin m)) (S_v : Finset V) :
    let B := maxBadClosePiece nbrs r Δ β T_u S_v
    B ∈ badCloseCands nbrs r Δ β T_u S_v ∧
      ∀ B' ∈ badCloseCands nbrs r Δ β T_u S_v, B'.card ≤ B.card :=
  Classical.choose_spec
    (Finset.exists_max_image (badCloseCands nbrs r Δ β T_u S_v) Finset.card
      ⟨∅, empty_mem_badCloseCands nbrs r Δ β T_u S_v⟩)

/-- Greedy expander-closure step: extends `T_u` when moving from `S_u` to `S_v` (`S_u ⊆ S_v`);
returns `T_u` unchanged when `S_v = S_u` so idle-player steps preserve closure sets identically. -/
noncomputable def closureStep {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (r Δ : Nat) (β : ℝ)
    (T_u : Finset (Fin m)) (S_u S_v : Finset V) : Finset (Fin m) :=
  if S_v = S_u then T_u else T_u ∪ maxBadClosePiece nbrs r Δ β T_u S_v

/-- Closure monotonicity: `T_u ⊆ closureStep nbrs r Δ β T_u S_u S_v`. -/
theorem subset_closureStep {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (r Δ : Nat) (β : ℝ)
    (T_u : Finset (Fin m)) (S_u S_v : Finset V) :
    T_u ⊆ closureStep nbrs r Δ β T_u S_u S_v := by
  dsimp only [closureStep]
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.subset_union_left

/-- Idle preservation: when `S_v = S_u`, `closureStep` leaves `T_u` completely unchanged. -/
theorem closureStep_eq_self {V : Type} [DecidableEq V] {m : Nat}
    (nbrs : Fin m → Finset V) (r Δ : Nat) (β : ℝ)
    (T_u : Finset (Fin m)) (S : Finset V) :
    closureStep nbrs r Δ β T_u S S = T_u := by
  simp [closureStep]

/-- Inductive single-step invariant for `closureStep`: works directly for arbitrary monotone
sets `S_u ⊆ S_v` without splitting edges into singletons. -/
theorem closureStep_inv {V : Type} [DecidableEq V] {m r Δ : Nat}
    {nbrs : Fin m → Finset V} {α β C : ℝ}
    (hΔ : 0 < Δ) (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1)
    (hexp : IsBipartiteGraphExpander nbrs r Δ (α * (Δ : ℝ)))
    (hC_ub : C ≤ (α - β) ^ 2 * (r : ℝ) * (Δ : ℝ) / 4)
    {T_u : Finset (Fin m)} {S_u S_v : Finset V}
    (hS_sub : S_u ⊆ S_v) (hSv_le : (S_v.card : ℝ) ≤ C)
    (hTu_r : T_u.card ≤ r)
    (hTu_bd : ((T_u.biUnion nbrs \ S_u).card : ℝ) ≤ β * (Δ : ℝ) * (T_u.card : ℝ))
    (hTu_sz : (T_u.card : ℝ) ≤ (S_u.card : ℝ) / ((α - β) * (Δ : ℝ)))
    (hTu_exp : ∀ T : Finset (Fin m), Disjoint T T_u → T.card ≤ r →
      β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrs T_u S_u T).card : ℝ)) :
    let T_v := closureStep nbrs r Δ β T_u S_u S_v
    T_u ⊆ T_v ∧
    T_v.card ≤ r ∧
    ((T_v.biUnion nbrs \ S_v).card : ℝ) ≤ β * (Δ : ℝ) * (T_v.card : ℝ) ∧
    (T_v.card : ℝ) ≤ (S_v.card : ℝ) / ((α - β) * (Δ : ℝ)) ∧
    (∀ T : Finset (Fin m), Disjoint T T_v → T.card ≤ r →
      β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrs T_v S_v T).card : ℝ)) := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  have hαβΔ : 0 < (α - β) * (Δ : ℝ) := mul_pos hαβ hΔr
  have hαβ1 : α - β ≤ 1 := by linarith
  by_cases hSeq : S_v = S_u
  · subst hSeq
    simp only [closureStep, ↓reduceIte]
    exact ⟨Finset.Subset.refl _, hTu_r, hTu_bd, hTu_sz, hTu_exp⟩
  · have hTv_eq : closureStep nbrs r Δ β T_u S_u S_v =
        T_u ∪ maxBadClosePiece nbrs r Δ β T_u S_v := by
      simp [closureStep, hSeq]
    dsimp only
    rw [hTv_eq]
    let B_v := maxBadClosePiece nbrs r Δ β T_u S_v
    have hBv_all := maxBadClosePiece_spec nbrs r Δ β T_u S_v
    have hBv_cand := hBv_all.1
    simp only [badCloseCands, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_sdiff] at hBv_cand
    have hBv_disj : Disjoint B_v T_u := hBv_cand.1.2
    have hBv_r : B_v.card ≤ r := hBv_cand.2.1
    have hBv_res : ((residualNbrs nbrs T_u S_v B_v).card : ℝ) ≤ β * (Δ : ℝ) * (B_v.card : ℝ) :=
      hBv_cand.2.2
    have hTu_plus_Sv : ((T_u.biUnion nbrs ∪ S_v).card : ℝ) ≤
        (α / (α - β)) * (S_v.card : ℝ) := by
      have hcard_u := card_biUnion_union_le nbrs T_u hS_sub
      have hcard_ur : ((T_u.biUnion nbrs ∪ S_v).card : ℝ) ≤
          ((T_u.biUnion nbrs \ S_u).card : ℝ) + (S_v.card : ℝ) := by exact_mod_cast hcard_u
      have hSu_le_Sv : (S_u.card : ℝ) ≤ (S_v.card : ℝ) := by exact_mod_cast Finset.card_le_card hS_sub
      have hβ_bd : β * (Δ : ℝ) * (T_u.card : ℝ) ≤ (β / (α - β)) * (S_v.card : ℝ) := by
        have h1 : β * (Δ : ℝ) * (T_u.card : ℝ) ≤
            β * (Δ : ℝ) * ((S_u.card : ℝ) / ((α - β) * (Δ : ℝ))) :=
          mul_le_mul_of_nonneg_left hTu_sz (mul_pos hβ0 hΔr).le
        have h2 : β * (Δ : ℝ) * ((S_u.card : ℝ) / ((α - β) * (Δ : ℝ))) =
            (β / (α - β)) * (S_u.card : ℝ) := by
          have hΔne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔr
          have hαβne : α - β ≠ 0 := ne_of_gt hαβ
          field_simp [hΔne, hαβne]
        have h3 : (β / (α - β)) * (S_u.card : ℝ) ≤ (β / (α - β)) * (S_v.card : ℝ) :=
          mul_le_mul_of_nonneg_left hSu_le_Sv (div_pos hβ0 hαβ).le
        linarith
      have hfrac : (β / (α - β)) * (S_v.card : ℝ) + (S_v.card : ℝ) =
          (α / (α - β)) * (S_v.card : ℝ) := by
        have hαβne : α - β ≠ 0 := ne_of_gt hαβ
        field_simp [hαβne]
        ring
      linarith
    have hα_over_le : (α / (α - β)) * (S_v.card : ℝ) ≤ (α - β) * (r : ℝ) * (Δ : ℝ) / 4 := by
      have hdiv_le : α / (α - β) ≤ 1 / (α - β) := div_le_div_of_nonneg_right hα1 hαβ.le
      have h1 : (α / (α - β)) * (S_v.card : ℝ) ≤ (1 / (α - β)) * C := by
        have ha : (α / (α - β)) * (S_v.card : ℝ) ≤ (α / (α - β)) * C :=
          mul_le_mul_of_nonneg_left hSv_le (div_pos (lt_trans hβ0 hβα) hαβ).le
        have hb : (α / (α - β)) * C ≤ (1 / (α - β)) * C :=
          mul_le_mul_of_nonneg_right hdiv_le (le_trans (Nat.cast_nonneg _) hSv_le)
        exact le_trans ha hb
      have h2 : (1 / (α - β)) * C ≤ (1 / (α - β)) * ((α - β) ^ 2 * (r : ℝ) * (Δ : ℝ) / 4) :=
        mul_le_mul_of_nonneg_left hC_ub (div_pos one_pos hαβ).le
      have h3 : (1 / (α - β)) * ((α - β) ^ 2 * (r : ℝ) * (Δ : ℝ) / 4) =
          (α - β) * (r : ℝ) * (Δ : ℝ) / 4 := by
        have hαβne : α - β ≠ 0 := ne_of_gt hαβ
        field_simp [hαβne]
      linarith
    have hBv_sub_r4 : (B_v.card : ℝ) ≤ (r : ℝ) / 4 := by
      have hNBv_exp := hexp.expands B_v hBv_r
      have hNBv_split : B_v.biUnion nbrs ⊆
          residualNbrs nbrs T_u S_v B_v ∪ (T_u.biUnion nbrs ∪ S_v) := by
        intro x hx
        by_cases h : x ∈ T_u.biUnion nbrs ∪ S_v
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      have hNBv_card : ((B_v.biUnion nbrs).card : ℝ) ≤
          ((residualNbrs nbrs T_u S_v B_v).card : ℝ) + ((T_u.biUnion nbrs ∪ S_v).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hNBv_split) (Finset.card_union_le _ _)
      have hmul_le : (α - β) * (Δ : ℝ) * (B_v.card : ℝ) ≤ (α - β) * (r : ℝ) * (Δ : ℝ) / 4 := by
        linarith
      have hdiv := (le_div_iff₀ hαβΔ).mpr (by linarith : (B_v.card : ℝ) * ((α - β) * (Δ : ℝ)) ≤
        (α - β) * (r : ℝ) * (Δ : ℝ) / 4)
      have hr4 : ((α - β) * (r : ℝ) * (Δ : ℝ) / 4) / ((α - β) * (Δ : ℝ)) = (r : ℝ) / 4 := by
        have hΔne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔr
        have hαβne : α - β ≠ 0 := ne_of_gt hαβ
        field_simp [hΔne, hαβne]
      linarith
    have hTu_le_r4 : (T_u.card : ℝ) ≤ (r : ℝ) / 4 := by
      have hSu_le_C : (S_u.card : ℝ) ≤ C :=
        le_trans (by exact_mod_cast Finset.card_le_card hS_sub) hSv_le
      have h1 : (T_u.card : ℝ) ≤ ((α - β) ^ 2 * (r : ℝ) * (Δ : ℝ) / 4) / ((α - β) * (Δ : ℝ)) :=
        le_trans hTu_sz (div_le_div_of_nonneg_right (le_trans hSu_le_C hC_ub) hαβΔ.le)
      have h2 : ((α - β) ^ 2 * (r : ℝ) * (Δ : ℝ) / 4) / ((α - β) * (Δ : ℝ)) =
          (α - β) * (r : ℝ) / 4 := by
        have hΔne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔr
        have hαβne : α - β ≠ 0 := ne_of_gt hαβ
        field_simp [hΔne, hαβne]
      have h3 : (α - β) * (r : ℝ) / 4 ≤ (r : ℝ) / 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
      linarith
    have hTv_card : (T_u ∪ B_v).card = T_u.card + B_v.card :=
      Finset.card_union_of_disjoint hBv_disj.symm
    have hTv_le_r2 : ((T_u ∪ B_v).card : ℝ) ≤ (r : ℝ) / 2 := by
      rw [hTv_card, Nat.cast_add]
      linarith
    have hTv_le_r : (T_u ∪ B_v).card ≤ r := by
      have hr_cast : ((T_u ∪ B_v).card : ℝ) ≤ (r : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) r]
      exact Nat.cast_le.mp hr_cast
    have hTv_bd : (((T_u ∪ B_v).biUnion nbrs \ S_v).card : ℝ) ≤
        β * (Δ : ℝ) * ((T_u ∪ B_v).card : ℝ) := by
      have hsub := biUnion_union_sdiff_subset nbrs T_u B_v hS_sub
      have hle_n : (((T_u ∪ B_v).biUnion nbrs \ S_v).card : ℝ) ≤
          ((T_u.biUnion nbrs \ S_u).card : ℝ) + ((residualNbrs nbrs T_u S_v B_v).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rw [hTv_card, Nat.cast_add]
      nlinarith
    have hTv_sz : ((T_u ∪ B_v).card : ℝ) ≤ (S_v.card : ℝ) / ((α - β) * (Δ : ℝ)) := by
      have hNTv_exp := hexp.expands (T_u ∪ B_v) hTv_le_r
      have hNTv_split : (T_u ∪ B_v).biUnion nbrs ⊆ ((T_u ∪ B_v).biUnion nbrs \ S_v) ∪ S_v := by
        intro x hx
        by_cases hxS : x ∈ S_v
        · exact Finset.mem_union_right _ hxS
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      have hNTv_card : (((T_u ∪ B_v).biUnion nbrs).card : ℝ) ≤
          (((T_u ∪ B_v).biUnion nbrs \ S_v).card : ℝ) + (S_v.card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hNTv_split) (Finset.card_union_le _ _)
      have hmul_le : (T_u ∪ B_v).card * ((α - β) * (Δ : ℝ)) ≤ (S_v.card : ℝ) := by linarith
      exact (le_div_iff₀ hαβΔ).mpr hmul_le
    have hTv_plus_Sv : (((T_u ∪ B_v).biUnion nbrs ∪ S_v).card : ℝ) ≤
        (α - β) * (r : ℝ) * (Δ : ℝ) / 4 := by
      have hsplit : (T_u ∪ B_v).biUnion nbrs ∪ S_v ⊆ ((T_u ∪ B_v).biUnion nbrs \ S_v) ∪ S_v := by
        intro x hx
        by_cases hxS : x ∈ S_v
        · exact Finset.mem_union_right _ hxS
        · rcases Finset.mem_union.mp hx with h | h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hxS⟩)
          · exact absurd h hxS
      have hcard_le : (((T_u ∪ B_v).biUnion nbrs ∪ S_v).card : ℝ) ≤
          (((T_u ∪ B_v).biUnion nbrs \ S_v).card : ℝ) + (S_v.card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsplit) (Finset.card_union_le _ _)
      have hβ_bd : β * (Δ : ℝ) * ((T_u ∪ B_v).card : ℝ) ≤ (β / (α - β)) * (S_v.card : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hTv_sz (mul_pos hβ0 hΔr).le
        have h2 : β * (Δ : ℝ) * ((S_v.card : ℝ) / ((α - β) * (Δ : ℝ))) =
            (β / (α - β)) * (S_v.card : ℝ) := by
          have hΔne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔr
          have hαβne : α - β ≠ 0 := ne_of_gt hαβ
          field_simp [hΔne, hαβne]
        linarith
      have hfrac : (β / (α - β)) * (S_v.card : ℝ) + (S_v.card : ℝ) =
          (α / (α - β)) * (S_v.card : ℝ) := by
        have hαβne : α - β ≠ 0 := ne_of_gt hαβ
        field_simp [hαβne]
        ring
      linarith
    refine ⟨Finset.subset_union_left, hTv_le_r, hTv_bd, hTv_sz, ?_⟩
    intro T hT_disj hT_r
    by_contra hlt
    push Not at hlt
    have hT_pos : 0 < T.card := by
      by_contra h0
      have hz : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hz
      simp [residualNbrs] at hlt
    have hNT_exp := hexp.expands T hT_r
    have hNT_split : T.biUnion nbrs ⊆
        residualNbrs nbrs (T_u ∪ B_v) S_v T ∪ ((T_u ∪ B_v).biUnion nbrs ∪ S_v) := by
      intro x hx
      by_cases h : x ∈ (T_u ∪ B_v).biUnion nbrs ∪ S_v
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have hNT_card : ((T.biUnion nbrs).card : ℝ) ≤
        ((residualNbrs nbrs (T_u ∪ B_v) S_v T).card : ℝ) +
          (((T_u ∪ B_v).biUnion nbrs ∪ S_v).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hNT_split) (Finset.card_union_le _ _)
    have hT_lt_r4 : (T.card : ℝ) < (r : ℝ) / 4 := by
      have hmul_lt : (T.card : ℝ) * ((α - β) * (Δ : ℝ)) < (α - β) * (r : ℝ) * (Δ : ℝ) / 4 := by
        linarith
      have hdiv := (lt_div_iff₀ hαβΔ).mpr hmul_lt
      have hr4 : ((α - β) * (r : ℝ) * (Δ : ℝ) / 4) / ((α - β) * (Δ : ℝ)) = (r : ℝ) / 4 := by
        have hΔne : (Δ : ℝ) ≠ 0 := ne_of_gt hΔr
        have hαβne : α - β ≠ 0 := ne_of_gt hαβ
        field_simp [hΔne, hαβne]
      linarith
    have hBvT_disj : Disjoint B_v T :=
      Disjoint.symm (Finset.disjoint_union_right.mp hT_disj).2
    have hTu_BvT_disj : Disjoint (B_v ∪ T) T_u := by
      rw [Finset.disjoint_union_left]
      exact ⟨hBv_disj, (Finset.disjoint_union_right.mp hT_disj).1⟩
    have hBvT_r : (B_v ∪ T).card ≤ r := by
      have hcard_eq : (B_v ∪ T).card = B_v.card + T.card := Finset.card_union_of_disjoint hBvT_disj
      have hrcast : ((B_v ∪ T).card : ℝ) ≤ (r : ℝ) := by
        rw [hcard_eq, Nat.cast_add]
        linarith [Nat.cast_nonneg (α := ℝ) r]
      exact Nat.cast_le.mp hrcast
    have hBvT_res : ((residualNbrs nbrs T_u S_v (B_v ∪ T)).card : ℝ) ≤
        β * (Δ : ℝ) * ((B_v ∪ T).card : ℝ) := by
      have hsub := residualNbrs_union_subset nbrs T_u B_v T S_v
      have hle_n : ((residualNbrs nbrs T_u S_v (B_v ∪ T)).card : ℝ) ≤
          ((residualNbrs nbrs T_u S_v B_v).card : ℝ) +
            ((residualNbrs nbrs (T_u ∪ B_v) S_v T).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rw [Finset.card_union_of_disjoint hBvT_disj, Nat.cast_add]
      linarith
    have hBvT_mem : B_v ∪ T ∈ badCloseCands nbrs r Δ β T_u S_v := by
      simp only [badCloseCands, Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
      exact ⟨⟨Finset.subset_univ _, hTu_BvT_disj⟩, hBvT_r, hBvT_res⟩
    have hmax_le : (B_v ∪ T).card ≤ B_v.card := hBv_all.2 (B_v ∪ T) hBvT_mem
    rw [Finset.card_union_of_disjoint hBvT_disj] at hmax_le
    omega

/-- `SubcubeNode` annotated at every node with Alice/Bob expander closures `(clX, clY)`. -/
inductive ClosedSubcubeNode (VX VY α : Type) (m : Nat) where
  | leaf (X : Finset (VX → Bool)) (Y : Finset (VY → Bool))
         (I : Finset VX) (J : Finset VY) (out : α)
         (clX clY : Finset (Fin m))
  | branch (X : Finset (VX → Bool)) (Y : Finset (VY → Bool))
           (I : Finset VX) (J : Finset VY) (aliceMoved : Bool)
           (clX clY : Finset (Fin m))
           (children : List (ClosedSubcubeNode VX VY α m))

/-- Alice active set at a `ClosedSubcubeNode`. -/
def ClosedSubcubeNode.X {VX VY α : Type} {m : Nat} :
    ClosedSubcubeNode VX VY α m → Finset (VX → Bool)
  | .leaf X _ _ _ _ _ _ => X
  | .branch X _ _ _ _ _ _ _ => X

/-- Bob active set at a `ClosedSubcubeNode`. -/
def ClosedSubcubeNode.Y {VX VY α : Type} {m : Nat} :
    ClosedSubcubeNode VX VY α m → Finset (VY → Bool)
  | .leaf _ Y _ _ _ _ _ => Y
  | .branch _ Y _ _ _ _ _ _ => Y

/-- Alice fixed coordinate set at a `ClosedSubcubeNode`. -/
def ClosedSubcubeNode.I {VX VY α : Type} {m : Nat} :
    ClosedSubcubeNode VX VY α m → Finset VX
  | .leaf _ _ I _ _ _ _ => I
  | .branch _ _ I _ _ _ _ _ => I

/-- Bob fixed coordinate set at a `ClosedSubcubeNode`. -/
def ClosedSubcubeNode.J {VX VY α : Type} {m : Nat} :
    ClosedSubcubeNode VX VY α m → Finset VY
  | .leaf _ _ _ J _ _ _ => J
  | .branch _ _ _ J _ _ _ _ => J

/-- Alice closure clause set `Cl^X(v)` at a `ClosedSubcubeNode`. -/
def ClosedSubcubeNode.clX {VX VY α : Type} {m : Nat} :
    ClosedSubcubeNode VX VY α m → Finset (Fin m)
  | .leaf _ _ _ _ _ clX _ => clX
  | .branch _ _ _ _ _ clX _ _ => clX

/-- Bob closure clause set `Cl^Y(v)` at a `ClosedSubcubeNode`. -/
def ClosedSubcubeNode.clY {VX VY α : Type} {m : Nat} :
    ClosedSubcubeNode VX VY α m → Finset (Fin m)
  | .leaf _ _ _ _ _ _ clY => clY
  | .branch _ _ _ _ _ _ clY _ => clY

/-- Covered input pairs across all leaves of a `ClosedSubcubeNode`. -/
noncomputable def ClosedSubcubeNode.coveredPairs {VX VY α : Type} [DecidableEq VX] [DecidableEq VY]
    {m : Nat} : ClosedSubcubeNode VX VY α m → Finset ((VX → Bool) × (VY → Bool))
  | .leaf X Y _ _ _ _ _ => X ×ˢ Y
  | .branch _ _ _ _ _ _ _ children =>
      children.foldr (fun w acc => w.coveredPairs ∪ acc) ∅

/-- Membership characterization for `ClosedSubcubeNode.coveredPairs` at a branch node. -/
theorem ClosedSubcubeNode.mem_coveredPairs_branch {VX VY α : Type} [DecidableEq VX] [DecidableEq VY]
    {m : Nat} (X : Finset (VX → Bool)) (Y : Finset (VY → Bool)) (I : Finset VX) (J : Finset VY)
    (aliceMoved : Bool) (clX clY : Finset (Fin m)) (children : List (ClosedSubcubeNode VX VY α m))
    (p : (VX → Bool) × (VY → Bool)) :
    p ∈ (ClosedSubcubeNode.branch X Y I J aliceMoved clX clY children).coveredPairs ↔
      ∃ w ∈ children, p ∈ w.coveredPairs := by
  induction children with
  | nil => simp [ClosedSubcubeNode.coveredPairs]
  | cons c cs ih =>
      simp only [ClosedSubcubeNode.coveredPairs, List.foldr_cons, Finset.mem_union, List.mem_cons,
        exists_eq_or_imp] at ih ⊢
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (ih.mp h)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (ih.mpr h)

/-- Leaf soundness against deterministic protocol `prot` for `ClosedSubcubeNode`. -/
def ClosedLeafAgrees {VX VY α : Type} {m : Nat}
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) α) : ClosedSubcubeNode VX VY α m → Prop
  | .leaf X Y _ _ out _ _ => ∀ x ∈ X, ∀ y ∈ Y, prot.eval x y = out
  | .branch _ _ _ _ _ _ _ children => ∀ w ∈ children, ClosedLeafAgrees prot w

/-- Full validity invariant for a `ClosedSubcubeNode`: combines `IsValidSubcubeTree` rectangle
and structure conditions with monotone residual expander closure properties on both sides. -/
inductive IsValidClosedSubcubeTree {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m : Nat}
    (nbrsX : Fin m → Finset VX) (nbrsY : Fin m → Finset VY)
    (γ C : ℝ) (r Δ : Nat) (α_exp β : ℝ) : ClosedSubcubeNode VX VY α m → Prop where
  | leaf {X Y I J out clX clY} :
      IsStructured γ X I → IsStructured γ Y J →
      (I.card + J.card : ℝ) ≤ C →
      clX.card ≤ r → clY.card ≤ r →
      (clX.card : ℝ) ≤ (I.card : ℝ) / ((α_exp - β) * (Δ : ℝ)) →
      (clY.card : ℝ) ≤ (J.card : ℝ) / ((α_exp - β) * (Δ : ℝ)) →
      (∀ T : Finset (Fin m), Disjoint T clX → T.card ≤ r →
        β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrsX clX I T).card : ℝ)) →
      (∀ T : Finset (Fin m), Disjoint T clY → T.card ≤ r →
        β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrsY clY J T).card : ℝ)) →
      IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β (.leaf X Y I J out clX clY)
  | branch {X Y I J aliceMoved clX clY children} :
      IsStructured γ X I → IsStructured γ Y J →
      (I.card + J.card : ℝ) ≤ C →
      clX.card ≤ r → clY.card ≤ r →
      (clX.card : ℝ) ≤ (I.card : ℝ) / ((α_exp - β) * (Δ : ℝ)) →
      (clY.card : ℝ) ≤ (J.card : ℝ) / ((α_exp - β) * (Δ : ℝ)) →
      (∀ T : Finset (Fin m), Disjoint T clX → T.card ≤ r →
        β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrsX clX I T).card : ℝ)) →
      (∀ T : Finset (Fin m), Disjoint T clY → T.card ≤ r →
        β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrsY clY J T).card : ℝ)) →
      (∀ w ∈ children, IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β w) →
      (∀ w ∈ children, w.X ⊆ X ∧ w.Y ⊆ Y ∧ I ⊆ w.I ∧ J ⊆ w.J ∧ clX ⊆ w.clX ∧ clY ⊆ w.clY) →
      (∀ w ∈ children,
        if aliceMoved then w.Y = Y ∧ w.J = J ∧ w.clY = clY
        else w.X = X ∧ w.I = I ∧ w.clX = clX) →
      children.Pairwise (fun w₁ w₂ => Disjoint (w₁.X ×ˢ w₁.Y) (w₂.X ×ˢ w₂.Y)) →
      IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β
        (.branch X Y I J aliceMoved clX clY children)

/-- Root invariants extracted from any valid `ClosedSubcubeNode`. -/
theorem IsValidClosedSubcubeTree.root_props {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m : Nat}
    {nbrsX : Fin m → Finset VX} {nbrsY : Fin m → Finset VY}
    {γ C : ℝ} {r Δ : Nat} {α_exp β : ℝ} {u : ClosedSubcubeNode VX VY α m}
    (hv : IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β u) :
    IsStructured γ u.X u.I ∧ IsStructured γ u.Y u.J ∧
    (u.I.card + u.J.card : ℝ) ≤ C ∧
    (u.clX.card : ℝ) ≤ (u.I.card : ℝ) / ((α_exp - β) * (Δ : ℝ)) ∧
    (u.clY.card : ℝ) ≤ (u.J.card : ℝ) / ((α_exp - β) * (Δ : ℝ)) ∧
    (∀ T : Finset (Fin m), Disjoint T u.clX → T.card ≤ r →
      β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrsX u.clX u.I T).card : ℝ)) ∧
    (∀ T : Finset (Fin m), Disjoint T u.clY → T.card ≤ r →
      β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrsY u.clY u.J T).card : ℝ)) := by
  cases hv with
  | leaf hX hY hC _ _ hclX hclY hexpX hexpY =>
      exact ⟨hX, hY, hC, hclX, hclY, hexpX, hexpY⟩
  | branch hX hY hC _ _ hclX hclY hexpX hexpY _ _ _ _ =>
      exact ⟨hX, hY, hC, hclX, hclY, hexpX, hexpY⟩

/-- Every pair in `u.coveredPairs` belongs to `u.X ×ˢ u.Y`. -/
theorem IsValidClosedSubcubeTree.coveredPairs_subset {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m : Nat}
    {nbrsX : Fin m → Finset VX} {nbrsY : Fin m → Finset VY}
    {γ C : ℝ} {r Δ : Nat} {α_exp β : ℝ} {u : ClosedSubcubeNode VX VY α m}
    (hv : IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β u) :
    u.coveredPairs ⊆ u.X ×ˢ u.Y := by
  induction hv with
  | leaf _ _ _ _ _ _ _ _ _ => simp [ClosedSubcubeNode.coveredPairs, ClosedSubcubeNode.X,
      ClosedSubcubeNode.Y]
  | branch _ _ _ _ _ _ _ _ _ _ hsub _ _ ih =>
      intro p hp
      rw [ClosedSubcubeNode.mem_coveredPairs_branch] at hp
      rcases hp with ⟨w, hw, hpw⟩
      have hpw_w := ih w hw hpw
      rcases Finset.mem_product.mp hpw_w with ⟨hpx, hpy⟩
      have hws := hsub w hw
      exact Finset.mem_product.mpr ⟨hws.1 hpx, hws.2.1 hpy⟩

/-- Top-down monotone annotation of a `SubcubeNode` with greedy expander closures `(clX, clY)`. -/
noncomputable def annotateClosure {VX VY α : Type} [DecidableEq VX] [DecidableEq VY] {m : Nat}
    (nbrsX : Fin m → Finset VX) (nbrsY : Fin m → Finset VY) (r Δ : Nat) (β : ℝ)
    (clX_p : Finset (Fin m)) (I_p : Finset VX)
    (clY_p : Finset (Fin m)) (J_p : Finset VY) :
    SubcubeNode VX VY α → ClosedSubcubeNode VX VY α m
  | .leaf X Y I J out =>
      .leaf X Y I J out (closureStep nbrsX r Δ β clX_p I_p I)
        (closureStep nbrsY r Δ β clY_p J_p J)
  | .branch X Y I J aliceMoved children =>
      let clX := closureStep nbrsX r Δ β clX_p I_p I
      let clY := closureStep nbrsY r Δ β clY_p J_p J
      .branch X Y I J aliceMoved clX clY
        (children.map (annotateClosure nbrsX nbrsY r Δ β clX I clY J))

private theorem annotateClosure_root_fields {VX VY α : Type} [DecidableEq VX] [DecidableEq VY]
    {m : Nat} (nbrsX : Fin m → Finset VX) (nbrsY : Fin m → Finset VY) (r Δ : Nat) (β : ℝ)
    (clX_p : Finset (Fin m)) (I_p : Finset VX) (clY_p : Finset (Fin m)) (J_p : Finset VY)
    (t : SubcubeNode VX VY α) :
    (annotateClosure nbrsX nbrsY r Δ β clX_p I_p clY_p J_p t).X = t.X ∧
    (annotateClosure nbrsX nbrsY r Δ β clX_p I_p clY_p J_p t).Y = t.Y ∧
    (annotateClosure nbrsX nbrsY r Δ β clX_p I_p clY_p J_p t).I = t.I ∧
    (annotateClosure nbrsX nbrsY r Δ β clX_p I_p clY_p J_p t).J = t.J ∧
    (annotateClosure nbrsX nbrsY r Δ β clX_p I_p clY_p J_p t).clX =
      closureStep nbrsX r Δ β clX_p I_p t.I ∧
    (annotateClosure nbrsX nbrsY r Δ β clX_p I_p clY_p J_p t).clY =
      closureStep nbrsY r Δ β clY_p J_p t.J := by
  cases t <;> rw [annotateClosure] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem annotateClosure_coveredPairs {VX VY α : Type} [DecidableEq VX] [DecidableEq VY]
    {m : Nat} (nbrsX : Fin m → Finset VX) (nbrsY : Fin m → Finset VY) (r Δ : Nat) (β : ℝ) :
    ∀ (t : SubcubeNode VX VY α) (clX_p : Finset (Fin m)) (I_p : Finset VX)
      (clY_p : Finset (Fin m)) (J_p : Finset VY),
      (annotateClosure nbrsX nbrsY r Δ β clX_p I_p clY_p J_p t).coveredPairs = t.coveredPairs
  | .leaf _ _ _ _ _, _, _, _, _ => by
      rw [annotateClosure, ClosedSubcubeNode.coveredPairs, SubcubeNode.coveredPairs]
  | .branch X Y I J aliceMoved children, clX_p, I_p, clY_p, J_p => by
      rw [annotateClosure]
      ext p
      rw [ClosedSubcubeNode.mem_coveredPairs_branch, SubcubeNode.mem_coveredPairs_branch]
      simp only [List.mem_map]
      constructor
      · rintro ⟨w, ⟨c, hc, rfl⟩, hpw⟩
        rw [annotateClosure_coveredPairs nbrsX nbrsY r Δ β c] at hpw
        exact ⟨c, hc, hpw⟩
      · rintro ⟨c, hc, hpc⟩
        refine ⟨annotateClosure nbrsX nbrsY r Δ β
          (closureStep nbrsX r Δ β clX_p I_p I) I
          (closureStep nbrsY r Δ β clY_p J_p J) J c, ⟨c, hc, rfl⟩, ?_⟩
        rw [annotateClosure_coveredPairs]
        exact hpc

private theorem annotateClosure_leavesAgree {VX VY α : Type} [DecidableEq VX] [DecidableEq VY]
    {m : Nat} (nbrsX : Fin m → Finset VX) (nbrsY : Fin m → Finset VY) (r Δ : Nat) (β : ℝ)
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) α) :
    ∀ (t : SubcubeNode VX VY α) (clX_p : Finset (Fin m)) (I_p : Finset VX)
      (clY_p : Finset (Fin m)) (J_p : Finset VY),
      SubcubeLeafAgrees prot t →
      ClosedLeafAgrees prot (annotateClosure nbrsX nbrsY r Δ β clX_p I_p clY_p J_p t)
  | .leaf _ _ _ _ _, _, _, _, _, hag => by
      rw [annotateClosure, ClosedLeafAgrees]
      rw [SubcubeLeafAgrees] at hag
      exact hag
  | .branch _ _ _ _ _ _, _, _, _, _, hag => by
      rw [annotateClosure, ClosedLeafAgrees]
      rw [SubcubeLeafAgrees] at hag
      intro w hw
      simp only [List.mem_map] at hw
      rcases hw with ⟨c, hc, rfl⟩
      exact annotateClosure_leavesAgree nbrsX nbrsY r Δ β prot c _ _ _ _ (hag c hc)

private theorem annotateClosure_valid_aux {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m r Δ : Nat}
    {nbrsX : Fin m → Finset VX} {nbrsY : Fin m → Finset VY} {γ C α_exp β : ℝ}
    (hΔ : 0 < Δ) (hβ0 : 0 < β) (hβα : β < α_exp) (hα1 : α_exp ≤ 1)
    (hexpX : IsBipartiteGraphExpander nbrsX r Δ (α_exp * (Δ : ℝ)))
    (hexpY : IsBipartiteGraphExpander nbrsY r Δ (α_exp * (Δ : ℝ)))
    (hC_ub : C ≤ (α_exp - β) ^ 2 * (r : ℝ) * (Δ : ℝ) / 4) :
    ∀ {t : SubcubeNode VX VY α} (_ : IsValidSubcubeTree γ C t)
      {clX_p : Finset (Fin m)} {I_p : Finset VX}
      {clY_p : Finset (Fin m)} {J_p : Finset VY},
      I_p ⊆ t.I → J_p ⊆ t.J →
      clX_p.card ≤ r → clY_p.card ≤ r →
      ((clX_p.biUnion nbrsX \ I_p).card : ℝ) ≤ β * (Δ : ℝ) * (clX_p.card : ℝ) →
      ((clY_p.biUnion nbrsY \ J_p).card : ℝ) ≤ β * (Δ : ℝ) * (clY_p.card : ℝ) →
      (clX_p.card : ℝ) ≤ (I_p.card : ℝ) / ((α_exp - β) * (Δ : ℝ)) →
      (clY_p.card : ℝ) ≤ (J_p.card : ℝ) / ((α_exp - β) * (Δ : ℝ)) →
      (∀ T : Finset (Fin m), Disjoint T clX_p → T.card ≤ r →
        β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrsX clX_p I_p T).card : ℝ)) →
      (∀ T : Finset (Fin m), Disjoint T clY_p → T.card ≤ r →
        β * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrsY clY_p J_p T).card : ℝ)) →
      IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β
        (annotateClosure nbrsX nbrsY r Δ β clX_p I_p clY_p J_p t)
  | .leaf X Y I J out, hv, clX_p, I_p, clY_p, J_p,
      hIp, hJp, hXr, hYr, hXbd, hYbd, hXsz, hYsz, hXexp, hYexp => by
      cases hv with
      | leaf hX hY hC =>
          rw [annotateClosure]
          have hI_le : (I.card : ℝ) ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) J.card]
          have hJ_le : (J.card : ℝ) ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) I.card]
          have hsX := closureStep_inv hΔ hβ0 hβα hα1 hexpX hC_ub hIp hI_le hXr hXbd hXsz hXexp
          have hsY := closureStep_inv hΔ hβ0 hβα hα1 hexpY hC_ub hJp hJ_le hYr hYbd hYsz hYexp
          exact IsValidClosedSubcubeTree.leaf hX hY hC hsX.2.1 hsY.2.1
            hsX.2.2.2.1 hsY.2.2.2.1 hsX.2.2.2.2 hsY.2.2.2.2
  | .branch X Y I J aliceMoved children, hv, clX_p, I_p, clY_p, J_p,
      hIp, hJp, hXr, hYr, hXbd, hYbd, hXsz, hYsz, hXexp, hYexp => by
      cases hv with
      | branch hX hY hC hchild hsub hidle hpw =>
          have hI_le : (I.card : ℝ) ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) J.card]
          have hJ_le : (J.card : ℝ) ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) I.card]
          have hsX := closureStep_inv hΔ hβ0 hβα hα1 hexpX hC_ub hIp hI_le hXr hXbd hXsz hXexp
          have hsY := closureStep_inv hΔ hβ0 hβα hα1 hexpY hC_ub hJp hJ_le hYr hYbd hYsz hYexp
          let clX := closureStep nbrsX r Δ β clX_p I_p I
          let clY := closureStep nbrsY r Δ β clY_p J_p J
          rw [annotateClosure]
          refine IsValidClosedSubcubeTree.branch hX hY hC hsX.2.1 hsY.2.1
            hsX.2.2.2.1 hsY.2.2.2.1 hsX.2.2.2.2 hsY.2.2.2.2 ?_ ?_ ?_ ?_
          · intro w hw
            simp only [List.mem_map] at hw
            rcases hw with ⟨c, hc, rfl⟩
            have hcsub := hsub c hc
            exact annotateClosure_valid_aux hΔ hβ0 hβα hα1 hexpX hexpY hC_ub (hchild c hc)
              hcsub.2.2.1 hcsub.2.2.2 hsX.2.1 hsY.2.1 hsX.2.2.1 hsY.2.2.1
              hsX.2.2.2.1 hsY.2.2.2.1 hsX.2.2.2.2 hsY.2.2.2.2
          · intro w hw
            simp only [List.mem_map] at hw
            rcases hw with ⟨c, hc, rfl⟩
            have hf := annotateClosure_root_fields nbrsX nbrsY r Δ β clX I clY J c
            have hcsub := hsub c hc
            rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2]
            exact ⟨hcsub.1, hcsub.2.1, hcsub.2.2.1, hcsub.2.2.2,
              subset_closureStep nbrsX r Δ β clX I c.I,
              subset_closureStep nbrsY r Δ β clY J c.J⟩
          · intro w hw
            simp only [List.mem_map] at hw
            rcases hw with ⟨c, hc, rfl⟩
            have hf := annotateClosure_root_fields nbrsX nbrsY r Δ β clX I clY J c
            have hcid := hidle c hc
            cases aliceMoved
            · simp only [Bool.false_eq_true, ↓reduceIte] at hcid ⊢
              rw [hf.1, hf.2.2.1, hf.2.2.2.2.1, hcid.1, hcid.2, closureStep_eq_self]
              exact ⟨rfl, rfl, rfl⟩
            · simp only [↓reduceIte] at hcid ⊢
              rw [hf.2.1, hf.2.2.2.1, hf.2.2.2.2.2, hcid.1, hcid.2, closureStep_eq_self]
              exact ⟨rfl, rfl, rfl⟩
          · rw [List.pairwise_map]
            refine hpw.imp (fun {c₁ c₂} hdisj => ?_)
            have h1 := annotateClosure_root_fields nbrsX nbrsY r Δ β clX I clY J c₁
            have h2 := annotateClosure_root_fields nbrsX nbrsY r Δ β clX I clY J c₂
            rwa [h1.1, h1.2.1, h2.1, h2.2.1]

/-- **Expander Closure Lemma (`Lemma 22` / `Lemma 26` of RSSY25):** given `(r, α Δ)`-bipartite
expanders `nbrsX`, `nbrsY` (`0 < β < α ≤ 1`, `0 < Δ`) and a valid `γ`-subcube-like tree `t` of
codimension at most `C ≤ (α - β)^2 * r * Δ / 4` rooted at `I = ∅, J = ∅`, builds a valid
closure-annotated tree `u` starting at `clX = ∅, clY = ∅` preserving `coveredPairs` and leaves. -/
theorem expander_closure_build {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m r Δ : Nat}
    (nbrsX : Fin m → Finset VX) (nbrsY : Fin m → Finset VY)
    {γ C α_exp β : ℝ} (hΔ : 0 < Δ) (hβ0 : 0 < β) (hβα : β < α_exp) (hα1 : α_exp ≤ 1)
    (hexpX : IsBipartiteGraphExpander nbrsX r Δ (α_exp * (Δ : ℝ)))
    (hexpY : IsBipartiteGraphExpander nbrsY r Δ (α_exp * (Δ : ℝ)))
    (hC_ub : C ≤ (α_exp - β) ^ 2 * (r : ℝ) * (Δ : ℝ) / 4)
    {t : SubcubeNode VX VY α} (hv : IsValidSubcubeTree γ C t)
    (hI0 : t.I = ∅) (hJ0 : t.J = ∅)
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) α) (hag : SubcubeLeafAgrees prot t) :
    ∃ u : ClosedSubcubeNode VX VY α m,
      IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β u ∧
      ClosedLeafAgrees prot u ∧
      u.X = t.X ∧ u.Y = t.Y ∧ u.clX = ∅ ∧ u.clY = ∅ ∧
      u.coveredPairs = t.coveredPairs := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hαβ : 0 < α_exp - β := sub_pos.mpr hβα
  let u := annotateClosure nbrsX nbrsY r Δ β ∅ ∅ ∅ ∅ t
  have hu_valid := annotateClosure_valid_aux hΔ hβ0 hβα hα1 hexpX hexpY hC_ub hv
    (clX_p := ∅) (clY_p := ∅) (Finset.empty_subset _) (Finset.empty_subset _)
    (Nat.zero_le r) (Nat.zero_le r)
    (by simp) (by simp) (by simp) (by simp)
    (fun T _ hTr => by
      have h0 : (∅ : Finset (Fin m)).biUnion nbrsX ∪ (∅ : Finset VX) = ∅ := by simp
      have hres : residualNbrs nbrsX ∅ ∅ T = T.biUnion nbrsX := by
        simp [residualNbrs]
      rw [hres]
      have hle : β * (Δ : ℝ) * (T.card : ℝ) ≤ α_exp * (Δ : ℝ) * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβα.le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      exact le_trans hle (hexpX.expands T hTr))
    (fun T _ hTr => by
      have hres : residualNbrs nbrsY ∅ ∅ T = T.biUnion nbrsY := by
        simp [residualNbrs]
      rw [hres]
      have hle : β * (Δ : ℝ) * (T.card : ℝ) ≤ α_exp * (Δ : ℝ) * (T.card : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβα.le (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)
      exact le_trans hle (hexpY.expands T hTr))
  have hf := annotateClosure_root_fields nbrsX nbrsY r Δ β ∅ ∅ ∅ ∅ t
  have hclX : u.clX = ∅ := by rw [hf.2.2.2.2.1, hI0, closureStep_eq_self]
  have hclY : u.clY = ∅ := by rw [hf.2.2.2.2.2, hJ0, closureStep_eq_self]
  exact ⟨u, hu_valid, annotateClosure_leavesAgree nbrsX nbrsY r Δ β prot t ∅ ∅ ∅ ∅ hag,
    hf.1, hf.2.1, hclX, hclY, annotateClosure_coveredPairs nbrsX nbrsY r Δ β t ∅ ∅ ∅ ∅⟩

end ExpanderClosure

/-! ## Section 3: Bipartite Subcube-Like Lower Bound (`Claims 24–25`, `Lemma 23`) -/

section SubcubeBipartiteLowerBound

private theorem not_in_closure_falsify_le_X {V : Type} [Fintype V] [DecidableEq V] {m r Δ : Nat}
    (nbrs : Fin m → Finset V) (hr : 1 ≤ r)
    {γ α_exp : ℝ} (hγ0 : 0 ≤ γ)
    {X : Finset (V → Bool)} {I : Finset V} {clX : Finset (Fin m)}
    (hstr : IsStructured γ X I)
    (hexp : ∀ T : Finset (Fin m), Disjoint T clX → T.card ≤ r →
      (α_exp / 2) * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs nbrs clX I T).card : ℝ))
    {i : Fin m} (hi : i ∉ clX)
    (rect : Finset (V → Bool))
    (hconst : ∀ x₁ ∈ rect, ∀ x₂ ∈ rect, ∀ v ∈ nbrs i, x₁ v = x₂ v) :
    ((X.filter (fun x => x ∈ rect)).card : ℝ) ≤
      (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * (X.card : ℝ) := by
  by_cases hne : (X.filter (fun x => x ∈ rect)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀_rect : x₀ ∈ rect := (Finset.mem_filter.mp hx₀).2
    let A := nbrs i \ (clX.biUnion nbrs ∪ I)
    have hA_sub_nbrs : A ⊆ nbrs i := Finset.sdiff_subset
    have hA_disj : Disjoint A I := by
      rw [Finset.disjoint_left]
      intro v hv hvI
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hvI)
    have hres_sub : residualNbrs nbrs clX I {i} ⊆ A := by
      intro v hv
      simpa [residualNbrs, A] using hv
    have hA_ge : (α_exp / 2) * (Δ : ℝ) ≤ (A.card : ℝ) := by
      have hs := hexp {i} (Finset.disjoint_singleton_left.mpr hi) (by simpa using hr)
      simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hs
      have hcard : ((residualNbrs nbrs clX I {i}).card : ℝ) ≤ (A.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hres_sub
      exact le_trans hs hcard
    have hfilt_sub : X.filter (fun x => x ∈ rect) ⊆ subcubeSlice X A x₀ := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxX, hxrect⟩
      exact (mem_subcubeSlice_iff X A x₀ x).mpr
        ⟨hxX, fun v hvA => hconst x hxrect x₀ hx₀_rect v (hA_sub_nbrs hvA)⟩
    have hslice := isStructured_slice_card_le hstr hA_disj x₀
    have hfilt_le : ((X.filter (fun x => x ∈ rect)).card : ℝ) ≤
        ((subcubeSlice X A x₀).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hfilt_sub
    have hexp_le : -γ * (A.card : ℝ) ≤ -γ * α_exp * (Δ : ℝ) / 2 := by nlinarith
    have hrpow_le : (2 : ℝ) ^ (-γ * (A.card : ℝ)) ≤ (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    calc ((X.filter (fun x => x ∈ rect)).card : ℝ)
        ≤ ((subcubeSlice X A x₀).card : ℝ) := hfilt_le
      _ ≤ (X.card : ℝ) * (2 : ℝ) ^ (-γ * (A.card : ℝ)) := hslice
      _ ≤ (X.card : ℝ) * (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * (X.card : ℝ) := mul_comm _ _
  · have hzero : (X.filter (fun x => x ∈ rect)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [hzero, Nat.cast_zero]
    positivity

private theorem not_in_closure_falsify_rect {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m r Δ : Nat}
    (inst : BipartiteCNFInstance VX VY m) (hr : 1 ≤ r) {γ α_exp : ℝ} (hγ0 : 0 ≤ γ)
    {X : Finset (VX → Bool)} {Y : Finset (VY → Bool)} {I : Finset VX} {J : Finset VY}
    (hstrX : IsStructured γ X I) (hstrY : IsStructured γ Y J)
    {clX clY : Finset (Fin m)}
    (hexpX : ∀ T : Finset (Fin m), Disjoint T clX → T.card ≤ r →
      (α_exp / 2) * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs inst.nbrsX clX I T).card : ℝ))
    (hexpY : ∀ T : Finset (Fin m), Disjoint T clY → T.card ≤ r →
      (α_exp / 2) * (Δ : ℝ) * (T.card : ℝ) ≤ ((residualNbrs inst.nbrsY clY J T).card : ℝ))
    {i : Fin m} (hmiss : i ∉ clX ∨ i ∉ clY) :
    (((X ×ˢ Y).filter (fun p => inst.falsifies p.1 p.2 i)).card : ℝ) ≤
      (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * ((X ×ˢ Y).card : ℝ) := by
  have hprod_eq : (X ×ˢ Y).filter (fun p => inst.falsifies p.1 p.2 i) =
      (X.filter (fun x => x ∈ inst.rectX i)) ×ˢ (Y.filter (fun y => y ∈ inst.rectY i)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, BipartiteCNFInstance.falsifies,
      decide_eq_true_eq]
    tauto
  rw [hprod_eq, Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
  rcases hmiss with hiX | hiY
  · have hX := not_in_closure_falsify_le_X inst.nbrsX hr hγ0 hstrX hexpX hiX
      (inst.rectX i) (inst.rectX_const i)
    have hY : ((Y.filter (fun y => y ∈ inst.rectY i)).card : ℝ) ≤ (Y.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc ((X.filter (fun x => x ∈ inst.rectX i)).card : ℝ) *
          ((Y.filter (fun y => y ∈ inst.rectY i)).card : ℝ)
        ≤ ((2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * (X.card : ℝ)) * (Y.card : ℝ) :=
          mul_le_mul hX hY (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * ((X.card : ℝ) * (Y.card : ℝ)) := by ring
  · have hY := not_in_closure_falsify_le_X inst.nbrsY hr hγ0 hstrY hexpY hiY
      (inst.rectY i) (inst.rectY_const i)
    have hX : ((X.filter (fun x => x ∈ inst.rectX i)).card : ℝ) ≤ (X.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc ((X.filter (fun x => x ∈ inst.rectX i)).card : ℝ) *
          ((Y.filter (fun y => y ∈ inst.rectY i)).card : ℝ)
        ≤ (X.card : ℝ) * ((2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * (Y.card : ℝ)) :=
          mul_le_mul hX hY (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * ((X.card : ℝ) * (Y.card : ℝ)) := by ring

private noncomputable def inClFalsifiedCount {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m : Nat} (inst : BipartiteCNFInstance VX VY m) (i : Fin m) :
    ClosedSubcubeNode VX VY (Fin m) m → Nat
  | .leaf X Y _ _ _ clX clY =>
      if i ∈ clX ∪ clY then ((X ×ˢ Y).filter (fun p => inst.falsifies p.1 p.2 i)).card else 0
  | .branch _ _ _ _ _ _ _ children =>
      (children.map (fun w => inClFalsifiedCount inst i w)).sum

private noncomputable def inClCoverCount {VX VY α : Type} [DecidableEq VX] [DecidableEq VY]
    {m : Nat} (i : Fin m) : ClosedSubcubeNode VX VY α m → Nat
  | .leaf X Y _ _ _ clX clY => if i ∈ clX ∪ clY then (X ×ˢ Y).card else 0
  | .branch X Y _ _ _ clX clY children =>
      if i ∈ clX ∪ clY then (X ×ˢ Y).card
      else (children.map (fun w => inClCoverCount i w)).sum

private noncomputable def notInClSuccessCount {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m : Nat} (inst : BipartiteCNFInstance VX VY m) :
    ClosedSubcubeNode VX VY (Fin m) m → Nat
  | .leaf X Y _ _ out clX clY =>
      if out ∉ clX ∪ clY then ((X ×ˢ Y).filter (fun p => inst.falsifies p.1 p.2 out)).card else 0
  | .branch _ _ _ _ _ _ _ children =>
      (children.map (fun w => notInClSuccessCount inst w)).sum

private theorem disjoint_foldr_rect {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY]
    {m : Nat} (A : Finset ((VX → Bool) × (VY → Bool))) :
    ∀ (L : List (ClosedSubcubeNode VX VY α m)),
      (∀ w ∈ L, Disjoint A (w.X ×ˢ w.Y)) →
      Disjoint A (L.foldr (fun (z : ClosedSubcubeNode VX VY α m) acc => z.X ×ˢ z.Y ∪ acc) ∅)
  | [], _ => by simp
  | w :: ws, h => by
      simp only [List.foldr_cons, Finset.disjoint_union_right]
      exact ⟨h w List.mem_cons_self,
        disjoint_foldr_rect A ws (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩

private theorem foldr_rect_card_eq {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY]
    {m : Nat} :
    ∀ (L : List (ClosedSubcubeNode VX VY α m)),
      L.Pairwise (fun w₁ w₂ => Disjoint (w₁.X ×ˢ w₁.Y) (w₂.X ×ˢ w₂.Y)) →
      (L.map (fun z => (z.X ×ˢ z.Y).card)).sum =
        (L.foldr (fun (z : ClosedSubcubeNode VX VY α m) acc => z.X ×ˢ z.Y ∪ acc) ∅).card
  | [], _ => by simp
  | w :: ws, hpw => by
      have hpw_cons := List.pairwise_cons.mp hpw
      have hdisj := disjoint_foldr_rect (w.X ×ˢ w.Y) ws hpw_cons.1
      simp only [List.map_cons, List.sum_cons, List.foldr_cons,
        Finset.card_union_of_disjoint hdisj, foldr_rect_card_eq ws hpw_cons.2]

private theorem foldr_rect_subset {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY]
    {m : Nat} (X : Finset (VX → Bool)) (Y : Finset (VY → Bool)) :
    ∀ (L : List (ClosedSubcubeNode VX VY α m)),
      (∀ w ∈ L, w.X ⊆ X ∧ w.Y ⊆ Y) →
      L.foldr (fun (z : ClosedSubcubeNode VX VY α m) acc => z.X ×ˢ z.Y ∪ acc) ∅ ⊆ X ×ˢ Y
  | [], _ => by simp
  | w :: ws, hsub => by
      have hw := hsub w List.mem_cons_self
      simp only [List.foldr_cons, Finset.union_subset_iff]
      exact ⟨Finset.product_subset_product hw.1 hw.2,
        foldr_rect_subset X Y ws (fun z hz => hsub z (List.mem_cons_of_mem _ hz))⟩

private theorem list_map_cast_sum_eq {β : Type} (L : List β) (f : β → Nat) :
    (L.map (fun x => (f x : ℝ))).sum = (((L.map f).sum : Nat) : ℝ) := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_children_rect_card_le {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY]
    {m : Nat} (X : Finset (VX → Bool)) (Y : Finset (VY → Bool))
    (children : List (ClosedSubcubeNode VX VY α m))
    (hsub : ∀ w ∈ children, w.X ⊆ X ∧ w.Y ⊆ Y)
    (hpw : children.Pairwise (fun w₁ w₂ => Disjoint (w₁.X ×ˢ w₁.Y) (w₂.X ×ˢ w₂.Y))) :
    (children.map (fun w => (w.X ×ˢ w.Y).card)).sum ≤ (X ×ˢ Y).card := by
  rw [foldr_rect_card_eq children hpw]
  exact Finset.card_le_card (foldr_rect_subset X Y children hsub)

private theorem inClFalsifiedCount_le_rect {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m : Nat} (inst : BipartiteCNFInstance VX VY m)
    {nbrsX : Fin m → Finset VX} {nbrsY : Fin m → Finset VY}
    {γ C : ℝ} {r Δ : Nat} {α_exp β : ℝ} (i : Fin m) :
    ∀ {u : ClosedSubcubeNode VX VY (Fin m) m},
      IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β u →
      inClFalsifiedCount inst i u ≤ ((u.X ×ˢ u.Y).filter (fun p => inst.falsifies p.1 p.2 i)).card
  | .leaf X Y I J out clX clY, _ => by
      rw [inClFalsifiedCount]
      dsimp only [ClosedSubcubeNode.X, ClosedSubcubeNode.Y]
      split_ifs <;> simp
  | .branch X Y I J aliceMoved clX clY children, hv => by
      cases hv with
      | branch _ _ _ _ _ _ _ _ _ hchild hsub _ hpw =>
          rw [inClFalsifiedCount]
          dsimp only [ClosedSubcubeNode.X, ClosedSubcubeNode.Y]
          let S := (X ×ˢ Y).filter (fun p => inst.falsifies p.1 p.2 i)
          have hstep : ∀ (L : List (ClosedSubcubeNode VX VY (Fin m) m)),
              (∀ w ∈ L, w.X ⊆ X ∧ w.Y ⊆ Y ∧
                inClFalsifiedCount inst i w ≤
                  ((w.X ×ˢ w.Y).filter (fun p => inst.falsifies p.1 p.2 i)).card) →
              L.Pairwise (fun w₁ w₂ => Disjoint (w₁.X ×ˢ w₁.Y) (w₂.X ×ˢ w₂.Y)) →
              (L.map (fun w => inClFalsifiedCount inst i w)).sum ≤
                (S ∩ L.foldr (fun w acc => w.X ×ˢ w.Y ∪ acc) ∅).card := by
            intro L hL hpwL
            induction L with
            | nil => simp
            | cons w ws ihL =>
                have hpw_cons := List.pairwise_cons.mp hpwL
                have ih := ihL (fun u hu => hL u (List.mem_cons_of_mem _ hu)) hpw_cons.2
                have hw := hL w List.mem_cons_self
                have hSw_sub : (w.X ×ˢ w.Y).filter (fun p => inst.falsifies p.1 p.2 i) ⊆
                    S ∩ (w.X ×ˢ w.Y) := by
                  intro p hp
                  rcases Finset.mem_filter.mp hp with ⟨hpxy, hpf⟩
                  have hpxy' := Finset.mem_product.mp hpxy
                  exact Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨hw.1 hpxy'.1, hw.2.1 hpxy'.2⟩, hpf⟩, hpxy⟩
                have hdisj_ws : Disjoint (S ∩ (w.X ×ˢ w.Y))
                    (S ∩ ws.foldr (fun z acc => z.X ×ˢ z.Y ∪ acc) ∅) := by
                  rw [Finset.disjoint_left]
                  intro p hp1 hp2
                  exact Finset.disjoint_left.mp (disjoint_foldr_rect (w.X ×ˢ w.Y) ws hpw_cons.1)
                    (Finset.mem_inter.mp hp1).2 (Finset.mem_inter.mp hp2).2
                have hunion : (S ∩ (w.X ×ˢ w.Y)) ∪
                    (S ∩ ws.foldr (fun z acc => z.X ×ˢ z.Y ∪ acc) ∅) =
                    S ∩ (w.X ×ˢ w.Y ∪ ws.foldr (fun z acc => z.X ×ˢ z.Y ∪ acc) ∅) := by
                  rw [← Finset.inter_union_distrib_left]
                simp only [List.map_cons, List.sum_cons, List.foldr_cons]
                have h1 := le_trans hw.2.2 (Finset.card_le_card hSw_sub)
                have h2 : (S ∩ (w.X ×ˢ w.Y)).card +
                    (S ∩ ws.foldr (fun z acc => z.X ×ˢ z.Y ∪ acc) ∅).card =
                    (S ∩ (w.X ×ˢ w.Y ∪ ws.foldr (fun z acc => z.X ×ˢ z.Y ∪ acc) ∅)).card := by
                  rw [← Finset.card_union_of_disjoint hdisj_ws, hunion]
                omega
          have hfin := hstep children (fun w hw =>
            ⟨(hsub w hw).1, (hsub w hw).2.1, inClFalsifiedCount_le_rect inst i (hchild w hw)⟩) hpw
          exact le_trans hfin (Finset.card_le_card Finset.inter_subset_left)

private theorem notInClSuccessCount_le {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m r Δ : Nat}
    (inst : BipartiteCNFInstance VX VY m) (hr : 1 ≤ r) {γ C α_exp : ℝ} (hγ0 : 0 ≤ γ)
    {u : ClosedSubcubeNode VX VY (Fin m) m}
    (hv : IsValidClosedSubcubeTree inst.nbrsX inst.nbrsY γ C r Δ α_exp (α_exp / 2) u) :
    (notInClSuccessCount inst u : ℝ) ≤
      (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * ((u.X ×ˢ u.Y).card : ℝ) := by
  induction hv with
  | @leaf X Y I J out clX clY hX hY _ _ _ _ _ hexpX hexpY =>
      rw [notInClSuccessCount]
      dsimp only [ClosedSubcubeNode.X, ClosedSubcubeNode.Y]
      by_cases hnot : out ∉ clX ∪ clY
      · simp only [hnot, ↓reduceIte]
        rw [Finset.mem_union, not_or] at hnot
        exact not_in_closure_falsify_rect inst hr hγ0 hX hY hexpX hexpY (Or.inl hnot.1)
      · simp only [hnot, ↓reduceIte, Nat.cast_zero]
        positivity
  | @branch X Y I J aliceMoved clX clY children _ _ _ _ _ _ _ _ _ _ hsub _ hpw ih =>
      rw [notInClSuccessCount]
      dsimp only [ClosedSubcubeNode.X, ClosedSubcubeNode.Y]
      have hsum_gen : ∀ L : List (ClosedSubcubeNode VX VY (Fin m) m),
          (∀ w ∈ L, (notInClSuccessCount inst w : ℝ) ≤
            (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * ((w.X ×ˢ w.Y).card : ℝ)) →
          ((L.map (fun w => notInClSuccessCount inst w)).sum : ℝ) ≤
            (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) *
              ((L.map (fun w => (w.X ×ˢ w.Y).card)).sum : ℝ) := by
        intro L hL
        induction L with
        | nil => simp
        | cons w ws ihL =>
            have hw := hL w List.mem_cons_self
            have hws := ihL (fun z hz => hL z (List.mem_cons_of_mem _ hz))
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            linarith
      have hsum_le := hsum_gen children ih
      have hcards : ((children.map (fun w => (w.X ×ˢ w.Y).card)).sum : ℝ) ≤
          ((X ×ˢ Y).card : ℝ) := by
        rw [list_map_cast_sum_eq children (fun w => (w.X ×ˢ w.Y).card)]
        exact Nat.cast_le.mpr (sum_children_rect_card_le X Y children
          (fun w hw => ⟨(hsub w hw).1, (hsub w hw).2.1⟩) hpw)
      calc ((children.map (fun w => notInClSuccessCount inst w)).sum : ℝ)
          ≤ (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) *
              ((children.map (fun w => (w.X ×ˢ w.Y).card)).sum : ℝ) := hsum_le
        _ ≤ (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * ((X ×ˢ Y).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcards (by positivity)

private theorem inClFalsifiedCount_le_claim25 {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m r Δ : Nat}
    (inst : BipartiteCNFInstance VX VY m) (hr : 1 ≤ r) {γ C α_exp : ℝ} (hγ0 : 0 ≤ γ)
    (i : Fin m) {u : ClosedSubcubeNode VX VY (Fin m) m}
    (hv : IsValidClosedSubcubeTree inst.nbrsX inst.nbrsY γ C r Δ α_exp (α_exp / 2) u) :
    i ∉ u.clX ∪ u.clY →
    (inClFalsifiedCount inst i u : ℝ) ≤
      (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * (inClCoverCount i u : ℝ) := by
  induction hv with
  | @leaf X Y I J out clX clY _ _ _ _ _ _ _ _ _ =>
      intro hmiss
      dsimp only [ClosedSubcubeNode.clX, ClosedSubcubeNode.clY] at hmiss
      rw [inClFalsifiedCount, inClCoverCount]
      simp [hmiss]
  | @branch X Y I J aliceMoved clX clY children _ _ _ _ _ _ _ _ _ hchild _ hidle _ ih =>
      intro hmiss
      dsimp only [ClosedSubcubeNode.clX, ClosedSubcubeNode.clY] at hmiss
      rw [inClFalsifiedCount, inClCoverCount]
      simp only [hmiss, ↓reduceIte]
      have hgen : ∀ L : List (ClosedSubcubeNode VX VY (Fin m) m),
          (∀ w ∈ L, IsValidClosedSubcubeTree inst.nbrsX inst.nbrsY γ C r Δ α_exp (α_exp / 2) w) →
          (∀ w ∈ L, if aliceMoved then w.Y = Y ∧ w.J = J ∧ w.clY = clY
            else w.X = X ∧ w.I = I ∧ w.clX = clX) →
          (∀ w ∈ L, i ∉ w.clX ∪ w.clY →
            (inClFalsifiedCount inst i w : ℝ) ≤
              (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * (inClCoverCount i w : ℝ)) →
          ((L.map (fun w => inClFalsifiedCount inst i w)).sum : ℝ) ≤
            (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) *
              ((L.map (fun w => inClCoverCount i w)).sum : ℝ) := by
        intro L hLc hLid hLih
        induction L with
        | nil => simp
        | cons w ws ihL =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            have hw_val := hLc w List.mem_cons_self
            have hw_bound : (inClFalsifiedCount inst i w : ℝ) ≤
                (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * (inClCoverCount i w : ℝ) := by
              by_cases hw_in : i ∈ w.clX ∪ w.clY
              · have hcov_eq : inClCoverCount i w = (w.X ×ˢ w.Y).card := by
                  cases w with
                  | leaf _ _ _ _ _ _ _ =>
                      dsimp only [ClosedSubcubeNode.clX, ClosedSubcubeNode.clY] at hw_in
                      rw [inClCoverCount]
                      simp [ClosedSubcubeNode.X, ClosedSubcubeNode.Y, hw_in]
                  | branch _ _ _ _ _ _ _ _ =>
                      dsimp only [ClosedSubcubeNode.clX, ClosedSubcubeNode.clY] at hw_in
                      rw [inClCoverCount]
                      simp [ClosedSubcubeNode.X, ClosedSubcubeNode.Y, hw_in]
                rw [hcov_eq]
                have hrect_le : (inClFalsifiedCount inst i w : ℝ) ≤
                    (((w.X ×ˢ w.Y).filter (fun p => inst.falsifies p.1 p.2 i)).card : ℝ) :=
                  Nat.cast_le.mpr (inClFalsifiedCount_le_rect inst i hw_val)
                have hw_rp := hw_val.root_props
                have hw_id := hLid w List.mem_cons_self
                have hmiss_w : i ∉ w.clX ∨ i ∉ w.clY := by
                  rw [Finset.mem_union, not_or] at hmiss
                  cases aliceMoved
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hw_id
                    exact Or.inl (by rw [hw_id.2.2]; exact hmiss.1)
                  · simp only [↓reduceIte] at hw_id
                    exact Or.inr (by rw [hw_id.2.2]; exact hmiss.2)
                have hc24 := not_in_closure_falsify_rect inst hr hγ0
                  hw_rp.1 hw_rp.2.1 hw_rp.2.2.2.2.2.1 hw_rp.2.2.2.2.2.2 hmiss_w
                exact le_trans hrect_le hc24
              · exact hLih w List.mem_cons_self hw_in
            have hws_bound := ihL
              (fun z hz => hLc z (List.mem_cons_of_mem _ hz))
              (fun z hz => hLid z (List.mem_cons_of_mem _ hz))
              (fun z hz => hLih z (List.mem_cons_of_mem _ hz))
            linarith
      exact hgen children hchild hidle ih

private theorem sum_inClCoverCount_le_bound {VX VY α : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m : Nat}
    {nbrsX : Fin m → Finset VX} {nbrsY : Fin m → Finset VY}
    {γ C : ℝ} {r Δ : Nat} {α_exp β : ℝ}
    (hΔ : 0 < Δ) (hβα : β < α_exp)
    {u : ClosedSubcubeNode VX VY α m}
    (hv : IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β u) :
    ∑ i : Fin m, (inClCoverCount i u : ℝ) ≤
      (2 * C / ((α_exp - β) * (Δ : ℝ))) * ((u.X ×ˢ u.Y).card : ℝ) := by
  have hΔr : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hαβΔ : 0 < (α_exp - β) * (Δ : ℝ) := mul_pos (sub_pos.mpr hβα) hΔr
  let B : ℝ := 2 * C / ((α_exp - β) * (Δ : ℝ))
  have hcl_le_B : ∀ {v : ClosedSubcubeNode VX VY α m},
      IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β v →
      ((v.clX ∪ v.clY).card : ℝ) ≤ B := by
    intro v hvv
    have hrp := hvv.root_props
    have hcard_un : ((v.clX ∪ v.clY).card : ℝ) ≤ (v.clX.card : ℝ) + (v.clY.card : ℝ) := by
      exact_mod_cast Finset.card_union_le v.clX v.clY
    have hIJ : (v.I.card : ℝ) + (v.J.card : ℝ) ≤ C := hrp.2.2.1
    have hsum_sz : (v.clX.card : ℝ) + (v.clY.card : ℝ) ≤
        ((v.I.card : ℝ) + (v.J.card : ℝ)) / ((α_exp - β) * (Δ : ℝ)) := by
      have h1 := add_le_add hrp.2.2.2.1 hrp.2.2.2.2.1
      rw [← add_div] at h1
      exact h1
    have hC1 : ((v.I.card : ℝ) + (v.J.card : ℝ)) / ((α_exp - β) * (Δ : ℝ)) ≤
        C / ((α_exp - β) * (Δ : ℝ)) :=
      div_le_div_of_nonneg_right hIJ hαβΔ.le
    have hC2 : C / ((α_exp - β) * (Δ : ℝ)) ≤ B := by
      have hC0 : 0 ≤ C := le_trans (by positivity) hIJ
      dsimp only [B]
      exact div_le_div_of_nonneg_right (by linarith) hαβΔ.le
    linarith
  induction hv with
  | @leaf X Y I J out clX clY hX hY hC hXr hYr hXsz hYsz hXexp hYexp =>
      simp only [inClCoverCount, ClosedSubcubeNode.X, ClosedSubcubeNode.Y]
      have hsum : ∑ i : Fin m, ((if i ∈ clX ∪ clY then (X ×ˢ Y).card else 0 : Nat) : ℝ) =
          ((clX ∪ clY).card : ℝ) * ((X ×ˢ Y).card : ℝ) := by
        have : ∀ i : Fin m, ((if i ∈ clX ∪ clY then (X ×ˢ Y).card else 0 : Nat) : ℝ) =
            if i ∈ clX ∪ clY then ((X ×ˢ Y).card : ℝ) else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      exact mul_le_mul_of_nonneg_right
        (hcl_le_B (IsValidClosedSubcubeTree.leaf (out := out) hX hY hC hXr hYr hXsz hYsz hXexp hYexp))
        (Nat.cast_nonneg _)
  | @branch X Y I J aliceMoved clX clY children hX hY hC _ _ _ _ _ _ hchild hsub hidle hpw ih =>
      have hB_self := hcl_le_B (IsValidClosedSubcubeTree.branch hX hY hC ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
        hchild hsub hidle hpw)
      dsimp only [ClosedSubcubeNode.clX, ClosedSubcubeNode.clY] at hB_self
      let S := clX ∪ clY
      have hsplit_root :
          ∑ i : Fin m, (inClCoverCount i (.branch X Y I J aliceMoved clX clY children) : ℝ) =
          (S.card : ℝ) * ((X ×ˢ Y).card : ℝ) +
          ∑ i ∈ Finset.univ \ S,
            ((children.map (fun w => inClCoverCount i w)).sum : ℝ) := by
        have hcomp : (Finset.univ : Finset (Fin m)) = S ∪ (Finset.univ \ S) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
          exact em (i ∈ S)
        have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
        conv_lhs => rw [hcomp, Finset.sum_union hdisj]
        have hS1 : ∑ i ∈ S, (inClCoverCount i (.branch X Y I J aliceMoved clX clY children) : ℝ) =
            (S.card : ℝ) * ((X ×ˢ Y).card : ℝ) := by
          have hcon : ∀ i ∈ S,
              (inClCoverCount i (.branch X Y I J aliceMoved clX clY children) : ℝ) =
              ((X ×ˢ Y).card : ℝ) := by
            intro i hi
            rw [inClCoverCount]
            simp [S, hi]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
        have hS2 : ∑ i ∈ Finset.univ \ S,
              (inClCoverCount i (.branch X Y I J aliceMoved clX clY children) : ℝ) =
            ∑ i ∈ Finset.univ \ S,
              ((children.map (fun w => inClCoverCount i w)).sum : ℝ) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
          rw [inClCoverCount]
          simp [S, hni]
        rw [hS1, hS2]
      have hswap :
          ∑ i ∈ Finset.univ \ S, ((children.map (fun w => inClCoverCount i w)).sum : ℝ) =
          (children.map (fun w => ∑ i ∈ Finset.univ \ S, (inClCoverCount i w : ℝ))).sum := by
        have hgen : ∀ L : List (ClosedSubcubeNode VX VY α m),
            ∑ i ∈ Finset.univ \ S, ((L.map (fun w => inClCoverCount i w)).sum : ℝ) =
            (L.map (fun w => ∑ i ∈ Finset.univ \ S, (inClCoverCount i w : ℝ))).sum := by
          intro L
          induction L with
          | nil => simp
          | cons w ws ihc =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add]
              rw [Finset.sum_add_distrib, ihc]
        exact hgen children
      have hchild_term : ∀ w ∈ children,
          ∑ i ∈ Finset.univ \ S, (inClCoverCount i w : ℝ) ≤
            (B - (S.card : ℝ)) * ((w.X ×ˢ w.Y).card : ℝ) := by
        intro w hw
        have hw_sub := hsub w hw
        have hS_sub_w : S ⊆ w.clX ∪ w.clY :=
          Finset.union_subset_union hw_sub.2.2.2.2.1 hw_sub.2.2.2.2.2
        have hw_on_S : ∑ i ∈ S, (inClCoverCount i w : ℝ) =
            (S.card : ℝ) * ((w.X ×ˢ w.Y).card : ℝ) := by
          have hcon : ∀ i ∈ S, (inClCoverCount i w : ℝ) = ((w.X ×ˢ w.Y).card : ℝ) := by
            intro i hi
            have hiw := hS_sub_w hi
            cases w with
            | leaf _ _ _ _ _ _ _ =>
                dsimp only [ClosedSubcubeNode.clX, ClosedSubcubeNode.clY] at hiw
                rw [inClCoverCount]
                simp [ClosedSubcubeNode.X, ClosedSubcubeNode.Y, hiw]
            | branch _ _ _ _ _ _ _ _ =>
                dsimp only [ClosedSubcubeNode.clX, ClosedSubcubeNode.clY] at hiw
                rw [inClCoverCount]
                simp [ClosedSubcubeNode.X, ClosedSubcubeNode.Y, hiw]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul]
        have huniv_eq : ∑ i : Fin m, (inClCoverCount i w : ℝ) =
            ∑ i ∈ S, (inClCoverCount i w : ℝ) +
              ∑ i ∈ Finset.univ \ S, (inClCoverCount i w : ℝ) := by
          have hcomp : (Finset.univ : Finset (Fin m)) = S ∪ (Finset.univ \ S) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
            exact em (i ∈ S)
          conv_lhs => rw [hcomp, Finset.sum_union disjoint_sdiff_self_right]
        have hw_ih := ih w hw
        linarith
      have hsum_children_bound :
          (children.map (fun w => ∑ i ∈ Finset.univ \ S, (inClCoverCount i w : ℝ))).sum ≤
          (B - (S.card : ℝ)) * ((children.map (fun w => (w.X ×ˢ w.Y).card)).sum : ℝ) := by
        have hsum_gen : ∀ L : List (ClosedSubcubeNode VX VY α m),
            (∀ w ∈ L, ∑ i ∈ Finset.univ \ S, (inClCoverCount i w : ℝ) ≤
              (B - (S.card : ℝ)) * ((w.X ×ˢ w.Y).card : ℝ)) →
            (L.map (fun w => ∑ i ∈ Finset.univ \ S, (inClCoverCount i w : ℝ))).sum ≤
            (B - (S.card : ℝ)) * ((L.map (fun w => (w.X ×ˢ w.Y).card)).sum : ℝ) := by
          intro L hL
          induction L with
          | nil => simp
          | cons w ws ihc =>
              simp only [List.map_cons, List.sum_cons, Nat.cast_add]
              have h1 := hL w List.mem_cons_self
              have h2 := ihc (fun z hz => hL z (List.mem_cons_of_mem _ hz))
              linarith
        exact hsum_gen children hchild_term
      have hcards : ((children.map (fun w => (w.X ×ˢ w.Y).card)).sum : ℝ) ≤
          ((X ×ˢ Y).card : ℝ) := by
        rw [list_map_cast_sum_eq children (fun w => (w.X ×ˢ w.Y).card)]
        exact Nat.cast_le.mpr (sum_children_rect_card_le X Y children
          (fun w hw => ⟨(hsub w hw).1, (hsub w hw).2.1⟩) hpw)
      have hB_nn : 0 ≤ B - (S.card : ℝ) := sub_nonneg.mpr hB_self
      calc ∑ i : Fin m, (inClCoverCount i (.branch X Y I J aliceMoved clX clY children) : ℝ)
          = (S.card : ℝ) * ((X ×ˢ Y).card : ℝ) +
              (children.map (fun w => ∑ i ∈ Finset.univ \ S, (inClCoverCount i w : ℝ))).sum := by
            rw [hsplit_root, hswap]
        _ ≤ (S.card : ℝ) * ((X ×ˢ Y).card : ℝ) +
              (B - (S.card : ℝ)) * ((children.map (fun w => (w.X ×ˢ w.Y).card)).sum : ℝ) :=
            add_le_add (le_refl _) hsum_children_bound
        _ ≤ (S.card : ℝ) * ((X ×ˢ Y).card : ℝ) + (B - (S.card : ℝ)) * ((X ×ˢ Y).card : ℝ) :=
            add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcards hB_nn)
        _ = B * ((X ×ˢ Y).card : ℝ) := by ring

private theorem covered_falsified_count_split {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m : Nat} (inst : BipartiteCNFInstance VX VY m)
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) (Fin m))
    {nbrsX : Fin m → Finset VX} {nbrsY : Fin m → Finset VY}
    {γ C : ℝ} {r Δ : Nat} {α_exp β : ℝ}
    {u : ClosedSubcubeNode VX VY (Fin m) m}
    (hv : IsValidClosedSubcubeTree nbrsX nbrsY γ C r Δ α_exp β u) :
    ClosedLeafAgrees prot u →
    (u.coveredPairs.filter (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card ≤
      notInClSuccessCount inst u + ∑ i : Fin m, inClFalsifiedCount inst i u := by
  induction hv with
  | @leaf X Y I J out clX clY _ _ _ _ _ _ _ _ _ =>
      intro hag
      simp only [ClosedSubcubeNode.coveredPairs, notInClSuccessCount, inClFalsifiedCount]
      rw [ClosedLeafAgrees] at hag
      have hcongr : (X ×ˢ Y).filter (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2)) =
          (X ×ˢ Y).filter (fun p => inst.falsifies p.1 p.2 out) := by
        ext p
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨hpxy, hpf⟩ <;>
          have hpxy' := Finset.mem_product.mp hpxy <;>
          have hev := hag p.1 hpxy'.1 p.2 hpxy'.2
        · exact ⟨hpxy, by rwa [← hev]⟩
        · exact ⟨hpxy, by rwa [hev]⟩
      rw [hcongr]
      by_cases hout : out ∈ clX ∪ clY
      · simp only [hout, not_true_eq_false, ↓reduceIte, zero_add]
        have hsingle := Finset.single_le_sum
          (fun i _ => Nat.zero_le (if i ∈ clX ∪ clY then
            ((X ×ˢ Y).filter (fun p => inst.falsifies p.1 p.2 i)).card else 0))
          (Finset.mem_univ out)
        simpa [hout] using hsingle
      · simp only [hout, not_false_eq_true, ↓reduceIte]
        exact Nat.le_add_right _ _
  | @branch X Y I J aliceMoved clX clY children _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro hag
      rw [ClosedLeafAgrees] at hag
      simp only [notInClSuccessCount, inClFalsifiedCount]
      have hcov_card_gen : ∀ L : List (ClosedSubcubeNode VX VY (Fin m) m),
          ((L.foldr (fun (w : ClosedSubcubeNode VX VY (Fin m) m) acc => w.coveredPairs ∪ acc) ∅).filter
            (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card ≤
          (L.map (fun w =>
            (w.coveredPairs.filter
              (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons w ws ihL =>
            simp only [List.foldr_cons, Finset.filter_union, List.map_cons, List.sum_cons]
            exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ihL _)
      have hcov_card :
          ((ClosedSubcubeNode.branch X Y I J aliceMoved clX clY children).coveredPairs.filter
            (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card ≤
          (children.map (fun w =>
            (w.coveredPairs.filter
              (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card)).sum := by
        rw [ClosedSubcubeNode.coveredPairs]
        convert hcov_card_gen children
      have hsum_ih_gen : ∀ L : List (ClosedSubcubeNode VX VY (Fin m) m),
          (∀ w ∈ L, ClosedLeafAgrees prot w →
            (w.coveredPairs.filter (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card ≤
              notInClSuccessCount inst w + ∑ i : Fin m, inClFalsifiedCount inst i w) →
          (∀ w ∈ L, ClosedLeafAgrees prot w) →
          (L.map (fun w =>
            (w.coveredPairs.filter
              (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card)).sum ≤
          (L.map (fun w => notInClSuccessCount inst w)).sum +
          ∑ i : Fin m, (L.map (fun w => inClFalsifiedCount inst i w)).sum := by
        intro L hLih hLag
        induction L with
        | nil => simp
        | cons w ws ihL =>
            have hw := hLih w List.mem_cons_self (hLag w List.mem_cons_self)
            have hws := ihL
              (fun z hz => hLih z (List.mem_cons_of_mem _ hz))
              (fun z hz => hLag z (List.mem_cons_of_mem _ hz))
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
            omega
      exact le_trans hcov_card (hsum_ih_gen children ih hag)

/-- **Bipartite Subcube-Like Lower Bound (`Lemma 23` of RSSY25):**
For an `(r, α Δ)`-bipartite expanding CNF instance `inst` on `(VX → Bool) × (VY → Bool)`
with `0 < α ≤ 1`, `0 ≤ γ`, `1 ≤ r`, `0 < Δ`, and any `γ`-subcube-like protocol tree `t` of
codimension at most `C ≤ α^2 * r * Δ / 16` rooted at `I = ∅, J = ∅` whose leaves agree with
`prot`, at most `((4 * C / (α * Δ)) + 1) * 2 ^ (-γ * α * Δ / 2)` fraction of pairs in
`t.coveredPairs` falsify `inst` at their output clause. -/
theorem subcube_bipartite_cnf_error_le {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m r Δ : Nat}
    (inst : BipartiteCNFInstance VX VY m)
    (hr : 1 ≤ r) (hΔ : 0 < Δ) {γ C α_exp : ℝ}
    (hγ0 : 0 ≤ γ) (hα0 : 0 < α_exp) (hα1 : α_exp ≤ 1)
    (hexpX : IsBipartiteGraphExpander inst.nbrsX r Δ (α_exp * (Δ : ℝ)))
    (hexpY : IsBipartiteGraphExpander inst.nbrsY r Δ (α_exp * (Δ : ℝ)))
    (hC_ub : C ≤ α_exp ^ 2 * (r : ℝ) * (Δ : ℝ) / 16)
    {t : SubcubeNode VX VY (Fin m)} (hv : IsValidSubcubeTree γ C t)
    (hI0 : t.I = ∅) (hJ0 : t.J = ∅)
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) (Fin m))
    (hag : SubcubeLeafAgrees prot t) :
    ((t.coveredPairs.filter (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card : ℝ) ≤
      ((4 * C / (α_exp * (Δ : ℝ))) + 1) *
        (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * ((t.X ×ˢ t.Y).card : ℝ) := by
  have hC_ub' : C ≤ (α_exp - α_exp / 2) ^ 2 * (r : ℝ) * (Δ : ℝ) / 4 := by linarith
  obtain ⟨u, hu_val, hu_ag, hu_X, hu_Y, hclX, hclY, hcov⟩ :=
    expander_closure_build inst.nbrsX inst.nbrsY hΔ (half_pos hα0) (half_lt_self hα0) hα1
      hexpX hexpY hC_ub' hv hI0 hJ0 prot hag
  have hsplit : ((u.coveredPairs.filter (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card : ℝ) ≤
      (notInClSuccessCount inst u : ℝ) + ∑ i : Fin m, (inClFalsifiedCount inst i u : ℝ) := by
    have hnat := covered_falsified_count_split inst prot hu_val hu_ag
    have hreal :
        ((u.coveredPairs.filter (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card : ℝ) ≤
        ((notInClSuccessCount inst u + ∑ i : Fin m, inClFalsifiedCount inst i u : Nat) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hreal
    exact hreal
  have hnot := notInClSuccessCount_le inst hr hγ0 hu_val
  have hin : ∑ i : Fin m, (inClFalsifiedCount inst i u : ℝ) ≤
      (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) * ∑ i : Fin m, (inClCoverCount i u : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact inClFalsifiedCount_le_claim25 inst hr hγ0 i hu_val (by simp [hclX, hclY])
  have hcov_sum := sum_inClCoverCount_le_bound hΔ (half_lt_self hα0) hu_val
  have hB_eq : 2 * C / ((α_exp - α_exp / 2) * (Δ : ℝ)) = 4 * C / (α_exp * (Δ : ℝ)) := by
    have hαne : α_exp ≠ 0 := ne_of_gt hα0
    have hΔne : (Δ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hΔ)
    field_simp [hαne, hΔne]
    ring
  rw [hB_eq] at hcov_sum
  have hpow_nn : 0 ≤ (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) := by positivity
  have hin2 : ∑ i : Fin m, (inClFalsifiedCount inst i u : ℝ) ≤
      (4 * C / (α_exp * (Δ : ℝ))) * (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) *
        ((u.X ×ˢ u.Y).card : ℝ) := by
    have h1 := le_trans hin (mul_le_mul_of_nonneg_left hcov_sum hpow_nn)
    linarith
  rw [hcov] at hsplit
  rw [hu_X, hu_Y] at hnot hin2
  linarith

end SubcubeBipartiteLowerBound

/-! ## Section 4: Main Bipartite CNF Theorem (`Theorem 7`) and `exp (-5) < 1 / 140` -/

section MainBipartiteTheorem

/-- Tight numerical bound `Real.exp (-5) < 1 / 140`, used in `Theorem 7` after padding small
protocols to communication depth `d' = max d 5`. -/
theorem exp_neg_five_lt : Real.exp (-5 : ℝ) < 1 / 140 := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he5 : (140 : ℝ) < Real.exp 5 := by
    have hpow : (140 : ℝ) < (2.7182818283 : ℝ) ^ (5 : Nat) := by norm_num
    have hlt : (2.7182818283 : ℝ) ^ (5 : Nat) < (Real.exp 1) ^ (5 : Nat) :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp5 : (Real.exp 1) ^ (5 : Nat) = Real.exp 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  have hneg : Real.exp (-5 : ℝ) = (Real.exp 5)⁻¹ := Real.exp_neg 5
  rw [hneg, one_div]
  exact inv_strictAnti₀ (by norm_num) he5

/-- **Main Bipartite CNF Search Lower Bound (`Theorem 7` of RSSY25):**
For any `(r, α Δ)`-bipartite expanding CNF instance `inst` on `(VX → Bool) × (VY → Bool)`
(`1 ≤ r`, `0 < Δ`, `0 < α ≤ 1`), any `γ ∈ (0, 1)`, and any deterministic communication
protocol `prot` of cost `≤ d` satisfying `7 * max d 5 / (1 - γ) ≤ α^2 * r * Δ / 16`, the
fraction of input pairs `(x, y)` at which `prot x y` outputs a falsified clause is at most
`((28 * max d 5 / ((1 - γ) * α * Δ)) + 1) * 2 ^ (-γ * α * Δ / 2) + exp (-max d 5)`. -/
theorem bipartite_cnf_comm_error_le {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m r Δ : Nat}
    (inst : BipartiteCNFInstance VX VY m)
    (hr : 1 ≤ r) (hΔ : 0 < Δ) {γ α_exp : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α_exp) (hα1 : α_exp ≤ 1)
    (hexpX : IsBipartiteGraphExpander inst.nbrsX r Δ (α_exp * (Δ : ℝ)))
    (hexpY : IsBipartiteGraphExpander inst.nbrsY r Δ (α_exp * (Δ : ℝ)))
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) (Fin m)) {d : Nat}
    (hcost : prot.ccCost ≤ d)
    (hcodim_ub : 7 * ((max d 5 : Nat) : ℝ) / (1 - γ) ≤
      α_exp ^ 2 * (r : ℝ) * (Δ : ℝ) / 16) :
    let d' := max d 5
    (((Finset.univ : Finset ((VX → Bool) × (VY → Bool))).filter
      (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card : ℝ) ≤
      (((28 * (d' : ℝ) / ((1 - γ) * α_exp * (Δ : ℝ))) + 1) *
        (2 : ℝ) ^ (-γ * α_exp * (Δ : ℝ) / 2) + Real.exp (-(d' : ℝ))) *
      ((Finset.univ : Finset ((VX → Bool) × (VY → Bool))).card : ℝ) := by
  intro d'
  have hcost' : prot.ccCost ≤ d' := le_trans hcost (le_max_left d 5)
  obtain ⟨t, hvalid, hagree, hX, hY, hI0, hJ0, herr⟩ :=
    general_to_subcube prot hcost' hγ0 hγ1
  have hsub := subcube_bipartite_cnf_error_le inst hr hΔ (le_of_lt hγ0) hα0 hα1
    hexpX hexpY hcodim_ub hvalid hI0 hJ0 prot hagree
  have hpart :
      (Finset.univ : Finset ((VX → Bool) × (VY → Bool))).filter
        (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2)) ⊆
      t.coveredPairs.filter (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2)) ∪
      (Finset.univ : Finset ((VX → Bool) × (VY → Bool))).filter (fun p => p ∉ t.coveredPairs) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpU, hpf⟩
    by_cases hcov : p ∈ t.coveredPairs
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcov, hpf⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpU, hcov⟩)
  have hcard_le :
      (((Finset.univ : Finset ((VX → Bool) × (VY → Bool))).filter
        (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card : ℝ) ≤
      ((t.coveredPairs.filter (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card : ℝ) +
      (((Finset.univ : Finset ((VX → Bool) × (VY → Bool))).filter
        (fun p => p ∉ t.coveredPairs)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hpart) (Finset.card_union_le _ _)
  have hprod_eq : t.X ×ˢ t.Y = (Finset.univ : Finset ((VX → Bool) × (VY → Bool))) := by
    rw [hX, hY]
    ext p; simp
  rw [hprod_eq] at hsub
  have hcoef : 4 * (7 * (d' : ℝ) / (1 - γ)) / (α_exp * (Δ : ℝ)) =
      28 * (d' : ℝ) / ((1 - γ) * α_exp * (Δ : ℝ)) := by
    have h1mγ : 1 - γ ≠ 0 := ne_of_gt (sub_pos.mpr hγ1)
    have hαne : α_exp ≠ 0 := ne_of_gt hα0
    have hΔne : (Δ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hΔ)
    field_simp [h1mγ, hαne, hΔne]
    ring
  rw [hcoef] at hsub
  linarith

/-- Specialization of `bipartite_cnf_comm_error_le` (`Theorem 7`) at `γ = α` (when `α < 1`). -/
theorem bipartite_cnf_comm_error_le_at_alpha {VX VY : Type} [Fintype VX] [DecidableEq VX]
    [Fintype VY] [DecidableEq VY] {m r Δ : Nat}
    (inst : BipartiteCNFInstance VX VY m)
    (hr : 1 ≤ r) (hΔ : 0 < Δ) {α_exp : ℝ}
    (hα0 : 0 < α_exp) (hα1 : α_exp < 1)
    (hexpX : IsBipartiteGraphExpander inst.nbrsX r Δ (α_exp * (Δ : ℝ)))
    (hexpY : IsBipartiteGraphExpander inst.nbrsY r Δ (α_exp * (Δ : ℝ)))
    (prot : DetCommProtocol (VX → Bool) (VY → Bool) (Fin m)) {d : Nat}
    (hcost : prot.ccCost ≤ d)
    (hcodim_ub : 7 * ((max d 5 : Nat) : ℝ) / (1 - α_exp) ≤
      α_exp ^ 2 * (r : ℝ) * (Δ : ℝ) / 16) :
    let d' := max d 5
    (((Finset.univ : Finset ((VX → Bool) × (VY → Bool))).filter
      (fun p => inst.falsifies p.1 p.2 (prot.eval p.1 p.2))).card : ℝ) ≤
      (((28 * (d' : ℝ) / ((1 - α_exp) * α_exp * (Δ : ℝ))) + 1) *
        (2 : ℝ) ^ (-α_exp ^ 2 * (Δ : ℝ) / 2) + Real.exp (-(d' : ℝ))) *
      ((Finset.univ : Finset ((VX → Bool) × (VY → Bool))).card : ℝ) := by
  have h := bipartite_cnf_comm_error_le inst hr hΔ hα0 hα1 hα0 (le_of_lt hα1)
    hexpX hexpY prot hcost hcodim_ub
  rwa [show -α_exp * α_exp * (Δ : ℝ) / 2 = -α_exp ^ 2 * (Δ : ℝ) / 2 by ring] at h

end MainBipartiteTheorem

end PNP.RSSY25ExpanderClosureAndBipartiteCore
