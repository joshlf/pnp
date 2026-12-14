/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FRT12YannakakisAndRegularFoldCore

/-!
# Extended Formulations for Polygons — Universal `Ω(log n)` & Generic `√(2n)` Lower Bounds (FRT12)

This module formalizes Section 1's universal face-counting lower bound and Section 4 (Theorem 3)
of Samuel Fiorini, Thomas Rothvoß, and Hans Raj Tiwary, *Extended Formulations for Polygons*,
*Discrete & Computational Geometry* 48(3):658–668 (2012),
`https://doi.org/10.1007/s00454-012-9421-9` (`https://arxiv.org/abs/1107.0371`), with `0`
`MeasureTheory` and `0` external black boxes:

1. **Section 1 Universal Face-Counting Lower Bound (`Section 1`):**
   - Defines `activeSetOn` and proves `exposed_face_subset_of_activeSet_subset` via relative
     interior averaging on any bounded linear extension `ext : Extension P k`.
   - Proves **`frt12_sec1_polygon_xc_ge_log_faces`**: every `CyclicConvex` planar `n`-gon (`n ≥ 3`)
     satisfies `2 * n + 2 ≤ 2 ^ xc(P)` and `Real.logb 2 (2 * n + 2) ≤ (xc P : ℝ)`.
2. **Affine Reduction, `k ≥ d' + 1`, and Cramer Vertex Lifting (`Section 2`):**
   - Reduces any bounded linear extension `Q = {w ∈ ℝ^e : C w = g ∧ E w ≤ f}` (`k` inequalities)
     projecting linearly onto a 2D polygon `P` to a bounded nonempty inequality-only polyhedron
     `Q' = {z ∈ ℝ^{d'} : E' z ≤ f'}` (`d' ≥ 2`, `k` inequalities) projecting onto the first two
     coordinates (`extension_reduce_to_full_dim`).
   - Proves `d' + 1 ≤ k` (`bounded_ineq_polyhedron_facet_ge_dim_succ`).
   - Maximizes active-row rank over the fiber of any extreme point `v₀` of `P` to obtain a basic
     feasible solution `z^*` solving an invertible `d' × d'` subsystem, proving by Cramer's rule
     (`Matrix.mulVec_cramer`) that `v₀ 0, v₀ 1 ∈ IntermediateField.adjoin ℚ (E', f')`.
3. **`0`-`MeasureTheory` `TranscendenceBasis` Bound & Theorem 3 (`Section 3`):**
   - Proves via `Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis` that if `N`
     `ℚ`-algebraically independent reals lie inside `IntermediateField.adjoin ℚ (Set.range β)`
     for `β : Fin M → ℝ`, then `N ≤ M` (`card_le_of_algIndep_subset_adjoin`).
   - Proves **Theorem 3 (`frt12_thm3_generic_polygon_xc_ge_sqrt_2n`)**: every generic convex
     `n`-gon `P` (`n ≥ 3`) satisfies `2 * n ≤ xc(P) ^ 2` and `Real.sqrt (2 * n) ≤ (xc P : ℝ)`.
4. **Unconditional Existence of Generic Convex `n`-gons (`Section 4`):**
   - Proves that strict negative triple orientation (`i < j < k → direction v[i] v[j] v[k] < 0`)
     implies `CyclicConvex v` (`cyclicConvex_of_neg_triples`).
   - Perturbs the parabola vertices `(i + 1, (i + 1)^2)` inside open `ε`-intervals using
     `Cardinal.mk_Ioo_real` and countability of `Algebra.IsAlgebraic`, proving
     **`exists_generic_convex_ngon`** for every `n ≥ 3`.
-/

set_option autoImplicit false

namespace PNP.FRT12GenericPolygonTranscendenceCore

open scoped BigOperators Matrix Cardinal
open Finset PNP.KS86Chan96OutputSensitiveHullCore
open PNP.FRT12YannakakisAndRegularFoldCore

/-! ## Section 1: Universal Face-Counting Lower Bound (`2 * n + 2 ≤ 2 ^ xc(P)`) -/

/-- Active inequality set `act(F)` of an extension `ext` on a subset `F ⊆ P`. -/
noncomputable def activeSetOn {d k : ℕ} {P : Set (Fin d → ℝ)} (ext : Extension P k)
    (F : Set (Fin d → ℝ)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun l : Fin k =>
    ∀ w ∈ ext.polytope, ext.proj *ᵥ w ∈ F → ext.E l ⬝ᵥ w = ext.f l)

/-- Existence of a relative-interior point `w₁ ∈ ext.polytope ∩ π⁻¹(F)` attaining strict
inequality on every `l ∉ activeSetOn ext F`. -/
private theorem exists_relInt_on_face {d k : ℕ} {P : Set (Fin d → ℝ)} (ext : Extension P k)
    {c : Fin d → ℝ} {δ : ℝ} (hFne : ({x ∈ P | c ⬝ᵥ x = δ}).Nonempty) :
    let F := {x ∈ P | c ⬝ᵥ x = δ}
    ∃ w₁ ∈ ext.polytope, ext.proj *ᵥ w₁ ∈ F ∧
      ∀ l : Fin k, l ∉ activeSetOn ext F → ext.E l ⬝ᵥ w₁ < ext.f l := by
  classical
  intro F
  let S : Finset (Fin k) := Finset.univ.filter (fun l => l ∉ activeSetOn ext F)
  have hex : ∀ l ∈ S, ∃ w ∈ ext.polytope, ext.proj *ᵥ w ∈ F ∧ ext.E l ⬝ᵥ w < ext.f l := by
    intro l hl
    have hnot : l ∉ activeSetOn ext F := (Finset.mem_filter.mp hl).2
    simp only [activeSetOn, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
    rcases hnot with ⟨w, hwQ, hwF, hne⟩
    exact ⟨w, hwQ, hwF, lt_of_le_of_ne (hwQ.2 l) hne⟩
  by_cases hS : S = ∅
  · rcases hFne with ⟨x₀, hx₀P, hx₀eq⟩
    have hx₀_img : x₀ ∈ (fun w => ext.proj *ᵥ w) '' ext.polytope := by
      have h := hx₀P
      rwa [← ext.proj_eq] at h
    rcases hx₀_img with ⟨w₀, hw₀Q, hw₀x⟩
    have hproj_w0 : ext.proj *ᵥ w₀ = x₀ := hw₀x
    refine ⟨w₀, hw₀Q, ⟨hproj_w0.symm ▸ hx₀P, by rw [hproj_w0]; exact hx₀eq⟩, fun l hl => ?_⟩
    exfalso
    have : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
    rw [hS] at this
    exact Finset.notMem_empty l this
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    choose ws hws using fun l (hl : l ∈ S) => hex l hl
    let M : ℝ := (S.card : ℝ)
    have hMpos : 0 < M := Nat.cast_pos.mpr hSne.card_pos
    let w₁ : Fin ext.dim → ℝ := fun j => (∑ l ∈ S, if hl : l ∈ S then ws l hl j else 0) / M
    have hdot : ∀ u : Fin ext.dim → ℝ,
        u ⬝ᵥ w₁ = (∑ l ∈ S, if hl : l ∈ S then u ⬝ᵥ ws l hl else 0) / M := by
      intro u
      simp only [dotProduct, w₁, mul_div_assoc', ← Finset.sum_div]
      congr 1
      calc ∑ j : Fin ext.dim, u j * ∑ l ∈ S, (if hl : l ∈ S then ws l hl j else 0)
          = ∑ j : Fin ext.dim, ∑ l ∈ S, u j * (if hl : l ∈ S then ws l hl j else 0) :=
            Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ l ∈ S, ∑ j : Fin ext.dim, u j * (if hl : l ∈ S then ws l hl j else 0) :=
            Finset.sum_comm
        _ = ∑ l ∈ S, (if hl : l ∈ S then ∑ j : Fin ext.dim, u j * ws l hl j else 0) :=
            Finset.sum_congr rfl fun l hl => by simp [hl]
    have hw₁Q : w₁ ∈ ext.polytope := by
      refine ⟨fun r => ?_, fun l => ?_⟩
      · rw [hdot]
        have hsum : (∑ l ∈ S, if hl : l ∈ S then ext.C r ⬝ᵥ ws l hl else 0) = M * ext.g r := by
          calc ∑ l ∈ S, (if hl : l ∈ S then ext.C r ⬝ᵥ ws l hl else 0)
              = ∑ l ∈ S, ext.g r :=
                Finset.sum_congr rfl fun l hl => by simp [hl, (hws l hl).1.1 r]
            _ = M * ext.g r := by simp [M]
        rw [hsum, mul_div_cancel_left₀ _ hMpos.ne']
      · rw [hdot, div_le_iff₀ hMpos]
        calc ∑ l' ∈ S, (if hl' : l' ∈ S then ext.E l ⬝ᵥ ws l' hl' else 0)
            ≤ ∑ _l' ∈ S, ext.f l :=
              Finset.sum_le_sum fun l' hl' => by simp [hl', (hws l' hl').1.2 l]
          _ = ext.f l * M := by simp [M, mul_comm]
    have hw₁P : ext.proj *ᵥ w₁ ∈ P := by
      have hmem : ext.proj *ᵥ w₁ ∈ (fun w => ext.proj *ᵥ w) '' ext.polytope := ⟨w₁, hw₁Q, rfl⟩
      rwa [Extension.polytope, ext.proj_eq] at hmem
    have hw₁eq : c ⬝ᵥ (ext.proj *ᵥ w₁) = δ := by
      have hproj : ∀ i, (ext.proj *ᵥ w₁) i =
          (∑ l ∈ S, if hl : l ∈ S then (ext.proj *ᵥ ws l hl) i else 0) / M := by
        intro i; change ext.proj i ⬝ᵥ w₁ = _; rw [hdot]; rfl
      have hcdot : c ⬝ᵥ (ext.proj *ᵥ w₁) =
          (∑ l ∈ S, if hl : l ∈ S then c ⬝ᵥ (ext.proj *ᵥ ws l hl) else 0) / M := by
        simp only [dotProduct, hproj, mul_div_assoc', ← Finset.sum_div]
        congr 1
        calc ∑ i : Fin d, c i * ∑ l ∈ S, (if hl : l ∈ S then (ext.proj *ᵥ ws l hl) i else 0)
            = ∑ i : Fin d, ∑ l ∈ S, c i * (if hl : l ∈ S then (ext.proj *ᵥ ws l hl) i else 0) :=
              Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ l ∈ S, ∑ i : Fin d, c i * (if hl : l ∈ S then (ext.proj *ᵥ ws l hl) i else 0) :=
              Finset.sum_comm
          _ = ∑ l ∈ S, if hl : l ∈ S then ∑ i : Fin d, c i * (ext.proj *ᵥ ws l hl) i else 0 :=
              Finset.sum_congr rfl fun l hl => by simp [hl]
      rw [hcdot]
      have hsum : (∑ l ∈ S, if hl : l ∈ S then c ⬝ᵥ (ext.proj *ᵥ ws l hl) else 0) = M * δ := by
        calc ∑ l ∈ S, (if hl : l ∈ S then c ⬝ᵥ (ext.proj *ᵥ ws l hl) else 0)
            = ∑ l ∈ S, δ :=
              Finset.sum_congr rfl fun l hl => by simp [hl, (hws l hl).2.1.2]
          _ = M * δ := by simp [M]
      rw [hsum, mul_div_cancel_left₀ _ hMpos.ne']
    refine ⟨w₁, hw₁Q, ⟨hw₁P, hw₁eq⟩, fun l hl => ?_⟩
    have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
    rw [hdot, div_lt_iff₀ hMpos]
    calc ∑ l' ∈ S, (if hl' : l' ∈ S then ext.E l ⬝ᵥ ws l' hl' else 0)
        < ∑ _l' ∈ S, ext.f l := by
          refine Finset.sum_lt_sum (fun l' hl' => ?_) ⟨l, hlS, ?_⟩
          · simp [hl', (hws l' hl').1.2 l]
          · simp [hlS, (hws l hlS).2.2]
      _ = ext.f l * M := by simp [M, mul_comm]

/-- Face-lifting monotonicity lemma: if `F₁` is a nonempty exposed face of `P`, `F₂ ⊆ P`, and
`activeSetOn ext F₁ ⊆ activeSetOn ext F₂`, then `F₂ ⊆ F₁`. -/
theorem exposed_face_subset_of_activeSet_subset {d k : ℕ} {P : Set (Fin d → ℝ)}
    (ext : Extension P k) {c₁ : Fin d → ℝ} {δ₁ : ℝ}
    (hvalid₁ : ∀ x ∈ P, c₁ ⬝ᵥ x ≤ δ₁)
    (hF₁ne : ({x ∈ P | c₁ ⬝ᵥ x = δ₁}).Nonempty)
    {F₂ : Set (Fin d → ℝ)} (hF₂sub : F₂ ⊆ P)
    (hact : activeSetOn ext {x ∈ P | c₁ ⬝ᵥ x = δ₁} ⊆ activeSetOn ext F₂) :
    F₂ ⊆ {x ∈ P | c₁ ⬝ᵥ x = δ₁} := by
  classical
  let F₁ := {x ∈ P | c₁ ⬝ᵥ x = δ₁}
  obtain ⟨w₁, hw₁Q, hw₁F₁, hw₁strict⟩ := exists_relInt_on_face ext hF₁ne
  intro x₂ hx₂
  have hx₂P : x₂ ∈ P := hF₂sub hx₂
  have hx₂_img : x₂ ∈ (fun w => ext.proj *ᵥ w) '' ext.polytope := by
    have h := hx₂P; rwa [← ext.proj_eq] at h
  rcases hx₂_img with ⟨w₂, hw₂Q, hw₂x⟩
  have hproj_w2 : ext.proj *ᵥ w₂ = x₂ := hw₂x
  let S : Finset (Fin k) := Finset.univ.filter (fun l => l ∉ activeSetOn ext F₁)
  have hslack_pos : ∀ l ∈ S, 0 < ext.f l - ext.E l ⬝ᵥ w₁ := fun l hl =>
    sub_pos.mpr (hw₁strict l (Finset.mem_filter.mp hl).2)
  let M : ℝ := 1 + ∑ l ∈ S, |ext.E l ⬝ᵥ w₁ - ext.E l ⬝ᵥ w₂|
  have hMpos : 0 < M := by
    have hsum : 0 ≤ ∑ l ∈ S, |ext.E l ⬝ᵥ w₁ - ext.E l ⬝ᵥ w₂| :=
      Finset.sum_nonneg fun l _ => abs_nonneg _
    linarith
  have heps : ∃ eps : ℝ, 0 < eps ∧
      ∀ l ∈ S, eps * (ext.E l ⬝ᵥ w₁ - ext.E l ⬝ᵥ w₂) ≤ ext.f l - ext.E l ⬝ᵥ w₁ := by
    by_cases hS : S = ∅
    · exact ⟨1, zero_lt_one, fun l hl => by rw [hS] at hl; exact (Finset.notMem_empty l hl).elim⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      obtain ⟨l₀, hl₀S, hl₀min⟩ := S.exists_min_image (fun l => ext.f l - ext.E l ⬝ᵥ w₁) hSne
      have hmin_pos : 0 < ext.f l₀ - ext.E l₀ ⬝ᵥ w₁ := hslack_pos l₀ hl₀S
      refine ⟨(ext.f l₀ - ext.E l₀ ⬝ᵥ w₁) / M, div_pos hmin_pos hMpos, fun l hl => ?_⟩
      have hle_diff : ext.E l ⬝ᵥ w₁ - ext.E l ⬝ᵥ w₂ ≤ M := by
        have h1 : ext.E l ⬝ᵥ w₁ - ext.E l ⬝ᵥ w₂ ≤ |ext.E l ⬝ᵥ w₁ - ext.E l ⬝ᵥ w₂| :=
          le_abs_self _
        have h2 : |ext.E l ⬝ᵥ w₁ - ext.E l ⬝ᵥ w₂| ≤
            ∑ l' ∈ S, |ext.E l' ⬝ᵥ w₁ - ext.E l' ⬝ᵥ w₂| :=
          Finset.single_le_sum (f := fun l' => |ext.E l' ⬝ᵥ w₁ - ext.E l' ⬝ᵥ w₂|)
            (fun l' _ => abs_nonneg _) hl
        linarith
      calc ((ext.f l₀ - ext.E l₀ ⬝ᵥ w₁) / M) * (ext.E l ⬝ᵥ w₁ - ext.E l ⬝ᵥ w₂)
          ≤ ((ext.f l₀ - ext.E l₀ ⬝ᵥ w₁) / M) * M :=
            mul_le_mul_of_nonneg_left hle_diff (div_nonneg hmin_pos.le hMpos.le)
        _ = ext.f l₀ - ext.E l₀ ⬝ᵥ w₁ := div_mul_cancel₀ _ hMpos.ne'
        _ ≤ ext.f l - ext.E l ⬝ᵥ w₁ := hl₀min l hl
  obtain ⟨eps, heps_pos, heps_le⟩ := heps
  let w_eps : Fin ext.dim → ℝ := fun j => (1 + eps) * w₁ j - eps * w₂ j
  have hdot_eps : ∀ u : Fin ext.dim → ℝ,
      u ⬝ᵥ w_eps = (1 + eps) * (u ⬝ᵥ w₁) - eps * (u ⬝ᵥ w₂) := by
    intro u
    simp only [dotProduct, w_eps, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hw_epsQ : w_eps ∈ ext.polytope := by
    refine ⟨fun r => ?_, fun l => ?_⟩
    · rw [hdot_eps, hw₁Q.1 r, hw₂Q.1 r]; ring
    · rw [hdot_eps]
      by_cases hl : l ∈ activeSetOn ext F₁
      · have hl1 : ext.E l ⬝ᵥ w₁ = ext.f l := (Finset.mem_filter.mp hl).2 w₁ hw₁Q hw₁F₁
        have hl2 : ext.E l ⬝ᵥ w₂ = ext.f l :=
          (Finset.mem_filter.mp (hact hl)).2 w₂ hw₂Q (hproj_w2.symm ▸ hx₂)
        rw [hl1, hl2]; linarith
      · have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
        linarith [heps_le l hlS]
  have hx_epsP : ext.proj *ᵥ w_eps ∈ P := by
    have hmem : ext.proj *ᵥ w_eps ∈ (fun w => ext.proj *ᵥ w) '' ext.polytope :=
      ⟨w_eps, hw_epsQ, rfl⟩
    rwa [Extension.polytope, ext.proj_eq] at hmem
  have hle_eps : c₁ ⬝ᵥ (ext.proj *ᵥ w_eps) ≤ δ₁ := hvalid₁ _ hx_epsP
  have hproj_eps : ext.proj *ᵥ w_eps = fun i =>
      (1 + eps) * (ext.proj *ᵥ w₁) i - eps * (ext.proj *ᵥ w₂) i := by
    ext i; change ext.proj i ⬝ᵥ w_eps = _; rw [hdot_eps]; rfl
  have hcdot_eps : c₁ ⬝ᵥ (ext.proj *ᵥ w_eps) =
      (1 + eps) * (c₁ ⬝ᵥ (ext.proj *ᵥ w₁)) - eps * (c₁ ⬝ᵥ (ext.proj *ᵥ w₂)) := by
    rw [hproj_eps]
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hcdot_eps, hw₁F₁.2, hproj_w2] at hle_eps
  have hge : δ₁ ≤ c₁ ⬝ᵥ x₂ := by nlinarith
  exact ⟨hx₂P, le_antisymm (hvalid₁ x₂ hx₂P) hge⟩

/-- Every edge of a `CyclicConvex` polygon is exposed and contains precisely its two endpoints. -/
theorem cyclicConvex_edge_exposed (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i]))
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]) (i : Fin v.size) :
    let P := cyclicConvexToPolytopeRep v hm hcv hs hdir
    {x ∈ P.set | P.A i ⬝ᵥ x = P.b i}.Nonempty ∧
    (∀ j : Fin v.size, P.verts j ∈ {x ∈ P.set | P.A i ⬝ᵥ x = P.b i} ↔
      j = i ∨ j = cyclicNext i) := by
  intro P
  have hslack_eq : ∀ j : Fin v.size,
      s * direction v[i] v[cyclicNext i] v[j] = P.b i - P.A i ⬝ᵥ P.verts j :=
    fun j => scaled_direction_eq_sub_dotProduct s v[i] v[cyclicNext i] v[j]
  have hti : P.A i ⬝ᵥ P.verts i = P.b i := by
    have h := hslack_eq i
    have hd0 : direction v[i] v[cyclicNext i] v[i] = 0 := by simp [direction_apply]
    rw [hd0, mul_zero] at h; linarith
  have htn : P.A i ⬝ᵥ P.verts (cyclicNext i) = P.b i := by
    have h := hslack_eq (cyclicNext i)
    have hd0 : direction v[i] v[cyclicNext i] v[cyclicNext i] = 0 := by simp [direction_apply]
    rw [hd0, mul_zero] at h; linarith
  refine ⟨⟨P.verts i, P.verts_mem i, hti⟩, fun j => ⟨fun hj => ?_, ?_⟩⟩
  · have hzero : s * direction v[i] v[cyclicNext i] v[j] = 0 := by
      have h := hslack_eq j; have heq : P.A i ⬝ᵥ P.verts j = P.b i := hj.2; linarith
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hd0 : direction v[i] v[cyclicNext i] v[j] = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hs_ne
    by_contra hne
    push Not at hne
    have hcn : i ≠ cyclicNext i := by
      intro h; have hv := congrArg Fin.val h; simp only [cyclicNext] at hv
      by_cases hi : i.val + 1 < v.size
      · rw [Nat.mod_eq_of_lt hi] at hv; omega
      · have : i.val + 1 = v.size := by omega
        rw [this, Nat.mod_self] at hv; omega
    exact direction_ne_zero_of_convexIndependent hcv hcn (Ne.symm hne.2) (Ne.symm hne.1) hd0
  · rintro (h | h)
    · rw [h]; exact ⟨P.verts_mem i, hti⟩
    · rw [h]; exact ⟨P.verts_mem (cyclicNext i), htn⟩

/-- Every vertex of a `CyclicConvex` polygon is uniquely exposed by the sum of its two incident
edge functionals. -/
theorem cyclicConvex_vert_exposed (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i]))
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]) (j : Fin v.size) :
    let P := cyclicConvexToPolytopeRep v hm hcv hs hdir
    ∃ (c : Fin 2 → ℝ) (δ : ℝ),
      (∀ x ∈ P.set, c ⬝ᵥ x ≤ δ) ∧ {x ∈ P.set | c ⬝ᵥ x = δ} = {P.verts j} := by
  intro P
  let ip : Fin v.size := cyclicPrev j
  have hcip : cyclicNext ip = j := by
    ext; simp only [ip, cyclicNext, cyclicPrev]
    rw [Nat.mod_add_mod]
    have heq : j.val + (v.size - 1) + 1 = j.val + v.size := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  refine ⟨P.A ip + P.A j, P.b ip + P.b j, fun x hx => ?_, ?_⟩
  · rw [add_dotProduct]; exact add_le_add (P.le_of_mem hx ip) (P.le_of_mem hx j)
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxP, hxeq⟩
      rw [add_dotProduct] at hxeq
      have h1 : P.A ip ⬝ᵥ x = P.b ip := by linarith [P.le_of_mem hxP ip, P.le_of_mem hxP j]
      have h2 : P.A j ⬝ᵥ x = P.b j := by linarith [P.le_of_mem hxP ip, P.le_of_mem hxP j]
      have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have hd1 : direction v[ip] v[j] (vec2ToPair x) = 0 := by
        have hsd := scaled_direction_eq_sub_dotProduct s v[ip] v[cyclicNext ip] (vec2ToPair x)
        rw [pairToVec2_vec2ToPair] at hsd
        have hzero : s * direction v[ip] v[cyclicNext ip] (vec2ToPair x) = 0 := by
          change _ = P.b ip - P.A ip ⬝ᵥ x at hsd; linarith
        have hdir0 : direction v[ip] v[cyclicNext ip] (vec2ToPair x) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hs_ne
        simpa [hcip] using hdir0
      have hd2 : direction v[j] v[cyclicNext j] (vec2ToPair x) = 0 := by
        have hsd := scaled_direction_eq_sub_dotProduct s v[j] v[cyclicNext j] (vec2ToPair x)
        rw [pairToVec2_vec2ToPair] at hsd
        have hzero : s * direction v[j] v[cyclicNext j] (vec2ToPair x) = 0 := by
          change _ = P.b j - P.A j ⬝ᵥ x at hsd; linarith
        exact (mul_eq_zero.mp hzero).resolve_left hs_ne
      have hne_ip_j : ip ≠ j := by
        intro h; have hv := congrArg Fin.val h; simp only [ip, cyclicPrev] at hv
        by_cases hj0 : j.val = 0
        · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · have heq : j.val + (v.size - 1) = (j.val - 1) + v.size := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne_j_cn : j ≠ cyclicNext j := by
        intro h; have hv := congrArg Fin.val h; simp only [cyclicNext] at hv
        by_cases hj : j.val + 1 < v.size
        · rw [Nat.mod_eq_of_lt hj] at hv; omega
        · have : j.val + 1 = v.size := by omega
          rw [this, Nat.mod_self] at hv; omega
      have hne_ip_cn : ip ≠ cyclicNext j := by
        intro h; have hv := congrArg Fin.val h; simp only [ip, cyclicPrev, cyclicNext] at hv
        have hmod : j.val + (v.size - 1) ≡ j.val + 1 [MOD v.size] := hv
        have hmod2 : j.val + (v.size - 1) + 1 ≡ j.val + 1 + 1 [MOD v.size] := hmod.add_right 1
        have hleft : j.val + (v.size - 1) + 1 = j.val + v.size := by omega
        rw [hleft] at hmod2
        have hsub : (j.val + v.size) % v.size = (j.val + 2) % v.size := hmod2
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at hsub
        by_cases hj2 : j.val + 2 < v.size
        · rw [Nat.mod_eq_of_lt hj2] at hsub; omega
        · have heq2 : j.val + 2 = (j.val + 2 - v.size) + v.size := by omega
          rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsub; omega
      have hdet : direction v[ip] v[j] v[cyclicNext j] ≠ 0 :=
        direction_ne_zero_of_convexIndependent hcv hne_ip_j hne_j_cn hne_ip_cn
      have hpair : vec2ToPair x = v[j] := by
        let p := vec2ToPair x
        have he1 : (p.1 - v[j].1) * (v[ip].2 - v[j].2) -
            (v[ip].1 - v[j].1) * (p.2 - v[j].2) = 0 := by
          have := direction_swap_ab v[ip] v[j] p
          rw [hd1, neg_zero] at this
          simpa [direction_apply] using this
        have he2 : (p.1 - v[j].1) * (v[cyclicNext j].2 - v[j].2) -
            (v[cyclicNext j].1 - v[j].1) * (p.2 - v[j].2) = 0 := by
          simpa [direction_apply] using hd2
        have hdet' : (v[ip].1 - v[j].1) * (v[cyclicNext j].2 - v[j].2) -
            (v[cyclicNext j].1 - v[j].1) * (v[ip].2 - v[j].2) ≠ 0 := by
          intro hz; apply hdet; rw [direction_apply]; linarith
        have hx1 : ((v[ip].1 - v[j].1) * (v[cyclicNext j].2 - v[j].2) -
            (v[cyclicNext j].1 - v[j].1) * (v[ip].2 - v[j].2)) * (p.1 - v[j].1) = 0 := by
          linear_combination -(v[cyclicNext j].1 - v[j].1) * he1 + (v[ip].1 - v[j].1) * he2
        have hx2 : ((v[ip].1 - v[j].1) * (v[cyclicNext j].2 - v[j].2) -
            (v[cyclicNext j].1 - v[j].1) * (v[ip].2 - v[j].2)) * (p.2 - v[j].2) = 0 := by
          linear_combination -(v[cyclicNext j].2 - v[j].2) * he1 + (v[ip].2 - v[j].2) * he2
        exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx1).resolve_left hdet'))
          (sub_eq_zero.mp ((mul_eq_zero.mp hx2).resolve_left hdet'))
      rw [← pairToVec2_vec2ToPair x, hpair]; rfl
    · rintro rfl
      refine ⟨P.verts_mem j, ?_⟩
      rw [add_dotProduct]
      have h1 : P.A ip ⬝ᵥ P.verts j = P.b ip :=
        ((cyclicConvex_edge_exposed v hm hcv hs hdir ip).2 j |>.mpr (Or.inr hcip.symm)).2
      have h2 : P.A j ⬝ᵥ P.verts j = P.b j :=
        ((cyclicConvex_edge_exposed v hm hcv hs hdir j).2 j |>.mpr (Or.inl rfl)).2
      linarith

/-- **Section 1 Universal Face-Counting Lower Bound (`frt12_sec1_polygon_xc_ge_log_faces`):**
Every convex `n`-gon `v` (`CyclicConvex v`, `n ≥ 3`) satisfies `2 * n + 2 ≤ 2 ^ k` for every
size-`k` bounded linear extension, hence `2 * n + 2 ≤ 2 ^ xc(P)` and
`Real.logb 2 (2 * n + 2) ≤ (xc P : ℝ)`. -/
theorem frt12_sec1_polygon_xc_ge_log_faces (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size)
    (hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i]))
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]) :
    let P := cyclicConvexToPolytopeRep v hm hcv hs hdir
    (∀ k : ℕ, HasXcLe P.set k → 2 * v.size + 2 ≤ 2 ^ k) ∧
    2 * v.size + 2 ≤ 2 ^ xc P ∧
    Real.logb 2 (2 * (v.size : ℝ) + 2) ≤ (xc P : ℝ) := by
  intro P
  have hmain : ∀ k : ℕ, HasXcLe P.set k → 2 * v.size + 2 ≤ 2 ^ k := by
    rintro k ⟨ext⟩
    classical
    let faceSet : Fin v.size ⊕ Fin v.size ⊕ Bool → Set (Fin 2 → ℝ)
      | .inl j => {P.verts j}
      | .inr (.inl i) => {x ∈ P.set | P.A i ⬝ᵥ x = P.b i}
      | .inr (.inr true) => P.set
      | .inr (.inr false) => ∅
    have hverts_inj : Function.Injective P.verts := fun i j hij =>
      hcv.injective (by simpa [P, cyclicConvexToPolytopeRep] using congrArg vec2ToPair hij)
    have hface_sub : ∀ tag, faceSet tag ⊆ P.set := by
      rintro (j | i | b)
      · exact Set.singleton_subset_iff.mpr (P.verts_mem j)
      · exact fun x hx => hx.1
      · cases b <;> [exact Set.empty_subset _; exact Set.Subset.rfl]
    have hface_exposed : ∀ tag, tag ≠ Sum.inr (Sum.inr false) →
        ∃ (c : Fin 2 → ℝ) (δ : ℝ),
          (∀ x ∈ P.set, c ⬝ᵥ x ≤ δ) ∧
          faceSet tag = {x ∈ P.set | c ⬝ᵥ x = δ} ∧ (faceSet tag).Nonempty := by
      rintro (j | i | b) hne
      · obtain ⟨c, δ, hval, heq⟩ := cyclicConvex_vert_exposed v hm hcv hs hdir j
        exact ⟨c, δ, hval, heq.symm, ⟨P.verts j, rfl⟩⟩
      · exact ⟨P.A i, P.b i, fun x hx => P.le_of_mem hx i, rfl,
          (cyclicConvex_edge_exposed v hm hcv hs hdir i).1⟩
      · cases b
        · exact (hne rfl).elim
        · refine ⟨0, 0, fun _ _ => by simp, ?_, P.set_nonempty⟩
          ext x; simp [faceSet]
    have hcard_verts : ∀ tag,
        (Finset.univ.filter (fun j : Fin v.size => P.verts j ∈ faceSet tag)).card =
          match tag with
          | .inl _ => 1
          | .inr (.inl _) => 2
          | .inr (.inr true) => v.size
          | .inr (.inr false) => 0 := by
      rintro (j₀ | i₀ | b)
      · dsimp only [faceSet]
        convert Finset.card_singleton j₀
        ext j; simp [hverts_inj.eq_iff]
      · have hcn : i₀ ≠ cyclicNext i₀ := by
          intro h; have hv := congrArg Fin.val h; simp only [cyclicNext] at hv
          by_cases hi : i₀.val + 1 < v.size
          · rw [Nat.mod_eq_of_lt hi] at hv; omega
          · have : i₀.val + 1 = v.size := by omega
            rw [this, Nat.mod_self] at hv; omega
        dsimp only
        convert Finset.card_pair hcn
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact (cyclicConvex_edge_exposed v hm hcv hs hdir i₀).2 j
      · cases b
        · simp [faceSet]
        · have heq : Finset.univ.filter (fun j : Fin v.size => P.verts j ∈ P.set) =
              Finset.univ := by ext j; simp [P.verts_mem j]
          simp [faceSet, heq]
    have hface_inj : Function.Injective faceSet := by
      intro t₁ t₂ ht
      have hc := congrArg (fun S =>
        (Finset.univ.filter (fun j : Fin v.size => P.verts j ∈ S)).card) ht
      rw [hcard_verts t₁, hcard_verts t₂] at hc
      rcases t₁ with j₁ | i₁ | b₁ <;> rcases t₂ with j₂ | i₂ | b₂
      · have hmem : P.verts j₁ ∈ faceSet (.inl j₂) := by rw [← ht]; rfl
        exact congrArg Sum.inl (hverts_inj hmem)
      · dsimp only at hc; omega
      · cases b₂ <;> dsimp only at hc <;> omega
      · dsimp only at hc; omega
      · have h1 : i₁ = i₂ ∨ i₁ = cyclicNext i₂ := by
          have hmem : P.verts i₁ ∈ faceSet (.inr (.inl i₂)) := by
            rw [← ht]
            exact (cyclicConvex_edge_exposed v hm hcv hs hdir i₁).2 i₁ |>.mpr (Or.inl rfl)
          exact (cyclicConvex_edge_exposed v hm hcv hs hdir i₂).2 i₁ |>.mp hmem
        have h2 : cyclicNext i₁ = i₂ ∨ cyclicNext i₁ = cyclicNext i₂ := by
          have hmem : P.verts (cyclicNext i₁) ∈ faceSet (.inr (.inl i₂)) := by
            rw [← ht]
            exact (cyclicConvex_edge_exposed v hm hcv hs hdir i₁).2 (cyclicNext i₁) |>.mpr (Or.inr rfl)
          exact (cyclicConvex_edge_exposed v hm hcv hs hdir i₂).2 (cyclicNext i₁) |>.mp hmem
        rcases h1 with rfl | rfl
        · rfl
        · rcases h2 with hloop | hself
          · exfalso
            have hv := congrArg Fin.val hloop; simp only [cyclicNext] at hv
            have hmod : (i₂.val + 2) % v.size = i₂.val := by
              rw [Nat.mod_add_mod] at hv; simpa [Nat.add_assoc] using hv
            by_cases hi : i₂.val + 2 < v.size
            · rw [Nat.mod_eq_of_lt hi] at hmod; omega
            · have heq : i₂.val + 2 = (i₂.val + 2 - v.size) + v.size := by omega
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · exact congrArg (Sum.inr ∘ Sum.inl) (cyclicNext_injective hself)
      · cases b₂ <;> dsimp only at hc <;> omega
      · cases b₁ <;> dsimp only at hc <;> omega
      · cases b₁ <;> dsimp only at hc <;> omega
      · cases b₁ <;> cases b₂ <;> dsimp only at hc <;> first | rfl | omega
    have hnot_univ : ∀ tag, tag ≠ Sum.inr (Sum.inr false) →
        activeSetOn ext (faceSet tag) ≠ Finset.univ := by
      intro tag hne huniv
      obtain ⟨_, _, _, _, hne_set⟩ := hface_exposed tag hne
      have hsub : ∀ idx : Fin v.size, faceSet tag ⊆ {P.verts idx} := by
        intro idx
        obtain ⟨c₀, δ₀, hval₀, hfeq₀⟩ := cyclicConvex_vert_exposed v hm hcv hs hdir idx
        rw [← hfeq₀]
        refine exposed_face_subset_of_activeSet_subset ext hval₀
          ⟨P.verts idx, by rw [hfeq₀]; rfl⟩ (hface_sub tag) ?_
        rw [huniv]; exact Finset.subset_univ _
      rcases hne_set with ⟨x, hx⟩
      have h01 : (⟨0, by omega⟩ : Fin v.size) = ⟨1, by omega⟩ :=
        hverts_inj ((hsub ⟨0, by omega⟩ hx).symm.trans (hsub ⟨1, by omega⟩ hx))
      have := congrArg Fin.val h01; simp at this
    have hact_empty : activeSetOn ext (faceSet (Sum.inr (Sum.inr false))) = Finset.univ := by
      ext l; simp [activeSetOn, faceSet]
    have hact_inj : Function.Injective (fun tag => activeSetOn ext (faceSet tag)) := by
      intro t₁ t₂ heq
      dsimp only at heq
      by_cases h1 : t₁ = Sum.inr (Sum.inr false)
      · by_cases h2 : t₂ = Sum.inr (Sum.inr false)
        · rw [h1, h2]
        · exact (hnot_univ t₂ h2 (heq.symm.trans (h1 ▸ hact_empty))).elim
      · by_cases h2 : t₂ = Sum.inr (Sum.inr false)
        · exact (hnot_univ t₁ h1 (heq.trans (h2 ▸ hact_empty))).elim
        · obtain ⟨c₁, δ₁, hval₁, hfeq₁, hne₁⟩ := hface_exposed t₁ h1
          obtain ⟨c₂, δ₂, hval₂, hfeq₂, hne₂⟩ := hface_exposed t₂ h2
          have hsub21 : faceSet t₂ ⊆ faceSet t₁ := by
            rw [hfeq₁]
            refine exposed_face_subset_of_activeSet_subset ext hval₁ (hfeq₁ ▸ hne₁) (hface_sub t₂) ?_
            rw [← hfeq₁, heq]
          have hsub12 : faceSet t₁ ⊆ faceSet t₂ := by
            rw [hfeq₂]
            refine exposed_face_subset_of_activeSet_subset ext hval₂ (hfeq₂ ▸ hne₂) (hface_sub t₁) ?_
            rw [← hfeq₂, heq]
          exact hface_inj (Set.Subset.antisymm hsub12 hsub21)
    have hcard := Fintype.card_le_of_injective _ hact_inj
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_finset] at hcard
    omega
  have hxc_pow : 2 * v.size + 2 ≤ 2 ^ xc P := hmain (xc P) (xc_spec P)
  refine ⟨hmain, hxc_pow, ?_⟩
  have hpos : (0 : ℝ) < 2 * (v.size : ℝ) + 2 := by positivity
  have hreal : (2 * (v.size : ℝ) + 2) ≤ (2 : ℝ) ^ (xc P) := by exact_mod_cast hxc_pow
  calc Real.logb 2 (2 * (v.size : ℝ) + 2)
      ≤ Real.logb 2 ((2 : ℝ) ^ (xc P)) := Real.logb_le_logb_of_le (by norm_num) hpos hreal
    _ = (xc P : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ## Section 2: Affine Reduction, `k ≥ d' + 1`, and Cramer Vertex Lifting -/

/-- Coordinate-projection onto the first two coordinates of `Fin d' → ℝ` (`2 ≤ d'`). -/
def projFirstTwo {d' : ℕ} (hd' : 2 ≤ d') (z : Fin d' → ℝ) : Fin 2 → ℝ :=
  ![z ⟨0, by omega⟩, z ⟨1, by omega⟩]

/-- Reduced full-dimensional inequality-only extension of a 2D set `P ⊆ ℝ^2`: a nonempty bounded
polyhedron `Q' = {z ∈ ℝ^{d'} : E' z ≤ f'}` (`2 ≤ d'`, `k` inequalities, zero equalities) whose
projection onto the first two coordinates equals `P`. -/
structure FullDimIneqExtension (P : Set (Fin 2 → ℝ)) (k : ℕ) where
  -- Affine dimension `d' ≥ 2` of the reduced extension `Q'`.
  dim : ℕ
  -- `2 ≤ dim`.
  two_le_dim : 2 ≤ dim
  -- Reduced inequality matrix `E' ∈ ℝ^{k × d'}`.
  E : Matrix (Fin k) (Fin dim) ℝ
  -- Reduced inequality right-hand side `f' ∈ ℝ^k`.
  f : Fin k → ℝ
  -- Coordinatewise boundedness of `Q' = {z : E' z ≤ f'}`.
  bounded : ∃ B : ℝ, ∀ z : Fin dim → ℝ, (∀ l, E l ⬝ᵥ z ≤ f l) → ∀ j, |z j| ≤ B
  -- Exact first-two-coordinate projection identity `{projFirstTwo z | E' z ≤ f'} = P`.
  proj_eq :
    (projFirstTwo two_le_dim) '' {z : Fin dim → ℝ | ∀ l, E l ⬝ᵥ z ≤ f l} = P

/-- **Affine Reduction (`extension_reduce_to_full_dim`):**
Any size-`k` bounded linear extension `ext` of a 2D set `P` containing three non-collinear points
reduces to a `FullDimIneqExtension P k` (eliminating all affine equalities while keeping `k`
inequalities and making the projection literally `(z_0, z_1)`). -/
theorem extension_reduce_to_full_dim {P : Set (Fin 2 → ℝ)} {k : ℕ} (ext : Extension P k)
    {p0 p1 p2 : ℝ × ℝ} (hp0 : pairToVec2 p0 ∈ P) (hp1 : pairToVec2 p1 ∈ P)
    (hp2 : pairToVec2 p2 ∈ P) (hdet : direction p0 p1 p2 ≠ 0) :
    Nonempty (FullDimIneqExtension P k) := by
  classical
  have hpre : ∀ x ∈ P, ∃ w ∈ ext.polytope, ext.proj *ᵥ w = x := by
    intro x hx
    have h := hx; rwa [← ext.proj_eq] at h
  obtain ⟨w0, hw0Q, hw0p⟩ := hpre _ hp0
  obtain ⟨w1, hw1Q, hw1p⟩ := hpre _ hp1
  obtain ⟨w2, hw2Q, hw2p⟩ := hpre _ hp2
  -- Subspace `V` = linear span of differences `w - w0` (`w ∈ Q`).
  let V : Submodule ℝ (Fin ext.dim → ℝ) := Submodule.span ℝ ((fun w => w - w0) '' ext.polytope)
  have hmemV : ∀ w ∈ ext.polytope, w - w0 ∈ V := fun w hw =>
    Submodule.subset_span ⟨w, hw, rfl⟩
  -- Every `u ∈ V` satisfies `C u = 0`.
  have hCV : ∀ u ∈ V, ∀ r : Fin ext.eqCount, ext.C r ⬝ᵥ u = 0 := by
    intro u hu r
    let Z : Submodule ℝ (Fin ext.dim → ℝ) :=
      { carrier := {v | ext.C r ⬝ᵥ v = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by change ext.C r ⬝ᵥ (a + b) = 0; rw [dotProduct_add, ha, hb, add_zero]
        smul_mem' := fun c {a} ha => by change ext.C r ⬝ᵥ (c • a) = 0; rw [dotProduct_smul, ha, smul_zero] }
    have hsub : ((fun w => w - w0) '' ext.polytope) ⊆ (Z : Set (Fin ext.dim → ℝ)) := by
      rintro _ ⟨w, hw, rfl⟩
      change ext.C r ⬝ᵥ (w - w0) = 0
      rw [dotProduct_sub, hw.1 r, hw0Q.1 r, sub_self]
    exact Submodule.span_le.mpr hsub hu
  -- Restriction `π_V : V →ₗ[ℝ] (Fin 2 → ℝ)` of `ext.proj *ᵥ ·` is surjective.
  let πV : V →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun u => ext.proj *ᵥ u.1
      map_add' := fun u₁ u₂ => Matrix.mulVec_add _ _ _
      map_smul' := fun c u => by simpa using Matrix.mulVec_smul ext.proj c u.1 }
  have hsurj : Function.Surjective πV := by
    let u1 : V := ⟨w1 - w0, hmemV w1 hw1Q⟩
    let u2 : V := ⟨w2 - w0, hmemV w2 hw2Q⟩
    have hπ1 : πV u1 = ![p1.1 - p0.1, p1.2 - p0.2] := by
      change ext.proj *ᵥ (w1 - w0) = _
      rw [Matrix.mulVec_sub, hw1p, hw0p]
      ext c; fin_cases c <;> simp [pairToVec2]
    have hπ2 : πV u2 = ![p2.1 - p0.1, p2.2 - p0.2] := by
      change ext.proj *ᵥ (w2 - w0) = _
      rw [Matrix.mulVec_sub, hw2p, hw0p]
      ext c; fin_cases c <;> simp [pairToVec2]
    have hdet' : (p2.1 - p0.1) * (p1.2 - p0.2) - (p1.1 - p0.1) * (p2.2 - p0.2) ≠ 0 := by
      simpa [direction_apply] using hdet
    intro y
    let D : ℝ := (p2.1 - p0.1) * (p1.2 - p0.2) - (p1.1 - p0.1) * (p2.2 - p0.2)
    have hD : D ≠ 0 := hdet'
    let a1 : ℝ := ((p2.1 - p0.1) * y 1 - (p2.2 - p0.2) * y 0) / D
    let a2 : ℝ := ((p1.2 - p0.2) * y 0 - (p1.1 - p0.1) * y 1) / D
    refine ⟨a1 • u1 + a2 • u2, ?_⟩
    rw [map_add, map_smul, map_smul, hπ1, hπ2]
    ext c
    fin_cases c
    · change a1 * (p1.1 - p0.1) + a2 * (p2.1 - p0.1) = y 0
      dsimp only [a1, a2]; field_simp [hD]; dsimp only [D]; ring
    · change a1 * (p1.2 - p0.2) + a2 * (p2.2 - p0.2) = y 1
      dsimp only [a1, a2]; field_simp [hD]; dsimp only [D]; ring
  obtain ⟨b0, hb0⟩ := hsurj ![1, 0]
  obtain ⟨b1, hb1⟩ := hsurj ![0, 1]
  let K : Submodule ℝ (Fin ext.dim → ℝ) := V ⊓ LinearMap.ker (Matrix.mulVecLin ext.proj)
  let mKer : ℕ := Module.finrank ℝ K
  let kBasis : Module.Basis (Fin mKer) ℝ K := Module.finBasis ℝ K
  let d' : ℕ := mKer + 2
  have hd'2 : 2 ≤ d' := by omega
  let B : Fin d' → (Fin ext.dim → ℝ) := fun j =>
    if h0 : j.val = 0 then b0.1
    else if h1 : j.val = 1 then b1.1
    else (kBasis ⟨j.val - 2, by have hj : j.val < mKer + 2 := j.isLt; omega⟩).1
  have hBV : ∀ j : Fin d', B j ∈ V := by
    intro j; dsimp only [B]
    split_ifs with h0 h1
    · exact b0.2
    · exact b1.2
    · exact (kBasis ⟨j.val - 2, by have hj : j.val < mKer + 2 := j.isLt; omega⟩).2.1
  -- Shifted basepoint `w0' = w0 - (π w0)₀ b0 - (π w0)₁ b1` satisfying `π w0' = 0`.
  let w0' : Fin ext.dim → ℝ :=
    w0 - (ext.proj *ᵥ w0) 0 • b0.1 - (ext.proj *ᵥ w0) 1 • b1.1
  have hw0'_diff : w0' - w0 ∈ V := by
    have heq : w0' - w0 = -((ext.proj *ᵥ w0) 0 • b0.1) - (ext.proj *ᵥ w0) 1 • b1.1 := by
      simp [w0', sub_eq_add_neg]; abel
    rw [heq]
    exact V.sub_mem (V.neg_mem (V.smul_mem _ b0.2)) (V.smul_mem _ b1.2)
  have hCw0' : ∀ r : Fin ext.eqCount, ext.C r ⬝ᵥ w0' = ext.g r := by
    intro r
    have hdiff := hCV (w0' - w0) hw0'_diff r
    rw [dotProduct_sub, hw0Q.1 r] at hdiff
    linarith
  have hπw0' : ext.proj *ᵥ w0' = 0 := by
    simp only [w0', Matrix.mulVec_sub, Matrix.mulVec_smul]
    have h0 : ext.proj *ᵥ b0.1 = ![1, 0] := hb0
    have h1 : ext.proj *ᵥ b1.1 = ![0, 1] := hb1
    rw [h0, h1]
    ext c
    fin_cases c
    · change (ext.proj *ᵥ w0) 0 - (ext.proj *ᵥ w0) 0 * 1 - (ext.proj *ᵥ w0) 1 * 0 = 0; ring
    · change (ext.proj *ᵥ w0) 1 - (ext.proj *ᵥ w0) 0 * 0 - (ext.proj *ᵥ w0) 1 * 1 = 0; ring
  -- Linear map `L z = ∑ j, z j • B j` is injective.
  let L : (Fin d' → ℝ) →ₗ[ℝ] (Fin ext.dim → ℝ) :=
    { toFun := fun z => ∑ j : Fin d', z j • B j
      map_add' := fun z₁ z₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hLV : ∀ z : Fin d' → ℝ, L z ∈ V := fun z => by
    change (∑ j : Fin d', z j • B j) ∈ V
    exact V.sum_mem fun j _ => V.smul_mem (z j) (hBV j)
  have hπB : ∀ j : Fin d', ext.proj *ᵥ B j =
      if j.val = 0 then ![1, 0] else if j.val = 1 then ![0, 1] else 0 := by
    intro j; dsimp only [B]
    split_ifs with h0 h1
    · exact hb0
    · exact hb1
    · exact (kBasis ⟨j.val - 2, by have hj : j.val < mKer + 2 := j.isLt; omega⟩).2.2
  have hπL : ∀ z : Fin d' → ℝ, ext.proj *ᵥ L z = projFirstTwo hd'2 z := by
    intro z
    change ext.proj *ᵥ (∑ j : Fin d', z j • B j) = projFirstTwo hd'2 z
    rw [Matrix.mulVec_sum]
    have hterm : ∀ j : Fin d', ext.proj *ᵥ (z j • B j) = z j • (ext.proj *ᵥ B j) :=
      fun j => Matrix.mulVec_smul ext.proj (z j) (B j)
    simp_rw [hterm, hπB]
    ext c
    fin_cases c
    · simp only [Finset.sum_apply, projFirstTwo]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d')]
      · simp
      · intro j _ hne
        have h0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
        by_cases h1 : j.val = 1 <;> simp [h0, h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [Finset.sum_apply, projFirstTwo]
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin d')]
      · simp
      · intro j _ hne
        have h1 : j.val ≠ 1 := fun h => hne (Fin.ext h)
        by_cases h0 : j.val = 0 <;> simp [h0, h1]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hLz : L z = 0 := hz
    have hπz : projFirstTwo hd'2 z = 0 := by rw [← hπL z, hLz, Matrix.mulVec_zero]
    have hz0 : z ⟨0, by omega⟩ = 0 := congrFun hπz 0
    have hz1 : z ⟨1, by omega⟩ = 0 := congrFun hπz 1
    -- Remaining `mKer` coordinates vanish by linear independence of `kBasis`.
    let coeff : Fin mKer → ℝ := fun r => z ⟨r.val + 2, by omega⟩
    have hker_sum : (∑ r : Fin mKer, coeff r • kBasis r) = 0 := by
      apply Subtype.ext
      have h1 : ((∑ r : Fin mKer, coeff r • kBasis r : K) : Fin ext.dim → ℝ) =
          ∑ r : Fin mKer, coeff r • (kBasis r).1 := by
        simp
      rw [h1]
      change (∑ r : Fin mKer, z ⟨r.val + 2, by omega⟩ • (kBasis r).1) = 0
      rw [← hLz]
      change (∑ r : Fin mKer, z ⟨r.val + 2, by omega⟩ • (kBasis r).1) = ∑ j : Fin d', z j • B j
      let e_tail : Fin mKer → Fin d' := fun r => ⟨r.val + 2, by omega⟩
      have he_inj : Function.Injective e_tail := fun a b h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp [e_tail] at this; omega)
      have hsub_sum : (∑ r : Fin mKer, z (e_tail r) • B (e_tail r)) =
          ∑ j : Fin d', z j • B j := by
        rw [← Finset.sum_image (f := fun j : Fin d' => z j • B j) fun a _ b _ h => he_inj h]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
        by_cases h0 : j.val = 0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext h0; rw [hj, hz0, zero_smul]
        · by_cases h1 : j.val = 1
          · have hj : j = ⟨1, by omega⟩ := Fin.ext h1; rw [hj, hz1, zero_smul]
          · exfalso; apply hnot
            refine Finset.mem_image.mpr
              ⟨⟨j.val - 2, by have hj : j.val < mKer + 2 := j.isLt; omega⟩,
                Finset.mem_univ _, Fin.ext ?_⟩
            dsimp [e_tail]; omega
      rw [← hsub_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hne0 : r.val + 2 ≠ 0 := by omega
      have hne1 : r.val + 2 ≠ 1 := by omega
      have hsub : (⟨r.val + 2 - 2, by omega⟩ : Fin mKer) = r := Fin.ext (by dsimp only; omega)
      simp only [e_tail, B, hne0, hne1, ↓reduceDIte, hsub]
    have hcoeff0 : ∀ r : Fin mKer, coeff r = 0 :=
      Fintype.linearIndependent_iff.mp kBasis.linearIndependent coeff hker_sum
    ext j
    by_cases h0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0; rw [hj, hz0]; rfl
    · by_cases h1 : j.val = 1
      · have hj : j = ⟨1, by omega⟩ := Fin.ext h1; rw [hj, hz1]; rfl
      · have hjlt : j.val - 2 < mKer := by have hj : j.val < mKer + 2 := j.isLt; omega
        have hj : j = ⟨(⟨j.val - 2, hjlt⟩ : Fin mKer).val + 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hj]; exact hcoeff0 ⟨j.val - 2, hjlt⟩
  -- Every `u ∈ V` lies in the range of `L`.
  have hL_onto_V : ∀ u ∈ V, ∃ z : Fin d' → ℝ, L z = u := by
    intro u hu
    let y := ext.proj *ᵥ u
    let kvec : Fin ext.dim → ℝ := u - y 0 • b0.1 - y 1 • b1.1
    have hkmem : kvec ∈ K := by
      refine ⟨V.sub_mem (V.sub_mem hu (V.smul_mem _ b0.2)) (V.smul_mem _ b1.2), ?_⟩
      change ext.proj *ᵥ (u - y 0 • b0.1 - y 1 • b1.1) = 0
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul]
      have h0 : ext.proj *ᵥ b0.1 = ![1, 0] := hb0
      have h1 : ext.proj *ᵥ b1.1 = ![0, 1] := hb1
      rw [h0, h1]
      ext c
      fin_cases c
      · change y 0 - y 0 * 1 - y 1 * 0 = 0; ring
      · change y 1 - y 0 * 0 - y 1 * 1 = 0; ring
    let cK : Fin mKer → ℝ := kBasis.repr ⟨kvec, hkmem⟩
    let z : Fin d' → ℝ := fun j =>
      if h0 : j.val = 0 then y 0
      else if h1 : j.val = 1 then y 1
      else cK ⟨j.val - 2, by have hj : j.val < mKer + 2 := j.isLt; omega⟩
    refine ⟨z, ?_⟩
    have hk_eq : (∑ r : Fin mKer, cK r • (kBasis r).1) = kvec := by
      have hrep := kBasis.sum_repr ⟨kvec, hkmem⟩
      have hval := congrArg Subtype.val hrep
      rw [AddSubmonoidClass.coe_finsetSum] at hval
      simpa only [cK, SetLike.val_smul] using hval
    -- Split `L z` into `j = 0`, `j = 1`, and `j ≥ 2`.
    have hsplit : L z = y 0 • b0.1 + y 1 • b1.1 + ∑ r : Fin mKer, cK r • (kBasis r).1 := by
      change (∑ j : Fin d', z j • B j) = _
      let j0 : Fin d' := ⟨0, by omega⟩
      let j1 : Fin d' := ⟨1, by omega⟩
      have h01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; simp [j0, j1] at this
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.add_sum_erase (Finset.univ.erase j0) _
          (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ j1⟩)]
      have ht0 : z j0 • B j0 = y 0 • b0.1 := by simp [z, B, j0]
      have ht1 : z j1 • B j1 = y 1 • b1.1 := by
        have h1_lt : 1 < d' := by omega
        simp [z, B, j1, Nat.mod_eq_of_lt h1_lt]
      have htail : (∑ j ∈ (Finset.univ.erase j0).erase j1, z j • B j) =
          ∑ r : Fin mKer, cK r • (kBasis r).1 := by
        symm
        refine Finset.sum_bij (fun r _ => (⟨r.val + 2, by omega⟩ : Fin d')) ?_ ?_ ?_ ?_
        · intro r _
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          · intro h; have := congrArg Fin.val h; simp [j1] at this
          · intro h; have := congrArg Fin.val h; simp [j0] at this
        · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro j hj
          have hne1 : j.val ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hne0 : j.val ≠ 0 :=
            fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
          have hjlt : j.val - 2 < mKer := by have h := j.isLt; dsimp only [d'] at h; omega
          exact ⟨⟨j.val - 2, hjlt⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro r _
          have hne0 : r.val + 2 ≠ 0 := by omega
          have hne1 : r.val + 2 ≠ 1 := by omega
          have hsub : (⟨r.val + 2 - 2, by omega⟩ : Fin mKer) = r := Fin.ext (by dsimp; omega)
          simp only [z, B, hne0, hne1, ↓reduceDIte, hsub]
      rw [ht0, ht1, htail, add_assoc]
    rw [hsplit, hk_eq]
    simp only [kvec]; abel
  -- Build reduced `(E', f')` and extract left inverse of `L` for boundedness.
  let E' : Matrix (Fin k) (Fin d') ℝ := fun l j => ext.E l ⬝ᵥ B j
  let f' : Fin k → ℝ := fun l => ext.f l - ext.E l ⬝ᵥ w0'
  have hEdot : ∀ (l : Fin k) (z : Fin d' → ℝ),
      E' l ⬝ᵥ z = ext.E l ⬝ᵥ L z := by
    intro l z
    change (∑ j : Fin d', (ext.E l ⬝ᵥ B j) * z j) = ext.E l ⬝ᵥ (∑ j : Fin d', z j • B j)
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
  have hQ'_iff : ∀ z : Fin d' → ℝ,
      (∀ l : Fin k, E' l ⬝ᵥ z ≤ f' l) ↔ w0' + L z ∈ ext.polytope := by
    intro z
    constructor
    · intro hz
      refine ⟨fun r => ?_, fun l => ?_⟩
      · rw [dotProduct_add, hCw0' r, hCV (L z) (hLV z) r, add_zero]
      · rw [dotProduct_add, ← hEdot l z]; linarith [hz l]
    · intro hQ l
      have hl := hQ.2 l
      rw [dotProduct_add, ← hEdot l z] at hl
      linarith
  obtain ⟨Linv, hLinv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL_inj)
  obtain ⟨B_ext, hB_ext⟩ := ext.bounded
  let eBasis : Fin ext.dim → (Fin ext.dim → ℝ) := fun a c => if a = c then 1 else 0
  let B' : ℝ := ∑ j : Fin d', ∑ a : Fin ext.dim, |Linv (eBasis a) j| * (|B_ext| + |w0' a|)
  refine ⟨{
    dim := d'
    two_le_dim := hd'2
    E := E'
    f := f'
    bounded := ⟨B', fun z hz j => ?_⟩
    proj_eq := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hQ : w0' + L z ∈ ext.polytope := (hQ'_iff z).mp hz
        have hproj : ext.proj *ᵥ (w0' + L z) = projFirstTwo hd'2 z := by
          rw [Matrix.mulVec_add, hπw0', zero_add, hπL z]
        have hmem : ext.proj *ᵥ (w0' + L z) ∈ (fun w => ext.proj *ᵥ w) '' ext.polytope :=
          ⟨w0' + L z, hQ, rfl⟩
        rw [hproj] at hmem
        rwa [Extension.polytope, ext.proj_eq] at hmem
      · intro hx
        obtain ⟨w, hwQ, hwx⟩ := hpre x hx
        have hw_sub : w - w0' ∈ V := by
          have heq : w - w0' = (w - w0) - (w0' - w0) := by abel
          rw [heq]; exact V.sub_mem (hmemV w hwQ) hw0'_diff
        obtain ⟨z, hzL⟩ := hL_onto_V (w - w0') hw_sub
        have hw_eq : w0' + L z = w := by rw [hzL]; abel
        refine ⟨z, (hQ'_iff z).mpr (hw_eq.symm ▸ hwQ), ?_⟩
        rw [← hπL z, ← zero_add (ext.proj *ᵥ L z), ← hπw0', ← Matrix.mulVec_add, hw_eq, hwx]
  }⟩
  have hQ : w0' + L z ∈ ext.polytope := (hQ'_iff z).mp hz
  have hLz_eq : z = Linv (L z) := (LinearMap.congr_fun hLinv z).symm
  have hdecomp : L z = ∑ a : Fin ext.dim, (L z a) • eBasis a := by
    ext c; simp [eBasis]
  have hval : z j = ∑ a : Fin ext.dim, L z a * Linv (eBasis a) j := by
    conv_lhs => rw [hLz_eq, hdecomp]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hval]
  have hLz_bd : ∀ a : Fin ext.dim, |L z a| ≤ |B_ext| + |w0' a| := by
    intro a
    have hw_a : |(w0' + L z) a| ≤ B_ext := hB_ext (w0' + L z) hQ.1 hQ.2 a
    have h1 : L z a = (w0' + L z) a - w0' a := by simp
    rw [h1]
    calc |(w0' + L z) a - w0' a|
        ≤ |(w0' + L z) a| + |w0' a| := abs_sub _ _
      _ ≤ B_ext + |w0' a| := by linarith
      _ ≤ |B_ext| + |w0' a| := by linarith [le_abs_self B_ext]
  calc |∑ a : Fin ext.dim, L z a * Linv (eBasis a) j|
      ≤ ∑ a : Fin ext.dim, |L z a * Linv (eBasis a) j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin ext.dim, |Linv (eBasis a) j| * |L z a| :=
        Finset.sum_congr rfl fun a _ => by rw [abs_mul, mul_comm]
    _ ≤ ∑ a : Fin ext.dim, |Linv (eBasis a) j| * (|B_ext| + |w0' a|) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hLz_bd a) (abs_nonneg _)
    _ ≤ B' :=
        Finset.single_le_sum
          (f := fun j' : Fin d' => ∑ a : Fin ext.dim, |Linv (eBasis a) j'| * (|B_ext| + |w0' a|))
          (fun j' _ => Finset.sum_nonneg fun a _ =>
            mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
          (Finset.mem_univ j)

/-- **Facet Count Lower Bound (`bounded_ineq_polyhedron_facet_ge_dim_succ`):**
Every nonempty bounded inequality-only polyhedron `{z ∈ ℝ^{d'} : E z ≤ f}` (`1 ≤ d'`) has at
least `d' + 1` inequalities (`d' + 1 ≤ k`). -/
theorem bounded_ineq_polyhedron_facet_ge_dim_succ {d' k : ℕ} (hd' : 1 ≤ d')
    (E : Matrix (Fin k) (Fin d') ℝ) (f : Fin k → ℝ)
    (hne : ∃ z0 : Fin d' → ℝ, ∀ l, E l ⬝ᵥ z0 ≤ f l)
    (hbd : ∃ B : ℝ, ∀ z : Fin d' → ℝ, (∀ l, E l ⬝ᵥ z ≤ f l) → ∀ j, |z j| ≤ B) :
    d' + 1 ≤ k := by
  rcases hne with ⟨z0, hz0⟩
  rcases hbd with ⟨B, hB⟩
  have hno_ray : ∀ u : Fin d' → ℝ, u ≠ 0 → ∃ l : Fin k, 0 < E l ⬝ᵥ u := by
    intro u hu
    by_contra hle
    push Not at hle
    have hcoord : ∃ j0 : Fin d', u j0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    rcases hcoord with ⟨j0, hj0⟩
    have habs_pos : 0 < |u j0| := abs_pos.mpr hj0
    let t : ℝ := (|B| + |z0 j0| + 1) / |u j0|
    have ht_pos : 0 < t := div_pos (by positivity) habs_pos
    let z : Fin d' → ℝ := z0 + t • u
    have hzQ : ∀ l, E l ⬝ᵥ z ≤ f l := by
      intro l
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith [hz0 l, hle l]
    have hleB : |z j0| ≤ B := hB z hzQ j0
    have hge : t * |u j0| - |z0 j0| ≤ |z j0| := by
      have h1 : |t * u j0| = |(z0 j0 + t * u j0) - z0 j0| := by ring_nf
      have h2 : |(z0 j0 + t * u j0) - z0 j0| ≤ |z0 j0 + t * u j0| + |z0 j0| := abs_sub _ _
      rw [abs_mul, abs_of_pos ht_pos] at h1
      change t * |u j0| - |z0 j0| ≤ |z0 j0 + t * u j0|
      linarith
    have ht_cancel : t * |u j0| = |B| + |z0 j0| + 1 := div_mul_cancel₀ _ habs_pos.ne'
    linarith [le_abs_self B]
  by_contra hlt
  have hle_d : k ≤ d' := by omega
  let M : (Fin d' → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin E
  by_cases hlt_strict : k < d'
  · have hnot_inj : ¬ Function.Injective M := by
      intro hinj
      have hfr := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_fin_fun] at hfr
      omega
    have hne_bot : M.ker ≠ ⊥ := fun h => hnot_inj (LinearMap.ker_eq_bot.mp h)
    rw [Submodule.ne_bot_iff] at hne_bot
    rcases hne_bot with ⟨u, hu_ker, hu_ne⟩
    obtain ⟨l, hl⟩ := hno_ray u hu_ne
    have h0 : E l ⬝ᵥ u = 0 := congrFun hu_ker l
    linarith
  · have hkd : k = d' := by omega
    by_cases hinj : Function.Injective M
    · have hsurj : Function.Surjective M :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [hkd])).mp hinj
      obtain ⟨u, hu⟩ := hsurj (fun _ => -1)
      have hu_ne : u ≠ 0 := by
        intro h0; subst h0
        have := congrFun hu ⟨0, by omega⟩
        simp [M] at this
      obtain ⟨l, hl⟩ := hno_ray u hu_ne
      have hneg : E l ⬝ᵥ u = -1 := congrFun hu l
      linarith
    · have hne_bot : M.ker ≠ ⊥ := fun h => hinj (LinearMap.ker_eq_bot.mp h)
      rw [Submodule.ne_bot_iff] at hne_bot
      rcases hne_bot with ⟨u, hu_ker, hu_ne⟩
      obtain ⟨l, hl⟩ := hno_ray u hu_ne
      have h0 : E l ⬝ᵥ u = 0 := congrFun hu_ker l
      linarith

/-- Helper: every entry of a matrix determinant over `ℝ` lies in `IntermediateField.adjoin ℚ S`
whenever all entries of the matrix lie in `S`. -/
theorem det_mem_adjoin_of_entries_mem {d' : ℕ} {S : Set ℝ} (M : Matrix (Fin d') (Fin d') ℝ)
    (hM : ∀ i j, M i j ∈ IntermediateField.adjoin ℚ S) :
    M.det ∈ IntermediateField.adjoin ℚ S := by
  rw [Matrix.det_apply]
  let K := IntermediateField.adjoin ℚ S
  refine K.sum_mem fun σ _ => ?_
  have hprod : (∏ i : Fin d', M (σ i) i) ∈ K :=
    K.prod_mem fun i _ => hM (σ i) i
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) ∈ K := by
    have hq : algebraMap ℚ ℝ ((Equiv.Perm.sign σ : ℤ) : ℚ) ∈ K := K.algebraMap_mem _
    simpa only [eq_ratCast, Rat.cast_intCast] using hq
  rw [Units.smul_def, zsmul_eq_mul]
  exact K.mul_mem hsign hprod

/-- All `k * (d' + 1)` real parameters defining `(E, f)` bundled as a single `Fin (k * (d' + 1))`
family. -/
def ineqParamVec {d' k : ℕ} (E : Matrix (Fin k) (Fin d') ℝ) (f : Fin k → ℝ) :
    Fin (k * (d' + 1)) → ℝ :=
  fun idx =>
    let l : Fin k := ⟨idx.val / (d' + 1), Nat.div_lt_of_lt_mul (mul_comm k (d' + 1) ▸ idx.isLt)⟩
    let r : ℕ := idx.val % (d' + 1)
    if hr : r < d' then E l ⟨r, hr⟩ else f l

/-- Every entry `E l j` belongs to `Set.range (ineqParamVec E f)`. -/
theorem matrix_entry_mem_ineqParamVec {d' k : ℕ} (E : Matrix (Fin k) (Fin d') ℝ) (f : Fin k → ℝ)
    (l : Fin k) (j : Fin d') :
    E l j ∈ Set.range (ineqParamVec E f) := by
  have hlt : l.val * (d' + 1) + j.val < k * (d' + 1) := by
    have hl : l.val + 1 ≤ k := l.isLt
    have hj : j.val < d' + 1 := by omega
    calc l.val * (d' + 1) + j.val < l.val * (d' + 1) + (d' + 1) := by omega
      _ = (l.val + 1) * (d' + 1) := by ring
      _ ≤ k * (d' + 1) := Nat.mul_le_mul_right _ hl
  refine ⟨⟨l.val * (d' + 1) + j.val, hlt⟩, ?_⟩
  have hdiv : (l.val * (d' + 1) + j.val) / (d' + 1) = l.val := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (l.val * (d' + 1) + j.val) % (d' + 1) = j.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  dsimp only [ineqParamVec]
  have hl_eq : (⟨(l.val * (d' + 1) + j.val) / (d' + 1),
      Nat.div_lt_of_lt_mul (mul_comm k (d' + 1) ▸ hlt)⟩ : Fin k) = l := Fin.ext hdiv
  have hj_lt : (l.val * (d' + 1) + j.val) % (d' + 1) < d' := by rw [hmod]; exact j.isLt
  have hj_eq : (⟨(l.val * (d' + 1) + j.val) % (d' + 1), hj_lt⟩ : Fin d') = j := Fin.ext hmod
  simp only [hj_lt, ↓reduceDIte, hl_eq, hj_eq]

/-- Every RHS entry `f l` belongs to `Set.range (ineqParamVec E f)`. -/
theorem rhs_entry_mem_ineqParamVec {d' k : ℕ} (E : Matrix (Fin k) (Fin d') ℝ) (f : Fin k → ℝ)
    (l : Fin k) :
    f l ∈ Set.range (ineqParamVec E f) := by
  have hlt : l.val * (d' + 1) + d' < k * (d' + 1) := by
    have hl : l.val + 1 ≤ k := l.isLt
    calc l.val * (d' + 1) + d' < l.val * (d' + 1) + (d' + 1) := by omega
      _ = (l.val + 1) * (d' + 1) := by ring
      _ ≤ k * (d' + 1) := Nat.mul_le_mul_right _ hl
  refine ⟨⟨l.val * (d' + 1) + d', hlt⟩, ?_⟩
  have hdiv : (l.val * (d' + 1) + d') / (d' + 1) = l.val := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (l.val * (d' + 1) + d') % (d' + 1) = d' := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  dsimp only [ineqParamVec]
  have hl_eq : (⟨(l.val * (d' + 1) + d') / (d' + 1),
      Nat.div_lt_of_lt_mul (mul_comm k (d' + 1) ▸ hlt)⟩ : Fin k) = l := Fin.ext hdiv
  have hnot : ¬ ((l.val * (d' + 1) + d') % (d' + 1) < d') := by rw [hmod]; omega
  simp only [hnot, ↓reduceDIte, hl_eq]

/-- **Extreme-Point BFS & Cramer Lifting (`extreme_point_cramer_mem_adjoin`):**
For any exposed extreme point `v₀` of `P ⊆ ℝ^2` and any `FullDimIneqExtension P k`, the fiber
`{z ∈ Q' : projFirstTwo z = v₀}` contains a basic feasible solution `z^*` determined by an
invertible `d' × d'` active subsystem, so both coordinates `v₀ 0, v₀ 1` belong to
`IntermediateField.adjoin ℚ (Set.range (ineqParamVec E' f'))`. -/
theorem extreme_point_cramer_mem_adjoin {P : Set (Fin 2 → ℝ)} {k : ℕ}
    (ext : FullDimIneqExtension P k) {v0 : Fin 2 → ℝ}
    (hv0_ext : v0 ∈ P ∧ ∀ p : Fin 2 → ℝ, v0 + p ∈ P → v0 - p ∈ P → p = 0) :
    v0 0 ∈ IntermediateField.adjoin ℚ (Set.range (ineqParamVec ext.E ext.f)) ∧
    v0 1 ∈ IntermediateField.adjoin ℚ (Set.range (ineqParamVec ext.E ext.f)) := by
  classical
  let Q' : Set (Fin ext.dim → ℝ) := {z | ∀ l : Fin k, ext.E l ⬝ᵥ z ≤ ext.f l}
  let Fiber : Set (Fin ext.dim → ℝ) := {z ∈ Q' | projFirstTwo ext.two_le_dim z = v0}
  have hFne : Fiber.Nonempty := by
    have hmem : v0 ∈ projFirstTwo ext.two_le_dim '' Q' := by
      have h := hv0_ext.1; rwa [← ext.proj_eq] at h
    rcases hmem with ⟨z, hzQ, hzp⟩
    exact ⟨z, hzQ, hzp⟩
  let actRows (z : Fin ext.dim → ℝ) : Finset (Fin k) :=
    Finset.univ.filter (fun l : Fin k => ext.E l ⬝ᵥ z = ext.f l)
  let actSpan (z : Fin ext.dim → ℝ) : Submodule ℝ (Fin ext.dim → ℝ) :=
    Submodule.span ℝ ((fun l : Fin k => ext.E l) '' (actRows z : Set (Fin k)))
  let actRank (z : Fin ext.dim → ℝ) : ℕ := Module.finrank ℝ (actSpan z)
  have hrank_le : ∀ z, actRank z ≤ ext.dim := fun z => by
    have h := Submodule.finrank_le (actSpan z)
    simpa [Module.finrank_fin_fun] using h
  -- Maximize `actRank z` over `z ∈ Fiber` via `Nat.find` on `ext.dim - actRank z`.
  have hex_gap : ∃ g : ℕ, ∃ z ∈ Fiber, ext.dim - actRank z = g := by
    rcases hFne with ⟨z0, hz0⟩; exact ⟨ext.dim - actRank z0, z0, hz0, rfl⟩
  let gMin : ℕ := Nat.find hex_gap
  obtain ⟨zStar, hzStarF, hzStar_gap⟩ := Nat.find_spec hex_gap
  have hzStar_max : ∀ z ∈ Fiber, actRank z ≤ actRank zStar := by
    intro z hz
    have hge : gMin ≤ ext.dim - actRank z := Nat.find_min' hex_gap ⟨z, hz, rfl⟩
    have h1 := hrank_le z
    have h2 := hrank_le zStar
    omega
  -- Prove `actRank zStar = ext.dim`.
  have hfull_rank : actRank zStar = ext.dim := by
    by_contra hne
    have hlt : actRank zStar < ext.dim := lt_of_le_of_ne (hrank_le zStar) hne
    -- Extract nonzero `u` orthogonal to all active rows `ext.E l` (`l ∈ actRows zStar`).
    let L_act : (Fin ext.dim → ℝ) →ₗ[ℝ] (actRows zStar → ℝ) :=
      { toFun := fun u l => ext.E l.1 ⬝ᵥ u
        map_add' := fun u₁ u₂ => by ext l; exact dotProduct_add _ _ _
        map_smul' := fun c u => by ext l; exact dotProduct_smul _ _ _ }
    have hrange_le : Module.finrank ℝ (LinearMap.range L_act) ≤ actRank zStar := by
      -- `ker L_act = (actSpan zStar)⊥`, or directly map `LinearDual` / pick a basis of `actSpan zStar`.
      let bA := Module.finBasis ℝ (actSpan zStar)
      let φ : (Fin ext.dim → ℝ) →ₗ[ℝ] (Fin (actRank zStar) → ℝ) :=
        { toFun := fun u a => (bA a).1 ⬝ᵥ u
          map_add' := fun u₁ u₂ => by ext a; exact dotProduct_add _ _ _
          map_smul' := fun c u => by ext a; exact dotProduct_smul _ _ _ }
      have hker_sub : LinearMap.ker φ ≤ LinearMap.ker L_act := by
        intro u hu
        rw [LinearMap.mem_ker] at hu ⊢
        ext l
        have hl_mem : ext.E l.1 ∈ actSpan zStar :=
          Submodule.subset_span ⟨l.1, l.2, rfl⟩
        have hrep : ext.E l.1 = ∑ a : Fin (actRank zStar), (bA.repr ⟨ext.E l.1, hl_mem⟩ a) • (bA a).1 := by
          have h := congrArg Subtype.val (bA.sum_repr ⟨ext.E l.1, hl_mem⟩)
          rw [AddSubmonoidClass.coe_finsetSum] at h
          simpa only [SetLike.val_smul] using h.symm
        change ext.E l.1 ⬝ᵥ u = 0
        rw [hrep, sum_dotProduct]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [smul_dotProduct, smul_eq_mul]
        have ha0 : (bA a).1 ⬝ᵥ u = 0 := congrFun hu a
        rw [ha0, mul_zero]
      have hfr_ker := Submodule.finrank_mono hker_sub
      have hnull1 := LinearMap.finrank_range_add_finrank_ker L_act
      have hnull2 := LinearMap.finrank_range_add_finrank_ker φ
      have hfr_φ : Module.finrank ℝ (LinearMap.range φ) ≤ actRank zStar := by
        have h := Submodule.finrank_le (LinearMap.range φ)
        simpa [Module.finrank_fin_fun] using h
      omega
    have hker_ne : LinearMap.ker L_act ≠ ⊥ := by
      intro hbot
      have hnull := LinearMap.finrank_range_add_finrank_ker L_act
      rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hnull
      omega
    rw [Submodule.ne_bot_iff] at hker_ne
    rcases hker_ne with ⟨u, hu_ker, hu_ne⟩
    have hu_orth : ∀ l ∈ actRows zStar, ext.E l ⬝ᵥ u = 0 := fun l hl =>
      congrFun hu_ker ⟨l, hl⟩
    -- Step 1: `projFirstTwo u = 0` because `v0` is an extreme point of `P`.
    have hu_proj0 : projFirstTwo ext.two_le_dim u = 0 := by
      let S_inact : Finset (Fin k) := Finset.univ.filter (fun l => l ∉ actRows zStar)
      have hslack_pos : ∀ l ∈ S_inact, 0 < ext.f l - ext.E l ⬝ᵥ zStar := by
        intro l hl
        have hnot : l ∉ actRows zStar := (Finset.mem_filter.mp hl).2
        have hne_l : ext.E l ⬝ᵥ zStar ≠ ext.f l := by
          intro heq; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ l, heq⟩)
        exact sub_pos.mpr (lt_of_le_of_ne (hzStarF.1 l) hne_l)
      let M_u : ℝ := 1 + ∑ l ∈ S_inact, |ext.E l ⬝ᵥ u|
      have hMu_pos : 0 < M_u := by
        have : 0 ≤ ∑ l ∈ S_inact, |ext.E l ⬝ᵥ u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have heps : ∃ eps : ℝ, 0 < eps ∧
          ∀ l ∈ S_inact, eps * |ext.E l ⬝ᵥ u| ≤ ext.f l - ext.E l ⬝ᵥ zStar := by
        by_cases hS : S_inact = ∅
        · exact ⟨1, zero_lt_one, fun l hl => by rw [hS] at hl; exact (Finset.notMem_empty l hl).elim⟩
        · obtain ⟨l0, hl0S, hl0min⟩ :=
            S_inact.exists_min_image (fun l => ext.f l - ext.E l ⬝ᵥ zStar)
              (Finset.nonempty_iff_ne_empty.mpr hS)
          have hmpos : 0 < ext.f l0 - ext.E l0 ⬝ᵥ zStar := hslack_pos l0 hl0S
          refine ⟨(ext.f l0 - ext.E l0 ⬝ᵥ zStar) / M_u, div_pos hmpos hMu_pos, fun l hl => ?_⟩
          have hleM : |ext.E l ⬝ᵥ u| ≤ M_u := by
            have h1 : |ext.E l ⬝ᵥ u| ≤ ∑ l' ∈ S_inact, |ext.E l' ⬝ᵥ u| :=
              Finset.single_le_sum (f := fun l' => |ext.E l' ⬝ᵥ u|)
                (fun _ _ => abs_nonneg _) hl
            linarith
          calc ((ext.f l0 - ext.E l0 ⬝ᵥ zStar) / M_u) * |ext.E l ⬝ᵥ u|
              ≤ ((ext.f l0 - ext.E l0 ⬝ᵥ zStar) / M_u) * M_u :=
                mul_le_mul_of_nonneg_left hleM (div_nonneg hmpos.le hMu_pos.le)
            _ = ext.f l0 - ext.E l0 ⬝ᵥ zStar := div_mul_cancel₀ _ hMu_pos.ne'
            _ ≤ ext.f l - ext.E l ⬝ᵥ zStar := hl0min l hl
      obtain ⟨eps, heps_pos, heps_bd⟩ := heps
      have hplusQ : zStar + eps • u ∈ Q' := by
        intro l
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        by_cases hl : l ∈ actRows zStar
        · rw [hu_orth l hl, mul_zero, add_zero]; exact hzStarF.1 l
        · have hb := heps_bd l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
          have habs : ext.E l ⬝ᵥ u ≤ |ext.E l ⬝ᵥ u| := le_abs_self _
          nlinarith
      have hminusQ : zStar - eps • u ∈ Q' := by
        intro l
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        by_cases hl : l ∈ actRows zStar
        · rw [hu_orth l hl, mul_zero, sub_zero]; exact hzStarF.1 l
        · have hb := heps_bd l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
          have habs : -(ext.E l ⬝ᵥ u) ≤ |ext.E l ⬝ᵥ u| := neg_le_abs _
          nlinarith
      have hplusP : v0 + eps • projFirstTwo ext.two_le_dim u ∈ P := by
        have hmem : projFirstTwo ext.two_le_dim (zStar + eps • u) ∈
            projFirstTwo ext.two_le_dim '' Q' := ⟨zStar + eps • u, hplusQ, rfl⟩
        have heq : projFirstTwo ext.two_le_dim (zStar + eps • u) =
            v0 + eps • projFirstTwo ext.two_le_dim u := by
          rw [← hzStarF.2]; ext c; fin_cases c <;> simp [projFirstTwo]
        rw [heq] at hmem; rwa [ext.proj_eq] at hmem
      have hminusP : v0 - eps • projFirstTwo ext.two_le_dim u ∈ P := by
        have hmem : projFirstTwo ext.two_le_dim (zStar - eps • u) ∈
            projFirstTwo ext.two_le_dim '' Q' := ⟨zStar - eps • u, hminusQ, rfl⟩
        have heq : projFirstTwo ext.two_le_dim (zStar - eps • u) =
            v0 - eps • projFirstTwo ext.two_le_dim u := by
          rw [← hzStarF.2]; ext c; fin_cases c <;> simp [projFirstTwo]
        rw [heq] at hmem; rwa [ext.proj_eq] at hmem
      have h0 := hv0_ext.2 (eps • projFirstTwo ext.two_le_dim u) hplusP hminusP
      exact (smul_eq_zero.mp h0).resolve_left heps_pos.ne'
    -- Step 2: By boundedness of `Q'`, some row `l` has `E l · u > 0`.
    have hex_pos : ∃ l : Fin k, 0 < ext.E l ⬝ᵥ u := by
      by_contra hle; push Not at hle
      rcases ext.bounded with ⟨B, hB⟩
      have hcoord : ∃ j0 : Fin ext.dim, u j0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hu_ne (funext hall)
      rcases hcoord with ⟨j0, hj0⟩
      let t : ℝ := (|B| + |zStar j0| + 1) / |u j0|
      have ht_pos : 0 < t := div_pos (by positivity) (abs_pos.mpr hj0)
      have hzQ : ∀ l, ext.E l ⬝ᵥ (zStar + t • u) ≤ ext.f l := fun l => by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [hzStarF.1 l, hle l]
      have hleB : |(zStar + t • u) j0| ≤ B := hB _ hzQ j0
      have h1 : |t * u j0| ≤ |zStar j0 + t * u j0| + |zStar j0| := by
        have := abs_sub (zStar j0 + t * u j0) (zStar j0)
        simpa [add_sub_cancel_left] using this
      rw [abs_mul, abs_of_pos ht_pos, div_mul_cancel₀ _ (abs_pos.mpr hj0).ne'] at h1
      change |zStar j0 + t * u j0| ≤ B at hleB
      linarith [le_abs_self B]
    -- Step 3: Step along `+u` to hit the first inactive boundary constraint `l1`.
    let PosRows : Finset (Fin k) := Finset.univ.filter (fun l => 0 < ext.E l ⬝ᵥ u)
    have hPne : PosRows.Nonempty := by
      rcases hex_pos with ⟨l, hl⟩; exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
    obtain ⟨l1, hl1P, hl1min⟩ :=
      PosRows.exists_min_image (fun l => (ext.f l - ext.E l ⬝ᵥ zStar) / (ext.E l ⬝ᵥ u)) hPne
    have hl1_pos : 0 < ext.E l1 ⬝ᵥ u := (Finset.mem_filter.mp hl1P).2
    let tStar : ℝ := (ext.f l1 - ext.E l1 ⬝ᵥ zStar) / (ext.E l1 ⬝ᵥ u)
    have htStar_nn : 0 ≤ tStar := div_nonneg (sub_nonneg.mpr (hzStarF.1 l1)) hl1_pos.le
    let zNext : Fin ext.dim → ℝ := zStar + tStar • u
    have hzNextF : zNext ∈ Fiber := by
      refine ⟨fun l => ?_, ?_⟩
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        by_cases hl : 0 < ext.E l ⬝ᵥ u
        · have hle := hl1min l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
          have hmul : tStar * (ext.E l ⬝ᵥ u) ≤ ext.f l - ext.E l ⬝ᵥ zStar :=
            (le_div_iff₀ hl).mp hle
          linarith
        · nlinarith [hzStarF.1 l, not_lt.mp hl]
      · have hd2 : 2 ≤ ext.dim := ext.two_le_dim
        have h0_0 : u ⟨0, by omega⟩ = 0 := congrFun hu_proj0 0
        have h0_1 : u ⟨1, by omega⟩ = 0 := congrFun hu_proj0 1
        have h1_0 : zStar ⟨0, by omega⟩ = v0 0 := congrFun hzStarF.2 0
        have h1_1 : zStar ⟨1, by omega⟩ = v0 1 := congrFun hzStarF.2 1
        ext c
        fin_cases c
        · change zStar ⟨0, by omega⟩ + tStar * u ⟨0, by omega⟩ = v0 0
          rw [h0_0, mul_zero, add_zero, h1_0]
        · change zStar ⟨1, by omega⟩ + tStar * u ⟨1, by omega⟩ = v0 1
          rw [h0_1, mul_zero, add_zero, h1_1]
    have hsub_rows : actRows zStar ⊆ actRows zNext := by
      intro l hl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hu_orth l hl, mul_zero, add_zero]
      exact (Finset.mem_filter.mp hl).2
    have hl1_act : l1 ∈ actRows zNext := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ l1, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      dsimp only [tStar]
      rw [div_mul_cancel₀ _ hl1_pos.ne']
      ring
    have hl1_not_span : ext.E l1 ∉ actSpan zStar := by
      intro hmem
      have hu_span : ∀ w ∈ actSpan zStar, w ⬝ᵥ u = 0 := by
        let Z : Submodule ℝ (Fin ext.dim → ℝ) :=
          { carrier := {w | w ⬝ᵥ u = 0}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb => by change (a + b) ⬝ᵥ u = 0; rw [add_dotProduct, ha, hb, add_zero]
            smul_mem' := fun c {a} ha => by change (c • a) ⬝ᵥ u = 0; rw [smul_dotProduct, ha, smul_zero] }
        have hsub : ((fun l : Fin k => ext.E l) '' (actRows zStar : Set (Fin k))) ⊆ (Z : Set _) := by
          rintro _ ⟨l, hl, rfl⟩; exact hu_orth l hl
        exact fun w hw => Submodule.span_le.mpr hsub hw
      linarith [hu_span (ext.E l1) hmem]
    have hspan_lt : actSpan zStar < actSpan zNext := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_rows))) ?_
      intro heq
      have hmem : ext.E l1 ∈ actSpan zNext := Submodule.subset_span ⟨l1, hl1_act, rfl⟩
      rw [← heq] at hmem
      exact hl1_not_span hmem
    have hrank_lt : actRank zStar < actRank zNext := Submodule.finrank_lt_finrank_of_lt hspan_lt
    linarith [hzStar_max zNext hzNextF]
  -- Extract a `d' × d'` invertible active submatrix `M` with `M *ᵥ zStar = b`.
  have hspan_top : actSpan zStar = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hfull_rank)
  let s_rows : Set (Fin ext.dim → ℝ) :=
    (fun l : Fin k => ext.E l) '' (actRows zStar : Set (Fin k))
  obtain ⟨t_sub, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ s_rows
  have hts_top : Submodule.span ℝ (Set.range (Subtype.val : t_sub → Fin ext.dim → ℝ)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    change Submodule.span ℝ t_sub = ⊤
    rw [ht_span]; exact hspan_top
  let b_top : Module.Basis t_sub ℝ (Fin ext.dim → ℝ) := Module.Basis.mk ht_li (le_of_eq hts_top.symm)
  have hfin_t : t_sub.Finite := ((Finset.finite_toSet (actRows zStar)).image _).subset ht_sub
  let _ : Fintype t_sub := hfin_t.fintype
  have ht_card : Fintype.card t_sub = ext.dim := by
    have h1 := Module.finrank_eq_card_basis b_top
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e_idx : Fin ext.dim ≃ t_sub := (Fintype.equivFinOfCardEq ht_card).symm
  have hchoose : ∀ a : Fin ext.dim, ∃ l ∈ actRows zStar, ext.E l = (e_idx a).1 := by
    intro a; exact ht_sub (e_idx a).2
  choose rowIdx hrowAct hrowEq using hchoose
  let M : Matrix (Fin ext.dim) (Fin ext.dim) ℝ := fun a j => ext.E (rowIdx a) j
  let rhs : Fin ext.dim → ℝ := fun a => ext.f (rowIdx a)
  have hM_li : LinearIndependent ℝ M := by
    have heq : M = (fun x : t_sub => x.1) ∘ e_idx := by
      ext a j; exact congrFun (hrowEq a) j
    rw [heq]
    exact ht_li.comp e_idx e_idx.injective
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    have hker : LinearMap.ker (Matrix.mulVecLin Mᵀ) ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective (Matrix.mulVecLin Mᵀ) := LinearMap.ker_eq_bot.mp hbot
      have hsurj : Function.Surjective (Matrix.mulVecLin Mᵀ) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
      let e := LinearEquiv.ofBijective (Matrix.mulVecLin Mᵀ) ⟨hinj, hsurj⟩
      let Minv : Matrix (Fin ext.dim) (Fin ext.dim) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
      have hmul1 : Mᵀ * Minv = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        dsimp only [Minv]
        rw [Matrix.toLin'_toMatrix', Matrix.toLin'_apply']
        apply LinearMap.ext
        intro v
        exact e.apply_symm_apply v
      have hdet1 := congrArg Matrix.det hmul1
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h0, zero_mul] at hdet1
      exact zero_ne_one hdet1
    rw [Submodule.ne_bot_iff] at hker
    rcases hker with ⟨c, hc_ker, hc_ne⟩
    have hsum0 : (∑ a : Fin ext.dim, c a • M a) = 0 := by
      ext j
      have hj := congrFun hc_ker j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hj
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hj
    have hc0 := Fintype.linearIndependent_iff.mp hM_li c hsum0
    exact hc_ne (funext hc0)
  -- Solve `M *ᵥ zStar = rhs` via Cramer's rule (`Matrix.mulVec_cramer`).
  have hMz : M *ᵥ zStar = rhs := by
    ext a
    exact (Finset.mem_filter.mp (hrowAct a)).2
  have hcramer : ∀ j : Fin ext.dim, zStar j = (M.updateCol j rhs).det / M.det := by
    intro j
    have hmul : M *ᵥ (M.cramer rhs) = M.det • rhs := Matrix.mulVec_cramer M rhs
    have hdiff : M *ᵥ (M.det • zStar - M.cramer rhs) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hMz, hmul, sub_self]
    have hzero : M.det • zStar - M.cramer rhs = 0 := by
      have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
      have hinv := Matrix.nonsing_inv_mul M hunit
      have h1 := congrArg (M⁻¹ *ᵥ ·) hdiff
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    have hj := congrFun (sub_eq_zero.mp hzero) j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hj
    exact eq_div_of_mul_eq hM_det_ne (by linarith)
  let S_gen : Set ℝ := Set.range (ineqParamVec ext.E ext.f)
  let K_field := IntermediateField.adjoin ℚ S_gen
  have hM_mem : ∀ a b : Fin ext.dim, M a b ∈ K_field := fun a b =>
    IntermediateField.subset_adjoin ℚ S_gen (matrix_entry_mem_ineqParamVec ext.E ext.f (rowIdx a) b)
  have hrhs_mem : ∀ a : Fin ext.dim, rhs a ∈ K_field := fun a =>
    IntermediateField.subset_adjoin ℚ S_gen (rhs_entry_mem_ineqParamVec ext.E ext.f (rowIdx a))
  have hz_mem : ∀ j : Fin ext.dim, zStar j ∈ K_field := by
    intro j
    rw [hcramer j]
    refine K_field.div_mem (det_mem_adjoin_of_entries_mem (M.updateCol j rhs) fun a b => ?_)
      (det_mem_adjoin_of_entries_mem M hM_mem)
    by_cases hbj : b = j
    · subst hbj; simp only [Matrix.updateCol_self]; exact hrhs_mem a
    · simp only [Matrix.updateCol_ne hbj]; exact hM_mem a b
  have hd2 : 2 ≤ ext.dim := ext.two_le_dim
  have hv0_eq := hzStarF.2
  have h0 : v0 0 = zStar ⟨0, by omega⟩ := (congrFun hv0_eq 0).symm
  have h1 : v0 1 = zStar ⟨1, by omega⟩ := (congrFun hv0_eq 1).symm
  exact ⟨h0 ▸ hz_mem ⟨0, by omega⟩, h1 ▸ hz_mem ⟨1, by omega⟩⟩

/-! ## Section 3: `0`-`MeasureTheory` `TranscendenceBasis` Bound & Theorem 3 (`xc(P) ≥ √(2n)`) -/

/-- **Finite Transcendence Cardinality Bound (`0`-`MeasureTheory`):**
If `α : Fin N → ℝ` is algebraically independent over `ℚ` and every `α i` lies inside the field
extension `ℚ(β_0, ..., β_{M-1}) = IntermediateField.adjoin ℚ (Set.range β)`, then `N ≤ M`. -/
theorem card_le_of_algIndep_subset_adjoin {N M : ℕ} (α : Fin N → ℝ) (β : Fin M → ℝ)
    (halg : AlgebraicIndependent ℚ α)
    (hsub : ∀ i : Fin N, α i ∈ IntermediateField.adjoin ℚ (Set.range β)) :
    N ≤ M := by
  let L := IntermediateField.adjoin ℚ (Set.range β)
  let βL : Fin M → L := fun j => ⟨β j, IntermediateField.subset_adjoin ℚ (Set.range β) ⟨j, rfl⟩⟩
  let αL : Fin N → L := fun i => ⟨α i, hsub i⟩
  -- `L` is algebraic over `Algebra.adjoin ℚ (Set.range βL)` because every element of `L` is a ratio
  -- `r / s` of elements in `Algebra.adjoin ℚ (Set.range βL)`.
  have hL_alg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range βL)) L := by
    constructor
    intro x
    obtain ⟨r, s, hx_eq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ β x.1).mp x.2
    let R := Algebra.adjoin ℚ (Set.range βL)
    have hval_mem : ∀ p : MvPolynomial (Fin M) ℚ,
        ∃ y : R, (y.1 : ℝ) = MvPolynomial.aeval β p := by
      intro p
      refine ⟨⟨MvPolynomial.aeval βL p, ?_⟩, ?_⟩
      · change MvPolynomial.aeval βL p ∈ Algebra.adjoin ℚ (Set.range βL)
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨p, rfl⟩
      · have hcomp : (L.val.comp (MvPolynomial.aeval βL)) = MvPolynomial.aeval β := by
          ext j; simp [βL]
        exact AlgHom.congr_fun hcomp p
    obtain ⟨yr, hyr⟩ := hval_mem r
    obtain ⟨ys, hys⟩ := hval_mem s
    by_cases hs0 : ys = 0
    · have hs0' : MvPolynomial.aeval β s = 0 := by rw [← hys, hs0]; rfl
      have hx0 : x = 0 := Subtype.ext (by rw [hx_eq, hs0', div_zero]; rfl)
      rw [hx0]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ys * Polynomial.X - Polynomial.C yr, ?_, ?_⟩
      · intro hpoly0
        have hcoeff := congrArg (fun p : Polynomial R => p.coeff 1) hpoly0
        simp [Polynomial.coeff_C] at hcoeff
        exact hs0 hcoeff
      · apply Subtype.ext
        have hs_ne : MvPolynomial.aeval β s ≠ 0 := by
          intro h0; apply hs0; apply Subtype.ext; apply Subtype.ext
          change (ys.1 : ℝ) = 0; rw [hys, h0]
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        push_cast
        change (ys.1 : ℝ) * x.1 - (yr.1 : ℝ) = 0
        rw [hyr, hys, hx_eq, mul_div_cancel₀ _ hs_ne, sub_self]
  -- Upper bound `Algebra.trdeg ℚ L ≤ # (Set.range βL) ≤ M`.
  have htr_le : Algebra.trdeg ℚ L ≤ (M : Cardinal) := by
    calc Algebra.trdeg ℚ L ≤ #(Set.range βL) :=
          Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ (Set.range βL)
      _ ≤ #(Fin M) := Cardinal.mk_range_le
      _ = (M : Cardinal) := by simp
  -- Lower bound `N = # (Fin N) ≤ Algebra.trdeg ℚ L` via `exists_isTranscendenceBasis_superset`.
  have hαL_indep : AlgebraicIndependent ℚ αL := by
    have hcomp : L.val ∘ αL = α := rfl
    exact AlgebraicIndependent.of_comp L.val halg
  have hαL_on : AlgebraicIndepOn ℚ id (Set.range αL) :=
    (algebraicIndependent_subtype_range hαL_indep.injective).mpr hαL_indep
  obtain ⟨B, hsubB, hTB⟩ := exists_isTranscendenceBasis_superset hαL_on
  have hcard_le : (N : Cardinal) ≤ Algebra.trdeg ℚ L := by
    calc (N : Cardinal) = #(Fin N) := by simp
      _ = #(Set.range αL) := (Cardinal.mk_range_eq αL hαL_indep.injective).symm
      _ ≤ #B := Cardinal.mk_le_mk_of_subset hsubB
      _ = Algebra.trdeg ℚ L := hTB.cardinalMk_eq_trdeg
  exact Nat.cast_le.mp (hcard_le.trans htr_le)

/-- Flattened `2n`-tuple of vertex coordinates `(v[0].1, v[0].2, ..., v[n-1].1, v[n-1].2)`. -/
def polygonCoordTuple (v : Array (ℝ × ℝ)) : Fin (2 * v.size) → ℝ :=
  fun idx =>
    let j : Fin v.size := ⟨idx.val / 2, by omega⟩
    if idx.val % 2 = 0 then v[j].1 else v[j].2

/-- A planar polygon `v` is **generic** (FRT12 Section 4, p. 5) when it is `CyclicConvex` (`n ≥ 3`)
and its `2n` vertex coordinates are algebraically independent over `ℚ` (which automatically
implies all `2n` coordinates are distinct). -/
def IsGenericPolygon (v : Array (ℝ × ℝ)) : Prop :=
  3 ≤ v.size ∧ CyclicConvex v ∧ AlgebraicIndependent ℚ (polygonCoordTuple v)

/-- **Theorem 3 (Generic Convex `n`-gon Lower Bound, FRT12 Theorem 3, `0`-BB & `0`-MT):**
For every generic convex `n`-gon `v` (`n ≥ 3`), every size-`k` bounded linear extension satisfies
`2 * n ≤ k ^ 2`, hence `2 * n ≤ xc(P) ^ 2` and `Real.sqrt (2 * n) ≤ (xc P : ℝ)`. -/
theorem frt12_thm3_generic_polygon_xc_ge_sqrt_2n (v : Array (ℝ × ℝ)) (hgen : IsGenericPolygon v) :
    let hm := hgen.1
    let hcv := hgen.2.1.1
    ∀ {s : ℝ} (hs : s = 1 ∨ s = -1)
      (hdir : ∀ i j : Fin v.size, 0 ≤ s * direction v[i] v[cyclicNext i] v[j]),
      let P := cyclicConvexToPolytopeRep v hm hcv hs hdir
      (∀ k : ℕ, HasXcLe P.set k → 2 * v.size ≤ k ^ 2) ∧
      2 * v.size ≤ xc P ^ 2 ∧
      Real.sqrt (2 * (v.size : ℝ)) ≤ (xc P : ℝ) := by
  intro hm hcv s hs hdir P
  have hmain : ∀ k : ℕ, HasXcLe P.set k → 2 * v.size ≤ k ^ 2 := by
    rintro k ⟨ext⟩
    -- Non-collinearity of `v[0], v[1], v[2]` enables affine reduction to `FullDimIneqExtension`.
    let i0 : Fin v.size := ⟨0, by omega⟩
    let i1 : Fin v.size := ⟨1, by omega⟩
    let i2 : Fin v.size := ⟨2, by omega⟩
    have hdet : direction v[i0] v[i1] v[i2] ≠ 0 :=
      direction_ne_zero_of_convexIndependent hcv
        (fun h => by have := congrArg Fin.val h; simp [i0, i1] at this)
        (fun h => by have := congrArg Fin.val h; simp [i1, i2] at this)
        (fun h => by have := congrArg Fin.val h; simp [i0, i2] at this)
    obtain ⟨fext⟩ := extension_reduce_to_full_dim ext (P.verts_mem i0) (P.verts_mem i1)
      (P.verts_mem i2) hdet
    -- Bound `fext.dim + 1 ≤ k`.
    have hQ'ne : ∃ z0 : Fin fext.dim → ℝ, ∀ l, fext.E l ⬝ᵥ z0 ≤ fext.f l := by
      have hmem : P.verts i0 ∈ projFirstTwo fext.two_le_dim '' {z | ∀ l, fext.E l ⬝ᵥ z ≤ fext.f l} := by
        rw [fext.proj_eq]; exact P.verts_mem i0
      rcases hmem with ⟨z0, hz0, _⟩
      exact ⟨z0, hz0⟩
    have hk_ge : fext.dim + 1 ≤ k :=
      bounded_ineq_polyhedron_facet_ge_dim_succ (by have := fext.two_le_dim; omega)
        fext.E fext.f hQ'ne fext.bounded
    -- Every vertex coordinate belongs to `IntermediateField.adjoin ℚ (ineqParamVec fext.E fext.f)`.
    have hcoord_mem : ∀ idx : Fin (2 * v.size),
        polygonCoordTuple v idx ∈
          IntermediateField.adjoin ℚ (Set.range (ineqParamVec fext.E fext.f)) := by
      intro idx
      let j : Fin v.size := ⟨idx.val / 2, by omega⟩
      have hj_ext : P.verts j ∈ P.set ∧
          ∀ p : Fin 2 → ℝ, P.verts j + p ∈ P.set → P.verts j - p ∈ P.set → p = 0 := by
        refine ⟨P.verts_mem j, fun p hp hm' => ?_⟩
        obtain ⟨c, δ, hval, heq⟩ := cyclicConvex_vert_exposed v hm hcv hs hdir j
        have hcv_j : c ⬝ᵥ P.verts j = δ := by
          have : P.verts j ∈ {x ∈ P.set | c ⬝ᵥ x = δ} := by rw [heq]; rfl
          exact this.2
        have h1 : c ⬝ᵥ (P.verts j + p) ≤ δ := hval _ hp
        have h2 : c ⬝ᵥ (P.verts j - p) ≤ δ := hval _ hm'
        rw [dotProduct_add, hcv_j] at h1
        rw [dotProduct_sub, hcv_j] at h2
        have hcp : c ⬝ᵥ p = 0 := by linarith
        have hmem_sing : P.verts j + p ∈ ({P.verts j} : Set _) := by
          rw [← heq]; exact ⟨hp, by rw [dotProduct_add, hcv_j, hcp, add_zero]⟩
        have heq_p : P.verts j + p = P.verts j := hmem_sing
        simpa using sub_eq_zero.mpr heq_p
      obtain ⟨hmem0, hmem1⟩ := extreme_point_cramer_mem_adjoin fext hj_ext
      dsimp only [polygonCoordTuple]
      by_cases hpar : idx.val % 2 = 0
      · simp only [hpar, ↓reduceIte]; exact hmem0
      · simp only [hpar, ↓reduceIte]; exact hmem1
    -- Apply `TranscendenceBasis` cardinality bound: `2 * n ≤ k * (d' + 1) ≤ k^2`.
    have htr := card_le_of_algIndep_subset_adjoin (polygonCoordTuple v)
      (ineqParamVec fext.E fext.f) hgen.2.2 hcoord_mem
    calc 2 * v.size ≤ k * (fext.dim + 1) := htr
      _ ≤ k * k := Nat.mul_le_mul_left k hk_ge
      _ = k ^ 2 := by ring
  have hxc_sq : 2 * v.size ≤ xc P ^ 2 := hmain (xc P) (xc_spec P)
  refine ⟨hmain, hxc_sq, ?_⟩
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact_mod_cast hxc_sq

/-! ## Section 4: Unconditional Existence of Generic Convex `n`-gons (`0`-`MeasureTheory`) -/

/-- Any planar vertex array `v` (`n ≥ 3`) with strictly negative triple orientation
`i < j < k → direction v[i] v[j] v[k] < 0` is `KS86Chan96.CyclicConvex` (with `s = -1`). -/
theorem cyclicConvex_of_neg_triples (v : Array (ℝ × ℝ)) (hm : 3 ≤ v.size)
    (htri : ∀ i j k : Fin v.size, i < j → j < k → direction v[i] v[j] v[k] < 0) :
    CyclicConvex v ∧ ∀ i j : Fin v.size, 0 ≤ (-1 : ℝ) * direction v[i] v[cyclicNext i] v[j] := by
  have hdir : ∀ i j : Fin v.size, 0 ≤ (-1 : ℝ) * direction v[i] v[cyclicNext i] v[j] := by
    intro i j
    by_cases hji : j = i
    · subst hji; simp [direction_apply]
    by_cases hjn : j = cyclicNext i
    · subst hjn; simp [direction_apply]
    by_cases hi : i.val + 1 < v.size
    · have hcn_val : (cyclicNext i).val = i.val + 1 := by
        simp [cyclicNext, Nat.mod_eq_of_lt hi]
      by_cases hlt : j.val < i.val
      · have h1 : j < i := hlt
        have h2 : i < cyclicNext i := by change i.val < (cyclicNext i).val; omega
        have hneg := htri j i (cyclicNext i) h1 h2
        rw [direction_cycle, direction_cycle] at hneg
        linarith
      · have hgt : (cyclicNext i).val < j.val := by
          have : j.val ≠ i.val := fun h => hji (Fin.ext h)
          have : j.val ≠ i.val + 1 := fun h => hjn (Fin.ext (by omega))
          omega
        have h1 : i < cyclicNext i := by change i.val < (cyclicNext i).val; omega
        have hneg := htri i (cyclicNext i) j h1 hgt
        linarith
    · have hi_eq : i.val = v.size - 1 := by omega
      have hcn_val : (cyclicNext i).val = 0 := by
        simp [cyclicNext, show i.val + 1 = v.size by omega]
      have h1 : cyclicNext i < j := by
        change (cyclicNext i).val < j.val
        have : j.val ≠ 0 := fun h => hjn (Fin.ext (by omega))
        omega
      have h2 : j < i := by
        change j.val < i.val
        have : j.val ≠ v.size - 1 := fun h => hji (Fin.ext (by omega))
        omega
      have hneg := htri (cyclicNext i) j i h1 h2
      rw [direction_cycle] at hneg
      linarith
  have hcv : ConvexIndependent ℝ (fun i : Fin v.size => v[i]) := by
    intro S i hi
    by_contra hni
    -- Separating chord line between `cyclicPrev i` and `cyclicNext i`.
    let ip : Fin v.size := cyclicPrev i
    let inx : Fin v.size := cyclicNext i
    let H : Set (ℝ × ℝ) := {p | direction v[ip] v[inx] p ≤ 0}
    have hconv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      change direction v[ip] v[inx] x ≤ 0 at hx
      change direction v[ip] v[inx] y ≤ 0 at hy
      change direction v[ip] v[inx] (a • x + b • y) ≤ 0
      have haff : direction v[ip] v[inx] (a • x + b • y) =
          a * direction v[ip] v[inx] x + b * direction v[ip] v[inx] y := by
        simp only [direction_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        linear_combination ((v[ip].1 * (v[inx].2 - v[ip].2) -
          (v[inx].1 - v[ip].1) * v[ip].2)) * hab
      rw [haff]
      nlinarith
    have hip_val : ip.val = if i.val = 0 then v.size - 1 else i.val - 1 := by
      simp only [ip, cyclicPrev]
      split_ifs with h0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · have heq : i.val + (v.size - 1) = (i.val - 1) + v.size := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hinx_val : inx.val = if i.val + 1 < v.size then i.val + 1 else 0 := by
      simp only [inx, cyclicNext]
      split_ifs with h1
      · exact Nat.mod_eq_of_lt h1
      · have : i.val + 1 = v.size := by omega
        rw [this, Nat.mod_self]
    have hsub : (fun j : Fin v.size => v[j]) '' S ⊆ H := by
      rintro _ ⟨j, hjS, rfl⟩
      have hji : j ≠ i := fun h => hni (h ▸ hjS)
      change direction v[ip] v[inx] v[j] ≤ 0
      by_cases hjp : j = ip
      · subst hjp; simp [direction_apply]
      by_cases hjn : j = inx
      · subst hjn; simp [direction_apply]
      have hnv_i : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hnv_p : j.val ≠ ip.val := fun h => hjp (Fin.ext h)
      have hnv_n : j.val ≠ inx.val := fun h => hjn (Fin.ext h)
      by_cases hi0 : i.val = 0
      · -- `ip = n - 1`, `inx = 1`, `1 < j < n - 1`.
        have h1 : inx < j := by
          change inx.val < j.val
          simp only [hinx_val, show 0 + 1 < v.size by omega, hi0, ↓reduceIte] at hnv_n ⊢; omega
        have h2 : j < ip := by
          change j.val < ip.val
          simp only [hip_val, hi0, ↓reduceIte] at hnv_p ⊢; omega
        have hneg := htri inx j ip h1 h2
        rw [direction_cycle] at hneg
        linarith
      · by_cases hil : i.val + 1 < v.size
        · -- `ip = i - 1`, `inx = i + 1`, `j < i - 1` or `j > i + 1`.
          by_cases hlt : j.val < ip.val
          · have h1 : j < ip := hlt
            have h2 : ip < inx := by
              change ip.val < inx.val
              simp only [hip_val, hinx_val, hi0, hil, ↓reduceIte]; omega
            have hneg := htri j ip inx h1 h2
            rw [direction_cycle, direction_cycle] at hneg; linarith
          · have h1 : ip < inx := by
              change ip.val < inx.val
              simp only [hip_val, hinx_val, hi0, hil, ↓reduceIte]; omega
            have h2 : inx < j := by
              change inx.val < j.val
              simp only [hip_val, hinx_val, hi0, hil, ↓reduceIte] at hlt hnv_p hnv_n ⊢
              omega
            exact (htri ip inx j h1 h2).le
        · -- `i = n - 1`, `ip = n - 2`, `inx = 0`, `0 < j < n - 2`.
          have h1 : inx < j := by
            change inx.val < j.val
            simp only [hinx_val, hil, ↓reduceIte] at hnv_n ⊢; omega
          have h2 : j < ip := by
            change j.val < ip.val
            simp only [hip_val, hi0, ↓reduceIte] at hnv_p ⊢; omega
          have hneg := htri inx j ip h1 h2
          rw [direction_cycle] at hneg; linarith
    have hvi_pos : 0 < direction v[ip] v[inx] v[i] := by
      by_cases hi0 : i.val = 0
      · have h1 : i < inx := by
          change i.val < inx.val
          simp only [hinx_val, hi0, show 0 + 1 < v.size by omega, ↓reduceIte]; omega
        have h2 : inx < ip := by
          change inx.val < ip.val
          simp only [hinx_val, hip_val, hi0, show 0 + 1 < v.size by omega, ↓reduceIte]; omega
        have hneg := htri i inx ip h1 h2
        rw [direction_cycle, direction_swap] at hneg; linarith
      · by_cases hil : i.val + 1 < v.size
        · have h1 : ip < i := by
            change ip.val < i.val; simp only [hip_val, hi0, ↓reduceIte]; omega
          have h2 : i < inx := by
            change i.val < inx.val; simp only [hinx_val, hil, ↓reduceIte]; omega
          have hneg := htri ip i inx h1 h2
          rw [direction_swap] at hneg; linarith
        · have h1 : inx < ip := by
            change inx.val < ip.val
            simp only [hinx_val, hip_val, hi0, hil, ↓reduceIte]; omega
          have h2 : ip < i := by
            change ip.val < i.val; simp only [hip_val, hi0, ↓reduceIte]; omega
          have hneg := htri inx ip i h1 h2
          rw [direction_swap_ab] at hneg; linarith
    have hvi_le : direction v[ip] v[inx] v[i] ≤ 0 := convexHull_min hsub hconv hi
    linarith
  exact ⟨⟨hcv, -1, Or.inr rfl, hdir⟩, hdir⟩

/-- Exact Vandermonde orientation identity on the parabola `y = x^2`. -/
theorem direction_parabola (x1 x2 x3 : ℝ) :
    direction (x1, x1 ^ 2) (x2, x2 ^ 2) (x3, x3 ^ 2) =
      -((x2 - x1) * (x3 - x1) * (x3 - x2)) := by
  simp only [direction_apply]; ring

/-- Every non-degenerate open interval `(a, b) ⊆ ℝ` contains a real number transcendental over
`Algebra.adjoin ℚ (Set.range prev)` for any finite tuple `prev : Fin m → ℝ`. -/
theorem exists_transcendental_in_Ioo {m : ℕ} (prev : Fin m → ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, Transcendental (Algebra.adjoin ℚ (Set.range prev)) x := by
  let R := Algebra.adjoin ℚ (Set.range prev)
  -- `R` is at most countable (`#R ≤ ℵ₀`) as a surjective image of `MvPolynomial (Fin m) ℚ`.
  have hR_le : #R ≤ ℵ₀ := by
    have hsurj : Function.Surjective
        (fun p : MvPolynomial (Fin m) ℚ =>
          (⟨MvPolynomial.aeval prev p, by
            dsimp only [R]; rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩⟩ : R)) := by
      rintro ⟨y, hy⟩
      dsimp only [R] at hy
      rw [Algebra.adjoin_range_eq_range_aeval] at hy
      rcases hy with ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    calc #R ≤ #(MvPolynomial (Fin m) ℚ) := Cardinal.mk_le_of_surjective hsurj
      _ ≤ max (max #ℚ #(Fin m)) ℵ₀ := MvPolynomial.cardinalMk_le_max
      _ ≤ ℵ₀ := max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl
  -- The algebraic elements over `R` in `ℝ` have cardinality `≤ max #R ℵ₀ = ℵ₀ < 𝔠 = #(Ioo a b)`.
  let AlgSet : Set ℝ := {x : ℝ | IsAlgebraic R x}
  have hAlg_le : #AlgSet ≤ ℵ₀ := by
    have hinj : Function.Injective (fun x : AlgSet =>
        let p := Classical.indefiniteDescription _ x.2
        (⟨p.1, ⟨x.1, by
          have hp0 : Polynomial.map (algebraMap R ℝ) p.1 ≠ 0 :=
            (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective R ℝ)).2 p.2.1
          rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, Polynomial.eval_map,
            ← Polynomial.aeval_def]
          exact p.2.2⟩⟩ : Σ p : Polynomial R, {y : ℝ // y ∈ p.aroots ℝ})) := by
      intro x y h
      simp only [Sigma.mk.inj_iff] at h
      have hval : x.1 = y.1 :=
        (Subtype.heq_iff_coe_eq
          (p := fun z : ℝ => z ∈ (Classical.indefiniteDescription _ x.2).1.aroots ℝ)
          (q := fun z : ℝ => z ∈ (Classical.indefiniteDescription _ y.2).1.aroots ℝ)
          (fun _ => by rw [h.1])).mp h.2
      exact Subtype.ext hval
    have hpoly_le : #(Polynomial R) ≤ ℵ₀ :=
      Polynomial.cardinalMk_le_max.trans (max_le hR_le le_rfl)
    calc #AlgSet ≤ #(Σ p : Polynomial R, {y : ℝ // y ∈ p.aroots ℝ}) :=
          Cardinal.mk_le_of_injective hinj
      _ = Cardinal.sum (fun p : Polynomial R => #{y : ℝ // y ∈ p.aroots ℝ}) := by
          rw [← Cardinal.mk_sigma]
      _ ≤ Cardinal.sum (fun _ : Polynomial R => ℵ₀) :=
          Cardinal.sum_le_sum _ _ fun p => (Multiset.finite_toSet _).lt_aleph0.le
      _ = #(Polynomial R) * ℵ₀ := by rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_aleph0]
      _ ≤ max (max #(Polynomial R) ℵ₀) ℵ₀ := Cardinal.mul_le_max _ _
      _ ≤ ℵ₀ := max_le (max_le hpoly_le le_rfl) le_rfl
  have hnot_sub : ¬ (Set.Ioo a b ⊆ AlgSet) := by
    intro hsub
    have hle : #(Set.Ioo a b) ≤ #AlgSet := Cardinal.mk_le_mk_of_subset hsub
    rw [Cardinal.mk_Ioo_real hab] at hle
    exact not_le.mpr Cardinal.aleph0_lt_continuum (hle.trans hAlg_le)
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨x, hxIoo, hxNotAlg⟩
  exact ⟨x, hxIoo, hxNotAlg⟩

/-- Inductively builds an algebraically independent tuple `x : Fin m → ℝ` inside prescribed open
intervals `(lo i, hi i)`. -/
theorem exists_algIndep_in_boxes (m : ℕ) (lo hi : Fin m → ℝ) (h : ∀ i, lo i < hi i) :
    ∃ x : Fin m → ℝ, (∀ i, x i ∈ Set.Ioo (lo i) (hi i)) ∧ AlgebraicIndependent ℚ x := by
  induction m with
  | zero =>
      refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
      have hemp : AlgebraicIndependent ℚ (Subtype.val : (∅ : Set ℝ) → ℝ) :=
        (algebraicIndependent_empty_iff ℚ ℝ).mpr (FaithfulSMul.algebraMap_injective ℚ ℝ)
      let e0 : (∅ : Set ℝ) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
      exact (algebraicIndependent_equiv' e0 (funext fun x => x.2.elim)).mp hemp
  | succ m ih =>
      obtain ⟨prev, hprev_box, hprev_indep⟩ :=
        ih (fun i => lo i.castSucc) (fun i => hi i.castSucc) (fun i => h i.castSucc)
      obtain ⟨xLast, hxLast_box, hxLast_tr⟩ :=
        exists_transcendental_in_Ioo prev (h (Fin.last m))
      let x : Fin (m + 1) → ℝ := Fin.snoc prev xLast
      refine ⟨x, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [x] using hxLast_box
        · intro j; simpa [x] using hprev_box j
      · let e : Option (Fin m) ≃ Fin (m + 1) :=
          { toFun := fun o => o.elim (Fin.last m) Fin.castSucc
            invFun := Fin.lastCases none some
            left_inv := fun o => by cases o <;> simp
            right_inv := fun i => by refine Fin.lastCases (by simp) (fun j => by simp) i }
        have hopt : AlgebraicIndependent ℚ (fun o : Option (Fin m) => o.elim xLast prev) :=
          (hprev_indep.option_iff_transcendental xLast).mpr hxLast_tr
        have hcomp : x ∘ e = fun o : Option (Fin m) => o.elim xLast prev := by
          funext o; cases o <;> simp [x, e]
        exact (algebraicIndependent_equiv' e hcomp).mp hopt

/-- **Existence of Generic Convex `n`-gons (`exists_generic_convex_ngon`, `0`-`MeasureTheory`):**
For every `n ≥ 3`, there exists a planar `n`-gon `v` (`v.size = n`) that is simultaneously
`CyclicConvex` and has `2n` `ℚ`-algebraically independent vertex coordinates, hence satisfies
`IsGenericPolygon v` and `xc(P) ≥ √(2n)`. -/
theorem exists_generic_convex_ngon (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : Array (ℝ × ℝ), v.size = n ∧ IsGenericPolygon v := by
  let eps : ℝ := 1 / (16 * (n : ℝ) ^ 2 + 1)
  have heps_pos : 0 < eps := by positivity
  -- Target coordinates around the parabola `((j + 1), (j + 1)^2)`.
  let center : Fin (2 * n) → ℝ := fun idx =>
    let j : ℝ := ((idx.val / 2 : ℕ) : ℝ) + 1
    if idx.val % 2 = 0 then j else j ^ 2
  obtain ⟨coords, hbox, hindep⟩ :=
    exists_algIndep_in_boxes (2 * n) (fun idx => center idx - eps) (fun idx => center idx + eps)
      (fun idx => by linarith)
  let v : Array (ℝ × ℝ) := Array.ofFn fun j : Fin n =>
    (coords ⟨2 * j.val, by omega⟩, coords ⟨2 * j.val + 1, by omega⟩)
  have hv_size : v.size = n := by simp [v]
  have hv_get : ∀ j : Fin v.size,
      v[j] = (coords ⟨2 * j.val, by have := lt_of_lt_of_eq j.isLt hv_size; omega⟩,
        coords ⟨2 * j.val + 1, by have := lt_of_lt_of_eq j.isLt hv_size; omega⟩) := by
    intro j
    have hj' : j.val < n := lt_of_lt_of_eq j.isLt hv_size
    change (Array.ofFn fun k : Fin n =>
      (coords ⟨2 * k.val, by omega⟩, coords ⟨2 * k.val + 1, by omega⟩))[j.val]'(by simpa using hj') = _
    rw [Array.getElem_ofFn]
  have hdev : ∀ j : Fin v.size,
      let x0 : ℝ := (j.val : ℝ) + 1
      |v[j].1 - x0| < eps ∧ |v[j].2 - x0 ^ 2| < eps := by
    intro j
    have hj' : j.val < n := lt_of_lt_of_eq j.isLt hv_size
    rw [hv_get j]
    constructor
    · have hb := hbox ⟨2 * j.val, by omega⟩
      have hc : center ⟨2 * j.val, by omega⟩ = (j.val : ℝ) + 1 := by
        simp [center, show (2 * j.val) % 2 = 0 by omega, show (2 * j.val) / 2 = j.val by omega]
      rw [hc] at hb
      exact abs_sub_lt_iff.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · have hb := hbox ⟨2 * j.val + 1, by omega⟩
      have hc : center ⟨2 * j.val + 1, by omega⟩ = ((j.val : ℝ) + 1) ^ 2 := by
        simp [center, show (2 * j.val + 1) / 2 = j.val by omega]
      rw [hc] at hb
      exact abs_sub_lt_iff.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
  -- Perturbation stability: every ordered triple `i < j < k` preserves `direction < 0`.
  have htri : ∀ i j k : Fin v.size, i < j → j < k → direction v[i] v[j] v[k] < 0 := by
    intro i j k hij hjk
    have hi_lt : i.val < n := lt_of_lt_of_eq i.isLt hv_size
    have hj_lt : j.val < n := lt_of_lt_of_eq j.isLt hv_size
    have hk_lt : k.val < n := lt_of_lt_of_eq k.isLt hv_size
    let a : ℝ := (i.val : ℝ) + 1
    let b : ℝ := (j.val : ℝ) + 1
    let c : ℝ := (k.val : ℝ) + 1
    let dx1 : ℝ := v[i].1 - a; let dy1 : ℝ := v[i].2 - a ^ 2
    let dx2 : ℝ := v[j].1 - b; let dy2 : ℝ := v[j].2 - b ^ 2
    let dx3 : ℝ := v[k].1 - c; let dy3 : ℝ := v[k].2 - c ^ 2
    have h1 := hdev i; have h2 := hdev j; have h3 := hdev k
    have hdx1 : |dx1| < eps := h1.1; have hdy1 : |dy1| < eps := h1.2
    have hdx2 : |dx2| < eps := h2.1; have hdy2 : |dy2| < eps := h2.2
    have hdx3 : |dx3| < eps := h3.1; have hdy3 : |dy3| < eps := h3.2
    have hbase : direction (a, a ^ 2) (b, b ^ 2) (c, c ^ 2) ≤ -2 := by
      rw [direction_parabola]
      have hba : (1 : ℝ) ≤ b - a := by
        have : i.val + 1 ≤ j.val := hij
        have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast this
        linarith
      have hcb : (1 : ℝ) ≤ c - b := by
        have : j.val + 1 ≤ k.val := hjk
        have : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast this
        linarith
      have hca : (2 : ℝ) ≤ c - a := by linarith
      have hprod : (1 : ℝ) ≤ (b - a) * (c - b) := by nlinarith
      nlinarith
    have heps_le1 : eps ≤ 1 / 145 := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [eps]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hca_bd : |c - a| ≤ (n : ℝ) := by
      have hge0 : 0 ≤ c - a := by
        have hik : (i.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast le_of_lt (hij.trans hjk)
        dsimp only [a, c]; linarith
      rw [abs_of_nonneg hge0]
      have hk : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_lt.le
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      dsimp only [a, c]; linarith
    have hba_bd : |b - a| ≤ (n : ℝ) := by
      have hge0 : 0 ≤ b - a := by
        have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast le_of_lt hij
        dsimp only [a, b]; linarith
      rw [abs_of_nonneg hge0]
      have hj : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_lt.le
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      dsimp only [a, b]; linarith
    have hsq_b : |b ^ 2 - a ^ 2| ≤ (n : ℝ) ^ 2 := by
      have hge0 : 0 ≤ b ^ 2 - a ^ 2 := by
        have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast le_of_lt hij
        dsimp only [a, b]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
      rw [abs_of_nonneg hge0]
      have hb_le : b ≤ (n : ℝ) := by
        dsimp only [b]; exact_mod_cast (show j.val + 1 ≤ n by omega)
      have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
      have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
      nlinarith
    have hsq_c : |c ^ 2 - a ^ 2| ≤ (n : ℝ) ^ 2 := by
      have hge0 : 0 ≤ c ^ 2 - a ^ 2 := by
        have hik : (i.val : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast le_of_lt (hij.trans hjk)
        dsimp only [a, c]; nlinarith [Nat.cast_nonneg (α := ℝ) i.val]
      rw [abs_of_nonneg hge0]
      have hc_le : c ≤ (n : ℝ) := by
        dsimp only [c]; exact_mod_cast (show k.val + 1 ≤ n by omega)
      have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
      have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
      nlinarith
    -- Expand `direction v[i] v[j] v[k] - direction (a, a^2) (b, b^2) (c, c^2)` in perturbation terms.
    have hexpand : direction v[i] v[j] v[k] - direction (a, a ^ 2) (b, b ^ 2) (c, c ^ 2) =
        (dx3 - dx1) * (b ^ 2 - a ^ 2) + (c - a) * (dy2 - dy1) + (dx3 - dx1) * (dy2 - dy1) -
        ((dx2 - dx1) * (c ^ 2 - a ^ 2) + (b - a) * (dy3 - dy1) + (dx2 - dx1) * (dy3 - dy1)) := by
      simp only [direction_apply, dx1, dy1, dx2, dy2, dx3, dy3]; ring
    have hdx31 : |dx3 - dx1| ≤ 2 * eps := by linarith [abs_sub dx3 dx1]
    have hdx21 : |dx2 - dx1| ≤ 2 * eps := by linarith [abs_sub dx2 dx1]
    have hdy21 : |dy2 - dy1| ≤ 2 * eps := by linarith [abs_sub dy2 dy1]
    have hdy31 : |dy3 - dy1| ≤ 2 * eps := by linarith [abs_sub dy3 dy1]
    have hdiff_le : |direction v[i] v[j] v[k] - direction (a, a ^ 2) (b, b ^ 2) (c, c ^ 2)| ≤
        4 * eps * (n : ℝ) ^ 2 + 4 * eps * (n : ℝ) + 8 * eps ^ 2 := by
      rw [hexpand]
      have htri1 := abs_sub
        ((dx3 - dx1) * (b ^ 2 - a ^ 2) + (c - a) * (dy2 - dy1) + (dx3 - dx1) * (dy2 - dy1))
        ((dx2 - dx1) * (c ^ 2 - a ^ 2) + (b - a) * (dy3 - dy1) + (dx2 - dx1) * (dy3 - dy1))
      have hA : |(dx3 - dx1) * (b ^ 2 - a ^ 2) + (c - a) * (dy2 - dy1) + (dx3 - dx1) * (dy2 - dy1)| ≤
          2 * eps * (n : ℝ) ^ 2 + 2 * eps * (n : ℝ) + 4 * eps ^ 2 := by
        have h_add1 := abs_add_le ((dx3 - dx1) * (b ^ 2 - a ^ 2) + (c - a) * (dy2 - dy1))
          ((dx3 - dx1) * (dy2 - dy1))
        have h_add2 := abs_add_le ((dx3 - dx1) * (b ^ 2 - a ^ 2)) ((c - a) * (dy2 - dy1))
        rw [abs_mul, abs_mul] at h_add2
        rw [abs_mul] at h_add1
        have t1 : |dx3 - dx1| * |b ^ 2 - a ^ 2| ≤ 2 * eps * (n : ℝ) ^ 2 :=
          mul_le_mul hdx31 hsq_b (abs_nonneg _) (by positivity)
        have t2 : |c - a| * |dy2 - dy1| ≤ (n : ℝ) * (2 * eps) :=
          mul_le_mul hca_bd hdy21 (abs_nonneg _) (by positivity)
        have t3 : |dx3 - dx1| * |dy2 - dy1| ≤ (2 * eps) * (2 * eps) :=
          mul_le_mul hdx31 hdy21 (abs_nonneg _) (by positivity)
        linarith
      have hB : |(dx2 - dx1) * (c ^ 2 - a ^ 2) + (b - a) * (dy3 - dy1) + (dx2 - dx1) * (dy3 - dy1)| ≤
          2 * eps * (n : ℝ) ^ 2 + 2 * eps * (n : ℝ) + 4 * eps ^ 2 := by
        have h_add1 := abs_add_le ((dx2 - dx1) * (c ^ 2 - a ^ 2) + (b - a) * (dy3 - dy1))
          ((dx2 - dx1) * (dy3 - dy1))
        have h_add2 := abs_add_le ((dx2 - dx1) * (c ^ 2 - a ^ 2)) ((b - a) * (dy3 - dy1))
        rw [abs_mul, abs_mul] at h_add2
        rw [abs_mul] at h_add1
        have t1 : |dx2 - dx1| * |c ^ 2 - a ^ 2| ≤ 2 * eps * (n : ℝ) ^ 2 :=
          mul_le_mul hdx21 hsq_c (abs_nonneg _) (by positivity)
        have t2 : |b - a| * |dy3 - dy1| ≤ (n : ℝ) * (2 * eps) :=
          mul_le_mul hba_bd hdy31 (abs_nonneg _) (by positivity)
        have t3 : |dx2 - dx1| * |dy3 - dy1| ≤ (2 * eps) * (2 * eps) :=
          mul_le_mul hdx21 hdy31 (abs_nonneg _) (by positivity)
        linarith
      linarith
    have hsmall : 4 * eps * (n : ℝ) ^ 2 + 4 * eps * (n : ℝ) + 8 * eps ^ 2 < 1 := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul : eps * (16 * (n : ℝ) ^ 2 + 1) = 1 := div_mul_cancel₀ 1 (by positivity)
      have h8 : 8 * eps ^ 2 ≤ eps := by
        have h8e : 8 * eps ≤ 1 := by linarith only [heps_le1]
        nlinarith only [h8e, heps_pos]
      have h4n : 4 * eps * (n : ℝ) ≤ 4 * eps * (n : ℝ) ^ 2 := by
        have hnle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn3]
        have hprod := mul_le_mul_of_nonneg_left hnle (show (0 : ℝ) ≤ 4 * eps by positivity)
        linarith only [hprod]
      have h8n2 : 8 * eps * (n : ℝ) ^ 2 + eps < eps * (16 * (n : ℝ) ^ 2 + 1) := by
        have hpos : 0 < 8 * eps * (n : ℝ) ^ 2 := by positivity
        linarith only [hpos]
      linarith only [hmul, h8, h4n, h8n2]
    have habs_le := (abs_le.mp hdiff_le).2
    linarith only [hbase, hsmall, habs_le]
  -- Transfer `AlgebraicIndependent ℚ coords` to `polygonCoordTuple v`.
  have hindep_v : AlgebraicIndependent ℚ (polygonCoordTuple v) := by
    let e : Fin (2 * n) ≃ Fin (2 * v.size) := finCongr (by rw [hv_size])
    have hcomp : polygonCoordTuple v ∘ e = coords := by
      funext idx
      simp only [Function.comp_apply, polygonCoordTuple, e, finCongr_apply, Fin.val_cast]
      rw [hv_get]
      by_cases hpar : idx.val % 2 = 0
      · simp only [hpar, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
      · simp only [hpar, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp only; omega)
    exact (algebraicIndependent_equiv' e hcomp).mp hindep
  exact ⟨v, hv_size, by omega, (cyclicConvex_of_neg_triples v (by omega) htri).1, hindep_v⟩

end PNP.FRT12GenericPolygonTranscendenceCore
