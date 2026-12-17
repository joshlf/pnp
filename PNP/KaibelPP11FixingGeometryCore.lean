/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FaenzaK08OrbitopeDigraphCore
import PNP.FaenzaK08ExtendedFormulationCore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Orbitopal Fixing Geometry: Cube Faces, Simultaneous vs. Sequential Fixing, and Theorem 2

This module formalizes Section 3 of Volker Kaibel, Matthias Peinhardt, and Marc E. Pfetsch,
*"Orbitopal Fixing"*, *Discrete Optimization* **8**(4):595–610 (2011)
(`doi:10.1016/j.disopt.2011.07.001`; IPCO XII, *LNCS* **4513**, pp. 86–100, 2007,
`doi:10.1007/978-3-540-72792-7_7`; `arXiv:math/0611531v5`), together with the relative sequential
fixing operator from Section 4.2, strictly over `ℚ`/`ℤ`/`ℕ` with zero real-analytic imports:

1. **0/1-Cubes, Cube Faces, and Simultaneous Fixing (`Section 3`):**
   - Defines `Cube α`, `binaryPoints α`, `cubeFace I₀ I₁`, `IsCubeFace`, `FixFace P F`, `fixZero`,
     and `fixOne`, proving exact characterization `fixFace_eq_cubeFace`, `mem_convexHull_binary_eq`,
     and monotonicity (`Remark 1`, `fixFace_mono`).
2. **Linear Optimization Reduction, Knapsack Fixing, and Sequential Fixing (`Section 3`, `Lemma 1`,
   `Section 4.2`):**
   - Proves `Lemma 1` (`lemma1_fix_via_linear_opt`) with explicit feasibility pre-check
     (`max c^T x < |I₁| ↔ P ∩ F ∩ {0,1}^d = ∅`) and `1 + 2 * (d - |I₀| - |I₁|)` query count.
   - Proves the linear-time non-negative knapsack fixing formula (`knapsack_nonneg_fix`).
   - Defines `RelSeqFix` (`Fix^S_F(Ax ≤ b)`) and `SeqFix` (`Fix_F(Ax ≤ b)`), proves order-independence
     / confluence (`relSeqFix_unique_of_closed_chain`) from `Remark 1`, and establishes the sandwich
     inclusions `FixFace P F ⊆ RelSeqFix S P_fam F ⊆ SeqFix P_fam F`.
3. **Separation of Simultaneous and Sequential Fixing (`Theorem 2`):**
   - Formalizes the exact `4`-dimensional `0/1`-polytope `thm2Polytope` over `ℚ^4` with all `8`
     `0/1`-vertices (`thm2Polytope_eq_convexHull_vertices`), full dimension `dim = 4`
     (`thm2Polytope_dim_eq_four`), all `8/8` facet-defining inequalities (`thm2Constraints_all_facets`),
     and strict fixing separation at `x₄ = 0`: simultaneous fixing yields `I₀⋆ = {3, 4}` while
     sequential fixing stalls at `Ĩ₀ = {4}` (`kaibelPP11_thm2_seq_lt_sim`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.FaenzaK08OrbitopeDigraphCore
open PNP.FaenzaK08ExtendedFormulationCore

namespace PNP.KaibelPP11FixingGeometryCore

/-! ## Section 1: 0/1-Cubes, Cube Faces, Affine Hulls, and Simultaneous Fixing -/

section CubeFacesAndFixFace

variable {α : Type*}

/-- **The 0/1-cube `C^α = [0, 1]^α` over `ℚ`.** -/
def Cube (α : Type*) : Set (α → ℚ) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- **The discrete 0/1-vertices `{0, 1}^α` embedded in `ℚ^α`.** -/
def binaryPoints (α : Type*) : Set (α → ℚ) :=
  {x | ∀ i, x i = 0 ∨ x i = 1}

/-- Every `0/1`-point lies in the cube `C^α`. -/
theorem binaryPoints_subset_Cube (α : Type*) : binaryPoints α ⊆ Cube α := by
  intro x hx i
  rcases hx i with h0 | h1 <;> constructor <;> linarith

/-- Every `0/1`-point lying in the convex hull of a subset `S ⊆ C^α` already belongs to `S`. -/
theorem mem_convexHull_binary_eq {S : Set (α → ℚ)} (hS : S ⊆ Cube α) {x : α → ℚ}
    (hx : x ∈ binaryPoints α) : x ∈ convexHull ℚ S ↔ x ∈ S := by
  constructor
  · intro hconv
    rw [convexHull_eq] at hconv
    rcases hconv with ⟨ι, t, w, z, hw, hwsum, hz, rfl⟩
    have hpos_ex : ∃ k ∈ t, 0 < w k := by
      by_contra hnone
      push Not at hnone
      have hsum0 : ∑ k ∈ t, w k = 0 :=
        Finset.sum_eq_zero fun k hk => le_antisymm (hnone k hk) (hw k hk)
      linarith
    rcases hpos_ex with ⟨k0, hk0, hwk0⟩
    have hzk0 : z k0 = t.centerMass w z := by
      ext i
      have hbound : ∀ m ∈ t, 0 ≤ z m i ∧ z m i ≤ 1 := fun m hm => hS (hz m hm) i
      have hcm : t.centerMass w z i = ∑ m ∈ t, w m * z m i := by
        simp only [Finset.centerMass, hwsum, inv_one, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, one_mul]
      rcases hx i with h0 | h1
      · have htot : ∑ m ∈ t, w m * z m i = 0 := by rw [← hcm, h0]
        have hnn : ∀ m ∈ t, 0 ≤ w m * z m i :=
          fun m hm => mul_nonneg (hw m hm) (hbound m hm).1
        have hk0z := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htot k0 hk0
        have hzi0 : z k0 i = 0 := (mul_eq_zero.mp hk0z).resolve_left (ne_of_gt hwk0)
        rw [hzi0, h0]
      · have htot : ∑ m ∈ t, w m * (1 - z m i) = 0 := by
          calc ∑ m ∈ t, w m * (1 - z m i)
              = (∑ m ∈ t, w m) - ∑ m ∈ t, w m * z m i := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun m _ => by ring
            _ = 1 - t.centerMass w z i := by rw [hwsum, hcm]
            _ = 0 := by rw [h1]; ring
        have hnn : ∀ m ∈ t, 0 ≤ w m * (1 - z m i) :=
          fun m hm => mul_nonneg (hw m hm) (by linarith [(hbound m hm).2])
        have hk0z := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htot k0 hk0
        have hzi1 : 1 - z k0 i = 0 := (mul_eq_zero.mp hk0z).resolve_left (ne_of_gt hwk0)
        linarith
    rw [← hzk0]
    exact hz k0 hk0
  · intro hxS
    exact subset_convexHull ℚ S hxS

/-- **Nonempty face of the cube `C^α` defined by `(I₀, I₁)`.** Variables in `I₀` are fixed to `0`
and variables in `I₁` are fixed to `1`. -/
def cubeFace (I₀ I₁ : Finset α) : Set (α → ℚ) :=
  {x ∈ Cube α | (∀ i ∈ I₀, x i = 0) ∧ (∀ i ∈ I₁, x i = 1)}

/-- Predicate characterizing faces of the 0/1-cube `C^α` (either `∅` or `cubeFace I₀ I₁` for
disjoint `I₀, I₁`). -/
def IsCubeFace (F : Set (α → ℚ)) : Prop :=
  F = ∅ ∨ ∃ I₀ I₁ : Finset α, Disjoint I₀ I₁ ∧ F = cubeFace I₀ I₁

/-- `∅` is a cube face. -/
theorem isCubeFace_empty : IsCubeFace (∅ : Set (α → ℚ)) :=
  Or.inl rfl

/-- `cubeFace I₀ I₁` is a cube face whenever `I₀` and `I₁` are disjoint. -/
theorem isCubeFace_cubeFace {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁) :
    IsCubeFace (cubeFace I₀ I₁) :=
  Or.inr ⟨I₀, I₁, hdisj, rfl⟩

/-- `Cube α = cubeFace ∅ ∅` is a cube face. -/
theorem isCubeFace_cube : IsCubeFace (Cube α) := by
  refine Or.inr ⟨∅, ∅, Finset.disjoint_empty_left ∅, ?_⟩
  ext x
  simp [cubeFace]

/-- Helper witness vector inside `cubeFace I₀ I₁` equal to `1` on `I₁`, `0` on `I₀`, and bit `b`
elsewhere. -/
private def faceWitness [DecidableEq α] (I₁ : Finset α) (k : α) (b : ℚ) : α → ℚ :=
  fun i => if i ∈ I₁ then 1 else if i = k then b else 0

private theorem faceWitness_mem [DecidableEq α] {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁)
    (k : α) (hk0 : k ∉ I₀) (_hk1 : k ∉ I₁) {b : ℚ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    faceWitness I₁ k b ∈ cubeFace I₀ I₁ := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold faceWitness
    split_ifs <;> constructor <;> linarith
  · unfold faceWitness
    have hnot1 : i ∉ I₁ := Finset.disjoint_left.mp hdisj hi
    have hne : i ≠ k := fun h => hk0 (h ▸ hi)
    simp [hnot1, hne]
  · unfold faceWitness
    simp [hi]

private theorem faceWitness_binary [DecidableEq α] (I₁ : Finset α) (k : α) {b : ℚ}
    (hb : b = 0 ∨ b = 1) : faceWitness I₁ k b ∈ binaryPoints α := by
  intro i
  unfold faceWitness
  split_ifs
  · right; rfl
  · exact hb
  · left; rfl

/-- When `I₀` and `I₁` are disjoint, `cubeFace I₀ I₁` contains a `0/1`-point. -/
theorem cubeFace_nonempty [DecidableEq α] {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁) :
    (cubeFace I₀ I₁ ∩ binaryPoints α).Nonempty := by
  let w : α → ℚ := fun i => if i ∈ I₁ then 1 else 0
  refine ⟨w, ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩, fun i => ?_⟩
  · dsimp only [w]; split_ifs <;> constructor <;> linarith
  · dsimp only [w]; simp [Finset.disjoint_left.mp hdisj hi]
  · dsimp only [w]; simp [hi]
  · dsimp only [w]; split_ifs <;> [right; left] <;> rfl

/-- Inclusion characterization between nonempty cube faces: `cubeFace I₀ I₁ ⊆ cubeFace I₀' I₁'`
iff `I₀' ⊆ I₀` and `I₁' ⊆ I₁` (when `Disjoint I₀ I₁`). -/
theorem cubeFace_subset_iff [DecidableEq α] {I₀ I₁ I₀' I₁' : Finset α} (hdisj : Disjoint I₀ I₁) :
    cubeFace I₀ I₁ ⊆ cubeFace I₀' I₁' ↔ I₀' ⊆ I₀ ∧ I₁' ⊆ I₁ := by
  constructor
  · intro hsub
    constructor
    · intro k hk0'
      by_contra hk0
      by_cases hk1 : k ∈ I₁
      · obtain ⟨w, hw, _⟩ := cubeFace_nonempty hdisj
        have hwk1 := hw.2.2 k hk1
        have hwk0 := (hsub hw).2.1 k hk0'
        linarith
      · have hmem := faceWitness_mem hdisj k hk0 hk1 (by norm_num : (0 : ℚ) ≤ 1) le_rfl
        have hw0 := (hsub hmem).2.1 k hk0'
        simp only [faceWitness, hk1, ↓reduceIte] at hw0
        norm_num at hw0
    · intro k hk1'
      by_contra hk1
      by_cases hk0 : k ∈ I₀
      · obtain ⟨w, hw, _⟩ := cubeFace_nonempty hdisj
        have hwk0 := hw.2.1 k hk0
        have hwk1 := (hsub hw).2.2 k hk1'
        linarith
      · have hmem := faceWitness_mem hdisj k hk0 hk1 le_rfl (by norm_num : (0 : ℚ) ≤ 1)
        have hw1 := (hsub hmem).2.2 k hk1'
        simp only [faceWitness, hk1, ↓reduceIte] at hw1
        norm_num at hw1
  · rintro ⟨h0, h1⟩ x hx
    exact ⟨hx.1, fun i hi => hx.2.1 i (h0 hi), fun i hi => hx.2.2 i (h1 hi)⟩

/-- Equality characterization between nonempty cube faces. -/
theorem cubeFace_eq_iff [DecidableEq α] {I₀ I₁ I₀' I₁' : Finset α}
    (hdisj : Disjoint I₀ I₁) (hdisj' : Disjoint I₀' I₁') :
    cubeFace I₀ I₁ = cubeFace I₀' I₁' ↔ I₀ = I₀' ∧ I₁ = I₁' := by
  constructor
  · intro heq
    have h1 := (cubeFace_subset_iff hdisj).mp (le_of_eq heq)
    have h2 := (cubeFace_subset_iff hdisj').mp (le_of_eq heq.symm)
    exact ⟨Finset.Subset.antisymm h2.1 h1.1, Finset.Subset.antisymm h2.2 h1.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The intersection of two cube faces is a cube face. -/
theorem isCubeFace_inter [DecidableEq α] {F G : Set (α → ℚ)}
    (hF : IsCubeFace F) (hG : IsCubeFace G) : IsCubeFace (F ∩ G) := by
  rcases hF with rfl | ⟨I₀, I₁, hdisj, rfl⟩
  · simp [isCubeFace_empty]
  rcases hG with rfl | ⟨J₀, J₁, hdisjJ, rfl⟩
  · simp [isCubeFace_empty]
  by_cases hdisjU : Disjoint (I₀ ∪ J₀) (I₁ ∪ J₁)
  · refine Or.inr ⟨I₀ ∪ J₀, I₁ ∪ J₁, hdisjU, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, cubeFace, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨⟨hxC, hx0, hx1⟩, ⟨_, hy0, hy1⟩⟩
      refine ⟨hxC, fun i hi => ?_, fun i hi => ?_⟩
      · rcases hi with hi | hi <;> [exact hx0 i hi; exact hy0 i hi]
      · rcases hi with hi | hi <;> [exact hx1 i hi; exact hy1 i hi]
    · rintro ⟨hxC, h0, h1⟩
      exact ⟨⟨hxC, fun i hi => h0 i (Or.inl hi), fun i hi => h1 i (Or.inl hi)⟩,
        ⟨hxC, fun i hi => h0 i (Or.inr hi), fun i hi => h1 i (Or.inr hi)⟩⟩
  · refine Or.inl ?_
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxF hxG
    rw [Finset.not_disjoint_iff] at hdisjU
    rcases hdisjU with ⟨i, hi0, hi1⟩
    have hx0 : x i = 0 := by
      rcases Finset.mem_union.mp hi0 with hi | hi
      · exact hxF.2.1 i hi
      · exact hxG.2.1 i hi
    have hx1 : x i = 1 := by
      rcases Finset.mem_union.mp hi1 with hi | hi
      · exact hxF.2.2 i hi
      · exact hxG.2.2 i hi
    linarith

/-- **Simultaneous fixing `Fix_F(P)` (Section 3, p. 6).** The smallest face of `C^α` containing
`P ∩ F ∩ {0,1}^α`, defined as the intersection of all cube faces containing `P ∩ F ∩ {0,1}^α`. -/
def FixFace (P F : Set (α → ℚ)) : Set (α → ℚ) :=
  ⋂ (G : Set (α → ℚ)) (_ : IsCubeFace G) (_ : P ∩ F ∩ binaryPoints α ⊆ G), G

/-- Variables fixed to `0` across all `0/1`-points in `P ∩ F`. -/
noncomputable def fixZero [Fintype α] (P F : Set (α → ℚ)) : Finset α :=
  by
    classical
    exact Finset.univ.filter fun i => ∀ x ∈ P ∩ F ∩ binaryPoints α, x i = 0

/-- Variables fixed to `1` across all `0/1`-points in `P ∩ F`. -/
noncomputable def fixOne [Fintype α] (P F : Set (α → ℚ)) : Finset α :=
  by
    classical
    exact Finset.univ.filter fun i => ∀ x ∈ P ∩ F ∩ binaryPoints α, x i = 1

/-- Membership in `fixZero P F`. -/
theorem mem_fixZero [Fintype α] {P F : Set (α → ℚ)} {i : α} :
    i ∈ fixZero P F ↔ ∀ x ∈ P ∩ F ∩ binaryPoints α, x i = 0 := by
  classical
  simp [fixZero]

/-- Membership in `fixOne P F`. -/
theorem mem_fixOne [Fintype α] {P F : Set (α → ℚ)} {i : α} :
    i ∈ fixOne P F ↔ ∀ x ∈ P ∩ F ∩ binaryPoints α, x i = 1 := by
  classical
  simp [fixOne]

/-- `FixFace P F = ∅` if and only if `P ∩ F ∩ {0,1}^α = ∅`. -/
theorem fixFace_empty_iff {P F : Set (α → ℚ)} :
    FixFace P F = ∅ ↔ P ∩ F ∩ binaryPoints α = ∅ := by
  constructor
  · intro hEmpty
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxFix : x ∈ FixFace P F := by
      simp only [FixFace, Set.mem_iInter]
      intro G _ hsub
      exact hsub hx
    rw [hEmpty] at hxFix
    exact hxFix
  · intro hEmpty
    ext x
    simp only [FixFace, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨∅, isCubeFace_empty, by rw [hEmpty], ?_⟩
    simp

/-- When `P ∩ F ∩ {0,1}^α` is nonempty, `fixZero P F` and `fixOne P F` are disjoint. -/
theorem fixZero_disjoint_fixOne [Fintype α] {P F : Set (α → ℚ)}
    (hne : (P ∩ F ∩ binaryPoints α).Nonempty) :
    Disjoint (fixZero P F) (fixOne P F) := by
  rw [Finset.disjoint_left]
  intro i hi0 hi1
  rcases hne with ⟨x, hx⟩
  have h0 := mem_fixZero.mp hi0 x hx
  have h1 := mem_fixOne.mp hi1 x hx
  linarith

/-- When `P ∩ F ∩ {0,1}^α` is nonempty, `FixFace P F` equals `cubeFace (fixZero P F) (fixOne P F)`. -/
theorem fixFace_eq_cubeFace [Fintype α] {P F : Set (α → ℚ)}
    (hne : (P ∩ F ∩ binaryPoints α).Nonempty) :
    FixFace P F = cubeFace (fixZero P F) (fixOne P F) := by
  have hsub_fix : P ∩ F ∩ binaryPoints α ⊆ cubeFace (fixZero P F) (fixOne P F) := by
    intro x hx
    exact ⟨binaryPoints_subset_Cube α hx.2,
      fun i hi => mem_fixZero.mp hi x hx,
      fun i hi => mem_fixOne.mp hi x hx⟩
  apply Set.Subset.antisymm
  · intro x hx
    simp only [FixFace, Set.mem_iInter] at hx
    exact hx (cubeFace (fixZero P F) (fixOne P F))
      (isCubeFace_cubeFace (fixZero_disjoint_fixOne hne)) hsub_fix
  · intro x hx
    simp only [FixFace, Set.mem_iInter]
    intro G hG hsubG
    rcases hG with rfl | ⟨J₀, J₁, _, rfl⟩
    · rcases hne with ⟨w, hw⟩
      exact False.elim (hsubG hw)
    · have h0 : J₀ ⊆ fixZero P F := fun i hi =>
        mem_fixZero.mpr fun w hw => (hsubG hw).2.1 i hi
      have h1 : J₁ ⊆ fixOne P F := fun i hi =>
        mem_fixOne.mpr fun w hw => (hsubG hw).2.2 i hi
      exact ⟨hx.1, fun i hi => hx.2.1 i (h0 hi), fun i hi => hx.2.2 i (h1 hi)⟩

/-- `FixFace P F` is always a cube face. -/
theorem fixFace_isCubeFace [Fintype α] (P F : Set (α → ℚ)) : IsCubeFace (FixFace P F) := by
  by_cases hne : (P ∩ F ∩ binaryPoints α).Nonempty
  · rw [fixFace_eq_cubeFace hne]
    exact isCubeFace_cubeFace (fixZero_disjoint_fixOne hne)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [fixFace_empty_iff.mpr hne]
    exact isCubeFace_empty

/-- `P ∩ F ∩ {0,1}^α ⊆ FixFace P F`. -/
theorem subset_fixFace (P F : Set (α → ℚ)) : P ∩ F ∩ binaryPoints α ⊆ FixFace P F := by
  intro x hx
  simp only [FixFace, Set.mem_iInter]
  intro G _ hsub
  exact hsub hx

/-- Whenever `F` is a cube face, `FixFace P F ⊆ F`. -/
theorem fixFace_subset (P : Set (α → ℚ)) {F : Set (α → ℚ)} (hF : IsCubeFace F) :
    FixFace P F ⊆ F := by
  intro x hx
  simp only [FixFace, Set.mem_iInter] at hx
  exact hx F hF (fun y hy => hy.1.2)

/-- `FixFace P F` preserves `I₀ ⊆ fixZero` and `I₁ ⊆ fixOne` whenever `F = cubeFace I₀ I₁`. -/
theorem subset_fixZero_of_cubeFace [Fintype α] (P : Set (α → ℚ)) (I₀ I₁ : Finset α) :
    I₀ ⊆ fixZero P (cubeFace I₀ I₁) ∧ I₁ ⊆ fixOne P (cubeFace I₀ I₁) :=
  ⟨fun i hi => mem_fixZero.mpr fun _ hx => hx.1.2.2.1 i hi,
   fun i hi => mem_fixOne.mpr fun _ hx => hx.1.2.2.2 i hi⟩

/-- **Remark 1 (Kaibel–Peinhardt–Pfetsch 2011, p. 6):** If `P ⊆ P'` and `F ⊆ F'`, then
`FixFace P F ⊆ FixFace P' F'`. -/
theorem fixFace_mono {P P' F F' : Set (α → ℚ)} (hP : P ⊆ P') (hF : F ⊆ F') :
    FixFace P F ⊆ FixFace P' F' := by
  intro x hx
  simp only [FixFace, Set.mem_iInter] at hx ⊢
  intro G hG hsub
  exact hx G hG fun y hy => hsub ⟨⟨hP hy.1.1, hF hy.1.2⟩, hy.2⟩

/-- **Direction subspace `dirSubspace P`:** span of all differences `x - y` for `x, y ∈ P`. -/
def dirSubspace (P : Set (α → ℚ)) : Submodule ℚ (α → ℚ) :=
  Submodule.span ℚ {d | ∃ x ∈ P, ∃ y ∈ P, d = x - y}

/-- **Affine hull `affHull P`:** translates of `dirSubspace P` anchored at points of `P`. -/
def affHull (P : Set (α → ℚ)) : Set (α → ℚ) :=
  {z | ∃ x₀ ∈ P, z - x₀ ∈ dirSubspace P}

/-- **Affine dimension `polyDim P`:** `ℚ`-dimension of the direction subspace `dirSubspace P`. -/
noncomputable def polyDim [Fintype α] (P : Set (α → ℚ)) : ℕ :=
  Module.finrank ℚ (dirSubspace P)

/-- Every point of `P` belongs to `affHull P`. -/
theorem subset_affHull {P : Set (α → ℚ)} : P ⊆ affHull P := by
  intro x hx
  refine ⟨x, hx, ?_⟩
  rw [sub_self]
  exact Submodule.zero_mem _

/-- If `x, y ∈ P`, then `x - y ∈ dirSubspace P`. -/
theorem sub_mem_dirSubspace {P : Set (α → ℚ)} {x y : α → ℚ} (hx : x ∈ P) (hy : y ∈ P) :
    x - y ∈ dirSubspace P :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- Changing basepoint in `affHull`: if `z ∈ affHull P` and `x₁ ∈ P`, then `z - x₁ ∈ dirSubspace P`. -/
theorem sub_mem_dirSubspace_of_mem_affHull {P : Set (α → ℚ)} {z x₁ : α → ℚ}
    (hz : z ∈ affHull P) (hx₁ : x₁ ∈ P) : z - x₁ ∈ dirSubspace P := by
  rcases hz with ⟨x₀, hx₀, hzx⟩
  have heq : z - x₁ = (z - x₀) + (x₀ - x₁) := by abel
  rw [heq]
  exact Submodule.add_mem _ hzx (sub_mem_dirSubspace hx₀ hx₁)

/-- `affHull P` is convex over `ℚ`. -/
theorem affHull_convex (P : Set (α → ℚ)) : Convex ℚ (affHull P) := by
  intro u hu v hv a b _ _ hab
  rcases hu with ⟨x₀, hx₀, hux⟩
  have hvx : v - x₀ ∈ dirSubspace P := sub_mem_dirSubspace_of_mem_affHull hv hx₀
  refine ⟨x₀, hx₀, ?_⟩
  have heq : (a • u + b • v) - x₀ = a • (u - x₀) + b • (v - x₀) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * u i + b * v i - x₀ i
        = a * u i + b * v i - (a + b) * x₀ i := by rw [hab, one_mul]
      _ = a * (u i - x₀ i) + b * (v i - x₀ i) := by ring
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a hux) (Submodule.smul_mem _ b hvx)

/-- `convexHull ℚ S ⊆ affHull S`. -/
theorem convexHull_subset_affHull (S : Set (α → ℚ)) : convexHull ℚ S ⊆ affHull S :=
  convexHull_min subset_affHull (affHull_convex S)

/-- `affHull (convexHull ℚ S) = affHull S`. -/
theorem affHull_convexHull_eq (S : Set (α → ℚ)) : affHull (convexHull ℚ S) = affHull S := by
  apply Set.Subset.antisymm
  · rintro z ⟨x₀, hx₀, hzx⟩
    have hx₀_aff := convexHull_subset_affHull S hx₀
    rcases hx₀_aff with ⟨x₁, hx₁, hx₀₁⟩
    have hdir_sub : dirSubspace (convexHull ℚ S) ≤ dirSubspace S := by
      refine Submodule.span_le.mpr ?_
      rintro d ⟨u, hu, v, hv, rfl⟩
      have hu_aff := convexHull_subset_affHull S hu
      have hv_aff := convexHull_subset_affHull S hv
      have hu_d := sub_mem_dirSubspace_of_mem_affHull hu_aff hx₁
      have hv_d := sub_mem_dirSubspace_of_mem_affHull hv_aff hx₁
      have heq : u - v = (u - x₁) - (v - x₁) := by abel
      rw [heq]
      exact Submodule.sub_mem _ hu_d hv_d
    refine ⟨x₁, hx₁, ?_⟩
    have heq : z - x₁ = (z - x₀) + (x₀ - x₁) := by abel
    rw [heq]
    exact Submodule.add_mem _ (hdir_sub hzx) hx₀₁
  · rintro z ⟨x₀, hx₀, hzx⟩
    refine ⟨x₀, subset_convexHull ℚ S hx₀, ?_⟩
    exact Submodule.span_mono (by
      rintro d ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, subset_convexHull ℚ S hu, v, subset_convexHull ℚ S hv, rfl⟩) hzx

/-- Whenever `S ⊆ P ⊆ affHull S`, `dirSubspace P = dirSubspace S` and `polyDim P = polyDim S`. -/
theorem dirSubspace_eq_of_subset_affHull {S P : Set (α → ℚ)}
    (hSP : S ⊆ P) (hPS : P ⊆ affHull S) : dirSubspace P = dirSubspace S := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro d ⟨u, hu, v, hv, rfl⟩
    have hu' := hPS hu
    have hv' := hPS hv
    rcases hu' with ⟨x₀, hx₀, hux⟩
    have hvx := sub_mem_dirSubspace_of_mem_affHull hv' hx₀
    have heq : u - v = (u - x₀) - (v - x₀) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hux hvx
  · refine Submodule.span_mono ?_
    rintro d ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, hSP hu, v, hSP hv, rfl⟩

/-- `polyDim (convexHull ℚ S) = polyDim S`. -/
theorem polyDim_convexHull_eq [Fintype α] (S : Set (α → ℚ)) :
    polyDim (convexHull ℚ S) = polyDim S := by
  unfold polyDim
  rw [dirSubspace_eq_of_subset_affHull (subset_convexHull ℚ S) (convexHull_subset_affHull S)]

end CubeFacesAndFixFace

/-! ## Section 2: Lemma 1, Knapsack Fixing, and Sequential Fixing (`SeqFix`, `RelSeqFix`) -/

section Lemma1AndSequentialFixing

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Linear constraint `coeff ⬝ᵥ x ≤ rhs` over `α → ℚ`. -/
structure LinConstraint (α : Type*) where
  coeff : α → ℚ
  rhs : ℚ

/-- Rational dot product over an arbitrary `[Fintype α]` domain. -/
def dotQ (a x : α → ℚ) : ℚ :=
  ∑ i : α, a i * x i

/-- Convert `Fin d` `dotQ` to `Matrix.dotProduct`. -/
theorem dotQ_fin_eq {d : ℕ} (a x : Fin d → ℚ) : dotQ a x = a ⬝ᵥ x :=
  rfl

/-- Convert `FaenzaK08ExtendedFormulationCore.LinIneq d` to `LinConstraint (Fin d)`. -/
def LinConstraint.ofLinIneq {d : ℕ} (ineq : LinIneq d) : LinConstraint (Fin d) :=
  ⟨ineq.coeff, ineq.rhs⟩

/-- Polytope cut out inside `Cube α` by an indexed constraint family `C : ι → LinConstraint α`. -/
def constraintPolytope {ι : Type*} (C : ι → LinConstraint α) : Set (α → ℚ) :=
  {x ∈ Cube α | ∀ r : ι, dotQ (C r).coeff x ≤ (C r).rhs}

/-- Single-inequality knapsack relaxation `{x ∈ Cube α | dotQ ineq.coeff x ≤ ineq.rhs}`. -/
def singleConstraintPolytope (ineq : LinConstraint α) : Set (α → ℚ) :=
  {x ∈ Cube α | dotQ ineq.coeff x ≤ ineq.rhs}

/-- Objective vector `c` of `Lemma 1` (Kaibel–Peinhardt–Pfetsch 2011, p. 6):
`1` on `I₁`, `-1` on `I₀`, and `0` outside `I₀ ∪ I₁`. -/
def fixObjective (I₀ I₁ : Finset α) : α → ℚ :=
  fun i => if i ∈ I₁ then 1 else if i ∈ I₀ then -1 else 0

/-- For every `0/1`-point `x` and disjoint `I₀, I₁`, `c ⬝ᵥ x ≤ |I₁|`, with equality if and only
if `x ∈ cubeFace I₀ I₁`. -/
theorem fixObjective_le_card {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁) {x : α → ℚ}
    (hx : x ∈ binaryPoints α) :
    dotQ (fixObjective I₀ I₁) x ≤ (I₁.card : ℚ) ∧
      (dotQ (fixObjective I₀ I₁) x = (I₁.card : ℚ) ↔ x ∈ cubeFace I₀ I₁) := by
  have hterm : ∀ i : α, fixObjective I₀ I₁ i * x i ≤ if i ∈ I₁ then 1 else 0 := by
    intro i
    unfold fixObjective
    rcases hx i with h0 | h1
    · rw [h0, mul_zero]; split_ifs <;> norm_num
    · rw [h1, mul_one]; split_ifs <;> norm_num
  have hsum_one : (∑ i : α, if i ∈ I₁ then (1 : ℚ) else 0) = (I₁.card : ℚ) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hle : dotQ (fixObjective I₀ I₁) x ≤ (I₁.card : ℚ) := by
    unfold dotQ
    rw [← hsum_one]
    exact Finset.sum_le_sum fun i _ => hterm i
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have hdiff0 : ∑ i : α, ((if i ∈ I₁ then (1 : ℚ) else 0) - fixObjective I₀ I₁ i * x i) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_one]
      change (I₁.card : ℚ) - dotQ (fixObjective I₀ I₁) x = 0
      linarith
    have hnn : ∀ i ∈ (Finset.univ : Finset α),
        0 ≤ (if i ∈ I₁ then (1 : ℚ) else 0) - fixObjective I₀ I₁ i * x i :=
      fun i _ => sub_nonneg.mpr (hterm i)
    have heach := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0
    refine ⟨binaryPoints_subset_Cube α hx, fun i hi0 => ?_, fun i hi1 => ?_⟩
    · have hi := heach i (Finset.mem_univ i)
      have hnot1 : i ∉ I₁ := Finset.disjoint_left.mp hdisj hi0
      simp only [fixObjective, hnot1, ↓reduceIte, hi0] at hi
      rcases hx i with h0 | h1
      · exact h0
      · rw [h1] at hi; norm_num at hi
    · have hi := heach i (Finset.mem_univ i)
      simp only [fixObjective, hi1, ↓reduceIte, one_mul] at hi
      linarith
  · intro hxF
    unfold dotQ
    rw [← hsum_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold fixObjective
    by_cases hi1 : i ∈ I₁
    · simp [hi1, hxF.2.2 i hi1]
    · by_cases hi0 : i ∈ I₀
      · simp [hi1, hi0, hxF.2.1 i hi0]
      · simp [hi1, hi0]

/-- Coordinate perturbation `(fixObjective I₀ I₁) + δ • e_{i⋆}` for `Lemma 1`. -/
def perturbObjective (I₀ I₁ : Finset α) (iStar : α) (s : ℚ) : α → ℚ :=
  fun i => fixObjective I₀ I₁ i + if i = iStar then s else 0

/-- Feasibility pre-check for `Lemma 1`: when `P ∩ {0,1}^α` is nonempty, every `x ∈ P ∩ {0,1}^α`
satisfies `c ⬝ᵥ x < |I₁|` if and only if `P ∩ F ∩ {0,1}^α = ∅`. -/
theorem lemma1_feasible_iff {P : Set (α → ℚ)} {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁) :
    (∀ x ∈ P ∩ binaryPoints α, dotQ (fixObjective I₀ I₁) x < (I₁.card : ℚ)) ↔
      P ∩ cubeFace I₀ I₁ ∩ binaryPoints α = ∅ := by
  constructor
  · intro hlt
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h1 := hlt x ⟨hx.1.1, hx.2⟩
    have h2 := (fixObjective_le_card hdisj hx.2).2.mpr hx.1.2
    linarith
  · intro hemp x hx
    have hle := (fixObjective_le_card hdisj hx.2).1
    refine lt_of_le_of_ne hle fun heq => ?_
    have hxF := (fixObjective_le_card hdisj hx.2).2.mp heq
    have hxmem : x ∈ P ∩ cubeFace I₀ I₁ ∩ binaryPoints α := ⟨⟨hx.1, hxF⟩, hx.2⟩
    rw [hemp] at hxmem
    exact hxmem

/-- Zero-fixing criterion for `Lemma 1`: when `P ∩ F ∩ {0,1}^α` is nonempty and `i⋆ ∉ I₀ ∪ I₁`,
every `x ∈ P ∩ {0,1}^α` has `(c + e_{i⋆}) ⬝ᵥ x < |I₁| + 1` iff `i⋆ ∈ fixZero P F`. -/
theorem lemma1_fixZero_iff {P : Set (α → ℚ)} {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁)
    (_hne : (P ∩ cubeFace I₀ I₁ ∩ binaryPoints α).Nonempty) {iStar : α}
    (_h0 : iStar ∉ I₀) (_h1 : iStar ∉ I₁) :
    (∀ x ∈ P ∩ binaryPoints α,
        dotQ (perturbObjective I₀ I₁ iStar 1) x < (I₁.card : ℚ) + 1) ↔
      iStar ∈ fixZero P (cubeFace I₀ I₁) := by
  have hdot : ∀ x : α → ℚ,
      dotQ (perturbObjective I₀ I₁ iStar 1) x = dotQ (fixObjective I₀ I₁) x + x iStar := by
    intro x
    unfold dotQ perturbObjective
    calc ∑ i : α, (fixObjective I₀ I₁ i + if i = iStar then 1 else 0) * x i
        = (∑ i : α, fixObjective I₀ I₁ i * x i) +
            ∑ i : α, (if i = iStar then (1 : ℚ) else 0) * x i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = dotQ (fixObjective I₀ I₁) x + x iStar := by
          unfold dotQ
          congr 1
          rw [Finset.sum_eq_single iStar]
          · simp
          · intro i _ hne'; simp [hne']
          · intro hm; exact False.elim (hm (Finset.mem_univ iStar))
  rw [mem_fixZero]
  constructor
  · intro hlt x hx
    have hlt_x := hlt x ⟨hx.1.1, hx.2⟩
    rw [hdot, (fixObjective_le_card hdisj hx.2).2.mpr hx.1.2] at hlt_x
    rcases hx.2 iStar with hz | ho
    · exact hz
    · linarith
  · intro hfix x hx
    rw [hdot]
    have hle := (fixObjective_le_card hdisj hx.2).1
    rcases lt_or_eq_of_le hle with hlt_c | heq_c
    · have hxi : x iStar ≤ 1 := (binaryPoints_subset_Cube α hx.2 iStar).2
      have hcint : ∃ k : ℤ, dotQ (fixObjective I₀ I₁) x = (k : ℚ) := by
        have hterm : ∀ i : α, ∃ z : ℤ, fixObjective I₀ I₁ i * x i = (z : ℚ) := by
          intro i
          unfold fixObjective
          rcases hx.2 i with hz | ho
          · refine ⟨0, ?_⟩; simp [hz]
          · split_ifs
            · exact ⟨1, by simp [ho]⟩
            · exact ⟨-1, by simp [ho]⟩
            · exact ⟨0, by simp [ho]⟩
        choose z hz using hterm
        refine ⟨∑ i : α, z i, ?_⟩
        unfold dotQ
        push_cast
        exact Finset.sum_congr rfl fun i _ => hz i
      rcases hcint with ⟨k, hk⟩
      rw [hk] at hlt_c ⊢
      have hkle : k ≤ (I₁.card : ℤ) - 1 := by
        have hklt : k < (I₁.card : ℤ) := by exact_mod_cast hlt_c
        omega
      have hk_q : (k : ℚ) ≤ (I₁.card : ℚ) - 1 := by exact_mod_cast hkle
      linarith
    · have hxF := (fixObjective_le_card hdisj hx.2).2.mp heq_c
      have hxi0 := hfix x ⟨⟨hx.1, hxF⟩, hx.2⟩
      linarith

/-- One-fixing criterion for `Lemma 1`: when `P ∩ F ∩ {0,1}^α` is nonempty and `i⋆ ∉ I₀ ∪ I₁`,
every `x ∈ P ∩ {0,1}^α` has `(c - e_{i⋆}) ⬝ᵥ x < |I₁|` iff `i⋆ ∈ fixOne P F`. -/
theorem lemma1_fixOne_iff {P : Set (α → ℚ)} {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁)
    (_hne : (P ∩ cubeFace I₀ I₁ ∩ binaryPoints α).Nonempty) {iStar : α}
    (_h0 : iStar ∉ I₀) (_h1 : iStar ∉ I₁) :
    (∀ x ∈ P ∩ binaryPoints α,
        dotQ (perturbObjective I₀ I₁ iStar (-1)) x < (I₁.card : ℚ)) ↔
      iStar ∈ fixOne P (cubeFace I₀ I₁) := by
  have hdot : ∀ x : α → ℚ,
      dotQ (perturbObjective I₀ I₁ iStar (-1)) x = dotQ (fixObjective I₀ I₁) x - x iStar := by
    intro x
    unfold dotQ perturbObjective
    calc ∑ i : α, (fixObjective I₀ I₁ i + if i = iStar then (-1 : ℚ) else 0) * x i
        = (∑ i : α, fixObjective I₀ I₁ i * x i) +
            ∑ i : α, (if i = iStar then (-1 : ℚ) else 0) * x i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = dotQ (fixObjective I₀ I₁) x - x iStar := by
          unfold dotQ
          rw [sub_eq_add_neg]
          congr 1
          rw [Finset.sum_eq_single iStar]
          · simp
          · intro i _ hne'; simp [hne']
          · intro hm; exact False.elim (hm (Finset.mem_univ iStar))
  rw [mem_fixOne]
  constructor
  · intro hlt x hx
    have hlt_x := hlt x ⟨hx.1.1, hx.2⟩
    rw [hdot, (fixObjective_le_card hdisj hx.2).2.mpr hx.1.2] at hlt_x
    rcases hx.2 iStar with hz | ho
    · linarith
    · exact ho
  · intro hfix x hx
    rw [hdot]
    have hle := (fixObjective_le_card hdisj hx.2).1
    rcases lt_or_eq_of_le hle with hlt_c | heq_c
    · have hxi : 0 ≤ x iStar := (binaryPoints_subset_Cube α hx.2 iStar).1
      linarith
    · have hxF := (fixObjective_le_card hdisj hx.2).2.mp heq_c
      have hxi1 := hfix x ⟨⟨hx.1, hxF⟩, hx.2⟩
      linarith

/-- Linear optimization oracle specification over `P ∩ {0,1}^α`: returns `none` iff
`P ∩ {0,1}^α = ∅`, otherwise returns a maximizing `x⋆ ∈ P ∩ {0,1}^α`. -/
def IsLinearOptOracle (P : Set (α → ℚ)) (opt : (α → ℚ) → Option (α → ℚ)) : Prop :=
  ∀ c : α → ℚ, match opt c with
    | none => P ∩ binaryPoints α = ∅
    | some x => x ∈ P ∩ binaryPoints α ∧ ∀ y ∈ P ∩ binaryPoints α, dotQ c y ≤ dotQ c x

/-- Computable check whether an optimization oracle result strictly beats `bound`. -/
def optLt (opt : (α → ℚ) → Option (α → ℚ)) (c : α → ℚ) (bound : ℚ) : Bool :=
  match opt c with
  | none => false
  | some xm => decide (dotQ c xm < bound)

/-- Computable algorithm of `Lemma 1` computing `(I₀⋆, I₁⋆)` (or `none` if infeasible) from a
linear optimization oracle `opt` over `P ∩ {0,1}^α`, using `1 + 2 * |(α \ (I₀ ∪ I₁))|` calls. -/
def fixViaLinearOpt (opt : (α → ℚ) → Option (α → ℚ)) (I₀ I₁ : Finset α) :
    Option (Finset α × Finset α) :=
  match opt (fixObjective I₀ I₁) with
  | none => none
  | some x0 =>
    if dotQ (fixObjective I₀ I₁) x0 < (I₁.card : ℚ) then none
    else
      let free := Finset.univ.filter fun i => i ∉ I₀ ∧ i ∉ I₁
      let extra0 := free.filter fun i => optLt opt (perturbObjective I₀ I₁ i 1) ((I₁.card : ℚ) + 1) = true
      let extra1 := free.filter fun i => optLt opt (perturbObjective I₀ I₁ i (-1)) (I₁.card : ℚ) = true
      some (I₀ ∪ extra0, I₁ ∪ extra1)

/-- Query complexity of `fixViaLinearOpt` is at most `1 + 2 * (Fintype.card α - I₀.card - I₁.card)`. -/
def fixViaLinearOptQueries (I₀ I₁ : Finset α) : ℕ :=
  1 + 2 * (Finset.univ.filter fun i => i ∉ I₀ ∧ i ∉ I₁).card

/-- Bound on `fixViaLinearOptQueries` for disjoint `I₀, I₁`. -/
theorem fixViaLinearOptQueries_le {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁) :
    fixViaLinearOptQueries I₀ I₁ ≤ 1 + 2 * (Fintype.card α - I₀.card - I₁.card) := by
  unfold fixViaLinearOptQueries
  have hcard : (Finset.univ.filter fun i : α => i ∉ I₀ ∧ i ∉ I₁).card =
      Fintype.card α - I₀.card - I₁.card := by
    have hsplit : (Finset.univ.filter fun i : α => i ∉ I₀ ∧ i ∉ I₁) =
        Finset.univ \ (I₀ ∪ I₁) := by
      ext i; simp [not_or]
    rw [hsplit, Finset.card_sdiff]
    have hsub : I₀ ∪ I₁ ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hdisj, Finset.card_univ]
    omega
  rw [hcard]

/-- **Lemma 1 (Kaibel–Peinhardt–Pfetsch 2011, p. 6):** Given any linear optimization oracle over
`P ∩ {0,1}^α`, `fixViaLinearOpt` returns `none` iff `FixFace P (cubeFace I₀ I₁) = ∅`, and
returns `some (I₀⋆, I₁⋆)` matching `(fixZero, fixOne)` with `FixFace P F = cubeFace I₀⋆ I₁⋆`
otherwise, in `≤ 1 + 2 * (|α| - |I₀| - |I₁|)` optimization oracle calls. -/
theorem lemma1_fix_via_linear_opt {P : Set (α → ℚ)} {opt : (α → ℚ) → Option (α → ℚ)}
    (hopt : IsLinearOptOracle P opt) {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁) :
    (match fixViaLinearOpt opt I₀ I₁ with
      | none => FixFace P (cubeFace I₀ I₁) = ∅
      | some res =>
        res.1 = fixZero P (cubeFace I₀ I₁) ∧
        res.2 = fixOne P (cubeFace I₀ I₁) ∧
        FixFace P (cubeFace I₀ I₁) = cubeFace res.1 res.2) ∧
    fixViaLinearOptQueries I₀ I₁ ≤ 1 + 2 * (Fintype.card α - I₀.card - I₁.card) := by
  refine ⟨?_, fixViaLinearOptQueries_le hdisj⟩
  unfold fixViaLinearOpt
  have ho0 := hopt (fixObjective I₀ I₁)
  cases hres0 : opt (fixObjective I₀ I₁) with
  | none =>
    rw [hres0] at ho0
    simp only
    rw [fixFace_empty_iff]
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxmem : x ∈ P ∩ binaryPoints α := ⟨hx.1.1, hx.2⟩
    rw [ho0] at hxmem
    exact hxmem
  | some x0 =>
    rw [hres0] at ho0
    simp only
    split_ifs with hlt
    · rw [fixFace_empty_iff, ← lemma1_feasible_iff hdisj]
      intro x hx
      exact lt_of_le_of_lt (ho0.2 x hx) hlt
    · have hne : (P ∩ cubeFace I₀ I₁ ∩ binaryPoints α).Nonempty := by
        by_contra hnot
        rw [Set.not_nonempty_iff_eq_empty] at hnot
        have hlt_all := (lemma1_feasible_iff hdisj).mpr hnot
        exact hlt (hlt_all x0 ho0.1)
      have hsub := subset_fixZero_of_cubeFace P I₀ I₁
      have heq0 : I₀ ∪ (Finset.univ.filter fun i => i ∉ I₀ ∧ i ∉ I₁).filter (fun i =>
          optLt opt (perturbObjective I₀ I₁ i 1) ((I₁.card : ℚ) + 1) = true) =
          fixZero P (cubeFace I₀ I₁) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hi0 | ⟨⟨hi0', hi1'⟩, hmatch⟩)
          · exact hsub.1 hi0
          · have hoi := hopt (perturbObjective I₀ I₁ i 1)
            unfold optLt at hmatch
            cases hri : opt (perturbObjective I₀ I₁ i 1) with
            | none => rw [hri] at hmatch; simp at hmatch
            | some xm =>
              rw [hri] at hmatch hoi
              simp only [decide_eq_true_eq] at hmatch
              exact (lemma1_fixZero_iff hdisj hne hi0' hi1').mp
                (fun y hy => lt_of_le_of_lt (hoi.2 y hy) hmatch)
        · intro hifix
          by_cases hi0 : i ∈ I₀
          · exact Or.inl hi0
          · right
            have hi1 : i ∉ I₁ := fun hm =>
              Finset.disjoint_left.mp (fixZero_disjoint_fixOne hne) hifix (hsub.2 hm)
            refine ⟨⟨hi0, hi1⟩, ?_⟩
            have hlt_all := (lemma1_fixZero_iff hdisj hne hi0 hi1).mpr hifix
            have hoi := hopt (perturbObjective I₀ I₁ i 1)
            unfold optLt
            cases hri : opt (perturbObjective I₀ I₁ i 1) with
            | none =>
              rw [hri] at hoi
              rcases hne with ⟨w, hw⟩
              have hmem : w ∈ P ∩ binaryPoints α := ⟨hw.1.1, hw.2⟩
              rw [hoi] at hmem
              exact False.elim hmem
            | some xm =>
              rw [hri] at hoi
              simp only [decide_eq_true_eq]
              exact hlt_all xm hoi.1
      have heq1 : I₁ ∪ (Finset.univ.filter fun i => i ∉ I₀ ∧ i ∉ I₁).filter (fun i =>
          optLt opt (perturbObjective I₀ I₁ i (-1)) (I₁.card : ℚ) = true) =
          fixOne P (cubeFace I₀ I₁) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (hi1 | ⟨⟨hi0', hi1'⟩, hmatch⟩)
          · exact hsub.2 hi1
          · have hoi := hopt (perturbObjective I₀ I₁ i (-1))
            unfold optLt at hmatch
            cases hri : opt (perturbObjective I₀ I₁ i (-1)) with
            | none => rw [hri] at hmatch; simp at hmatch
            | some xm =>
              rw [hri] at hmatch hoi
              simp only [decide_eq_true_eq] at hmatch
              exact (lemma1_fixOne_iff hdisj hne hi0' hi1').mp
                (fun y hy => lt_of_le_of_lt (hoi.2 y hy) hmatch)
        · intro hifix
          by_cases hi1 : i ∈ I₁
          · exact Or.inl hi1
          · right
            have hi0 : i ∉ I₀ := fun hm =>
              Finset.disjoint_left.mp (fixZero_disjoint_fixOne hne) (hsub.1 hm) hifix
            refine ⟨⟨hi0, hi1⟩, ?_⟩
            have hlt_all := (lemma1_fixOne_iff hdisj hne hi0 hi1).mpr hifix
            have hoi := hopt (perturbObjective I₀ I₁ i (-1))
            unfold optLt
            cases hri : opt (perturbObjective I₀ I₁ i (-1)) with
            | none =>
              rw [hri] at hoi
              rcases hne with ⟨w, hw⟩
              have hmem : w ∈ P ∩ binaryPoints α := ⟨hw.1.1, hw.2⟩
              rw [hoi] at hmem
              exact False.elim hmem
            | some xm =>
              rw [hri] at hoi
              simp only [decide_eq_true_eq]
              exact hlt_all xm hoi.1
      refine ⟨heq0, heq1, ?_⟩
      rw [heq0, heq1]
      exact fixFace_eq_cubeFace hne

/-- **Non-negative 0/1-knapsack fixing (Kaibel–Peinhardt–Pfetsch 2011, p. 6):** For
`P = {x ∈ C^α | ∑ a_i x_i ≤ b}` with `a_i ≥ 0`, when `∑_{j ∈ I₁} a_j ≤ b` (`P ∩ F ∩ {0,1}^α ≠ ∅`),
`I₀⋆ = I₀ ∪ {i⋆ ∉ I₀ ∪ I₁ : a_{i⋆} + ∑_{j ∈ I₁} a_j > b}` and `I₁⋆ = I₁`. -/
theorem knapsack_nonneg_fix (a : α → ℚ) (ha : ∀ i, 0 ≤ a i) (b : ℚ)
    {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁) (hfeas : ∑ j ∈ I₁, a j ≤ b) :
    let P := singleConstraintPolytope ⟨a, b⟩
    let F := cubeFace I₀ I₁
    (P ∩ F ∩ binaryPoints α).Nonempty ∧
    fixZero P F = I₀ ∪ Finset.univ.filter (fun i => i ∉ I₀ ∧ i ∉ I₁ ∧ b < a i + ∑ j ∈ I₁, a j) ∧
    fixOne P F = I₁ := by
  intro P F
  let wBase : α → ℚ := fun i => if i ∈ I₁ then 1 else 0
  have hwBase_bin : wBase ∈ binaryPoints α := fun i => by dsimp [wBase]; split_ifs <;> [right; left] <;> rfl
  have hwBase_F : wBase ∈ F := by
    refine ⟨binaryPoints_subset_Cube α hwBase_bin, fun i hi => ?_, fun i hi => ?_⟩
    · dsimp [wBase]; simp [Finset.disjoint_left.mp hdisj hi]
    · dsimp [wBase]; simp [hi]
  have hwBase_dot : dotQ a wBase = ∑ j ∈ I₁, a j := by
    unfold dotQ
    calc ∑ i : α, a i * wBase i
        = ∑ i : α, (if i ∈ I₁ then a i else 0) :=
          Finset.sum_congr rfl fun i _ => by dsimp [wBase]; split_ifs <;> ring
      _ = ∑ j ∈ I₁, a j := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hne : (P ∩ F ∩ binaryPoints α).Nonempty :=
    ⟨wBase, ⟨⟨hwBase_F.1, by change dotQ a wBase ≤ b; linarith⟩, hwBase_F⟩, hwBase_bin⟩
  refine ⟨hne, ?_, ?_⟩
  · ext i
    simp only [mem_fixZero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hfix
      by_cases hi0 : i ∈ I₀
      · exact Or.inl hi0
      · right
        have hi1 : i ∉ I₁ := fun hm => by
          have h1 := hwBase_F.2.2 i hm
          have h0 := hfix wBase ⟨⟨⟨hwBase_F.1, by change dotQ a wBase ≤ b; linarith⟩, hwBase_F⟩, hwBase_bin⟩
          linarith
        refine ⟨hi0, hi1, ?_⟩
        by_contra hle
        push Not at hle
        let w : α → ℚ := fun j => if j ∈ I₁ ∨ j = i then 1 else 0
        have hw_bin : w ∈ binaryPoints α := fun j => by dsimp [w]; split_ifs <;> [right; left] <;> rfl
        have hw_F : w ∈ F := by
          refine ⟨binaryPoints_subset_Cube α hw_bin, fun j hj => ?_, fun j hj => ?_⟩
          · dsimp [w]
            have hnot1 : j ∉ I₁ := Finset.disjoint_left.mp hdisj hj
            have hne' : j ≠ i := fun h => hi0 (h ▸ hj)
            simp [hnot1, hne']
          · dsimp [w]; simp [hj]
        have hw_dot : dotQ a w = a i + ∑ j ∈ I₁, a j := by
          unfold dotQ
          calc ∑ j : α, a j * w j
              = ∑ j : α, if j ∈ insert i I₁ then a j else 0 :=
                Finset.sum_congr rfl fun j _ => by
                  dsimp [w]; simp only [Finset.mem_insert, or_comm]; split_ifs <;> ring
            _ = ∑ j ∈ insert i I₁, a j := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = a i + ∑ j ∈ I₁, a j := Finset.sum_insert hi1
        have hw_inP : w ∈ P := ⟨hw_F.1, by change dotQ a w ≤ b; linarith⟩
        have hwi0 := hfix w ⟨⟨hw_inP, hw_F⟩, hw_bin⟩
        dsimp [w] at hwi0
        norm_num at hwi0
    · rintro (hi0 | ⟨_, hi1, hgt⟩) x hx
      · exact hx.1.2.2.1 i hi0
      · rcases hx.2 i with hz | ho
        · exact hz
        · exfalso
          have hsum_le : a i + ∑ j ∈ I₁, a j ≤ dotQ a x := by
            have hsub : insert i I₁ ⊆ Finset.univ := Finset.subset_univ _
            have hnn : ∀ j ∈ (Finset.univ : Finset α), 0 ≤ a j * x j :=
              fun j _ => mul_nonneg (ha j) (hx.1.2.1 j).1
            have hle1 : ∑ j ∈ insert i I₁, a j * x j ≤ dotQ a x :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnn j (Finset.mem_univ j)
            have heq_ins : ∑ j ∈ insert i I₁, a j * x j = a i + ∑ j ∈ I₁, a j := by
              rw [Finset.sum_insert hi1, ho, mul_one]
              congr 1
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [hx.1.2.2.2 j hj, mul_one]
            linarith
          have hx_le := hx.1.1.2
          change dotQ a x ≤ b at hx_le
          linarith
  · ext i
    simp only [mem_fixOne]
    constructor
    · intro hfix
      by_contra hi1
      have h0 := hfix wBase ⟨⟨⟨hwBase_F.1, by change dotQ a wBase ≤ b; linarith⟩, hwBase_F⟩, hwBase_bin⟩
      dsimp [wBase] at h0
      simp only [hi1, ↓reduceIte] at h0
      norm_num at h0
    · intro hi1 x hx
      exact hx.1.2.2.2 i hi1

end Lemma1AndSequentialFixing

section SequentialFixingBasic

variable {α : Type*}

/-- Single relative-fixing step `Fix^S_G(P_r)` for a constraint polytope `P_r` and affine subspace `S`. -/
def relSeqStep (S : Set (α → ℚ)) (P_r G : Set (α → ℚ)) : Set (α → ℚ) :=
  FixFace (P_r ∩ S) G

/-- Predicate stating that a cube face `G` is closed under every single-constraint relative fixing
step `Fix^S_G(P_r) = G`. -/
def IsRelSeqClosed {ι : Type*} (S : Set (α → ℚ)) (P_fam : ι → Set (α → ℚ))
    (G : Set (α → ℚ)) : Prop :=
  IsCubeFace G ∧ ∀ r : ι, relSeqStep S (P_fam r) G = G

/-- **Relative sequential fixing `Fix^S_F(Ax ≤ b)` (Kaibel–Peinhardt–Pfetsch 2011, Section 4.2):**
Defined canonically as the union of all `IsRelSeqClosed` cube faces contained in `F`. Below we prove
that this equals the unique outcome of any terminating iterative replacement sequence
`G := Fix^S_G(P_r)` (`relSeqFix_unique_of_closed_chain`). -/
def RelSeqFix {ι : Type*} (S : Set (α → ℚ)) (P_fam : ι → Set (α → ℚ))
    (F : Set (α → ℚ)) : Set (α → ℚ) :=
  ⋃ (G : Set (α → ℚ)) (_ : IsRelSeqClosed S P_fam G ∧ G ⊆ F), G

/-- **Sequential fixing `Fix_F(Ax ≤ b)` (Section 3, p. 7):** `RelSeqFix` with `S = Set.univ`. -/
def SeqFix {ι : Type*} (P_fam : ι → Set (α → ℚ)) (F : Set (α → ℚ)) : Set (α → ℚ) :=
  RelSeqFix Set.univ P_fam F

/-- `RelSeqFix` lies inside `F`. -/
theorem relSeqFix_subset {ι : Type*} (S : Set (α → ℚ)) (P_fam : ι → Set (α → ℚ))
    (F : Set (α → ℚ)) : RelSeqFix S P_fam F ⊆ F := by
  intro x hx
  simp only [RelSeqFix, Set.mem_iUnion] at hx
  rcases hx with ⟨G, ⟨_, hsub⟩, hxG⟩
  exact hsub hxG

/-- Every `IsRelSeqClosed` cube face `H ⊆ F` satisfies `H ⊆ RelSeqFix S P_fam F`. -/
theorem subset_relSeqFix_of_closed {ι : Type*} {S : Set (α → ℚ)} {P_fam : ι → Set (α → ℚ)}
    {F H : Set (α → ℚ)} (hH : IsRelSeqClosed S P_fam H) (hHF : H ⊆ F) :
    H ⊆ RelSeqFix S P_fam F := by
  intro x hx
  simp only [RelSeqFix, Set.mem_iUnion]
  exact ⟨H, ⟨hH, hHF⟩, hx⟩

/-- Along any chain `G₀ ⊇ G₁ ⊇ ... ⊇ G_t` where each step replaces `G_k` by `Fix^S_{G_k}(P_{r_k})`,
every closed cube face `H ⊆ G₀` remains inside `G_t` (by `Remark 1`). -/
theorem closed_subset_chain {ι : Type*} {S : Set (α → ℚ)} {P_fam : ι → Set (α → ℚ)}
    {H : Set (α → ℚ)} (hH : IsRelSeqClosed S P_fam H) :
    ∀ (steps : List ι) (G : Set (α → ℚ)),
      H ⊆ G → H ⊆ steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) G := by
  intro steps
  induction steps with
  | nil => intro G hHG; exact hHG
  | cons r rs ih =>
    intro G hHG
    simp only [List.foldl_cons]
    refine ih _ ?_
    calc H = relSeqStep S (P_fam r) H := (hH.2 r).symm
      _ ⊆ relSeqStep S (P_fam r) G := fixFace_mono Set.Subset.rfl hHG

/-- **Immediate fixed-point lemma:** If `F` is already fixed by every single step
`relSeqStep S (P_fam r) F = F`, then `RelSeqFix S P_fam F = F`. -/
theorem relSeqFix_eq_self_of_all_fixed {ι : Type*} {S : Set (α → ℚ)} {P_fam : ι → Set (α → ℚ)}
    {F : Set (α → ℚ)} (hF : IsCubeFace F) (hall : ∀ r, relSeqStep S (P_fam r) F = F) :
    RelSeqFix S P_fam F = F :=
  Set.Subset.antisymm (relSeqFix_subset S P_fam F)
    (subset_relSeqFix_of_closed ⟨hF, hall⟩ Set.Subset.rfl)

end SequentialFixingBasic

section SequentialFixingFinite

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Any cube face `G` obtained from `F` by a finite sequence of `relSeqStep` replacements is
contained in `F` (when `F` is a cube face) and is a cube face. -/
theorem chain_isCubeFace_subset {ι : Type*} (S : Set (α → ℚ)) (P_fam : ι → Set (α → ℚ)) :
    ∀ (steps : List ι) (F : Set (α → ℚ)), IsCubeFace F →
      IsCubeFace (steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F) ∧
      steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F ⊆ F := by
  intro steps
  induction steps with
  | nil => intro F hF; exact ⟨hF, Set.Subset.rfl⟩
  | cons r rs ih =>
    intro F hF
    simp only [List.foldl_cons]
    have hstep_face : IsCubeFace (relSeqStep S (P_fam r) F) := fixFace_isCubeFace _ _
    have hstep_sub : relSeqStep S (P_fam r) F ⊆ F := fixFace_subset _ hF
    obtain ⟨hres_face, hres_sub⟩ := ih (relSeqStep S (P_fam r) F) hstep_face
    exact ⟨hres_face, Set.Subset.trans hres_sub hstep_sub⟩

omit [DecidableEq α] in
/-- **Confluence / Order-Independence (Kaibel–Peinhardt–Pfetsch 2011, p. 7 & Section 4.2):**
Every terminating sequence of relative sequential fixing steps from `F` yields the exact same cube
face `RelSeqFix S P_fam F`. -/
theorem relSeqFix_unique_of_closed_chain {ι : Type*} {S : Set (α → ℚ)} {P_fam : ι → Set (α → ℚ)}
    {F : Set (α → ℚ)} (hF : IsCubeFace F) {steps : List ι}
    (hclosed : IsRelSeqClosed S P_fam (steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F)) :
    steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F = RelSeqFix S P_fam F := by
  let G := steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F
  apply Set.Subset.antisymm
  · exact subset_relSeqFix_of_closed hclosed (chain_isCubeFace_subset S P_fam steps F hF).2
  · intro x hx
    simp only [RelSeqFix, Set.mem_iUnion] at hx
    rcases hx with ⟨H, ⟨hH, hHF⟩, hxH⟩
    exact closed_subset_chain hH steps F hHF hxH

/-- Existence of a terminating closed chain (hence `RelSeqFix S P_fam F` itself is a closed cube
face) for any finite constraint family `[Fintype ι]`. -/
theorem relSeqFix_isRelSeqClosed {ι : Type*} [Fintype ι] (S : Set (α → ℚ))
    (P_fam : ι → Set (α → ℚ)) {F : Set (α → ℚ)} (hF : IsCubeFace F) :
    IsRelSeqClosed S P_fam (RelSeqFix S P_fam F) := by
  let S_closed := {G : Set (α → ℚ) | IsRelSeqClosed S P_fam G ∧ G ⊆ F}
  -- Construct a descending chain from `F` maximizing `2 * |α| + 1` or minimizing face size.
  -- Equivalently, define a size measure `faceRank G` strictly decreasing under `Fix^S_G(P_r) ⊂ G`.
  let faceRank (G : Set (α → ℚ)) : ℕ := by
    classical
    exact if (G ∩ binaryPoints α).Nonempty then
      (Fintype.card α + 1) -
        ((Finset.univ.filter fun i : α => ∀ x ∈ G ∩ binaryPoints α, x i = 0).card +
         (Finset.univ.filter fun i : α => ∀ x ∈ G ∩ binaryPoints α, x i = 1).card) + 1
    else 0
  have hrank_lt : ∀ {G₁ G₂ : Set (α → ℚ)}, IsCubeFace G₁ → IsCubeFace G₂ →
      G₁ ⊂ G₂ → faceRank G₁ < faceRank G₂ := by
    intro G₁ G₂ hG1 hG2 ⟨hsub, hne⟩
    classical
    by_cases h1 : (G₁ ∩ binaryPoints α).Nonempty
    · have h2 : (G₂ ∩ binaryPoints α).Nonempty := h1.mono (Set.inter_subset_inter_left _ hsub)
      rcases hG1 with rfl | ⟨I₀, I₁, hd1, rfl⟩
      · simp at h1
      rcases hG2 with rfl | ⟨J₀, J₁, hd2, rfl⟩
      · simp at h2
      have hIJ := (cubeFace_subset_iff hd1).mp hsub
      have hne_pair : ¬ (I₀ = J₀ ∧ I₁ = J₁) := fun ⟨e0, e1⟩ =>
        hne (fun x hx => by subst e0; subst e1; exact hx)
      have hfix10 : (Finset.univ.filter fun i : α => ∀ x ∈ cubeFace I₀ I₁ ∩ binaryPoints α, x i = 0) = I₀ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hall
          by_contra hi0
          by_cases hi1 : i ∈ I₁
          · rcases cubeFace_nonempty hd1 with ⟨w, hw, hwb⟩
            have := hw.2.2 i hi1
            have := hall w ⟨hw, hwb⟩
            linarith
          · have hm := faceWitness_mem hd1 i hi0 hi1 (by norm_num : (0 : ℚ) ≤ 1) le_rfl
            have h0 := hall _ ⟨hm, faceWitness_binary I₁ i (Or.inr rfl)⟩
            simp [faceWitness, hi1] at h0
        · intro hi0 x hx; exact hx.1.2.1 i hi0
      have hfix11 : (Finset.univ.filter fun i : α => ∀ x ∈ cubeFace I₀ I₁ ∩ binaryPoints α, x i = 1) = I₁ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hall
          by_contra hi1
          by_cases hi0 : i ∈ I₀
          · rcases cubeFace_nonempty hd1 with ⟨w, hw, hwb⟩
            have := hw.2.1 i hi0
            have := hall w ⟨hw, hwb⟩
            linarith
          · have hm := faceWitness_mem hd1 i hi0 hi1 le_rfl (by norm_num : (0 : ℚ) ≤ 1)
            have h1 := hall _ ⟨hm, faceWitness_binary I₁ i (Or.inl rfl)⟩
            simp [faceWitness, hi1] at h1
        · intro hi1 x hx; exact hx.1.2.2 i hi1
      have hfix20 : (Finset.univ.filter fun i : α => ∀ x ∈ cubeFace J₀ J₁ ∩ binaryPoints α, x i = 0) = J₀ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hall
          by_contra hi0
          by_cases hi1 : i ∈ J₁
          · rcases cubeFace_nonempty hd2 with ⟨w, hw, hwb⟩
            have := hw.2.2 i hi1
            have := hall w ⟨hw, hwb⟩
            linarith
          · have hm := faceWitness_mem hd2 i hi0 hi1 (by norm_num : (0 : ℚ) ≤ 1) le_rfl
            have h0 := hall _ ⟨hm, faceWitness_binary J₁ i (Or.inr rfl)⟩
            simp [faceWitness, hi1] at h0
        · intro hi0 x hx; exact hx.1.2.1 i hi0
      have hfix21 : (Finset.univ.filter fun i : α => ∀ x ∈ cubeFace J₀ J₁ ∩ binaryPoints α, x i = 1) = J₁ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hall
          by_contra hi1
          by_cases hi0 : i ∈ J₀
          · rcases cubeFace_nonempty hd2 with ⟨w, hw, hwb⟩
            have := hw.2.1 i hi0
            have := hall w ⟨hw, hwb⟩
            linarith
          · have hm := faceWitness_mem hd2 i hi0 hi1 le_rfl (by norm_num : (0 : ℚ) ≤ 1)
            have h1 := hall _ ⟨hm, faceWitness_binary J₁ i (Or.inl rfl)⟩
            simp [faceWitness, hi1] at h1
        · intro hi1 x hx; exact hx.1.2.2 i hi1
      dsimp only [faceRank]
      simp only [h1, h2, ↓reduceIte]
      rw [hfix10, hfix11, hfix20, hfix21]
      have hc0 : J₀.card ≤ I₀.card := Finset.card_le_card hIJ.1
      have hc1 : J₁.card ≤ I₁.card := Finset.card_le_card hIJ.2
      have hle_sum1 : I₀.card + I₁.card ≤ Fintype.card α := by
        rw [← Finset.card_union_of_disjoint hd1]
        exact Finset.card_le_univ _
      have hle_sum2 : J₀.card + J₁.card ≤ Fintype.card α := by
        rw [← Finset.card_union_of_disjoint hd2]
        exact Finset.card_le_univ _
      have hstrict : J₀.card + J₁.card < I₀.card + I₁.card := by
        by_contra hnot
        have heq_cards : J₀.card = I₀.card ∧ J₁.card = I₁.card := by omega
        exact hne_pair ⟨(Finset.eq_of_subset_of_card_le hIJ.1 (by omega)).symm,
          (Finset.eq_of_subset_of_card_le hIJ.2 (by omega)).symm⟩
      omega
    · have h2 : (G₂ ∩ binaryPoints α).Nonempty := by
        rcases hG1 with rfl | ⟨I₀, I₁, hd1, rfl⟩
        · rcases hG2 with rfl | ⟨J₀, J₁, hd2, rfl⟩
          · exact False.elim (hne Set.Subset.rfl)
          · exact cubeFace_nonempty hd2
        · exact False.elim (h1 (cubeFace_nonempty hd1))
      dsimp only [faceRank]
      simp only [h1, h2, ↓reduceIte]
      omega
  have hex_chain : ∀ n : ℕ, ∀ (steps : List ι),
      IsCubeFace (steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F) →
      faceRank (steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F) ≤ n →
      ∃ steps' : List ι,
        IsRelSeqClosed S P_fam (steps'.foldl (fun cur r => relSeqStep S (P_fam r) cur) F) := by
    intro n
    induction n with
    | zero =>
      intro steps hG hle
      refine ⟨steps, hG, fun r => ?_⟩
      let G := steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F
      have hsub : relSeqStep S (P_fam r) G ⊆ G := fixFace_subset _ hG
      apply Set.Subset.antisymm hsub
      by_contra hnot
      have hss : relSeqStep S (P_fam r) G ⊂ G := ⟨hsub, hnot⟩
      have hlt := hrank_lt (fixFace_isCubeFace _ _) hG hss
      omega
    | succ k ih =>
      intro steps hG hle
      let G := steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F
      by_cases hall : ∀ r : ι, relSeqStep S (P_fam r) G = G
      · exact ⟨steps, hG, hall⟩
      · push Not at hall
        rcases hall with ⟨r, hrne⟩
        have hsub : relSeqStep S (P_fam r) G ⊆ G := fixFace_subset _ hG
        have hss : relSeqStep S (P_fam r) G ⊂ G := ⟨hsub, fun h => hrne (Set.Subset.antisymm hsub h)⟩
        have hlt := hrank_lt (fixFace_isCubeFace _ _) hG hss
        dsimp only [G, relSeqStep] at hlt hle
        have hG' : IsCubeFace ((steps ++ [r]).foldl (fun cur r => relSeqStep S (P_fam r) cur) F) := by
          rw [List.foldl_append]; exact fixFace_isCubeFace _ _
        have hle' : faceRank ((steps ++ [r]).foldl (fun cur r => relSeqStep S (P_fam r) cur) F) ≤ k := by
          rw [List.foldl_append]; dsimp only [List.foldl, relSeqStep] at hlt hle ⊢; omega
        exact ih (steps ++ [r]) hG' hle'
  obtain ⟨steps, hclosed⟩ := hex_chain (faceRank F) [] hF le_rfl
  rw [← relSeqFix_unique_of_closed_chain hF hclosed]
  exact hclosed

omit [DecidableEq α] in
/-- **Lower bound on `RelSeqFix`:** If `P ⊆ S` and `∀ r, P ⊆ P_fam r`, then
`FixFace P F ⊆ RelSeqFix S P_fam F`. -/
theorem fixFace_subset_relSeqFix {ι : Type*} [Fintype ι] {S P : Set (α → ℚ)}
    {P_fam : ι → Set (α → ℚ)} {F : Set (α → ℚ)} (hF : IsCubeFace F)
    (hPS : P ⊆ S) (hP_fam : ∀ r, P ⊆ P_fam r) :
    FixFace P F ⊆ RelSeqFix S P_fam F := by
  have hP_sub : ∀ r, P ⊆ P_fam r ∩ S := fun r => Set.subset_inter (hP_fam r) hPS
  have hFix_closed : IsRelSeqClosed S P_fam (FixFace P F) := by
    refine ⟨fixFace_isCubeFace P F, fun r => ?_⟩
    apply Set.Subset.antisymm (fixFace_subset _ (fixFace_isCubeFace P F))
    calc FixFace P F
        = FixFace P (FixFace P F) := by
          apply Set.Subset.antisymm
          · intro x hx
            simp only [FixFace, Set.mem_iInter] at hx ⊢
            intro G hG hsubG
            exact hx G hG fun y hy => hsubG ⟨⟨hy.1.1, subset_fixFace P F hy⟩, hy.2⟩
          · exact fixFace_subset P (fixFace_isCubeFace P F)
      _ ⊆ relSeqStep S (P_fam r) (FixFace P F) := fixFace_mono (hP_sub r) Set.Subset.rfl
  exact subset_relSeqFix_of_closed hFix_closed (fixFace_subset P hF)

/-- **Upper bound on `RelSeqFix`:** `RelSeqFix S P_fam F ⊆ SeqFix P_fam F`. -/
theorem relSeqFix_subset_seqFix {ι : Type*} [Fintype ι] (S : Set (α → ℚ))
    (P_fam : ι → Set (α → ℚ)) {F : Set (α → ℚ)} (hF : IsCubeFace F) :
    RelSeqFix S P_fam F ⊆ SeqFix P_fam F := by
  have hrel_closed := relSeqFix_isRelSeqClosed S P_fam hF
  have hrel_univ_closed : IsRelSeqClosed Set.univ P_fam (RelSeqFix S P_fam F) := by
    refine ⟨hrel_closed.1, fun r => ?_⟩
    apply Set.Subset.antisymm (fixFace_subset _ hrel_closed.1)
    calc RelSeqFix S P_fam F
        = relSeqStep S (P_fam r) (RelSeqFix S P_fam F) := (hrel_closed.2 r).symm
      _ ⊆ relSeqStep Set.univ (P_fam r) (RelSeqFix S P_fam F) :=
          fixFace_mono (Set.subset_inter Set.inter_subset_left (Set.subset_univ _)) Set.Subset.rfl
  exact subset_relSeqFix_of_closed hrel_univ_closed (relSeqFix_subset S P_fam F)

/-- **Single-step upper bound:** For every `r : ι`, `RelSeqFix S P_fam F ⊆ relSeqStep S (P_fam r) F`. -/
theorem relSeqFix_subset_step {ι : Type*} [Fintype ι] (S : Set (α → ℚ))
    (P_fam : ι → Set (α → ℚ)) {F : Set (α → ℚ)} (hF : IsCubeFace F) (r : ι) :
    RelSeqFix S P_fam F ⊆ relSeqStep S (P_fam r) F := by
  have hclosed := relSeqFix_isRelSeqClosed S P_fam hF
  calc RelSeqFix S P_fam F
      = relSeqStep S (P_fam r) (RelSeqFix S P_fam F) := (hclosed.2 r).symm
    _ ⊆ relSeqStep S (P_fam r) F := fixFace_mono Set.Subset.rfl (relSeqFix_subset S P_fam F)

end SequentialFixingFinite

/-! ## Section 3: Theorem 2 — Simultaneous vs. Sequential Fixing on a 4D Facet-Described 0/1-Polytope -/

section Theorem2Separation

/-- Facet predicate over `ℚ^d`: `ineq.coeff ⬝ᵥ x ≤ ineq.rhs` holds on `P`, is strict at some
point of `P`, and the active face has dimension `polyDim P - 1` (with `1 ≤ polyDim P`). -/
def IsFacet {d : ℕ} (P : Set (Fin d → ℚ)) (ineq : LinConstraint (Fin d)) : Prop :=
  (∀ x ∈ P, dotQ ineq.coeff x ≤ ineq.rhs) ∧
  (∃ x ∈ P, dotQ ineq.coeff x < ineq.rhs) ∧
  polyDim {x ∈ P | dotQ ineq.coeff x = ineq.rhs} + 1 = polyDim P

/-- The 8 defining inequalities of Kaibel–Peinhardt–Pfetsch Theorem 2 (p. 7) in `ℚ^4`:
`0..2` (`x₁,x₂,x₃ ≥ 0`), `3..5` (`x₁,x₂,x₄ ≤ 1`), `6` (`-x₁+x₂+x₃-x₄ ≤ 0`), `7` (`x₁-x₂+x₃-x₄ ≤ 0`). -/
def thm2Constraints : Fin 8 → LinConstraint (Fin 4)
  | 0 => ⟨![-1, 0, 0, 0], 0⟩
  | 1 => ⟨![0, -1, 0, 0], 0⟩
  | 2 => ⟨![0, 0, -1, 0], 0⟩
  | 3 => ⟨![1, 0, 0, 0], 1⟩
  | 4 => ⟨![0, 1, 0, 0], 1⟩
  | 5 => ⟨![0, 0, 0, 1], 1⟩
  | 6 => ⟨![-1, 1, 1, -1], 0⟩
  | 7 => ⟨![1, -1, 1, -1], 0⟩

/-- The Theorem 2 polytope `P ⊆ ℚ^4` defined directly by `thm2Constraints` (`x₄ ≥ 0` and `x₃ ≤ 1`
are implied). -/
def thm2Polytope : Set (Fin 4 → ℚ) :=
  {x | ∀ r : Fin 8, dotQ (thm2Constraints r).coeff x ≤ (thm2Constraints r).rhs}

/-- The exact 8 `0/1`-vertices of `thm2Polytope`. -/
def thm2Vertices : Fin 8 → Fin 4 → ℚ
  | 0 => ![0, 0, 0, 0]
  | 1 => ![1, 1, 0, 0]
  | 2 => ![0, 0, 0, 1]
  | 3 => ![1, 0, 0, 1]
  | 4 => ![0, 1, 0, 1]
  | 5 => ![1, 1, 0, 1]
  | 6 => ![0, 0, 1, 1]
  | 7 => ![1, 1, 1, 1]

/-- Helper expanding `dotQ` on `Fin 4`. -/
private theorem dotQ_fin4 (a x : Fin 4 → ℚ) :
    dotQ a x = a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 := by
  simp [dotQ, Fin.sum_univ_four]

/-- Unpack the 8 inequalities of `x ∈ thm2Polytope`. -/
private theorem mem_thm2Polytope_iff {x : Fin 4 → ℚ} :
    x ∈ thm2Polytope ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ x 3 ≤ 1 ∧
      -x 0 + x 1 + x 2 - x 3 ≤ 0 ∧ x 0 - x 1 + x 2 - x 3 ≤ 0 := by
  constructor
  · intro hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    have h4 := hx 4; have h5 := hx 5; have h6 := hx 6; have h7 := hx 7
    simp only [thm2Constraints, dotQ_fin4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ r
    fin_cases r <;>
      simp only [thm2Constraints, dotQ_fin4, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> linarith

/-- `thm2Polytope ⊆ Cube (Fin 4)` (`x₄ ≥ 0` and `x₃ ≤ 1` are implied). -/
theorem thm2Polytope_subset_cube : thm2Polytope ⊆ Cube (Fin 4) := by
  intro x hx i
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := mem_thm2Polytope_iff.mp hx
  fin_cases i <;> dsimp <;> constructor <;> linarith

/-- Every `thm2Vertices k` belongs to `thm2Polytope ∩ binaryPoints (Fin 4)`. -/
theorem thm2Vertices_mem (k : Fin 8) :
    thm2Vertices k ∈ thm2Polytope ∩ binaryPoints (Fin 4) := by
  constructor
  · rw [mem_thm2Polytope_iff]
    fin_cases k <;> simp [thm2Vertices]
  · intro i
    fin_cases k <;> fin_cases i <;> simp [thm2Vertices]

/-- Explicit convex decomposition of every `x ∈ thm2Polytope` over `thm2Vertices`. -/
theorem thm2Polytope_eq_convexHull_vertices :
    thm2Polytope = convexHull ℚ (Set.range thm2Vertices) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ := mem_thm2Polytope_iff.mp hx
    let u : ℚ := if x 1 ≤ x 0 then x 0 - x 1 else 0
    let v : ℚ := if x 0 < x 1 then x 1 - x 0 else 0
    let m : ℚ := min (x 0) (x 1)
    let γ : ℚ := (x 3 - x 2) - (u + v)
    let T : ℚ := 1 - (u + v)
    have hu_nn : 0 ≤ u := by dsimp [u]; split_ifs <;> linarith
    have hv_nn : 0 ≤ v := by dsimp [v]; split_ifs <;> linarith
    have huv_eq : u - v = x 0 - x 1 := by dsimp [u, v]; split_ifs <;> linarith
    have hm_nn : 0 ≤ m := le_min hx0 hx1
    have hmu : m + u = x 0 := by
      rcases lt_or_ge (x 0) (x 1) with hlt | hle
      · have hnot : ¬ (x 1 ≤ x 0) := not_le.mpr hlt
        simp [m, u, hnot, min_eq_left (le_of_lt hlt)]
      · simp [m, u, hle]
    have hmv : m + v = x 1 := by
      rcases lt_or_ge (x 0) (x 1) with hlt | hle
      · simp [m, v, hlt, min_eq_left (le_of_lt hlt)]
      · have hnot : ¬ (x 0 < x 1) := not_lt.mpr hle
        simp [m, v, hnot, min_eq_right hle]
    have hγ_nn : 0 ≤ γ := by dsimp [γ, u, v]; split_ifs <;> linarith
    have hT_nonneg : 0 ≤ T := by dsimp [T, u, v]; split_ifs <;> linarith
    have hm_le_T : m ≤ T := by dsimp [m, T, u, v]; split_ifs <;> linarith
    have hx2γ_le_T : x 2 + γ ≤ T := by dsimp [γ, T]; linarith
    by_cases hT0 : T = 0
    · have hm0 : m = 0 := by linarith
      have hx20 : x 2 = 0 := by linarith
      have hγ0 : γ = 0 := by linarith
      have huv1 : u + v = 1 := by linarith
      have hx_comb : x = u • thm2Vertices 3 + v • thm2Vertices 4 := by
        ext i; fin_cases i <;> simp [thm2Vertices] <;> linarith
      rw [hx_comb]
      have hc3 : thm2Vertices 3 ∈ convexHull ℚ (Set.range thm2Vertices) :=
        subset_convexHull ℚ _ ⟨3, rfl⟩
      have hc4 : thm2Vertices 4 ∈ convexHull ℚ (Set.range thm2Vertices) :=
        subset_convexHull ℚ _ ⟨4, rfl⟩
      exact (convex_convexHull ℚ (Set.range thm2Vertices)) hc3 hc4 hu_nn hv_nn huv1
    · have hTpos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hT0)
      let w : Fin 8 → ℚ
        | 0 => ((T - m) * (T - x 2 - γ)) / T
        | 1 => (m * (T - x 2 - γ)) / T
        | 2 => ((T - m) * γ) / T
        | 3 => u
        | 4 => v
        | 5 => (m * γ) / T
        | 6 => ((T - m) * x 2) / T
        | 7 => (m * x 2) / T
      have hw_nn : ∀ r : Fin 8, 0 ≤ w r := by
        intro r
        fin_cases r <;> dsimp only [w]
        · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hT_nonneg
        · exact div_nonneg (mul_nonneg hm_nn (by linarith)) hT_nonneg
        · exact div_nonneg (mul_nonneg (by linarith) hγ_nn) hT_nonneg
        · exact hu_nn
        · exact hv_nn
        · exact div_nonneg (mul_nonneg hm_nn hγ_nn) hT_nonneg
        · exact div_nonneg (mul_nonneg (by linarith) hx2) hT_nonneg
        · exact div_nonneg (mul_nonneg hm_nn hx2) hT_nonneg
      have hw_sum : ∑ r : Fin 8, w r = 1 := by
        simp only [Fin.sum_univ_eight, w]
        field_simp
        dsimp [T]
        ring
      have hcm_eq : Finset.univ.centerMass w thm2Vertices = x := by
        ext i
        simp only [Finset.centerMass, hw_sum, inv_one, Pi.smul_apply,
          smul_eq_mul, one_mul, Fin.sum_univ_eight]
        fin_cases i <;> dsimp <;> simp only [thm2Vertices, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero, w]
        · rw [← hmu]; field_simp; ring
        · rw [← hmv]; field_simp; ring
        · field_simp; ring
        · field_simp; dsimp [γ, T]; ring
      rw [← hcm_eq]
      exact Finset.centerMass_mem_convexHull _ (fun r _ => hw_nn r) (by rw [hw_sum]; norm_num)
        fun r _ => ⟨r, rfl⟩
  · refine convexHull_min (fun x hx => ?_) ?_
    · rcases hx with ⟨k, rfl⟩
      exact (thm2Vertices_mem k).1
    · intro a ha b hb t s ht hs hts r
      have ha' := ha r
      have hb' := hb r
      unfold dotQ at ha' hb' ⊢
      have hlin : ∑ i : Fin 4, (thm2Constraints r).coeff i * (t • a + s • b) i =
          t * (∑ i : Fin 4, (thm2Constraints r).coeff i * a i) +
          s * (∑ i : Fin 4, (thm2Constraints r).coeff i * b i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlin]
      have hrhs : t * (thm2Constraints r).rhs + s * (thm2Constraints r).rhs = (thm2Constraints r).rhs := by
        calc t * (thm2Constraints r).rhs + s * (thm2Constraints r).rhs
            = (t + s) * (thm2Constraints r).rhs := by ring
          _ = (thm2Constraints r).rhs := by rw [hts, one_mul]
      nlinarith

/-- Exact `0/1`-points of `thm2Polytope` are precisely `Set.range thm2Vertices`. -/
theorem thm2Polytope_binaryPoints :
    thm2Polytope ∩ binaryPoints (Fin 4) = Set.range thm2Vertices := by
  ext x
  constructor
  · rintro ⟨hxP, hxbin⟩
    rw [thm2Polytope_eq_convexHull_vertices] at hxP
    exact (mem_convexHull_binary_eq (fun y hy => by
      rcases hy with ⟨k, rfl⟩
      exact binaryPoints_subset_Cube _ (thm2Vertices_mem k).2) hxbin).mp hxP
  · rintro ⟨k, rfl⟩
    exact thm2Vertices_mem k

/-- `thm2Polytope` is full-dimensional (`polyDim thm2Polytope = 4`). -/
theorem thm2Polytope_dim_eq_four : polyDim thm2Polytope = 4 := by
  unfold polyDim
  have htop : dirSubspace thm2Polytope = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have h0 : thm2Vertices 0 ∈ thm2Polytope := (thm2Vertices_mem 0).1
    have h2 : thm2Vertices 2 ∈ thm2Polytope := (thm2Vertices_mem 2).1
    have h3 : thm2Vertices 3 ∈ thm2Polytope := (thm2Vertices_mem 3).1
    have h4 : thm2Vertices 4 ∈ thm2Polytope := (thm2Vertices_mem 4).1
    have h6 : thm2Vertices 6 ∈ thm2Polytope := (thm2Vertices_mem 6).1
    have de3 : (Pi.single 3 (1 : ℚ) : Fin 4 → ℚ) ∈ dirSubspace thm2Polytope := by
      have h : (Pi.single 3 (1 : ℚ) : Fin 4 → ℚ) = thm2Vertices 2 - thm2Vertices 0 := by
        ext i; fin_cases i <;> simp [thm2Vertices]
      rw [h]; exact sub_mem_dirSubspace h2 h0
    have de0 : (Pi.single 0 (1 : ℚ) : Fin 4 → ℚ) ∈ dirSubspace thm2Polytope := by
      have h : (Pi.single 0 (1 : ℚ) : Fin 4 → ℚ) = thm2Vertices 3 - thm2Vertices 2 := by
        ext i; fin_cases i <;> simp [thm2Vertices]
      rw [h]; exact sub_mem_dirSubspace h3 h2
    have de1 : (Pi.single 1 (1 : ℚ) : Fin 4 → ℚ) ∈ dirSubspace thm2Polytope := by
      have h : (Pi.single 1 (1 : ℚ) : Fin 4 → ℚ) = thm2Vertices 4 - thm2Vertices 2 := by
        ext i; fin_cases i <;> simp [thm2Vertices]
      rw [h]; exact sub_mem_dirSubspace h4 h2
    have de2 : (Pi.single 2 (1 : ℚ) : Fin 4 → ℚ) ∈ dirSubspace thm2Polytope := by
      have h : (Pi.single 2 (1 : ℚ) : Fin 4 → ℚ) = thm2Vertices 6 - thm2Vertices 2 := by
        ext i; fin_cases i <;> simp [thm2Vertices]
      rw [h]; exact sub_mem_dirSubspace h6 h2
    have hv_eq : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
        v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
      ext i; fin_cases i <;> simp
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ de0) (Submodule.smul_mem _ _ de1))
      (Submodule.smul_mem _ _ de2)) (Submodule.smul_mem _ _ de3)
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-- Helper: prove `polyDim {x ∈ thm2Polytope | dotQ c x = b} = 3` from an interior point and 3
linearly independent difference vectors between active points of `thm2Polytope`. -/
private theorem thm2_facet_helper (r : Fin 8) (xInt : Fin 4 → ℚ)
    (hxInt_mem : xInt ∈ thm2Polytope)
    (hxInt_lt : dotQ (thm2Constraints r).coeff xInt < (thm2Constraints r).rhs)
    (p0 p1 p2 p3 : Fin 4 → ℚ)
    (hp0 : p0 ∈ thm2Polytope ∧ dotQ (thm2Constraints r).coeff p0 = (thm2Constraints r).rhs)
    (hp1 : p1 ∈ thm2Polytope ∧ dotQ (thm2Constraints r).coeff p1 = (thm2Constraints r).rhs)
    (hp2 : p2 ∈ thm2Polytope ∧ dotQ (thm2Constraints r).coeff p2 = (thm2Constraints r).rhs)
    (hp3 : p3 ∈ thm2Polytope ∧ dotQ (thm2Constraints r).coeff p3 = (thm2Constraints r).rhs)
    (hli : LinearIndependent ℚ ![p1 - p0, p2 - p0, p3 - p0]) :
    IsFacet thm2Polytope (thm2Constraints r) := by
  let F := {x ∈ thm2Polytope | dotQ (thm2Constraints r).coeff x = (thm2Constraints r).rhs}
  refine ⟨fun x hx => hx r, ⟨xInt, hxInt_mem, hxInt_lt⟩, ?_⟩
  rw [thm2Polytope_dim_eq_four]
  have hle3 : polyDim F ≤ 3 := by
    let phi : (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := dotQ (thm2Constraints r).coeff
        map_add' := fun u v => by
          unfold dotQ
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp; ring
        map_smul' := fun c u => by
          unfold dotQ
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring }
    have hsub_ker : dirSubspace F ≤ LinearMap.ker phi := by
      refine Submodule.span_le.mpr ?_
      rintro d ⟨u, hu, v, hv, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker]
      change dotQ (thm2Constraints r).coeff (u - v) = 0
      have hu' : dotQ (thm2Constraints r).coeff u = (thm2Constraints r).rhs := hu.2
      have hv' : dotQ (thm2Constraints r).coeff v = (thm2Constraints r).rhs := hv.2
      unfold dotQ at hu' hv' ⊢
      calc ∑ i : Fin 4, (thm2Constraints r).coeff i * (u - v) i
          = (∑ i : Fin 4, (thm2Constraints r).coeff i * u i) -
              ∑ i : Fin 4, (thm2Constraints r).coeff i * v i := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by simp; ring
        _ = 0 := by linarith
    have hne_top : LinearMap.ker phi ≠ ⊤ := by
      intro htop
      have hmem1 : p0 ∈ LinearMap.ker phi := htop ▸ Submodule.mem_top
      have hmem2 : xInt ∈ LinearMap.ker phi := htop ▸ Submodule.mem_top
      have h1 : dotQ (thm2Constraints r).coeff p0 = 0 := hmem1
      have h2 : dotQ (thm2Constraints r).coeff xInt = 0 := hmem2
      linarith [hp0.2]
    have hfin_ker : Module.finrank ℚ (LinearMap.ker phi) < 4 := by
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top hne_top)
      rw [finrank_top, Module.finrank_fin_fun] at hlt
      exact hlt
    have hfin_sub := Submodule.finrank_mono hsub_ker
    unfold polyDim
    omega
  have hge3 : 3 ≤ polyDim F := by
    let D : Fin 3 → Fin 4 → ℚ := ![p1 - p0, p2 - p0, p3 - p0]
    have hspan_le : Submodule.span ℚ (Set.range D) ≤ dirSubspace F := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact sub_mem_dirSubspace hp1 hp0
      · exact sub_mem_dirSubspace hp2 hp0
      · exact sub_mem_dirSubspace hp3 hp0
    have hfin_span : Module.finrank ℚ (Submodule.span ℚ (Set.range D)) = 3 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hmono := Submodule.finrank_mono hspan_le
    unfold polyDim
    omega
  exact congrArg (· + 1) (le_antisymm hle3 hge3)

/-- All 8 inequalities of `thm2Constraints` define facets of `thm2Polytope`. -/
theorem thm2Constraints_all_facets (r : Fin 8) : IsFacet thm2Polytope (thm2Constraints r) := by
  have hmem : ∀ k : Fin 8, thm2Vertices k ∈ thm2Polytope := fun k => (thm2Vertices_mem k).1
  fin_cases r
  · refine thm2_facet_helper 0 (thm2Vertices 3) (hmem 3) (by simp [thm2Constraints, thm2Vertices, dotQ_fin4])
      (thm2Vertices 0) (thm2Vertices 2) (thm2Vertices 4) (thm2Vertices 6)
      ⟨hmem 0, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 2, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 4, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 6, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congrFun hc 1; have h2 := congrFun hc 2; have h3 := congrFun hc 3
    simp [Fin.sum_univ_three, thm2Vertices] at h1 h2 h3
    intro i; fin_cases i <;> dsimp <;> linarith
  · refine thm2_facet_helper 1 (thm2Vertices 4) (hmem 4) (by simp [thm2Constraints, thm2Vertices, dotQ_fin4])
      (thm2Vertices 0) (thm2Vertices 2) (thm2Vertices 3) (thm2Vertices 6)
      ⟨hmem 0, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 2, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 3, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 6, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0; have h2 := congrFun hc 2; have h3 := congrFun hc 3
    simp [Fin.sum_univ_three, thm2Vertices] at h0 h2 h3
    intro i; fin_cases i <;> dsimp <;> linarith
  · refine thm2_facet_helper 2 (thm2Vertices 6) (hmem 6) (by simp [thm2Constraints, thm2Vertices, dotQ_fin4])
      (thm2Vertices 0) (thm2Vertices 2) (thm2Vertices 3) (thm2Vertices 4)
      ⟨hmem 0, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 2, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 3, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 4, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h3 := congrFun hc 3
    simp [Fin.sum_univ_three, thm2Vertices] at h0 h1 h3
    intro i; fin_cases i <;> dsimp <;> linarith
  · refine thm2_facet_helper 3 (thm2Vertices 0) (hmem 0) (by simp [thm2Constraints, thm2Vertices, dotQ_fin4])
      (thm2Vertices 5) (thm2Vertices 1) (thm2Vertices 3) (thm2Vertices 7)
      ⟨hmem 5, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 1, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 3, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 7, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congrFun hc 1; have h2 := congrFun hc 2; have h3 := congrFun hc 3
    simp [Fin.sum_univ_three, thm2Vertices] at h1 h2 h3
    intro i; fin_cases i <;> dsimp <;> linarith
  · refine thm2_facet_helper 4 (thm2Vertices 0) (hmem 0) (by simp [thm2Constraints, thm2Vertices, dotQ_fin4])
      (thm2Vertices 5) (thm2Vertices 1) (thm2Vertices 4) (thm2Vertices 7)
      ⟨hmem 5, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 1, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 4, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 7, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0; have h2 := congrFun hc 2; have h3 := congrFun hc 3
    simp [Fin.sum_univ_three, thm2Vertices] at h0 h2 h3
    intro i; fin_cases i <;> dsimp <;> linarith
  · refine thm2_facet_helper 5 (thm2Vertices 0) (hmem 0) (by simp [thm2Constraints, thm2Vertices, dotQ_fin4])
      (thm2Vertices 2) (thm2Vertices 3) (thm2Vertices 4) (thm2Vertices 6)
      ⟨hmem 2, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 3, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 4, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 6, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
    simp [Fin.sum_univ_three, thm2Vertices] at h0 h1 h2
    intro i; fin_cases i <;> dsimp <;> linarith
  · refine thm2_facet_helper 6 (thm2Vertices 3) (hmem 3) (by simp [thm2Constraints, thm2Vertices, dotQ_fin4])
      (thm2Vertices 0) (thm2Vertices 1) (thm2Vertices 4) (thm2Vertices 6)
      ⟨hmem 0, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 1, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 4, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 6, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
    simp [Fin.sum_univ_three, thm2Vertices] at h0 h1 h2
    intro i; fin_cases i <;> dsimp <;> linarith
  · refine thm2_facet_helper 7 (thm2Vertices 4) (hmem 4) (by simp [thm2Constraints, thm2Vertices, dotQ_fin4])
      (thm2Vertices 0) (thm2Vertices 1) (thm2Vertices 3) (thm2Vertices 6)
      ⟨hmem 0, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 1, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 3, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩
      ⟨hmem 6, by simp [thm2Constraints, thm2Vertices, dotQ_fin4]⟩ ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
    simp [Fin.sum_univ_three, thm2Vertices] at h0 h1 h2
    intro i; fin_cases i <;> dsimp <;> linarith

/-- The Theorem 2 initial cube face `F` fixing coordinate `x₄ = 0` (`3 : Fin 4`, `I₀ = {4}, I₁ = ∅`). -/
def thm2Face : Set (Fin 4 → ℚ) :=
  cubeFace ({3} : Finset (Fin 4)) ∅

/-- `thm2Face` is a cube face. -/
theorem thm2Face_isCubeFace : IsCubeFace thm2Face :=
  isCubeFace_cubeFace (Finset.disjoint_empty_right _)

/-- Simultaneous fixing on `thm2Polytope` at `thm2Face` yields `{2, 3}` (`I₀⋆ = {3, 4}, I₁⋆ = ∅`). -/
theorem thm2_sim_fix :
    FixFace thm2Polytope thm2Face = cubeFace ({2, 3} : Finset (Fin 4)) ∅ := by
  have hne : (thm2Polytope ∩ thm2Face ∩ binaryPoints (Fin 4)).Nonempty := by
    refine ⟨thm2Vertices 0, ⟨(thm2Vertices_mem 0).1, ?_⟩, (thm2Vertices_mem 0).2⟩
    refine ⟨binaryPoints_subset_Cube _ (thm2Vertices_mem 0).2, fun i hi => ?_, fun i hi => by simp at hi⟩
    rw [Finset.mem_singleton] at hi; subst hi; rfl
  rw [fixFace_eq_cubeFace hne]
  have h0 : fixZero thm2Polytope thm2Face = {2, 3} := by
    ext i
    simp only [mem_fixZero, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hfix
      have hv1 : thm2Vertices 1 ∈ thm2Polytope ∩ thm2Face ∩ binaryPoints (Fin 4) := by
        refine ⟨⟨(thm2Vertices_mem 1).1, ?_⟩, (thm2Vertices_mem 1).2⟩
        refine ⟨binaryPoints_subset_Cube _ (thm2Vertices_mem 1).2, fun j hj => ?_, fun j hj => by simp at hj⟩
        rw [Finset.mem_singleton] at hj; subst hj; rfl
      have h1 := hfix (thm2Vertices 1) hv1
      fin_cases i
      · simp [thm2Vertices] at h1
      · simp [thm2Vertices] at h1
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl) x hx
      · obtain ⟨_, _, hx2, _, _, _, hx6, hx7⟩ := mem_thm2Polytope_iff.mp hx.1.1
        have hx3 : x 3 = 0 := hx.1.2.2.1 3 (Finset.mem_singleton_self 3)
        linarith
      · exact hx.1.2.2.1 3 (Finset.mem_singleton_self 3)
  have h1 : fixOne thm2Polytope thm2Face = ∅ := by
    ext i
    simp only [mem_fixOne, Finset.notMem_empty, iff_false]
    intro hfix
    have hv0 : thm2Vertices 0 ∈ thm2Polytope ∩ thm2Face ∩ binaryPoints (Fin 4) := by
      refine ⟨⟨(thm2Vertices_mem 0).1, ?_⟩, (thm2Vertices_mem 0).2⟩
      refine ⟨binaryPoints_subset_Cube _ (thm2Vertices_mem 0).2, fun j hj => ?_, fun j hj => by simp at hj⟩
      rw [Finset.mem_singleton] at hj; subst hj; rfl
    have h0' := hfix (thm2Vertices 0) hv0
    fin_cases i <;> simp [thm2Vertices] at h0'
  rw [h0, h1]

/-- Sequential fixing of `thm2Constraints` at `thm2Face` makes zero progress (`SeqFix = thm2Face`). -/
theorem thm2_seq_fix :
    SeqFix (fun r => singleConstraintPolytope (thm2Constraints r)) thm2Face = thm2Face := by
  refine relSeqFix_eq_self_of_all_fixed thm2Face_isCubeFace fun r => ?_
  let Pr := singleConstraintPolytope (thm2Constraints r)
  have hne : (Pr ∩ thm2Face ∩ binaryPoints (Fin 4)).Nonempty := by
    let z : Fin 4 → ℚ := ![0, 0, 0, 0]
    have hz_bin : z ∈ binaryPoints (Fin 4) := fun i => by fin_cases i <;> simp [z]
    have hz_F : z ∈ thm2Face := ⟨binaryPoints_subset_Cube _ hz_bin,
      fun i hi => by rw [Finset.mem_singleton] at hi; subst hi; rfl, fun i hi => by simp at hi⟩
    have hz_P : z ∈ Pr := ⟨hz_F.1, by
      fin_cases r <;> simp [thm2Constraints, dotQ_fin4, z]⟩
    exact ⟨z, ⟨hz_P, hz_F⟩, hz_bin⟩
  rw [relSeqStep, Set.inter_univ, fixFace_eq_cubeFace hne]
  -- Helper proving `x ∈ Pr ∩ thm2Face ∩ binaryPoints (Fin 4)` for concrete vectors.
  have hmem_of : ∀ x : Fin 4 → ℚ, x ∈ binaryPoints (Fin 4) → x 3 = 0 →
      dotQ (thm2Constraints r).coeff x ≤ (thm2Constraints r).rhs →
      x ∈ Pr ∩ thm2Face ∩ binaryPoints (Fin 4) := by
    intro x hxbin hx3 hdot
    have hxF : x ∈ thm2Face := ⟨binaryPoints_subset_Cube _ hxbin,
      fun i hi => by rw [Finset.mem_singleton] at hi; subst hi; exact hx3,
      fun i hi => by simp at hi⟩
    exact ⟨⟨⟨hxF.1, hdot⟩, hxF⟩, hxbin⟩
  -- For `i ∈ {0, 1, 2}`, show both `x i = 0` and `x i = 1` occur in `Pr ∩ thm2Face ∩ {0,1}^4`.
  have hfree : ∀ i : Fin 4, i ≠ 3 →
      (∃ x ∈ Pr ∩ thm2Face ∩ binaryPoints (Fin 4), x i = 0) ∧
      (∃ x ∈ Pr ∩ thm2Face ∩ binaryPoints (Fin 4), x i = 1) := by
    intro i hi3
    refine ⟨⟨![0, 0, 0, 0], hmem_of ![0, 0, 0, 0] (fun j => by fin_cases j <;> simp) rfl
      (by fin_cases r <;> simp [thm2Constraints, dotQ_fin4]), by fin_cases i <;> simp at hi3 ⊢⟩, ?_⟩
    fin_cases i
    · refine ⟨![1, 1, 0, 0], hmem_of ![1, 1, 0, 0] (fun j => by fin_cases j <;> simp) rfl ?_, rfl⟩
      fin_cases r <;> dsimp <;> simp [thm2Constraints, dotQ_fin4]
    · refine ⟨![1, 1, 0, 0], hmem_of ![1, 1, 0, 0] (fun j => by fin_cases j <;> simp) rfl ?_, rfl⟩
      fin_cases r <;> dsimp <;> simp [thm2Constraints, dotQ_fin4]
    · by_cases hr7 : r = 7
      · subst hr7
        refine ⟨![0, 1, 1, 0], hmem_of ![0, 1, 1, 0] (fun j => by fin_cases j <;> simp) rfl ?_, rfl⟩
        simp [thm2Constraints, dotQ_fin4]
      · refine ⟨![1, 0, 1, 0], hmem_of ![1, 0, 1, 0] (fun j => by fin_cases j <;> simp) rfl ?_, rfl⟩
        fin_cases r <;> dsimp at hr7 ⊢ <;> simp [thm2Constraints, dotQ_fin4] at hr7 ⊢
    · exact False.elim (hi3 rfl)
  have h0 : fixZero Pr thm2Face = {3} := by
    ext i
    simp only [mem_fixZero, Finset.mem_singleton]
    constructor
    · intro hfix
      by_contra hi3
      obtain ⟨_, x1, hx1mem, hx1⟩ := hfree i hi3
      have h0' := hfix x1 hx1mem
      linarith
    · intro hi3 x hx
      subst hi3
      exact hx.1.2.2.1 3 (Finset.mem_singleton_self 3)
  have h1 : fixOne Pr thm2Face = ∅ := by
    ext i
    simp only [mem_fixOne, Finset.notMem_empty, iff_false]
    intro hfix
    by_cases hi3 : i = 3
    · subst hi3
      rcases hne with ⟨w, hw⟩
      have hw0 := hw.1.2.2.1 3 (Finset.mem_singleton_self 3)
      have hw1 := hfix w hw
      linarith
    · obtain ⟨⟨x0, hx0mem, hx0⟩, _⟩ := hfree i hi3
      have h1' := hfix x0 hx0mem
      linarith
  rw [h0, h1]
  rfl

/-- **Theorem 2 (Kaibel–Peinhardt–Pfetsch 2011, p. 7):** `thm2Polytope` is a full-dimensional
`4`-dimensional `0/1`-polytope (`8` exact vertices) all `8` of whose defining inequalities are
facet-defining, yet sequential fixing strictly fails to match simultaneous fixing at `x₄ = 0`:
`Fix_F(P) ⊂neq Fix_F(Ax ≤ b)`. -/
theorem kaibelPP11_thm2_seq_lt_sim :
    thm2Polytope = convexHull ℚ (Set.range thm2Vertices) ∧
    thm2Polytope ∩ binaryPoints (Fin 4) = Set.range thm2Vertices ∧
    polyDim thm2Polytope = 4 ∧
    (∀ r : Fin 8, IsFacet thm2Polytope (thm2Constraints r)) ∧
    FixFace thm2Polytope thm2Face ⊂
      SeqFix (fun r => singleConstraintPolytope (thm2Constraints r)) thm2Face ∧
    FixFace thm2Polytope thm2Face = cubeFace ({2, 3} : Finset (Fin 4)) ∅ ∧
    SeqFix (fun r => singleConstraintPolytope (thm2Constraints r)) thm2Face =
      cubeFace ({3} : Finset (Fin 4)) ∅ := by
  refine ⟨thm2Polytope_eq_convexHull_vertices, thm2Polytope_binaryPoints,
    thm2Polytope_dim_eq_four, thm2Constraints_all_facets, ?_, thm2_sim_fix, thm2_seq_fix⟩
  rw [thm2_sim_fix, thm2_seq_fix]
  refine ⟨(cubeFace_subset_iff (Finset.disjoint_empty_right _)).mpr
      ⟨by decide, Finset.Subset.refl _⟩, ?_⟩
  intro hsup
  have hsub := (cubeFace_subset_iff (Finset.disjoint_empty_right _)).mp hsup
  have h2 : (2 : Fin 4) ∈ ({3} : Finset (Fin 4)) := hsub.1 (by decide)
  revert h2; decide

end Theorem2Separation

end PNP.KaibelPP11FixingGeometryCore
