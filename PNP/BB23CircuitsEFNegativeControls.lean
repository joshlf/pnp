/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BB23CircuitInheritanceTheorems
import PNP.BB23PointedAndFixedDirectionTheorems

/-!
# Negative Controls for Polyhedral Circuits in Extended Formulations

This file formalizes five constructive negative controls complementing the positive
and negative theorems in `PNP.BB23CircuitInheritanceTheorems` and
`PNP.BB23PointedAndFixedDirectionTheorems`:

1. **Literal projection `Π'_{4,7}` and its seven-facet H-representation**: shows
   explicitly that `Π'_{4,7}(Δ_7)` satisfies the seven-facet description
   `x ≥ 0`, `x₂ ≤ x₀ + x₁`, `x₂ + x₃ ≤ 1`, `x₀ + x₁ - x₂ + x₃ ≤ 1`, refutes an
   incomplete eight-inequality candidate at `(1/2, 1/2, 1, 1)`, and establishes
   direct non-inheritance `![0, 0, 1, 1] ∈ C(Π'_{4,7}(Δ_7)) \ Π'_{4,7}(C(Δ_7))`.
2. **Non-pointed half-space lineality witness**: `S_half` (`0 ≤ x₀` in `ℚ²`) has a
   circuit `![0, 1]` that is not an edge direction, proving pointedness cannot be
   dropped from the pointed fixed-direction and full-inheritance characterizations.
3. **Redundant inequality spurious circuit**: adding redundant `x₀ + x₁ ≤ 2` to the
   unit square `[0, 1]²` creates a system circuit `![1, -1]` that is not a polyhedral
   circuit of `[0, 1]²`, showing minimality cannot be dropped.
4. **Unbounded disjunctive and vertex-hull separation**: constructs an unbounded
   disjunctive witness where homogenized union contains `(1, 0)` outside
   `conv(P₀ ∪ P₁)`, and shows on an unbounded polyhedron that `![1, -1]` is an edge
   direction of `conv(V(P))` while not an edge direction of `P`.
5. **Parameter degeneracy (`α = 0`) and sharp dimension threshold (`2` vs. `3`)**:
   shows the `α = 0` linear projection collapses `[0, 1]⁴` to dimension at most `2`
   (below `4 - 1 = 3`), and contrasts `d ≤ 2` full inheritance with `d = 3` failure.
-/

namespace PNP.BB23CircuitsEFNegativeControls

open scoped Matrix
open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.BB23HomogenizationAndBalasCore
open PNP.BB23NonInheritanceConstructionsCore
open PNP.BB23ParametricAndDisjointConstructionsCore
open PNP.BB23CircuitInheritanceTheorems
open PNP.BB23PointedAndFixedDirectionTheorems

/-- Projection matrix `Π'_{4,7} : ℚ^{4 × 7}` mapping the seven-dimensional unit
simplex to a four-dimensional polytope with non-inherited circuit `![0, 0, 1, 1]`. -/
def piPrime47Matrix : Matrix (Fin 4) (Fin 7) ℚ :=
  Matrix.of ![
    ![1, 1, 2, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 2, 0],
    ![0, 1, 1, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1]
  ]

/-- Linear projection `Π'_{4,7} : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)` induced by
`piPrime47Matrix`. -/
noncomputable def piPrime47LM : (Fin 7 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  piPrime47Matrix.mulVecLin

/-- Minimal seven-facet linear system `piPrime47Sys : LinSys 0 7 4` for the image
`Π'_{4,7}(unitSimplex 7)`, given by `x ≥ 0`, `x₂ ≤ x₀ + x₁`, `x₂ + x₃ ≤ 1`, and
`x₀ + x₁ - x₂ + x₃ ≤ 1`. -/
def piPrime47Sys : LinSys 0 7 4 :=
  ⟨0, 0, Matrix.of ![
    ![-1, 0, 0, 0],
    ![0, -1, 0, 0],
    ![0, 0, -1, 0],
    ![0, 0, 0, -1],
    ![-1, -1, 1, 0],
    ![0, 0, 1, 1],
    ![1, 1, -1, 1]
  ], ![0, 0, 0, 0, 0, 1, 1]⟩

private lemma piPrime47LM_apply (z : Fin 7 → ℚ) :
    piPrime47LM z 0 = z 0 + z 1 + 2 * z 2 ∧
    piPrime47LM z 1 = z 3 + z 4 + 2 * z 5 ∧
    piPrime47LM z 2 = z 1 + z 2 + z 4 + z 5 ∧
    piPrime47LM z 3 = z 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ∑ j : Fin 7, piPrime47Matrix 0 j * z j = _
    simp [piPrime47Matrix, Fin.sum_univ_succ]; ring
  · change ∑ j : Fin 7, piPrime47Matrix 1 j * z j = _
    simp [piPrime47Matrix, Fin.sum_univ_succ]; ring
  · change ∑ j : Fin 7, piPrime47Matrix 2 j * z j = _
    simp [piPrime47Matrix, Fin.sum_univ_succ]; ring
  · change ∑ j : Fin 7, piPrime47Matrix 3 j * z j = _
    simp [piPrime47Matrix, Fin.sum_univ_succ]

private lemma mem_piPrime47Sys_iff (y : Fin 4 → ℚ) :
    y ∈ piPrime47Sys.poly ↔
      0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 ∧
      y 2 ≤ y 0 + y 1 ∧ y 2 + y 3 ≤ 1 ∧ y 0 + y 1 - y 2 + y 3 ≤ 1 := by
  constructor
  · intro hy
    have h := fun i : Fin 7 => hy.2 i
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6
    simp [piPrime47Sys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    refine ⟨by ext i; exact Fin.elim0 i, fun i => ?_⟩
    fin_cases i <;>
      simp [piPrime47Sys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      all_goals linarith

/-- Exact image identity `Π'_{4,7} '' unitSimplex 7 = piPrime47Sys.poly`. -/
theorem piPrime47_image_eq :
    piPrime47LM '' unitSimplex 7 = piPrime47Sys.poly := by
  ext y
  rw [mem_piPrime47Sys_iff]
  constructor
  · rintro ⟨z, ⟨hz0, hzsum⟩, rfl⟩
    obtain ⟨hy0, hy1, hy2, hy3⟩ := piPrime47LM_apply z
    have hsum7 : ∑ j : Fin 7, z j =
        z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 := by
      simp [Fin.sum_univ_succ]; ring
    have hnn := fun i : Fin 7 => hz0 i
    have hle := hsum7 ▸ hzsum
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (have := hnn 0; have := hnn 1; have := hnn 2; have := hnn 3
       have := hnn 4; have := hnn 5; have := hnn 6; linarith)
  · rintro ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
    by_cases hsum : y 0 + y 1 + y 3 ≤ 1
    · let z1 : ℚ := min (y 0) (y 2)
      let z4 : ℚ := y 2 - z1
      let z : Fin 7 → ℚ := ![y 0 - z1, z1, 0, y 1 - z4, z4, 0, y 3]
      have hz1_nn : 0 ≤ z1 := le_min hy0 hy2
      have hz1_le0 : z1 ≤ y 0 := min_le_left _ _
      have hz1_le2 : z1 ≤ y 2 := min_le_right _ _
      have hz4_nn : 0 ≤ z4 := sub_nonneg.mpr hz1_le2
      have hz4_le1 : z4 ≤ y 1 := by
        dsimp [z4, z1]
        rcases le_total (y 0) (y 2) with h02 | h20
        · rw [min_eq_left h02]; linarith
        · rw [min_eq_right h20]; linarith
      refine ⟨z, ⟨fun i => by fin_cases i <;> simp [z] <;> all_goals linarith, ?_⟩, ?_⟩
      · simp [z, Fin.sum_univ_succ]
        dsimp [z4]
        linarith
      · ext i
        obtain ⟨ha0, ha1, ha2, ha3⟩ := piPrime47LM_apply z
        fin_cases i
        · simp [ha0, z]
        · simp [ha1, z]
        · simp [ha2, z]; dsimp [z4]; ring
        · simp [ha3, z]
    · let t : ℚ := y 0 + y 1 + y 3 - 1
      have ht_pos : 0 < t := by linarith
      have ht_le_y2 : t ≤ y 2 := by dsimp [t]; linarith
      have h2t_le : 2 * t ≤ y 0 + y 1 := by dsimp [t]; linarith
      let z2 : ℚ := min (y 0 / 2) t
      let z5 : ℚ := t - z2
      have hz2_nn : 0 ≤ z2 := le_min (by linarith) ht_pos.le
      have h2z2_le : 2 * z2 ≤ y 0 := by have := min_le_left (y 0 / 2) t; linarith
      have hz2_le_t : z2 ≤ t := min_le_right _ _
      have hz5_nn : 0 ≤ z5 := sub_nonneg.mpr hz2_le_t
      have h2z5_le : 2 * z5 ≤ y 1 := by
        dsimp [z5, z2]
        rcases le_total (y 0 / 2) t with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      let a : ℚ := y 0 - 2 * z2
      let b : ℚ := y 1 - 2 * z5
      let u : ℚ := y 2 - t
      have ha_nn : 0 ≤ a := sub_nonneg.mpr h2z2_le
      have hb_nn : 0 ≤ b := sub_nonneg.mpr h2z5_le
      have hu_nn : 0 ≤ u := sub_nonneg.mpr ht_le_y2
      have hu_le_ab : u ≤ a + b := by
        dsimp [a, b, u, z5, t]
        linarith
      let z1 : ℚ := min a u
      let z4 : ℚ := u - z1
      have hz1_nn : 0 ≤ z1 := le_min ha_nn hu_nn
      have hz1_le_a : z1 ≤ a := min_le_left _ _
      have hz1_le_u : z1 ≤ u := min_le_right _ _
      have hz4_nn : 0 ≤ z4 := sub_nonneg.mpr hz1_le_u
      have hz4_le_b : z4 ≤ b := by
        dsimp [z4, z1]
        rcases le_total a u with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      let z : Fin 7 → ℚ := ![a - z1, z1, z2, b - z4, z4, z5, y 3]
      refine ⟨z, ⟨fun i => by fin_cases i <;> simp [z] <;> all_goals linarith, ?_⟩, ?_⟩
      · simp [z, Fin.sum_univ_succ]
        dsimp [a, b, u, z4, z5, t]
        linarith
      · ext i
        obtain ⟨ha0, ha1, ha2, ha3⟩ := piPrime47LM_apply z
        fin_cases i
        · simp [ha0, z]; dsimp [a]; ring
        · simp [ha1, z]; dsimp [b]; ring
        · simp [ha2, z]; dsimp [z4, z5, u]; ring
        · simp [ha3, z]

/-- Minimal H-representation certificate for `piPrime47Sys`: `IsMinimalDesc` holds,
`affDir = ⊤`, and `affDim = 4`. -/
theorem piPrime47_isMinimalDesc :
    IsMinimalDesc (piPrime47LM '' unitSimplex 7) piPrime47Sys ∧
      affDir (piPrime47LM '' unitSimplex 7) = ⊤ ∧
      affDim (piPrime47LM '' unitSimplex 7) = 4 := by
  rw [piPrime47_image_eq]
  let xstar : Fin 4 → ℚ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  let w : Fin 7 → Fin 4 → ℚ := ![
    ![0, 1 / 2, 1 / 4, 1 / 4],
    ![1 / 2, 0, 1 / 4, 1 / 4],
    ![1 / 4, 1 / 4, 0, 1 / 4],
    ![1 / 4, 1 / 4, 1 / 4, 0],
    ![1 / 8, 1 / 8, 1 / 4, 1 / 4],
    ![1 / 2, 1 / 2, 3 / 4, 1 / 4],
    ![1 / 2, 1 / 2, 1 / 4, 1 / 4]
  ]
  refine isMinimalDesc_of_fullDim_strict_witness piPrime47Sys xstar ?_ w ?_
  · intro r
    fin_cases r <;>
      (simp [piPrime47Sys, xstar, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; all_goals norm_num)
  · intro i
    refine ⟨?_, fun j hji => ?_⟩
    · fin_cases i <;>
        (simp [piPrime47Sys, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; all_goals norm_num)
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hji
        | (simp [piPrime47Sys, w, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; all_goals norm_num)

/-- **Negative Control 1 (`Π'_{4,7}` literal Lemma 11 refutation):**
1. The image `Π'_{4,7}(unitSimplex 7)` has the seven-facet minimal description
   `piPrime47Sys` with `affDim = 4`.
2. The point `(1/2, 1/2, 1, 1)` satisfies `x ≥ 0`, `x₂ ≤ 1`, `x₃ ≤ 1`, and
   `0 ≤ x₀ + x₁ - x₂ ≤ 1`, yet `∉ Π'_{4,7}(unitSimplex 7)` because `x₂ + x₃ = 2 > 1`.
3. Direct non-inheritance holds: `![0, 0, 1, 1]` is a circuit of `Π'_{4,7}(unitSimplex 7)`
   not lying in `Π'_{4,7}(C(unitSimplex 7))`. -/
theorem neg_ctrl_literal_lemma11_4_7 :
    affDim (piPrime47LM '' unitSimplex 7) = 4 ∧
    (let yBad : Fin 4 → ℚ := ![1 / 2, 1 / 2, 1, 1];
      (∀ i, 0 ≤ yBad i) ∧ yBad 2 ≤ 1 ∧ yBad 3 ≤ 1 ∧
        0 ≤ yBad 0 + yBad 1 - yBad 2 ∧ yBad 0 + yBad 1 - yBad 2 ≤ 1 ∧
        yBad ∉ piPrime47LM '' unitSimplex 7) ∧
    (let gBad : Fin 4 → ℚ := ![0, 0, 1, 1];
      IsPolyCircuit (piPrime47LM '' unitSimplex 7) gBad ∧
        gBad ∉ piPrime47LM '' {h | IsPolyCircuit (unitSimplex 7) h}) := by
  refine ⟨piPrime47_isMinimalDesc.2.2, ?_, ?_⟩
  · dsimp only
    refine ⟨fun i => by fin_cases i <;> norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, fun hy => ?_⟩
    rw [piPrime47_image_eq, mem_piPrime47Sys_iff] at hy
    norm_num at hy
  · dsimp only
    have hcirc : IsCircuit piPrime47Sys ![0, 0, 1, 1] := by
      refine ⟨by ext i; exact Fin.elim0 i, fun h => by
          have := congrFun h 2; norm_num at this,
        fun y _ hy0 hsub => ?_⟩
      have hsupp : supp (piPrime47Sys.B *ᵥ ![0, 0, 1, 1]) = {2, 3, 4, 5} := by
        ext r
        rw [mem_supp_iff]
        fin_cases r <;>
          simp [piPrime47Sys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      have h0 : y 0 = 0 := by
        have hr0 : (0 : Fin 7) ∉ supp (piPrime47Sys.B *ᵥ y) := fun h => by
          have := hsub h; rw [hsupp] at this; revert this; decide
        rw [mem_supp_iff, not_not] at hr0
        simp [piPrime47Sys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hr0
        linarith
      have h1 : y 1 = 0 := by
        have hr1 : (1 : Fin 7) ∉ supp (piPrime47Sys.B *ᵥ y) := fun h => by
          have := hsub h; rw [hsupp] at this; revert this; decide
        rw [mem_supp_iff, not_not] at hr1
        simp [piPrime47Sys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hr1
        linarith
      have h23 : y 2 = y 3 := by
        have hr6 : (6 : Fin 7) ∉ supp (piPrime47Sys.B *ᵥ y) := fun h => by
          have := hsub h; rw [hsupp] at this; revert this; decide
        rw [mem_supp_iff, not_not] at hr6
        simp [piPrime47Sys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hr6
        linarith
      have hy2_ne : y 2 ≠ 0 := by
        intro hy20
        apply hy0; ext i
        fin_cases i
        · exact h0
        · exact h1
        · dsimp; exact hy20
        · dsimp; rw [← h23]; exact hy20
      have hy_eq : y = y 2 • ![0, 0, 1, 1] := by
        ext i; fin_cases i <;> simp [h0, h1, h23]
      conv_lhs => rw [hy_eq, Matrix.mulVec_smul]
      exact supp_smul hy2_ne _
    refine ⟨(isPolyCircuit_iff_isCircuit piPrime47_isMinimalDesc.1 _).mpr hcirc, ?_⟩
    rintro ⟨h, hh, hh_eq⟩
    obtain ⟨p0, p1, p2, p3⟩ := piPrime47LM_apply h
    have hp0 : piPrime47LM h 0 = 0 := by rw [hh_eq]; rfl
    have hp1 : piPrime47LM h 1 = 0 := by rw [hh_eq]; rfl
    have hp2 : piPrime47LM h 2 = 1 := by rw [hh_eq]; rfl
    have hp3 : piPrime47LM h 3 = 1 := by rw [hh_eq]; rfl
    rw [hp0] at p0; rw [hp1] at p1; rw [hp2] at p2; rw [hp3] at p3
    rcases (unitSimplex_circuits (by omega : 1 ≤ 7) h).mp hh with
      ⟨i, c, _, rfl⟩ | ⟨i, j, c, hij, hc, rfl⟩
    · fin_cases i <;>
        (simp [stdBasis_apply, Fin.ext_iff] at p0 p1 p2
         all_goals linarith)
    · have h6 : (c • (stdBasis i - stdBasis j)) 6 = 1 := p3.symm
      have hi6 : i = 6 ∨ j = 6 := by
        by_contra hnot
        have hi' : (6 : Fin 7) ≠ i := by intro heq; exact hnot (Or.inl heq.symm)
        have hj' : (6 : Fin 7) ≠ j := by intro heq; exact hnot (Or.inr heq.symm)
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis_apply,
          ite_eq_right hi', ite_eq_right hj', sub_zero, mul_zero] at h6
        norm_num at h6
      rcases hi6 with rfl | rfl
      · have hc1 : c = 1 := by
          simp [stdBasis_apply, hij] at h6
          exact h6
        subst hc1
        fin_cases j <;>
          first
          | exact absurd rfl hij
          | simp [stdBasis_apply, Fin.ext_iff] at p0 p1
      · have hc1 : c = -1 := by
          simp [stdBasis_apply, hij.symm] at h6
          linarith
        subst hc1
        fin_cases i <;>
          first
          | exact absurd rfl hij
          | simp [stdBasis_apply, Fin.ext_iff] at p0 p1

/-- Minimal non-pointed linear system `S_half` for the half-plane
`{x : Fin 2 → ℚ | 0 ≤ x 0}`, whose lineality space contains `![0, 1]`. -/
def halfPlaneSys : LinSys 0 1 2 :=
  ⟨0, 0, Matrix.of ![ ![-1, 0] ], ![0]⟩

private lemma halfPlaneSys_isMinimalDesc :
    IsMinimalDesc halfPlaneSys.poly halfPlaneSys := by
  refine isMinimalDesc_of_fullDim_strict_witness halfPlaneSys ![1, 0] ?_ ![ ![0, 0] ] ?_ |>.1
  · intro r; fin_cases r
    simp [halfPlaneSys, Matrix.mulVec]
  · intro i; fin_cases i
    exact ⟨by simp [halfPlaneSys, Matrix.mulVec], fun j hji => absurd (Fin.ext (by omega)) hji⟩

/-- **Negative Control 2 (Pointedness is essential in Theorems 4 and 6):**
For `halfPlaneSys` (`0 ≤ x₀` in `ℚ²`):
1. `halfPlaneSys` is not pointed (`![0, 1]` lies in its lineality space).
2. `![0, 1]` is a minimal circuit of `halfPlaneSys.poly`.
3. `![0, 1]` is NOT an edge direction of `halfPlaneSys.poly` (`halfPlaneSys.poly` has no
   vertices and `![0, 1]` is not an extreme ray because `±![0, 1]` both lie in `recSet`). -/
theorem neg_ctrl_nonpointed_line :
    ¬ IsPointed halfPlaneSys ∧
      IsPolyCircuit halfPlaneSys.poly ![0, 1] ∧
      ¬ IsEdgeDir halfPlaneSys.poly ![0, 1] := by
  have hmem : ∀ x : Fin 2 → ℚ, x ∈ halfPlaneSys.poly ↔ 0 ≤ x 0 := fun x => by
    constructor
    · intro hx
      have h0 := hx.2 0
      simp [halfPlaneSys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0
      linarith
    · intro hx
      refine ⟨by ext i; exact Fin.elim0 i, fun i => ?_⟩
      fin_cases i
      simp [halfPlaneSys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      linarith
  have hnp : ¬ IsPointed halfPlaneSys := by
    intro hpt
    have h0 := hpt ![0, 1] (by ext i; exact Fin.elim0 i) (by
      ext i; fin_cases i
      simp [halfPlaneSys, Matrix.mulVec, dotProduct])
    have := congrFun h0 1
    norm_num at this
  have hcirc : IsCircuit halfPlaneSys ![0, 1] := by
    refine ⟨by ext i; exact Fin.elim0 i, fun h => by
        have := congrFun h 1; norm_num at this,
      fun y _ hy0 hsub => ?_⟩
    have heq0 : supp (halfPlaneSys.B *ᵥ ![0, 1]) = ∅ := by
      ext r; fin_cases r
      simp [mem_supp_iff, halfPlaneSys]
    have hsub0 : supp (halfPlaneSys.B *ᵥ y) = ∅ :=
      Finset.subset_empty.mp (heq0 ▸ hsub)
    rw [heq0, hsub0]
  refine ⟨hnp, (isPolyCircuit_iff_isCircuit halfPlaneSys_isMinimalDesc _).mpr hcirc, ?_⟩
  rintro ⟨_, ⟨r, ⟨hr0, hr_rec, hr_ext⟩, c, hc0, heq⟩ | ⟨u, v, ⟨_, hu, _⟩, _⟩⟩
  · have hr_in : (-1 : ℚ) • r ∈ recSet halfPlaneSys.poly := fun x hx t ht => by
      have hx0 : 0 ≤ x 0 := (hmem x).mp hx
      have hr0_coord : r 0 = 0 := by
        have := congrFun heq 0
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hc0
      rw [hmem]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr0_coord, mul_zero, add_zero]
      exact hx0
    have hr2_in : (2 : ℚ) • r ∈ recSet halfPlaneSys.poly := fun x hx t ht => by
      rw [smul_smul, mul_comm t 2]
      exact hr_rec x hx (2 * t) (by linarith)
    obtain ⟨a1, a2, _, ha2, _, hy2⟩ := hr_ext ((2 : ℚ) • r) hr2_in ((-1 : ℚ) • r) hr_in
      (by ext i; simp [Pi.smul_apply]; ring)
    have hneg1 : (-1 : ℚ) = a2 := by
      by_contra hne
      apply hr0; ext i
      have hi := congrFun hy2 i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      have hmul : (a2 + 1) * r i = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by intro h; exact hne (by linarith))
    linarith
  · obtain ⟨hu_mem, _, hempty | ⟨c, δ, hle, hfv⟩⟩ := hu
    · have : u ∈ (∅ : Set (Fin 2 → ℚ)) := hempty ▸ rfl
      exact this
    · have hup : u + ![0, 1] ∈ halfPlaneSys.poly := by
        rw [hmem]; simpa using (hmem u).mp hu_mem
      have hdn : u + ![0, -1] ∈ halfPlaneSys.poly := by
        rw [hmem]; simpa using (hmem u).mp hu_mem
      have hu_eq : c ⬝ᵥ u = δ := by
        have : u ∈ {x | x ∈ halfPlaneSys.poly ∧ c ⬝ᵥ x = δ} := hfv ▸ rfl
        exact this.2
      have hc1_le := hle _ hup
      have hc1_ge := hle _ hdn
      have hc1 : c 1 = 0 := by
        simp [dotProduct, Fin.sum_univ_succ] at hu_eq hc1_le hc1_ge
        linarith
      have hup_face : u + ![0, 1] ∈ {x | x ∈ halfPlaneSys.poly ∧ c ⬝ᵥ x = δ} := by
        refine ⟨hup, ?_⟩
        simp [dotProduct, Fin.sum_univ_succ, hc1] at hu_eq ⊢
        exact hu_eq
      rw [← hfv] at hup_face
      have := congrFun (Set.mem_singleton_iff.mp hup_face) 1
      norm_num at this

/-- Redundant linear system for `[0, 1]²` appending `x₀ + x₁ ≤ 2`. -/
def redundantSquareSys : LinSys 0 5 2 :=
  ⟨0, 0, Matrix.of ![
    ![-1, 0],
    ![0, -1],
    ![1, 0],
    ![0, 1],
    ![1, 1]
  ], ![0, 0, 1, 1, 2]⟩

/-- **Negative Control 3 (Minimal description is essential):**
Adding the single redundant inequality `x₀ + x₁ ≤ 2` to `[0, 1]²` preserves the
feasible set (`redundantSquareSys.poly = hypercube 2`) while creating the spurious
system circuit `![1, -1]`, which is NOT a polyhedral circuit of `hypercube 2`. -/
theorem neg_ctrl_redundant_ineq_spurious_circuit :
    redundantSquareSys.poly = hypercube 2 ∧
      IsCircuit redundantSquareSys ![1, -1] ∧
      ¬ IsPolyCircuit (hypercube 2) ![1, -1] := by
  have hpoly : redundantSquareSys.poly = hypercube 2 := by
    ext x
    constructor
    · intro hx i
      have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2; have h3 := hx.2 3
      simp [redundantSquareSys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
      fin_cases i <;> (dsimp; exact ⟨by linarith, by linarith⟩)
    · intro hx
      refine ⟨by ext i; exact Fin.elim0 i, fun i => ?_⟩
      have hx0 := hx 0; have hx1 := hx 1
      fin_cases i <;>
        (simp [redundantSquareSys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; all_goals linarith)
  refine ⟨hpoly, ?_, ?_⟩
  · refine ⟨by ext i; exact Fin.elim0 i, fun h => by
        have := congrFun h 0; norm_num at this,
      fun y _ hy0 hsub => ?_⟩
    have hsupp : supp (redundantSquareSys.B *ᵥ ![1, -1]) = {0, 1, 2, 3} := by
      ext r; rw [mem_supp_iff]
      fin_cases r <;>
        simp [redundantSquareSys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hr4 : (4 : Fin 5) ∉ supp (redundantSquareSys.B *ᵥ y) := fun h => by
      have := hsub h; rw [hsupp] at this; revert this; decide
    rw [mem_supp_iff, not_not] at hr4
    simp [redundantSquareSys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hr4
    have hy0_ne : y 0 ≠ 0 := by
      intro hy00; apply hy0; ext i
      fin_cases i <;> [exact hy00; (dsimp; linarith)]
    have hy_eq : y = y 0 • ![1, -1] := by
      ext i; fin_cases i <;> [simp; (dsimp; simp; linarith)]
    conv_lhs => rw [hy_eq, Matrix.mulVec_smul]
    exact supp_smul hy0_ne _
  · intro hc
    obtain ⟨i, c, _, hi⟩ := (hypercube_circuits 2 ![1, -1]).mp hc
    have h0 := congrFun hi 0
    have h1 := congrFun hi 1
    fin_cases i <;>
      (dsimp at h0 h1
       simp [stdBasis_apply] at h0 h1)

/-- Linear system for `P₀ := {![0, 0]}` padded to `(p, q) = (0, 4)` for `balasSys`. -/
def balasOriginSys : LinSys 0 4 2 :=
  ⟨0, 0, Matrix.of ![ ![-1, 0], ![1, 0], ![0, -1], ![0, 1] ], ![0, 0, 0, 0]⟩

/-- Linear system for the unbounded ray `P₁ := {x | 0 ≤ x 0 ∧ x 1 = 1}`. -/
def balasRaySys : LinSys 0 4 2 :=
  ⟨0, 0, Matrix.of ![ ![-1, 0], ![0, -1], ![0, 1], ![0, 0] ], ![0, -1, 1, 1]⟩

/-- Unbounded `ℚ²` polyhedron `conv{(0,0), (1,0), (0,1)} + cone{(1,1)}` given by
`0 ≤ x₀`, `0 ≤ x₁`, `x₀ - x₁ ≤ 1`, and `x₁ - x₀ ≤ 1`. -/
def unboundedWedge : Set (Fin 2 → ℚ) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 - x 1 ≤ 1 ∧ x 1 - x 0 ≤ 1}

/-- Bounded vertex hull `conv{![0, 0], ![1, 0], ![0, 1]}` of `unboundedWedge`. -/
noncomputable def unboundedWedgeVConv : Set (Fin 2 → ℚ) :=
  convexHull ℚ {![0, 0], ![1, 0], ![0, 1]}

/-- **Negative Control 4 (Compactness in Balas & unbounded vertex-hull separation):**
1. For `P₀ = {0}` and `P₁ = {x | 0 ≤ x₀ ∧ x₁ = 1}`, `![1, 0]` belongs to the projection
   `balasX '' balasPoly ![balasOriginSys, balasRaySys]` yet NOT to `convexHull ℚ (P₀ ∪ P₁)`.
2. On `unboundedWedge = conv{(0,0), (1,0), (0,1)} + cone{(1,1)}`, `![1, -1]` is an edge
   direction of `conv(V(unboundedWedge))` while NOT an edge direction of `unboundedWedge`. -/
theorem neg_ctrl_unbounded_balas_repair :
    (let S : Fin 2 → LinSys 0 4 2 := ![balasOriginSys, balasRaySys];
      ![1, 0] ∈ balasX '' balasPoly S ∧
        ![1, 0] ∉ convexHull ℚ ((S 0).poly ∪ (S 1).poly)) ∧
    (IsEdgeDir unboundedWedgeVConv ![1, -1] ∧
      ¬ IsEdgeDir unboundedWedge ![1, -1]) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let S : Fin 2 → LinSys 0 4 2 := ![balasOriginSys, balasRaySys]
    let z := balasVec (![1, 0] : Fin 2 → ℚ) ![ ![0, 0], ![1, 0] ] ![1, 0]
    refine ⟨⟨z, ⟨?_, ?_, ?_, ?_, ?_⟩, balasX_balasVec _ _ _⟩, ?_⟩
    · simp only [z, balasX_balasVec, balasY_balasVec, Fin.sum_univ_two]
      ext i; fin_cases i <;> simp
    · simp [z, balasLam_balasVec, Fin.sum_univ_two]
    · intro i; fin_cases i <;> simp [z, balasLam_balasVec]
    · intro i; ext r; exact Fin.elim0 r
    · intro i r
      simp only [z, balasY_balasVec, balasLam_balasVec]
      fin_cases i <;> fin_cases r <;>
        simp [balasOriginSys, balasRaySys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · have hsub : convexHull ℚ ((S 0).poly ∪ (S 1).poly) ⊆
          {x : Fin 2 → ℚ | 0 ≤ x 1 ∧ (x 1 = 0 → x 0 = 0)} := by
        refine convexHull_min ?_ ?_
        · rintro x (hx0 | hx1)
          · have h_1 := hx0.2 0; have h_2 := hx0.2 1
            have h_3 := hx0.2 2; have h_4 := hx0.2 3
            simp [S, balasOriginSys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h_1 h_2 h_3 h_4
            exact ⟨by linarith, fun _ => by linarith⟩
          · have h_2 := hx1.2 1; have h_3 := hx1.2 2
            simp [S, balasRaySys, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h_2 h_3
            exact ⟨by linarith, fun h0 => by linarith⟩
        · rw [convex_iff_forall_pos]
          rintro x hx y hy a b ha hb hab
          refine ⟨by dsimp; nlinarith [hx.1, hy.1], fun h1 => ?_⟩
          have h1' : a * x 1 + b * y 1 = 0 := by simpa using h1
          have hx10 : x 1 = 0 := by nlinarith [hx.1, hy.1, h1']
          have hy10 : y 1 = 0 := by nlinarith [hx.1, hy.1, h1']
          simp [hx.2 hx10, hy.2 hy10]
      intro hin
      have hbad := (hsub hin).2 rfl
      norm_num at hbad
  · let S2 : Set (Fin 2 → ℚ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}
    have hV_sub : unboundedWedgeVConv ⊆ S2 := by
      refine convexHull_min ?_ ?_
      · rintro x (rfl | rfl | rfl) <;> refine ⟨by norm_num, by norm_num, by norm_num⟩
      · rw [convex_iff_forall_pos]
        rintro x hx y hy a b ha hb hab
        exact ⟨by dsimp; nlinarith [hx.1, hy.1], by dsimp; nlinarith [hx.2.1, hy.2.1],
          by dsimp; nlinarith [hx.2.2, hy.2.2]⟩
    have hu_mem : (![1, 0] : Fin 2 → ℚ) ∈ unboundedWedgeVConv :=
      subset_convexHull ℚ _ (by simp)
    have hv_mem : (![0, 1] : Fin 2 → ℚ) ∈ unboundedWedgeVConv :=
      subset_convexHull ℚ _ (by simp)
    have hu_vtx : IsVertex unboundedWedgeVConv ![1, 0] := by
      refine ⟨hu_mem, fun _ hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; exact hu_mem,
        Or.inr ⟨![1, 0], 1, fun x hx => by
          have hs := hV_sub hx
          simp [dotProduct, Fin.sum_univ_succ]
          linarith [hs.1, hs.2.1, hs.2.2], ?_⟩⟩
      ext x; simp only [Set.mem_singleton_iff, Set.mem_sep_iff]
      constructor
      · rintro rfl; exact ⟨hu_mem, by simp [dotProduct, Fin.sum_univ_succ]⟩
      · rintro ⟨hx, hdot⟩
        have hs := hV_sub hx
        simp [dotProduct, Fin.sum_univ_succ] at hdot
        ext i; fin_cases i <;> [exact hdot; (simp; linarith [hs.2.1, hs.2.2])]
    have hv_vtx : IsVertex unboundedWedgeVConv ![0, 1] := by
      refine ⟨hv_mem, fun _ hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; exact hv_mem,
        Or.inr ⟨![0, 1], 1, fun x hx => by
          have hs := hV_sub hx
          simp [dotProduct, Fin.sum_univ_succ]
          linarith [hs.1, hs.2.1, hs.2.2], ?_⟩⟩
      ext x; simp only [Set.mem_singleton_iff, Set.mem_sep_iff]
      constructor
      · rintro rfl; exact ⟨hv_mem, by simp [dotProduct, Fin.sum_univ_succ]⟩
      · rintro ⟨hx, hdot⟩
        have hs := hV_sub hx
        simp [dotProduct, Fin.sum_univ_succ] at hdot
        ext i; fin_cases i <;> [(simp; linarith [hs.1, hs.2.2]); exact hdot]
    have he_face : IsFace unboundedWedgeVConv (convexHull ℚ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℚ))) := by
      refine ⟨convexHull_mono (by intro x hx; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢; tauto),
        Or.inr ⟨![1, 1], 1, fun x hx => by
          have hs := hV_sub hx
          simp [dotProduct, Fin.sum_univ_succ]
          linarith [hs.2.2], ?_⟩⟩
      ext x; simp only [Set.mem_sep_iff]
      constructor
      · intro hx
        have hdot : x 0 + x 1 = 1 := by
          have hsub1 : convexHull ℚ ({![1, 0], ![0, 1]} : Set (Fin 2 → ℚ)) ⊆
              {y | y 0 + y 1 = 1} := by
            refine convexHull_min ?_ ?_
            · rintro y (rfl | rfl) <;> norm_num
            · rw [convex_iff_forall_pos]; rintro y hy z hz a b _ _ hab
              change (a * y 0 + b * z 0) + (a * y 1 + b * z 1) = 1
              calc a * y 0 + b * z 0 + (a * y 1 + b * z 1)
                  = a * (y 0 + y 1) + b * (z 0 + z 1) := by ring
                _ = a * 1 + b * 1 := by rw [hy, hz]
                _ = 1 := by linarith
          exact hsub1 hx
        refine ⟨convexHull_mono (by intro y hy; simp only [Set.mem_insert_iff,
            Set.mem_singleton_iff] at hy ⊢; tauto) hx, ?_⟩
        simp [dotProduct, Fin.sum_univ_succ, hdot]
      · rintro ⟨hx, hdot⟩
        have hs := hV_sub hx
        simp [dotProduct, Fin.sum_univ_succ] at hdot
        have hx_comb : x = x 0 • (![1, 0] : Fin 2 → ℚ) + x 1 • (![0, 1] : Fin 2 → ℚ) := by
          ext i; fin_cases i <;> simp
        rw [hx_comb]
        exact convex_convexHull ℚ _ (subset_convexHull ℚ _ (by simp))
          (subset_convexHull ℚ _ (by simp)) hs.1 hs.2.1 hdot
    have hedge_v : IsEdgeDir unboundedWedgeVConv ![1, -1] := by
      refine ⟨fun h => by have := congrFun h 0; norm_num at this,
        Or.inr ⟨![1, 0], ![0, 1], ⟨fun h => by have := congrFun h 0; norm_num at this,
          hu_vtx, hv_vtx, he_face⟩, 1, one_ne_zero, ?_⟩⟩
      ext i; fin_cases i <;> norm_num
    refine ⟨hedge_v, ?_⟩
    rintro ⟨_, ⟨r, ⟨hr0, hr_rec, _⟩, c, hc0, heq⟩ | ⟨u, v, ⟨huv, hu, hv, hf⟩, c, hc0, heq⟩⟩
    · have hp_mem : (![0, 0] : Fin 2 → ℚ) ∈ unboundedWedge := by
        refine ⟨le_rfl, le_rfl, by norm_num, by norm_num⟩
      have hr1 := hr_rec 0 hp_mem 1 zero_le_one
      have hr2 := hr_rec 0 hp_mem 2 (by norm_num)
      have hc1 : r 0 - r 1 ≤ 1 := by simpa [unboundedWedge] using hr1.2.2.1
      have hc2 : 2 * r 0 - 2 * r 1 ≤ 1 := by simpa [unboundedWedge] using hr2.2.2.1
      have hc3 : r 1 - r 0 ≤ 1 := by simpa [unboundedWedge] using hr1.2.2.2
      have hsub1 : c * (r 0 - r 1) = 2 := by
        have h0 := congrFun heq 0; have h1 := congrFun heq 1
        simp at h0 h1
        linarith
      have hr_pos : 0 ≤ r 0 ∧ 0 ≤ r 1 := ⟨by simpa using hr1.1, by simpa using hr1.2.1⟩
      have hr_bal : r 0 = r 1 := by
        by_contra hne
        rcases lt_trichotomy (r 0) (r 1) with hlt | heq' | hgt
        · let t : ℚ := 2 / (r 1 - r 0)
          have hrt := hr_rec 0 hp_mem t (div_nonneg (by norm_num) (by linarith))
          have hbd := hrt.2.2.2
          simp only [zero_add, Pi.smul_apply, smul_eq_mul] at hbd
          have h2 : t * (r 1 - r 0) = 2 := by
            dsimp [t]; field_simp [sub_ne_zero.mpr hlt.ne']
          linarith
        · exact hne heq'
        · let t : ℚ := 2 / (r 0 - r 1)
          have hrt := hr_rec 0 hp_mem t (div_nonneg (by norm_num) (by linarith))
          have hbd := hrt.2.2.1
          simp only [zero_add, Pi.smul_apply, smul_eq_mul] at hbd
          have h2 : t * (r 0 - r 1) = 2 := by
            dsimp [t]; field_simp [sub_ne_zero.mpr hgt.ne']
          linarith
      rw [hr_bal, sub_self, mul_zero] at hsub1
      norm_num at hsub1
    · obtain ⟨hsub_f, hne_f | ⟨f, δ, hfle, hfeq⟩⟩ := hf
      · exact False.elim (Set.notMem_empty u (hne_f ▸ subset_convexHull ℚ _ (Set.mem_insert u {v})))
      · have huP : u ∈ unboundedWedge := hu.1
        have hvP : v ∈ unboundedWedge := hv.1
        have hfu : f ⬝ᵥ u = δ :=
          ((hfeq.symm ▸ subset_convexHull ℚ ({u, v} : Set (Fin 2 → ℚ)) (by simp)) :
            u ∈ {x ∈ unboundedWedge | f ⬝ᵥ x = δ}).2
        have hfv : f ⬝ᵥ v = δ :=
          ((hfeq.symm ▸ subset_convexHull ℚ ({u, v} : Set (Fin 2 → ℚ)) (by simp)) :
            v ∈ {x ∈ unboundedWedge | f ⬝ᵥ x = δ}).2
        have hf01 : f 0 = f 1 := by
          have h0 := congrFun heq 0; have h1 := congrFun heq 1
          simp at h0 h1
          have hdot0 : f 0 * (u 0 - v 0) + f 1 * (u 1 - v 1) = 0 := by
            have : f ⬝ᵥ u - f ⬝ᵥ v = 0 := by rw [hfu, hfv, sub_self]
            simp [dotProduct, Fin.sum_univ_succ] at this; linarith
          have hmul : (f 0 - f 1) = 0 := by
            have huv0 : c * (u 0 - v 0) = 1 := h0.symm
            have huv1 : c * (u 1 - v 1) = -1 := h1.symm
            have : (f 0 - f 1) = c * (f 0 * (u 0 - v 0) + f 1 * (u 1 - v 1)) := by
              calc f 0 - f 1 = f 0 * 1 + f 1 * (-1) := by ring
                _ = f 0 * (c * (u 0 - v 0)) + f 1 * (c * (u 1 - v 1)) := by rw [huv0, huv1]
                _ = c * (f 0 * (u 0 - v 0) + f 1 * (u 1 - v 1)) := by ring
            rw [hdot0, mul_zero] at this
            exact this
          linarith
        have hshift : ∀ t : ℚ, 0 ≤ t → u + ![t, t] ∈ unboundedWedge := fun t ht => by
          refine ⟨by dsimp; linarith [huP.1], by dsimp; linarith [huP.2.1],
            by dsimp; linarith [huP.2.2.1], by dsimp; linarith [huP.2.2.2]⟩
        have h1 : f ⬝ᵥ (u + ![1, 1]) ≤ δ := hfle _ (hshift 1 zero_le_one)
        have hf0_le : f 0 ≤ 0 := by
          rw [dotProduct_add, hfu] at h1
          simp [dotProduct, Fin.sum_univ_succ, hf01] at h1
          linarith
        by_cases hf00 : f 0 = 0
        · have hf_zero : f = 0 := by
            ext i; fin_cases i <;> [exact hf00; (dsimp; rw [← hf01, hf00])]
          have hδ0 : δ = 0 := by rw [← hfu, hf_zero, zero_dotProduct]
          let M : ℚ := max (u 0 + u 1) (v 0 + v 1) + 1
          have hM_nn : 0 ≤ M := by
            have := huP.1; have := huP.2.1
            have : 0 ≤ max (u 0 + u 1) (v 0 + v 1) := le_max_of_le_left (by linarith)
            linarith
          let pM : Fin 2 → ℚ := ![M, M]
          have hpM : pM ∈ unboundedWedge := ⟨hM_nn, hM_nn, by simp [pM], by simp [pM]⟩
          have hpM_face : pM ∈ convexHull ℚ ({u, v} : Set (Fin 2 → ℚ)) := by
            rw [hfeq]; exact ⟨hpM, by simp [hf_zero, hδ0]⟩
          have hsum_le : convexHull ℚ ({u, v} : Set (Fin 2 → ℚ)) ⊆
              {y | y 0 + y 1 ≤ max (u 0 + u 1) (v 0 + v 1)} := by
            refine convexHull_min ?_ ?_
            · intro y hy
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
              change y 0 + y 1 ≤ max (u 0 + u 1) (v 0 + v 1)
              rcases hy with rfl | rfl <;> [exact le_max_left _ _; exact le_max_right _ _]
            · rw [convex_iff_forall_pos]; rintro y hy z hz a b ha hb hab
              have hy' : a * (y 0 + y 1) ≤ a * max (u 0 + u 1) (v 0 + v 1) :=
                mul_le_mul_of_nonneg_left hy ha.le
              have hz' : b * (z 0 + z 1) ≤ b * max (u 0 + u 1) (v 0 + v 1) :=
                mul_le_mul_of_nonneg_left hz hb.le
              dsimp; nlinarith
          have hbd := hsum_le hpM_face
          dsimp [pM, M] at hbd
          linarith
        · have hf0_neg : f 0 < 0 := lt_of_le_of_ne hf0_le hf00
          have h0P : (0 : Fin 2 → ℚ) ∈ unboundedWedge := ⟨le_rfl, le_rfl, by norm_num, by norm_num⟩
          have hδ_nn : 0 ≤ δ := by have := hfle 0 h0P; simpa using this
          have hu_sum_nn : 0 ≤ u 0 + u 1 := add_nonneg huP.1 huP.2.1
          have hv_sum_nn : 0 ≤ v 0 + v 1 := add_nonneg hvP.1 hvP.2.1
          have hfu_eq : f ⬝ᵥ u = f 0 * (u 0 + u 1) := by
            simp [dotProduct, Fin.sum_univ_succ, hf01]; ring
          have hfv_eq : f ⬝ᵥ v = f 0 * (v 0 + v 1) := by
            simp [dotProduct, Fin.sum_univ_succ, hf01]; ring
          have hδ0 : δ = 0 := by nlinarith [hfu, hfu_eq]
          have hu01 : u 0 + u 1 = 0 := by
            have : f 0 * (u 0 + u 1) = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hf0_neg.ne
          have hv01 : v 0 + v 1 = 0 := by
            have : f 0 * (v 0 + v 1) = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hf0_neg.ne
          apply huv; ext i; fin_cases i <;>
            (dsimp; linarith [huP.1, huP.2.1, hvP.1, hvP.2.1])

/-- Degenerate `α = 0` specialization of the Theorem 5 projection matrix from `ℚ⁴` to `ℚ³`,
where row `2` equals `-(row 0 + row 1)` and collapses the image dimension. -/
noncomputable def piAlpha0LM : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  (Matrix.of ![
    ![0, 1, 0, 0],
    ![0, 0, 0, 1],
    ![0, -1, 0, -1]
  ]).mulVecLin

/-- **Negative Control 5 (`α = 0` dimension collapse and sharp `d = 2` vs. `d = 3` threshold):**
1. At `α = 0`, `piAlpha0LM '' hypercube 4` has `affDim ≤ 2 < 4 - 1 = 3`, explaining why
   Theorem 5 enforces `2 ≤ α`.
2. Sharp dimension threshold: for `affDim P ≤ 2` (`cor1_affDim_le_two`), every pointed
   extended formulation inherits all circuits of `P`, whereas at `affDim = 3`
   (`thm1_noninheritance_polytope_and_cone` at `n = 3, m = 4`), both a polytope (`polyP 3`)
   and a cone (`coneR 3`) have non-inherited circuits. -/
theorem neg_ctrl_alpha_zero_collapse_and_dim_threshold :
    affDim (piAlpha0LM '' hypercube 4) ≤ 2 ∧ affDim (piAlpha0LM '' hypercube 4) < 4 - 1 ∧
      (∀ {m n p q : ℕ} {P : Set (Fin n → ℚ)} {Q : Set (Fin m → ℚ)} {SQ : LinSys p q m}
        (π : (Fin m → ℚ) →ₗ[ℚ] Fin n → ℚ),
        IsMinimalDesc Q SQ → IsPointed SQ → Q.Nonempty → π '' Q = P →
          IsRationalPolyhedron P → (∃ v, IsVertex P v) → affDim P ≤ 2 →
          ∀ {g : Fin n → ℚ}, IsPolyCircuit P g → g ∈ π '' {h | IsPolyCircuit Q h}) ∧
      (affDim (polyP 3) = 3 ∧
        stdBasis ⟨2, by omega⟩ ∉ piNMLM 3 4 '' {h | IsPolyCircuit (unitSimplex 4) h} ∧
        IsPolyCircuit (polyP 3) (stdBasis ⟨2, by omega⟩) ∧
        affDim (coneR 3) = 3 ∧
        stdBasis ⟨2, by omega⟩ ∉ piNMLM 3 4 '' {h | IsPolyCircuit (orthantCone 4) h} ∧
        IsPolyCircuit (coneR 3) (stdBasis ⟨2, by omega⟩)) := by
  have hcol : affDim (piAlpha0LM '' hypercube 4) ≤ 2 := by
    let sumLF : (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun y => y 0 + y 1 + y 2
        map_add' := fun a b => by simp; ring
        map_smul' := fun r a => by simp; ring }
    have hdir_sub : affDir (piAlpha0LM '' hypercube 4) ≤ LinearMap.ker sumLF := by
      rw [affDir, Submodule.span_le]
      rintro _ ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, rfl⟩
      change sumLF (piAlpha0LM x - piAlpha0LM y) = 0
      rw [map_sub]
      have h0 : ∀ z : Fin 4 → ℚ, sumLF (piAlpha0LM z) = 0 := fun z => by
        dsimp [sumLF, piAlpha0LM]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
      rw [h0 x, h0 y, sub_self]
    have hker_dim : Module.finrank ℚ (LinearMap.ker sumLF) = 2 := by
      have hrank := LinearMap.finrank_range_add_finrank_ker sumLF
      have hsurj : LinearMap.range sumLF = ⊤ := eq_top_iff.mpr fun q _ =>
        ⟨![q, 0, 0], by simp [sumLF]⟩
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrank
      omega
    exact le_trans (Submodule.finrank_mono hdir_sub) hker_dim.le
  have ht := thm1_noninheritance_polytope_and_cone (n := 3) (m := 4) le_rfl (by omega)
  refine ⟨hcol, by omega,
    fun π hmin hpt hne himg hrat hv hdim g hg =>
      cor1_affDim_le_two π hmin hpt hne himg hrat hv hdim hg,
    ht.2.1.2.2.2.1, ht.2.1.2.2.2.2.2.2.1, ht.2.1.2.2.2.2.2.1,
    ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1⟩

end PNP.BB23CircuitsEFNegativeControls
