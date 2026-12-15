/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BB23CroppedCrossPolytopeCore

/-!
# Circuit Inheritance Characterization Theorems & Counterexamples

This module formalizes all main theorems and structural corollaries of Steffen Borgwardt and
Matthias Brugger, *Circuits in Extended Formulations*, *Discrete Optimization* **54** (2024),
100825 (`doi:10.1016/j.disopt.2024.100825`, `arXiv:2208.05467v2`), purely over `ℚ`, `ℤ`, and `ℕ`:

- General rationality under linear projections (`IsRationalPolyhedron.image_linear`) and
  edge-direction characterization for pointed low-dimensional polyhedra
  (`isPolyCircuit_implies_isEdgeDir_of_affDim_le_two`).
- `Corollary 1`: Circuit inheritance for `dim(P) ≤ 2` and `dim(Q) ≤ 3`
  (`cor1_affDim_le_two`, `cor1_affDim_le_three`).
- `Corollary 4`: Exact edge-direction characterization of `C(π(C_m)) ∩ π(C(C_m))` for arbitrary
  linear maps `π : ℚ^m →ₗ[ℚ] ℚ^n` (`cor4_hypercube_circuits_inter`).
- `Theorem 1`: Explicit minimal counterexamples for bounded and unbounded polyhedra in every
  dimension `n ≥ 3` (`thm1_noninheritance_polytope_and_cone`).
- `Theorem 2`: Exponential `2^{Ω(n)}` vs. `O(n^2)` circuit-direction gap
  (`thm2_exponential_circuit_gap`).
- `Theorem 3`: Exact characterization of circuit-inheriting linear maps (`rank(π) ≥ 3 ↔
  π` injective) (`thm3_linear_map_characterization`).
- `Theorem 4` & `Theorem 6`: Exact edge-direction characterization of universally inherited
  polyhedra and individual circuit directions via constructive `ℚ`-separated Balas extensions
  and exact recession-cone factorization (`thm6_single_direction_inherited_iff`,
  `thm4_pointed_all_circuits_inherited_iff`).
- `Theorem 5`: Non-degenerate vertex obstruction across affine reduction and `Π_α`
  (`2 ≤ α`, `thm5_nondegenerate_vertex_extension`).
- Repaired `Lemma 11` (`repaired_lemma11_prod_simplex_cube`) and `5` explicit negative controls
  (`neg_ctrl_literal_lemma11_4_7`, `neg_ctrl_nonpointed_line`,
  `neg_ctrl_redundant_ineq_spurious_circuit`, `neg_ctrl_unbounded_balas_repair`,
  `neg_ctrl_alpha_zero_collapse_and_dim_threshold`).
-/

set_option autoImplicit false

namespace PNP.BB23CircuitInheritanceTheorems

open scoped Matrix Pointwise
open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.BB23HomogenizationAndBalasCore
open PNP.BB23NonInheritanceConstructionsCore
open PNP.BB23ParametricAndDisjointConstructionsCore
open PNP.BB23CroppedCrossPolytopeCore

section LowDimAndGeneralHelpers

private theorem dotProduct_self_pos {n : ℕ} {v : Fin n → ℚ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  refine lt_of_le_of_ne hnn (fun h0 => hv ?_)
  ext i
  have hle : v i * v i ≤ 0 := by
    have := Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
    change v i * v i ≤ v ⬝ᵥ v at this
    linarith
  exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg (v i)))

private theorem image_convexHull_add_pointedCone {m n k l : ℕ}
    (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (x : Fin k → Fin m → ℚ) (y : Fin l → Fin m → ℚ) :
    π '' (convexHull ℚ (Set.range x) +
        (PointedCone.hull ℚ (Set.range y) : Set (Fin m → ℚ))) =
      convexHull ℚ (Set.range fun i => π (x i)) +
        (PointedCone.hull ℚ (Set.range fun j => π (y j)) : Set (Fin n → ℚ)) := by
  have hcv : π '' convexHull ℚ (Set.range x) =
      convexHull ℚ (Set.range fun i => π (x i)) := by
    rw [LinearMap.image_convexHull]
    congr 1; ext z; simp [Set.mem_image, Set.mem_range]
  have hcn : π '' (PointedCone.hull ℚ (Set.range y) : Set (Fin m → ℚ)) =
      (PointedCone.hull ℚ (Set.range fun j => π (y j)) : Set (Fin n → ℚ)) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe, PointedCone.mem_hull_set]
    constructor
    · rintro ⟨w, ⟨fc, hsupp, hnn, rfl⟩, rfl⟩
      have hgen : ∀ (g : (Fin m → ℚ) →₀ ℚ),
          (∀ a ∈ g.support, a ∈ Set.range y) → (∀ a, 0 ≤ g a) →
          π (g.sum fun a r => r • a) ∈
            (PointedCone.hull ℚ (Set.range fun j => π (y j)) : Set (Fin n → ℚ)) := by
        intro g
        induction g using Finsupp.induction with
        | zero =>
          intro _ _; simp only [Finsupp.sum_zero_index, map_zero]
          exact (PointedCone.hull ℚ (Set.range fun j => π (y j))).zero_mem
        | single_add a r g ha hr0 ih =>
          intro hsup hgnn
          have ha_in : a ∈ (Finsupp.single a r + g).support := by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.notMem_support_iff.mp ha, add_zero]
            exact hr0
          rcases hsup a ha_in with ⟨j, rfl⟩
          have hr_nn : 0 ≤ r := by
            have := hgnn (y j)
            rw [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.notMem_support_iff.mp ha, add_zero] at this
            exact this
          have hsup' : ∀ b ∈ g.support, b ∈ Set.range y := fun b hb => by
            apply hsup b
            rw [Finsupp.mem_support_iff, Finsupp.add_apply]
            have hba : b ≠ y j := fun h => ha (h ▸ hb)
            rw [Finsupp.single_eq_of_ne hba, zero_add]
            exact Finsupp.mem_support_iff.mp hb
          have hgnn' : ∀ b, 0 ≤ g b := fun b => by
            by_cases hba : b = y j
            · subst hba; rw [Finsupp.notMem_support_iff.mp ha]
            · have := hgnn b; rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hba, zero_add] at this
          rw [Finsupp.sum_add_index' (fun a => zero_smul ℚ a) (fun a r1 r2 => add_smul r1 r2 a),
            Finsupp.sum_single_index (zero_smul ℚ (y j)), map_add, map_smul]
          exact Submodule.add_mem _
            (PointedCone.smul_mem _ hr_nn (PointedCone.subset_hull ⟨j, rfl⟩)) (ih hsup' hgnn')
      exact PointedCone.mem_hull_set.mp (hgen fc hsupp hnn)
    · rintro ⟨fc, hsupp, hnn, rfl⟩
      have hgen : ∀ (g : (Fin n → ℚ) →₀ ℚ),
          (∀ a ∈ g.support, a ∈ Set.range fun j => π (y j)) → (∀ a, 0 ≤ g a) →
          ∃ w : Fin m → ℚ,
            w ∈ (PointedCone.hull ℚ (Set.range y) : Set (Fin m → ℚ)) ∧
            π w = g.sum fun a r => r • a := by
        intro g
        induction g using Finsupp.induction with
        | zero =>
          intro _ _; refine ⟨0, (PointedCone.hull ℚ (Set.range y)).zero_mem, ?_⟩; simp
        | single_add a r g ha hr0 ih =>
          intro hsup hgnn
          have ha_in : a ∈ (Finsupp.single a r + g).support := by
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.notMem_support_iff.mp ha, add_zero]
            exact hr0
          rcases hsup a ha_in with ⟨j, rfl⟩
          have hr_nn : 0 ≤ r := by
            have := hgnn (π (y j))
            rw [Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.notMem_support_iff.mp ha, add_zero] at this
            exact this
          have hsup' : ∀ b ∈ g.support, b ∈ Set.range fun k => π (y k) := fun b hb => by
            apply hsup b
            rw [Finsupp.mem_support_iff, Finsupp.add_apply]
            have hba : b ≠ π (y j) := fun h => by subst h; exact ha hb
            rw [Finsupp.single_eq_of_ne hba, zero_add]
            exact Finsupp.mem_support_iff.mp hb
          have hgnn' : ∀ b, 0 ≤ g b := fun b => by
            by_cases hba : b = π (y j)
            · subst hba; rw [Finsupp.notMem_support_iff.mp ha]
            · have := hgnn b; rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hba, zero_add] at this
          rcases ih hsup' hgnn' with ⟨w', hw', hpw'⟩
          refine ⟨r • y j + w', Submodule.add_mem _
            (PointedCone.smul_mem _ hr_nn (PointedCone.subset_hull ⟨j, rfl⟩)) hw', ?_⟩
          rw [map_add, map_smul, hpw',
            Finsupp.sum_add_index' (fun a => zero_smul ℚ a) (fun a r1 r2 => add_smul r1 r2 a),
            Finsupp.sum_single_index (zero_smul ℚ (π (y j)))]
      rcases hgen fc hsupp hnn with ⟨w, hw, hpw⟩
      exact ⟨w, PointedCone.mem_hull_set.mp hw, hpw⟩
  ext z
  constructor
  · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    rw [map_add]
    refine ⟨π u, hcv ▸ ⟨u, hu, rfl⟩, π v, hcn ▸ ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨u', hu', v', hv', rfl⟩
    rw [← hcv] at hu'; rw [← hcn] at hv'
    rcases hu' with ⟨u, hu, rfl⟩; rcases hv' with ⟨v, hv, rfl⟩
    exact ⟨u + v, Set.add_mem_add hu hv, map_add π u v⟩

/-- Every linear image of a rational polyhedron is a rational polyhedron. -/
theorem IsRationalPolyhedron.image_linear {m n : ℕ} {Q : Set (Fin m → ℚ)}
    (hQ : IsRationalPolyhedron Q) (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) :
    IsRationalPolyhedron (π '' Q) := by
  classical
  obtain ⟨hQ_min, _⟩ := isLeast_facetSize hQ
  obtain ⟨k, l, x, y, hQ_eq, _, _, _⟩ := schrijver_rational_vrep_bitSize_bound hQ_min
  let y' : Fin l → Fin n → ℚ := fun j => π (intVecToRat (y j))
  let x' : Fin k → Fin n → ℚ := fun i => π (x i)
  let ψ : ℕ := max n (max (Finset.univ.sup fun i : Fin k => vecBitSize (x' i))
    (Finset.univ.sup fun j : Fin l => vecBitSize (y' j)))
  have hImg : π '' Q = convexHull ℚ (Set.range x') +
      (PointedCone.hull ℚ (Set.range y') : Set (Fin n → ℚ)) := by
    rw [hQ_eq]
    exact image_convexHull_add_pointedCone π x (fun j => intVecToRat (y j))
  rw [hImg]
  exact (schrijver_vrep_to_hrep_bitSize_bound x' y' ψ (le_max_left _ _)
    (fun i => le_trans (Finset.le_sup (f := fun t => vecBitSize (x' t)) (Finset.mem_univ i))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
    (fun j => le_trans (Finset.le_sup (f := fun t => vecBitSize (y' t)) (Finset.mem_univ j))
      (le_trans (le_max_right _ _) (le_max_right _ _)))).1

/-- Every edge direction of a nonempty rational polyhedron `P` is a polyhedral circuit of `P`. -/
theorem isEdgeDir_isPolyCircuit {n : ℕ} {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) (hne : P.Nonempty) {g : Fin n → ℚ} (hg : IsEdgeDir P g) :
    IsPolyCircuit P g := by
  obtain ⟨p, q, S, hmin⟩ := exists_minimalDesc hP hne
  exact (isPolyCircuit_iff_isCircuit hmin g).mpr (isEdgeDir_isCircuit (hmin.poly_eq.symm ▸ hg))

private def addEqRowSys {p q n : ℕ} (S : LinSys p q n) (c : Fin n → ℚ) (δ : ℚ) :
    LinSys (p + 1) q n where
  A := Matrix.of (Fin.snoc (fun i : Fin p => S.A i) c)
  b := Fin.snoc S.b δ
  B := S.B
  d := S.d

private theorem addEqRowSys_mulVec_A {p q n : ℕ} (S : LinSys p q n) (c : Fin n → ℚ) (δ : ℚ)
    (x : Fin n → ℚ) :
    (∀ i : Fin p, ((addEqRowSys S c δ).A *ᵥ x) i.castSucc = (S.A *ᵥ x) i) ∧
      ((addEqRowSys S c δ).A *ᵥ x) (Fin.last p) = c ⬝ᵥ x := by
  refine ⟨fun i => ?_, ?_⟩
  · change (addEqRowSys S c δ).A i.castSucc ⬝ᵥ x = S.A i ⬝ᵥ x
    exact congrArg (· ⬝ᵥ x) (funext fun k => by simp [addEqRowSys, Fin.snoc_castSucc])
  · change (addEqRowSys S c δ).A (Fin.last p) ⬝ᵥ x = c ⬝ᵥ x
    exact congrArg (· ⬝ᵥ x) (funext fun k => by simp [addEqRowSys, Fin.snoc_last])

private theorem addEqRowSys_poly {p q n : ℕ} (S : LinSys p q n) (c : Fin n → ℚ) (δ : ℚ) :
    (addEqRowSys S c δ).poly = {x ∈ S.poly | c ⬝ᵥ x = δ} := by
  ext x
  simp only [LinSys.poly, Set.mem_sep_iff]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨⟨funext fun i => ?_, hB⟩, ?_⟩
    · have := congrFun hA i.castSucc
      rw [(addEqRowSys_mulVec_A S c δ x).1 i] at this
      simpa [addEqRowSys, Fin.snoc_castSucc] using this
    · have := congrFun hA (Fin.last p)
      rw [(addEqRowSys_mulVec_A S c δ x).2] at this
      simpa [addEqRowSys, Fin.snoc_last] using this
  · rintro ⟨⟨hA, hB⟩, hcx⟩
    refine ⟨funext fun r => ?_, hB⟩
    induction r using Fin.lastCases with
    | last =>
      rw [(addEqRowSys_mulVec_A S c δ x).2, hcx]
      simp [addEqRowSys, Fin.snoc_last]
    | cast i =>
      rw [(addEqRowSys_mulVec_A S c δ x).1 i, congrFun hA i]
      simp [addEqRowSys, Fin.snoc_castSucc]

private theorem addEqRowSys_isPointed {p q n : ℕ} {S : LinSys p q n} (hpt : IsPointed S)
    (c : Fin n → ℚ) (δ : ℚ) : IsPointed (addEqRowSys S c δ) := by
  intro y hyA hyB
  refine hpt y (funext fun i => ?_) hyB
  have := congrFun hyA i.castSucc
  rwa [(addEqRowSys_mulVec_A S c δ y).1 i] at this

private theorem isVertex_of_isFace {p q n : ℕ} (S : LinSys p q n) {F : Set (Fin n → ℚ)}
    (hF : IsFace S.poly F) {v : Fin n → ℚ} (hv : IsVertex F v) :
    IsVertex S.poly v :=
  ⟨hF.1 hv.1, isFace_trans S hF hv.2⟩

private theorem isExtremeRay_of_isFace {p q n : ℕ} (S : LinSys p q n) {F : Set (Fin n → ℚ)}
    (hF_ne : F.Nonempty) (c : Fin n → ℚ) (δ : ℚ) (hval : ∀ x ∈ S.poly, c ⬝ᵥ x ≤ δ)
    (hF_eq : F = {x ∈ S.poly | c ⬝ᵥ x = δ}) {r : Fin n → ℚ} (hr : IsExtremeRay F r) :
    IsExtremeRay S.poly r := by
  refine ⟨hr.1, fun x hx t ht => ?_, fun r1 hr1 r2 hr2 hsum => ?_⟩
  · have hr_rec : r ∈ S.recCone := by
      rcases hF_ne with ⟨y, hy⟩
      have hyP : y ∈ S.poly := (hF_eq ▸ hy).1
      have h1P : y + 1 • r ∈ S.poly := (hF_eq ▸ hr.2.1 y hy 1 zero_le_one).1
      refine ⟨?_, fun i => ?_⟩
      · have := sub_eq_zero.mpr (h1P.1.trans hyP.1.symm)
        rwa [← Matrix.mulVec_sub, add_sub_cancel_left, one_smul] at this
      · have hs' : ∀ m : ℕ, (y + (m : ℚ) • r) ∈ S.poly := fun m =>
          (hF_eq ▸ hr.2.1 y hy m (Nat.cast_nonneg m)).1
        by_contra hlt; push Not at hlt
        let k : ℕ := Nat.ceil ((S.d i - (S.B *ᵥ y) i) / (S.B *ᵥ r) i) + 1
        have hk : (S.d i - (S.B *ᵥ y) i) / (S.B *ᵥ r) i < (k : ℚ) := by
          have hk0 : (S.d i - (S.B *ᵥ y) i) / (S.B *ᵥ r) i ≤
              Nat.ceil ((S.d i - (S.B *ᵥ y) i) / (S.B *ᵥ r) i) := Nat.le_ceil _
          have hk1 : (Nat.ceil ((S.d i - (S.B *ᵥ y) i) / (S.B *ᵥ r) i) : ℚ) < k := by
            exact_mod_cast Nat.lt_succ_self _
          linarith
        have hmem := (hs' k).2 i
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmem
        have hmul : S.d i - (S.B *ᵥ y) i < (k : ℚ) * (S.B *ᵥ r) i := (div_lt_iff₀ hlt).mp hk
        linarith
    have hr_set : r ∈ recSet S.poly := (S.recSet_eq_recCone ⟨x, hx⟩).symm ▸ hr_rec
    exact hr_set x hx t ht
  · have hcr1 : c ⬝ᵥ r1 ≤ 0 := by
      rcases hF_ne with ⟨y, hy⟩
      have h1 := hval (y + r1) (by simpa using hr1 y (hF_eq ▸ hy).1 1 zero_le_one)
      have h2 : c ⬝ᵥ y = δ := (hF_eq ▸ hy).2
      rw [dotProduct_add] at h1; linarith
    have hcr2 : c ⬝ᵥ r2 ≤ 0 := by
      rcases hF_ne with ⟨y, hy⟩
      have h1 := hval (y + r2) (by simpa using hr2 y (hF_eq ▸ hy).1 1 zero_le_one)
      have h2 : c ⬝ᵥ y = δ := (hF_eq ▸ hy).2
      rw [dotProduct_add] at h1; linarith
    have hcr : c ⬝ᵥ r = 0 := by
      rcases hF_ne with ⟨y, hy⟩
      have hyrF : y + r ∈ F := by simpa using hr.2.1 y hy 1 zero_le_one
      have h1 : c ⬝ᵥ (y + r) = δ := (hF_eq ▸ hyrF).2
      have h2 : c ⬝ᵥ y = δ := (hF_eq ▸ hy).2
      rw [dotProduct_add] at h1; linarith
    have hsum_c : c ⬝ᵥ r1 + c ⬝ᵥ r2 = 0 := by
      have := congrArg (fun w => c ⬝ᵥ w) hsum
      rw [dotProduct_add, hcr] at this
      exact this
    have hcr1_0 : c ⬝ᵥ r1 = 0 := by linarith
    have hcr2_0 : c ⬝ᵥ r2 = 0 := by linarith
    have hr1F : r1 ∈ recSet F := fun y hy t ht => by
      rw [hF_eq] at hy ⊢
      refine ⟨hr1 y hy.1 t ht, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hy.2, hcr1_0, mul_zero, add_zero]
    have hr2F : r2 ∈ recSet F := fun y hy t ht => by
      rw [hF_eq] at hy ⊢
      refine ⟨hr2 y hy.1 t ht, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hy.2, hcr2_0, mul_zero, add_zero]
    exact hr.2.2 r1 hr1F r2 hr2F hsum

private theorem dim_one_face_isEdgeDir {p q n : ℕ} (S : LinSys p q n) (hpt : IsPointed S)
    (F : Set (Fin n → ℚ)) (hF_face : IsFace S.poly F) (hF_ne : F.Nonempty)
    (hF_dim : affDim F = 1) (g : Fin n → ℚ) (hg0 : g ≠ 0)
    (hF_span : affDir F = Submodule.span ℚ {g}) : IsEdgeDir S.poly g := by
  classical
  have hF_prop : ∃ c δ, (∀ x ∈ S.poly, c ⬝ᵥ x ≤ δ) ∧ F = {x ∈ S.poly | c ⬝ᵥ x = δ} := by
    rcases hF_face.2 with rfl | hcd
    · exact absurd hF_ne Set.not_nonempty_empty
    · exact hcd
  rcases hF_prop with ⟨c, δ, hval, hF_eq⟩
  let SF := addEqRowSys S c δ
  have hSF_poly : SF.poly = F := (addEqRowSys_poly S c δ).trans hF_eq.symm
  have hSF_pt : IsPointed SF := addEqRowSys_isPointed hpt c δ
  have hSF_ne : SF.poly.Nonempty := hSF_poly.symm ▸ hF_ne
  obtain ⟨v₀, hv₀F⟩ := exists_vertex_of_pointed_nonempty SF hSF_pt hSF_ne
  rw [hSF_poly] at hv₀F
  by_cases hrec : ∃ r ∈ SF.recCone, r ≠ 0
  · have hcone := pointed_hcone_eq_hull_extremeRays SF hSF_pt hSF_ne
    rw [hSF_poly] at hcone
    obtain ⟨r0, hr0⟩ : ∃ r0, IsExtremeRay F r0 := by
      by_contra hno; push Not at hno
      have hemp : {r : Fin n → ℚ | IsExtremeRay F r} = ∅ := Set.eq_empty_of_forall_notMem hno
      rw [hemp] at hcone
      rcases hrec with ⟨r, hr_cone, hr_nz⟩
      rw [hcone, SetLike.mem_coe, PointedCone.mem_hull_set] at hr_cone
      rcases hr_cone with ⟨fc, hsup, _, rfl⟩
      have hfc0 : fc = 0 := Finsupp.ext fun a => by
        by_contra ha
        exact hsup (Finsupp.mem_support_iff.mpr ha)
      subst hfc0
      exact hr_nz (by simp)
    have hr0P : IsExtremeRay S.poly r0 := isExtremeRay_of_isFace S hF_ne c δ hval hF_eq hr0
    have hr0_memF : v₀ + r0 ∈ F := by simpa using hr0.2.1 v₀ hv₀F.1 1 zero_le_one
    have hr0_dir : r0 ∈ affDir F := by
      have : r0 = (v₀ + r0) - v₀ := by abel
      rw [this]; exact Submodule.subset_span ⟨_, hr0_memF, _, hv₀F.1, rfl⟩
    rw [hF_span, Submodule.mem_span_singleton] at hr0_dir
    rcases hr0_dir with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at ht; exact hr0.1 ht.symm
    exact ⟨hg0, Or.inl ⟨r0, hr0P, t⁻¹, inv_ne_zero ht0,
      by rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩⟩
  · push Not at hrec
    have hrec_eq : SF.recCone = {0} := Set.Subset.antisymm hrec (by
      intro r hr; rw [hr]; exact ⟨by simp, fun _ => by simp⟩)
    have hSF_bdd : IsBounded SF.poly := (SF.isBounded_iff_recCone_eq_zero hSF_ne).mpr hrec_eq
    have hconv := bounded_polyhedron_eq_conv_vertices SF hSF_ne hSF_bdd
    rw [hSF_poly] at hconv
    obtain ⟨V, hV⟩ := finite_vertices SF
    simp only [hSF_poly] at hV
    have hV_ne : V.Nonempty := ⟨v₀, (hV v₀).mpr hv₀F⟩
    have ht_ex : ∀ v ∈ V, ∃ t : ℚ, v - v₀ = t • g := fun v hv => by
      have hv_dir : v - v₀ ∈ affDir F := Submodule.subset_span ⟨v, ((hV v).mp hv).1, v₀, hv₀F.1, rfl⟩
      rw [hF_span, Submodule.mem_span_singleton] at hv_dir
      rcases hv_dir with ⟨t, ht⟩; exact ⟨t, ht.symm⟩
    let t : (Fin n → ℚ) → ℚ := fun v =>
      if hv : v ∈ V then Classical.choose (ht_ex v hv) else 0
    have ht_spec : ∀ v ∈ V, v = v₀ + t v • g := fun v hv => by
      have h := Classical.choose_spec (ht_ex v hv)
      have ht' : t v = Classical.choose (ht_ex v hv) := by dsimp [t]; rw [dite_eq_left hv]
      rw [ht']; exact eq_add_of_sub_eq' h
    obtain ⟨vmin, hmin_mem, hmin_le⟩ := Finset.exists_min_image V t hV_ne
    obtain ⟨vmax, hmax_mem, hmax_le⟩ := Finset.exists_max_image V t hV_ne
    have hlt : t vmin < t vmax := by
      have hle : t vmin ≤ t vmax := hmin_le vmax hmax_mem
      refine lt_of_le_of_ne hle fun heq => ?_
      have hV_sub : V ⊆ {vmin} := fun v hv => by
        rw [Finset.mem_singleton]
        have h1 : t v = t vmin := le_antisymm (heq ▸ hmax_le v hv) (hmin_le v hv)
        rw [ht_spec v hv, ht_spec vmin hmin_mem, h1]
      have hF_sub : F ⊆ {vmin} := by
        rw [hconv]
        refine convexHull_min (fun v hv => ?_) (convex_singleton vmin)
        have hv_eq : v = vmin := Finset.mem_singleton.mp (hV_sub ((hV v).mpr hv))
        exact hv_eq ▸ Set.mem_singleton vmin
      have hF_eq_s : F = {vmin} :=
        Set.Subset.antisymm hF_sub (Set.singleton_subset_iff.mpr ((hV vmin).mp hmin_mem).1)
      have haff0 : affDir F = ⊥ := by
        rw [hF_eq_s, eq_bot_iff]
        intro w hw
        refine Submodule.span_induction (p := fun u _ => u = 0) ?_ rfl ?_ ?_ hw
        · rintro _ ⟨x, hx, y, hy, rfl⟩; simp only [Set.mem_singleton_iff] at hx hy; subst hx hy; simp
        · intro _ _ _ _ ha hb; rw [ha, hb, add_zero]
        · intro c _ _ ha; rw [ha, smul_zero]
      have hdim0 : affDim F = 0 := by unfold affDim; rw [haff0, finrank_bot]
      omega
    have hvminP : IsVertex S.poly vmin := isVertex_of_isFace S hF_face ((hV vmin).mp hmin_mem)
    have hvmaxP : IsVertex S.poly vmax := isVertex_of_isFace S hF_face ((hV vmax).mp hmax_mem)
    have hvne : vmin ≠ vmax := by
      intro h; rw [h] at hlt; exact lt_irrefl _ hlt
    have hdiff_eq : vmax - vmin = (t vmax - t vmin) • g := by
      conv_lhs => rw [ht_spec vmax hmax_mem, ht_spec vmin hmin_mem]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hF_seg : F = convexHull ℚ {vmin, vmax} := by
      apply Set.Subset.antisymm
      · rw [hconv]
        refine convexHull_min (fun v hv => ?_) (convex_convexHull ℚ _)
        have hvV : v ∈ V := (hV v).mpr hv
        let lam : ℚ := (t v - t vmin) / (t vmax - t vmin)
        have hden : 0 < t vmax - t vmin := sub_pos.mpr hlt
        have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr (hmin_le v hvV)) hden.le
        have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right (hmax_le v hvV) _)
        have hv_eq : v = (1 - lam) • vmin + lam • vmax := by
          rw [ht_spec v hvV, ht_spec vmin hmin_mem, ht_spec vmax hmax_mem]
          have hcoef : (1 - lam) * t vmin + lam * t vmax = t v := by
            dsimp [lam]
            calc (1 - (t v - t vmin) / (t vmax - t vmin)) * t vmin +
                  ((t v - t vmin) / (t vmax - t vmin)) * t vmax
                = t vmin + ((t v - t vmin) / (t vmax - t vmin)) * (t vmax - t vmin) := by ring
              _ = t vmin + (t v - t vmin) := by rw [div_mul_cancel₀ _ hden.ne']
              _ = t v := by ring
          calc v₀ + t v • g = v₀ + ((1 - lam) * t vmin + lam * t vmax) • g := by rw [hcoef]
            _ = (1 - lam) • (v₀ + t vmin • g) + lam • (v₀ + t vmax • g) := by module
        rw [hv_eq]
        exact (convex_convexHull ℚ _) (subset_convexHull ℚ _ (by simp))
          (subset_convexHull ℚ _ (by simp)) (sub_nonneg.mpr hlam1) hlam0 (by ring)
      · exact convexHull_min (fun v hv => by
          rcases hv with hvv | hvv <;> rw [hvv]
          · exact ((hV vmin).mp hmin_mem).1
          · exact ((hV vmax).mp hmax_mem).1) (hSF_poly ▸ SF.poly_convex)
    have hadj : IsAdjacent S.poly vmax vmin :=
      ⟨hvne.symm, hvmaxP, hvminP, by rw [Set.pair_comm]; exact hF_seg ▸ hF_face⟩
    have hpos : t vmax - t vmin ≠ 0 := (sub_pos.mpr hlt).ne'
    exact ⟨hg0, Or.inr ⟨vmax, vmin, hadj, (t vmax - t vmin)⁻¹, inv_ne_zero hpos,
      by rw [hdiff_eq, smul_smul, inv_mul_cancel₀ hpos, one_smul]⟩⟩

/-- For any nonempty rational polyhedron `P` with a vertex and `affDim P ≤ 2`, every
polyhedral circuit of `P` is an edge direction of `P`. -/
theorem isPolyCircuit_implies_isEdgeDir_of_affDim_le_two {n : ℕ} {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) (hne : P.Nonempty) (hv : ∃ v, IsVertex P v)
    (hdim : affDim P ≤ 2) {g : Fin n → ℚ} (hg : IsPolyCircuit P g) :
    IsEdgeDir P g := by
  obtain ⟨p, q, S, hmin⟩ := exists_minimalDesc hP hne
  rcases hv with ⟨v₀, hv₀⟩
  have hpt : IsPointed S := hasVertex_implies_isPointed (hmin.poly_eq.symm ▸ hv₀)
  have hgS : IsCircuit S g := (isPolyCircuit_iff_isCircuit hmin g).mp hg
  have hg_dir : g ∈ affDir P := by rw [← hmin.ker_eq_affDir]; exact hgS.1
  have hsp_le : Submodule.span ℚ {g} ≤ affDir P :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg_dir)
  have hsp_fr : Module.finrank ℚ (Submodule.span ℚ {g}) = 1 := finrank_span_singleton hgS.2.1
  have h1_le : 1 ≤ affDim P := hsp_fr ▸ Submodule.finrank_mono hsp_le
  by_cases hdim1 : affDim P = 1
  · have hsp_eq : affDir P = Submodule.span ℚ {g} :=
      (Submodule.eq_of_le_of_finrank_eq hsp_le (hsp_fr.trans hdim1.symm)).symm
    exact hmin.poly_eq ▸ dim_one_face_isEdgeDir S hpt S.poly (isFace_self _)
      (hmin.poly_eq.symm ▸ hne) (hmin.poly_eq.symm ▸ hdim1) g hgS.2.1
      (hmin.poly_eq.symm ▸ hsp_eq)
  · have hdim2 : affDim P = 2 := by omega
    have hZ_ne : ∃ i0 : Fin q, (S.B *ᵥ g) i0 = 0 := by
      by_contra hno; push Not at hno
      have hsub : ∀ w ∈ affDir P, ∃ c : ℚ, w = c • g := fun w hw => by
        have hwA : S.A *ᵥ w = 0 := by rw [← hmin.ker_eq_affDir] at hw; exact hw
        refine circuit_support_sub_eq_smul hpt hgS hwA fun i _ => ?_
        exact mem_supp_iff.mpr (hno i)
      have hle : affDir P ≤ Submodule.span ℚ {g} := fun w hw => by
        rcases hsub w hw with ⟨c, rfl⟩
        exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      have hfr_le := Submodule.finrank_mono hle
      rw [hsp_fr] at hfr_le
      change affDim P ≤ 1 at hfr_le
      omega
    rcases hZ_ne with ⟨i0, hi0⟩
    let F : Set (Fin n → ℚ) := {x ∈ P | (S.B *ᵥ x) i0 = S.d i0}
    have hF_fac : IsFacet P F := hmin.row_facet i0
    rcases hF_fac with ⟨hF_ne, hF_sub, hF_face, hF_dim⟩
    have hF_dim1 : affDim F = 1 := by omega
    let φ : affDir P →ₗ[ℚ] ℚ :=
      { toFun := fun w => (S.B *ᵥ w.1) i0
        map_add' := fun a b => by
          change (S.B *ᵥ (a.1 + b.1)) i0 = (S.B *ᵥ a.1) i0 + (S.B *ᵥ b.1) i0
          rw [Matrix.mulVec_add, Pi.add_apply]
        map_smul' := fun r a => by
          change (S.B *ᵥ (r • a.1)) i0 = r * (S.B *ᵥ a.1) i0
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
    have hφ_surj : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro r _
      rcases hF_ne with ⟨x0, hx0⟩
      have hex : ∃ x1 ∈ P, x1 ∉ F := by
        by_contra hno; push Not at hno; exact hF_sub.ne (Set.Subset.antisymm hF_sub.subset hno)
      rcases hex with ⟨x1, hx1P, hx1F⟩
      have hx0P : x0 ∈ P := hF_sub.subset hx0
      have hx1S : x1 ∈ S.poly := hmin.poly_eq ▸ hx1P
      have hlt : (S.B *ᵥ x1) i0 < S.d i0 :=
        lt_of_le_of_ne (hx1S.2 i0) fun h => hx1F ⟨hx1P, h⟩
      have heq0 : (S.B *ᵥ x0) i0 = S.d i0 := hx0.2
      have hdiff_mem : x1 - x0 ∈ affDir P := Submodule.subset_span ⟨x1, hx1P, x0, hx0P, rfl⟩
      have hdiff_ne : φ ⟨x1 - x0, hdiff_mem⟩ ≠ 0 := by
        change (S.B *ᵥ (x1 - x0)) i0 ≠ 0
        rw [Matrix.mulVec_sub, Pi.sub_apply, heq0]; linarith
      refine ⟨(r / φ ⟨x1 - x0, hdiff_mem⟩) • ⟨x1 - x0, hdiff_mem⟩, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hdiff_ne]
    have hker_fr : Module.finrank ℚ (LinearMap.ker φ) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ_surj, finrank_top, Module.finrank_self ℚ] at h
      have hdom : Module.finrank ℚ (affDir P) = 2 := hdim2
      omega
    let g_sub : affDir P := ⟨g, hg_dir⟩
    have hg_ker : g_sub ∈ LinearMap.ker φ := hi0
    have hsp_ker : Submodule.span ℚ {g_sub} = LinearMap.ker φ := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg_ker)) ?_
      rw [finrank_span_singleton (fun h => hgS.2.1 (congrArg Subtype.val h)), hker_fr]
    have hF_dir_ne : affDir F ≠ ⊥ := fun hbot => by
      have h0 : affDim F = 0 := by unfold affDim; rw [hbot, finrank_bot]
      omega
    obtain ⟨d0, hd0F, hd0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF_dir_ne
    have hd0_ker : (⟨d0, affDir_mono hF_sub.subset hd0F⟩ : affDir P) ∈ LinearMap.ker φ := by
      change (S.B *ᵥ d0) i0 = 0
      refine Submodule.span_induction (p := fun u _ => (S.B *ᵥ u) i0 = 0) ?_ (by simp) ?_ ?_ hd0F
      · rintro _ ⟨u, hu, v, hv, rfl⟩
        rw [Matrix.mulVec_sub, Pi.sub_apply, hu.2, hv.2, sub_self]
      · intro _ _ _ _ ha hb; rw [Matrix.mulVec_add, Pi.add_apply, ha, hb, add_zero]
      · intro c _ _ ha; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha, mul_zero]
    rw [← hsp_ker, Submodule.mem_span_singleton] at hd0_ker
    rcases hd0_ker with ⟨c, hc⟩
    have hcg : c • g = d0 := congrArg Subtype.val hc
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hcg; exact hd0_ne hcg.symm
    have hgF : g ∈ affDir F := by
      have : g = c⁻¹ • d0 := by rw [← hcg, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [this]; exact Submodule.smul_mem _ _ hd0F
    have hF_span : affDir F = Submodule.span ℚ {g} := by
      unfold affDim at hF_dim1
      exact (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hgF))
        (by rw [finrank_span_singleton hgS.2.1, hF_dim1])).symm
    exact hmin.poly_eq ▸ dim_one_face_isEdgeDir S hpt F (hmin.poly_eq ▸ hF_face) hF_ne hF_dim1
      g hgS.2.1 hF_span

private def castFinLE {a b : ℕ} (h : a = b) : (Fin a → ℚ) ≃ₗ[ℚ] (Fin b → ℚ) where
  toFun v i := v ⟨i.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w j := w ⟨j.val, by omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

end LowDimAndGeneralHelpers

section CorollariesOneAndFourAndThmOneAndTwo

/-- **BB23 Corollary 1 (Dimension `≤ 2` of `P`):** If `P = π(Q)` is a nonempty pointed rational
polyhedron with `affDim P ≤ 2` and `Q` has a pointed minimal description `SQ`, then every circuit
of `P` is inherited from `Q`. -/
theorem cor1_affDim_le_two {m n p q : ℕ} {P : Set (Fin n → ℚ)} {Q : Set (Fin m → ℚ)}
    {SQ : LinSys p q m} (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (hminQ : IsMinimalDesc Q SQ) (hptQ : IsPointed SQ) (hneQ : Q.Nonempty) (himg : π '' Q = P)
    (hP : IsRationalPolyhedron P) (hvP : ∃ v, IsVertex P v) (hdim : affDim P ≤ 2)
    {g : Fin n → ℚ} (hg : IsPolyCircuit P g) :
    g ∈ π '' {h | IsPolyCircuit Q h} := by
  have hneP : P.Nonempty := himg ▸ hneQ.image π
  have hedge := isPolyCircuit_implies_isEdgeDir_of_affDim_le_two hP hneP hvP hdim hg
  obtain ⟨h, _, hh_circ, hh_eq⟩ :=
    lemma1_edgeDir_inherited SQ hptQ (hminQ.poly_eq ▸ hneQ) π
      (by rw [hminQ.poly_eq, himg]; exact hedge)
  exact ⟨h, (isPolyCircuit_iff_isCircuit hminQ h).mpr hh_circ, hh_eq⟩

/-- **BB23 Corollary 1 (Dimension `≤ 3` of `Q`):** If `Q` is a nonempty pointed rational
polyhedron with `affDim Q ≤ 3` and `P = π(Q)` has a vertex, then every circuit of `P` is
inherited from `Q`. -/
theorem cor1_affDim_le_three {m n p q : ℕ} {P : Set (Fin n → ℚ)} {Q : Set (Fin m → ℚ)}
    {SQ : LinSys p q m} (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (hminQ : IsMinimalDesc Q SQ) (hptQ : IsPointed SQ) (hneQ : Q.Nonempty) (himg : π '' Q = P)
    (hvP : ∃ v, IsVertex P v) (hdimQ : affDim Q ≤ 3) {g : Fin n → ℚ} (hg : IsPolyCircuit P g) :
    g ∈ π '' {h | IsPolyCircuit Q h} := by
  have hQ : IsRationalPolyhedron Q := hminQ.poly_eq ▸ SQ.isRationalPolyhedron
  have hP : IsRationalPolyhedron P := himg ▸ IsRationalPolyhedron.image_linear hQ π
  have hdim_le : affDim P ≤ affDim Q := by
    rw [← himg]; simpa only [add_zero] using affDim_image_affine_le Q π 0
  by_cases hdim2 : affDim P ≤ 2
  · exact cor1_affDim_le_two π hminQ hptQ hneQ himg hP hvP hdim2 hg
  · have hdim3 : affDim P = 3 := by omega
    have hQ3 : affDim Q = 3 := by omega
    have haff : affDir P = (affDir Q).map π := by
      rw [← himg]
      simpa using affDir_image_affine Q π 0
    have hker : LinearMap.ker (π.domRestrict (affDir Q)) = ⊥ := by
      have hr : LinearMap.range (π.domRestrict (affDir Q)) = affDir P := by
        rw [haff]
        ext z
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map]
        constructor
        · rintro ⟨⟨w, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
      have hfn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (affDir Q))
      rw [hr] at hfn
      change affDim P + Module.finrank ℚ (LinearMap.ker (π.domRestrict (affDir Q))) = affDim Q
        at hfn
      have hker0 : Module.finrank ℚ (LinearMap.ker (π.domRestrict (affDir Q))) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hker0
    have hinj : Set.InjOn π Q := fun x hx y hy hxy => by
      have hdiff : x - y ∈ affDir Q := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
      have hker_mem : (⟨x - y, hdiff⟩ : affDir Q) ∈ LinearMap.ker (π.domRestrict (affDir Q)) := by
        change π (x - y) = 0
        rw [map_sub, hxy, sub_self]
      rw [hker] at hker_mem
      exact sub_eq_zero.mp (congrArg Subtype.val hker_mem)
    exact (lemma2_affIso_circuits hQ hneQ hP (himg ▸ hneQ.image π) π 0
      (by simpa only [add_zero] using himg)
      (fun x hx y hy hxy => hinj hx hy (by simpa only [add_zero] using hxy))).2.2.2 g hg

/-- **BB23 Corollary 4:** For any linear map `π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)`, the
inherited circuits `C(π(C_m)) ∩ π(C(C_m))` of the projected hypercube equal the edge directions
of `π(C_m)`. -/
theorem cor4_hypercube_circuits_inter {m n : ℕ} (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (g : Fin n → ℚ) :
    (IsPolyCircuit (π '' hypercube m) g ∧ g ∈ π '' {h | IsPolyCircuit (hypercube m) h}) ↔
      IsEdgeDir (π '' hypercube m) g := by
  classical
  let P : Set (Fin n → ℚ) := π '' hypercube m
  have hQ : IsRationalPolyhedron (hypercube m) :=
    (hypercubeSys_poly m) ▸ (hypercubeSys m).isRationalPolyhedron
  have hQne : (hypercube m).Nonempty := (hypercube_bounded_nonempty m).2
  have hP : IsRationalPolyhedron P := IsRationalPolyhedron.image_linear hQ π
  have hPne : P.Nonempty := hQne.image π
  constructor
  · rintro ⟨hgP, h, hhQ, rfl⟩
    have hg_nz : π h ≠ 0 := by
      obtain ⟨p, q, S, hmin⟩ := exists_minimalDesc hP hPne
      exact ((isPolyCircuit_iff_isCircuit hmin _).mp hgP).2.1
    rcases (hypercube_circuits m h).mp hhQ with ⟨j, c₀, hc₀, rfl⟩
    let v : Fin m → Fin n → ℚ := fun i => π (stdBasis i)
    have hvj_ne : v j ≠ 0 := by
      intro hz; apply hg_nz; rw [map_smul, show π (stdBasis j) = v j from rfl, hz, smul_zero]
    have hg_vj : IsPolyCircuit P (v j) := by
      have : v j = c₀⁻¹ • (c₀ • v j) := by
        rw [smul_smul, inv_mul_cancel₀ hc₀, one_smul]
      rw [this]
      refine isPolyCircuit_smul (inv_ne_zero hc₀) ?_
      simpa only [map_smul] using hgP
    obtain ⟨p, q, S, hmin⟩ := exists_minimalDesc hP hPne
    have hPbdd : IsBounded P := by
      refine ⟨∑ s : Fin m, ∑ t : Fin n, |π (stdBasis s) t|, fun x hx r => ?_⟩
      rcases hx with ⟨y, hy, rfl⟩
      have hy_eq : y = ∑ s : Fin m, y s • stdBasis s := by
        ext s; simp [Finset.sum_apply, stdBasis_apply]
      have h_eq : π y r = ∑ s : Fin m, (y s • π (stdBasis s)) r := by
        conv_lhs => rw [hy_eq, map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun s _ => by rw [map_smul]
      rw [h_eq]
      calc |∑ s : Fin m, (y s • π (stdBasis s)) r|
          ≤ ∑ s : Fin m, |(y s • π (stdBasis s)) r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : Fin m, |π (stdBasis s) r| := Finset.sum_le_sum fun s _ => by
            rw [Pi.smul_apply, smul_eq_mul, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [(hy s).1], (hy s).2⟩)
        _ ≤ ∑ s : Fin m, ∑ t : Fin n, |π (stdBasis s) t| :=
            Finset.sum_le_sum fun s _ =>
              Finset.single_le_sum (fun t _ => abs_nonneg (π (stdBasis s) t)) (Finset.mem_univ r)
    have hSpt : IsPointed S := S.isPointed_of_isBounded (hmin.poly_eq.symm ▸ hPne) (hmin.poly_eq ▸ hPbdd)
    have hvj_circ : IsCircuit S (v j) := (isPolyCircuit_iff_isCircuit hmin _).mp hg_vj
    have h0P : (0 : Fin n → ℚ) ∈ P := ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, map_zero π⟩
    have hviP : ∀ i : Fin m, v i ∈ P := fun i =>
      ⟨stdBasis i, fun k => by rw [stdBasis_apply]; split_ifs <;> norm_num, rfl⟩
    have hA_vi : ∀ i : Fin m, S.A *ᵥ v i = 0 := fun i => by
      have h1 : S.A *ᵥ v i = S.b := (hmin.poly_eq ▸ hviP i).1
      have h0 : S.A *ᵥ (0 : Fin n → ℚ) = S.b := (hmin.poly_eq ▸ h0P).1
      rw [Matrix.mulVec_zero] at h0
      exact h1.trans h0.symm
    let bad : Finset (Fin m) := Finset.univ.filter fun i : Fin m => ∀ t : ℚ, v i ≠ t • v j
    have hbad_row : ∀ i ∈ bad, ∃ r : Fin q, (S.B *ᵥ v j) r = 0 ∧ (S.B *ᵥ v i) r ≠ 0 := by
      intro i hi
      by_contra hno; push Not at hno
      have hsub : supp (S.B *ᵥ v i) ⊆ supp (S.B *ᵥ v j) := fun r hr => by
        rw [mem_supp_iff] at hr ⊢
        intro h0; exact hr (hno r h0)
      obtain ⟨t, ht⟩ := circuit_support_sub_eq_smul hSpt hvj_circ (hA_vi i) hsub
      exact (Finset.mem_filter.mp hi).2 t ht
    have hsep_exists : ∀ T : Finset (Fin m), T ⊆ bad →
        ∃ c : Fin n → ℚ, c ⬝ᵥ v j = 0 ∧ ∀ i ∈ T, c ⬝ᵥ v i ≠ 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _; refine ⟨0, zero_dotProduct _, fun i hi => absurd hi (Finset.notMem_empty i)⟩
      | @insert i T hiT ih =>
        intro hsub
        obtain ⟨c, hcj, hcT⟩ := ih (Finset.Subset.trans (Finset.subset_insert i T) hsub)
        by_cases hci : c ⬝ᵥ v i ≠ 0
        · refine ⟨c, hcj, fun k hk => ?_⟩
          rcases Finset.mem_insert.mp hk with rfl | hkT
          · exact hci
          · exact hcT k hkT
        · push Not at hci
          obtain ⟨r, hrj, hri⟩ := hbad_row i (hsub (Finset.mem_insert_self i T))
          let M : ℚ := 1 + ∑ t ∈ T, |S.B r ⬝ᵥ v t| / |c ⬝ᵥ v t|
          have hM_ge : ∀ t ∈ T, 1 + |S.B r ⬝ᵥ v t| / |c ⬝ᵥ v t| ≤ M := fun t ht => by
            dsimp [M]; linarith [Finset.single_le_sum (fun (u : Fin m) _ =>
              div_nonneg (abs_nonneg (S.B r ⬝ᵥ v u)) (abs_nonneg (c ⬝ᵥ v u))) ht]
          refine ⟨M • c + S.B r, ?_, fun k hk => ?_⟩
          · rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hcj, mul_zero, zero_add]
            exact hrj
          · rcases Finset.mem_insert.mp hk with rfl | hkT
            · rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hci, mul_zero, zero_add]
              exact hri
            · have hck_pos : 0 < |c ⬝ᵥ v k| := abs_pos.mpr (hcT k hkT)
              have hMk : M * |c ⬝ᵥ v k| ≥ |c ⬝ᵥ v k| + |S.B r ⬝ᵥ v k| := by
                have := mul_le_mul_of_nonneg_right (hM_ge k hkT) hck_pos.le
                rw [add_mul, one_mul, div_mul_cancel₀ _ hck_pos.ne'] at this
                exact this
              intro h0
              have heq : S.B r ⬝ᵥ v k = -(M * (c ⬝ᵥ v k)) := by
                rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h0; linarith
              have habs : |S.B r ⬝ᵥ v k| = |M| * |c ⬝ᵥ v k| := by
                rw [heq, abs_neg, abs_mul]
              have hM_pos : 0 < M := by
                have hsum_nn : 0 ≤ ∑ t ∈ T, |S.B r ⬝ᵥ v t| / |c ⬝ᵥ v t| :=
                  Finset.sum_nonneg fun (u : Fin m) _ =>
                    div_nonneg (abs_nonneg (S.B r ⬝ᵥ v u)) (abs_nonneg (c ⬝ᵥ v u))
                dsimp [M]; linarith
              rw [abs_of_pos hM_pos] at habs
              linarith
    obtain ⟨c, hcj, hbad_c⟩ := hsep_exists bad Finset.Subset.rfl
    let Spos : Finset (Fin m) := Finset.univ.filter fun i : Fin m => 0 < c ⬝ᵥ v i
    let Szero : Finset (Fin m) := Finset.univ.filter fun i : Fin m => c ⬝ᵥ v i = 0
    have hα_ex : ∀ i ∈ Szero, ∃ α : ℚ, v i = α • v j := fun i hi => by
      by_contra hno; push Not at hno
      have hi_bad : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hno⟩
      exact hbad_c i hi_bad (Finset.mem_filter.mp hi).2
    let α : Fin m → ℚ := fun i =>
      if hi : i ∈ Szero then Classical.choose (hα_ex i hi) else 0
    have hα_spec : ∀ i ∈ Szero, v i = α i • v j := fun i hi => by
      have h := Classical.choose_spec (hα_ex i hi)
      have hα' : α i = Classical.choose (hα_ex i hi) := by dsimp [α]; rw [dite_eq_left hi]
      rw [hα']; exact h
    have hj_in : j ∈ Szero := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
    have hαj_eq : α j = 1 := by
      have h := hα_spec j hj_in
      have h0 : (α j - 1) • v j = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hvj_ne)
    let ylo : Fin m → ℚ := fun i =>
      if i ∈ Spos then 1 else if i ∈ Szero ∧ α i < 0 then 1 else 0
    let yhi : Fin m → ℚ := fun i =>
      if i ∈ Spos then 1 else if i ∈ Szero ∧ 0 < α i then 1 else 0
    let a : Fin n → ℚ := π ylo
    let b : Fin n → ℚ := π yhi
    have hylo_mem : ylo ∈ hypercube m := fun i => by
      dsimp [ylo]; split_ifs <;> norm_num
    have hyhi_mem : yhi ∈ hypercube m := fun i => by
      dsimp [yhi]; split_ifs <;> norm_num
    have haP : a ∈ P := ⟨ylo, hylo_mem, rfl⟩
    have hbP : b ∈ P := ⟨yhi, hyhi_mem, rfl⟩
    let δ : ℚ := ∑ i : Fin m, max (c ⬝ᵥ v i) 0
    have hval : ∀ x ∈ P, c ⬝ᵥ x ≤ δ := by
      rintro _ ⟨y, hy, rfl⟩
      have hy_eq : y = ∑ i : Fin m, y i • stdBasis i := by
        ext i; simp [Finset.sum_apply, stdBasis_apply]
      rw [hy_eq, map_sum, dotProduct_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      change y i * (c ⬝ᵥ v i) ≤ max (c ⬝ᵥ v i) 0
      rcases le_total 0 (c ⬝ᵥ v i) with hci | hci
      · rw [max_eq_left hci]; exact mul_le_of_le_one_left hci (hy i).2
      · rw [max_eq_right hci]; exact mul_nonpos_of_nonneg_of_nonpos (hy i).1 hci
    have hca : c ⬝ᵥ a = δ := by
      dsimp [a]
      have h_eq : ylo = ∑ i : Fin m, ylo i • stdBasis i := by
        ext i; simp [Finset.sum_apply, stdBasis_apply]
      rw [h_eq, map_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      change ylo i * (c ⬝ᵥ v i) = max (c ⬝ᵥ v i) 0
      dsimp [ylo, Spos, Szero]
      by_cases hp : 0 < c ⬝ᵥ v i
      · simp [hp, max_eq_left hp.le]
      · push Not at hp
        by_cases hz : c ⬝ᵥ v i = 0
        · simp [hz]
        · have hn' : ¬ (0 < c ⬝ᵥ v i) := not_lt.mpr hp
          simp [hn', hz, max_eq_right hp]
    have hcb : c ⬝ᵥ b = δ := by
      dsimp [b]
      have h_eq : yhi = ∑ i : Fin m, yhi i • stdBasis i := by
        ext i; simp [Finset.sum_apply, stdBasis_apply]
      rw [h_eq, map_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      change yhi i * (c ⬝ᵥ v i) = max (c ⬝ᵥ v i) 0
      dsimp [yhi, Spos, Szero]
      by_cases hp : 0 < c ⬝ᵥ v i
      · simp [hp, max_eq_left hp.le]
      · push Not at hp
        by_cases hz : c ⬝ᵥ v i = 0
        · simp [hz]
        · have hn' : ¬ (0 < c ⬝ᵥ v i) := not_lt.mpr hp
          simp [hn', hz, max_eq_right hp]
    let s : ℚ := ∑ i ∈ Szero, |α i|
    have hs_ge1 : 1 ≤ s := by
      have := Finset.single_le_sum (fun i _ => abs_nonneg (α i)) hj_in
      rw [hαj_eq, abs_one] at this; exact this
    have hs_pos : 0 < s := by linarith
    have hba_eq : b - a = s • v j := by
      have hsub_y : yhi - ylo = ∑ i : Fin m, (yhi i - ylo i) • stdBasis i := by
        ext i; simp [Finset.sum_apply, stdBasis_apply]
      change π yhi - π ylo = s • v j
      rw [← map_sub, hsub_y, map_sum]
      calc (∑ i : Fin m, π ((yhi i - ylo i) • stdBasis i))
          = ∑ i : Fin m, (yhi i - ylo i) • v i := Finset.sum_congr rfl fun i _ => by rw [map_smul]
        _ = ∑ i ∈ Szero, |α i| • v j := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ Szero)]
            have h1 : (∑ i ∈ Finset.univ.filter (fun i => i ∈ Szero), (yhi i - ylo i) • v i) =
                ∑ i ∈ Szero, |α i| • v j := by
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hα_spec i hi, smul_smul]
              have hnot_pos : i ∉ Spos := fun h => by
                linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp h).2]
              dsimp [yhi, ylo]
              simp only [hnot_pos, ↓reduceIte, hi, true_and]
              rcases lt_trichotomy (α i) 0 with hneg | hz | hpos
              · rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg,
                  abs_of_neg hneg]; module
              · simp [hz]
              · rw [ite_eq_left hpos, ite_eq_right (not_lt.mpr hpos.le),
                  abs_of_pos hpos]; module
            have h2 : (∑ i ∈ Finset.univ.filter (fun i => i ∉ Szero), (yhi i - ylo i) • v i) =
                0 := Finset.sum_eq_zero fun i hi => by
              have hni : i ∉ Szero := (Finset.mem_filter.mp hi).2
              dsimp [yhi, ylo]
              by_cases hp : i ∈ Spos
              · simp [hp]
              · simp [hp, hni]
            rw [h1, h2, add_zero]
        _ = s • v j := by rw [Finset.sum_smul]
    let F : Set (Fin n → ℚ) := {x ∈ P | c ⬝ᵥ x = δ}
    have hF_face : IsFace P F := ⟨fun _ hx => hx.1, Or.inr ⟨c, δ, hval, rfl⟩⟩
    have hF_seg : F = convexHull ℚ {a, b} := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨y, hy, rfl⟩, hcy⟩
        have hcoord : ∀ i : Fin m, (0 < c ⬝ᵥ v i → y i = 1) ∧ (c ⬝ᵥ v i < 0 → y i = 0) := by
          have hy_eq : y = ∑ i : Fin m, y i • stdBasis i := by
            ext i; simp [Finset.sum_apply, stdBasis_apply]
          have hsum_eq : (∑ i : Fin m, y i * (c ⬝ᵥ v i)) = ∑ i : Fin m, max (c ⬝ᵥ v i) 0 := by
            rw [hy_eq, map_sum, dotProduct_sum] at hcy
            refine (Finset.sum_congr rfl fun i _ => ?_).symm.trans hcy
            rw [map_smul, dotProduct_smul, smul_eq_mul]
          have hle_i : ∀ i ∈ Finset.univ, y i * (c ⬝ᵥ v i) ≤ max (c ⬝ᵥ v i) 0 := fun i _ => by
            rcases le_total 0 (c ⬝ᵥ v i) with hci | hci
            · rw [max_eq_left hci]; exact mul_le_of_le_one_left hci (hy i).2
            · rw [max_eq_right hci]; exact mul_nonpos_of_nonneg_of_nonpos (hy i).1 hci
          have heach : ∀ i ∈ Finset.univ, y i * (c ⬝ᵥ v i) = max (c ⬝ᵥ v i) 0 :=
            (Finset.sum_eq_sum_iff_of_le hle_i).mp hsum_eq
          intro i
          have hi := heach i (Finset.mem_univ i)
          refine ⟨fun hp => ?_, fun hn => ?_⟩
          · rw [max_eq_left hp.le] at hi
            nlinarith
          · rw [max_eq_right hn.le] at hi
            nlinarith
        let t : ℚ := ∑ i ∈ Szero, (if 0 ≤ α i then y i * α i else (1 - y i) * (-α i))
        have ht_nn : 0 ≤ t := Finset.sum_nonneg fun i _ => by
          split_ifs with ha
          · exact mul_nonneg (hy i).1 ha
          · exact mul_nonneg (sub_nonneg.mpr (hy i).2) (by linarith)
        have ht_le : t ≤ s := Finset.sum_le_sum fun i _ => by
          split_ifs with ha
          · rw [abs_of_nonneg ha]; exact mul_le_of_le_one_left ha (hy i).2
          · have han : α i < 0 := lt_of_not_ge ha
            rw [abs_of_neg han]
            exact mul_le_of_le_one_left (by linarith) (by linarith [(hy i).1])
        have hxa : π y - a = t • v j := by
          have hsub_y : y - ylo = ∑ i : Fin m, (y i - ylo i) • stdBasis i := by
            ext i; simp [Finset.sum_apply, stdBasis_apply]
          change π y - π ylo = t • v j
          rw [← map_sub, hsub_y, map_sum]
          calc (∑ i : Fin m, π ((y i - ylo i) • stdBasis i))
              = ∑ i : Fin m, (y i - ylo i) • v i := Finset.sum_congr rfl fun i _ => by rw [map_smul]
            _ = ∑ i ∈ Szero, (if 0 ≤ α i then y i * α i else (1 - y i) * (-α i)) • v j := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ Szero)]
                have h1 : (∑ i ∈ Finset.univ.filter (fun i => i ∈ Szero), (y i - ylo i) • v i) =
                    ∑ i ∈ Szero, (if 0 ≤ α i then y i * α i else (1 - y i) * (-α i)) • v j := by
                  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
                  refine Finset.sum_congr rfl fun i hi => ?_
                  rw [hα_spec i hi, smul_smul]
                  have hnot_pos : i ∉ Spos := fun h => by
                    linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp h).2]
                  dsimp [ylo]
                  simp only [hnot_pos, ↓reduceIte, hi, true_and]
                  by_cases ha : 0 ≤ α i
                  · rw [ite_eq_right (not_lt.mpr ha), sub_zero, ite_eq_left ha]
                  · have han : α i < 0 := lt_of_not_ge ha
                    rw [ite_eq_left han, ite_eq_right ha]
                    exact congrArg (· • v j) (by ring)
                have h2 : (∑ i ∈ Finset.univ.filter (fun i => i ∉ Szero), (y i - ylo i) • v i) =
                    0 := Finset.sum_eq_zero fun i hi => by
                  have hni : i ∉ Szero := (Finset.mem_filter.mp hi).2
                  have hnz : c ⬝ᵥ v i ≠ 0 := fun h => hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                  rcases lt_or_gt_of_ne hnz with hn | hp
                  · have hnot : i ∉ Spos := fun h => by linarith [(Finset.mem_filter.mp h).2]
                    dsimp [ylo]
                    rw [ite_eq_right hnot, ite_eq_right (fun h => hni h.1), sub_zero, (hcoord i).2 hn,
                      zero_smul]
                  · have hmem : i ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
                    dsimp [ylo]
                    rw [ite_eq_left hmem, (hcoord i).1 hp, sub_self, zero_smul]
                rw [h1, h2, add_zero]
            _ = t • v j := by rw [Finset.sum_smul]
        let lam : ℚ := t / s
        have hlam0 : 0 ≤ lam := div_nonneg ht_nn hs_pos.le
        have hlam1 : lam ≤ 1 := (div_le_one hs_pos).mpr ht_le
        have hx_eq : π y = (1 - lam) • a + lam • b := by
          calc π y = a + (π y - a) := by abel
            _ = a + t • v j := by rw [hxa]
            _ = a + lam • (s • v j) := by
                rw [smul_smul]; dsimp [lam]; rw [div_mul_cancel₀ _ hs_pos.ne']
            _ = a + lam • (b - a) := by rw [hba_eq]
            _ = (1 - lam) • a + lam • b := by module
        rw [hx_eq]
        exact (convex_convexHull ℚ _) (subset_convexHull ℚ _ (by simp))
          (subset_convexHull ℚ _ (by simp)) (sub_nonneg.mpr hlam1) hlam0 (by ring)
      · have hconv_P : Convex ℚ P := hmin.poly_eq ▸ S.poly_convex
        have hconv_H : Convex ℚ {x : Fin n → ℚ | c ⬝ᵥ x = δ} := by
          intro x hx y hy u t _ _ hut
          change c ⬝ᵥ (u • x + t • y) = δ
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            hx, hy, ← add_mul, hut, one_mul]
        exact convexHull_min (fun z hz => by
          rcases hz with rfl | rfl
          · exact ⟨haP, hca⟩
          · exact ⟨hbP, hcb⟩) (hconv_P.inter hconv_H)
    have hF_isFace_a : IsFace F {a} := by
      refine ⟨Set.singleton_subset_iff.mpr ⟨haP, hca⟩, Or.inr ⟨-v j, (-v j) ⬝ᵥ a, fun x hx => ?_, ?_⟩⟩
      · rw [hF_seg] at hx
        have hex : ∃ lam : ℚ, 0 ≤ lam ∧ lam ≤ 1 ∧ x = (1 - lam) • a + lam • b := by
          rw [convexHull_pair] at hx
          rcases hx with ⟨u, t, _, ht, hut, rfl⟩
          exact ⟨t, ht, by linarith, by rw [show u = 1 - t by linarith]⟩
        rcases hex with ⟨lam, h0, _, rfl⟩
        have hpt_eq : (1 - lam) • a + lam • b = a + (lam * s) • v j := by
          calc (1 - lam) • a + lam • b = a + lam • (b - a) := by module
            _ = a + lam • (s • v j) := by rw [hba_eq]
            _ = a + (lam * s) • v j := by rw [smul_smul]
        rw [hpt_eq, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hdot_nn : 0 ≤ v j ⬝ᵥ v j := (dotProduct_self_pos hvj_ne).le
        have : (lam * s) * ((-v j) ⬝ᵥ v j) ≤ 0 := by
          rw [neg_dotProduct]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 hs_pos.le) (by linarith)
        linarith
      · ext x
        simp only [Set.mem_singleton_iff, Set.mem_sep_iff]
        constructor
        · rintro rfl; exact ⟨hF_seg ▸ subset_convexHull ℚ _ (by simp), rfl⟩
        · rintro ⟨hxF, hcx⟩
          rw [hF_seg, convexHull_pair] at hxF
          rcases hxF with ⟨u, t, hu, ht, hut, rfl⟩
          have hpt_eq : u • a + t • b = a + (t * s) • v j := by
            have hu' : u = 1 - t := by linarith
            rw [hu']
            calc (1 - t) • a + t • b = a + t • (b - a) := by module
              _ = a + t • (s • v j) := by rw [hba_eq]
              _ = a + (t * s) • v j := by rw [smul_smul]
          simp only [hpt_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, neg_dotProduct,
            mul_neg] at hcx
          have hdot_pos : 0 < v j ⬝ᵥ v j := dotProduct_self_pos hvj_ne
          have hts0 : t * s * (v j ⬝ᵥ v j) = 0 := by linarith
          have ht0 : t = 0 := by
            rcases mul_eq_zero.mp hts0 with h1 | h2
            · exact (mul_eq_zero.mp h1).resolve_right hs_pos.ne'
            · exact absurd h2 hdot_pos.ne'
          rw [hpt_eq, ht0, zero_mul, zero_smul, add_zero]
    have hF_isFace_b : IsFace F {b} := by
      refine ⟨Set.singleton_subset_iff.mpr ⟨hbP, hcb⟩, Or.inr ⟨v j, v j ⬝ᵥ b, fun x hx => ?_, ?_⟩⟩
      · rw [hF_seg, convexHull_pair] at hx
        rcases hx with ⟨u, t, hu, ht, hut, rfl⟩
        have hpt_eq : u • a + t • b = b - (u * s) • v j := by
          have ht' : t = 1 - u := by linarith
          rw [ht']
          calc u • a + (1 - u) • b = b - u • (b - a) := by module
            _ = b - u • (s • v j) := by rw [hba_eq]
            _ = b - (u * s) • v j := by rw [smul_smul]
        rw [hpt_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hdot_nn : 0 ≤ v j ⬝ᵥ v j := (dotProduct_self_pos hvj_ne).le
        have : 0 ≤ u * s * (v j ⬝ᵥ v j) := mul_nonneg (mul_nonneg hu hs_pos.le) hdot_nn
        linarith
      · ext x
        simp only [Set.mem_singleton_iff, Set.mem_sep_iff]
        constructor
        · rintro rfl; exact ⟨hF_seg ▸ subset_convexHull ℚ _ (by simp), rfl⟩
        · rintro ⟨hxF, hcx⟩
          rw [hF_seg, convexHull_pair] at hxF
          rcases hxF with ⟨u, t, hu, ht, hut, rfl⟩
          have hpt_eq : u • a + t • b = b - (u * s) • v j := by
            have ht' : t = 1 - u := by linarith
            rw [ht']
            calc u • a + (1 - u) • b = b - u • (b - a) := by module
              _ = b - u • (s • v j) := by rw [hba_eq]
              _ = b - (u * s) • v j := by rw [smul_smul]
          rw [hpt_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hcx
          have hdot_pos : 0 < v j ⬝ᵥ v j := dotProduct_self_pos hvj_ne
          have hus0 : u * s * (v j ⬝ᵥ v j) = 0 := by linarith
          have hu0 : u = 0 := by
            rcases mul_eq_zero.mp hus0 with h1 | h2
            · exact (mul_eq_zero.mp h1).resolve_right hs_pos.ne'
            · exact absurd h2 hdot_pos.ne'
          rw [hpt_eq, hu0, zero_mul, zero_smul, sub_zero]
    have haV : IsVertex P a := hmin.poly_eq ▸ isVertex_of_isFace S (hmin.poly_eq ▸ hF_face)
      ⟨hF_seg ▸ subset_convexHull ℚ _ (by simp), hF_isFace_a⟩
    have hbV : IsVertex P b := hmin.poly_eq ▸ isVertex_of_isFace S (hmin.poly_eq ▸ hF_face)
      ⟨hF_seg ▸ subset_convexHull ℚ _ (by simp), hF_isFace_b⟩
    have hab_ne : a ≠ b := by
      intro h; have := sub_eq_zero.mpr h.symm
      rw [hba_eq] at this
      exact hvj_ne ((smul_eq_zero.mp this).resolve_left hs_pos.ne')
    have hadj : IsAdjacent P b a :=
      ⟨hab_ne.symm, hbV, haV, by rw [Set.pair_comm]; exact hF_seg ▸ hF_face⟩
    exact ⟨hg_nz, Or.inr ⟨b, a, hadj, c₀ * s⁻¹, mul_ne_zero hc₀ (inv_ne_zero hs_pos.ne'),
      by rw [hba_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one, map_smul]⟩⟩
  · intro hg_edge
    refine ⟨isEdgeDir_isPolyCircuit hP hPne hg_edge, ?_⟩
    obtain ⟨h, _, hh_circ, hh_eq⟩ :=
      lemma1_edgeDir_inherited (hypercubeSys m) (hypercubeSys_isPointed m)
        ((hypercubeSys_poly m).symm ▸ hQne) π ((hypercubeSys_poly m).symm ▸ hg_edge)
    exact ⟨h, (isPolyCircuit_iff_isCircuit (hypercubeSys_isMinimalDesc m).1 h).mpr hh_circ, hh_eq⟩

private theorem polyP_affDim {n : ℕ} (hn : 3 ≤ n) : affDim (polyP n) = n := by
  have h0 : (0 : Fin n → ℚ) ∈ polyP n := by
    rw [mem_polyP_iff hn, mem_coneR_iff hn]
    exact ⟨⟨fun _ => le_rfl, by simp⟩, by simp⟩
  have hdir : ∀ i : Fin n, stdBasis i ∈ affDir (polyP n) := by
    intro i
    by_cases hi2 : i.val = 2
    · have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hi2
      rw [hi_eq]
      have h1 : (stdBasis ⟨0, by omega⟩ + stdBasis ⟨2, by omega⟩ : Fin n → ℚ) ∈ polyP n := by
        rw [mem_polyP_iff hn, mem_coneR_iff hn]
        refine ⟨⟨fun k => by simp [stdBasis_apply]; split_ifs <;> norm_num, ?_⟩, ?_⟩
        · simp [stdBasis_apply, Fin.ext_iff]
        · simp only [Pi.add_apply]; rw [Finset.sum_add_distrib]
          simp only [stdBasis_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
      have h0' : (stdBasis ⟨0, by omega⟩ : Fin n → ℚ) ∈ polyP n := by
        rw [mem_polyP_iff hn, mem_coneR_iff hn]
        refine ⟨⟨fun k => by simp [stdBasis_apply]; split_ifs <;> norm_num, ?_⟩, ?_⟩
        · simp [stdBasis_apply, Fin.ext_iff]
        · simp [stdBasis_apply]
      have hdiff : (stdBasis ⟨0, by omega⟩ + stdBasis ⟨2, by omega⟩) - stdBasis ⟨0, by omega⟩ =
          (stdBasis ⟨2, by omega⟩ : Fin n → ℚ) := by abel
      rw [← hdiff]
      exact Submodule.subset_span ⟨_, h1, _, h0', rfl⟩
    · have hi_mem : (stdBasis i : Fin n → ℚ) ∈ polyP n := by
        rw [mem_polyP_iff hn, mem_coneR_iff hn]
        refine ⟨⟨fun k => by simp [stdBasis_apply]; split_ifs <;> norm_num, ?_⟩, ?_⟩
        · have hne2 : (⟨2, by omega⟩ : Fin n) ≠ i := Fin.ne_of_val_ne (Ne.symm hi2)
          simp [stdBasis_apply, hne2]
          split_ifs <;> norm_num
        · simp [stdBasis_apply]
      have : stdBasis i = stdBasis i - (0 : Fin n → ℚ) := (sub_zero _).symm
      rw [this]; exact Submodule.subset_span ⟨_, hi_mem, _, h0, rfl⟩
  have htop : affDir (polyP n) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_eq : v = ∑ i : Fin n, v i • stdBasis i := by
      ext j; simp [Finset.sum_apply, stdBasis_apply]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hdir i)
  unfold affDim; rw [htop, finrank_top, Module.finrank_fin_fun]

private theorem piNMLM_col_entry_0123 {n m : ℕ} (hn : 3 ≤ n) (_hm : n + 1 ≤ m) {j : Fin m}
    (_hj : j.val ≤ n) :
    (j.val = 0 → piNMLM n m (stdBasis j) = (2 : ℚ) • stdBasis ⟨0, by omega⟩) ∧
    (j.val = 1 → piNMLM n m (stdBasis j) = stdBasis ⟨0, by omega⟩ + stdBasis ⟨2, by omega⟩) ∧
    (j.val = 2 → piNMLM n m (stdBasis j) = (2 : ℚ) • stdBasis ⟨1, by omega⟩) ∧
    (j.val = 3 → piNMLM n m (stdBasis j) = stdBasis ⟨1, by omega⟩ + stdBasis ⟨2, by omega⟩) := by
  have hmv : ∀ r : Fin n, piNMLM n m (stdBasis j) r = piNM n m r j := fun r => by
    change (∑ k : Fin m, piNM n m r k * stdBasis j k) = piNM n m r j
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [stdBasis_apply, hkj])
      (fun hj => absurd (Finset.mem_univ j) hj)]
    simp [stdBasis_apply]
  refine ⟨fun hj0 => funext fun r => ?_, fun hj1 => funext fun r => ?_,
    fun hj2 => funext fun r => ?_, fun hj3 => funext fun r => ?_⟩
  · rw [hmv r]
    simp only [piNM, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, Fin.ext_iff]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr <;>
      split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [hmv r]
    simp only [piNM, Matrix.of_apply, Pi.add_apply, stdBasis_apply, Fin.ext_iff]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr <;>
      split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [hmv r]
    simp only [piNM, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, Fin.ext_iff]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr <;>
      split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [hmv r]
    simp only [piNM, Matrix.of_apply, Pi.add_apply, stdBasis_apply, Fin.ext_iff]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr <;>
      split_ifs <;> first | (exfalso; omega) | norm_num

private theorem polyP_pair_not_circuit {n : ℕ} (hn : 3 ≤ n) (s1 s2 : ℚ)
    (hs : (s1 = 2 ∧ s2 = -1) ∨ (s1 = 1 ∧ s2 = -2)) :
    ¬ IsPolyCircuit (polyP n)
      (s1 • stdBasis ⟨0, by omega⟩ + s2 • stdBasis ⟨1, by omega⟩ +
        (if s1 = 2 then (-1 : ℚ) else 1) • stdBasis ⟨2, by omega⟩) := by
  intro hg
  have h0n : 0 < n := by omega
  have h1n : 1 < n := by omega
  have h2n : 2 < n := by omega
  let g0 : Fin n → ℚ := s1 • stdBasis ⟨0, h0n⟩ + s2 • stdBasis ⟨1, h1n⟩ +
    (if s1 = 2 then (-1 : ℚ) else 1) • stdBasis ⟨2, h2n⟩
  have hPrat : IsRationalPolyhedron (polyP n) :=
    (polyPSys_isMinimalDesc hn).1.poly_eq ▸ (polyPSys n).isRationalPolyhedron
  have hPne : (polyP n).Nonempty := (polyP_bounded_nonempty hn).2
  obtain ⟨p, q, S, hmin⟩ := exists_minimalDesc hPrat hPne
  have hpt : IsPointed S :=
    S.isPointed_of_isBounded (hmin.poly_eq.symm ▸ hPne) (hmin.poly_eq ▸ (polyP_bounded_nonempty hn).1)
  have hgS : IsCircuit S g0 := (isPolyCircuit_iff_isCircuit hmin g0).mp hg
  let h : Fin n → ℚ := stdBasis ⟨0, h0n⟩ - stdBasis ⟨1, h1n⟩
  have hA : S.A *ᵥ h = 0 := by
    have h0 : (0 : Fin n → ℚ) ∈ polyP n := by
      rw [mem_polyP_iff hn, mem_coneR_iff hn]
      exact ⟨⟨fun _ => le_rfl, by simp⟩, by simp⟩
    have h1 : (stdBasis ⟨0, h0n⟩ : Fin n → ℚ) ∈ polyP n := by
      rw [mem_polyP_iff hn, mem_coneR_iff hn]
      refine ⟨⟨fun k => by simp [stdBasis_apply]; split_ifs <;> norm_num, ?_⟩, ?_⟩
      · simp [stdBasis_apply, Fin.ext_iff]
      · simp [stdBasis_apply]
    have h2 : (stdBasis ⟨1, h1n⟩ : Fin n → ℚ) ∈ polyP n := by
      rw [mem_polyP_iff hn, mem_coneR_iff hn]
      refine ⟨⟨fun k => by simp [stdBasis_apply]; split_ifs <;> norm_num, ?_⟩, ?_⟩
      · simp [stdBasis_apply, Fin.ext_iff]
      · simp [stdBasis_apply]
    have hA1 : S.A *ᵥ (stdBasis ⟨0, h0n⟩ : Fin n → ℚ) = S.A *ᵥ 0 :=
      (hmin.poly_eq ▸ h1).1.trans (hmin.poly_eq ▸ h0).1.symm
    have hA2 : S.A *ᵥ (stdBasis ⟨1, h1n⟩ : Fin n → ℚ) = S.A *ᵥ 0 :=
      (hmin.poly_eq ▸ h2).1.trans (hmin.poly_eq ▸ h0).1.symm
    rw [Matrix.mulVec_sub, hA1, hA2, sub_self]
  have hsub : supp (S.B *ᵥ h) ⊆ supp (S.B *ᵥ g0) := by
    intro r hr
    rw [mem_supp_iff] at hr ⊢
    intro h0
    apply hr
    let c : Fin n → ℚ := S.B r
    let δ : ℚ := S.d r
    let F : Set (Fin n → ℚ) := {x ∈ polyP n | c ⬝ᵥ x = δ}
    have hFac : IsFacet (polyP n) F := by
      change IsFacet (polyP n) {x ∈ polyP n | (S.B *ᵥ x) r = S.d r}
      exact hmin.row_facet r
    have hval : ∀ x ∈ polyP n, c ⬝ᵥ x ≤ δ := fun x hx => (hmin.poly_eq ▸ hx).2 r
    have hdimP : affDim (polyP n) = n := polyP_affDim hn
    have hdimF : affDim F = n - 1 := by
      have := hFac.2.2.2; rw [hdimP] at this; omega
    have hsum_e : ∀ u : Fin n, ∑ k : Fin n, stdBasis u k = 1 := fun u => by
      rw [Finset.sum_eq_single u (fun k _ hku => by simp [stdBasis_apply, hku])
        (fun hu => absurd (Finset.mem_univ u) hu)]
      simp [stdBasis_apply]
    have hc_eq : c ⟨0, h0n⟩ = c ⟨1, h1n⟩ := by
      by_contra hne
      have hswap : ∀ (a b : Fin n), a.val < 2 → b.val < 2 → a ≠ b →
          c a < c b → False := fun a b ha2 hb2 hab hlt => by
        have hx0 : ∀ x ∈ F, x a = 0 := fun x hx => by
          by_contra hxa
          have hx_nn : 0 ≤ x a := ((mem_coneR_iff hn x).mp ((mem_polyP_iff hn x).mp hx.1).1).1 a
          have hxa_pos : 0 < x a := lt_of_le_of_ne hx_nn (Ne.symm hxa)
          let x' : Fin n → ℚ := x - x a • stdBasis a + x a • stdBasis b
          have hx'P : x' ∈ polyP n := by
            rw [mem_polyP_iff hn, mem_coneR_iff hn]
            refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
            · change 0 ≤ x k - x a * stdBasis a k + x a * stdBasis b k
              have hxk : 0 ≤ x k :=
                ((mem_coneR_iff hn x).mp ((mem_polyP_iff hn x).mp hx.1).1).1 k
              by_cases hka : k = a
              · subst hka; simp [stdBasis_apply, hab]
              · by_cases hkb : k = b
                · subst hkb; simp [stdBasis_apply, hka]; linarith
                · simp [stdBasis_apply, hka, hkb]; linarith
            · change x ⟨2, h2n⟩ - x a * stdBasis a ⟨2, h2n⟩ + x a * stdBasis b ⟨2, h2n⟩ ≤
                (x ⟨0, h0n⟩ - x a * stdBasis a ⟨0, h0n⟩ + x a * stdBasis b ⟨0, h0n⟩) +
                (x ⟨1, h1n⟩ - x a * stdBasis a ⟨1, h1n⟩ + x a * stdBasis b ⟨1, h1n⟩)
              have h2a : (⟨2, h2n⟩ : Fin n) ≠ a := Fin.ne_of_val_ne (Nat.ne_of_gt ha2)
              have h2b : (⟨2, h2n⟩ : Fin n) ≠ b := Fin.ne_of_val_ne (Nat.ne_of_gt hb2)
              have hx2 := ((mem_coneR_iff hn x).mp ((mem_polyP_iff hn x).mp hx.1).1).2
              simp only [stdBasis_apply, h2a, h2b, ↓reduceIte]
              rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1 <;>
                rcases (by omega : b.val = 0 ∨ b.val = 1) with hb0 | hb1
              · exact absurd (Fin.ext (ha0.trans hb0.symm)) hab
              · have ha' : a = ⟨0, h0n⟩ := Fin.ext ha0
                have hb' : b = ⟨1, h1n⟩ := Fin.ext hb1
                rw [ha', hb']; simp [Fin.ext_iff]; linarith
              · have ha' : a = ⟨1, h1n⟩ := Fin.ext ha1
                have hb' : b = ⟨0, h0n⟩ := Fin.ext hb0
                rw [ha', hb']; simp [Fin.ext_iff]; linarith
              · exact absurd (Fin.ext (ha1.trans hb1.symm)) hab
            · have hxsum := ((mem_polyP_iff hn x).mp hx.1).2
              have hsum_eq : ∑ k : Fin n, x' k = ∑ k : Fin n, x k := by
                have h' : ∀ k : Fin n, x' k = x k - x a * stdBasis a k + x a * stdBasis b k :=
                  fun _ => rfl
                rw [Finset.sum_congr rfl fun k _ => h' k, Finset.sum_add_distrib,
                  Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_e a, hsum_e b]
                ring
              linarith
          have hcx' : c ⬝ᵥ x' = δ + x a * (c b - c a) := by
            dsimp [x']
            rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
              smul_eq_mul, hx.2]
            have hc_e : ∀ u : Fin n, c ⬝ᵥ stdBasis u = c u := fun u => by
              simp [dotProduct, stdBasis_apply]
            rw [hc_e a, hc_e b]; ring
          linarith [hval x' hx'P, mul_pos hxa_pos (sub_pos.mpr hlt)]
        let φ : (Fin n → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj a
        have hle_ker : affDir F ≤ LinearMap.ker φ := Submodule.span_le.mpr fun w hw => by
          rcases hw with ⟨x, hx, y, hy, rfl⟩
          change (x - y) a = 0
          rw [Pi.sub_apply, hx0 x hx, hx0 y hy, sub_self]
        have hker_dim : Module.finrank ℚ (LinearMap.ker φ) = n - 1 := by
          have hr : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun r _ =>
            ⟨r • stdBasis a, by change (r • stdBasis a) a = r; simp [stdBasis_apply]⟩
          have hfn := LinearMap.finrank_range_add_finrank_ker φ
          rw [hr, finrank_top, Module.finrank_self ℚ, Module.finrank_fin_fun] at hfn
          omega
        have heq_ker : affDir F = LinearMap.ker φ :=
          Submodule.eq_of_le_of_finrank_eq hle_ker (by change affDim F = _; rw [hdimF, hker_dim])
        have hck : ∀ k : Fin n, k ≠ a → c k = 0 := fun k hka => by
          have hk_ker : stdBasis k ∈ LinearMap.ker φ := by
            change stdBasis k a = 0; simp [stdBasis_apply, hka.symm]
          rw [← heq_ker] at hk_ker
          have hcw : ∀ w ∈ affDir F, c ⬝ᵥ w = 0 := fun w hw => by
            refine Submodule.span_induction (p := fun u _ => c ⬝ᵥ u = 0) ?_
              (dotProduct_zero c) ?_ ?_ hw
            · rintro _ ⟨x, hx, y, hy, rfl⟩; rw [dotProduct_sub, hx.2, hy.2, sub_self]
            · intro _ _ _ _ ha' hb'; rw [dotProduct_add, ha', hb', add_zero]
            · intro r _ _ ha'; rw [dotProduct_smul, smul_eq_mul, ha', mul_zero]
          have hc_e : c ⬝ᵥ stdBasis k = c k := by simp [dotProduct, stdBasis_apply]
          rw [← hc_e]; exact hcw (stdBasis k) hk_ker
        have hc0g : c ⬝ᵥ (s1 • stdBasis ⟨0, h0n⟩ + s2 • stdBasis ⟨1, h1n⟩ +
            (if s1 = 2 then (-1 : ℚ) else 1) • stdBasis ⟨2, h2n⟩) = 0 := h0
        have hc_e : ∀ u : Fin n, c ⬝ᵥ stdBasis u = c u := fun u => by
          simp [dotProduct, stdBasis_apply]
        rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hc_e, hc_e, hc_e] at hc0g
        have h2a : (⟨2, h2n⟩ : Fin n) ≠ a := Fin.ne_of_val_ne (Nat.ne_of_gt ha2)
        have hc2 : c ⟨2, h2n⟩ = 0 := hck ⟨2, h2n⟩ h2a
        have hcb : c b = 0 := hck b hab.symm
        have hab_val : a.val ≠ b.val := Fin.val_ne_of_ne hab
        rcases (by omega : a.val = 0 ∨ a.val = 1) with ha0 | ha1
        · have ha' : a = ⟨0, h0n⟩ := Fin.ext ha0
          have hb' : b = ⟨1, h1n⟩ := Fin.ext (by dsimp; omega)
          rw [ha', hb'] at hlt; rw [hb'] at hcb
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcb, hc2] at hc0g <;> linarith
        · have ha' : a = ⟨1, h1n⟩ := Fin.ext ha1
          have hb' : b = ⟨0, h0n⟩ := Fin.ext (by dsimp; omega)
          rw [ha', hb'] at hlt; rw [hb'] at hcb
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcb, hc2] at hc0g <;> linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hswap ⟨0, h0n⟩ ⟨1, h1n⟩ Nat.zero_lt_two Nat.one_lt_two
          (Fin.ne_of_val_ne Nat.zero_ne_one) hlt
      · exact hswap ⟨1, h1n⟩ ⟨0, h0n⟩ Nat.one_lt_two Nat.zero_lt_two
          (Fin.ne_of_val_ne Nat.one_ne_zero) hgt
    change c ⬝ᵥ (stdBasis ⟨0, h0n⟩ - stdBasis ⟨1, h1n⟩) = 0
    have hc_e : ∀ u : Fin n, c ⬝ᵥ stdBasis u = c u := fun u => by
      simp [dotProduct, stdBasis_apply]
    rw [dotProduct_sub, hc_e, hc_e, hc_eq, sub_self]
  obtain ⟨t, ht⟩ := circuit_support_sub_eq_smul hpt hgS hA hsub
  have ht0 := congrFun ht ⟨0, h0n⟩
  have ht2 := congrFun ht ⟨2, h2n⟩
  simp only [h, g0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
    Fin.ext_iff] at ht0 ht2
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at ht0 ht2 <;> linarith

/-- **BB23 Theorem 1 (Minimal Counterexamples for Bounded & Unbounded Extensions):** For all
`m > n ≥ 3`, there exist full-dimensional pointed polyhedra `P ⊆ ℚ^n`, `Q ⊆ ℚ^m`, and a linear
map `π = piNMLM n m` with `π(Q) = P` such that `C(P) ⊈ π(C(Q))` — realized boundedly by both
`Q = hypercube m` (`Lemma 4`) and `Q = unitSimplex m` (`Lemma 5`), and unboundedly by
`Q = orthantCone m` (`Lemma 3`) — and all inherited circuits of `P` are edge directions. -/
theorem thm1_noninheritance_polytope_and_cone {m n : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    -- (a) Hypercube extension (`Lemma 4`)
    (IsRationalPolyhedron (piCube n m) ∧ IsBounded (piCube n m) ∧ (piCube n m).Nonempty ∧
      affDim (piCube n m) = n ∧ piNMLM n m '' hypercube m = piCube n m ∧
      IsPolyCircuit (piCube n m) (stdBasis ⟨2, by omega⟩) ∧
      stdBasis ⟨2, by omega⟩ ∉ piNMLM n m '' {h | IsPolyCircuit (hypercube m) h} ∧
      ∀ g, (IsPolyCircuit (piCube n m) g ∧ g ∈ piNMLM n m '' {h | IsPolyCircuit (hypercube m) h}) ↔
        IsEdgeDir (piCube n m) g) ∧
    -- (b) Simplex extension (`Lemma 5`)
    (IsRationalPolyhedron (polyP n) ∧ IsBounded (polyP n) ∧ (polyP n).Nonempty ∧
      affDim (polyP n) = n ∧ piNMLM n m '' unitSimplex m = polyP n ∧
      IsPolyCircuit (polyP n) (stdBasis ⟨2, by omega⟩) ∧
      stdBasis ⟨2, by omega⟩ ∉ piNMLM n m '' {h | IsPolyCircuit (unitSimplex m) h} ∧
      ∀ g, (IsPolyCircuit (polyP n) g ∧
          g ∈ piNMLM n m '' {h | IsPolyCircuit (unitSimplex m) h}) ↔
        IsEdgeDir (polyP n) g) ∧
    -- (c) Simplicial cone extension (`Lemma 3`)
    (IsRationalPolyhedron (coneR n) ∧ IsPointed (coneRSys n) ∧ (coneR n).Nonempty ∧
      affDim (coneR n) = n ∧ piNMLM n m '' orthantCone m = coneR n ∧
      IsPolyCircuit (coneR n) (stdBasis ⟨2, by omega⟩) ∧
      stdBasis ⟨2, by omega⟩ ∉ piNMLM n m '' {h | IsPolyCircuit (orthantCone m) h} ∧
      ∀ g, (IsPolyCircuit (coneR n) g ∧
          g ∈ piNMLM n m '' {h | IsPolyCircuit (orthantCone m) h}) ↔
        IsEdgeDir (coneR n) g) := by
  have hdimP : affDim (polyP n) = n := polyP_affDim hn
  have hdim_cube : affDim (piCube n m) = n := by
    have hle : affDim (polyP n) ≤ affDim (piCube n m) := affDim_mono (polyP_sub_piCube hn hm)
    linarith [affDim_le (piCube n m)]
  have hdim_cone : affDim (coneR n) = n := by
    have hle : affDim (piCube n m) ≤ affDim (coneR n) := affDim_mono (piCube_sub_coneR hn hm)
    linarith [affDim_le (coneR n)]
  refine ⟨⟨piCube_isRationalPolyhedron hn hm, piCube_bounded_nonempty hn hm |>.1,
      piCube_bounded_nonempty hn hm |>.2, hdim_cube, rfl, e2_isCircuit_piCube hn hm,
      BB23ParametricAndDisjointConstructionsCore.e2_not_mem_piNM_hypercube_circuits hn hm,
      fun g => ?_⟩,
    ⟨(polyPSys_isMinimalDesc hn).1.poly_eq ▸ (polyPSys n).isRationalPolyhedron,
      polyP_bounded_nonempty hn |>.1, polyP_bounded_nonempty hn |>.2, hdimP,
      piNM_unitSimplex_eq hn hm, e2_isCircuit_polyP hn,
      e2_not_mem_piNM_unitSimplex_circuits hn hm, fun g => ?_⟩,
    ⟨(coneRSys_isMinimalDesc hn).1.poly_eq ▸ (coneRSys n).isRationalPolyhedron,
      coneRSys_isPointed hn, ⟨0, by rw [mem_coneR_iff hn]; simp⟩, hdim_cone,
      piNM_orthant_eq hn hm, e2_isCircuit_coneR hn,
      e2_not_mem_piNM_orthant_circuits hn hm, fun g => ?_⟩⟩
  · exact cor4_hypercube_circuits_inter (piNMLM n m) g
  · constructor
    · rintro ⟨hgP, h, hhS, rfl⟩
      have hmn1 : 1 ≤ m := by omega
      have hg_nz : piNMLM n m h ≠ 0 :=
        ((isPolyCircuit_iff_isCircuit (polyPSys_isMinimalDesc hn).1 _).mp hgP).2.1
      rcases (unitSimplex_circuits hmn1 h).mp hhS with
          ⟨i, c, hc, rfl⟩ | ⟨i, j, c, hij, hc, rfl⟩
      · rw [map_smul]
        by_cases hi : i.val ≤ n
        · have hi_edge := (polyP_col_isVertex_and_isEdgeDir hn hm i hi).2
          exact isEdgeDir_smul hc hi_edge
        · exfalso; apply hg_nz
          rw [map_smul, piNMLM_stdBasis_gt_n hn hm (Nat.lt_of_not_ge hi), smul_zero]
      · rw [map_smul, map_sub]
        by_cases hi : i.val ≤ n <;> by_cases hj : j.val ≤ n
        · by_cases hpair : (i.val = 0 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) ∨
              (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1)
          · exfalso
            have hcirc0 : IsPolyCircuit (polyP n) (piNMLM n m (stdBasis i - stdBasis j)) := by
              have h0 := isPolyCircuit_smul (inv_ne_zero hc) hgP
              rwa [← map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h0
            rw [map_sub] at hcirc0
            have hi_eval := piNMLM_col_entry_0123 hn hm hi
            have hj_eval := piNMLM_col_entry_0123 hn hm hj
            rcases hpair with ⟨hi0, hj3⟩ | ⟨hi3, hj0⟩ | ⟨hi1, hj2⟩ | ⟨hi2, hj1⟩
            · rw [hi_eval.1 hi0, hj_eval.2.2.2 hj3] at hcirc0
              have hvec : ((2 : ℚ) • stdBasis ⟨0, by omega⟩ -
                  (stdBasis ⟨1, by omega⟩ + stdBasis ⟨2, by omega⟩) : Fin n → ℚ) =
                  (2 : ℚ) • stdBasis ⟨0, by omega⟩ + (-1 : ℚ) • stdBasis ⟨1, by omega⟩ +
                    (-1 : ℚ) • stdBasis ⟨2, by omega⟩ := by
                ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [hvec] at hcirc0
              exact polyP_pair_not_circuit hn 2 (-1) (Or.inl ⟨rfl, rfl⟩) (by simpa using hcirc0)
            · rw [hi_eval.2.2.2 hi3, hj_eval.1 hj0] at hcirc0
              have hcirc_neg := isPolyCircuit_smul (by norm_num : (-1 : ℚ) ≠ 0) hcirc0
              have hvec : ((-1 : ℚ) • ((stdBasis ⟨1, by omega⟩ + stdBasis ⟨2, by omega⟩) -
                  (2 : ℚ) • stdBasis ⟨0, by omega⟩) : Fin n → ℚ) =
                  (2 : ℚ) • stdBasis ⟨0, by omega⟩ + (-1 : ℚ) • stdBasis ⟨1, by omega⟩ +
                    (-1 : ℚ) • stdBasis ⟨2, by omega⟩ := by
                ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [hvec] at hcirc_neg
              exact polyP_pair_not_circuit hn 2 (-1) (Or.inl ⟨rfl, rfl⟩) (by simpa using hcirc_neg)
            · rw [hi_eval.2.1 hi1, hj_eval.2.2.1 hj2] at hcirc0
              have hvec : ((stdBasis ⟨0, by omega⟩ + stdBasis ⟨2, by omega⟩) -
                  (2 : ℚ) • stdBasis ⟨1, by omega⟩ : Fin n → ℚ) =
                  (1 : ℚ) • stdBasis ⟨0, by omega⟩ + (-2 : ℚ) • stdBasis ⟨1, by omega⟩ +
                    (1 : ℚ) • stdBasis ⟨2, by omega⟩ := by
                ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [hvec] at hcirc0
              exact polyP_pair_not_circuit hn 1 (-2) (Or.inr ⟨rfl, rfl⟩) (by simpa using hcirc0)
            · rw [hi_eval.2.2.1 hi2, hj_eval.2.1 hj1] at hcirc0
              have hcirc_neg := isPolyCircuit_smul (by norm_num : (-1 : ℚ) ≠ 0) hcirc0
              have hvec : ((-1 : ℚ) • ((2 : ℚ) • stdBasis ⟨1, by omega⟩ -
                  (stdBasis ⟨0, by omega⟩ + stdBasis ⟨2, by omega⟩)) : Fin n → ℚ) =
                  (1 : ℚ) • stdBasis ⟨0, by omega⟩ + (-2 : ℚ) • stdBasis ⟨1, by omega⟩ +
                    (1 : ℚ) • stdBasis ⟨2, by omega⟩ := by
                ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [hvec] at hcirc_neg
              exact polyP_pair_not_circuit hn 1 (-2) (Or.inr ⟨rfl, rfl⟩) (by simpa using hcirc_neg)
          · rw [← map_sub]
            exact isEdgeDir_smul hc (polyP_col_diff_isEdgeDir hn hm hi hj hij
              (fun h => hpair (Or.inl h)) (fun h => hpair (Or.inr (Or.inl h)))
              (fun h => hpair (Or.inr (Or.inr (Or.inl h))))
              (fun h => hpair (Or.inr (Or.inr (Or.inr h)))))
        · rw [piNMLM_stdBasis_gt_n hn hm (Nat.lt_of_not_ge hj), sub_zero]
          exact isEdgeDir_smul hc (polyP_col_isVertex_and_isEdgeDir hn hm i hi).2
        · rw [piNMLM_stdBasis_gt_n hn hm (Nat.lt_of_not_ge hi), zero_sub, ← neg_one_smul ℚ]
          exact isEdgeDir_smul hc (isEdgeDir_smul (by norm_num : (-1 : ℚ) ≠ 0)
            (polyP_col_isVertex_and_isEdgeDir hn hm j hj).2)
        · exfalso; apply hg_nz
          rw [map_smul, map_sub, piNMLM_stdBasis_gt_n hn hm (Nat.lt_of_not_ge hi),
            piNMLM_stdBasis_gt_n hn hm (Nat.lt_of_not_ge hj), sub_self, smul_zero]
    · intro hg_edge
      have hSne : (unitSimplex m).Nonempty := ⟨0, fun _ => le_rfl, by simp⟩
      refine ⟨isEdgeDir_isPolyCircuit
          ((polyPSys_isMinimalDesc hn).1.poly_eq ▸ (polyPSys n).isRationalPolyhedron)
          (polyP_bounded_nonempty hn).2 hg_edge, ?_⟩
      obtain ⟨h, _, hh_circ, hh_eq⟩ := lemma1_edgeDir_inherited (unitSimplexSys m)
        (unitSimplexSys_isPointed m) ((unitSimplexSys_poly m).symm ▸ hSne) (piNMLM n m)
        ((unitSimplexSys_poly m).symm ▸ (piNM_unitSimplex_eq hn hm).symm ▸ hg_edge)
      have hmn1 : 1 ≤ m := by omega
      exact ⟨h, (isPolyCircuit_iff_isCircuit (unitSimplexSys_isMinimalDesc hmn1).1 h).mpr hh_circ,
        hh_eq⟩
  · constructor
    · rintro ⟨hgP, h, hhO, rfl⟩
      have hg_nz : piNMLM n m h ≠ 0 :=
        ((isPolyCircuit_iff_isCircuit (coneRSys_isMinimalDesc hn).1 _).mp hgP).2.1
      rcases (orthantCone_circuits m h).mp hhO with ⟨j, c, hc, rfl⟩
      rw [map_smul]
      by_cases hj : j.val ≤ n
      · have hray := isExtremeRay_piNM_col_coneR hn hm hj
        exact isEdgeDir_smul hc ⟨hray.1, Or.inl ⟨_, hray, 1, one_ne_zero, (one_smul _ _).symm⟩⟩
      · exfalso; apply hg_nz
        rw [map_smul, piNMLM_stdBasis_gt_n hn hm (Nat.lt_of_not_ge hj), smul_zero]
    · intro hg_edge
      have hOne : (orthantCone m).Nonempty := ⟨0, fun _ => le_rfl⟩
      refine ⟨isEdgeDir_isPolyCircuit
          ((coneRSys_isMinimalDesc hn).1.poly_eq ▸ (coneRSys n).isRationalPolyhedron)
          ⟨0, by rw [mem_coneR_iff hn]; simp⟩ hg_edge, ?_⟩
      obtain ⟨h, _, hh_circ, hh_eq⟩ := lemma1_edgeDir_inherited (orthantSys m)
        (orthantSys_isPointed m) ((orthantSys_poly m).symm ▸ hOne) (piNMLM n m)
        ((orthantSys_poly m).symm ▸ (piNM_orthant_eq hn hm).symm ▸ hg_edge)
      exact ⟨h, (isPolyCircuit_iff_isCircuit (orthantSys_isMinimalDesc m).1 h).mpr hh_circ, hh_eq⟩

/-- **BB23 Theorem 2 (Exponential Circuit Non-Inheritance Gap):** For all `n ≥ 3`, setting
`d = n - 1 ≥ 2` and `m = 4 * d * (d - 1)`, there exist pointed rational polyhedra
`P ⊆ ℚ^n`, `Q = orthantCone m ⊆ ℚ^m`, and a linear map `π : ℚ^m →ₗ[ℚ] ℚ^n` with `π(Q) = P`
such that `C(Q)` has at most `4 * (n - 1) * (n - 2)` (`O(n^2)`) unique circuit directions while
`C(P)` contains `2 ^ (n - 1)` (`2^{Ω(n)}`) pairwise linearly independent non-inherited
circuits. -/
theorem thm2_exponential_circuit_gap {n : ℕ} (hn : 3 ≤ n) :
    let d : ℕ := n - 1
    let m : ℕ := 4 * d * (d - 1)
    ∃ (P : Set (Fin n → ℚ)) (Q : Set (Fin m → ℚ)) (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)),
      IsRationalPolyhedron P ∧ IsRationalPolyhedron Q ∧ P.Nonempty ∧ Q.Nonempty ∧
      affDim P = n ∧ π '' Q = P ∧
      (∃ F_Q : Finset (Fin m → ℚ), F_Q.card ≤ 4 * (n - 1) * (n - 2) ∧
        (∀ h ∈ F_Q, IsPolyCircuit Q h) ∧
        ∀ h, IsPolyCircuit Q h → ∃ c : ℚ, c ≠ 0 ∧ ∃ f ∈ F_Q, h = c • f) ∧
      (∃ reps : (Fin d → Bool) → (Fin n → ℚ),
        (∀ b : Fin d → Bool, IsPolyCircuit P (reps b) ∧
          reps b ∉ π '' {h | IsPolyCircuit Q h}) ∧
        (∀ b1 b2 : Fin d → Bool, ∀ c : ℚ, c • reps b1 = reps b2 → b1 = b2)) := by
  intro d m
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hdim_eq : d + 1 = n := by dsimp [d]; omega
  let e : (Fin (d + 1) → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) := castFinLE hdim_eq
  let Q : Set (Fin m → ℚ) := orthantCone m
  let π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) := e.toLinearMap.comp (homQPrimeLM d)
  let P : Set (Fin n → ℚ) := π '' Q
  have hhom := homQPrime_circuits_noninherited hd
  have hQ_rat : IsRationalPolyhedron Q := by
    dsimp [Q]; rw [← orthantSys_poly m]; exact (orthantSys m).isRationalPolyhedron
  have hQ_ne : Q.Nonempty := ⟨0, fun _ => le_rfl⟩
  have hhom_rat : IsRationalPolyhedron (homPoly (qPrimeSys d)) :=
    (homSys_poly (qPrimeSys d)) ▸ (homSys (qPrimeSys d)).isRationalPolyhedron
  have hP_eq : (fun x => e.toLinearMap x + (0 : Fin n → ℚ)) '' homPoly (qPrimeSys d) = P := by
    change (fun x => e.toLinearMap x + (0 : Fin n → ℚ)) '' homPoly (qPrimeSys d) =
      (e.toLinearMap.comp (homQPrimeLM d)) '' Q
    simp only [add_zero]
    rw [LinearMap.coe_comp, Set.image_comp, hhom.2.2.2.1]
  have hP_rat : IsRationalPolyhedron P := IsRationalPolyhedron.image_linear hQ_rat π
  have hP_ne : P.Nonempty := hQ_ne.image π
  have hP_dim : affDim P = n := by
    rw [← hP_eq, affDim_image_affine_eq_of_inj (homPoly (qPrimeSys d)) e.toLinearMap 0
      (fun v _ hv => e.injective (by simpa using hv)), hhom.2.2.1]; omega
  refine ⟨P, Q, π, hP_rat, hQ_rat, hP_ne, hQ_ne, hP_dim, rfl, ?_, ?_⟩
  · refine ⟨Finset.univ.image stdBasis,
        le_trans Finset.card_image_le
          (by simp only [Finset.card_univ, Fintype.card_fin, m, d]
              exact le_of_eq (congrArg (fun k => 4 * (n - 1) * k) (by omega))), ?_, ?_⟩
    · intro h hh
      rcases Finset.mem_image.mp hh with ⟨j, _, rfl⟩
      exact (orthantCone_circuits m (stdBasis j)).mpr ⟨j, 1, one_ne_zero, by simp⟩
    · intro h hh
      rcases (orthantCone_circuits m h).mp hh with ⟨j, c, hc, rfl⟩
      exact ⟨c, hc, stdBasis j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, rfl⟩
  · let reps : (Fin d → Bool) → (Fin n → ℚ) := fun b =>
      e (consVec 1 ((3 / 4 : ℚ) • qPrimeSign b))
    refine ⟨reps, fun b => ⟨?_, ?_⟩, fun b1 b2 c hc => ?_⟩
    · exact (lemma2_affIso_circuits hhom_rat hhom.1 hP_rat hP_ne e.toLinearMap 0 hP_eq
        (fun x _ y _ h => e.injective (by simpa using h))).2.2.1
          (consVec 1 ((3 / 4 : ℚ) • qPrimeSign b)) (hhom.2.2.2.2 b).1
    · rintro ⟨h, hhQ, hh_eq⟩
      apply (hhom.2.2.2.2 b).2
      refine ⟨h, hhQ, e.injective ?_⟩
      simpa [π, reps] using hh_eq
    · have h1 : c • consVec 1 ((3 / 4 : ℚ) • qPrimeSign b1) =
          consVec 1 ((3 / 4 : ℚ) • qPrimeSign b2) := by
        apply e.injective
        rw [map_smul]; exact hc
      have h0 : c = 1 := by
        have := congrFun h1 0
        simpa [consVec] using this
      subst h0
      ext i
      have hi := congrFun h1 i.succ
      simp only [consVec, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, qPrimeSign] at hi
      by_cases h1b : b1 i = true <;> by_cases h2b : b2 i = true
      · rw [h1b, h2b]
      · simp [h1b, h2b] at hi; norm_num at hi
      · simp [h1b, h2b] at hi; norm_num at hi
      · have hf1 : b1 i = false := Bool.eq_false_iff.mpr h1b
        have hf2 : b2 i = false := Bool.eq_false_iff.mpr h2b
        rw [hf1, hf2]

end CorollariesOneAndFourAndThmOneAndTwo

section TheoremThree

private theorem isBounded_image_linear {m n : ℕ} {Q : Set (Fin m → ℚ)} (hQ : IsBounded Q)
    (T : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) : IsBounded (T '' Q) := by
  rcases hQ with ⟨B, hB⟩
  refine ⟨max B 0 * ∑ j : Fin m, ∑ k : Fin n, |T (stdBasis j) k|, fun x hx i => ?_⟩
  rcases hx with ⟨y, hy, rfl⟩
  have hy_eq : y = ∑ j : Fin m, y j • stdBasis j := by
    ext k; simp [Finset.sum_apply, stdBasis_apply]
  have h_eq : T y i = ∑ j : Fin m, y j * T (stdBasis j) i := by
    conv_lhs => rw [hy_eq, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [h_eq]
  calc |∑ j : Fin m, y j * T (stdBasis j) i|
      ≤ ∑ j : Fin m, |y j * T (stdBasis j) i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |y j| * |T (stdBasis j) i| :=
        Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin m, max B 0 * |T (stdBasis j) i| := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (le_trans (hB y hy j) (le_max_left _ _)) (abs_nonneg _)
    _ = max B 0 * ∑ j : Fin m, |T (stdBasis j) i| := (Finset.mul_sum _ _ _).symm
    _ ≤ max B 0 * ∑ j : Fin m, ∑ k : Fin n, |T (stdBasis j) k| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (fun k _ => abs_nonneg (T (stdBasis j) k)) (Finset.mem_univ i))
          (le_max_right _ _)

private theorem isFace_image_linear_inj {d n : ℕ} {P : Set (Fin d → ℚ)}
    (E : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (hEinj : Function.Injective E) :
    (∀ F ⊆ P, IsFace (E '' P) (E '' F) ↔ IsFace P F) ∧
      (∀ G, IsFace (E '' P) G → ∃ F ⊆ P, G = E '' F) := by
  have hL_ex := LinearMap.exists_leftInverse_of_injective E (LinearMap.ker_eq_bot.mpr hEinj)
  rcases hL_ex with ⟨L, hLE⟩
  have hLE_apply : ∀ x : Fin d → ℚ, L (E x) = x := fun x =>
    congrArg (fun f : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) => f x) hLE
  have hF_iff : ∀ F ⊆ P, IsFace (E '' P) (E '' F) ↔ IsFace P F := by
    intro F hFP
    constructor
    · rintro ⟨_, hEmpty | ⟨c', δ, hval, hEq⟩⟩
      · have hF_empty : F = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
          Set.notMem_empty (E x) (hEmpty ▸ ⟨x, hx, rfl⟩)
        rw [hF_empty]
        exact ⟨Set.empty_subset P, Or.inl rfl⟩
      · let c : Fin d → ℚ := fun i => c' ⬝ᵥ E (stdBasis i)
        have hc_eq : ∀ x : Fin d → ℚ, c ⬝ᵥ x = c' ⬝ᵥ E x := fun x => by
          have hx_eq : x = ∑ i : Fin d, x i • stdBasis i := by
            ext j; simp [Finset.sum_apply, stdBasis_apply]
          conv_rhs => rw [hx_eq, map_sum, dotProduct_sum]
          calc c ⬝ᵥ x = ∑ i : Fin d, c i * x i := rfl
            _ = ∑ i : Fin d, x i * (c' ⬝ᵥ E (stdBasis i)) :=
                Finset.sum_congr rfl fun i _ => by dsimp [c]; ring
            _ = ∑ i : Fin d, c' ⬝ᵥ (x i • E (stdBasis i)) :=
                Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
            _ = ∑ i : Fin d, c' ⬝ᵥ E (x i • stdBasis i) :=
                Finset.sum_congr rfl fun i _ => by rw [map_smul]
        refine ⟨hFP, Or.inr ⟨c, δ, fun x hx => (hc_eq x).symm ▸ hval (E x) ⟨x, hx, rfl⟩, ?_⟩⟩
        ext x
        simp only [Set.mem_sep_iff]
        constructor
        · intro hxF
          have hmem : E x ∈ {z ∈ E '' P | c' ⬝ᵥ z = δ} := hEq ▸ ⟨x, hxF, rfl⟩
          exact ⟨hFP hxF, (hc_eq x).trans hmem.2⟩
        · rintro ⟨hxP, hcx⟩
          have hmem : E x ∈ E '' F := by
            rw [hEq]
            exact ⟨⟨x, hxP, rfl⟩, (hc_eq x).symm.trans hcx⟩
          rcases hmem with ⟨y, hyF, hy_eq⟩
          exact hEinj hy_eq ▸ hyF
    · rintro ⟨_, rfl | ⟨c, δ, hval, hEq⟩⟩
      · exact ⟨by rw [Set.image_empty]; exact Set.empty_subset _, Or.inl (Set.image_empty E)⟩
      · let c' : Fin n → ℚ := fun k => ∑ i : Fin d, c i * L (stdBasis k) i
        have hc'_eq : ∀ x : Fin d → ℚ, c' ⬝ᵥ E x = c ⬝ᵥ x := fun x => by
          have hex : E x = ∑ k : Fin n, (E x k) • stdBasis k := by
            ext r; simp [Finset.sum_apply, stdBasis_apply]
          calc c' ⬝ᵥ E x = ∑ k : Fin n, (∑ i : Fin d, c i * L (stdBasis k) i) * E x k := rfl
            _ = ∑ i : Fin d, c i * (∑ k : Fin n, E x k * L (stdBasis k) i) := by
                simp_rw [Finset.sum_mul, mul_assoc]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ => by ring
            _ = ∑ i : Fin d, c i * L (E x) i := Finset.sum_congr rfl fun i _ => by
                congr 1; conv_rhs => rw [hex, map_sum, Finset.sum_apply]
                exact (Finset.sum_congr rfl fun k _ => by
                  rw [map_smul, Pi.smul_apply, smul_eq_mul]).symm
            _ = c ⬝ᵥ x := Finset.sum_congr rfl fun i _ => by rw [hLE_apply x]
        refine ⟨Set.image_mono hFP, Or.inr ⟨c', δ, ?_, ?_⟩⟩
        · rintro _ ⟨x, hxP, rfl⟩
          rw [hc'_eq x]; exact hval x hxP
        · ext z
          simp only [Set.mem_image]
          constructor
          · rintro ⟨x, hxF, rfl⟩
            have hmem : x ∈ {y ∈ P | c ⬝ᵥ y = δ} := hEq ▸ hxF
            exact ⟨⟨x, hmem.1, rfl⟩, (hc'_eq x).trans hmem.2⟩
          · rintro ⟨⟨x, hxP, rfl⟩, hcz⟩
            have hxF : x ∈ F := by rw [hEq]; exact ⟨hxP, (hc'_eq x).symm.trans hcz⟩
            exact ⟨x, hxF, rfl⟩
  refine ⟨hF_iff, fun G hG => ?_⟩
  refine ⟨E ⁻¹' G, fun x hx => ?_, ?_⟩
  · rcases hG.1 hx with ⟨y, hyP, hy_eq⟩
    exact hEinj hy_eq ▸ hyP
  · ext z
    simp only [Set.mem_image]
    constructor
    · intro hzG
      rcases hG.1 hzG with ⟨x, _, rfl⟩
      exact ⟨x, hzG, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx

private theorem isEdgeDir_image_linear_inj {d n : ℕ} {P : Set (Fin d → ℚ)} (hPne : P.Nonempty)
    (E : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ)) (hEinj : Function.Injective E) :
    (∀ g : Fin d → ℚ, IsEdgeDir (E '' P) (E g) ↔ IsEdgeDir P g) ∧
      (∀ h : Fin n → ℚ, IsEdgeDir (E '' P) h → h ∈ LinearMap.range E) := by
  have hF := isFace_image_linear_inj (P := P) E hEinj
  have hrec : ∀ r : Fin n → ℚ, r ∈ recSet (E '' P) ↔ ∃ r0 ∈ recSet P, E r0 = r := by
    intro r
    constructor
    · intro hr
      rcases hPne with ⟨x0, hx0⟩
      rcases hr (E x0) ⟨x0, hx0, rfl⟩ 1 zero_le_one with ⟨z, hzP, hz_eq⟩
      have hr_eq : E (z - x0) = r := by rw [map_sub, hz_eq]; simp
      refine ⟨z - x0, fun x hx t ht => ?_, hr_eq⟩
      rcases hr (E x) ⟨x, hx, rfl⟩ t ht with ⟨w, hwP, hw_eq⟩
      have heq : E (x + t • (z - x0)) = E w := by
        rw [map_add, map_smul, hr_eq, hw_eq]
      exact hEinj heq ▸ hwP
    · rintro ⟨r0, hr0, rfl⟩ _ ⟨x, hx, rfl⟩ t ht
      exact ⟨x + t • r0, hr0 x hx t ht, by rw [map_add, map_smul]⟩
  have hv_iff : ∀ v : Fin d → ℚ, IsVertex (E '' P) (E v) ↔ IsVertex P v := fun v => by
    have himg : E '' ({v} : Set (Fin d → ℚ)) = {E v} := Set.image_singleton
    refine ⟨fun ⟨hvP, hvF⟩ => ⟨?_, ?_⟩, fun ⟨hvP, hvF⟩ => ⟨⟨v, hvP, rfl⟩, ?_⟩⟩
    · rcases hvP with ⟨w, hwP, hw_eq⟩; exact hEinj hw_eq ▸ hwP
    · exact (hF.1 {v} (Set.singleton_subset_iff.mpr (by
        rcases hvP with ⟨w, hwP, hw_eq⟩; exact hEinj hw_eq ▸ hwP))).mp (himg ▸ hvF)
    · rw [← himg]
      exact (hF.1 {v} (Set.singleton_subset_iff.mpr hvP)).mpr hvF
  have hray_iff : ∀ r : Fin d → ℚ, IsExtremeRay (E '' P) (E r) ↔ IsExtremeRay P r := fun r => by
    constructor
    · rintro ⟨hr0, hr_rec, hsum⟩
      refine ⟨fun h => hr0 (h ▸ map_zero E), (hrec (E r)).mp hr_rec |>.elim fun r' ⟨hr', hr'_eq⟩ =>
        hEinj hr'_eq ▸ hr', fun y1 hy1 y2 hy2 hy => ?_⟩
      have hyE : E y1 + E y2 = E r := by rw [← map_add, hy]
      rcases hsum (E y1) ((hrec (E y1)).mpr ⟨y1, hy1, rfl⟩)
          (E y2) ((hrec (E y2)).mpr ⟨y2, hy2, rfl⟩) hyE with ⟨a1, a2, h1, h2, e1, e2⟩
      exact ⟨a1, a2, h1, h2, hEinj (by simpa [map_smul] using e1),
        hEinj (by simpa [map_smul] using e2)⟩
    · rintro ⟨hr0, hr_rec, hsum⟩
      refine ⟨fun h => hr0 (hEinj (h.trans (map_zero E).symm)),
        (hrec (E r)).mpr ⟨r, hr_rec, rfl⟩, fun y1 hy1 y2 hy2 hy => ?_⟩
      rcases (hrec y1).mp hy1 with ⟨z1, hz1, rfl⟩
      rcases (hrec y2).mp hy2 with ⟨z2, hz2, rfl⟩
      have hz_eq : z1 + z2 = r := hEinj (by rw [map_add]; exact hy)
      rcases hsum z1 hz1 z2 hz2 hz_eq with ⟨a1, a2, h1, h2, e1, e2⟩
      exact ⟨a1, a2, h1, h2, by rw [e1, map_smul], by rw [e2, map_smul]⟩
  have hadj_iff : ∀ u v : Fin d → ℚ, IsAdjacent (E '' P) (E u) (E v) ↔ IsAdjacent P u v :=
    fun u v => by
      have hconv : E '' convexHull ℚ ({u, v} : Set (Fin d → ℚ)) = convexHull ℚ {E u, E v} := by
        rw [LinearMap.image_convexHull, Set.image_insert_eq, Set.image_singleton]
      refine ⟨fun ⟨hne, huV, hvV, hFace⟩ => ?_, fun ⟨hne, huV, hvV, hFace⟩ => ?_⟩
      · have hsubP : convexHull ℚ ({u, v} : Set (Fin d → ℚ)) ⊆ P := fun x hx => by
          have hxE : E x ∈ E '' P := hFace.1 (by rw [← hconv]; exact ⟨x, hx, rfl⟩)
          rcases hxE with ⟨y, hyP, hy_eq⟩
          exact hEinj hy_eq ▸ hyP
        exact ⟨fun h => hne (by rw [h]), (hv_iff u).mp huV, (hv_iff v).mp hvV,
          (hF.1 _ hsubP).mp (hconv.symm ▸ hFace)⟩
      · refine ⟨fun h => hne (hEinj h), (hv_iff u).mpr huV, (hv_iff v).mpr hvV, ?_⟩
        rw [← hconv]
        exact (hF.1 _ hFace.1).mpr hFace
  constructor
  · intro g
    constructor
    · rintro ⟨hg0, ⟨r, hr_ray, c, hc, hEq⟩ | ⟨u, v, hadj, c, hc, hEq⟩⟩
      · refine ⟨fun h => hg0 (h ▸ map_zero E), Or.inl ?_⟩
        rcases (hrec r).mp hr_ray.2.1 with ⟨r0, _, rfl⟩
        have hcr : E (c • r0) = E g := by rw [map_smul, hEq]
        refine ⟨r0, (hray_iff r0).mp hr_ray, c, hc, hEinj hcr.symm⟩
      · refine ⟨fun h => hg0 (h ▸ map_zero E), Or.inr ?_⟩
        rcases hadj.2.1.1 with ⟨u0, hu0P, rfl⟩
        rcases hadj.2.2.1.1 with ⟨v0, hv0P, rfl⟩
        have hcuv : E (c • (u0 - v0)) = E g := by rw [map_smul, map_sub, hEq]
        exact ⟨u0, v0, (hadj_iff u0 v0).mp hadj, c, hc, hEinj hcuv.symm⟩
    · rintro ⟨hg0, ⟨r, hr_ray, c, hc, rfl⟩ | ⟨u, v, hadj, c, hc, rfl⟩⟩
      · refine ⟨fun h => hg0 (hEinj (h.trans (map_zero E).symm)), Or.inl ?_⟩
        exact ⟨E r, (hray_iff r).mpr hr_ray, c, hc, by rw [map_smul]⟩
      · refine ⟨fun h => hg0 (hEinj (h.trans (map_zero E).symm)), Or.inr ?_⟩
        exact ⟨E u, E v, (hadj_iff u v).mpr hadj, c, hc, by rw [map_smul, map_sub]⟩
  · rintro h ⟨_, ⟨r, hr_ray, c, hc, rfl⟩ | ⟨u, v, hadj, c, hc, rfl⟩⟩
    · rcases (hrec r).mp hr_ray.2.1 with ⟨r0, _, rfl⟩
      exact ⟨c • r0, map_smul E c r0⟩
    · rcases hadj.2.1.1 with ⟨u0, _, rfl⟩
      rcases hadj.2.2.1.1 with ⟨v0, _, rfl⟩
      exact ⟨c • (u0 - v0), by rw [map_smul, map_sub]⟩

private theorem piNMLM_col_entry_ge_4 {d m : ℕ} (_hd : 3 ≤ d) (_hm : d + 1 ≤ m) {j : Fin m}
    (hj4 : 4 ≤ j.val) (hjd : j.val ≤ d) :
    piNMLM d m (stdBasis j) = (2 : ℚ) • stdBasis ⟨j.val - 1, by omega⟩ := by
  ext r
  have hmv : piNMLM d m (stdBasis j) r = piNM d m r j := by
    change (∑ k : Fin m, piNM d m r k * stdBasis j k) = piNM d m r j
    rw [Finset.sum_eq_single j (fun k _ hkj => by simp [stdBasis_apply, hkj])
      (fun hj => absurd (Finset.mem_univ j) hj)]
    simp [stdBasis_apply]
  rw [hmv]
  simp only [piNM, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, Fin.ext_iff]
  rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr <;>
    split_ifs <;> first | (exfalso; omega) | norm_num

private noncomputable def thm3Vec {m d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hdk : d + k = m)
    (u : Fin d → (Fin m → ℚ)) (bK : Fin k → (Fin m → ℚ)) (j : Fin m) : Fin m → ℚ :=
  if j.val = 0 then (2 : ℚ) • u ⟨0, by omega⟩
  else if j.val = 1 then u ⟨0, by omega⟩ + u ⟨2, by omega⟩ + bK ⟨0, hk⟩
  else if j.val = 2 then (2 : ℚ) • u ⟨1, by omega⟩
  else if j.val = 3 then u ⟨1, by omega⟩ + u ⟨2, by omega⟩
  else if j.val ≤ d then (2 : ℚ) • u ⟨min (j.val - 1) (d - 1), by omega⟩
  else bK ⟨min (j.val - d) (k - 1), by omega⟩

private lemma thm3Vec_0 {m d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hdk : d + k = m)
    (u : Fin d → (Fin m → ℚ)) (bK : Fin k → (Fin m → ℚ)) {j : Fin m} (hj : j.val = 0) :
    thm3Vec hd hk hdk u bK j = (2 : ℚ) • u ⟨0, by omega⟩ := by
  unfold thm3Vec; rw [ite_eq_left hj]

private lemma thm3Vec_1 {m d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hdk : d + k = m)
    (u : Fin d → (Fin m → ℚ)) (bK : Fin k → (Fin m → ℚ)) {j : Fin m} (hj : j.val = 1) :
    thm3Vec hd hk hdk u bK j = u ⟨0, by omega⟩ + u ⟨2, by omega⟩ + bK ⟨0, hk⟩ := by
  unfold thm3Vec; rw [ite_eq_right (by omega), ite_eq_left hj]

private lemma thm3Vec_2 {m d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hdk : d + k = m)
    (u : Fin d → (Fin m → ℚ)) (bK : Fin k → (Fin m → ℚ)) {j : Fin m} (hj : j.val = 2) :
    thm3Vec hd hk hdk u bK j = (2 : ℚ) • u ⟨1, by omega⟩ := by
  unfold thm3Vec; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj]

private lemma thm3Vec_3 {m d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hdk : d + k = m)
    (u : Fin d → (Fin m → ℚ)) (bK : Fin k → (Fin m → ℚ)) {j : Fin m} (hj : j.val = 3) :
    thm3Vec hd hk hdk u bK j = u ⟨1, by omega⟩ + u ⟨2, by omega⟩ := by
  unfold thm3Vec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj]

private lemma thm3Vec_ge4 {m d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hdk : d + k = m)
    (u : Fin d → (Fin m → ℚ)) (bK : Fin k → (Fin m → ℚ)) {j : Fin m}
    (hj4 : 4 ≤ j.val) (hjd : j.val ≤ d) :
    thm3Vec hd hk hdk u bK j = (2 : ℚ) • u ⟨j.val - 1, by omega⟩ := by
  unfold thm3Vec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left hjd]
  congr 2; exact Fin.ext (by dsimp; omega)

private lemma thm3Vec_gt_d {m d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) (hdk : d + k = m)
    (u : Fin d → (Fin m → ℚ)) (bK : Fin k → (Fin m → ℚ)) {j : Fin m} (hgt : d + 1 ≤ j.val) :
    thm3Vec hd hk hdk u bK j = bK ⟨j.val - d, by omega⟩ := by
  unfold thm3Vec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma thm3_basis_equiv {m n d k : ℕ}
    (hd : 3 ≤ d) (hk : 1 ≤ k) (hdk : d + k = m)
    (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (bR : Fin d → (Fin n → ℚ))
    (bK : Fin k → (Fin m → ℚ))
    (hbK_ker : ∀ s : Fin k, π (bK s) = 0)
    (hbK_li : LinearIndependent ℚ bK)
    (u : Fin d → (Fin m → ℚ))
    (hu_spec : ∀ i : Fin d, π (u i) = bR i)
    (E : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (hE_std : ∀ i : Fin d, E (stdBasis i) = bR i)
    (hEinj : Function.Injective E) :
    ∃ τ : (Fin m → ℚ) ≃ₗ[ℚ] (Fin m → ℚ),
      ∀ x : Fin m → ℚ, π (τ x) = E (piNMLM d m x) := by
  have hm : d + 1 ≤ m := by omega
  let v : Fin m → (Fin m → ℚ) := thm3Vec hd hk hdk u bK
  have hpv : ∀ j : Fin m, π (v j) = E (piNMLM d m (stdBasis j)) := fun j => by
    by_cases hj0 : j.val = 0
    · have h0 := (piNMLM_col_entry_0123 hd hm (by omega : j.val ≤ d)).1 hj0
      rw [show v j = (2 : ℚ) • u ⟨0, by omega⟩ from thm3Vec_0 hd hk hdk u bK hj0,
        map_smul, hu_spec, h0, map_smul, hE_std]
    · by_cases hj1 : j.val = 1
      · have h1 := (piNMLM_col_entry_0123 hd hm (by omega : j.val ≤ d)).2.1 hj1
        rw [show v j = u ⟨0, by omega⟩ + u ⟨2, by omega⟩ + bK ⟨0, hk⟩ from
            thm3Vec_1 hd hk hdk u bK hj1,
          map_add, map_add, hu_spec, hu_spec, hbK_ker, add_zero, h1, map_add, hE_std, hE_std]
      · by_cases hj2 : j.val = 2
        · have h2 := (piNMLM_col_entry_0123 hd hm (by omega : j.val ≤ d)).2.2.1 hj2
          rw [show v j = (2 : ℚ) • u ⟨1, by omega⟩ from thm3Vec_2 hd hk hdk u bK hj2,
            map_smul, hu_spec, h2, map_smul, hE_std]
        · by_cases hj3 : j.val = 3
          · have h3 := (piNMLM_col_entry_0123 hd hm (by omega : j.val ≤ d)).2.2.2 hj3
            rw [show v j = u ⟨1, by omega⟩ + u ⟨2, by omega⟩ from
                thm3Vec_3 hd hk hdk u bK hj3,
              map_add, hu_spec, hu_spec, h3, map_add, hE_std, hE_std]
          · by_cases hjd : j.val ≤ d
            · have h4 := piNMLM_col_entry_ge_4 hd hm (by omega) hjd
              rw [show v j = (2 : ℚ) • u ⟨j.val - 1, by omega⟩ from
                  thm3Vec_ge4 hd hk hdk u bK (by omega) hjd,
                map_smul, hu_spec, h4, map_smul, hE_std]
            · have hgt : piNMLM d m (stdBasis j) = 0 := piNMLM_stdBasis_gt_n hd hm (by omega)
              rw [show v j = bK ⟨j.val - d, by omega⟩ from
                  thm3Vec_gt_d hd hk hdk u bK (by omega),
                hbK_ker, hgt, map_zero]
  have hv_li : LinearIndependent ℚ v := Fintype.linearIndependent_iff.mpr fun c hc => by
    have h0 : E (∑ j : Fin m, c j • piNMLM d m (stdBasis j)) = 0 := by
      rw [map_sum]
      calc ∑ j : Fin m, E (c j • piNMLM d m (stdBasis j))
          = ∑ j : Fin m, c j • π (v j) := Finset.sum_congr rfl fun j _ => by
            rw [map_smul, ← hpv j]
        _ = π (∑ j : Fin m, c j • v j) := by rw [map_sum]; simp_rw [map_smul]
        _ = 0 := by rw [hc, map_zero]
    have hpi_sum : ∑ j : Fin m, c j • piNMLM d m (stdBasis j) = 0 :=
      hEinj (h0.trans (map_zero E).symm)
    have hc4 : ∀ j : Fin m, 4 ≤ j.val → j.val ≤ d → c j = 0 := fun j hj4 hjd => by
      have hcomp := congrFun hpi_sum ⟨j.val - 1, by omega⟩
      rw [Finset.sum_apply] at hcomp
      have hterm : ∀ i : Fin m, (c i • piNMLM d m (stdBasis i)) ⟨j.val - 1, by omega⟩ =
          if i = j then 2 * c j else 0 := fun i => by
        rw [Pi.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, piNMLM_col_entry_ge_4 hd hm hj4 hjd,
            Pi.smul_apply, smul_eq_mul, stdBasis_apply, ite_eq_left rfl]; ring
        · rw [ite_eq_right hij]
          by_cases hi0 : i.val = 0
          · rw [(piNMLM_col_entry_0123 hd hm (by omega : i.val ≤ d)).1 hi0,
              Pi.smul_apply, stdBasis_apply, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]
            ring
          · by_cases hi1 : i.val = 1
            · rw [(piNMLM_col_entry_0123 hd hm (by omega : i.val ≤ d)).2.1 hi1,
                Pi.add_apply, stdBasis_apply, stdBasis_apply,
                ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
                ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]; ring
            · by_cases hi2 : i.val = 2
              · rw [(piNMLM_col_entry_0123 hd hm (by omega : i.val ≤ d)).2.2.1 hi2,
                  Pi.smul_apply, stdBasis_apply,
                  ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]; ring
              · by_cases hi3 : i.val = 3
                · rw [(piNMLM_col_entry_0123 hd hm (by omega : i.val ≤ d)).2.2.2 hi3,
                    Pi.add_apply, stdBasis_apply, stdBasis_apply,
                    ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
                    ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega))]; ring
                · by_cases hid : i.val ≤ d
                  · rw [piNMLM_col_entry_ge_4 hd hm (by omega) hid, Pi.smul_apply,
                      stdBasis_apply, ite_eq_right (Fin.ne_of_val_ne (by
                        dsimp; have hne := Fin.val_ne_of_ne hij; omega))]; ring
                  · rw [piNMLM_stdBasis_gt_n hd hm (by omega), Pi.zero_apply, mul_zero]
      rw [Finset.sum_congr rfl fun i _ => hterm i] at hcomp
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hcomp
      linarith
    have hc0123 : c ⟨0, by omega⟩ = -(1 / 2 : ℚ) * c ⟨1, by omega⟩ ∧
        c ⟨2, by omega⟩ = (1 / 2 : ℚ) * c ⟨1, by omega⟩ ∧
        c ⟨3, by omega⟩ = -c ⟨1, by omega⟩ := by
      have hcomp : ∀ r : Fin d, r.val ≤ 2 →
          (∑ j : Fin m, (c j • piNMLM d m (stdBasis j)) r) = 0 := fun r _ => by
        have := congrFun hpi_sum r; rwa [Finset.sum_apply, Pi.zero_apply] at this
      have hsum_r : ∀ r : Fin d, r.val ≤ 2 →
          (∑ j : Fin m, (c j • piNMLM d m (stdBasis j)) r) =
            if r.val = 0 then 2 * c ⟨0, by omega⟩ + c ⟨1, by omega⟩
            else if r.val = 1 then 2 * c ⟨2, by omega⟩ + c ⟨3, by omega⟩
            else c ⟨1, by omega⟩ + c ⟨3, by omega⟩ := fun r _ => by
        have heval : ∀ j : Fin m, (c j • piNMLM d m (stdBasis j)) r =
            if r.val = 0 then
              (if j = ⟨0, by omega⟩ then 2 * c ⟨0, by omega⟩ else 0) +
              (if j = ⟨1, by omega⟩ then c ⟨1, by omega⟩ else 0)
            else if r.val = 1 then
              (if j = ⟨2, by omega⟩ then 2 * c ⟨2, by omega⟩ else 0) +
              (if j = ⟨3, by omega⟩ then c ⟨3, by omega⟩ else 0)
            else
              (if j = ⟨1, by omega⟩ then c ⟨1, by omega⟩ else 0) +
              (if j = ⟨3, by omega⟩ then c ⟨3, by omega⟩ else 0) := fun j => by
          rw [Pi.smul_apply, smul_eq_mul]
          by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
            rw [(piNMLM_col_entry_0123 hd hm (by omega : j.val ≤ d)).1 hj0, Pi.smul_apply,
              smul_eq_mul, stdBasis_apply]
            rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with h | h | h <;>
              split_ifs <;>
              first | (exfalso; simp only [Fin.ext_iff] at *; omega) | (rw [hjeq]; ring)
          · by_cases hj1 : j.val = 1
            · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
              rw [(piNMLM_col_entry_0123 hd hm (by omega : j.val ≤ d)).2.1 hj1, Pi.add_apply,
                stdBasis_apply, stdBasis_apply]
              rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with h | h | h <;>
                split_ifs <;>
                first | (exfalso; simp only [Fin.ext_iff] at *; omega) | (rw [hjeq]; ring)
            · by_cases hj2 : j.val = 2
              · have hjeq : j = ⟨2, by omega⟩ := Fin.ext hj2
                rw [(piNMLM_col_entry_0123 hd hm (by omega : j.val ≤ d)).2.2.1 hj2,
                  Pi.smul_apply, smul_eq_mul, stdBasis_apply]
                rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with h | h | h <;>
                  split_ifs <;>
                  first | (exfalso; simp only [Fin.ext_iff] at *; omega) | (rw [hjeq]; ring)
              · by_cases hj3 : j.val = 3
                · have hjeq : j = ⟨3, by omega⟩ := Fin.ext hj3
                  rw [(piNMLM_col_entry_0123 hd hm (by omega : j.val ≤ d)).2.2.2 hj3,
                    Pi.add_apply, stdBasis_apply, stdBasis_apply]
                  rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with h | h | h <;>
                    split_ifs <;>
                    first | (exfalso; simp only [Fin.ext_iff] at *; omega) | (rw [hjeq]; ring)
                · by_cases hjd : j.val ≤ d
                  · rw [piNMLM_col_entry_ge_4 hd hm (by omega) hjd, Pi.smul_apply, smul_eq_mul,
                      stdBasis_apply]
                    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with h | h | h <;>
                      split_ifs <;> first | (exfalso; simp only [Fin.ext_iff] at *; omega) | ring
                  · rw [piNMLM_stdBasis_gt_n hd hm (by omega), Pi.zero_apply, mul_zero]
                    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with h | h | h <;>
                      split_ifs <;> first | (exfalso; simp only [Fin.ext_iff] at *; omega) | ring
        rw [Finset.sum_congr rfl fun j _ => heval j]
        rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2) with hr' | hr' | hr'
        · simp only [hr', ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        · simp only [hr', show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ]
        · simp only [hr', show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
            Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      have hr0 := (hsum_r ⟨0, by omega⟩ (by simp)).symm.trans (hcomp ⟨0, by omega⟩ (by simp))
      have hr1 := (hsum_r ⟨1, by omega⟩ (by simp)).symm.trans (hcomp ⟨1, by omega⟩ (by simp))
      have hr2 := (hsum_r ⟨2, by omega⟩ (by simp)).symm.trans (hcomp ⟨2, by omega⟩ (by simp))
      dsimp at hr0 hr1 hr2
      refine ⟨by linarith, by linarith, by linarith⟩
    let dK : Fin k → ℚ := fun s =>
      if s.val = 0 then c ⟨1, by omega⟩ else c ⟨min (d + s.val) (m - 1), by omega⟩
    have hK_sum : (∑ s : Fin k, dK s • bK s) = 0 := by
      rw [← hc]
      have hsplit : ∑ j : Fin m, c j • v j =
          (c ⟨0, by omega⟩ • v ⟨0, by omega⟩ + c ⟨1, by omega⟩ • v ⟨1, by omega⟩ +
            c ⟨2, by omega⟩ • v ⟨2, by omega⟩ + c ⟨3, by omega⟩ • v ⟨3, by omega⟩) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => d + 1 ≤ j.val), c j • v j := by
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j : Fin m => j.val ≤ 3) (fun j => c j • v j)).symm
        rw [hpart]; congr 1
        · have hs3 : Finset.univ.filter (fun j : Fin m => j.val ≤ 3) =
              {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
            ext j; simp [Fin.ext_iff]; omega
          rw [hs3, Finset.sum_insert (by simp [Fin.ext_iff]),
            Finset.sum_insert (by simp [Fin.ext_iff]),
            Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
          abel
        · rw [← Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun j : Fin m => ¬ j.val ≤ 3)
            (fun j : Fin m => d + 1 ≤ j.val)]
          have hz : ∑ j ∈ (Finset.univ.filter fun j : Fin m => ¬ j.val ≤ 3).filter
              (fun j : Fin m => ¬ d + 1 ≤ j.val), c j • v j = 0 :=
            Finset.sum_eq_zero fun j hj => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [hc4 j (by omega) (by omega), zero_smul]
          rw [hz, add_zero]
          congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro h <;> omega
      have h4eq : c ⟨0, by omega⟩ • v ⟨0, by omega⟩ + c ⟨1, by omega⟩ • v ⟨1, by omega⟩ +
          c ⟨2, by omega⟩ • v ⟨2, by omega⟩ + c ⟨3, by omega⟩ • v ⟨3, by omega⟩ =
          c ⟨1, by omega⟩ • bK ⟨0, hk⟩ := by
        have hv0 := thm3Vec_0 hd hk hdk u bK (j := ⟨0, by omega⟩) rfl
        have hv1 := thm3Vec_1 hd hk hdk u bK (j := ⟨1, by omega⟩) rfl
        have hv2 := thm3Vec_2 hd hk hdk u bK (j := ⟨2, by omega⟩) rfl
        have hv3 := thm3Vec_3 hd hk hdk u bK (j := ⟨3, by omega⟩) rfl
        change c ⟨0, by omega⟩ • thm3Vec hd hk hdk u bK ⟨0, by omega⟩ +
            c ⟨1, by omega⟩ • thm3Vec hd hk hdk u bK ⟨1, by omega⟩ +
            c ⟨2, by omega⟩ • thm3Vec hd hk hdk u bK ⟨2, by omega⟩ +
            c ⟨3, by omega⟩ • thm3Vec hd hk hdk u bK ⟨3, by omega⟩ = c ⟨1, by omega⟩ • bK ⟨0, hk⟩
        rw [hv0, hv1, hv2, hv3, hc0123.1, hc0123.2.1, hc0123.2.2]
        module
      have hKsplit : ∑ s : Fin k, dK s • bK s =
          dK ⟨0, hk⟩ • bK ⟨0, hk⟩ +
          ∑ s ∈ Finset.univ.filter (fun s : Fin k => 1 ≤ s.val), dK s • bK s := by
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun s : Fin k => s.val = 0) (fun s => dK s • bK s)).symm
        rw [hpart]; congr 1
        · have hs0 : Finset.univ.filter (fun s : Fin k => s.val = 0) = {⟨0, hk⟩} := by
            ext s; simp [Fin.ext_iff]
          rw [hs0, Finset.sum_singleton]
        · congr 1; ext s; simp [Finset.mem_filter]; omega
      have hbij : ∑ s ∈ Finset.univ.filter (fun s : Fin k => 1 ≤ s.val), dK s • bK s =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => d + 1 ≤ j.val), c j • v j := by
        refine Finset.sum_bij (fun s hs => (⟨d + s.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; omega⟩ : Fin m))
          (fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; omega)
          (fun s1 _ s2 _ h => Fin.ext (by
            have hv := congrArg Fin.val h; dsimp at hv; omega))
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.val - d, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
          (fun s hs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            have hs0 : s.val ≠ 0 := by omega
            have hv_eq : v ⟨d + s.val, by omega⟩ = bK s := by
              have hgt := thm3Vec_gt_d hd hk hdk u bK (j := ⟨d + s.val, by omega⟩) (by
                dsimp; omega)
              simpa [v, show (⟨d + s.val - d, by omega⟩ : Fin k) = s from
                Fin.ext (by dsimp; omega)] using hgt
            have hmin : (⟨min (d + s.val) (m - 1), by omega⟩ : Fin m) = ⟨d + s.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            dsimp [dK]; rw [ite_eq_right hs0, hmin, hv_eq])
      rw [hsplit, h4eq, hKsplit, hbij]; dsimp [dK]
    have hdK0 : ∀ s : Fin k, dK s = 0 := Fintype.linearIndependent_iff.mp hbK_li dK hK_sum
    have hc1 : c ⟨1, by omega⟩ = 0 := by simpa [dK] using hdK0 ⟨0, hk⟩
    intro j
    by_cases hj0 : j.val = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, hc0123.1, hc1, mul_zero]
    · by_cases hj1 : j.val = 1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, hc1]
      · by_cases hj2 : j.val = 2
        · rw [show j = ⟨2, by omega⟩ from Fin.ext hj2, hc0123.2.1, hc1, mul_zero]
        · by_cases hj3 : j.val = 3
          · rw [show j = ⟨3, by omega⟩ from Fin.ext hj3, hc0123.2.2, hc1, neg_zero]
          · by_cases hjd : j.val ≤ d
            · exact hc4 j (by omega) hjd
            · have := hdK0 ⟨j.val - d, by omega⟩
              have hs0 : (⟨j.val - d, by omega⟩ : Fin k).val ≠ 0 := by dsimp; omega
              dsimp [dK] at this; rw [ite_eq_right hs0] at this
              rw [show j = ⟨min (d + (j.val - d)) (m - 1), by omega⟩ from
                Fin.ext (by dsimp; omega)]
              exact this
  let T : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
    { toFun := fun x => ∑ j : Fin m, x j • v j
      map_add' := fun x y => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
  have hT_inj : Function.Injective T := fun x y hxy => by
    have h0 : T (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hdiff : ∀ j : Fin m, (x - y) j = 0 := Fintype.linearIndependent_iff.mp hv_li (x - y) h0
    ext j; exact sub_eq_zero.mp (hdiff j)
  have hT_surj : Function.Surjective T := by
    have hr : LinearMap.range T = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have hfn := LinearMap.finrank_range_add_finrank_ker T
      rw [LinearMap.ker_eq_bot.mpr hT_inj, finrank_bot, add_zero] at hfn
      exact hfn)
    intro y
    exact LinearMap.mem_range.mp (hr ▸ Submodule.mem_top)
  let τ : (Fin m → ℚ) ≃ₗ[ℚ] (Fin m → ℚ) := LinearEquiv.ofBijective T ⟨hT_inj, hT_surj⟩
  refine ⟨τ, fun x => ?_⟩
  have hx : x = ∑ j : Fin m, x j • stdBasis j := by
    ext r; simp [Finset.sum_apply, stdBasis_apply]
  conv_lhs => rw [hx, map_sum, map_sum]
  conv_rhs => rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hτj : τ (stdBasis j) = v j := by
    change ∑ i : Fin m, stdBasis j i • v i = v j
    simp [stdBasis_apply]
  rw [map_smul, map_smul, map_smul, map_smul, hτj, hpv j]

private lemma thm3_witness_from_equiv {m n d : ℕ}
    (hd : 3 ≤ d) (hm : d + 1 ≤ m)
    (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (E : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (hEinj : Function.Injective E)
    (τ : (Fin m → ℚ) ≃ₗ[ℚ] (Fin m → ℚ))
    (hπτ : ∀ x : Fin m → ℚ, π (τ x) = E (piNMLM d m x)) :
    ∃ Q : Set (Fin m → ℚ),
      IsRationalPolyhedron Q ∧ IsBounded Q ∧ Q.Nonempty ∧ affDim Q = m ∧
      (∃ g, IsPolyCircuit (π '' Q) g ∧ g ∉ π '' {h | IsPolyCircuit Q h}) ∧
      ∀ g, (IsPolyCircuit (π '' Q) g ∧ g ∈ π '' {h | IsPolyCircuit Q h}) ↔
        IsEdgeDir (π '' Q) g := by
  let Q : Set (Fin m → ℚ) := τ '' hypercube m
  have hC_rat : IsRationalPolyhedron (hypercube m) :=
    (hypercubeSys_poly m) ▸ (hypercubeSys m).isRationalPolyhedron
  have hC_bdd : IsBounded (hypercube m) := (hypercube_bounded_nonempty m).1
  have hC_ne : (hypercube m).Nonempty := (hypercube_bounded_nonempty m).2
  have hC_dim : affDim (hypercube m) = m := (hypercubeSys_isMinimalDesc m).2.2
  have hQ_rat : IsRationalPolyhedron Q :=
    IsRationalPolyhedron.image_linear hC_rat τ.toLinearMap
  have hQ_bdd : IsBounded Q := isBounded_image_linear hC_bdd τ.toLinearMap
  have hQ_ne : Q.Nonempty := hC_ne.image τ
  have hQ_eq_aff : (fun x => τ.toLinearMap x + (0 : Fin m → ℚ)) '' hypercube m = Q := by
    ext z; simp only [Q, add_zero, Set.mem_image]; rfl
  have hQ_dim : affDim Q = m := by
    rw [← hQ_eq_aff, affDim_image_affine_eq_of_inj (hypercube m) τ.toLinearMap 0
      (fun x _ hx => τ.injective (by simpa using hx)), hC_dim]
  have hPQ : π '' Q = E '' piCube d m := by
    ext z
    simp only [Q, piCube, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨piNMLM d m y, ⟨y, hy, rfl⟩, (hπτ y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨τ y, ⟨y, hy, rfl⟩, hπτ y⟩
  have hPi_rat : IsRationalPolyhedron (piCube d m) := piCube_isRationalPolyhedron hd hm
  have hPi_ne : (piCube d m).Nonempty := (piCube_bounded_nonempty hd hm).2
  have hP_rat : IsRationalPolyhedron (E '' piCube d m) :=
    IsRationalPolyhedron.image_linear hPi_rat E
  have hP_ne : (E '' piCube d m).Nonempty := hPi_ne.image E
  have hP_eq_aff : (fun x => E x + (0 : Fin n → ℚ)) '' piCube d m = E '' piCube d m := by
    simp only [add_zero]
  have hlemma2_Q := lemma2_affIso_circuits hC_rat hC_ne hQ_rat hQ_ne τ.toLinearMap 0
    hQ_eq_aff (fun x _ y _ h => τ.injective (by simpa using h))
  have hlemma2_P := lemma2_affIso_circuits hPi_rat hPi_ne hP_rat hP_ne E 0
    hP_eq_aff (fun x _ y _ h => hEinj (by simpa using h))
  have hEdge_E := isEdgeDir_image_linear_inj hPi_ne E hEinj
  have hthm1 := (thm1_noninheritance_polytope_and_cone hd hm).1
  refine ⟨Q, hQ_rat, hQ_bdd, hQ_ne, hQ_dim, ?_, ?_⟩
  · refine ⟨E (stdBasis ⟨2, by omega⟩), ?_, ?_⟩
    · rw [hPQ]
      exact hlemma2_P.2.2.1 _ hthm1.2.2.2.2.2.1
    · rintro ⟨h, hhQ, hh_eq⟩
      obtain ⟨h', hh'C, rfl⟩ := hlemma2_Q.2.2.2 h hhQ
      apply hthm1.2.2.2.2.2.2.1
      refine ⟨h', hh'C, hEinj ?_⟩
      rw [← hπτ h']; exact hh_eq
  · intro g
    rw [hPQ]
    constructor
    · rintro ⟨hgP, h, hhQ, rfl⟩
      obtain ⟨h', hh'C, rfl⟩ := hlemma2_Q.2.2.2 h hhQ
      change IsEdgeDir (E '' piCube d m) (π (τ h'))
      rw [hπτ h']
      refine (hEdge_E.1 (piNMLM d m h')).mpr ?_
      refine (hthm1.2.2.2.2.2.2.2 (piNMLM d m h')).mp ⟨?_, h', hh'C, rfl⟩
      obtain ⟨g0, hg0P, hg0_eq⟩ := hlemma2_P.2.2.2 (E (piNMLM d m h'))
        (by change IsPolyCircuit (E '' piCube d m) (π (τ h')) at hgP
            rw [hπτ h'] at hgP; exact hgP)
      exact hEinj hg0_eq ▸ hg0P
    · intro hgE
      obtain ⟨g0, rfl⟩ := hEdge_E.2 g hgE
      have hg0E : IsEdgeDir (piCube d m) g0 := (hEdge_E.1 g0).mp hgE
      obtain ⟨hg0P, h', hh'C, hh'_eq⟩ := (hthm1.2.2.2.2.2.2.2 g0).mpr hg0E
      refine ⟨hlemma2_P.2.2.1 g0 hg0P, τ h', hlemma2_Q.2.2.1 h' hh'C, ?_⟩
      rw [hπτ h', hh'_eq]

/-- **BB23 Theorem 3 (Characterization of Circuit-Inheriting Linear Maps):** For any linear
map `π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)` with `3 ≤ Module.finrank ℚ (LinearMap.range π)`,
every nonempty pointed rational polyhedron `Q ⊆ ℚ^m` satisfies `C(π(Q)) ⊆ π(C(Q))` if and
only if `π` is injective. In particular, if `π` is not injective, there exists a
full-dimensional bounded rational polyhedron `Q ⊆ ℚ^m` (`affDim Q = m`) such that
`C(π(Q)) ⊈ π(C(Q))` and the inherited circuits `C(π(Q)) ∩ π(C(Q))` are precisely the edge
directions of `π(Q)`. -/
theorem thm3_linear_map_characterization {m n : ℕ}
    (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (hrank : 3 ≤ Module.finrank ℚ (LinearMap.range π)) :
    ((∀ (p q : ℕ) (SQ : LinSys p q m), IsPointed SQ → SQ.poly.Nonempty →
        ∀ g, IsPolyCircuit (π '' SQ.poly) g → g ∈ π '' {h | IsPolyCircuit SQ.poly h}) ↔
      Function.Injective π) ∧
    (¬ Function.Injective π →
      ∃ Q : Set (Fin m → ℚ),
        IsRationalPolyhedron Q ∧ IsBounded Q ∧ Q.Nonempty ∧ affDim Q = m ∧
        (∃ g, IsPolyCircuit (π '' Q) g ∧ g ∉ π '' {h | IsPolyCircuit Q h}) ∧
        ∀ g, (IsPolyCircuit (π '' Q) g ∧ g ∈ π '' {h | IsPolyCircuit Q h}) ↔
          IsEdgeDir (π '' Q) g) := by
  have hwitness : ¬ Function.Injective π →
      ∃ Q : Set (Fin m → ℚ),
        IsRationalPolyhedron Q ∧ IsBounded Q ∧ Q.Nonempty ∧ affDim Q = m ∧
        (∃ g, IsPolyCircuit (π '' Q) g ∧ g ∉ π '' {h | IsPolyCircuit Q h}) ∧
        ∀ g, (IsPolyCircuit (π '' Q) g ∧ g ∈ π '' {h | IsPolyCircuit Q h}) ↔
          IsEdgeDir (π '' Q) g := by
    intro hni
    obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, d = Module.finrank ℚ (LinearMap.range π) := ⟨_, rfl⟩
    obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, k = Module.finrank ℚ (LinearMap.ker π) := ⟨_, rfl⟩
    have hdk : d + k = m := by
      rw [hd_eq, hk_eq]
      exact (LinearMap.finrank_range_add_finrank_ker π).trans (by simp)
    have hk : 1 ≤ k := by
      by_contra hk0
      have hk_eq0 : Module.finrank ℚ (LinearMap.ker π) = 0 := by omega
      have hbot : LinearMap.ker π = ⊥ := Submodule.finrank_eq_zero.mp hk_eq0
      exact hni (LinearMap.ker_eq_bot.mp hbot)
    have hd : 3 ≤ d := hd_eq ▸ hrank
    have hm : d + 1 ≤ m := by omega
    let bRraw := Module.finBasis ℚ (LinearMap.range π)
    let bKraw := Module.finBasis ℚ (LinearMap.ker π)
    let bR : Fin d → (Fin n → ℚ) := fun i => (bRraw (Fin.cast hd_eq i)).1
    let bK : Fin k → (Fin m → ℚ) := fun s => (bKraw (Fin.cast hk_eq s)).1
    have hbK_ker : ∀ s : Fin k, π (bK s) = 0 := fun s => (bKraw (Fin.cast hk_eq s)).2
    have hbK_li : LinearIndependent ℚ bK := by
      refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
      have hc' : ∑ s : Fin (Module.finrank ℚ (LinearMap.ker π)),
          c (Fin.cast hk_eq.symm s) • bKraw s = 0 := by
        apply Subtype.val_injective
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
        rw [← hc]
        refine Finset.sum_bij (fun s _ => Fin.cast hk_eq.symm s) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun s _ => ⟨Fin.cast hk_eq s, Finset.mem_univ _, Fin.ext (by simp)⟩)
          (fun s _ => by congr 1)
      have hz := Fintype.linearIndependent_iff.mp bKraw.linearIndependent _ hc'
      intro s
      have := hz (Fin.cast hk_eq s)
      simpa using this
    have hu_ex : ∀ i : Fin d, ∃ ui : Fin m → ℚ, π ui = bR i :=
      fun i => (bRraw (Fin.cast hd_eq i)).2
    let u : Fin d → (Fin m → ℚ) := fun i => Classical.choose (hu_ex i)
    have hu_spec : ∀ i : Fin d, π (u i) = bR i := fun i => Classical.choose_spec (hu_ex i)
    let E : (Fin d → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
      { toFun := fun x => ∑ i : Fin d, x i • bR i
        map_add' := fun x y => by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r x => by
          simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
    have hE_std : ∀ i : Fin d, E (stdBasis i) = bR i := fun i => by
      change ∑ r : Fin d, stdBasis i r • bR r = bR i
      rw [Finset.sum_eq_single i (fun r _ hri => by simp [stdBasis_apply, hri])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      simp [stdBasis_apply]
    have hEinj : Function.Injective E := fun x y hxy => by
      have h0 : ∑ i : Fin d, (x i - y i) • bR i = 0 := by
        calc ∑ i : Fin d, (x i - y i) • bR i
            = ∑ i : Fin d, x i • bR i - ∑ i : Fin d, y i • bR i := by
              simp_rw [sub_smul, Finset.sum_sub_distrib]
          _ = E x - E y := rfl
          _ = 0 := by rw [hxy, sub_self]
      have hsub : ∑ i : Fin (Module.finrank ℚ (LinearMap.range π)),
          (x (Fin.cast hd_eq.symm i) - y (Fin.cast hd_eq.symm i)) • bRraw i = 0 := by
        apply Subtype.val_injective
        simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
        rw [← h0]
        refine Finset.sum_bij (fun i _ => Fin.cast hd_eq.symm i) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun i _ => ⟨Fin.cast hd_eq i, Finset.mem_univ _, Fin.ext (by simp)⟩)
          (fun i _ => by congr 1)
      have hz := Fintype.linearIndependent_iff.mp bRraw.linearIndependent _ hsub
      ext i
      exact sub_eq_zero.mp (by simpa using hz (Fin.cast hd_eq i))
    obtain ⟨τ, hπτ⟩ := thm3_basis_equiv hd hk hdk π bR bK hbK_ker hbK_li u hu_spec E hE_std hEinj
    exact thm3_witness_from_equiv hd hm π E hEinj τ hπτ
  refine ⟨⟨fun h_all => ?_, fun hinj p q SQ _ hne g hg => ?_⟩, hwitness⟩
  · by_contra hni
    obtain ⟨Q, hQ_rat, hQ_bdd, hQ_ne, _, ⟨g, hgP, hg_not⟩, _⟩ := hwitness hni
    obtain ⟨p, q, SQ, hmin⟩ := exists_minimalDesc hQ_rat hQ_ne
    have hpt : IsPointed SQ :=
      SQ.isPointed_of_isBounded (hmin.poly_eq.symm ▸ hQ_ne) (hmin.poly_eq ▸ hQ_bdd)
    have hres := h_all p q SQ hpt (hmin.poly_eq.symm ▸ hQ_ne) g (hmin.poly_eq.symm ▸ hgP)
    rw [hmin.poly_eq] at hres
    exact hg_not hres
  · have hQ_rat : IsRationalPolyhedron SQ.poly := SQ.isRationalPolyhedron
    have hP_rat : IsRationalPolyhedron (π '' SQ.poly) := IsRationalPolyhedron.image_linear hQ_rat π
    exact (lemma2_affIso_circuits hQ_rat hne hP_rat (hne.image π) π 0
      (by simp only [add_zero]) (fun x _ y _ h => hinj (by simpa using h))).2.2.2 g hg

end TheoremThree

section TheoremFiveAndRepairedLemmaEleven

/-- A vertex `v` of `Q` is nondegenerate when some minimal description of `Q` has
precisely `affDim Q` facet-defining inequalities tight at `v`. -/
def IsNondegenerateVertex {m : ℕ} (Q : Set (Fin m → ℚ)) (v : Fin m → ℚ) : Prop :=
  IsVertex Q v ∧ ∃ (p q : ℕ) (S : LinSys p q m), IsMinimalDesc Q S ∧
    (Finset.univ.filter fun i : Fin q => (S.B *ᵥ v) i = S.d i).card = affDim Q

private noncomputable def piAlphaMatrix (d : ℕ) (α : ℚ) : Matrix (Fin (d - 1)) (Fin d) ℚ :=
  Matrix.of fun r c =>
    if r.val = 0 then (if c.val = 0 then α else if c.val = 1 then 1 else 0)
    else if r.val = 1 then (if c.val = 2 then α else if c.val = 3 then 1 else 0)
    else if r.val = 2 then (if c.val = 1 ∨ c.val = 3 then α - 1 else 0)
    else (if c.val = r.val + 1 then α else 0)

private noncomputable def piAlphaLM (d : ℕ) (α : ℚ) : (Fin d → ℚ) →ₗ[ℚ] (Fin (d - 1) → ℚ) :=
  (piAlphaMatrix d α).mulVecLin

private lemma piAlphaLM_nonneg {d : ℕ} (α : ℚ) (hα : 2 ≤ α) {x : Fin d → ℚ}
    (hx : ∀ j : Fin d, 0 ≤ x j) (r : Fin (d - 1)) : 0 ≤ piAlphaLM d α x r := by
  change (piAlphaMatrix d α *ᵥ x) r ≥ 0
  rw [Matrix.mulVec]
  refine Finset.sum_nonneg fun c _ => mul_nonneg ?_ (hx c)
  simp only [piAlphaMatrix, Matrix.of_apply]
  split_ifs <;> linarith

private lemma piAlphaLM_stdBasis_0 {d : ℕ} (hd : 4 ≤ d) (α : ℚ) :
    piAlphaLM d α (stdBasis ⟨0, by omega⟩) = α • stdBasis ⟨0, by omega⟩ := by
  ext r
  change (∑ c : Fin d, piAlphaMatrix d α r c * stdBasis ⟨0, by omega⟩ c) = _
  rw [Finset.sum_eq_single ⟨0, by omega⟩
    (fun c _ hc => by simp [stdBasis_apply, hc]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [piAlphaMatrix, Matrix.of_apply, stdBasis_apply, ↓reduceIte, Pi.smul_apply,
    smul_eq_mul, mul_one]
  rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
  · rw [show r = ⟨0, by omega⟩ from Fin.ext hr]; simp
  · rw [show r = ⟨1, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · rw [show r = ⟨2, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · have hne0 : r ≠ ⟨0, by omega⟩ := fun h => by
      have : r.val = 0 := congrArg Fin.val h; omega
    rw [ite_eq_right (by omega : r.val ≠ 0), ite_eq_right (by omega : r.val ≠ 1),
      ite_eq_right (by omega : r.val ≠ 2), ite_eq_right (by omega : (0 : ℕ) ≠ r.val + 1),
      ite_eq_right hne0]
    ring

private lemma piAlphaLM_stdBasis_1 {d : ℕ} (hd : 4 ≤ d) (α : ℚ) :
    piAlphaLM d α (stdBasis ⟨1, by omega⟩) =
      stdBasis ⟨0, by omega⟩ + (α - 1) • stdBasis ⟨2, by omega⟩ := by
  ext r
  change (∑ c : Fin d, piAlphaMatrix d α r c * stdBasis ⟨1, by omega⟩ c) = _
  rw [Finset.sum_eq_single ⟨1, by omega⟩
    (fun c _ hc => by simp [stdBasis_apply, hc]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [piAlphaMatrix, Matrix.of_apply, stdBasis_apply, ↓reduceIte, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
  · rw [show r = ⟨0, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · rw [show r = ⟨1, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · rw [show r = ⟨2, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · have hne0 : r ≠ ⟨0, by omega⟩ := fun h => by
      have : r.val = 0 := congrArg Fin.val h; omega
    have hne2 : r ≠ ⟨2, by omega⟩ := fun h => by
      have : r.val = 2 := congrArg Fin.val h; omega
    rw [ite_eq_right (by omega : r.val ≠ 0), ite_eq_right (by omega : r.val ≠ 1),
      ite_eq_right (by omega : r.val ≠ 2), ite_eq_right (by omega : (1 : ℕ) ≠ r.val + 1),
      ite_eq_right hne0, ite_eq_right hne2]
    ring

private lemma piAlphaLM_stdBasis_2 {d : ℕ} (hd : 4 ≤ d) (α : ℚ) :
    piAlphaLM d α (stdBasis ⟨2, by omega⟩) = α • stdBasis ⟨1, by omega⟩ := by
  ext r
  change (∑ c : Fin d, piAlphaMatrix d α r c * stdBasis ⟨2, by omega⟩ c) = _
  rw [Finset.sum_eq_single ⟨2, by omega⟩
    (fun c _ hc => by simp [stdBasis_apply, hc]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [piAlphaMatrix, Matrix.of_apply, stdBasis_apply, ↓reduceIte, Pi.smul_apply,
    smul_eq_mul, mul_one]
  rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
  · rw [show r = ⟨0, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · rw [show r = ⟨1, by omega⟩ from Fin.ext hr]; simp
  · rw [show r = ⟨2, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · have hne1 : r ≠ ⟨1, by omega⟩ := fun h => by
      have : r.val = 1 := congrArg Fin.val h; omega
    rw [ite_eq_right (by omega : r.val ≠ 0), ite_eq_right (by omega : r.val ≠ 1),
      ite_eq_right (by omega : r.val ≠ 2), ite_eq_right (by omega : (2 : ℕ) ≠ r.val + 1),
      ite_eq_right hne1]
    ring

private lemma piAlphaLM_stdBasis_3 {d : ℕ} (hd : 4 ≤ d) (α : ℚ) :
    piAlphaLM d α (stdBasis ⟨3, by omega⟩) =
      stdBasis ⟨1, by omega⟩ + (α - 1) • stdBasis ⟨2, by omega⟩ := by
  ext r
  change (∑ c : Fin d, piAlphaMatrix d α r c * stdBasis ⟨3, by omega⟩ c) = _
  rw [Finset.sum_eq_single ⟨3, by omega⟩
    (fun c _ hc => by simp [stdBasis_apply, hc]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [piAlphaMatrix, Matrix.of_apply, stdBasis_apply, ↓reduceIte, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
  · rw [show r = ⟨0, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · rw [show r = ⟨1, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · rw [show r = ⟨2, by omega⟩ from Fin.ext hr]; simp [Fin.ext_iff]
  · have hne1 : r ≠ ⟨1, by omega⟩ := fun h => by
      have : r.val = 1 := congrArg Fin.val h; omega
    have hne2 : r ≠ ⟨2, by omega⟩ := fun h => by
      have : r.val = 2 := congrArg Fin.val h; omega
    rw [ite_eq_right (by omega : r.val ≠ 0), ite_eq_right (by omega : r.val ≠ 1),
      ite_eq_right (by omega : r.val ≠ 2), ite_eq_right (by omega : (3 : ℕ) ≠ r.val + 1),
      ite_eq_right hne1, ite_eq_right hne2]
    ring

private lemma piAlphaLM_stdBasis_ge4 {d : ℕ} (hd : 4 ≤ d) (α : ℚ) {r : Fin (d - 1)}
    (hr : 3 ≤ r.val) :
    piAlphaLM d α (stdBasis ⟨r.val + 1, by omega⟩) = α • stdBasis r := by
  ext i
  change (∑ c : Fin d, piAlphaMatrix d α i c * stdBasis ⟨r.val + 1, by omega⟩ c) = _
  rw [Finset.sum_eq_single ⟨r.val + 1, by omega⟩
    (fun c _ hc => by simp [stdBasis_apply, hc]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [piAlphaMatrix, Matrix.of_apply, stdBasis_apply, ↓reduceIte, Pi.smul_apply,
    smul_eq_mul, mul_one]
  by_cases hir : i = r
  · subst hir
    rw [ite_eq_right (by omega : i.val ≠ 0), ite_eq_right (by omega : i.val ≠ 1),
      ite_eq_right (by omega : i.val ≠ 2), ite_eq_left rfl, ite_eq_left rfl]
    ring
  · have hir_val : i.val ≠ r.val := fun h => hir (Fin.ext h)
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val) with hi0 | hi1 | hi2 | hi3
    · rw [ite_eq_left hi0, ite_eq_right (by omega : r.val + 1 ≠ 0),
        ite_eq_right (by omega : r.val + 1 ≠ 1), ite_eq_right hir]; ring
    · rw [ite_eq_right (by omega : i.val ≠ 0), ite_eq_left hi1,
        ite_eq_right (by omega : r.val + 1 ≠ 2), ite_eq_right (by omega : r.val + 1 ≠ 3),
        ite_eq_right hir]; ring
    · have hor : ¬ (r.val + 1 = 1 ∨ r.val + 1 = 3) := by omega
      rw [ite_eq_right (by omega : i.val ≠ 0), ite_eq_right (by omega : i.val ≠ 1),
        ite_eq_left hi2, ite_eq_right hor, ite_eq_right hir]; ring
    · rw [ite_eq_right (by omega : i.val ≠ 0), ite_eq_right (by omega : i.val ≠ 1),
        ite_eq_right (by omega : i.val ≠ 2), ite_eq_right (by omega : r.val + 1 ≠ i.val + 1),
        ite_eq_right hir]; ring

private lemma piAlphaLM_ker_e2_disjoint {d : ℕ} (hd : 4 ≤ d) {α β : ℚ}
    (hα : 2 ≤ α) (_hβ : 2 ≤ β) (hne : α ≠ β) {h : Fin d → ℚ} {c1 c2 : ℚ}
    (h1 : piAlphaLM d α h = c1 • stdBasis ⟨2, by omega⟩)
    (h2 : piAlphaLM d β h = c2 • stdBasis ⟨2, by omega⟩) : h = 0 := by
  have heval : ∀ (γ : ℚ) (r : Fin (d - 1)), piAlphaLM d γ h r =
      if r.val = 0 then γ * h ⟨0, by omega⟩ + h ⟨1, by omega⟩
      else if r.val = 1 then γ * h ⟨2, by omega⟩ + h ⟨3, by omega⟩
      else if r.val = 2 then (γ - 1) * (h ⟨1, by omega⟩ + h ⟨3, by omega⟩)
      else γ * h ⟨r.val + 1, by omega⟩ := fun γ r => by
    change (∑ c : Fin d, piAlphaMatrix d γ r c * h c) = _
    simp only [piAlphaMatrix, Matrix.of_apply]
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ 3 ≤ r.val) with hr | hr | hr | hr
    · rw [ite_eq_left hr]
      have hsub : ∀ c : Fin d,
          (if r.val = 0 then if c.val = 0 then γ else if c.val = 1 then 1 else 0
            else if r.val = 1 then if c.val = 2 then γ else if c.val = 3 then 1 else 0
            else if r.val = 2 then if c.val = 1 ∨ c.val = 3 then γ - 1 else 0
            else if c.val = r.val + 1 then γ else 0) * h c =
          (if c = ⟨0, by omega⟩ then γ * h ⟨0, by omega⟩ else 0) +
          (if c = ⟨1, by omega⟩ then h ⟨1, by omega⟩ else 0) := fun c => by
        rw [ite_eq_left hr]
        by_cases h0 : c.val = 0
        · have hc : c = ⟨0, by omega⟩ := Fin.ext h0
          rw [hc]; simp [Fin.ext_iff]
        · by_cases h1c : c.val = 1
          · have hc : c = ⟨1, by omega⟩ := Fin.ext h1c
            rw [hc]; simp [Fin.ext_iff]
          · simp [ite_eq_right h0, ite_eq_right h1c, Fin.ext_iff]
      rw [Finset.sum_congr rfl fun c _ => hsub c, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [ite_eq_right (by omega), ite_eq_left hr]
      have hsub : ∀ c : Fin d,
          (if r.val = 0 then if c.val = 0 then γ else if c.val = 1 then 1 else 0
            else if r.val = 1 then if c.val = 2 then γ else if c.val = 3 then 1 else 0
            else if r.val = 2 then if c.val = 1 ∨ c.val = 3 then γ - 1 else 0
            else if c.val = r.val + 1 then γ else 0) * h c =
          (if c = ⟨2, by omega⟩ then γ * h ⟨2, by omega⟩ else 0) +
          (if c = ⟨3, by omega⟩ then h ⟨3, by omega⟩ else 0) := fun c => by
        rw [ite_eq_right (by omega), ite_eq_left hr]
        by_cases h2c : c.val = 2
        · have hc : c = ⟨2, by omega⟩ := Fin.ext h2c
          rw [hc]; simp [Fin.ext_iff]
        · by_cases h3c : c.val = 3
          · have hc : c = ⟨3, by omega⟩ := Fin.ext h3c
            rw [hc]; simp [Fin.ext_iff]
          · simp [ite_eq_right h2c, ite_eq_right h3c, Fin.ext_iff]
      rw [Finset.sum_congr rfl fun c _ => hsub c, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]
      have hsub : ∀ c : Fin d,
          (if r.val = 0 then if c.val = 0 then γ else if c.val = 1 then 1 else 0
            else if r.val = 1 then if c.val = 2 then γ else if c.val = 3 then 1 else 0
            else if r.val = 2 then if c.val = 1 ∨ c.val = 3 then γ - 1 else 0
            else if c.val = r.val + 1 then γ else 0) * h c =
          (if c = ⟨1, by omega⟩ then (γ - 1) * h ⟨1, by omega⟩ else 0) +
          (if c = ⟨3, by omega⟩ then (γ - 1) * h ⟨3, by omega⟩ else 0) := fun c => by
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr]
        by_cases h1c : c.val = 1
        · have hc : c = ⟨1, by omega⟩ := Fin.ext h1c
          rw [hc]; simp [Fin.ext_iff]
        · by_cases h3c : c.val = 3
          · have hc : c = ⟨3, by omega⟩ := Fin.ext h3c
            rw [hc]; simp [Fin.ext_iff]
          · simp [h1c, h3c, Fin.ext_iff]
      rw [Finset.sum_congr rfl fun c _ => hsub c, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hsub : ∀ c : Fin d,
          (if r.val = 0 then if c.val = 0 then γ else if c.val = 1 then 1 else 0
            else if r.val = 1 then if c.val = 2 then γ else if c.val = 3 then 1 else 0
            else if r.val = 2 then if c.val = 1 ∨ c.val = 3 then γ - 1 else 0
            else if c.val = r.val + 1 then γ else 0) * h c =
          if c = ⟨r.val + 1, by omega⟩ then γ * h ⟨r.val + 1, by omega⟩ else 0 := fun c => by
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases hrc : c.val = r.val + 1
        · have hc : c = ⟨r.val + 1, by omega⟩ := Fin.ext hrc
          rw [hc]; simp
        · simp [Fin.ext_iff, hrc]
      rw [Finset.sum_congr rfl fun c _ => hsub c]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hr0_1 := congrFun h1 ⟨0, by omega⟩
  have hr0_2 := congrFun h2 ⟨0, by omega⟩
  rw [heval α ⟨0, by omega⟩] at hr0_1
  rw [heval β ⟨0, by omega⟩] at hr0_2
  simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
    Fin.ext_iff, OfNat.zero_ne_ofNat, mul_zero] at hr0_1 hr0_2
  have hh0 : h ⟨0, by omega⟩ = 0 := by
    have hdiff : (α - β) * h ⟨0, by omega⟩ = 0 := by
      calc (α - β) * h ⟨0, by omega⟩
          = (α * h ⟨0, by omega⟩ + h ⟨1, by omega⟩) -
            (β * h ⟨0, by omega⟩ + h ⟨1, by omega⟩) := by ring
        _ = 0 - 0 := by rw [hr0_1, hr0_2]
        _ = 0 := sub_zero 0
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hh1 : h ⟨1, by omega⟩ = 0 := by
    rw [hh0, mul_zero, zero_add] at hr0_1; exact hr0_1
  have hr1_1 := congrFun h1 ⟨1, by omega⟩
  have hr1_2 := congrFun h2 ⟨1, by omega⟩
  rw [heval α ⟨1, by omega⟩] at hr1_1
  rw [heval β ⟨1, by omega⟩] at hr1_2
  simp only [Nat.one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
    Fin.ext_iff, show (1 : ℕ) ≠ 2 by omega, mul_zero] at hr1_1 hr1_2
  have hh2 : h ⟨2, by omega⟩ = 0 := by
    have hdiff : (α - β) * h ⟨2, by omega⟩ = 0 := by
      calc (α - β) * h ⟨2, by omega⟩
          = (α * h ⟨2, by omega⟩ + h ⟨3, by omega⟩) -
            (β * h ⟨2, by omega⟩ + h ⟨3, by omega⟩) := by ring
        _ = 0 - 0 := by rw [hr1_1, hr1_2]
        _ = 0 := sub_zero 0
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
  have hh3 : h ⟨3, by omega⟩ = 0 := by
    rw [hh2, mul_zero, zero_add] at hr1_1; exact hr1_1
  ext c
  by_cases hc0 : c.val = 0
  · rw [show c = ⟨0, by omega⟩ from Fin.ext hc0]; exact hh0
  · by_cases hc1 : c.val = 1
    · rw [show c = ⟨1, by omega⟩ from Fin.ext hc1]; exact hh1
    · by_cases hc2 : c.val = 2
      · rw [show c = ⟨2, by omega⟩ from Fin.ext hc2]; exact hh2
      · by_cases hc3 : c.val = 3
        · rw [show c = ⟨3, by omega⟩ from Fin.ext hc3]; exact hh3
        · have hr_eq := congrFun h1 ⟨c.val - 1, by omega⟩
          rw [heval α ⟨c.val - 1, by omega⟩] at hr_eq
          simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply, Fin.ext_iff] at hr_eq
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), mul_zero] at hr_eq
          have hα0 : α ≠ 0 := by linarith
          have hcz := (mul_eq_zero.mp hr_eq).resolve_left hα0
          rwa [show (⟨c.val - 1 + 1, by omega⟩ : Fin d) = c from Fin.ext (by dsimp; omega)] at hcz

private lemma thm5_local_model_e2 {d : ℕ} (hd : 4 ≤ d) {Q' : Set (Fin d → ℚ)}
    (hQ'_rat : IsRationalPolyhedron Q') (hQ'_orth : Q' ⊆ orthantCone d)
    {ε : ℚ} (hε : 0 < ε) (hQ'_box : ∀ y : Fin d → ℚ, (∀ j, 0 ≤ y j ∧ y j ≤ ε) → y ∈ Q')
    (α : ℕ) (hα : 2 ≤ α) :
    affDim (piAlphaLM d (α : ℚ) '' Q') = d - 1 ∧
      IsPolyCircuit (piAlphaLM d (α : ℚ) '' Q') (stdBasis ⟨2, by omega⟩) := by
  let αq : ℚ := (α : ℚ)
  have hαq : (2 : ℚ) ≤ αq := by dsimp [αq]; exact_mod_cast hα
  let Pα := piAlphaLM d αq '' Q'
  have h0Q' : (0 : Fin d → ℚ) ∈ Q' := hQ'_box 0 fun _ => ⟨le_rfl, hε.le⟩
  have h0P : (0 : Fin (d - 1) → ℚ) ∈ Pα := ⟨0, h0Q', map_zero _⟩
  have hε_std : ∀ j : Fin d, ε • stdBasis j ∈ Q' := fun j =>
    hQ'_box _ fun k => by
      simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
      by_cases hkj : k = j <;> simp [hkj, hε.le]
  let w : Fin (d - 1) → (Fin (d - 1) → ℚ) := fun r =>
    if r.val = 0 then piAlphaLM d αq (ε • stdBasis ⟨0, by omega⟩)
    else if r.val = 1 then piAlphaLM d αq (ε • stdBasis ⟨2, by omega⟩)
    else if r.val = 2 then piAlphaLM d αq (ε • stdBasis ⟨1, by omega⟩)
    else piAlphaLM d αq (ε • stdBasis ⟨r.val + 1, by omega⟩)
  have hw_mem : ∀ r : Fin (d - 1), w r ∈ Pα := fun r => by
    dsimp [w]; split_ifs <;> exact ⟨_, hε_std _, rfl⟩
  have hw_eq : ∀ r : Fin (d - 1),
      w r = if r.val = 0 then (αq * ε) • stdBasis ⟨0, by omega⟩
            else if r.val = 1 then (αq * ε) • stdBasis ⟨1, by omega⟩
            else if r.val = 2 then ε • stdBasis ⟨0, by omega⟩ + ((αq - 1) * ε) • stdBasis ⟨2, by omega⟩
            else (αq * ε) • stdBasis r := fun r => by
    dsimp [w]
    by_cases h0 : r.val = 0
    · rw [ite_eq_left h0, ite_eq_left h0, map_smul, piAlphaLM_stdBasis_0 hd αq, smul_smul]; ring_nf
    · by_cases h1 : r.val = 1
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1, map_smul,
          piAlphaLM_stdBasis_2 hd αq, smul_smul]; ring_nf
      · by_cases h2 : r.val = 2
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right h0, ite_eq_right h1,
            ite_eq_left h2, map_smul, piAlphaLM_stdBasis_1 hd αq, smul_add, smul_smul]
          ring_nf
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h0, ite_eq_right h1,
            ite_eq_right h2, map_smul, piAlphaLM_stdBasis_ge4 hd αq (by omega), smul_smul]
          ring_nf
  have hP_affDir : affDir Pα = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hstd_in : ∀ r : Fin (d - 1), stdBasis r ∈ affDir Pα := fun r => by
      have hw_in : ∀ s : Fin (d - 1), w s ∈ affDir Pα := fun s =>
        Submodule.subset_span ⟨w s, hw_mem s, 0, h0P, by simp⟩
      have hαε : αq * ε ≠ 0 := mul_ne_zero (by linarith) hε.ne'
      have hα1ε : (αq - 1) * ε ≠ 0 := mul_ne_zero (by linarith) hε.ne'
      by_cases h0 : r.val = 0
      · have hwe := hw_eq ⟨0, by omega⟩
        simp only [↓reduceIte] at hwe
        have hs0 : (αq * ε)⁻¹ • w ⟨0, by omega⟩ ∈ affDir Pα := Submodule.smul_mem _ _ (hw_in _)
        rw [hwe, smul_smul, inv_mul_cancel₀ hαε, one_smul] at hs0
        rwa [show r = ⟨0, by omega⟩ from Fin.ext h0]
      · by_cases h1 : r.val = 1
        · have hwe := hw_eq ⟨1, by omega⟩
          simp only [Nat.one_ne_zero, ↓reduceIte] at hwe
          have hs1 : (αq * ε)⁻¹ • w ⟨1, by omega⟩ ∈ affDir Pα := Submodule.smul_mem _ _ (hw_in _)
          rw [hwe, smul_smul, inv_mul_cancel₀ hαε, one_smul] at hs1
          rwa [show r = ⟨1, by omega⟩ from Fin.ext h1]
        · by_cases h2 : r.val = 2
          · have hwe0 := hw_eq ⟨0, by omega⟩
            have hwe2 := hw_eq ⟨2, by omega⟩
            simp only [↓reduceIte, show (2 : ℕ) ≠ 0 by omega,
              show (2 : ℕ) ≠ 1 by omega] at hwe0 hwe2
            have hs0 : (αq * ε)⁻¹ • w ⟨0, by omega⟩ ∈ affDir Pα :=
              Submodule.smul_mem _ _ (hw_in _)
            rw [hwe0, smul_smul, inv_mul_cancel₀ hαε, one_smul] at hs0
            have hd2 := Submodule.sub_mem _ (hw_in ⟨2, by omega⟩) (Submodule.smul_mem _ ε hs0)
            rw [hwe2, add_sub_cancel_left] at hd2
            have hs2 := Submodule.smul_mem _ ((αq - 1) * ε)⁻¹ hd2
            rw [smul_smul, inv_mul_cancel₀ hα1ε, one_smul] at hs2
            rwa [show r = ⟨2, by omega⟩ from Fin.ext h2]
          · have hwe := hw_eq r
            rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] at hwe
            have hsr := Submodule.smul_mem _ (αq * ε)⁻¹ (hw_in r)
            rwa [hwe, smul_smul, inv_mul_cancel₀ hαε, one_smul] at hsr
    have hy_sum : y = ∑ r : Fin (d - 1), y r • stdBasis r := by
      ext i; simp [Finset.sum_apply, stdBasis_apply]
    rw [hy_sum]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (hstd_in r)
  have hP_dim : affDim Pα = d - 1 := by
    rw [affDim, hP_affDir, finrank_top, Module.finrank_fin_fun]
  have hP_rat : IsRationalPolyhedron Pα := IsRationalPolyhedron.image_linear hQ'_rat (piAlphaLM d αq)
  have hP_ne : Pα.Nonempty := ⟨0, h0P⟩
  obtain ⟨pP, qP, SP, hminP⟩ := exists_minimalDesc hP_rat hP_ne
  have hP_orth : ∀ y ∈ Pα, ∀ i : Fin (d - 1), 0 ≤ y i := by
    rintro _ ⟨x, hx, rfl⟩ i
    exact piAlphaLM_nonneg αq hαq (fun j => hQ'_orth hx j) i
  have hFacet_i : ∀ i : Fin (d - 1), i.val ≠ 2 →
      IsFacet Pα {y ∈ Pα | y i = 0} ∧
        (∀ k : Fin (d - 1), k ≠ i → stdBasis k ∈ affDir {y ∈ Pα | y i = 0}) ∧
        w i i ≠ 0 := fun i hi2 => by
    let Fi : Set (Fin (d - 1) → ℚ) := {y ∈ Pα | y i = 0}
    have h0F : (0 : Fin (d - 1) → ℚ) ∈ Fi := ⟨h0P, rfl⟩
    have hwi_pos : 0 < w i i := by
      have hwe := hw_eq i
      by_cases h0 : i.val = 0
      · rw [ite_eq_left h0] at hwe
        rw [hwe, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
          ite_eq_left (Fin.ext h0), mul_one]
        exact mul_pos (by linarith) hε
      · by_cases h1 : i.val = 1
        · rw [ite_eq_right h0, ite_eq_left h1] at hwe
          rw [hwe, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
            ite_eq_left (Fin.ext h1), mul_one]
          exact mul_pos (by linarith) hε
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hi2] at hwe
          rw [hwe, Pi.smul_apply, smul_eq_mul, stdBasis_apply, ite_eq_left rfl, mul_one]
          exact mul_pos (by linarith) hε
    have hFi_ssub : Fi ⊂ Pα := ⟨fun _ h => h.1, fun hsub => by
      have hwi_in : w i ∈ Fi := hsub (hw_mem i)
      linarith [hwi_in.2]⟩
    have hFi_face : IsFace Pα Fi := by
      refine ⟨fun _ h => h.1, Or.inr ⟨-(stdBasis i), 0, fun y hy => ?_, ?_⟩⟩
      · rw [neg_dotProduct, stdBasis_dotProduct]; linarith [hP_orth y hy i]
      · ext y; simp only [Fi, Set.mem_sep_iff, neg_dotProduct, stdBasis_dotProduct, neg_eq_zero]
    let projI : (Fin (d - 1) → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun y => y i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hFi_dir : affDir Fi = LinearMap.ker projI := by
      apply le_antisymm
      · rw [affDir, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩
        change (x - y) i = 0
        rw [Pi.sub_apply, hx.2, hy.2, sub_self]
      · intro y hy
        change y i = 0 at hy
        have h_std_ker : ∀ r : Fin (d - 1), r ≠ i → stdBasis r ∈ affDir Fi := fun r hri => by
          have hri_val : r.val ≠ i.val := fun h => hri (Fin.ext h)
          have hr2 : r.val ≠ 2 → w r ∈ Fi := fun hr2 => by
            refine ⟨hw_mem r, ?_⟩
            have hwe := hw_eq r
            by_cases h0 : r.val = 0
            · rw [ite_eq_left h0] at hwe
              rw [hwe, Pi.smul_apply, smul_eq_mul]
              simp only [stdBasis_apply, Fin.ext_iff]
              rw [ite_eq_right (by omega), mul_zero]
            · by_cases h1 : r.val = 1
              · rw [ite_eq_right h0, ite_eq_left h1] at hwe
                rw [hwe, Pi.smul_apply, smul_eq_mul]
                simp only [stdBasis_apply, Fin.ext_iff]
                rw [ite_eq_right (by omega), mul_zero]
              · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hr2] at hwe
                rw [hwe, Pi.smul_apply, smul_eq_mul, stdBasis_apply, ite_eq_right hri.symm, mul_zero]
          have hwF : ∀ z ∈ Fi, z ∈ affDir Fi := fun z hz =>
            Submodule.subset_span ⟨z, hz, 0, h0F, by simp⟩
          have hαε : αq * ε ≠ 0 := mul_ne_zero (by linarith) hε.ne'
          have hα1ε : (αq - 1) * ε ≠ 0 := mul_ne_zero (by linarith) hε.ne'
          by_cases h0 : r.val = 0
          · have hwe := hw_eq r
            rw [ite_eq_left h0] at hwe
            have hmem := Submodule.smul_mem _ (αq * ε)⁻¹ (hwF (w r) (hr2 (by omega)))
            rw [hwe, smul_smul, inv_mul_cancel₀ hαε, one_smul] at hmem
            rwa [show r = ⟨0, by omega⟩ from Fin.ext h0]
          · by_cases h1 : r.val = 1
            · have hwe := hw_eq r
              rw [ite_eq_right h0, ite_eq_left h1] at hwe
              have hmem := Submodule.smul_mem _ (αq * ε)⁻¹ (hwF (w r) (hr2 (by omega)))
              rw [hwe, smul_smul, inv_mul_cancel₀ hαε, one_smul] at hmem
              rwa [show r = ⟨1, by omega⟩ from Fin.ext h1]
            · by_cases hr2eq : r.val = 2
              · by_cases hi0 : i.val = 0
                · let u2 := piAlphaLM d αq (ε • stdBasis ⟨3, by omega⟩)
                  have hu2_mem : u2 ∈ Fi := by
                    refine ⟨⟨_, hε_std _, rfl⟩, ?_⟩
                    dsimp [u2]
                    rw [map_smul, piAlphaLM_stdBasis_3 hd αq, Pi.smul_apply, Pi.add_apply,
                      Pi.smul_apply]
                    simp only [stdBasis_apply, Fin.ext_iff]
                    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                    ring
                  have hu2_eq : u2 = ε • stdBasis ⟨1, by omega⟩ +
                      ((αq - 1) * ε) • stdBasis ⟨2, by omega⟩ := by
                    dsimp [u2]; rw [map_smul, piAlphaLM_stdBasis_3 hd αq, smul_add, smul_smul]
                    ring_nf
                  have hw1_in : stdBasis ⟨1, by omega⟩ ∈ affDir Fi := by
                    have hwe1 := hw_eq ⟨1, by omega⟩
                    simp only [Nat.one_ne_zero, ↓reduceIte] at hwe1
                    have hm1 : w ⟨1, by omega⟩ ∈ Fi := by
                      refine ⟨hw_mem _, ?_⟩
                      rw [hwe1, Pi.smul_apply, smul_eq_mul]
                      simp only [stdBasis_apply, Fin.ext_iff]
                      rw [ite_eq_right (by omega), mul_zero]
                    have := Submodule.smul_mem _ (αq * ε)⁻¹ (hwF _ hm1)
                    rwa [hwe1, smul_smul, inv_mul_cancel₀ hαε, one_smul] at this
                  have hd2 := Submodule.sub_mem _ (hwF _ hu2_mem) (Submodule.smul_mem _ ε hw1_in)
                  rw [hu2_eq, add_sub_cancel_left] at hd2
                  have := Submodule.smul_mem _ ((αq - 1) * ε)⁻¹ hd2
                  rw [smul_smul, inv_mul_cancel₀ hα1ε, one_smul] at this
                  rwa [show r = ⟨2, by omega⟩ from Fin.ext hr2eq]
                · have hwe2 := hw_eq ⟨2, by omega⟩
                  simp only [show (2 : ℕ) ≠ 0 by omega,
                    show (2 : ℕ) ≠ 1 by omega, ↓reduceIte] at hwe2
                  have hw2_F : w ⟨2, by omega⟩ ∈ Fi := by
                    refine ⟨hw_mem _, ?_⟩
                    rw [hwe2, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
                    simp only [stdBasis_apply, Fin.ext_iff]
                    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                    ring
                  have hw0_in : stdBasis ⟨0, by omega⟩ ∈ affDir Fi := by
                    have hwe0 := hw_eq ⟨0, by omega⟩
                    simp only [↓reduceIte] at hwe0
                    have hm0 : w ⟨0, by omega⟩ ∈ Fi := by
                      refine ⟨hw_mem _, ?_⟩
                      rw [hwe0, Pi.smul_apply, smul_eq_mul]
                      simp only [stdBasis_apply, Fin.ext_iff]
                      rw [ite_eq_right (by omega), mul_zero]
                    have := Submodule.smul_mem _ (αq * ε)⁻¹ (hwF _ hm0)
                    rwa [hwe0, smul_smul, inv_mul_cancel₀ hαε, one_smul] at this
                  have hd2 := Submodule.sub_mem _ (hwF _ hw2_F) (Submodule.smul_mem _ ε hw0_in)
                  rw [hwe2, add_sub_cancel_left] at hd2
                  have := Submodule.smul_mem _ ((αq - 1) * ε)⁻¹ hd2
                  rw [smul_smul, inv_mul_cancel₀ hα1ε, one_smul] at this
                  rwa [show r = ⟨2, by omega⟩ from Fin.ext hr2eq]
              · have hwe := hw_eq r
                rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hr2eq] at hwe
                have := Submodule.smul_mem _ (αq * ε)⁻¹ (hwF _ (hr2 hr2eq))
                rwa [hwe, smul_smul, inv_mul_cancel₀ hαε, one_smul] at this
        have hy_sum : y = ∑ r ∈ Finset.univ.erase i, y r • stdBasis r := by
          ext j
          rw [Finset.sum_apply]
          by_cases hji : j = i
          · subst hji; rw [hy]
            exact (Finset.sum_eq_zero fun r hr => by
              simp only [Finset.mem_erase, Pi.smul_apply, smul_eq_mul, stdBasis_apply] at hr ⊢
              rw [ite_eq_right hr.1.symm, mul_zero]).symm
          · have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
            rw [Finset.sum_eq_single j (fun r _ hrj => by
                simp only [Pi.smul_apply, smul_eq_mul, stdBasis_apply]
                rw [ite_eq_right hrj.symm, mul_zero])
              (fun h => absurd hj_mem h)]
            simp [stdBasis_apply]
        rw [hy_sum]
        exact Submodule.sum_mem _ fun r hr =>
          Submodule.smul_mem _ _ (h_std_ker r (Finset.mem_erase.mp hr).1)
    have hker_dim : Module.finrank ℚ (LinearMap.ker projI) + 1 = d - 1 := by
      have hrank := LinearMap.finrank_range_add_finrank_ker projI
      have hsurj : LinearMap.range projI = ⊤ := eq_top_iff.mpr fun q _ =>
        ⟨q • stdBasis i, by simp [projI, stdBasis_apply]⟩
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrank
      omega
    exact ⟨⟨⟨0, h0F⟩, hFi_ssub, hFi_face, by rw [affDim, hFi_dir, hP_dim]; exact hker_dim⟩,
      fun k hki => by rw [hFi_dir]; change stdBasis k i = 0; simp [stdBasis_apply, hki.symm],
      hwi_pos.ne'⟩
  have he2_circ : IsCircuit SP (stdBasis ⟨2, by omega⟩) := by
    have hSA : ∀ y : Fin (d - 1) → ℚ, SP.A *ᵥ y = 0 := fun y => by
      have hy_mem : y ∈ SP.A.mulVecLin.ker := by
        rw [hminP.ker_eq_affDir, hP_affDir]; exact Submodule.mem_top
      exact hy_mem
    have hrow_of : ∀ i : Fin (d - 1), i.val ≠ 2 → ∃ r : Fin qP,
        (∀ k : Fin (d - 1), k ≠ i → SP.B r k = 0) ∧ SP.B r i ≠ 0 := fun i hi2 => by
      have hFi := hFacet_i i hi2
      obtain ⟨r, hr_eq, hr_van⟩ := minimalDesc_facet_row_vanishes hminP hFi.1
      have hrd : SP.d r = 0 := by
        have h0in : (0 : Fin (d - 1) → ℚ) ∈ {y ∈ Pα | y i = 0} := ⟨h0P, rfl⟩
        rw [hr_eq] at h0in
        simpa [Matrix.mulVec_zero] using h0in.2.symm
      have hB_off : ∀ k : Fin (d - 1), k ≠ i → SP.B r k = 0 := fun k hki => by
        have hwk := hr_van (stdBasis k) (hFi.2.1 k hki)
        rwa [dotProduct_stdBasis] at hwk
      have hB_diag : SP.B r i ≠ 0 := by
        intro hri0
        have hwi_F : w i ∈ {y ∈ Pα | y i = 0} := by
          rw [hr_eq]
          refine ⟨hw_mem i, ?_⟩
          rw [hrd, Matrix.mulVec]
          refine Finset.sum_eq_zero fun k _ => ?_
          dsimp only
          by_cases hki : k = i
          · subst hki; rw [hri0, zero_mul]
          · rw [hB_off k hki, zero_mul]
        exact hFi.2.2 hwi_F.2
      exact ⟨r, hB_off, hB_diag⟩
    refine ⟨hSA _, stdBasis_ne_zero _, fun y _ hy0 hsub => ?_⟩
    have hy_zero : ∀ i : Fin (d - 1), i.val ≠ 2 → y i = 0 := fun i hi2 => by
      obtain ⟨r, hr_off, hr_diag⟩ := hrow_of i hi2
      have hnot_e2 : r ∉ supp (SP.B *ᵥ stdBasis ⟨2, by omega⟩) := by
        rw [mem_supp_iff, not_not]
        change (∑ k : Fin (d - 1), SP.B r k * stdBasis ⟨2, by omega⟩ k) = 0
        rw [Finset.sum_eq_single ⟨2, by omega⟩
          (fun k _ hk2 => by simp [stdBasis_apply, hk2]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [stdBasis_apply, hr_off ⟨2, by omega⟩ (Fin.ne_of_val_ne hi2.symm)]
      have hnot_y : r ∉ supp (SP.B *ᵥ y) := fun hyr => hnot_e2 (hsub hyr)
      rw [mem_supp_iff, not_not] at hnot_y
      have hval : (SP.B *ᵥ y) r = SP.B r i * y i := by
        change (∑ k : Fin (d - 1), SP.B r k * y k) = SP.B r i * y i
        rw [Finset.sum_eq_single i (fun k _ hki => by rw [hr_off k hki, zero_mul])
          (fun h => absurd (Finset.mem_univ i) h)]
      rw [hval] at hnot_y
      exact (mul_eq_zero.mp hnot_y).resolve_left hr_diag
    have hy2_ne : y ⟨2, by omega⟩ ≠ 0 := by
      intro h20
      apply hy0; ext i
      by_cases hi2 : i.val = 2
      · rw [show i = ⟨2, by omega⟩ from Fin.ext hi2, h20]; rfl
      · exact hy_zero i hi2
    have hy_eq : y = y ⟨2, by omega⟩ • stdBasis ⟨2, by omega⟩ := by
      ext i
      by_cases hi2 : i.val = 2
      · rw [show i = ⟨2, by omega⟩ from Fin.ext hi2]; simp [stdBasis_apply]
      · rw [hy_zero i hi2, Pi.smul_apply, smul_eq_mul, stdBasis_apply,
          ite_eq_right (Fin.ne_of_val_ne hi2), mul_zero]
    conv_lhs => rw [hy_eq, Matrix.mulVec_smul]
    exact supp_smul hy2_ne (SP.B *ᵥ stdBasis ⟨2, by omega⟩)
  exact ⟨hP_dim, (isPolyCircuit_iff_isCircuit hminP _).mpr he2_circ⟩

private lemma isRationalPolyhedron_image_add {n : ℕ} {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) (t : Fin n → ℚ) :
    IsRationalPolyhedron ((fun z => z + t) '' P) := by
  obtain ⟨p, q, S, hS⟩ := exists_linSys_of_isRationalPolyhedron hP
  let S' : LinSys p q n := ⟨S.A, S.b + S.A *ᵥ t, S.B, S.d + S.B *ᵥ t⟩
  have hS'_poly : S'.poly = (fun z => z + t) '' P := by
    ext x
    simp only [LinSys.poly, S', Set.mem_ofPred_eq, Set.mem_image, ← hS]
    constructor
    · rintro ⟨hxA, hxB⟩
      refine ⟨x - t, ⟨?_, fun i => ?_⟩, sub_add_cancel x t⟩
      · rw [Matrix.mulVec_sub, hxA]; abel
      · rw [Matrix.mulVec_sub, Pi.sub_apply]
        have := hxB i; rw [Pi.add_apply] at this; linarith
    · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
      refine ⟨by rw [Matrix.mulVec_add, hyA], fun i => ?_⟩
      have := hyB i; rw [Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]; linarith
  rw [← hS'_poly]
  exact S'.isRationalPolyhedron

private lemma eps_bound_finite {ι : Type*} [Fintype ι] (A B : ι → ℚ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 < B i) (cond : ι → Prop) [DecidablePred cond] :
    let D := (1 : ℚ) + ∑ i : ι, if cond i then A i / B i else 0
    0 < D⁻¹ ∧ ∀ i, cond i → D⁻¹ * A i < B i := by
  intro D
  have hterm_nn : ∀ i : ι, 0 ≤ if cond i then A i / B i else 0 := fun i => by
    split_ifs
    · exact div_nonneg (hA i) (hB i).le
    · exact le_rfl
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one
    (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun i _ => hterm_nn i))
  refine ⟨inv_pos.mpr hD_pos, fun i hi => ?_⟩
  have hle : A i / B i ≤ ∑ j : ι, (if cond j then A j / B j else 0) := by
    have := Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
    rwa [ite_eq_left hi] at this
  have hlt : A i / B i < D := by dsimp [D]; linarith
  have hmul : (A i / B i) * (B i * D⁻¹) < D * (B i * D⁻¹) :=
    mul_lt_mul_of_pos_right hlt (mul_pos (hB i) (inv_pos.mpr hD_pos))
  have hBi : B i ≠ 0 := (hB i).ne'
  have hDi : D ≠ 0 := hD_pos.ne'
  calc D⁻¹ * A i = (A i / B i) * (B i * D⁻¹) := by field_simp [hBi, hDi]
    _ < D * (B i * D⁻¹) := hmul
    _ = B i := by field_simp [hDi]

/-- **BB23 Theorem 5 (Non-Inheritance from Any Extension with a Nondegenerate Vertex):**
For any rational polyhedron `Q ⊆ ℚ^m` with `4 ≤ affDim Q` possessing a nondegenerate vertex
`v` (`IsNondegenerateVertex Q v`), there exists a linear map
`π : (Fin m → ℚ) →ₗ[ℚ] (Fin (affDim Q - 1) → ℚ)` such that `π '' Q` is full-dimensional
(`affDim (π '' Q) = affDim Q - 1`) and `C(π '' Q) ⊈ π '' C(Q)`. -/
theorem thm5_nondegenerate_vertex_extension {m : ℕ} {Q : Set (Fin m → ℚ)}
    (hQ_rat : IsRationalPolyhedron Q) (hd_ge : 4 ≤ affDim Q)
    {v : Fin m → ℚ} (hv : IsNondegenerateVertex Q v) :
    ∃ π : (Fin m → ℚ) →ₗ[ℚ] (Fin (affDim Q - 1) → ℚ),
      affDim (π '' Q) = affDim Q - 1 ∧
        ∃ g : Fin (affDim Q - 1) → ℚ,
          IsPolyCircuit (π '' Q) g ∧ g ∉ π '' {h | IsPolyCircuit Q h} := by
  classical
  rcases hv with ⟨hv_vtx, p, q, SQ, hmin, hI_card⟩
  let d : ℕ := affDim Q
  have hd : 4 ≤ d := hd_ge
  let I : Finset (Fin q) := Finset.univ.filter fun i : Fin q => (SQ.B *ᵥ v) i = SQ.d i
  have hI_eq : I.card = d := hI_card
  let eI : I ≃ Fin d := (I.equivFin).trans (finCongr hI_eq)
  let Φ : (Fin m → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun x j => -(SQ.B (eI.symm j).1 ⬝ᵥ x)
      map_add' := fun x y => by ext j; simp [dotProduct_add]; ring
      map_smul' := fun r x => by ext j; simp [dotProduct_smul, smul_eq_mul] }
  let L_dir : (affDir Q) →ₗ[ℚ] (Fin d → ℚ) := Φ.comp (affDir Q).subtype
  have hL_inj : Function.Injective L_dir := fun y1 y2 h12 => by
    have hy : y1.1 - y2.1 ∈ affDir Q := Submodule.sub_mem _ y1.2 y2.2
    have hyA : SQ.A *ᵥ (y1.1 - y2.1) = 0 := by
      have hm : (y1.1 - y2.1) ∈ SQ.A.mulVecLin.ker := hmin.ker_eq_affDir.symm ▸ hy
      exact hm
    have hL0 : L_dir (y1 - y2) = 0 := by rw [map_sub, h12, sub_self]
    have hyB : ∀ i : Fin q, (SQ.B *ᵥ v) i = SQ.d i → (SQ.B *ᵥ (y1.1 - y2.1)) i = 0 := by
      intro i hi
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hj := congrFun hL0 (eI ⟨i, hiI⟩)
      change -(SQ.B (eI.symm (eI ⟨i, hiI⟩)).1 ⬝ᵥ (y1.1 - y2.1)) = 0 at hj
      simp only [Equiv.symm_apply_apply] at hj
      have hdot : (SQ.B *ᵥ (y1.1 - y2.1)) i = SQ.B i ⬝ᵥ (y1.1 - y2.1) := rfl
      linarith [hj, hdot]
    have hv_bs : IsBasicSol SQ v :=
      ((isVertex_iff_feasible_basicSol SQ v).mp (hmin.poly_eq ▸ hv_vtx)).2
    have hzero := hv_bs.2 (y1.1 - y2.1) hyA hyB
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hL_surj : Function.Surjective L_dir := by
    have hr : LinearMap.range L_dir = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have hfn := LinearMap.finrank_range_add_finrank_ker L_dir
      rw [LinearMap.ker_eq_bot.mpr hL_inj, finrank_bot, add_zero] at hfn
      have hdom : Module.finrank ℚ ↥(affDir Q) = d := rfl
      rw [hdom] at hfn
      simpa [Module.finrank_fin_fun] using hfn)
    intro y; exact LinearMap.mem_range.mp (hr ▸ Submodule.mem_top)
  let e_aff : (affDir Q) ≃ₗ[ℚ] (Fin d → ℚ) := LinearEquiv.ofBijective L_dir ⟨hL_inj, hL_surj⟩
  let t0 : Fin d → ℚ := -(Φ v)
  let Q' : Set (Fin d → ℚ) := (fun x => Φ x + t0) '' Q
  have hQ'_img_aff : Q' = (fun z => z + t0) '' (Φ '' Q) := by
    ext z
    constructor
    · rintro ⟨x, hxQ, rfl⟩
      exact ⟨Φ x, ⟨x, hxQ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxQ, rfl⟩, rfl⟩
      exact ⟨x, hxQ, rfl⟩
  have hQ'_rat : IsRationalPolyhedron Q' := by
    rw [hQ'_img_aff]
    exact isRationalPolyhedron_image_add (IsRationalPolyhedron.image_linear hQ_rat Φ) t0
  have hQ'_orth : Q' ⊆ orthantCone d := by
    rintro _ ⟨x, hxQ, rfl⟩ j
    have hxS : x ∈ SQ.poly := hmin.poly_eq.symm ▸ hxQ
    have hi := (eI.symm j).2
    have hvi : (SQ.B *ᵥ v) (eI.symm j).1 = SQ.d (eI.symm j).1 := (Finset.mem_filter.mp hi).2
    have hxi : (SQ.B *ᵥ x) (eI.symm j).1 ≤ SQ.d (eI.symm j).1 := hxS.2 _
    change -(SQ.B (eI.symm j).1 ⬝ᵥ x) + -( -(SQ.B (eI.symm j).1 ⬝ᵥ v)) ≥ 0
    have hbx : (SQ.B *ᵥ x) (eI.symm j).1 = SQ.B (eI.symm j).1 ⬝ᵥ x := rfl
    have hbv : (SQ.B *ᵥ v) (eI.symm j).1 = SQ.B (eI.symm j).1 ⬝ᵥ v := rfl
    linarith
  let u : Fin d → (Fin m → ℚ) := fun j => (e_aff.symm (stdBasis j)).1
  have huA : ∀ j : Fin d, SQ.A *ᵥ u j = 0 := fun j => by
    have hm : u j ∈ SQ.A.mulVecLin.ker := hmin.ker_eq_affDir.symm ▸ (e_aff.symm (stdBasis j)).2
    exact hm
  have hΦu : ∀ j : Fin d, Φ (u j) = stdBasis j := fun j => by
    change L_dir (e_aff.symm (stdBasis j)) = stdBasis j
    exact e_aff.apply_symm_apply (stdBasis j)
  let A_box : Fin q → ℚ := fun l => ∑ j : Fin d, |(SQ.B *ᵥ u j) l|
  let B_box : Fin q → ℚ := fun l => if l ∈ I then 1 else SQ.d l - (SQ.B *ᵥ v) l
  let cond_box : Fin q → Prop := fun l => l ∉ I
  have hB_pos : ∀ l : Fin q, 0 < B_box l := fun l => by
    dsimp [B_box]; split_ifs with hl
    · exact zero_lt_one
    · have hvS : v ∈ SQ.poly := hmin.poly_eq.symm ▸ hv_vtx.1
      have hne : (SQ.B *ᵥ v) l ≠ SQ.d l := fun heq =>
        hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, heq⟩)
      linarith [lt_of_le_of_ne (hvS.2 l) hne]
  let ε : ℚ := ((1 : ℚ) + ∑ l : Fin q, if cond_box l then A_box l / B_box l else 0)⁻¹
  have hε_spec := eps_bound_finite A_box B_box (fun l => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    hB_pos cond_box
  have hε_pos : 0 < ε := hε_spec.1
  have hε_slack : ∀ l : Fin q, l ∉ I → ε * A_box l < SQ.d l - (SQ.B *ᵥ v) l := fun l hl => by
    have h := hε_spec.2 l hl
    dsimp [B_box] at h
    rwa [ite_eq_right hl] at h
  have hQ'_box : ∀ y : Fin d → ℚ, (∀ j, 0 ≤ y j ∧ y j ≤ ε) → y ∈ Q' := fun y hy => by
    let x := v + ∑ j : Fin d, y j • u j
    have hvS : v ∈ SQ.poly := hmin.poly_eq.symm ▸ hv_vtx.1
    have hxS : x ∈ SQ.poly := by
      refine ⟨?_, fun l => ?_⟩
      · dsimp [x]
        rw [Matrix.mulVec_add, Matrix.mulVec_sum, hvS.1]
        have hz : ∑ j : Fin d, SQ.A *ᵥ (y j • u j) = 0 := Finset.sum_eq_zero fun j _ => by
          rw [Matrix.mulVec_smul, huA j, smul_zero]
        rw [hz, add_zero]
      · dsimp [x]
        rw [Matrix.mulVec_add, Matrix.mulVec_sum, Pi.add_apply, Finset.sum_apply]
        by_cases hl : l ∈ I
        · let r : Fin d := eI ⟨l, hl⟩
          have hl_eq : l = (eI.symm r).1 := by simp [r]
          have hterm : ∀ j : Fin d, (SQ.B *ᵥ (y j • u j)) l = if j = r then -(y r) else 0 :=
            fun j => by
              rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
              have hΦj := congrFun (hΦu j) r
              change -(SQ.B (eI.symm r).1 ⬝ᵥ u j) = stdBasis j r at hΦj
              have hBu : (SQ.B *ᵥ u j) l = -(stdBasis j r) := by
                rw [hl_eq]; change SQ.B (eI.symm r).1 ⬝ᵥ u j = _; linarith
              rw [hBu, stdBasis_apply]
              by_cases hjr : j = r
              · subst hjr; simp
              · simp [hjr, Ne.symm hjr]
          rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          have hvl : (SQ.B *ᵥ v) l = SQ.d l := (Finset.mem_filter.mp hl).2
          linarith [(hy r).1]
        · have hsum_le : ∑ j : Fin d, (SQ.B *ᵥ (y j • u j)) l ≤ ε * A_box l := by
            calc ∑ j : Fin d, (SQ.B *ᵥ (y j • u j)) l
                = ∑ j : Fin d, y j * (SQ.B *ᵥ u j) l := Finset.sum_congr rfl fun j _ => by
                  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
              _ ≤ ∑ j : Fin d, ε * |(SQ.B *ᵥ u j) l| := Finset.sum_le_sum fun j _ => by
                  have h1 : y j * (SQ.B *ᵥ u j) l ≤ y j * |(SQ.B *ᵥ u j) l| :=
                    mul_le_mul_of_nonneg_left (le_abs_self _) (hy j).1
                  have h2 : y j * |(SQ.B *ᵥ u j) l| ≤ ε * |(SQ.B *ᵥ u j) l| :=
                    mul_le_mul_of_nonneg_right (hy j).2 (abs_nonneg _)
                  exact le_trans h1 h2
              _ = ε * A_box l := by rw [← Finset.mul_sum]
          have hadd_le : (SQ.B *ᵥ v) l + ∑ j : Fin d, (SQ.B *ᵥ (y j • u j)) l ≤
              (SQ.B *ᵥ v) l + ε * A_box l := add_le_add le_rfl hsum_le
          exact le_trans hadd_le (by linarith [hε_slack l hl])
    refine ⟨x, hmin.poly_eq.symm ▸ hxS, ?_⟩
    dsimp [x, t0]
    rw [map_add, map_sum]
    have hΦsum : ∑ j : Fin d, Φ (y j • u j) = y := by
      ext r
      rw [Finset.sum_apply]
      have hterm : ∀ j : Fin d, Φ (y j • u j) r = if j = r then y r else 0 := fun j => by
        rw [map_smul, hΦu j, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
        by_cases hjr : j = r
        · subst hjr; simp
        · simp [hjr, Ne.symm hjr]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hΦsum]; abel
  have h0Q' : (0 : Fin d → ℚ) ∈ Q' := hQ'_box 0 fun _ => ⟨le_rfl, hε_pos.le⟩
  have hQ'_ne : Q'.Nonempty := ⟨0, h0Q'⟩
  have h0_vtx : IsVertex Q' 0 := by
    refine ⟨h0Q', fun _ h => Set.mem_singleton_iff.mp h ▸ h0Q',
      Or.inr ⟨fun _ => -1, 0, fun y hy => ?_, ?_⟩⟩
    · change ∑ i : Fin d, (-1 : ℚ) * y i ≤ 0
      exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hQ'_orth hy i)
    · ext y
      simp only [Set.mem_singleton_iff, Set.mem_sep_iff]
      constructor
      · rintro rfl; refine ⟨h0Q', by simp⟩
      · rintro ⟨hyQ', hsum0⟩
        ext i
        have hi0 : (y i : ℚ) = 0 := by
          have hdot : (∑ j : Fin d, (-1 : ℚ) * y j) = 0 := hsum0
          have hpos : ∑ j : Fin d, y j = 0 := by
            have : -(∑ j : Fin d, y j) = 0 := by simpa [Finset.mul_sum] using hdot
            linarith
          have hle := Finset.single_le_sum (fun j _ => hQ'_orth hyQ' j) (Finset.mem_univ i)
          linarith [hQ'_orth hyQ' i]
        exact hi0
  obtain ⟨Fcirc, hF_mem, hF_cov⟩ := finite_polyCircuit_directions hQ'_rat hQ'_ne ⟨0, h0_vtx⟩
  let bad : Finset ℕ := (Finset.Icc 2 (Fcirc.card + 2)).filter fun α =>
    ∃ f ∈ Fcirc, ∃ c : ℚ, piAlphaLM d (α : ℚ) f = c • stdBasis ⟨2, by omega⟩
  have hbad_lt : bad.card < (Finset.Icc 2 (Fcirc.card + 2)).card := by
    have hF_ne0 : ∀ f ∈ Fcirc, f ≠ 0 := fun f hf => by
      obtain ⟨p', q', S', hmin', hc⟩ := hF_mem f hf
      exact hc.2.1
    have hmap_ex : ∀ α ∈ bad, ∃ f ∈ Fcirc, ∃ c : ℚ,
        piAlphaLM d (α : ℚ) f = c • stdBasis ⟨2, by omega⟩ := fun α hα =>
      (Finset.mem_filter.mp hα).2
    have hinj : ∀ a1 ∈ bad, ∀ a2 ∈ bad,
        ∀ (h1 : a1 ∈ bad) (h2 : a2 ∈ bad),
        Classical.choose (hmap_ex a1 h1) = Classical.choose (hmap_ex a2 h2) → a1 = a2 := by
      intro a1 _ a2 _ h1 h2 heq
      by_contra hne12
      obtain ⟨_, c1, hc1⟩ := Classical.choose_spec (hmap_ex a1 h1)
      obtain ⟨hf2_mem, c2, hc2⟩ := Classical.choose_spec (hmap_ex a2 h2)
      have ha1_ge : 2 ≤ a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1
      have ha2_ge : 2 ≤ a2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
      have ha1q : (2 : ℚ) ≤ a1 := by exact_mod_cast ha1_ge
      have ha2q : (2 : ℚ) ≤ a2 := by exact_mod_cast ha2_ge
      have hneq : (a1 : ℚ) ≠ (a2 : ℚ) := by exact_mod_cast hne12
      rw [heq] at hc1
      have h0 := piAlphaLM_ker_e2_disjoint hd ha1q ha2q hneq hc1 hc2
      exact hF_ne0 _ hf2_mem h0
    let pick : ℕ → (Fin d → ℚ) := fun α =>
      if h : α ∈ bad then Classical.choose (hmap_ex α h) else 0
    have hpick_mem : ∀ α ∈ bad, pick α ∈ Fcirc := fun α hα => by
      simp only [pick, hα, ↓reduceDIte]
      exact (Classical.choose_spec (hmap_ex α hα)).1
    have hpick_inj : ∀ a1 ∈ bad, ∀ a2 ∈ bad, pick a1 = pick a2 → a1 = a2 :=
      fun a1 ha1 a2 ha2 heq => by
        simp only [pick, ha1, ha2, ↓reduceDIte] at heq
        exact hinj a1 ha1 a2 ha2 ha1 ha2 heq
    have hcard_le : bad.card ≤ Fcirc.card := Finset.card_le_card_of_injOn pick
      (fun a ha => hpick_mem a (Finset.mem_coe.mp ha))
      (fun a1 ha1 a2 ha2 heq =>
        hpick_inj a1 (Finset.mem_coe.mp ha1) a2 (Finset.mem_coe.mp ha2) heq)
    have hIcc_card : (Finset.Icc 2 (Fcirc.card + 2)).card = Fcirc.card + 1 := by
      rw [Nat.card_Icc]; omega
    omega
  have hex_good : ∃ α ∈ Finset.Icc 2 (Fcirc.card + 2), α ∉ bad := by
    by_contra hall
    push Not at hall
    have hsub : Finset.Icc 2 (Fcirc.card + 2) ⊆ bad := fun α hα => hall α hα
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨α, hα_Icc, hα_nbad⟩ := hex_good
  have hα_ge : 2 ≤ α := (Finset.mem_Icc.mp hα_Icc).1
  obtain ⟨hPα_dim, hPα_e2⟩ := thm5_local_model_e2 hd hQ'_rat hQ'_orth hε_pos hQ'_box α hα_ge
  let π : (Fin m → ℚ) →ₗ[ℚ] (Fin (d - 1) → ℚ) := (piAlphaLM d (α : ℚ)).comp Φ
  let s0 : Fin (d - 1) → ℚ := -(piAlphaLM d (α : ℚ) t0)
  have himg_eq : (fun z => z + s0) '' (piAlphaLM d (α : ℚ) '' Q') = π '' Q := by
    ext y
    simp only [Q', Set.mem_image, π, LinearMap.comp_apply]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hxQ, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hxQ, ?_⟩
      simp only [map_add, s0]; abel
    · rintro ⟨x, hxQ, rfl⟩
      refine ⟨piAlphaLM d (α : ℚ) (Φ x + t0), ⟨Φ x + t0, ⟨x, hxQ, rfl⟩, rfl⟩, ?_⟩
      simp only [map_add, s0]; abel
  have hPα_rat : IsRationalPolyhedron (piAlphaLM d (α : ℚ) '' Q') :=
    IsRationalPolyhedron.image_linear hQ'_rat (piAlphaLM d (α : ℚ))
  have hPα_ne : (piAlphaLM d (α : ℚ) '' Q').Nonempty := hQ'_ne.image _
  have hπQ_rat : IsRationalPolyhedron (π '' Q) := IsRationalPolyhedron.image_linear hQ_rat π
  have hπQ_ne : (π '' Q).Nonempty := ⟨π v, v, hv_vtx.1, rfl⟩
  let idMap : (Fin (d - 1) → ℚ) →ₗ[ℚ] (Fin (d - 1) → ℚ) := LinearMap.id
  have himg_eq_id : (fun x => idMap x + s0) '' (piAlphaLM d (α : ℚ) '' Q') = π '' Q := by
    simpa [idMap] using himg_eq
  have hπQ_dim : affDim (π '' Q) = d - 1 := by
    rw [← himg_eq_id, affDim_image_affine_eq_of_inj _ idMap s0
      (fun x _ hx => by simpa [idMap] using hx), hPα_dim]
  have hlem_trans := lemma2_affIso_circuits hPα_rat hPα_ne hπQ_rat hπQ_ne
    idMap s0 himg_eq_id (fun a _ b _ h => by simpa [idMap] using h)
  have hlem_Q' := lemma2_affIso_circuits hQ_rat ⟨v, hv_vtx.1⟩ hQ'_rat hQ'_ne Φ t0 rfl
    (fun a ha b hb h => by
      have hab : a - b ∈ affDir Q := Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
      have h0 : L_dir ⟨a - b, hab⟩ = 0 := by
        change Φ (a - b) = 0; rw [map_sub]; exact sub_eq_zero.mpr (by
          have : Φ a + t0 = Φ b + t0 := h; exact add_right_cancel this)
      have := hL_inj (h0.trans (map_zero L_dir).symm)
      exact sub_eq_zero.mp (congrArg Subtype.val this))
  refine ⟨π, hπQ_dim, stdBasis ⟨2, by omega⟩, ?_, ?_⟩
  · simpa [idMap] using hlem_trans.2.2.1 (stdBasis ⟨2, by omega⟩) hPα_e2
  · rintro ⟨h, hhQ, hh_eq⟩
    have hh_Q' : IsPolyCircuit Q' (Φ h) := hlem_Q'.2.2.1 h hhQ
    obtain ⟨c, hc0, f, hf_mem, hf_eq⟩ := hF_cov (Φ h) hh_Q'
    have hπf : piAlphaLM d (α : ℚ) f = c⁻¹ • stdBasis ⟨2, by omega⟩ := by
      have h1 : piAlphaLM d (α : ℚ) (Φ h) = stdBasis ⟨2, by omega⟩ := hh_eq
      rw [hf_eq, map_smul] at h1
      calc piAlphaLM d (α : ℚ) f = c⁻¹ • (c • piAlphaLM d (α : ℚ) f) := by
            rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
        _ = c⁻¹ • stdBasis ⟨2, by omega⟩ := by rw [h1]
    exact hα_nbad (Finset.mem_filter.mpr ⟨hα_Icc, f, hf_mem, c⁻¹, hπf⟩)

/-- **Repaired BB23 Lemma 11 (`polyP n × [0, 1]^(m - n) → polyP n`):** For all `3 ≤ n` and
`n + 1 ≤ m`, taking `P := polyP n` and `Q` to be the coordinate-cast image of
`prodPoly (polyP n) (hypercube (m - n))` under `splitLeft` gives full-dimensional polytopes
with `affDim P = n < m = affDim Q`, complete circuit inheritance `C(P) ⊆ π(C(Q))`, and a
circuit direction `stdBasis ⟨2, _⟩ ∈ C(P)` that is not an edge direction of `P`. -/
theorem repaired_lemma11_prod_simplex_cube {m n : ℕ} (hn : 3 ≤ n) (hm : n + 1 ≤ m) :
    let k : ℕ := m - n
    let hnk : n + k = m := by omega
    let castEquiv : (Fin (n + k) → ℚ) ≃ₗ[ℚ] (Fin m → ℚ) :=
      LinearEquiv.funCongrLeft ℚ ℚ (finCongr hnk.symm)
    let Q : Set (Fin m → ℚ) := castEquiv '' prodPoly (polyP n) (hypercube k)
    let π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) := (splitLeftLM n k).comp castEquiv.symm.toLinearMap
    IsRationalPolyhedron (polyP n) ∧ IsBounded (polyP n) ∧ (polyP n).Nonempty ∧
      affDim (polyP n) = n ∧
    IsRationalPolyhedron Q ∧ IsBounded Q ∧ Q.Nonempty ∧ affDim Q = m ∧
      affDim (polyP n) < affDim Q ∧
    π '' Q = polyP n ∧
    (∀ g : Fin n → ℚ, IsPolyCircuit (polyP n) g → g ∈ π '' {h | IsPolyCircuit Q h}) ∧
    (∃ g : Fin n → ℚ, IsPolyCircuit (polyP n) g ∧ ¬ IsEdgeDir (polyP n) g) := by
  intro k hnk castEquiv Q π
  have hP_rat : IsRationalPolyhedron (polyP n) := (polyPSys n).isRationalPolyhedron
  have hP_bn := polyP_bounded_nonempty hn
  have hP_min := polyPSys_isMinimalDesc hn
  have hP_pt : IsPointed (polyPSys n) := polyPSys_isPointed hn
  have hC_bn := hypercube_bounded_nonempty k
  have hC_min := hypercubeSys_isMinimalDesc k
  have hC_pt : IsPointed (hypercubeSys k) := hypercubeSys_isPointed k
  have hProd_eq : (prodSys (polyPSys n) (hypercubeSys k)).poly =
      prodPoly (polyP n) (hypercube k) := by
    rw [prodSys_poly, hypercubeSys_poly]; rfl
  have hProd_rat : IsRationalPolyhedron (prodPoly (polyP n) (hypercube k)) := by
    rw [← hProd_eq]
    exact (prodSys (polyPSys n) (hypercubeSys k)).isRationalPolyhedron
  have hProd_ne : (prodPoly (polyP n) (hypercube k)).Nonempty :=
    ⟨joinVec hP_bn.2.some hC_bn.2.some,
      by simp [prodPoly, hP_bn.2.some_mem, hC_bn.2.some_mem]⟩
  have hProd_bdd : IsBounded (prodPoly (polyP n) (hypercube k)) := by
    obtain ⟨MP, hMP⟩ := hP_bn.1
    obtain ⟨MC, hMC⟩ := hC_bn.1
    refine ⟨max MP MC, fun z hz i => ?_⟩
    exact Fin.addCases (m := n) (n := k)
      (fun a => le_trans (hMP (splitLeft z) hz.1 a) (le_max_left MP MC))
      (fun b => le_trans (hMC (splitRight z) hz.2 b) (le_max_right MP MC)) i
  have hProd_affDir : affDir (prodPoly (polyP n) (hypercube k)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let x0 := hP_bn.2.some
    let y0 := hC_bn.2.some
    have hP_top : affDir (polyP n) = ⊤ := hP_min.2.1
    have hC_top : affDir (hypercube k) = ⊤ := hC_min.2.1
    have hleft_in : ∀ u : Fin n → ℚ, u ∈ affDir (polyP n) →
        joinVec u 0 ∈ affDir (prodPoly (polyP n) (hypercube k)) := by
      intro u hu
      refine Submodule.span_induction (p := fun u _ =>
          joinVec u (0 : Fin k → ℚ) ∈ affDir (prodPoly (polyP n) (hypercube k)))
        ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Submodule.subset_span ⟨joinVec a y0, ⟨by simpa using ha, by simpa using hC_bn.2.some_mem⟩,
          joinVec b y0, ⟨by simpa using hb, by simpa using hC_bn.2.some_mem⟩, by
            ext i; refine Fin.addCases (fun _ => by simp [joinVec]) (fun _ => by simp [joinVec]) i⟩
      · rw [show joinVec (0 : Fin n → ℚ) (0 : Fin k → ℚ) = 0 from by
            ext i; refine Fin.addCases (fun _ => by simp [joinVec])
              (fun _ => by simp [joinVec]) i]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        have hadd : joinVec (a + b) (0 : Fin k → ℚ) = joinVec a 0 + joinVec b 0 := by
          ext i; refine Fin.addCases (fun _ => by simp [joinVec]) (fun _ => by simp [joinVec]) i
        rw [hadd]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        have hsmul : joinVec (r • a) (0 : Fin k → ℚ) = r • joinVec a 0 := by
          ext i; refine Fin.addCases (fun _ => by simp [joinVec]) (fun _ => by simp [joinVec]) i
        rw [hsmul]; exact Submodule.smul_mem _ r ha
    have hright_in : ∀ w : Fin k → ℚ, w ∈ affDir (hypercube k) →
        joinVec (0 : Fin n → ℚ) w ∈ affDir (prodPoly (polyP n) (hypercube k)) := by
      intro w hw
      refine Submodule.span_induction (p := fun w _ =>
          joinVec (0 : Fin n → ℚ) w ∈ affDir (prodPoly (polyP n) (hypercube k)))
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Submodule.subset_span ⟨joinVec x0 a, ⟨by simpa using hP_bn.2.some_mem, by simpa using ha⟩,
          joinVec x0 b, ⟨by simpa using hP_bn.2.some_mem, by simpa using hb⟩, by
            ext i; refine Fin.addCases (fun _ => by simp [joinVec]) (fun _ => by simp [joinVec]) i⟩
      · rw [show joinVec (0 : Fin n → ℚ) (0 : Fin k → ℚ) = 0 from by
            ext i; refine Fin.addCases (fun _ => by simp [joinVec])
              (fun _ => by simp [joinVec]) i]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        have hadd : joinVec (0 : Fin n → ℚ) (a + b) = joinVec 0 a + joinVec 0 b := by
          ext i; refine Fin.addCases (fun _ => by simp [joinVec]) (fun _ => by simp [joinVec]) i
        rw [hadd]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        have hsmul : joinVec (0 : Fin n → ℚ) (r • a) = r • joinVec 0 a := by
          ext i; refine Fin.addCases (fun _ => by simp [joinVec]) (fun _ => by simp [joinVec]) i
        rw [hsmul]; exact Submodule.smul_mem _ r ha
    have hv_eq : v = joinVec (splitLeft v) 0 + joinVec 0 (splitRight v) := by
      ext i; refine Fin.addCases (fun _ => by simp [joinVec, splitLeft])
        (fun _ => by simp [joinVec, splitRight]) i
    rw [hv_eq]
    exact Submodule.add_mem _ (hleft_in _ (hP_top ▸ Submodule.mem_top))
      (hright_in _ (hC_top ▸ Submodule.mem_top))
  have hProd_dim : affDim (prodPoly (polyP n) (hypercube k)) = n + k := by
    rw [affDim, hProd_affDir, finrank_top, Module.finrank_fin_fun]
  have hQ_rat : IsRationalPolyhedron Q := IsRationalPolyhedron.image_linear hProd_rat castEquiv.toLinearMap
  have hQ_bdd : IsBounded Q := isBounded_image_linear hProd_bdd castEquiv.toLinearMap
  have hQ_ne : Q.Nonempty := hProd_ne.image _
  have hQ_eq_aff : (fun x => castEquiv.toLinearMap x + (0 : Fin m → ℚ)) ''
      prodPoly (polyP n) (hypercube k) = Q := by simp [Q]
  have hQ_dim : affDim Q = m := by
    rw [← hQ_eq_aff, affDim_image_affine_eq_of_inj _ castEquiv.toLinearMap 0
      (fun x _ hx => castEquiv.injective (by simpa using hx)), hProd_dim, hnk]
  have hπ_img : π '' Q = polyP n := by
    ext x
    simp only [Q, π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      change splitLeft z ∈ polyP n
      exact hz.1
    · intro hxP
      refine ⟨castEquiv (joinVec x hC_bn.2.some), ⟨joinVec x hC_bn.2.some,
        ⟨by simpa [splitLeft_joinVec] using hxP, by simpa [splitRight_joinVec] using hC_bn.2.some_mem⟩,
        rfl⟩, ?_⟩
      change splitLeft (castEquiv.symm (castEquiv (joinVec x hC_bn.2.some))) = x
      simp [splitLeft_joinVec]
  have hlem2 := lemma2_affIso_circuits hProd_rat hProd_ne hQ_rat hQ_ne castEquiv.toLinearMap 0
    hQ_eq_aff (fun x _ y _ h => castEquiv.injective (by simpa using h))
  refine ⟨hP_rat, hP_bn.1, hP_bn.2, hP_min.2.2, hQ_rat, hQ_bdd, hQ_ne, hQ_dim,
    by rw [hP_min.2.2, hQ_dim]; omega, hπ_img, fun g hgP => ?_,
    ⟨stdBasis ⟨2, by omega⟩, e2_isCircuit_polyP hn, e2_not_isEdgeDir_polyP hn⟩⟩
  have hjg : IsPolyCircuit (prodPoly (polyP n) (hypercube k)) (joinVec g 0) :=
    (prop1_polyCircuits_prod hP_min.1 hC_min.1 hP_pt hC_pt hP_bn.2 hC_bn.2 (joinVec g 0)).mpr
      (Or.inl ⟨by simpa [splitLeft_joinVec] using hgP, by simp [splitRight_joinVec]⟩)
  refine ⟨castEquiv (joinVec g 0), hlem2.2.2.1 _ hjg, ?_⟩
  change splitLeft (castEquiv.symm (castEquiv (joinVec g 0))) = g
  simp [splitLeft_joinVec]

end TheoremFiveAndRepairedLemmaEleven

end PNP.BB23CircuitInheritanceTheorems
