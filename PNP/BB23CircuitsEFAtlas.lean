/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RationalPolyhedronBitSizeCore
import PNP.BB23CircuitInheritanceTheorems
import PNP.BB23PointedAndFixedDirectionTheorems
import PNP.BB23CircuitsEFNegativeControls

/-!
# Polyhedral Circuits in Extended Formulations: Complete Purely Rational Atlas

This file serves as the single top-level entry point and Schrijver bit-size bridge for
Borgwardt & Brugger (*Circuits in Extended Formulations*, *Discrete Optim.* 54:100825,
2024), formalized purely over `ℚ` / `ℤ` / `ℕ` with zero `Mathlib` imports in this
atlas module:

- `BB23CircuitsEFPackage` and `bb23_circuits_ef_atlas`: bundle all positive and negative
  main theorems (Corollaries 1 and 4; Theorems 1, 2, 3, 4, 5, and 6; repaired Lemma 11)
  together with all five constructive negative controls from
  `PNP.BB23CircuitsEFNegativeControls`.
- `bb23_rational_vrep_of_facetSize`, `bb23_projection_vrep_bitSize_bridge`, and
  `bb23_vrep_to_hrep_facetSize_bridge`: link rational polyhedral extended formulations
  and their linear projections directly to the Schrijver facet-size / vertex-size bit
  bounds in `PNP.RationalPolyhedronBitSizeCore`.
-/

namespace PNP.BB23CircuitsEFAtlas

open scoped Pointwise
open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.BB23HomogenizationAndBalasCore
open PNP.BB23NonInheritanceConstructionsCore
open PNP.BB23ParametricAndDisjointConstructionsCore
open PNP.BB23CircuitInheritanceTheorems
open PNP.BB23PointedAndFixedDirectionTheorems
open PNP.BB23CircuitsEFNegativeControls

/-- Complete theorem bundle for polyhedral circuits in extended formulations,
packaging every main positive characterization, non-inheritance construction,
exponential gap, nondegenerate-vertex obstruction, repaired product example, and
explicit negative control. -/
structure BB23CircuitsEFPackage : Prop where
  -- Corollary 1 (Dimension ≤ 2 Inheritability): Every circuit of a `ℚ`-polyhedron
  -- of affine dimension at most `2` with a vertex is inherited from every minimal pointed
  -- extended formulation.
  cor1_dim2 :
    ∀ {m n p q : ℕ} {P : Set (Fin n → ℚ)} {Q : Set (Fin m → ℚ)} {SQ : LinSys p q m}
      (π : (Fin m → ℚ) →ₗ[ℚ] Fin n → ℚ),
      IsMinimalDesc Q SQ → IsPointed SQ → Q.Nonempty → π '' Q = P →
        IsRationalPolyhedron P → (∃ v, IsVertex P v) → affDim P ≤ 2 →
        ∀ {g : Fin n → ℚ}, IsPolyCircuit P g → g ∈ π '' {h | IsPolyCircuit Q h}
  -- Corollary 1 (Extension Dimension ≤ 3 Inheritability): Every circuit of a
  -- pointed image `P` with a vertex is inherited from every minimal pointed extended
  -- formulation `Q` with `affDim Q ≤ 3`.
  cor1_dim3 :
    ∀ {m n p q : ℕ} {P : Set (Fin n → ℚ)} {Q : Set (Fin m → ℚ)} {SQ : LinSys p q m}
      (π : (Fin m → ℚ) →ₗ[ℚ] Fin n → ℚ),
      IsMinimalDesc Q SQ → IsPointed SQ → Q.Nonempty → π '' Q = P →
        (∃ v, IsVertex P v) → affDim Q ≤ 3 →
        ∀ {g : Fin n → ℚ}, IsPolyCircuit P g → g ∈ π '' {h | IsPolyCircuit Q h}
  -- Corollary 4 (Hypercube Circuit Inheritance): A nonzero direction is simultaneously
  -- a circuit of a linear projection `π(hypercube m)` and an image of a hypercube circuit
  -- iff it is an edge direction of `π(hypercube m)`.
  cor4_hypercube :
    ∀ {m n : ℕ} (π : (Fin m → ℚ) →ₗ[ℚ] Fin n → ℚ) (g : Fin n → ℚ),
      IsPolyCircuit (π '' hypercube m) g ∧
          g ∈ π '' {h | IsPolyCircuit (hypercube m) h} ↔
        IsEdgeDir (π '' hypercube m) g
  -- Theorem 1 (Constructive Non-Inheritance for Bounded Polytopes and Pointed Cones):
  -- For all `3 ≤ n` and `n + 1 ≤ m`, `[0,1]^m`, `unitSimplex m`, and `orthantCone m` project
  -- to full-dimensional polytopes/cones (`piCube n m`, `polyP n`, `coneR n`) with a
  -- non-inherited circuit `e₂` and exact edge-direction characterization of inherited
  -- circuits.
  thm1_polytope_cone :
    ∀ {m n : ℕ} (hn : 3 ≤ n), n + 1 ≤ m →
      (IsRationalPolyhedron (piCube n m) ∧ IsBounded (piCube n m) ∧ (piCube n m).Nonempty ∧
          affDim (piCube n m) = n ∧ piNMLM n m '' hypercube m = piCube n m ∧
          IsPolyCircuit (piCube n m) (stdBasis ⟨2, by omega⟩) ∧
          stdBasis ⟨2, by omega⟩ ∉ piNMLM n m '' {h | IsPolyCircuit (hypercube m) h} ∧
          ∀ g : Fin n → ℚ, IsPolyCircuit (piCube n m) g ∧
              g ∈ piNMLM n m '' {h | IsPolyCircuit (hypercube m) h} ↔
            IsEdgeDir (piCube n m) g) ∧
      (IsRationalPolyhedron (polyP n) ∧ IsBounded (polyP n) ∧ (polyP n).Nonempty ∧
          affDim (polyP n) = n ∧ piNMLM n m '' unitSimplex m = polyP n ∧
          IsPolyCircuit (polyP n) (stdBasis ⟨2, by omega⟩) ∧
          stdBasis ⟨2, by omega⟩ ∉ piNMLM n m '' {h | IsPolyCircuit (unitSimplex m) h} ∧
          ∀ g : Fin n → ℚ, IsPolyCircuit (polyP n) g ∧
              g ∈ piNMLM n m '' {h | IsPolyCircuit (unitSimplex m) h} ↔
            IsEdgeDir (polyP n) g) ∧
      (IsRationalPolyhedron (coneR n) ∧ IsPointed (coneRSys n) ∧ (coneR n).Nonempty ∧
          affDim (coneR n) = n ∧ piNMLM n m '' orthantCone m = coneR n ∧
          IsPolyCircuit (coneR n) (stdBasis ⟨2, by omega⟩) ∧
          stdBasis ⟨2, by omega⟩ ∉ piNMLM n m '' {h | IsPolyCircuit (orthantCone m) h} ∧
          ∀ g : Fin n → ℚ, IsPolyCircuit (coneR n) g ∧
              g ∈ piNMLM n m '' {h | IsPolyCircuit (orthantCone m) h} ↔
            IsEdgeDir (coneR n) g)
  -- Theorem 2 (Exponential Circuit Inheritance Gap via Cropped Cross-Polytopes):
  -- For `3 ≤ n` (`d = n - 1`, `m = 4 * d * (d - 1)`), `unitSimplex m` projects onto an
  -- `n`-dimensional rational polytope `P` whose extension `Q` has at most
  -- `4 * (n - 1) * (n - 2)` projectively distinct circuits, while `P` possesses `2^d`
  -- projectively distinct circuits not inherited from `Q`.
  thm2_exp_gap :
    ∀ {n : ℕ}, 3 ≤ n →
      let d := n - 1
      let m := 4 * d * (d - 1)
      ∃ (P : Set (Fin n → ℚ)) (Q : Set (Fin m → ℚ)) (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)),
        IsRationalPolyhedron P ∧ IsRationalPolyhedron Q ∧ P.Nonempty ∧ Q.Nonempty ∧
          affDim P = n ∧ π '' Q = P ∧
          (∃ F_Q : Finset (Fin m → ℚ), F_Q.card ≤ 4 * (n - 1) * (n - 2) ∧
            (∀ h ∈ F_Q, IsPolyCircuit Q h) ∧
            ∀ h : Fin m → ℚ, IsPolyCircuit Q h → ∃ c : ℚ, c ≠ 0 ∧ ∃ f ∈ F_Q, h = c • f) ∧
          (∃ reps : (Fin d → Bool) → (Fin n → ℚ),
            (∀ b : Fin d → Bool, IsPolyCircuit P (reps b) ∧
              reps b ∉ π '' {h | IsPolyCircuit Q h}) ∧
            ∀ b1 b2 : Fin d → Bool, ∀ c : ℚ, c • reps b1 = reps b2 → b1 = b2)
  -- Theorem 3 (Linear-Map Injectivity Characterization): For any linear map `π` with
  -- `3 ≤ finrank (range π)`, all pointed extensions under `π` inherit all circuits iff `π`
  -- is injective; otherwise a full-dimensional bounded polytope `Q` fails inheritance.
  thm3_linear_map :
    ∀ {m n : ℕ} (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)),
      3 ≤ Module.finrank ℚ π.range →
        ((∀ (p q : ℕ) (SQ : LinSys p q m), IsPointed SQ → SQ.poly.Nonempty →
            ∀ g : Fin n → ℚ, IsPolyCircuit (π '' SQ.poly) g →
              g ∈ π '' {h | IsPolyCircuit SQ.poly h}) ↔ Function.Injective π) ∧
        (¬ Function.Injective π →
          ∃ Q : Set (Fin m → ℚ),
            IsRationalPolyhedron Q ∧ IsBounded Q ∧ Q.Nonempty ∧ affDim Q = m ∧
              (∃ g : Fin n → ℚ, IsPolyCircuit (π '' Q) g ∧
                g ∉ π '' {h | IsPolyCircuit Q h}) ∧
              ∀ g : Fin n → ℚ, IsPolyCircuit (π '' Q) g ∧
                  g ∈ π '' {h | IsPolyCircuit Q h} ↔ IsEdgeDir (π '' Q) g)
  -- Theorem 4 (Pointed Polyhedron Full-Inheritance Characterization): For a nonempty
  -- pointed polyhedron `P` with minimal description `SP`, every circuit of `P` is inherited
  -- in all pointed extended formulations iff every circuit of `P` is an edge direction.
  thm4_pointed_all_circuits :
    ∀ {p q n : ℕ} {P : Set (Fin n → ℚ)} (SP : LinSys p q n),
      IsMinimalDesc P SP → IsPointed SP → P.Nonempty →
        ((∀ g : Fin n → ℚ, IsPolyCircuit P g → IsEdgeDir P g) ↔
          ∀ (m p2 q2 : ℕ) (SQ : LinSys p2 q2 m), IsPointed SQ → SQ.poly.Nonempty →
            ∀ π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ), π '' SQ.poly = P →
              ∀ g : Fin n → ℚ, IsPolyCircuit P g → g ∈ π '' {h | IsPolyCircuit SQ.poly h})
  -- Theorem 5 (Nondegenerate-Vertex Obstruction): Every rational polyhedron `Q` of
  -- dimension at least `4` with a nondegenerate vertex projects onto a full-dimensional image
  -- of dimension `affDim Q - 1` failing circuit inheritance.
  thm5_nondeg_vertex :
    ∀ {m : ℕ} {Q : Set (Fin m → ℚ)},
      IsRationalPolyhedron Q → 4 ≤ affDim Q → ∀ {v : Fin m → ℚ}, IsNondegenerateVertex Q v →
        ∃ π : (Fin m → ℚ) →ₗ[ℚ] (Fin (affDim Q - 1) → ℚ),
          affDim (π '' Q) = affDim Q - 1 ∧
            ∃ g : Fin (affDim Q - 1) → ℚ,
              IsPolyCircuit (π '' Q) g ∧ g ∉ π '' {h | IsPolyCircuit Q h}
  -- Theorem 6 (Pointed Fixed-Direction Characterization): For a nonempty pointed
  -- polyhedron `P` and nonzero `g`, `g` is inherited in every pointed extended formulation of
  -- `P` iff `g` is an edge direction of `P`.
  thm6_fixed_dir :
    ∀ {p q n : ℕ} {P : Set (Fin n → ℚ)} (SP : LinSys p q n),
      IsMinimalDesc P SP → IsPointed SP → P.Nonempty →
        ∀ {g : Fin n → ℚ}, g ≠ 0 →
          (IsEdgeDir P g ↔
            ∀ (m p2 q2 : ℕ) (SQ : LinSys p2 q2 m), IsPointed SQ → SQ.poly.Nonempty →
              ∀ π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ), π '' SQ.poly = P →
                g ∈ π '' {h | IsPolyCircuit SQ.poly h})
  -- Repaired Lemma 11 (`polyP n × [0,1]^(m - n) → polyP n`): Full-dimensional higher
  -- product polytopes (`affDim Q = m > n = affDim P`) admitting complete circuit inheritance
  -- even when `P` has a non-edge circuit.
  lemma11_repaired :
    ∀ {m n : ℕ}, 3 ≤ n → ∀ (hm : n + 1 ≤ m),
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
      (∃ g : Fin n → ℚ, IsPolyCircuit (polyP n) g ∧ ¬ IsEdgeDir (polyP n) g)
  -- Negative Control 1: Literal `Π'_{4,7}(Δ₇)` seven-facet description, refutation of
  -- the incomplete eight-inequality candidate at `(1/2, 1/2, 1, 1)`, and non-inheritance of
  -- `![0, 0, 1, 1]`.
  neg1_literal_4_7 :
    affDim (piPrime47LM '' unitSimplex 7) = 4 ∧
    (let yBad : Fin 4 → ℚ := ![1 / 2, 1 / 2, 1, 1];
      (∀ i, 0 ≤ yBad i) ∧ yBad 2 ≤ 1 ∧ yBad 3 ≤ 1 ∧
        0 ≤ yBad 0 + yBad 1 - yBad 2 ∧ yBad 0 + yBad 1 - yBad 2 ≤ 1 ∧
        yBad ∉ piPrime47LM '' unitSimplex 7) ∧
    (let gBad : Fin 4 → ℚ := ![0, 0, 1, 1];
      IsPolyCircuit (piPrime47LM '' unitSimplex 7) gBad ∧
        gBad ∉ piPrime47LM '' {h | IsPolyCircuit (unitSimplex 7) h})
  -- Negative Control 2: Non-pointed half-plane `0 ≤ x₀` with circuit `![0, 1]` that
  -- is not an edge direction.
  neg2_nonpointed_line :
    ¬ IsPointed halfPlaneSys ∧ IsPolyCircuit halfPlaneSys.poly ![0, 1] ∧
      ¬ IsEdgeDir halfPlaneSys.poly ![0, 1]
  -- Negative Control 3: Redundant `x₀ + x₁ ≤ 2` on `[0, 1]²` preserves the
  -- polytope while creating the spurious circuit `![1, -1]`.
  neg3_redundant_spurious :
    redundantSquareSys.poly = hypercube 2 ∧ IsCircuit redundantSquareSys ![1, -1] ∧
      ¬ IsPolyCircuit (hypercube 2) ![1, -1]
  -- Negative Control 4: Unbounded disjunctive failure `(1, 0) ∈ proj(balasPoly) \
  -- conv(P₀ ∪ P₁)` and unbounded vertex-hull edge separation on `unboundedWedge`.
  neg4_unbounded_balas :
    (let S : Fin 2 → LinSys 0 4 2 := ![balasOriginSys, balasRaySys];
      ![1, 0] ∈ balasX '' balasPoly S ∧
        ![1, 0] ∉ convexHull ℚ ((S 0).poly ∪ (S 1).poly)) ∧
    (IsEdgeDir unboundedWedgeVConv ![1, -1] ∧ ¬ IsEdgeDir unboundedWedge ![1, -1])
  -- Negative Control 5: Degenerate `α = 0` projection collapse below dimension `3`
  -- and sharp `d = 2` vs. `d = 3` inheritance threshold.
  neg5_alpha_zero_dim :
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
        IsPolyCircuit (coneR 3) (stdBasis ⟨2, by omega⟩))

/-- Canonical verified instance of `BB23CircuitsEFPackage`, uniting all positive results,
constructive counterexamples, and negative controls over `ℚ` / `ℤ` / `ℕ`. -/
theorem bb23_circuits_ef_atlas : BB23CircuitsEFPackage where
  cor1_dim2 := fun π hmin hpt hne himg hrat hv hdim _ hg =>
    cor1_affDim_le_two π hmin hpt hne himg hrat hv hdim hg
  cor1_dim3 := fun π hmin hpt hne himg hv hdim _ hg =>
    cor1_affDim_le_three π hmin hpt hne himg hv hdim hg
  cor4_hypercube := fun π g => cor4_hypercube_circuits_inter π g
  thm1_polytope_cone := fun hn hm => thm1_noninheritance_polytope_and_cone hn hm
  thm2_exp_gap := fun hn => thm2_exponential_circuit_gap hn
  thm3_linear_map := fun π hrank => thm3_linear_map_characterization π hrank
  thm4_pointed_all_circuits := fun SP hmin hpt hne =>
    thm4_pointed_all_circuits_inherited_iff SP hmin hpt hne
  thm5_nondeg_vertex := fun hrat hd _ hv => thm5_nondegenerate_vertex_extension hrat hd hv
  thm6_fixed_dir := fun SP hmin hpt hne _ hg0 =>
    thm6_single_direction_inherited_iff SP hmin hpt hne hg0
  lemma11_repaired := fun hn hm => repaired_lemma11_prod_simplex_cube hn hm
  neg1_literal_4_7 := neg_ctrl_literal_lemma11_4_7
  neg2_nonpointed_line := neg_ctrl_nonpointed_line
  neg3_redundant_spurious := neg_ctrl_redundant_ineq_spurious_circuit
  neg4_unbounded_balas := neg_ctrl_unbounded_balas_repair
  neg5_alpha_zero_dim := neg_ctrl_alpha_zero_collapse_and_dim_threshold

/-- **Schrijver V-representation bridge from `facetSize`:** Any rational polyhedron
`P ⊆ ℚ^n` admits a Minkowski-Weyl representation with vertex and integral extreme-ray
bit-sizes bounded by `4 * n ^ 2 * facetSize P`. -/
theorem bb23_rational_vrep_of_facetSize {n : ℕ} {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) :
    ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℤ),
      P = convexHull ℚ (Set.range x) +
          (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin n → ℚ)) ∧
        (∀ i : Fin k, vecBitSize (x i) ≤ 4 * n ^ 2 * facetSize P) ∧
        (∀ j : Fin l, vecBitSize (intVecToRat (y j)) ≤ 4 * n ^ 2 * facetSize P) ∧
        (∀ j : Fin l, ∀ z ∈ P, z + intVecToRat (y j) ∈ P) :=
  schrijver_rational_vrep_bitSize_bound (isLeast_facetSize hP).1

/-- **Extended-formulation Schrijver bit-size bridge under linear projection:** If
`Q ⊆ ℚ^m` is a rational polyhedron and `P = π '' Q ⊆ ℚ^n` for a linear map `π`, then
both `Q` and `P` are rational polyhedra with finite Minkowski-Weyl bit-size bounds
`4 * m ^ 2 * facetSize Q` and `4 * n ^ 2 * facetSize P` respectively. -/
theorem bb23_projection_vrep_bitSize_bridge {m n : ℕ} {Q : Set (Fin m → ℚ)}
    (hQ : IsRationalPolyhedron Q) (π : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ)) :
    IsRationalPolyhedron (π '' Q) ∧
      (∃ (kQ lQ : ℕ) (xQ : Fin kQ → Fin m → ℚ) (yQ : Fin lQ → Fin m → ℤ),
        Q = convexHull ℚ (Set.range xQ) +
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (yQ j)) : Set (Fin m → ℚ)) ∧
          (∀ i : Fin kQ, vecBitSize (xQ i) ≤ 4 * m ^ 2 * facetSize Q) ∧
          (∀ j : Fin lQ, vecBitSize (intVecToRat (yQ j)) ≤ 4 * m ^ 2 * facetSize Q)) ∧
      (∃ (kP lP : ℕ) (xP : Fin kP → Fin n → ℚ) (yP : Fin lP → Fin n → ℤ),
        π '' Q = convexHull ℚ (Set.range xP) +
            (PointedCone.hull ℚ (Set.range fun j => intVecToRat (yP j)) : Set (Fin n → ℚ)) ∧
          (∀ i : Fin kP, vecBitSize (xP i) ≤ 4 * n ^ 2 * facetSize (π '' Q)) ∧
          (∀ j : Fin lP, vecBitSize (intVecToRat (yP j)) ≤ 4 * n ^ 2 * facetSize (π '' Q))) := by
  have hP : IsRationalPolyhedron (π '' Q) := IsRationalPolyhedron.image_linear hQ π
  obtain ⟨kQ, lQ, xQ, yQ, hQ_eq, hQ_x, hQ_y, _⟩ := bb23_rational_vrep_of_facetSize hQ
  obtain ⟨kP, lP, xP, yP, hP_eq, hP_x, hP_y, _⟩ := bb23_rational_vrep_of_facetSize hP
  exact ⟨hP, ⟨kQ, lQ, xQ, yQ, hQ_eq, hQ_x, hQ_y⟩, ⟨kP, lP, xP, yP, hP_eq, hP_x, hP_y⟩⟩

/-- **Schrijver H-representation facet-size bridge from bounded V-representations:** Any
Minkowski sum of `k` vertices and `l` rays of bit-size at most `ψ` (`n ≤ ψ`) defines a
rational polyhedron with `facetSize` bounded by `4 * n ^ 2 * ψ` (when `0 < k`) or
`2 * n + 3` (when `k = 0`). -/
theorem bb23_vrep_to_hrep_facetSize_bridge {n k l : ℕ}
    (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ) (ψ : ℕ)
    (hψ : n ≤ ψ) (hx : ∀ i : Fin k, vecBitSize (x i) ≤ ψ)
    (hy : ∀ j : Fin l, vecBitSize (y j) ≤ ψ) :
    let P := convexHull ℚ (Set.range x) +
      (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ))
    IsRationalPolyhedron P ∧ (0 < k → facetSize P ≤ 4 * n ^ 2 * ψ) ∧
      (k = 0 → facetSize P ≤ 2 * n + 3) :=
  schrijver_vrep_to_hrep_bitSize_bound x y ψ hψ hx hy

end PNP.BB23CircuitsEFAtlas
