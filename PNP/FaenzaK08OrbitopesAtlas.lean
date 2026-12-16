/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RationalPolyhedronBitSizeCore
import PNP.FaenzaK08OrbitopeDigraphCore
import PNP.FaenzaK08ExtendedFormulationCore
import PNP.FaenzaK08SCIProjectionTheorem

/-!
# Extended Formulations and Shifted-Column Projection for Packing and Partitioning Orbitopes — Atlas

This top-level atlas packages the complete rational (`ℚ`/`ℤ`/`ℕ`) formalization of Yuri Faenza
and Volker Kaibel, *Extended Formulations for Packing and Partitioning Orbitopes*
(*Mathematics of Operations Research* **34**(3):686–697, 2009; `doi:10.1287/moor.1090.0392`,
`arXiv:0806.0233v1`), anchored directly on `PNP.RationalPolyhedronBitSizeCore`
(`IsRationalPolyhedron`, `IsIntegerPolyhedron`, `farkas_homogeneous_iff`) with zero real-analytic
dependencies, zero total-unimodularity black boxes, and zero direct `Mathlib` imports.

## Contents Packaged in `FaenzaK08OrbitopePackage`

1. **Orbitope Digraph `D_{p,q}` & Cut Identities (Section 2, `FaenzaK08OrbitopeDigraphCore`):**
   - Exact cardinality `|I_{p,q}| = pq - q(q - 1)/2`, acyclic layered `O(pq)`-size digraph `D_{p,q}`,
     constructive longest `s-t`-path DP (`dpBestPath_is_optimal`), partitioning face identity
     `O^{=}_{p,q} = {x ∈ O^{\le}_{p,q} : ∀ i ∈ [p], x(row_i) = 1}`, repaired `Remark 1`,
     `Lemma 2(1)`, repaired `Lemma 2(2)` (`1 + y(in^↘(S(Γ))) - y(out^↓(T(Γ))) = y(bar_{i,j})`),
     `Remark 3`, and `Lemma 5`.
2. **Compact Extended Formulations & `O(pq)` Optimization (Section 3,
   `FaenzaK08ExtendedFormulationCore`):**
   - Constructive integrality of `F_{p,q}` and `P_{p,q}` (`Theorem 4` via repaired prefix-maximum
     `β_{q(i)} = max{0, c_{i,1}, ..., c_{i,q(i)}} ≥ 0` and `farkas_homogeneous_iff`), orthogonal
     projection `proj_x(P_{p,q}) = O^{\le}_{p,q}` (`Theorem 6` via repaired active-column trajectory
     `r(i)`), `O(pq)`-size exact DP linear optimization (`Corollary 7`), partitioning extended
     formulation `P^{=}_{p,q}` (`Corollary 8`, `IsIntegerPolyhedron`) and `O(pq)`-size exact DP
     optimization (`Corollary 9`), and the compact formulation `P^{comp}_{p,q}` with repaired
     partitioning face `∀ i ∈ [p], z_{i,1} = 1` (`Theorem 10`) and sharp variable/constraint/nonzero
     bounds (`≤ 2pq` vars, `≤ 4pq` constraints excl. `(19)`, `< 4pq` non-nonnegativity constraints,
     `< 10pq` nonzeros).
3. **Shifted-Column Inequality Projection (Section 4, `FaenzaK08SCIProjectionTheorem`):**
   - Explicit `0`-black-box proof of `O^{\le}_{p,q} ⊆ Q_{p,q}` (`packingOrbitope_subset_Q`),
     constructive greedy flow `(20)` and repaired backwards residual path lift (`Theorem 12`),
     complete linear descriptions `O^{\le}_{p,q} = Q_{p,q}` and `O^{=}_{p,q} = Q^{=}_{p,q}`
     (`Theorem 11`), and `IsIntegerPolyhedron` for `Q_{p,q}` and `Q^{=}_{p,q}`.
4. **Published Errata Refutations & Sharpness Witnesses (`[FaenzaK08-E1..E7]`, `[FaenzaK08-P2-1]`):**
   - Machine-checked counterexamples refuting the literal misstatements in `Remark 1`, `Lemma 2(2)`,
     `Theorem 4` (all-negative objective), `Theorem 6` (multi-one column path), `Theorem 10`
     (`w_{1,1} = 1` false face and `q = 1` count equality), and `Theorem 12` (unguarded diagonal
     stopping).
-/

set_option autoImplicit false

open scoped BigOperators
open PNP.RationalPolyhedronBitSizeCore
open PNP.FaenzaK08OrbitopeDigraphCore
open PNP.FaenzaK08ExtendedFormulationCore
open PNP.FaenzaK08SCIProjectionTheorem

namespace PNP.FaenzaK08OrbitopesAtlas

/-- **Master formalization package for Faenza–Kaibel (2009):** bundles every lemma, theorem,
corollary, `IsIntegerPolyhedron` bridge to `PNP.RationalPolyhedronBitSizeCore`, and concrete
erratum/sharpness refutation across Sections 1–4 purely over `ℚ`/`ℤ`/`ℕ`. -/
structure FaenzaK08OrbitopePackage : Prop where
  -- Exact cardinality `|I_{p,q}| = pq - q(q - 1)/2` for `q ≤ p`.
  idx_cardinality :
    ∀ {p q : ℕ}, q ≤ p → Fintype.card (Idx p q) = idxCard p q
  -- Partitioning orbitope is the all-row-sum-1 face of the packing orbitope (Section 1).
  partitioning_face_identity :
    ∀ (p q : ℕ),
      PartitioningOrbitope p q =
        {x ∈ PackingOrbitope p q | ∀ i, 1 ≤ i → i ≤ p → ∑ e ∈ rowSet p q i, x e = 1}
  -- Constructive longest `s-t`-path DP optimality over `F_{p,q}` (Section 3.1).
  dp_longest_path_optimal :
    ∀ {p q : ℕ} (hpq : q ≤ p) (w : Arc p q → ℚ) {y : Arc p q → ℚ},
      IsUnitFlow hpq y →
      ∑ a : Arc p q, w a * y a ≤ ∑ a : Arc p q, w a * pathFlow (dpBestPath w) a
  -- Repaired `Remark 1` diagonal-entry and leaving-vertical arc identities (`[FaenzaK08-E6]`).
  remark1_repaired :
    ∀ {p q : ℕ} (hpq : q ≤ p) (Γ : GridPath p q),
      (inDiagArcs hpq (Γ.vertSet.image Vertex.grid) = Γ.sIdxSet.image Arc.diag ∧
        inDiagArcs hpq (Γ.sSet.image Vertex.grid) = Γ.sIdxSet.image Arc.diag) ∧
      ((Finset.univ.filter fun a : Arc p q => Γ.isLeavingVertArc a = true) =
          Γ.tVertSet.image Arc.vert ∧
        outVertArcs hpq (Γ.tSet.image Vertex.grid) = Γ.tVertSet.image Arc.vert)
  -- `Lemma 2(1)`: exact flow balance across `W(Γ)` for `(k, k)-(i, j)`-paths (`k ≥ 1`).
  lemma2_part1_exact :
    ∀ {p q : ℕ} {hpq : q ≤ p} (Γ : GridPath p q),
      Γ.startNode.row = Γ.startNode.col → 1 ≤ Γ.startNode.col → 1 ≤ Γ.endNode.col →
      ∀ {y : Arc p q → ℚ}, IsUnitFlow hpq y →
        (∑ e ∈ Γ.sIdxSet, y (Arc.diag e)) - (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) =
          flowOnSubset y (barSet p q Γ.endNode.row Γ.endNode.col)
  -- Repaired `Lemma 2(2)` (`[FaenzaK08-E7]`): exact balance
  -- `1 + y(in^↘(S(Γ))) - y(out^↓(T(Γ))) = y(bar_{i,j})` for `(k, 0)-(i, j)`-paths.
  lemma2_part2_exact :
    ∀ {p q : ℕ} {hpq : q ≤ p} (Γ : GridPath p q),
      Γ.startNode.col = 0 → 1 ≤ Γ.endNode.col →
      ∀ {y : Arc p q → ℚ}, IsUnitFlow hpq y →
        1 + (∑ e ∈ Γ.sIdxSet, y (Arc.diag e)) - (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) =
          flowOnSubset y (barSet p q Γ.endNode.row Γ.endNode.col)
  -- `Remark 3`: `y(in^↘(col_{i,j})) = y(bar_{i,j})` for every `y ∈ F_{p,q}` and `(i, j) ∈ I_{p,q}`.
  remark3_exact :
    ∀ {p q : ℕ} {hpq : q ≤ p} {y : Arc p q → ℚ},
      IsUnitFlow hpq y → ∀ e : Idx p q,
        (∑ e' ∈ colSet p q e.row e.col, y (Arc.diag e')) =
          flowOnSubset y (barSet p q e.row e.col)
  -- `Lemma 5`: inductive suffix-sum upper bound over `ℚ`.
  lemma5_exact :
    ∀ {n : ℕ} (x y α β : Fin n → ℚ),
      (∀ j, 0 ≤ x j) →
      (∀ j, ∑ ℓ ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), x ℓ ≤
            ∑ ℓ ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), y ℓ) →
      (∀ j, 0 ≤ β j) →
      (∀ j₁ j₂, j₁ ≤ j₂ → β j₁ ≤ β j₂) →
      (∀ j, α j ≤ β j) →
      ∑ j : Fin n, α j * x j ≤ ∑ j : Fin n, β j * y j
  -- Unit `s-t`-flow polytope `F_{p,q}` is an integer polyhedron (zero TU black box).
  unit_flow_integral :
    ∀ {p q : ℕ} (hpq : q ≤ p),
      IsIntegerPolyhedron (packArc p q '' UnitFlowPolytope hpq)
  -- `Theorem 4` (`[FaenzaK08-E1]`): `P_{p,q}` is an integer polyhedron (`IsIntegerPolyhedron`).
  theorem4_integral :
    ∀ {p q : ℕ} (hpq : q ≤ p),
      IsIntegerPolyhedron (packPair p q '' PolytopeP hpq)
  -- `Theorem 6` (`[FaenzaK08-E2]`): `P_{p,q}` projects orthogonally onto `O^{\le}_{p,q}`.
  theorem6_projection :
    ∀ {p q : ℕ} (hpq : q ≤ p),
      Prod.fst '' PolytopeP hpq = PackingOrbitope p q
  -- `Corollary 7`: exact `O(pq)`-size DAG DP linear optimization over `O^{\le}_{p,q}`.
  corollary7_packing_opt :
    ∀ {p q : ℕ} (_ : q ≤ p) (d : Idx p q → ℚ),
      IsPackingMatrix p q (solvePackingLP d) ∧
      solvePackingLP d ∈ PackingOrbitope p q ∧
      (∀ x ∈ PackingOrbitope p q,
        ∑ e : Idx p q, d e * x e ≤ ∑ e : Idx p q, d e * solvePackingLP d e) ∧
      Fintype.card (Vertex p q) ≤ (p + 1) * (q + 1) + 2 ∧
      Fintype.card (Arc p q) ≤ 2 * p * q + p + q + 2
  -- `Corollary 8`: `P^{=}_{p,q}` is an integral extended formulation of `O^{=}_{p,q}`.
  corollary8_partitioning_ef :
    ∀ {p q : ℕ} (hpq : q ≤ p),
      Prod.fst '' PolytopePEq hpq = PartitioningOrbitope p q ∧
      IsIntegerPolyhedron (packPair p q '' PolytopePEq hpq)
  -- `Corollary 9`: exact `O(pq)`-size DAG DP linear optimization over `O^{=}_{p,q}`.
  corollary9_partitioning_opt :
    ∀ {p q : ℕ} (_ : q ≤ p) (_ : 1 ≤ q) (d : Idx p q → ℚ),
      IsPartitioningMatrix p q (solvePartitioningLP d) ∧
      solvePartitioningLP d ∈ PartitioningOrbitope p q ∧
      (∀ x ∈ PartitioningOrbitope p q,
        ∑ e : Idx p q, d e * x e ≤ ∑ e : Idx p q, d e * solvePartitioningLP d e)
  -- `Theorem 10` (`[FaenzaK08-E3]`, `[FaenzaK08-P2-1]`): compact extended formulations
  -- `P^{comp}_{p,q}` and repaired `P^{comp,=}_{p,q}` with exact variable/constraint/nonzero bounds.
  theorem10_compact :
    ∀ {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q),
      compactProjX '' PolytopePComp hpq hq = PackingOrbitope p q ∧
      compactProjX '' PolytopePCompEq hpq hq = PartitioningOrbitope p q ∧
      IsIntegerPolyhedron (packCompact p q '' PolytopePComp hpq hq) ∧
      IsIntegerPolyhedron (packCompact p q '' PolytopePCompEq hpq hq) ∧
      Fintype.card (Idx p q) + Fintype.card (Idx p q) = compactVarCount p q ∧
      compactVarCount p q ≤ 2 * p * q ∧
      (2 ≤ q → compactVarCount p q < 2 * p * q) ∧
      compactConstraintCountExcl19 p q ≤ 4 * p * q ∧
      (2 ≤ q → compactConstraintCountExcl19 p q < 4 * p * q) ∧
      compactConstraintCountNonNonneg p q < 4 * p * q ∧
      compactNonzeroCountAll p q < 10 * p * q ∧
      compactNonzeroCountExcl19 p q < 10 * p * q
  -- Explicit `0`-black-box inclusion `O^{\le}_{p,q} ⊆ Q_{p,q}` (`[FaenzaK08-E5]`).
  orbitope_subset_sci :
    ∀ {p q : ℕ}, q ≤ p → PackingOrbitope p q ⊆ PolytopeQ p q
  -- `Theorem 12` (`[FaenzaK08-E4]`, `[FaenzaK08-E7]`): every `x ∈ Q_{p,q}` lifts via
  -- `greedyFlow x` into `P_{p,q}`.
  theorem12_lift :
    ∀ {p q : ℕ} (hpq : q ≤ p) {x : Idx p q → ℚ},
      InQ p q x → InP hpq x (greedyFlow x)
  -- `Theorem 11`: complete linear SCI descriptions `O^{\le}_{p,q} = Q_{p,q}` and
  -- `O^{=}_{p,q} = Q^{=}_{p,q}`, both integer polyhedra (`IsIntegerPolyhedron`).
  theorem11_sci_descriptions :
    ∀ {p q : ℕ} (_ : q ≤ p),
      PackingOrbitope p q = PolytopeQ p q ∧
      PartitioningOrbitope p q = PolytopeQEq p q ∧
      IsIntegerPolyhedron (packIdx p q '' PolytopeQ p q) ∧
      IsIntegerPolyhedron (packIdx p q '' PolytopeQEq p q)
  -- Refutation `[FaenzaK08-E1]`: all-negative objective on `p = 2, q = 2` refutes paper's literal
  -- `β_{q(i)}` definition while repaired `rowPrefixMax` yields `0`.
  refutation_e1 :
    let cx : Idx 2 2 → ℚ := fun _ => -1
    (∀ e : Idx 2 2, cx e < 0) ∧
    (∃ e : Idx 2 2, e.row = 2 ∧ cx e = -1) ∧
    rowPrefixMax cx 2 2 = 0
  -- Refutation `[FaenzaK08-E2]`: all-ones `2 × 1` packing matrix refutes literal diagonal-per-1
  -- path claim while `packingVertexPath` lifts cleanly into `P_{2,1}`.
  refutation_e2 :
    let x : Idx 2 1 → ℚ := fun _ => 1
    IsPackingMatrix 2 1 x ∧
    (¬ ∃ P : STPath 2 1, ∀ e : Idx 2 1, x e = 1 → pathFlow P (Arc.diag e) = 1) ∧
    InP (p := 2) (q := 1) (by omega) x (pathFlow (packingVertexPath x))
  -- Refutation `[FaenzaK08-E3]`: `(z, w) ∈ P^{comp}_{2,1}` with `w_{1,1} = 1` whose projection
  -- does not lie in `O^{=}_{2,1}`.
  refutation_e3 :
    let z : Idx 2 1 → ℚ := fun e => if e.row = 1 then 1 else 0
    let w : Idx 2 1 → ℚ := fun _ => 1
    let e11 : Idx 2 1 := ⟨1, 1, le_rfl, by omega, le_rfl, le_rfl, le_rfl⟩
    InPComp (p := 2) (q := 1) (by omega) (by omega) z w ∧
    w e11 = 1 ∧
    compactProjX (z, w) ∉ PartitioningOrbitope 2 1
  -- Refutation `[FaenzaK08-E4]`: unguarded diagonal stop at `(2, 2)` falsifies Eq. `(24)` while
  -- repaired `residualBackPath` steps to saturated `(1, 1)` and restores Eq. `(24)`.
  refutation_e4 :
    let x : Idx 2 2 → ℚ := fun e => if e.row = 2 ∧ e.col = 2 then 1 else 0
    let y : Arc 2 2 → ℚ := greedyFlow x
    let e22 : Idx 2 2 := ⟨2, 2, by omega, le_rfl, by omega, le_rfl, le_rfl⟩
    let Γnaive : GridPath 2 2 := colPath e22
    (∀ e, 0 ≤ x e) ∧
    IsUnitFlow (p := 2) (q := 2) le_rfl y ∧
    (∑ u ∈ Γnaive.sIdxSet, y (Arc.diag u)) ≠ (∑ u ∈ Γnaive.sIdxSet, x u) ∧
    (residualBackPath x y e22).startNode.row = 1 ∧
    (residualBackPath x y e22).startNode.col = 1 ∧
    (∑ u ∈ (residualBackPath x y e22).sIdxSet, y (Arc.diag u)) =
      (∑ u ∈ (residualBackPath x y e22).sIdxSet, x u)
  -- Refutation `[FaenzaK08-E6]`: vertical 1-arc path `[(1, 1), (2, 1)]` falsifies Remark 1's
  -- literal `out^↓(V(Γ) \ {(i, j)}) = out^↓(T(Γ))`.
  refutation_e6 :
    let e21 : Idx 2 1 := ⟨2, 1, by omega, le_rfl, le_rfl, by omega, le_rfl⟩
    let Γ : GridPath 2 1 := colPath e21
    let v11 : VertIdx 2 1 := ⟨1, 1, by omega, le_rfl, le_rfl⟩
    Γ.tVertSet = ∅ ∧
    Arc.vert v11 ∈ outVertArcs (p := 2) (q := 1) (by omega)
      ((Γ.vertSet.erase Γ.endNode).image Vertex.grid) ∧
    outVertArcs (p := 2) (q := 1) (by omega)
      ((Γ.vertSet.erase Γ.endNode).image Vertex.grid) ≠
      Γ.tVertSet.image Arc.vert
  -- Refutation `[FaenzaK08-E7]`: explicit `(0, 0) → (1, 1) → (2, 1)` witness falsifying published
  -- Lemma 2(2) (`0 ≠ 1`) while satisfying repaired `lemma2_part2_repaired` (`1 + 1 - 1 = 1`).
  refutation_e7 :
    ∃ (Γ : GridPath 2 2) (y : Arc 2 2 → ℚ),
      Γ.startNode.col = 0 ∧
      1 ≤ Γ.endNode.col ∧
      IsUnitFlow (p := 2) (q := 2) le_rfl y ∧
      1 - (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) ≠
        flowOnSubset y (barSet 2 2 Γ.endNode.row Γ.endNode.col) ∧
      1 + (∑ e ∈ Γ.sIdxSet, y (Arc.diag e)) - (∑ v ∈ Γ.tVertSet, y (Arc.vert v)) =
        flowOnSubset y (barSet 2 2 Γ.endNode.row Γ.endNode.col)
  -- Sharpness `[FaenzaK08-P2-1]`: exact equality at `q = 1` for `2pq` variables and `4pq`
  -- constraints excluding `(19)`, while non-nonnegativity constraints `< 4pq` and nonzeros `< 10pq`
  -- hold strictly (`7 < 10` at `p = q = 1`).
  sharpness_p2_1 :
    ∀ p : ℕ, 1 ≤ p →
      compactVarCount p 1 = 2 * p * 1 ∧
      compactConstraintCountExcl19 p 1 = 4 * p * 1 ∧
      compactConstraintCountNonNonneg p 1 < 4 * p * 1 ∧
      compactNonzeroCountAll p 1 < 10 * p * 1 ∧
      compactNonzeroCountAll 1 1 = 7

/-- **Top-level master theorem for Faenza–Kaibel (2009):** constructs the complete
`FaenzaK08OrbitopePackage` with zero axioms beyond `{propext, Classical.choice, Quot.sound}`. -/
theorem faenzaK08_orbitopes_atlas : FaenzaK08OrbitopePackage where
  idx_cardinality := fun hpq => card_idx_eq hpq
  partitioning_face_identity := fun p q => partitioningOrbitope_eq_face p q
  dp_longest_path_optimal := fun hpq w _ hy => dpBestPath_is_optimal hpq w hy
  remark1_repaired := fun hpq Γ => ⟨remark1_inDiag hpq Γ, remark1_outVert_repaired hpq Γ⟩
  lemma2_part1_exact := fun Γ hd hp hj _ hy => lemma2_part1 Γ hd hp hj hy
  lemma2_part2_exact := fun Γ h0 hj _ hy => lemma2_part2_repaired Γ h0 hj hy
  remark3_exact := fun hy e => remark3_col_eq_bar hy e
  lemma5_exact := fun x y α β h1 h2 h3 h4 h5 => lemma5_suffix_sum x y α β h1 h2 h3 h4 h5
  unit_flow_integral := fun hpq => unitFlow_isIntegerPolyhedron hpq
  theorem4_integral := fun hpq => theorem4_isIntegerPolyhedron hpq
  theorem6_projection := fun hpq => theorem6_projection_packing hpq
  corollary7_packing_opt := fun hpq d => corollary7_solvePackingLP hpq d
  corollary8_partitioning_ef := fun hpq =>
    ⟨corollary8_projection_partitioning hpq, polytopePEq_isIntegerPolyhedron hpq⟩
  corollary9_partitioning_opt := fun hpq hq d => corollary9_solvePartitioningLP hpq hq d
  theorem10_compact := fun hpq hq => by
    obtain ⟨h1, h2, h3, h4⟩ := theorem10_compact_ef hpq hq
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := theorem10_size_bounds hpq hq
    exact ⟨h1, h2, h3, h4, s1, s2, s3, s4, s5, s6, s7, s8⟩
  orbitope_subset_sci := fun hpq => packingOrbitope_subset_Q hpq
  theorem12_lift := fun hpq _ hx => theorem12_sci_lift hpq hx
  theorem11_sci_descriptions := fun hpq =>
    ⟨theorem11_packing_eq_Q hpq, theorem11_partitioning_eq_QEq hpq,
      polytopeQ_isIntegerPolyhedron hpq, polytopeQEq_isIntegerPolyhedron hpq⟩
  refutation_e1 := faenzaK08_e1_neg_objective_refutation
  refutation_e2 := faenzaK08_e2_multi_one_col_refutation
  refutation_e3 := faenzaK08_e3_w11_face_refutation
  refutation_e4 := faenzaK08_e4_naive_stop_refutation
  refutation_e6 := faenzaK08_e6_remark1_refutation
  refutation_e7 := faenzaK08_e7_lemma2_part2_refutation
  sharpness_p2_1 := fun p hp => faenzaK08_p2_1_q1_counts_sharpness p hp

end PNP.FaenzaK08OrbitopesAtlas
