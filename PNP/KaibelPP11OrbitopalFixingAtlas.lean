/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FaenzaK08SCIProjectionTheorem
import PNP.KaibelPP11AlgAndCoveringNPTheorem

/-!
# Orbitopal Fixing: Executive Synthesis Atlas

This module provides a zero-black-box, zero-real-number, zero-direct-Mathlib-import executive
atlas synthesizing the complete formalization of Volker Kaibel, Matthias Peinhardt, and Marc E.
Pfetsch, *"Orbitopal Fixing"*, *Discrete Optimization* **8**(4):595–610 (2011)
(`doi:10.1016/j.disopt.2011.07.001`; IPCO XII, *LNCS* **4513**, pp. 86–100, 2007,
`doi:10.1007/978-3-540-72792-7_7`; `arXiv:math/0611531v5`), anchored on
`PNP.FaenzaK08SCIProjectionTheorem`:

1. **Orbitope Inequality Descriptions (`Theorem 1` / `FaenzaK08` Bridge):**
   - `O^{≤}_{p,q} = Q_{p,q}` and `O^{=}_{p,q} = Q^{=}_{p,q}` for `q ≤ p`, both integer polyhedra in
     packed coordinates (`kaibelPP11_thm1_orbitope_ineq_descriptions`).
2. **Simultaneous vs. Sequential Fixing & `Theorem 2` (`KaibelPP11FixingGeometryCore`):**
   - Exact `FixFace` characterization, linear-optimization oracle reduction in
     `1 + 2 * (|α| - |I₀| - |I₁|)` queries (`Lemma 1`), non-negative `0/1`-knapsack fixing
     (`kaibelPP11_knapsack_formula`), order-independent confluence and sandwich bounds for
     `RelSeqFix` (`kaibelPP11_relSeqFix_confluence_and_sandwich`), and strict `4D` facet-described
     separation `Fix_F(P) ⊂neq Fix_F(Ax ≤ b)` (`kaibelPP11_thm2_simultaneous_strictly_stronger`).
3. **Partitioning Orbitope Structure, `Proposition 1`, and `Theorem 3`
   (`KaibelPP11PartitioningFixingCore`):**
   - Exact feasibility (`μ_i ≤ α_i`) and coordinate fixing formulas `(2a)`–`(2c)` under
     `ValidPartFix` (`kaibelPP11_prop1_complete`), affine hull `aff(O^{=}_{p,q})` (`dim = |I_{p,q}| - p`),
     completeness of affine-hull sequential fixing with `S_{SCI}` (`Fix^{aff(O^{=})}_F(S_{SCI}) =
     Fix_F(O^{=}_{p,q})`), and strict hierarchy separations on `F¹`, `F²`, `F³ = F¹`
     (`kaibelPP11_thm3_hierarchy_and_aff_hull`).
4. **Repaired Algorithm 1 (`Theorem 4`), `Corollary 1`, and `CoveringOrbitope` NP-Completeness
   (`Theorem 5`) (`KaibelPP11AlgAndCoveringNPTheorem`):**
   - Order-independent `red`+`green` DAG-memoized `orbitopalFixMemo` matching `Fix_F(O^{=}_{p,q})`
     in `≤ |I_{p,q}|` steps (`kaibelPP11_thm4_repaired_algorithm1`), packing-to-partitioning
     lifting `O^{≤}_{p,q} ↔ O^{=}_{p+1,q+1}` (`kaibelPP11_corollary1_packing_via_partitioning`),
     and polynomial-time `VertexCover(G, k)` equivalence on full-grid `CoveringOrbitope`
     (`kaibelPP11_covering_and_thm5_np_completeness`).
5. **Machine-Checked Errata & Repair Receipts (`[KaibelPP11-E1..E4, P2-1..P2-2]`):**
   - Formalizes `[E1]` (`(1,1)` init), `[E2]` (Line-21 union vs. overwrite), `[E3]` (`red`+`green`
     vs. `Ω(q · p)` red-only blowup, `222` vs. `24` steps on `(25, 13)`), `[P2-1]` (refutation of
     scan monotonicity `β_i ≤ β'_i`), and `[E4, P2-2]` (`k = 0, κ = 0` and `q > p` full-grid
     `CoveringOrbitope` witness) (`kaibelPP11_errata_ledger`).
-/

set_option autoImplicit false

open scoped BigOperators
open PNP.RationalPolyhedronBitSizeCore
open PNP.FaenzaK08OrbitopeDigraphCore
open PNP.FaenzaK08ExtendedFormulationCore
open PNP.FaenzaK08SCIProjectionTheorem
open PNP.KaibelPP11FixingGeometryCore
open PNP.KaibelPP11PartitioningFixingCore
open PNP.KaibelPP11AlgAndCoveringNPTheorem

namespace PNP.KaibelPP11OrbitopalFixingAtlas

/-! ## Section 1: Theorem 1 — Orbitope Polyhedral Descriptions via Faenza–Kaibel -/

section Theorem1Bridge

/-- **Theorem 1 (Kaibel–Peinhardt–Pfetsch 2011, p. 3; via `FaenzaK08SCIProjectionTheorem` Thm. 11):**
For all `q ≤ p`, the packing orbitope `O^{≤}_{p,q}` equals `Q_{p,q}` and the partitioning orbitope
`O^{=}_{p,q}` equals `Q^{=}_{p,q}`, and both packed polytopes are integer polyhedra over `ℚ`. -/
theorem kaibelPP11_thm1_orbitope_ineq_descriptions {p q : ℕ} (hpq : q ≤ p) :
    PackingOrbitope p q = PolytopeQ p q ∧
    PartitioningOrbitope p q = PolytopeQEq p q ∧
    IsIntegerPolyhedron (packIdx p q '' PolytopeQ p q) ∧
    IsIntegerPolyhedron (packIdx p q '' PolytopeQEq p q) :=
  ⟨theorem11_packing_eq_Q hpq, theorem11_partitioning_eq_QEq hpq,
    polytopeQ_isIntegerPolyhedron hpq, polytopeQEq_isIntegerPolyhedron hpq⟩

end Theorem1Bridge

/-! ## Section 2: General Fixing Geometry, Lemma 1, Confluence, and Theorem 2 -/

section GeometryAndTheorem2

/-- **Lemma 1 (Kaibel–Peinhardt–Pfetsch 2011, p. 6):** Simultaneous fixing on any polytope `P ⊆ [0,1]^α`
and cube face `cubeFace I₀ I₁` reduces to `≤ 1 + 2 * (|α| - |I₀| - |I₁|)` linear-optimization
oracle calls over `P ∩ {0,1}^α`. -/
theorem kaibelPP11_lemma1_opt_and_knapsack {α : Type*} [Fintype α] [DecidableEq α]
    {P : Set (α → ℚ)} {opt : (α → ℚ) → Option (α → ℚ)}
    (hopt : IsLinearOptOracle P opt) {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁) :
    (match fixViaLinearOpt opt I₀ I₁ with
      | none => FixFace P (cubeFace I₀ I₁) = ∅
      | some res =>
        res.1 = fixZero P (cubeFace I₀ I₁) ∧
        res.2 = fixOne P (cubeFace I₀ I₁) ∧
        FixFace P (cubeFace I₀ I₁) = cubeFace res.1 res.2) ∧
    fixViaLinearOptQueries I₀ I₁ ≤ 1 + 2 * (Fintype.card α - I₀.card - I₁.card) :=
  lemma1_fix_via_linear_opt hopt hdisj

/-- **Non-negative Knapsack Fixing Formula (Kaibel–Peinhardt–Pfetsch 2011, p. 6):** Explicit
closed-form `0`-fixing and `1`-fixing for a single non-negative constraint `∑ a_i x_i ≤ b`. -/
theorem kaibelPP11_knapsack_formula {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ℚ) (ha : ∀ i, 0 ≤ a i) (b : ℚ)
    {I₀ I₁ : Finset α} (hdisj : Disjoint I₀ I₁) (hfeas : ∑ j ∈ I₁, a j ≤ b) :
    let P := singleConstraintPolytope ⟨a, b⟩
    let F := cubeFace I₀ I₁
    (P ∩ F ∩ binaryPoints α).Nonempty ∧
    fixZero P F = I₀ ∪ Finset.univ.filter (fun i => i ∉ I₀ ∧ i ∉ I₁ ∧ b < a i + ∑ j ∈ I₁, a j) ∧
    fixOne P F = I₁ :=
  knapsack_nonneg_fix a ha b hdisj hfeas

/-- **Relative Sequential Fixing Confluence & Sandwich (Kaibel–Peinhardt–Pfetsch 2011, §4.2):**
Every terminating chain of `relSeqStep` steps from a cube face `F` yields the unique fixed point
`RelSeqFix S P_fam F`, which sandwiches `FixFace P F ⊆ RelSeqFix S P_fam F ⊆ SeqFix P_fam F`. -/
theorem kaibelPP11_relSeqFix_confluence_and_sandwich {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {S P : Set (α → ℚ)} {P_fam : ι → Set (α → ℚ)} {F : Set (α → ℚ)}
    (hF : IsCubeFace F) (hPS : P ⊆ S) (hP_fam : ∀ r, P ⊆ P_fam r)
    {steps : List ι}
    (hclosed : IsRelSeqClosed S P_fam (steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F)) :
    steps.foldl (fun cur r => relSeqStep S (P_fam r) cur) F = RelSeqFix S P_fam F ∧
    FixFace P F ⊆ RelSeqFix S P_fam F ∧
    RelSeqFix S P_fam F ⊆ SeqFix P_fam F :=
  ⟨relSeqFix_unique_of_closed_chain hF hclosed,
    fixFace_subset_relSeqFix hF hPS hP_fam,
    relSeqFix_subset_seqFix S P_fam hF⟩

/-- **Theorem 2 (Kaibel–Peinhardt–Pfetsch 2011, p. 7):** On the full-dimensional `4D` facet-described
`0/1`-polytope `thm2Polytope` (`8` vertices, `8/8` facet-defining inequalities), simultaneous
fixing at `x₄ = 0` strictly tightens sequential fixing: `Fix_F(P) ⊂neq Fix_F(Ax ≤ b)`. -/
theorem kaibelPP11_thm2_simultaneous_strictly_stronger :
    thm2Polytope = convexHull ℚ (Set.range thm2Vertices) ∧
    thm2Polytope ∩ binaryPoints (Fin 4) = Set.range thm2Vertices ∧
    polyDim thm2Polytope = 4 ∧
    (∀ r : Fin 8, IsFacet thm2Polytope (thm2Constraints r)) ∧
    FixFace thm2Polytope thm2Face ⊂
      SeqFix (fun r => singleConstraintPolytope (thm2Constraints r)) thm2Face ∧
    FixFace thm2Polytope thm2Face = cubeFace ({2, 3} : Finset (Fin 4)) ∅ ∧
    SeqFix (fun r => singleConstraintPolytope (thm2Constraints r)) thm2Face =
      cubeFace ({3} : Finset (Fin 4)) ∅ :=
  kaibelPP11_thm2_seq_lt_sim

end GeometryAndTheorem2

/-! ## Section 3: Partitioning Orbitope Structure, Proposition 1, and Theorem 3 -/

section PartitioningStructure

/-- **Proposition 1 (Kaibel–Peinhardt–Pfetsch 2011, p. 9):** Under `ValidPartFix p q I₀ I₁`,
gives both the exact infeasibility condition `∃ i, μ_i(I₀) > α_i(I₀)` and, when `∀ i, μ_i ≤ α_i`,
exact characterizations `(2a)`, `(2b)`, and `(2c)` of `fixZero O^{=}_{p,q} (cubeFace I₀ I₁)`. -/
theorem kaibelPP11_prop1_complete {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    {I₀ I₁ : Finset (Idx p q)} (hvalid : ValidPartFix p q I₀ I₁)
    (hle : ∀ i, 1 ≤ i → i ≤ p → muVal p q I₀ i ≤ alphaVal p q I₀ i) :
    (FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = ∅ ↔
      ∃ i, 1 ≤ i ∧ i ≤ p ∧ alphaVal p q I₀ i < muVal p q I₀ i) ∧
    let I₀Star := fixZero (PartitioningOrbitope p q) (cubeFace I₀ I₁)
    ((∀ i, 1 ≤ i → i ≤ p → i ∉ gammaSet p q I₀ →
        ∀ e ∈ rowSet p q i, e ∈ I₀Star ↔ (e ∈ I₀ ∨ alphaVal p q I₀ i < e.col)) ∧
      (∀ i, 1 ≤ i → i ≤ p → muVal p q I₀ i = alphaVal p q I₀ i →
        ∀ e ∈ rowSet p q i, e ∈ I₀Star ↔ e.col ≠ alphaVal p q I₀ i) ∧
      (∀ (s : ℕ) (hs1 : 1 ≤ s) (hsp : s ≤ p),
        s ∈ gammaSet p q I₀ → muVal p q I₀ s < alphaVal p q I₀ s →
        let eS : Idx p q := ⟨s, alphaVal p q I₀ s, hs1, hsp,
          alphaVal_pos p q I₀ hs1, alphaVal_le_row p q I₀ hq hs1,
          alphaVal_le_q p q I₀ hq hs1⟩
        let I₀' := insert eS I₀
        ((∃ i, s ≤ i ∧ i ≤ p ∧ alphaVal p q I₀' i < muVal p q I₀ i) →
          ∀ e ∈ rowSet p q s, e ∈ I₀Star ↔ e.col ≠ alphaVal p q I₀ s) ∧
        ((∀ i, s ≤ i → i ≤ p → muVal p q I₀ i ≤ alphaVal p q I₀' i) →
          ∀ e ∈ rowSet p q s, e ∈ I₀Star ↔ (e ∈ I₀ ∨ alphaVal p q I₀ s < e.col)))) :=
  ⟨(prop1_empty_iff hpq hq hvalid).2, prop1_exact_fix hpq hq hvalid hle⟩

/-- **Affine Hull & Theorem 3 (Kaibel–Peinhardt–Pfetsch 2011, pp. 11–12):**
Combines `aff(O^{=}_{p,q}) = partAffSubspace p q` (`dim = |I_{p,q}| - p`), completeness of
affine-hull sequential fixing with `S_{SCI}` (`Fix^{aff(O^{=})}_F(S_{SCI}) = Fix_F(O^{=}_{p,q})`),
and all three explicit hierarchy separations on `F¹`, `F²`, and `F³ = F¹`. -/
theorem kaibelPP11_thm3_hierarchy_and_aff_hull {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    {F : Set (Idx p q → ℚ)} (hF : IsCubeFace F) :
    affHull (PartitioningOrbitope p q) = partAffSubspace p q ∧
    polyDim (PartitioningOrbitope p q) = idxCard p q - p ∧
    RelSeqFix (partAffSubspace p q) (fun r => singleConstraintPolytope (ssciConstraint p q r)) F =
      FixFace (PartitioningOrbitope p q) F ∧
    (∃ I₀ I₁ : Finset (Idx 5 4),
      let F1 := cubeFace I₀ I₁
      RelSeqFix (partAffSubspace 5 4) (fun r => singleConstraintPolytope (sciConstraint 5 4 r)) F1 =
        F1 ∧
      FixFace (PartitioningOrbitope 5 4) F1 ≠ F1 ∧
      RelSeqFix (partAffSubspace 5 4) (fun r => singleConstraintPolytope (ssciConstraint 5 4 r)) F1 =
        FixFace (PartitioningOrbitope 5 4) F1 ∧
      RelSeqFix (partAffSubspace 5 4) (fun r => singleConstraintPolytope (ssciConstraint 5 4 r)) F1 ≠
        RelSeqFix (partAffSubspace 5 4) (fun r => singleConstraintPolytope (sciConstraint 5 4 r))
          F1) ∧
    (∃ I₀ I₁ : Finset (Idx 4 4),
      let F2 := cubeFace I₀ I₁
      SeqFix (fun r => singleConstraintPolytope (ssciConstraint 4 4 r)) F2 = F2 ∧
      RelSeqFix (partAffSubspace 4 4) (fun r => singleConstraintPolytope (sciConstraint 4 4 r)) F2 ≠
        F2) := by
  rcases thm3_part1_separations with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
  exact ⟨(affHull_partitioningOrbitope hpq hq).1, (affHull_partitioningOrbitope hpq hq).2,
    thm3_part2_aff_ssci_eq_sim hpq hq hF, ⟨_, _, h1a, h1b, h3a, h3b⟩, ⟨_, _, h2a, h2b⟩⟩

end PartitioningStructure

/-! ## Section 4: Theorem 4, Corollary 1, and Covering Orbitope NP-Completeness (Theorem 5) -/

section AlgorithmsAndTheorem5

/-- **Theorem 4 (Kaibel–Peinhardt–Pfetsch 2011, pp. 12–13, `[KaibelPP11-E1..E3, P2-1]`):**
Repaired DAG-memoized `orbitopalFixMemo` and arbitrary-order `orbitopalFixMemoWithOrder` compute
exact simultaneous orbitopal fixing on `O^{=}_{p,q}` in `≤ |I_{p,q}|` memoized steps. -/
theorem kaibelPP11_thm4_repaired_algorithm1 {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    {I₀ I₁ : Finset (Idx p q)} (hvalid : ValidPartFix p q I₀ I₁)
    (order : List ℕ)
    (hcover : ∀ s, 2 ≤ s → s ≤ p → s ∈ gammaSet p q I₀ →
      muVal p q I₀ s < alphaVal p q I₀ s → s ∈ order) :
    ((orbitopalFixMemo hpq hq I₀ I₁ = none ↔
        FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = ∅) ∧
      (∀ I₀Star I₁Star steps,
        orbitopalFixMemo hpq hq I₀ I₁ = some (I₀Star, I₁Star, steps) →
        FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = cubeFace I₀Star I₁Star ∧
        Disjoint I₀Star I₁Star ∧
        steps ≤ idxCard p q)) ∧
    ((orbitopalFixMemoWithOrder hpq hq I₀ I₁ order = none ↔
        FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = ∅) ∧
      (∀ I₀Star I₁Star steps,
        orbitopalFixMemoWithOrder hpq hq I₀ I₁ order = some (I₀Star, I₁Star, steps) →
        FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = cubeFace I₀Star I₁Star ∧
        Disjoint I₀Star I₁Star ∧
        steps ≤ idxCard p q)) :=
  ⟨orbitopalFixMemo_correct hpq hq hvalid,
    orbitopalFixMemoWithOrder_correct hpq hq hvalid order hcover⟩

/-- **Corollary 1 (Kaibel–Peinhardt–Pfetsch 2011, p. 13):** Simultaneous variable fixing on the
packing orbitope `O^{≤}_{p,q}` reduces cleanly to simultaneous fixing on `O^{=}_{p+1, q+1}` via
slack-column embedding `packLift` and lifted fixing pairs `liftPackFix` preserving `ValidPartFix`. -/
theorem kaibelPP11_corollary1_packing_via_partitioning {p q : ℕ} (hpq : q ≤ p) (hq : 0 ≤ q)
    {I₀ I₁ : Finset (Idx p q)} (hvalid : ValidPartFix p q I₀ I₁) :
    (∀ x : Idx p q → ℚ,
      IsPackingMatrix p q x ↔ IsPartitioningMatrix (p + 1) (q + 1) (packLift x)) ∧
    ValidPartFix (p + 1) (q + 1) (liftPackFix hpq hq I₀ I₁).1 (liftPackFix hpq hq I₀ I₁).2 ∧
    let lifted := liftPackFix hpq hq I₀ I₁
    (FixFace (PackingOrbitope p q) (cubeFace I₀ I₁) = ∅ ↔
      FixFace (PartitioningOrbitope (p + 1) (q + 1)) (cubeFace lifted.1 lifted.2) = ∅) ∧
    (∀ e : Idx p q,
      (e ∈ fixZero (PackingOrbitope p q) (cubeFace I₀ I₁) ↔
        packLiftIdx e ∈ fixZero (PartitioningOrbitope (p + 1) (q + 1)) (cubeFace lifted.1 lifted.2)) ∧
      (e ∈ fixOne (PackingOrbitope p q) (cubeFace I₀ I₁) ↔
        packLiftIdx e ∈ fixOne (PartitioningOrbitope (p + 1) (q + 1)) (cubeFace lifted.1 lifted.2))) :=
  ⟨packing_part_vertex_bijection hq, liftPackFix_valid hpq hq hvalid,
    packingOrbitope_fix_via_part hpq hq hvalid⟩

/-- **Theorem 5 & Alibi Lemma (Kaibel–Peinhardt–Pfetsch 2011, pp. 13–15, `[KaibelPP11-E4, P2-2]`):**
Combines the full-grid `CoveringOrbitope` binary characterization, the `2^i` row and `2^κ - 1`
top-row alibi bounds, and the polynomial-time `VertexCover(G, k)` equivalence on
`FixFace (CoveringOrbitope (vcRows G) (vcCols G)) (cubeFace (vcFixZero G) ∅)`. -/
theorem kaibelPP11_covering_and_thm5_np_completeness (G : VCInstance) (p q κ : ℕ) (hκ : κ ≤ p) :
    (CoveringOrbitope p q ∩ binaryPoints (FullIdx p q) =
      {x : FullIdx p q → ℚ | IsCoveringMatrix p q x}) ∧
    (∀ {x : FullIdx p q → ℚ}, IsCoveringMatrix p q x → ∀ i : Fin p,
      (Finset.univ.filter fun j : Fin q => IsAlibi x i j).card ≤ 2 ^ i.val) ∧
    (∀ {x : FullIdx p q → ℚ}, IsCoveringMatrix p q x →
      (∑ r : Fin κ, (Finset.univ.filter fun j : Fin q =>
        IsAlibi x ⟨r.val, Nat.lt_of_lt_of_le r.isLt hκ⟩ j).card) ≤ 2 ^ κ - 1) ∧
    (FixFace (CoveringOrbitope (vcRows G) (vcCols G)) (cubeFace (vcFixZero G) ∅) ≠ ∅ ↔
      HasVertexCover G) :=
  ⟨coveringOrbitope_binary_eq p q,
    fun hcov i => coveringMatrix_row_alibi_card_le hcov i,
    fun hcov => coveringMatrix_top_alibi_sum_le hκ hcov,
    coveringOrbitope_vc_reduction_iff G⟩

end AlgorithmsAndTheorem5

/-! ## Section 5: Machine-Checked Errata & Edge-Case Ledger (`[KaibelPP11-E1..E4, P2-1..P2-2]`) -/

section ErrataLedger

/-- **Machine-Checked Errata & Boundary Ledger (`[KaibelPP11-E1..E4, P2-1..P2-2]`):**
Unifies all formal refutations and boundary witnesses:
1. `[E1]`: raw Algorithm 1 misses `(1, 1) ∈ I₁⋆` on `(2, 2, ∅, ∅)`, whereas repaired
   `orbitopalFixMemo` includes `(1, 1)`.
2. `[P2-1]`: Theorem 4's scan monotonicity claim `β_i ≤ β'_i` fails on `(4, 3, {(3, 3)})`.
3. `[E2]`: Algorithm 1 Line-21 overwrite drops `(3, 1) ∈ I₀` on `(3, 3, {(3, 1), (3, 2)}, ∅)`,
   whereas union preserves it.
4. `[E3]`: red-only memoization incurs `(q - 1)(2p - q) / 2` steps vs. `p - 1` for
   `orbitopalFixMemo` (`222` vs. `24` on `(25, 13)`).
5. `[E4, P2-2]`: explicit `k = 0` (`κ = 0`) and `vcRows G < vcCols G` (`q > p`) instance
   satisfying Theorem 5's `CoveringOrbitope` equivalence. -/
theorem kaibelPP11_errata_ledger :
    (let e11 : Idx 2 2 := ⟨1, 1, le_rfl, by decide, le_rfl, le_rfl, by decide⟩
     e11 ∉ rawPhase1I1 (p := 2) (q := 2) le_rfl (by decide) ∅ ∅ ∧
     e11 ∈ fixOne (PartitioningOrbitope 2 2) (cubeFace (∅ : Finset (Idx 2 2)) ∅) ∧
     (∃ I₀S I₁S st, orbitopalFixMemo (p := 2) (q := 2) le_rfl (by decide) ∅ ∅ =
       some (I₀S, I₁S, st) ∧ e11 ∈ I₁S)) ∧
    (let I₀ : Finset (Idx 4 3) := {⟨3, 3, by decide, by decide, by decide, by decide, by decide⟩}
     let e22 : Idx 4 3 := ⟨2, 2, by decide, by decide, by decide, by decide, by decide⟩
     let e43 : Idx 4 3 := ⟨4, 3, by decide, by decide, by decide, by decide, by decide⟩
     2 ∈ gammaSet 4 3 I₀ ∧ 4 ∈ gammaSet 4 3 I₀ ∧
     alphaVal 4 3 (insert e22 I₀) 4 = 3 ∧ alphaVal 4 3 (insert e43 I₀) 4 = 2) ∧
    (let e31 : Idx 3 3 := ⟨3, 1, by decide, by decide, by decide, by decide, by decide⟩
     let e32 : Idx 3 3 := ⟨3, 2, by decide, by decide, by decide, by decide, by decide⟩
     let I₀ : Finset (Idx 3 3) := {e31, e32}
     (∃ I₀R I₁R stR, rawLine21Fix (p := 3) (q := 3) le_rfl (by decide) I₀ ∅ =
         some (I₀R, I₁R, stR) ∧ e31 ∉ I₀R) ∧
     (∃ I₀S I₁S stS, orbitopalFixMemo (p := 3) (q := 3) le_rfl (by decide) I₀ ∅ =
         some (I₀S, I₁S, stS) ∧ e31 ∈ I₀S)) ∧
    (∀ {p q : ℕ} (hq : 2 ≤ q) (hpq : q ≤ p),
      (∃ I₀G I₁G stepsG,
        greenOnlyFixMemo (p := p) (q := q) hpq (Nat.le_trans (by decide) hq)
          (∅ : Finset (Idx p q)) ∅ = some (I₀G, I₁G, stepsG) ∧
        stepsG = (q - 1) * (2 * p - q) / 2) ∧
      (∃ I₀S I₁S stepsS,
        orbitopalFixMemo (p := p) (q := q) hpq (Nat.le_trans (by decide) hq)
          (∅ : Finset (Idx p q)) ∅ = some (I₀S, I₁S, stepsS) ∧
        stepsS = p - 1)) ∧
    ((∃ I₀G I₁G stepsG,
        greenOnlyFixMemo (p := 25) (q := 13) (by decide) (by decide) ∅ ∅ = some (I₀G, I₁G, stepsG) ∧
        stepsG = 222) ∧
     (∃ I₀S I₁S stepsS,
        orbitopalFixMemo (p := 25) (q := 13) (by decide) (by decide) ∅ ∅ = some (I₀S, I₁S, stepsS) ∧
        stepsS = 24)) ∧
    (∃ G : VCInstance, G.k = 0 ∧ vcKappa G = 0 ∧ vcRows G < vcCols G ∧
      (FixFace (CoveringOrbitope (vcRows G) (vcCols G)) (cubeFace (vcFixZero G) ∅) ≠ ∅ ↔
        HasVertexCover G) ∧
      HasVertexCover G) := by
  refine ⟨erratum_E1_rawAlg1_misses_1_1, erratum_P2_1_beta_monotone_refuted,
    erratum_E2_line21_overwrite_refuted, fun hq hpq => erratum_E3_greenOnly_blowup hq hpq,
    erratum_E3_concrete_25_13, ?_⟩
  let G0 : VCInstance :=
    { n := 2, edges := [], irrefl := fun _ h => False.elim (List.not_mem_nil h),
      k := 0, hk := Nat.zero_le _ }
  have hκ : vcKappa G0 = 0 := by unfold vcKappa; exact Nat.clog_one_right 2
  have hkt : vcKTilde G0 = 0 := by unfold vcKTilde; rw [hκ]; rfl
  have hex : vcExtra G0 = 0 := by unfold vcExtra; rw [hkt]; rfl
  have hrows : vcRows G0 = 0 := by unfold vcRows; rw [hκ, hex]; rfl
  have hcols : vcCols G0 = 4 := by unfold vcCols vcNTilde; rw [hex]; rfl
  exact ⟨G0, rfl, hκ, by rw [hrows, hcols]; exact Nat.zero_lt_succ 3,
    coveringOrbitope_vc_reduction_iff G0,
    ⟨∅, Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h)⟩⟩

end ErrataLedger

end PNP.KaibelPP11OrbitopalFixingAtlas
