/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RothvossMatchingPolytopeEFLBCore
import PNP.FGT16BipartiteQuasiNCMatchingCore

/-!
# General-Graph Matching `quasi-NC³` Isolation & Laminar Blossom Faces (`ST '17`)

This module formalizes the polyhedral, combinatorial, and face-isolation structure of the
deterministic `quasi-NC³` general-graph perfect matching algorithm of Svensson and Tarnawski
(*FOCS '17*, `doi:10.1109/FOCS.2017.70`, `arXiv:1704.01929v2`), and proves exact compatibility
and sharpness against Rothvoß's exponential `LP-EF` lower bound (`PNP.RothvossMatchingPolytopeEFLBCore`):

1. **Edmonds Blossom Polytope & Exact Cut-Submodularity Uncrossing (`Section 1`):**
   - Defines `IsEdmondsBlossomSol` on graphs `K2nGraph n` over `K_{2n}` (`edgeCount2 n`),
     connecting directly to `RothvossMatchingPolytopeEFLBCore.blossomCutIneq` and
     `fracMatchingSystem`.
   - Proves exact edge-indicator cut identities (`cutIndicator_uncross_inter_union`,
     `cutIndicator_uncross_sdiff`), complement invariance (`edgeCutSumQ_compl`), singleton degree
     equality (`edgeCutSumQ_singleton`), and the **tight-blossom uncrossing dichotomy**
     (`tight_blossom_uncrossing_dichotomy`): any two crossing tight odd cuts `{U, V}` yield two
     non-crossing tight odd cuts (`{U ∩ V, U ∪ V}` or `{U \ V, V \ U}`) together with exact
     vanishing of cross-edges on `x` and exact linear dependence `χ_U + χ_V = χ_{U'} + χ_{V'}`
     on the support `supp(x)`.

2. **Exact Laminar Odd-Set Face Cardinality Bounds `|ℒ| ≤ n - 2` & `|ℒ| ≤ n - 1` (`Section 2`):**
   - Proves by direct finite tree/forest induction (`laminar_odd_tree_bound`,
     `laminar_odd_forest_bound`) that every laminar family `ℒ` of nontrivial odd subsets
     (`3 ≤ |U| ≤ 2 * n - 3`) on `K_{2n}` (`n ≥ 2`) satisfies:
     - `|ℒ| ≤ n - 2` unconditionally when normalized to avoid a fixed root vertex `v₀`
       (`st17_laminar_blossom_card_bound`);
     - `|ℒ| ≤ n - 1` unconditionally even without root normalization
       (`st17_laminar_blossom_unnormalized_bound`).

3. **`ST '17` `quasi-NC³` Interface vs. Rothvoß `2 ^ Ω(n)` `LP-EF` (`Section 3`):**
   - Packages the Svensson–Tarnawski `quasi-NC³` general-graph perfect matching isolation interface
     (`ST17GeneralMatchingQuasiNC3Interface`) using `InQuasiNC 3`, explicitly leaving
     `OpenGeneralGraphPMInNC` (`PM ∈ NC`) open.
   - Proves `st17_local_laminar_face_vs_rothvoss_global_ef`, explaining why locally bounded optimal
     faces (`|ℒ| ≤ n - 2` tight nontrivial odd cuts) do not contradict Rothvoß's `2 ^ Ω(n)` static
     `LP-EF` lower bound across the global polytope `PM(K_{2n})`.

4. **Choice-Free `decide` Witnesses (`Section 4`):**
   - `K_4`: zero nontrivial odd sets (`0 = 2 - 2`);
   - `K_6`: explicit `C_6` half-integral Edmonds solution witnessing tight odd sets `k6Tri012`,
     `k6Tri023`, and Case-B uncrossing (`{0,2}` even, `{1}`/`{3}` singletons, zero cross weight on
     `E({0,2}, {4,5})`);
   - `K_8` & `K_{10}`: tight equality `|ℒ| = n - 2` for normalized laminar blossom families
     (`2 = 4 - 2`, `3 = 5 - 2`) vs. `K_6` unnormalized pair `{0,1,2}`, `{3,4,5}` (`2 = 3 - 1`).

## Literature & Prior-Art Attribution

- Ola Svensson and Jakub Tarnawski, *The Matching Problem in General Graphs is in Quasi-NC*,
  *FOCS '17*, pp. 696–707 (`doi:10.1109/FOCS.2017.70`, `arXiv:1704.01929v2`).
- Jack Edmonds, *Paths, trees, and flowers*, *Canad. J. Math.* 17, pp. 449–467, 1965.
- Thomas Rothvoß, *The matching polytope has exponential extension complexity*, *STOC '14*
  (`doi:10.1145/2591796.2591834`) & *J. ACM* 64(6):41, 2017 (`doi:10.1145/3127497`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`EdgeCSP/Blossom/*`, `Algorithms/Matching/Edmonds.lean`).
-/

set_option autoImplicit false

namespace PNP.ST17LaminarBlossomIsolationCore

open scoped BigOperators
open PNP.RothvossMatchingPolytopeEFLBCore
open PNP.FGT16BipartiteQuasiNCMatchingCore
open PNP.BerkowitzNC2Determinant (BoolNC2Circuit)
open PNP.IdealProofSystem (IsPolyBounded)
open PNP.ChvatalGomoryRankCore
open PNP.BoundedDepthFregeAndInterpolation (CPLineq)

/-! ## Section 1: Edmonds Blossom Polytope & Exact Cut-Submodularity Uncrossing -/

/-- Edge-indicator graph on the canonical undirected edge set `Fin (edgeCount2 n)` of `K_{2n}`. -/
abbrev K2nGraph (n : Nat) : Type :=
  Fin (edgeCount2 n) → Bool

/-- Decidable check testing whether a `PerfMatching n` uses only edges present in `G : K2nGraph n`. -/
def perfMatchingInK2nGraph {n : Nat} (G : K2nGraph n) (M : PerfMatching n) : Bool :=
  (List.finRange (edgeCount2 n)).all fun e =>
    let p := edgeEndpoints n e
    if M.partner p.1 == p.2 then G e else true

/-- Decidable test checking whether edge `e` connects `A` and `B` (`(u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)`). -/
def edgeCrossesPair (n : Nat) (A B : Finset (Fin (2 * n))) (e : Fin (edgeCount2 n)) : Bool :=
  let p := edgeEndpoints n e
  decide ((p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A))

/-- Cut weight `∑_{e ∈ δ(U)} x_e` over `ℚ` on `K_{2n}`. -/
def edgeCutSumQ {n : Nat} (U : Finset (Fin (2 * n))) (x : Fin (edgeCount2 n) → ℚ) : ℚ :=
  ∑ e : Fin (edgeCount2 n), if edgeCrosses n U e then x e else 0

/-- Cross-cut weight `∑_{e ∈ E(A, B)} x_e` over `ℚ` on `K_{2n}`. -/
def edgePairCrossSumQ {n : Nat} (A B : Finset (Fin (2 * n))) (x : Fin (edgeCount2 n) → ℚ) : ℚ :=
  ∑ e : Fin (edgeCount2 n), if edgeCrossesPair n A B e then x e else 0

/-- Vertex star weight `∑_{e ∈ δ(v)} x_e` over `ℚ` on `K_{2n}`. -/
def vertexDegSumQ {n : Nat} (v : Fin (2 * n)) (x : Fin (edgeCount2 n) → ℚ) : ℚ :=
  ∑ e : Fin (edgeCount2 n), if edgeIncident n v e then x e else 0

/-- Complement invariance of undirected cut indicators: `edgeCrosses n (univ \ U) e = edgeCrosses n U e`. -/
theorem edgeCrosses_compl (n : Nat) (U : Finset (Fin (2 * n))) (e : Fin (edgeCount2 n)) :
    edgeCrosses n (Finset.univ \ U) e = edgeCrosses n U e := by
  dsimp only [edgeCrosses]
  by_cases h1 : (edgeEndpoints n e).1 ∈ U <;> by_cases h2 : (edgeEndpoints n e).2 ∈ U <;>
    simp [Finset.mem_sdiff, Finset.mem_univ, h1, h2]

/-- Complement invariance of cut sums: `edgeCutSumQ (univ \ U) x = edgeCutSumQ U x`. -/
theorem edgeCutSumQ_compl {n : Nat} (U : Finset (Fin (2 * n))) (x : Fin (edgeCount2 n) → ℚ) :
    edgeCutSumQ (Finset.univ \ U) x = edgeCutSumQ U x := by
  unfold edgeCutSumQ
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeCrosses_compl]

/-- On singletons `{v}`, `edgeCrosses n {v} e = edgeIncident n v e`. -/
theorem edgeCrosses_singleton (n : Nat) (v : Fin (2 * n)) (e : Fin (edgeCount2 n)) :
    edgeCrosses n {v} e = edgeIncident n v e := by
  have hne := edgeEndpoints_ne n e
  dsimp only [edgeCrosses, edgeIncident]
  by_cases h1 : (edgeEndpoints n e).1 = v <;> by_cases h2 : (edgeEndpoints n e).2 = v
  · exact absurd (h1.trans h2.symm) hne
  · simp [Finset.mem_singleton, h1, h2]
  · simp [Finset.mem_singleton, h1, h2]
  · simp [Finset.mem_singleton, h1, h2]

/-- Cut weight on `{v}` equals `vertexDegSumQ v x`. -/
theorem edgeCutSumQ_singleton {n : Nat} (v : Fin (2 * n)) (x : Fin (edgeCount2 n) → ℚ) :
    edgeCutSumQ {v} x = vertexDegSumQ v x := by
  unfold edgeCutSumQ vertexDegSumQ
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [edgeCrosses_singleton]

/-- **Exact Indicator Submodularity for Intersection & Union (`cutIndicator_uncross_inter_union`):**
For every edge `e`, `χ_{δ(U)}(e) + χ_{δ(V)}(e) = χ_{δ(U ∩ V)}(e) + χ_{δ(U ∪ V)}(e) + 2 · χ_{E(U \ V, V \ U)}(e)`. -/
theorem cutIndicator_uncross_inter_union {n : Nat}
    (U V : Finset (Fin (2 * n))) (e : Fin (edgeCount2 n)) :
    (if edgeCrosses n U e then (1 : ℚ) else 0) + (if edgeCrosses n V e then (1 : ℚ) else 0) =
      (if edgeCrosses n (U ∩ V) e then (1 : ℚ) else 0) +
      (if edgeCrosses n (U ∪ V) e then (1 : ℚ) else 0) +
      (if edgeCrossesPair n (U \ V) (V \ U) e then (2 : ℚ) else 0) := by
  dsimp only [edgeCrosses, edgeCrossesPair]
  by_cases h1u : (edgeEndpoints n e).1 ∈ U <;>
  by_cases h2u : (edgeEndpoints n e).2 ∈ U <;>
  by_cases h1v : (edgeEndpoints n e).1 ∈ V <;>
  by_cases h2v : (edgeEndpoints n e).2 ∈ V <;>
    simp [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, h1u, h2u, h1v, h2v] <;>
    norm_num

/-- **Exact Indicator Submodularity for Set Differences (`cutIndicator_uncross_sdiff`):**
For every edge `e`, `χ_{δ(U)}(e) + χ_{δ(V)}(e) = χ_{δ(U \ V)}(e) + χ_{δ(V \ U)}(e) + 2 · χ_{E(U ∩ V, (U ∪ V)ᶜ)}(e)`. -/
theorem cutIndicator_uncross_sdiff {n : Nat}
    (U V : Finset (Fin (2 * n))) (e : Fin (edgeCount2 n)) :
    (if edgeCrosses n U e then (1 : ℚ) else 0) + (if edgeCrosses n V e then (1 : ℚ) else 0) =
      (if edgeCrosses n (U \ V) e then (1 : ℚ) else 0) +
      (if edgeCrosses n (V \ U) e then (1 : ℚ) else 0) +
      (if edgeCrossesPair n (U ∩ V) (Finset.univ \ (U ∪ V)) e then (2 : ℚ) else 0) := by
  dsimp only [edgeCrosses, edgeCrossesPair]
  by_cases h1u : (edgeEndpoints n e).1 ∈ U <;>
  by_cases h2u : (edgeEndpoints n e).2 ∈ U <;>
  by_cases h1v : (edgeEndpoints n e).1 ∈ V <;>
  by_cases h2v : (edgeEndpoints n e).2 ∈ V <;>
    simp [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      h1u, h2u, h1v, h2v] <;>
    norm_num

/-- Weighted cut-sum submodularity identity for `(U ∩ V, U ∪ V)`. -/
theorem edgeCutSumQ_uncross_inter_union {n : Nat}
    (U V : Finset (Fin (2 * n))) (x : Fin (edgeCount2 n) → ℚ) :
    edgeCutSumQ U x + edgeCutSumQ V x =
      edgeCutSumQ (U ∩ V) x + edgeCutSumQ (U ∪ V) x +
      2 * edgePairCrossSumQ (U \ V) (V \ U) x := by
  unfold edgeCutSumQ edgePairCrossSumQ
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hid := congrArg (· * x e) (cutIndicator_uncross_inter_union U V e)
  have hterm : ∀ (b : Bool) (c : ℚ), (if b = true then c else 0) * x e =
      if b = true then c * x e else 0 := by
    intro b c; cases b <;> simp
  simp only [add_mul] at hid
  rw [hterm _ 1, hterm _ 1, hterm _ 1, hterm _ 1, hterm _ 2] at hid
  simp only [one_mul] at hid
  have h2 : 2 * (if edgeCrossesPair n (U \ V) (V \ U) e then x e else 0) =
      if edgeCrossesPair n (U \ V) (V \ U) e then 2 * x e else 0 := by
    split_ifs <;> ring
  rw [h2]
  exact hid

/-- Weighted cut-sum submodularity identity for `(U \ V, V \ U)`. -/
theorem edgeCutSumQ_uncross_sdiff {n : Nat}
    (U V : Finset (Fin (2 * n))) (x : Fin (edgeCount2 n) → ℚ) :
    edgeCutSumQ U x + edgeCutSumQ V x =
      edgeCutSumQ (U \ V) x + edgeCutSumQ (V \ U) x +
      2 * edgePairCrossSumQ (U ∩ V) (Finset.univ \ (U ∪ V)) x := by
  unfold edgeCutSumQ edgePairCrossSumQ
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hid := congrArg (· * x e) (cutIndicator_uncross_sdiff U V e)
  have hterm : ∀ (b : Bool) (c : ℚ), (if b = true then c else 0) * x e =
      if b = true then c * x e else 0 := by
    intro b c; cases b <;> simp
  simp only [add_mul] at hid
  rw [hterm _ 1, hterm _ 1, hterm _ 1, hterm _ 1, hterm _ 2] at hid
  simp only [one_mul] at hid
  have h2 : 2 * (if edgeCrossesPair n (U ∩ V) (Finset.univ \ (U ∪ V)) e then x e else 0) =
      if edgeCrossesPair n (U ∩ V) (Finset.univ \ (U ∪ V)) e then 2 * x e else 0 := by
    split_ifs <;> ring
  rw [h2]
  exact hid

/-- **Edmonds Perfect Matching Polytope Feasibility (`IsEdmondsBlossomSol`):**
Rational vector `x : Fin (edgeCount2 n) → ℚ` supported on `G` satisfying degree equations
`∑_{e ∈ δ(v)} x_e = 1` and all odd-set blossom cut inequalities `∑_{e ∈ δ(U)} x_e ≥ 1`. -/
structure IsEdmondsBlossomSol {n : Nat} (G : K2nGraph n) (x : Fin (edgeCount2 n) → ℚ) : Prop where
  -- Nonnegativity of all edge weights `0 ≤ x_e`.
  nonneg : ∀ e, 0 ≤ x e
  -- Graph support constraint `G e = false → x e = 0`.
  support_sub : ∀ e, G e = false → x e = 0
  -- Degree-1 equality `∑_{e ∈ δ(v)} x_e = 1` at every vertex `v`.
  deg_eq_one : ∀ v, vertexDegSumQ v x = 1
  -- Edmonds odd-set cut inequality `∑_{e ∈ δ(U)} x_e ≥ 1` for every odd subset `U`.
  blossom_cut_ge_one : ∀ U : Finset (Fin (2 * n)), Odd U.card → 1 ≤ edgeCutSumQ U x

/-- Auxiliary lemma: `ratSum (List.finRange m) f = ∑ e : Fin m, f e`. -/
private theorem ratSum_finRange_eq_sum {m : Nat} (f : Fin m → ℚ) :
    ratSum (List.finRange m) f = ∑ e : Fin m, f e := by
  have hlist : ∀ L : List (Fin m), ratSum L f = (L.map f).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons a as ih =>
        change f a + ratSum as f = _
        rw [ih, List.map_cons, List.sum_cons]
  rw [hlist, Fin.sum_univ_def]

/-- Bridge to `RothvossMatchingPolytopeEFLBCore`: every `IsEdmondsBlossomSol G x` satisfies all
inequalities of `CGPolytope 1 (fracMatchingSystem n)` (and specifically every `blossomCutIneq`). -/
theorem isEdmondsBlossomSol_satisfies_cg1 {n : Nat} {G : K2nGraph n}
    {x : Fin (edgeCount2 n) → ℚ} (hx : IsEdmondsBlossomSol G x) :
    FracSol (fracMatchingSystem n) x ∧
    ∀ U : Finset (Fin (2 * n)), Odd U.card → cpHoldsQ (blossomCutIneq n U) x := by
  have hle1 : ∀ e : Fin (edgeCount2 n), x e ≤ 1 := by
    intro e
    have h1 : x e ≤ ∑ e' : Fin (edgeCount2 n), if edgeIncident n (edgeEndpoints n e).1 e' then x e' else 0 := by
      refine Finset.single_le_sum (f := fun e' => if edgeIncident n (edgeEndpoints n e).1 e' then x e' else 0)
        (fun e' _ => by split_ifs; exact hx.nonneg e'; exact le_rfl) (Finset.mem_univ e) |>.trans_eq' ?_
      have hinc : edgeIncident n (edgeEndpoints n e).1 e = true := by
        dsimp only [edgeIncident]; simp
      simp [hinc]
    have hdeg := hx.deg_eq_one (edgeEndpoints n e).1
    unfold vertexDegSumQ at hdeg
    linarith
  have hfrac : FracSol (fracMatchingSystem n) x := by
    refine ⟨fun e => ⟨hx.nonneg e, hle1 e⟩, fun l hl => ?_⟩
    unfold fracMatchingSystem at hl
    rcases List.mem_append.mp hl with hlo | hhi
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlo
      dsimp only [cpHoldsQ, cpLhsQ, degLowerIneq]
      rw [ratSum_finRange_eq_sum]
      have heq : (∑ e : Fin (edgeCount2 n),
          ((if edgeIncident n v e = true then (1 : Int) else 0 : Int) : ℚ) * x e) =
          vertexDegSumQ v x := by
        unfold vertexDegSumQ
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      rw [heq, hx.deg_eq_one v]
      norm_num
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hhi
      dsimp only [cpHoldsQ, cpLhsQ, degUpperIneq]
      rw [ratSum_finRange_eq_sum]
      have heq : (∑ e : Fin (edgeCount2 n),
          ((if edgeIncident n v e = true then (-1 : Int) else 0 : Int) : ℚ) * x e) =
          -vertexDegSumQ v x := by
        unfold vertexDegSumQ
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      rw [heq, hx.deg_eq_one v]
      norm_num
  refine ⟨hfrac, fun U hodd => ?_⟩
  dsimp only [cpHoldsQ, cpLhsQ, blossomCutIneq]
  rw [ratSum_finRange_eq_sum]
  have heq : (∑ e : Fin (edgeCount2 n),
      ((if edgeCrosses n U e = true then (1 : Int) else 0 : Int) : ℚ) * x e) =
      edgeCutSumQ U x := by
    unfold edgeCutSumQ
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [heq]
  exact hx.blossom_cut_ge_one U hodd

/-- **Exact Tight-Blossom Uncrossing Dichotomy (`tight_blossom_uncrossing_dichotomy`):**
Given `x` feasible in Edmonds's polytope (`IsEdmondsBlossomSol G x`) and two tight odd subsets
`U, V` (`edgeCutSumQ U x = 1`, `edgeCutSumQ V x = 1`), parity splits uncrossing cleanly:
- If `Odd (U ∩ V).card`: both `U ∩ V` and `U ∪ V` are odd and tight, cross edges in
  `E(U \ V, V \ U)` vanish on `x`, and `χ_U + χ_V = χ_{U ∩ V} + χ_{U ∪ V}` identically on
  `supp(x) = {e | 0 < x e}`.
- If `Even (U ∩ V).card`: both `U \ V` and `V \ U` are odd and tight, cross edges in
  `E(U ∩ V, (U ∪ V)ᶜ)` vanish on `x`, and `χ_U + χ_V = χ_{U \ V} + χ_{V \ U}` identically on
  `supp(x)`. -/
theorem tight_blossom_uncrossing_dichotomy {n : Nat} {G : K2nGraph n}
    {x : Fin (edgeCount2 n) → ℚ} (hx : IsEdmondsBlossomSol G x)
    {U V : Finset (Fin (2 * n))} (hU : Odd U.card) (hV : Odd V.card)
    (htU : edgeCutSumQ U x = 1) (htV : edgeCutSumQ V x = 1) :
    (Odd (U ∩ V).card ∧ Odd (U ∪ V).card ∧
      edgeCutSumQ (U ∩ V) x = 1 ∧ edgeCutSumQ (U ∪ V) x = 1 ∧
      (∀ e, edgeCrossesPair n (U \ V) (V \ U) e = true → x e = 0) ∧
      (∀ e, 0 < x e →
        (if edgeCrosses n U e then (1 : ℚ) else 0) + (if edgeCrosses n V e then (1 : ℚ) else 0) =
        (if edgeCrosses n (U ∩ V) e then (1 : ℚ) else 0) +
        (if edgeCrosses n (U ∪ V) e then (1 : ℚ) else 0))) ∨
    (Odd (U \ V).card ∧ Odd (V \ U).card ∧
      edgeCutSumQ (U \ V) x = 1 ∧ edgeCutSumQ (V \ U) x = 1 ∧
      (∀ e, edgeCrossesPair n (U ∩ V) (Finset.univ \ (U ∪ V)) e = true → x e = 0) ∧
      (∀ e, 0 < x e →
        (if edgeCrosses n U e then (1 : ℚ) else 0) + (if edgeCrosses n V e then (1 : ℚ) else 0) =
        (if edgeCrosses n (U \ V) e then (1 : ℚ) else 0) +
        (if edgeCrosses n (V \ U) e then (1 : ℚ) else 0))) := by
  by_cases hIntOdd : Odd (U ∩ V).card
  · left
    have hUnionOdd : Odd (U ∪ V).card := by
      have hinc := Finset.card_union_add_card_inter U V
      rcases hU with ⟨ku, hku⟩
      rcases hV with ⟨kv, hkv⟩
      rcases hIntOdd with ⟨ki, hki⟩
      exact ⟨ku + kv - ki, by omega⟩
    have hc1 := hx.blossom_cut_ge_one (U ∩ V) hIntOdd
    have hc2 := hx.blossom_cut_ge_one (U ∪ V) hUnionOdd
    have hsum := edgeCutSumQ_uncross_inter_union U V x
    have hpair_nn : 0 ≤ edgePairCrossSumQ (U \ V) (V \ U) x :=
      Finset.sum_nonneg fun e _ => by split_ifs; exact hx.nonneg e; exact le_rfl
    have hpair0 : edgePairCrossSumQ (U \ V) (V \ U) x = 0 := by linarith
    have ht1 : edgeCutSumQ (U ∩ V) x = 1 := by linarith
    have ht2 : edgeCutSumQ (U ∪ V) x = 1 := by linarith
    have hzero : ∀ e, edgeCrossesPair n (U \ V) (V \ U) e = true → x e = 0 := by
      intro e he
      have hle : (if edgeCrossesPair n (U \ V) (V \ U) e then x e else 0) ≤
          edgePairCrossSumQ (U \ V) (V \ U) x :=
        Finset.single_le_sum (f := fun e' => if edgeCrossesPair n (U \ V) (V \ U) e' then x e' else 0)
          (fun e' _ => by split_ifs; exact hx.nonneg e'; exact le_rfl) (Finset.mem_univ e)
      simp only [he, ↓reduceIte, hpair0] at hle
      linarith [hx.nonneg e]
    refine ⟨hIntOdd, hUnionOdd, ht1, ht2, hzero, fun e hxe => ?_⟩
    have hid := cutIndicator_uncross_inter_union U V e
    have hnot : edgeCrossesPair n (U \ V) (V \ U) e = false := by
      by_contra htrue
      have hb : edgeCrossesPair n (U \ V) (V \ U) e = true := Bool.eq_true_of_not_eq_false htrue
      have := hzero e hb
      linarith
    rw [hnot] at hid
    simpa using hid
  · right
    have hIntEven : Even (U ∩ V).card := Nat.not_odd_iff_even.mp hIntOdd
    have hs1 : (U \ V).card + (U ∩ V).card = U.card := by
      have := Finset.card_sdiff_add_card_inter U V; omega
    have hs2 : (V \ U).card + (U ∩ V).card = V.card := by
      have := Finset.card_sdiff_add_card_inter V U
      rwa [Finset.inter_comm] at this
    have hUV_odd : Odd (U \ V).card := by
      rcases hU with ⟨ku, hku⟩
      rcases hIntEven with ⟨ki, hki⟩
      exact ⟨ku - ki, by omega⟩
    have hVU_odd : Odd (V \ U).card := by
      rcases hV with ⟨kv, hkv⟩
      rcases hIntEven with ⟨ki, hki⟩
      exact ⟨kv - ki, by omega⟩
    have hc1 := hx.blossom_cut_ge_one (U \ V) hUV_odd
    have hc2 := hx.blossom_cut_ge_one (V \ U) hVU_odd
    have hsum := edgeCutSumQ_uncross_sdiff U V x
    have hpair_nn : 0 ≤ edgePairCrossSumQ (U ∩ V) (Finset.univ \ (U ∪ V)) x :=
      Finset.sum_nonneg fun e _ => by split_ifs; exact hx.nonneg e; exact le_rfl
    have hpair0 : edgePairCrossSumQ (U ∩ V) (Finset.univ \ (U ∪ V)) x = 0 := by linarith
    have ht1 : edgeCutSumQ (U \ V) x = 1 := by linarith
    have ht2 : edgeCutSumQ (V \ U) x = 1 := by linarith
    have hzero : ∀ e, edgeCrossesPair n (U ∩ V) (Finset.univ \ (U ∪ V)) e = true → x e = 0 := by
      intro e he
      have hle : (if edgeCrossesPair n (U ∩ V) (Finset.univ \ (U ∪ V)) e then x e else 0) ≤
          edgePairCrossSumQ (U ∩ V) (Finset.univ \ (U ∪ V)) x :=
        Finset.single_le_sum
          (f := fun e' => if edgeCrossesPair n (U ∩ V) (Finset.univ \ (U ∪ V)) e' then x e' else 0)
          (fun e' _ => by split_ifs; exact hx.nonneg e'; exact le_rfl) (Finset.mem_univ e)
      simp only [he, ↓reduceIte, hpair0] at hle
      linarith [hx.nonneg e]
    refine ⟨hUV_odd, hVU_odd, ht1, ht2, hzero, fun e hxe => ?_⟩
    have hid := cutIndicator_uncross_sdiff U V e
    have hnot : edgeCrossesPair n (U ∩ V) (Finset.univ \ (U ∪ V)) e = false := by
      by_contra htrue
      have hb : edgeCrossesPair n (U ∩ V) (Finset.univ \ (U ∪ V)) e = true :=
        Bool.eq_true_of_not_eq_false htrue
      have := hzero e hb
      linarith
    rw [hnot] at hid
    simpa using hid

/-! ## Section 2: Laminar Blossom Family Cardinality Bounds (`|ℒ| ≤ n - 2` & `|ℒ| ≤ n - 1`) -/

/-- A family `ℒ` of finite sets is **laminar** if every two members are comparable or disjoint. -/
def IsLaminar {α : Type*} (ℒ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℒ, ∀ B ∈ ℒ, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- Decidability of `IsLaminar` for finite families of finsets. -/
instance {α : Type*} [DecidableEq α] (ℒ : Finset (Finset α)) : Decidable (IsLaminar ℒ) :=
  inferInstanceAs (Decidable (∀ A ∈ ℒ, ∀ B ∈ ℒ, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B))

/-- A vertex subset `U ⊆ Fin (2 * n)` is a **nontrivial odd set** if `Odd U.card` and
`3 ≤ U.card ≤ 2 * n - 3` (complement singletons are excluded since `δ(U) = δ(Uᶜ)`). -/
def IsNontrivialOddSet (n : Nat) (U : Finset (Fin (2 * n))) : Prop :=
  Odd U.card ∧ 3 ≤ U.card ∧ U.card ≤ 2 * n - 3

/-- Decidability of `IsNontrivialOddSet n U`. -/
instance (n : Nat) (U : Finset (Fin (2 * n))) : Decidable (IsNontrivialOddSet n U) :=
  inferInstanceAs (Decidable (Odd U.card ∧ 3 ≤ U.card ∧ U.card ≤ 2 * n - 3))

/-- Root normalization condition `∀ U ∈ ℒ, v₀ ∉ U`, canonicalizing complementary odd cuts
`δ(U) = δ(Uᶜ)` so each cut has a unique representative avoiding `v₀`. -/
def IsRootNormalized {n : Nat} (v₀ : Fin (2 * n)) (ℒ : Finset (Finset (Fin (2 * n)))) : Prop :=
  ∀ U ∈ ℒ, v₀ ∉ U

/-- Decidability of `IsRootNormalized v₀ ℒ` via bounded membership quantification over `ℒ`. -/
instance {n : Nat} (v₀ : Fin (2 * n)) (ℒ : Finset (Finset (Fin (2 * n)))) :
    Decidable (IsRootNormalized v₀ ℒ) :=
  @Finset.decidableDforallFinset (Finset (Fin (2 * n))) ℒ (fun U _ => v₀ ∉ U)
    (fun _U _ => inferInstance)

/-- Any nontrivial odd set `U` can be complement-normalized to avoid root vertex `v₀` while
preserving `IsNontrivialOddSet` and every undirected cut indicator `edgeCrosses`. -/
theorem st17_normalize_odd_set_avoids_root {n : Nat} (v₀ : Fin (2 * n))
    {U : Finset (Fin (2 * n))} (hU : IsNontrivialOddSet n U) :
    let U' := if v₀ ∈ U then Finset.univ \ U else U
    v₀ ∉ U' ∧ IsNontrivialOddSet n U' ∧
      ∀ e : Fin (edgeCount2 n), edgeCrosses n U' e = edgeCrosses n U e := by
  intro U'
  by_cases hv : v₀ ∈ U
  · have hU' : U' = Finset.univ \ U := by simp [U', hv]
    rw [hU']
    have hc : U.card + (Finset.univ \ U).card = 2 * n := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
      rw [Finset.card_univ, Fintype.card_fin] at h
      omega
    rcases hU with ⟨⟨k, hk⟩, hlo, hhi⟩
    refine ⟨by simp [Finset.mem_sdiff, hv], ⟨⟨n - 1 - k, by omega⟩, by omega, by omega⟩,
      fun e => edgeCrosses_compl n U e⟩
  · have hU' : U' = U := by simp [U', hv]
    rw [hU']
    exact ⟨hv, hU, fun _ => rfl⟩

/-- Helper: every nonempty `Finset (Finset α)` contains a set maximal with respect to `⊆`. -/
private theorem exists_maximal_mem {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (hSne : S.Nonempty) :
    ∃ M ∈ S, ∀ X ∈ S, M ⊆ X → X = M := by
  have hmax : ∀ T : Finset (Finset α), T.Nonempty → ∃ M ∈ T, ∀ X ∈ T, X.card ≤ M.card := by
    intro T
    induction T using Finset.induction with
    | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
    | @insert a s _ ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨M, hMs, hMcard⟩ := ih hs
          by_cases ha : M.card ≤ a.card
          · refine ⟨a, Finset.mem_insert_self a s, fun X hX => ?_⟩
            rcases Finset.mem_insert.mp hX with rfl | hXs
            · exact le_rfl
            · exact le_trans (hMcard X hXs) ha
          · refine ⟨M, Finset.mem_insert_of_mem hMs, fun X hX => ?_⟩
            rcases Finset.mem_insert.mp hX with rfl | hXs
            · omega
            · exact hMcard X hXs
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨a, Finset.mem_singleton_self a, fun X hX => by
            rw [Finset.mem_singleton.mp hX]⟩
  obtain ⟨M, hMS, hMcard⟩ := hmax S hSne
  exact ⟨M, hMS, fun X hXS hsub => (Finset.eq_of_subset_of_card_le hsub (hMcard X hXS)).symm⟩

/-- **Single-Tree Laminar Odd-Set Inequality (`laminar_odd_tree_bound`):**
For every finite laminar family `F` of odd subsets of size `≥ 3` having a maximum element `M ∈ F`
(`∀ X ∈ F, X ⊆ M`), `2 * F.card + 1 ≤ M.card`. -/
theorem laminar_odd_tree_bound {α : Type*} [DecidableEq α] :
    ∀ (k : Nat) (F : Finset (Finset α)) (M : Finset α),
      F.card ≤ k →
      IsLaminar F →
      (∀ X ∈ F, Odd X.card ∧ 3 ≤ X.card) →
      M ∈ F →
      (∀ X ∈ F, X ⊆ M) →
      2 * F.card + 1 ≤ M.card := by
  intro k
  induction k with
  | zero =>
      intro F M hcard _ _ hMF _
      have := Finset.card_pos.mpr ⟨M, hMF⟩
      omega
  | succ k ih =>
      intro F M hcard hlam hodd hMF hsubM
      let P : Finset (Finset α) := F.erase M
      have hPcard : P.card + 1 = F.card := Finset.card_erase_add_one hMF
      by_cases hPne : P.Nonempty
      · let Cset : Finset (Finset α) := P.filter fun C => ∀ X ∈ P, C ⊆ X → X = C
        have hC_sub_P : Cset ⊆ P := Finset.filter_subset _ _
        have hCne : Cset.Nonempty := by
          obtain ⟨C, hCP, hCmax⟩ := exists_maximal_mem P hPne
          exact ⟨C, Finset.mem_filter.mpr ⟨hCP, hCmax⟩⟩
        -- Every `X ∈ P` lies in some maximal element `C ∈ Cset`, which is unique by disjointness.
        have hC_pw : (Cset : Set (Finset α)).PairwiseDisjoint id := by
          intro A hA B hB hAB
          have hAP : A ∈ P := (Finset.mem_filter.mp hA).1
          have hBP : B ∈ P := (Finset.mem_filter.mp hB).1
          have hAF : A ∈ F := (Finset.mem_erase.mp hAP).2
          have hBF : B ∈ F := (Finset.mem_erase.mp hBP).2
          rcases hlam A hAF B hBF with hsub | hsub | hdisj
          · exact False.elim (hAB ((Finset.mem_filter.mp hA).2 B hBP hsub).symm)
          · exact False.elim (hAB ((Finset.mem_filter.mp hB).2 A hAP hsub))
          · exact hdisj
        let subF : Finset α → Finset (Finset α) := fun C => F.filter fun X => X ⊆ C
        have hcover : ∀ X ∈ P, ∃ C ∈ Cset, X ∈ subF C := by
          intro X hXP
          let S_X := P.filter fun Y => X ⊆ Y
          have hXmem : X ∈ S_X := Finset.mem_filter.mpr ⟨hXP, Finset.Subset.refl X⟩
          obtain ⟨C, hCS, hCmax⟩ := exists_maximal_mem S_X ⟨X, hXmem⟩
          have hCP : C ∈ P := (Finset.mem_filter.mp hCS).1
          have hXC : X ⊆ C := (Finset.mem_filter.mp hCS).2
          have hCC : C ∈ Cset := by
            refine Finset.mem_filter.mpr ⟨hCP, fun Y hYP hCY => ?_⟩
            exact hCmax Y (Finset.mem_filter.mpr ⟨hYP, Finset.Subset.trans hXC hCY⟩) hCY
          exact ⟨C, hCC, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hXP).2, hXC⟩⟩
        have hP_eq : P = Cset.biUnion subF := by
          ext X
          rw [Finset.mem_biUnion]
          constructor
          · exact hcover X
          · rintro ⟨C, hCC, hXsub⟩
            have hCP : C ∈ P := (Finset.mem_filter.mp hCC).1
            have hCM_ne : C ≠ M := (Finset.mem_erase.mp hCP).1
            have hCM_sub : C ⊆ M := hsubM C (Finset.mem_erase.mp hCP).2
            have hXF : X ∈ F := (Finset.mem_filter.mp hXsub).1
            have hXC : X ⊆ C := (Finset.mem_filter.mp hXsub).2
            refine Finset.mem_erase.mpr ⟨fun hXM => ?_, hXF⟩
            subst hXM
            exact hCM_ne (Finset.Subset.antisymm hCM_sub hXC)
        have hsub_pw : (Cset : Set (Finset α)).PairwiseDisjoint subF := by
          intro A hA B hB hAB
          change Disjoint (subF A) (subF B)
          rw [Finset.disjoint_left]
          intro X hXA hXB
          have hXF : X ∈ F := (Finset.mem_filter.mp hXA).1
          have hXne : X.Nonempty := Finset.card_pos.mp (by have := (hodd X hXF).2; omega)
          obtain ⟨x, hx⟩ := hXne
          have hxA := (Finset.mem_filter.mp hXA).2 hx
          have hxB := (Finset.mem_filter.mp hXB).2 hx
          exact (Finset.disjoint_left.mp (hC_pw hA hB hAB)) hxA hxB
        have hP_card_sum : P.card = ∑ C ∈ Cset, (subF C).card := by
          rw [hP_eq, Finset.card_biUnion hsub_pw]
        have htree_C : ∀ C ∈ Cset, 2 * (subF C).card + 1 ≤ C.card := by
          intro C hCC
          have hCP : C ∈ P := hC_sub_P hCC
          have hCF : C ∈ F := (Finset.mem_erase.mp hCP).2
          have hsub_le_P : subF C ⊆ P := by
            intro X hX
            rw [hP_eq, Finset.mem_biUnion]
            exact ⟨C, hCC, hX⟩
          have hsub_lt : (subF C).card ≤ k := by
            have := Finset.card_le_card hsub_le_P
            omega
          exact ih (subF C) C hsub_lt
            (fun A hA B hB => hlam A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
            (fun X hX => hodd X (Finset.mem_filter.mp hX).1)
            (Finset.mem_filter.mpr ⟨hCF, Finset.Subset.refl C⟩)
            (fun X hX => (Finset.mem_filter.mp hX).2)
        have hC_sum_le_M : ∑ C ∈ Cset, C.card ≤ M.card := by
          have hbiu : (Cset.biUnion id).card = ∑ C ∈ Cset, C.card := Finset.card_biUnion hC_pw
          rw [← hbiu]
          refine Finset.card_le_card fun x hx => ?_
          rw [Finset.mem_biUnion] at hx
          obtain ⟨C, hCC, hxC⟩ := hx
          exact hsubM C (Finset.mem_erase.mp (hC_sub_P hCC)).2 hxC
        have hsum_all : 2 * P.card + Cset.card ≤ M.card := by
          calc
            2 * P.card + Cset.card
                = ∑ C ∈ Cset, (2 * (subF C).card + 1) := by
                  rw [hP_card_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                    mul_one, ← Finset.mul_sum]
            _ ≤ ∑ C ∈ Cset, C.card := Finset.sum_le_sum htree_C
            _ ≤ M.card := hC_sum_le_M
        have hC_card_pos : 1 ≤ Cset.card := Finset.card_pos.mpr hCne
        rcases Nat.lt_or_eq_of_le hC_card_pos with hC_ge2 | hC_eq1
        · -- `Cset.card ≥ 2`: `2 * F.card ≤ 2 * P.card + Cset.card ≤ M.card`, and `Odd M.card` forces `+ 1`.
          have hle_even : 2 * F.card ≤ M.card := by omega
          rcases (hodd M hMF).1 with ⟨m, hm⟩
          omega
        · -- `Cset.card = 1`: `Cset = {C₀}` with `C₀ ⊊ M`, both odd, so `C₀.card + 2 ≤ M.card`.
          have hC1 : Cset.card = 1 := hC_eq1.symm
          obtain ⟨C₀, hC₀_mem⟩ := hCne
          have hC₀_eq : Cset = {C₀} := by
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hC1
            have hc' : C₀ ∈ ({c} : Finset (Finset α)) := hc ▸ hC₀_mem
            have hcc₀ : C₀ = c := Finset.mem_singleton.mp hc'
            rw [hc, hcc₀]
          have hC₀P : C₀ ∈ P := hC_sub_P hC₀_mem
          have hC₀F : C₀ ∈ F := (Finset.mem_erase.mp hC₀P).2
          have hC₀_ne_M : C₀ ≠ M := (Finset.mem_erase.mp hC₀P).1
          have hC₀_sub_M : C₀ ⊆ M := hsubM C₀ hC₀F
          have hC₀_lt_M : C₀.card < M.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hC₀_sub_M, hC₀_ne_M⟩)
          have hparity : C₀.card + 2 ≤ M.card := by
            rcases (hodd C₀ hC₀F).1 with ⟨a, ha⟩
            rcases (hodd M hMF).1 with ⟨b, hb⟩
            omega
          have hsum1 : ∑ C ∈ Cset, C.card = C₀.card := by rw [hC₀_eq, Finset.sum_singleton]
          have hP_eq_C₀ : P = subF C₀ := by rw [hP_eq, hC₀_eq, Finset.singleton_biUnion]
          have hP_lt : 2 * P.card + 1 ≤ C₀.card := by
            rw [hP_eq_C₀]
            exact htree_C C₀ hC₀_mem
          omega
      · -- Base case `P = ∅`, so `F = {M}` and `F.card = 1`.
        rw [Finset.not_nonempty_iff_eq_empty] at hPne
        have hF1 : F.card = 1 := by rw [← hPcard, hPne, Finset.card_empty]
        have := (hodd M hMF).2
        omega

/-- Canonical maximal (`⊆`-root) members of a finite set family `F`. -/
noncomputable def laminarRoots {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    Finset (Finset α) := by
  classical exact F.filter fun R => ∀ X ∈ F, R ⊆ X → X = R

/-- Membership characterization of `laminarRoots F`. -/
@[simp] theorem mem_laminarRoots {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {R : Finset α} : R ∈ laminarRoots F ↔ R ∈ F ∧ ∀ X ∈ F, R ⊆ X → X = R := by
  classical
  unfold laminarRoots
  simp [Finset.mem_filter]

/-- **Forest Laminar Odd-Set Inequality (`laminar_odd_forest_bound`):**
Every finite laminar family `F` of odd subsets of size `≥ 3` all contained in a ground set
`H : Finset α` (`∀ X ∈ F, X ⊆ H`) satisfies `2 * F.card + (laminarRoots F).card ≤ H.card`. -/
theorem laminar_odd_forest_bound {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (H : Finset α)
    (hlam : IsLaminar F)
    (hodd : ∀ X ∈ F, Odd X.card ∧ 3 ≤ X.card)
    (hsubH : ∀ X ∈ F, X ⊆ H) :
    2 * F.card + (laminarRoots F).card ≤ H.card := by
  let roots := laminarRoots F
  change 2 * F.card + roots.card ≤ H.card
  have hroots_pw : (roots : Set (Finset α)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    have hAF := (Finset.mem_filter.mp hA).1
    have hBF := (Finset.mem_filter.mp hB).1
    rcases hlam A hAF B hBF with hsub | hsub | hdisj
    · exact False.elim (hAB ((Finset.mem_filter.mp hA).2 B hBF hsub).symm)
    · exact False.elim (hAB ((Finset.mem_filter.mp hB).2 A hAF hsub))
    · exact hdisj
  let subF : Finset α → Finset (Finset α) := fun R => F.filter fun X => X ⊆ R
  have hF_eq : F = roots.biUnion subF := by
    ext X
    rw [Finset.mem_biUnion]
    constructor
    · intro hXF
      let S_X := F.filter fun Y => X ⊆ Y
      obtain ⟨R, hRS, hRmax⟩ := exists_maximal_mem S_X ⟨X, Finset.mem_filter.mpr ⟨hXF, Finset.Subset.refl X⟩⟩
      have hRF : R ∈ F := (Finset.mem_filter.mp hRS).1
      have hXR : X ⊆ R := (Finset.mem_filter.mp hRS).2
      have hRroot : R ∈ roots := by
        refine Finset.mem_filter.mpr ⟨hRF, fun Y hYF hRY => ?_⟩
        exact hRmax Y (Finset.mem_filter.mpr ⟨hYF, Finset.Subset.trans hXR hRY⟩) hRY
      exact ⟨R, hRroot, Finset.mem_filter.mpr ⟨hXF, hXR⟩⟩
    · rintro ⟨_, _, hX⟩
      exact (Finset.mem_filter.mp hX).1
  have hsub_pw : (roots : Set (Finset α)).PairwiseDisjoint subF := by
    intro A hA B hB hAB
    change Disjoint (subF A) (subF B)
    rw [Finset.disjoint_left]
    intro X hXA hXB
    have hXF : X ∈ F := (Finset.mem_filter.mp hXA).1
    have hXne : X.Nonempty := Finset.card_pos.mp (by have := (hodd X hXF).2; omega)
    obtain ⟨x, hx⟩ := hXne
    have hxA := (Finset.mem_filter.mp hXA).2 hx
    have hxB := (Finset.mem_filter.mp hXB).2 hx
    exact (Finset.disjoint_left.mp (hroots_pw hA hB hAB)) hxA hxB
  have hF_card_sum : F.card = ∑ R ∈ roots, (subF R).card := by
    rw [hF_eq, Finset.card_biUnion hsub_pw]
  have htree_R : ∀ R ∈ roots, 2 * (subF R).card + 1 ≤ R.card := by
    intro R hRR
    have hRF : R ∈ F := (Finset.mem_filter.mp hRR).1
    exact laminar_odd_tree_bound (subF R).card (subF R) R le_rfl
      (fun A hA B hB => hlam A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun X hX => hodd X (Finset.mem_filter.mp hX).1)
      (Finset.mem_filter.mpr ⟨hRF, Finset.Subset.refl R⟩)
      (fun X hX => (Finset.mem_filter.mp hX).2)
  have hR_sum_le_H : ∑ R ∈ roots, R.card ≤ H.card := by
    have hbiu : (roots.biUnion id).card = ∑ R ∈ roots, R.card := Finset.card_biUnion hroots_pw
    rw [← hbiu]
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_biUnion] at hx
    obtain ⟨R, hRR, hxR⟩ := hx
    exact hsubH R (Finset.mem_filter.mp hRR).1 hxR
  calc
    2 * F.card + roots.card
        = ∑ R ∈ roots, (2 * (subF R).card + 1) := by
          rw [hF_card_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            ← Finset.mul_sum]
    _ ≤ ∑ R ∈ roots, R.card := Finset.sum_le_sum htree_R
    _ ≤ H.card := hR_sum_le_H

/-- **Svensson–Tarnawski Laminar Blossom Cardinality Bound (`st17_laminar_blossom_card_bound`):**
Every root-normalized laminar family `ℒ` of nontrivial odd subsets (`3 ≤ |U| ≤ 2 * n - 3`) on
`2 * n` vertices (`n ≥ 2`) satisfies `|ℒ| ≤ n - 2`. -/
theorem st17_laminar_blossom_card_bound {n : Nat} (hn : 2 ≤ n)
    (v₀ : Fin (2 * n)) (ℒ : Finset (Finset (Fin (2 * n))))
    (hlam : IsLaminar ℒ)
    (hnontriv : ∀ U ∈ ℒ, IsNontrivialOddSet n U)
    (hnorm : IsRootNormalized v₀ ℒ) :
    ℒ.card ≤ n - 2 := by
  let H : Finset (Fin (2 * n)) := Finset.univ.erase v₀
  have hH_card : H.card = 2 * n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
  have hsubH : ∀ U ∈ ℒ, U ⊆ H := by
    intro U hU x hx
    exact Finset.mem_erase.mpr ⟨fun hxv => hnorm U hU (hxv ▸ hx), Finset.mem_univ x⟩
  have hforest := laminar_odd_forest_bound ℒ H hlam
    (fun U hU => ⟨(hnontriv U hU).1, (hnontriv U hU).2.1⟩) hsubH
  rw [hH_card] at hforest
  let roots := laminarRoots ℒ
  change 2 * ℒ.card + roots.card ≤ 2 * n - 1 at hforest
  by_cases hr0 : roots.card = 0
  · have hno : ¬ ℒ.Nonempty := by
      intro hne
      obtain ⟨R, hRL, hRmax⟩ := exists_maximal_mem ℒ hne
      have hRR : R ∈ roots := mem_laminarRoots.mpr ⟨hRL, hRmax⟩
      have hpos : 0 < roots.card := Finset.card_pos.mpr ⟨R, hRR⟩
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp hno, Finset.card_empty]
    exact Nat.zero_le _
  · by_cases hr1 : roots.card = 1
    · obtain ⟨R, hRR⟩ := Finset.card_pos.mp (by omega : 0 < roots.card)
      have hRL : R ∈ ℒ := (mem_laminarRoots.mp hRR).1
      have hR_le : R.card ≤ 2 * n - 3 := (hnontriv R hRL).2.2
      have hR_ge : 2 * ℒ.card + 1 ≤ R.card := by
        have htop : ℒ = ℒ.filter fun X => X ⊆ R := by
          ext X
          simp only [Finset.mem_filter, iff_self_and]
          intro hXL
          let S_X := ℒ.filter fun Y => X ⊆ Y
          obtain ⟨R', hR'S, hR'max⟩ := exists_maximal_mem S_X ⟨X, Finset.mem_filter.mpr ⟨hXL, le_rfl⟩⟩
          have hR'root : R' ∈ roots := mem_laminarRoots.mpr
            ⟨(Finset.mem_filter.mp hR'S).1, fun Y hYL hR'Y =>
              hR'max Y (Finset.mem_filter.mpr ⟨hYL, Finset.Subset.trans (Finset.mem_filter.mp hR'S).2 hR'Y⟩) hR'Y⟩
          have hReq : R' = R := by
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hr1
            rw [hc] at hRR hR'root
            rw [Finset.mem_singleton.mp hRR, Finset.mem_singleton.mp hR'root]
          rw [← hReq]
          exact (Finset.mem_filter.mp hR'S).2
        rw [htop]
        exact laminar_odd_tree_bound (ℒ.filter fun X => X ⊆ R).card (ℒ.filter fun X => X ⊆ R) R
          le_rfl
          (fun A hA B hB => hlam A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
          (fun X hX => ⟨(hnontriv X (Finset.mem_filter.mp hX).1).1,
            (hnontriv X (Finset.mem_filter.mp hX).1).2.1⟩)
          (Finset.mem_filter.mpr ⟨hRL, Finset.Subset.refl R⟩)
          (fun X hX => (Finset.mem_filter.mp hX).2)
      omega
    · have hr2 : 2 ≤ roots.card := by omega
      omega

/-- **Unnormalized Laminar Blossom Bound (`st17_laminar_blossom_unnormalized_bound`):**
Without root normalization (allowing complementary pairs such as `{0,1,2}` and `{3,4,5}` on `K_6`),
any laminar family of nontrivial odd subsets satisfies `|ℒ| ≤ n - 1` (`2 ≤ n`). -/
theorem st17_laminar_blossom_unnormalized_bound {n : Nat} (hn : 2 ≤ n)
    (ℒ : Finset (Finset (Fin (2 * n))))
    (hlam : IsLaminar ℒ)
    (hnontriv : ∀ U ∈ ℒ, IsNontrivialOddSet n U) :
    ℒ.card ≤ n - 1 := by
  have hforest := laminar_odd_forest_bound ℒ Finset.univ hlam
    (fun U hU => ⟨(hnontriv U hU).1, (hnontriv U hU).2.1⟩) (fun _ _ => Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hforest
  let roots := laminarRoots ℒ
  change 2 * ℒ.card + roots.card ≤ 2 * n at hforest
  by_cases hr0 : roots.card = 0
  · have hno : ¬ ℒ.Nonempty := by
      intro hne
      obtain ⟨R, hRL, hRmax⟩ := exists_maximal_mem ℒ hne
      have hpos : 0 < roots.card := Finset.card_pos.mpr ⟨R, mem_laminarRoots.mpr ⟨hRL, hRmax⟩⟩
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp hno, Finset.card_empty]
    exact Nat.zero_le _
  · by_cases hr1 : roots.card = 1
    · obtain ⟨R, hRR⟩ := Finset.card_pos.mp (by omega : 0 < roots.card)
      have hRL : R ∈ ℒ := (mem_laminarRoots.mp hRR).1
      have hR_le : R.card ≤ 2 * n - 3 := (hnontriv R hRL).2.2
      have hR_ge : 2 * ℒ.card + 1 ≤ R.card := by
        have htop : ℒ = ℒ.filter fun X => X ⊆ R := by
          ext X
          simp only [Finset.mem_filter, iff_self_and]
          intro hXL
          let S_X := ℒ.filter fun Y => X ⊆ Y
          obtain ⟨R', hR'S, hR'max⟩ := exists_maximal_mem S_X ⟨X, Finset.mem_filter.mpr ⟨hXL, le_rfl⟩⟩
          have hR'root : R' ∈ roots := mem_laminarRoots.mpr
            ⟨(Finset.mem_filter.mp hR'S).1, fun Y hYL hR'Y =>
              hR'max Y (Finset.mem_filter.mpr ⟨hYL, Finset.Subset.trans (Finset.mem_filter.mp hR'S).2 hR'Y⟩) hR'Y⟩
          have hReq : R' = R := by
            obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hr1
            rw [hc] at hRR hR'root
            rw [Finset.mem_singleton.mp hRR, Finset.mem_singleton.mp hR'root]
          rw [← hReq]
          exact (Finset.mem_filter.mp hR'S).2
        rw [htop]
        exact laminar_odd_tree_bound (ℒ.filter fun X => X ⊆ R).card (ℒ.filter fun X => X ⊆ R) R
          le_rfl
          (fun A hA B hB => hlam A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
          (fun X hX => ⟨(hnontriv X (Finset.mem_filter.mp hX).1).1,
            (hnontriv X (Finset.mem_filter.mp hX).1).2.1⟩)
          (Finset.mem_filter.mpr ⟨hRL, Finset.Subset.refl R⟩)
          (fun X hX => (Finset.mem_filter.mp hX).2)
      omega
    · have hr2 : 2 ≤ roots.card := by omega
      omega

/-! ## Section 3: `ST '17` `quasi-NC³` Interface vs. Rothvoß `2 ^ Ω(n)` `LP-EF` -/

/-- Normalized laminar blossom face structure on `K_{2n}` avoiding root vertex `v₀`:
every such face carries at most `n - 2` nontrivial tight odd-set constraints (`2 ≤ n`). -/
structure LaminarBlossomFace (n : Nat) where
  -- Fixed root vertex omitted from all nontrivial odd blossoms in the face.
  root : Fin (2 * n)
  -- Laminar family of tight nontrivial odd subsets.
  blossoms : Finset (Finset (Fin (2 * n)))
  -- Laminarity property: any two blossoms are nested or disjoint.
  isLaminar : IsLaminar blossoms
  -- Nontrivial odd cardinality `3 ≤ |U| ≤ 2 * n - 3`.
  nontrivial : ∀ U ∈ blossoms, IsNontrivialOddSet n U
  -- Root normalization `v₀ ∉ U` avoiding complement pairs.
  normalized : IsRootNormalized root blossoms

/-- Every `LaminarBlossomFace n` (`n ≥ 2`) has at most `n - 2` blossom inequalities. -/
theorem LaminarBlossomFace.card_le {n : Nat} (hn : 2 ≤ n) (F : LaminarBlossomFace n) :
    F.blossoms.card ≤ n - 2 :=
  st17_laminar_blossom_card_bound hn F.root F.blossoms F.isLaminar F.nontrivial F.normalized

/-- General-graph perfect matching decision predicate on encoded `edgeCount2 n` graphs. -/
noncomputable def generalPMDecideBool (n : Nat) (adjVec : Fin (edgeCount2 n) → Bool) : Bool :=
  by classical exact decide (∃ M : PerfMatching n, perfMatchingInK2nGraph adjVec M = true)

/-- **Scoped Svensson–Tarnawski (`ST '17`) General-Graph Matching `quasi-NC³` Interface:**
Packages deterministic `quasi-NC³` (`InQuasiNC 3`) general-graph perfect matching isolation
together with the `|ℒ| ≤ n - 2` laminar face bound.

**Scope note:** Places general-graph perfect matching in `quasi-NC³`, while deterministic
`PM ∈ NC` (`OpenGeneralGraphPMInNC`) remains explicitly open. -/
structure ST17GeneralMatchingQuasiNC3Interface : Prop where
  -- General-graph perfect matching lies in `quasi-NC³`.
  general_pm_in_quasiNC3 : InQuasiNC 3 edgeCount2 generalPMDecideBool
  -- Normalized laminar blossom face bound `|ℒ| ≤ n - 2` at every parallel round.
  laminar_face_bound : ∀ (n : Nat) (_hn : 2 ≤ n) (F : LaminarBlossomFace n), F.blossoms.card ≤ n - 2
  -- Girth-doubling / alternating-cycle isolation round count scales logarithmically in `n`.
  log_round_scaling : ∀ n : Nat, 1 ≤ n →
    ∃ t : Nat, t ≤ Nat.log 2 (2 * n + 1) + 3 ∧ 2 * n < 2 ^ t

/-- **Open Problem — Deterministic `NC` General-Graph Perfect Matching (`OpenGeneralGraphPMInNC`):**
Whether general-graph perfect matching admits polynomial-size polylogarithmic-depth deterministic
Boolean circuits (`PM ∈ NC`) remains **open** and is neither claimed nor refuted here. -/
def OpenGeneralGraphPMInNC : Prop :=
  IsPolyBounded edgeCount2 ∧
  ∃ (C : (n : Nat) → BoolNC2Circuit (edgeCount2 n)) (cs ks cdep kd : Nat),
    (∀ n : Nat, (C n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (C n).depth ≤ cdep * (Nat.log2 (n + 2) + 1) ^ kd) ∧
    (∀ (n : Nat) (x : Fin (edgeCount2 n) → Bool), (C n).eval x = generalPMDecideBool n x)

/-- **Structural Contrast: Local Laminar Blossom Faces (`|ℒ| ≤ n - 2`) vs. Global Rothvoß `LP-EF`
(`st17_local_laminar_face_vs_rothvoss_global_ef`):**
Unites the local vs. global duality of `PM(K_{2n})`:
1. **Local optimal faces are tiny (`ST '17`):** any normalized laminar odd-set face `ℒ` has
   `|ℒ| ≤ n - 2` (`st17_laminar_blossom_card_bound`) and unnormalized `≤ n - 1`
   (`st17_laminar_blossom_unnormalized_bound`), and crossing tight blossoms uncross cleanly on
   `supp(x)` (`tight_blossom_uncrossing_dichotomy`).
2. **Global polytope has `CG`-rank `1` yet `2 ^ Ω(n)` `LP-EF` (`Rothvoß '14`):** every odd-set cut
   lies in `CGClosure 1 (fracMatchingSystem n)` (`blossomCutIneq_in_cgClosure_one`, exact `1` on
   `K_6`), yet every static LP extended formulation requires `≥ 10` on `K_6`
   (`k6_matching_slack_fooling_ten`), satisfies unconditional `1 ≤ ⟨W, S⟩`
   (`rothvoss_hyperplane_inner_prod_ge_one`), requires `exp(δ n) / n ≤ r` under Rothvoß's
   rectangle switching bound (`rothvoss_matching_ef_exp_lb`), and embeds into PSD lifts
   (`matching_lp_ef_embeds_in_psd_ef`) while `OpenMatchingPSDEFPoly` and `OpenGeneralGraphPMInNC`
   remain open. -/
theorem st17_local_laminar_face_vs_rothvoss_global_ef :
    (∀ (n : Nat), 2 ≤ n → ∀ F : LaminarBlossomFace n, F.blossoms.card ≤ n - 2) ∧
    (∀ (n : Nat), 2 ≤ n → ∀ ℒ : Finset (Finset (Fin (2 * n))),
      IsLaminar ℒ → (∀ U ∈ ℒ, IsNontrivialOddSet n U) → ℒ.card ≤ n - 1) ∧
    (∀ (n : Nat) (U : Finset (Fin (2 * n))), Odd U.card →
      CGClosure 1 (fracMatchingSystem n) (blossomCutIneq n U)) ∧
    (CGPolytope 0 (fracMatchingSystem 3) twoTrianglesHalf ∧
      cpLhsQ (blossomCutIneq 3 k6Tri012) twoTrianglesHalf = 0 ∧
      ¬ CGPolytope 1 (fracMatchingSystem 3) twoTrianglesHalf) ∧
    (∀ {k : Nat}, NonnegMatFactor k6Slack10 k → 10 ≤ k) ∧
    (∀ {n rCut k : Nat}, Odd k → Odd rCut → 401 ≤ k → k ≤ rCut → rCut + k ≤ 2 * n →
      (1 : ℝ) ≤ Finset.univ.sum (fun U : OddCutDom n rCut =>
        Finset.univ.sum (fun M : PerfMatching n =>
          rothvossWeightMatrix n rCut k U M * (matchingSlack U.val M : ℝ)))) ∧
    (∀ {n rCut k r : Nat} {δ : ℝ},
      1 ≤ n → Odd k → Odd rCut → 401 ≤ k → k ≤ rCut → rCut + k ≤ 2 * n →
      RothvossRectInequality n rCut k δ →
      ∀ (eU : Fin (Fintype.card (OddCutDom n rCut)) ≃ OddCutDom n rCut)
        (eM : Fin (Fintype.card (PerfMatching n)) ≃ PerfMatching n),
        NonnegMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r →
        Real.exp (δ * (n : ℝ)) / (n : ℝ) ≤ (r : ℝ)) ∧
    (∀ {R C n r : Nat} {ε α : ℝ} {S_eps W : Fin R → Fin C → ℝ},
      SinhaApproxCorruptionBound n ε α S_eps W →
      NonnegMatFactor S_eps r →
      (Nat.choose n (Nat.floor (α / ε)) : ℝ) ≤ (r : ℝ)) ∧
    (∀ {n rCut r : Nat}
      (eU : Fin (Fintype.card (OddCutDom n rCut)) ≃ OddCutDom n rCut)
      (eM : Fin (Fintype.card (PerfMatching n)) ≃ PerfMatching n),
      NonnegMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r →
      Nonempty (PSDMatFactor (fun i j => (matchingSlack (eU i).val (eM j) : ℝ)) r)) :=
  ⟨fun _ hn F => F.card_le hn,
   fun _ hn ℒ hlam hnt => st17_laminar_blossom_unnormalized_bound hn ℒ hlam hnt,
   blossomCutIneq_in_cgClosure_one,
   fracMatchingSystem_cgRank_eq_one_K6,
   fun F => k6_matching_slack_fooling_ten F,
   fun hk hr hk401 hkr htot => rothvoss_hyperplane_inner_prod_ge_one hk hr hk401 hkr htot,
   fun hn hk hr hk401 hkr htot hRect eU eM F =>
     rothvoss_matching_ef_exp_lb hn hk hr hk401 hkr htot hRect eU eM F,
   fun hC F => braun_pokutta_sinha_approx_matching_ef_lb hC F,
   fun eU eM F => matching_lp_ef_embeds_in_psd_ef eU eM F⟩

/-! ## Section 4: Choice-Free `decide` Witnesses (`K_4`, `K_6`, `K_8`, `K_{10}`) -/

/-- `K_6` triangle `{0, 2, 3}` crossing `k6Tri012 = {0, 1, 2}` on the `6`-cycle fractional point. -/
def k6Tri023 : Finset (Fin 6) := {0, 2, 3}

/-- Scaled (`× 2`) integer indicator of the `6`-cycle `0 - 2 - 1 - 4 - 5 - 3 - 0` on `K_6`. -/
def k6SixCycleInt2 (e : Fin (edgeCount2 3)) : Int :=
  let p := edgeEndpoints 3 e
  let a := p.1.val
  let b := p.2.val
  if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨
     (a = 4 ∧ b = 5) ∨ (a = 3 ∧ b = 5) ∨ (a = 0 ∧ b = 3) then 1 else 0

/-- Rational `6`-cycle Edmonds blossom solution (`x_e = 1/2` along `0-2-1-4-5-3-0`, `0` elsewhere). -/
def k6SixCycleHalf : Fin (edgeCount2 3) → ℚ := fun e =>
  (k6SixCycleInt2 e : ℚ) / 2

/-- Normalized laminar family `{{0,1,2}, {4,5,6}}` on `K_8` (`n = 4`, avoiding root `7`, `|ℒ| = 2 = 4 - 2`). -/
def k8LaminarBlossoms : Finset (Finset (Fin 8)) :=
  {{0, 1, 2}, {4, 5, 6}}

/-- Normalized nested laminar family `{{0,1,2}, {0,1,2,3,4}, {6,7,8}}` on `K_{10}` (`n = 5`,
avoiding root `9`, achieving `|ℒ| = 3 = 5 - 2`). -/
def k10LaminarBlossoms : Finset (Finset (Fin 10)) :=
  {{0, 1, 2}, {0, 1, 2, 3, 4}, {6, 7, 8}}

/-- Unnormalized complementary laminar pair `{{0,1,2}, {3,4,5}}` on `K_6` (`|ℒ| = 2 = 3 - 1`),
contrasting the `n - 1` unnormalized bound against the `n - 2` root-normalized bound. -/
def k6UnnormComplements : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {3, 4, 5}}

/-- **Choice-Free `decide` Witness for `ST '17` Laminar Blossom Faces & Crossing Cancellation:**
1. On `K_4` (`n = 2`), no subset `U : Finset (Fin 4)` satisfies `IsNontrivialOddSet 2 U` (`0 = 2 - 2`);
2. On `K_6`, the `6`-cycle point `k6SixCycleInt2` has all vertex degrees `= 2` (`x` degree `1`),
   makes both crossing triangles `k6Tri012` (`{0,1,2}`) and `k6Tri023` (`{0,2,3}`) tight (`cut = 2`
   scaled, `= 1` unscaled), has even intersection `{0, 2}`, forces zero weight on
   `E({0,2}, {4,5})`, and yields exact linear dependence `χ_{012} + χ_{023} = χ_{1} + χ_{3}` on
   all six support edges;
3. On `K_8` (`n = 4`), `k8LaminarBlossoms` is laminar, nontrivial odd, root-normalized at `7`, and
   meets `|ℒ| = 2 = 4 - 2`;
4. On `K_{10}` (`n = 5`), `k10LaminarBlossoms` is laminar, nontrivial odd, root-normalized at `9`,
   and meets `|ℒ| = 3 = 5 - 2`;
5. On `K_6`, `k6UnnormComplements` shows unnormalized complementary pairs reach `|ℒ| = 2 = 3 - 1`. -/
theorem witness_st17_laminar_decide :
    (∀ U : Finset (Fin 4), ¬ IsNontrivialOddSet 2 U) ∧
    ((∀ v : Fin 6,
      (List.finRange (edgeCount2 3)).foldr
        (fun e acc => (if edgeIncident 3 v e then (1 : Int) else 0) * k6SixCycleInt2 e + acc) 0 = 2) ∧
      (List.finRange (edgeCount2 3)).foldr
        (fun e acc => (if edgeCrosses 3 k6Tri012 e then (1 : Int) else 0) * k6SixCycleInt2 e + acc) 0 = 2 ∧
      (List.finRange (edgeCount2 3)).foldr
        (fun e acc => (if edgeCrosses 3 k6Tri023 e then (1 : Int) else 0) * k6SixCycleInt2 e + acc) 0 = 2 ∧
      (List.finRange (edgeCount2 3)).foldr
        (fun e acc =>
          (if edgeCrossesPair 3 (k6Tri012 ∩ k6Tri023) (Finset.univ \ (k6Tri012 ∪ k6Tri023)) e
            then (1 : Int) else 0) * k6SixCycleInt2 e + acc) 0 = 0 ∧
      (∀ e : Fin (edgeCount2 3), k6SixCycleInt2 e = 1 →
        (if edgeCrosses 3 k6Tri012 e then (1 : Int) else 0) +
          (if edgeCrosses 3 k6Tri023 e then (1 : Int) else 0) =
        (if edgeCrosses 3 (k6Tri012 \ k6Tri023) e then (1 : Int) else 0) +
          (if edgeCrosses 3 (k6Tri023 \ k6Tri012) e then (1 : Int) else 0))) ∧
    (IsLaminar k8LaminarBlossoms ∧
      (∀ U ∈ k8LaminarBlossoms, IsNontrivialOddSet 4 U) ∧
      IsRootNormalized (n := 4) (7 : Fin 8) k8LaminarBlossoms ∧
      k8LaminarBlossoms.card = 2) ∧
    (IsLaminar k10LaminarBlossoms ∧
      (∀ U ∈ k10LaminarBlossoms, IsNontrivialOddSet 5 U) ∧
      IsRootNormalized (n := 5) (9 : Fin 10) k10LaminarBlossoms ∧
      k10LaminarBlossoms.card = 3) ∧
    (IsLaminar k6UnnormComplements ∧
      (∀ U ∈ k6UnnormComplements, IsNontrivialOddSet 3 U) ∧
      k6UnnormComplements.card = 2) := by
  refine ⟨fun _ h => by rcases h with ⟨_, h1, h2⟩; omega, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨by decide, @of_decide_eq_true _ (Finset.decidableDforallFinset
        (p := fun U _ => IsNontrivialOddSet 4 U)) rfl, by decide, by decide⟩
  · refine ⟨by decide, @of_decide_eq_true _ (Finset.decidableDforallFinset
        (p := fun U _ => IsNontrivialOddSet 5 U)) rfl, by decide, by decide⟩
  · refine ⟨by decide, @of_decide_eq_true _ (Finset.decidableDforallFinset
        (p := fun U _ => IsNontrivialOddSet 3 U)) rfl, by decide⟩

end PNP.ST17LaminarBlossomIsolationCore
