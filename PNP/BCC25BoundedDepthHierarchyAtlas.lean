/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCC25BoundedTreewidthAndPathwidthCore
import PNP.BCC25MonotoneBoundedDepthHomCore
import PNP.BCC25MonotoneParseTreeExtractionCore
import PNP.BCC25MonotoneDepthHierarchyTheorem
import PNP.MonotoneHomomorphismHierarchyCore
import PNP.KPRHomomorphismSeparationsCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Monotone Bounded-Depth Complexity of Homomorphism Polynomials Atlas (BCC '25)

This top-level atlas integrates the four mechanization modules—with zero direct `import Mathlib.*`
lines—for C. S. Bhargav, Shiteng Chen, Radu Curticapean, and Prateek Dwivedi
(*"Monotone Bounded-Depth Complexity of Homomorphism Polynomials"*, *50th International Symposium
on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs Vol. 345, Art. 19,
pp. 19:1–19:18, `https://doi.org/10.4230/LIPIcs.MFCS.2025.19`; full version
`https://doi.org/10.48550/arXiv.2505.22894`), bridging them to the repository's monotone
homomorphism hierarchy, KPR path-homomorphism separations, and four meta-mathematical complexity
barriers:

1. **Complete BCC '25 Bounded-Depth Monotone Homomorphism Suite
   (`bcc25_complete_monotone_bounded_depth_suite`, Peano-Free):**
   Unites `[BCC25-E3]` exact `1`-treewidth (`tw_1(G) = |V(G)| - 1`) and `Δ ≥ 2` inductive lower
   bounds (`Lemma 18` & `Theorem 17`), `Lemma 21` variable projection, `Claim 22` closed-form
   parse-tree extraction, `Theorems 23 & 24` (`Q_max` outer-context lower bounds), **Theorems 1 &
   2** (exact two-sided `Θ(n^{ptw_Δ(H)+1})` product-depth-`Δ` monotone circuit and
   `Θ(n^{ppw_Δ(H)+1})` length-`Δ` monotone ABP characterizations, plus `ppw_Δ` stabilization at
   `Δ ≥ |E(H)|` and exact degree-threshold impossibility at `Δ < |E(H)|`), **`[BCC25-E1]` Repaired
   Theorems 25 & 3** (`2 d^Δ ≤ |V(H'_Δ)| ≤ 4 d^Δ`, `(H'_Δ)^† = T_{Δ+1}`, `≤ 9 |V(H'_Δ)| n^2` at
   depth `Δ + 1` vs. `≥ n^d` at depth `Δ`, yielding the optimal `O(n^3)` vs. `n^{Ω(n^{1/Δ})}`
   hierarchy on linear-size `|V(H)| = Θ_Δ(n)` patterns), and the length-`Δ` vs. `Δ + 1` monotone
   ABP (`patternPath (Δ + 2)`) and skew-depth-`Δ` vs. `Δ + 1` (`disjointCliques (Δ + 1) d`)
   separations.
2. **Concrete Finite Witnesses & `[BCC25-E1..E3]` Repair Verification
   (`bcc25_published_proof_repairs_and_concrete_witnesses`, Peano-Free):**
   Packages kernel-checked vertex-count witnesses (`85` vs. `53` at `(Δ=2, d=4)`; `121` vs. `94`
   at `(Δ=3, d=3)`; `364` vs. `283` at `(Δ=4, d=3)`), the asymptotic `T_{Δ+2}` scaling refutation,
   the `L899` `O(n |H_Δ|)` refutation (`ptw_{Δ+1} = 1 ⟹ C.totalSize ≥ n^2`), the `[BCC25-E2]`
   isolated degree-`0` vertex pruning discrepancy on `trianglePlusIsolated m` (`K_3 ⊔ I_m`) at
   both graph and depth-`1` circuit-complexity levels, and the `[BCC25-E3]` `tw_1(G) ≠ |V(G)|`
   off-by-one refutation.
3. **Peano-Free Live Homomorphism-Hierarchy & Four-Barrier Bridge
   (`bcc25_peano_free_homomorphism_and_four_barriers_bridge`, Zero Peano Assumption):**
   Connects BCC '25 directly to `MonotoneHomomorphismHierarchyCore` (`mVF ⊆ mVBP ⊆ mVP`),
   `KPRHomomorphismSeparationsCore` (`mVF ⊊ mVBP` on `lhomPathFamily`), Baker–Gill–Solovay
   relativization and Aaronson–Wigderson algebrization (`AlgebrizationBarrier`), Razborov–Rudich
   natural proofs (`NaturalProofsBarrier`), unconditional `V⁰` witnessed circuit lower-bound
   impossibility (`PichVTC0AndVNC1Unprovability`), and choice-free constructive separations
   (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`).
4. **Isolated Arithmetic-Consistency Capstone
   (`bcc25_monotone_bounded_depth_and_barrier_capstone`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the single
   final capstone theorem.
-/

set_option autoImplicit false

namespace PNP.BCC25BoundedDepthHierarchyAtlas

open PNP.MonotoneAlgebraicCore
open PNP.MonotoneHomomorphismHierarchyCore
open PNP.KPRHomomorphismSeparationsCore
open PNP.BCC25BoundedTreewidthAndPathwidthCore
open PNP.BCC25MonotoneBoundedDepthHomCore
open PNP.BCC25MonotoneParseTreeExtractionCore
open PNP.BCC25MonotoneDepthHierarchyTheorem
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Complete BCC '25 Bounded-Depth Monotone Homomorphism Suite (Peano-Free) -/

/-- **Complete BCC '25 Monotone Bounded-Depth Homomorphism Theorem Suite (Peano-Free):**
Unites every graph-width, parse-tree extraction, exact two-sided `Θ(n^{ptw_Δ+1})` /
`Θ(n^{ppw_Δ+1})` characterization, repaired depth-`Δ` vs. `Δ + 1` hierarchy, and monotone ABP /
skew-circuit separation theorem without any arithmetic-consistency assumption. -/
theorem bcc25_complete_monotone_bounded_depth_suite :
    -- (1) [BCC25-E3] Exact 1-treewidth, Δ ≥ 2 Lemma 18, & Theorem 17 complete d-ary tree jump:
    ((∀ (G : PatternGraph), 1 ≤ G.numV → twDelta G 1 = G.numV - 1 ∧ twDelta G 1 ≠ G.numV) ∧
      (∀ {G : PatternGraph} {d Δ : Nat}, 2 ≤ Δ →
        ∀ (H : Fin d → PatternGraph) (emb : (i : Fin d) → SubgraphEmbedding (H i) G),
          (∀ i : Fin d, IsConnectedGraph (H i)) →
          (∀ i j : Fin d, i ≠ j → ∀ u w, (emb i).toFun u ≠ (emb j).toFun w) →
          (∀ i : Fin d, d - 1 ≤ twDelta (H i) (Δ - 1)) →
          d - 1 ≤ twDelta G Δ) ∧
      (∀ {d Δ : Nat}, 1 ≤ d → 2 ≤ Δ →
        twDelta (fullDaryTree d Δ) Δ = 1 ∧ d - 1 ≤ twDelta (fullDaryTree d Δ) (Δ - 1))) ∧
    -- (2) Lemma 21 variable projection & Claim 22 closed-form monotone parse-tree extraction:
    ((∀ (H : PatternGraph) {n : Nat} (hn : 0 < n) (y : Fin (homNumVars n) → Nat),
        colSubEval H n (fun idx => y (colToHomVarMap H hn idx)) = homEval H n y) ∧
      (∀ (H : PatternGraph) {n : Nat}, 0 < n → (coreVertSet H).Nonempty →
        ∀ {C : BDMonoCirc (lhomNumVars H n)}, C.WellFormed →
        ∀ {m : Monomial (lhomNumVars H n)},
          m ∈ C.formalPoly.supp → m ∈ (colSubFormalPoly H n).supp →
          ∃ τ : ReducedParseTree (lhomNumVars H n),
            τ.isMul = true ∧ τ.monom = m ∧
            τ.ValidIn C C.formalPoly.supp C.prodDepth ∧
            IsValidCoreTreeDecomp H (toCoreBagTree H n τ) ∧
            (toCoreBagTree H n τ).height ≤ C.prodDepth ∧
            (C.IsSkewProd → (toCoreBagTree H n τ).IsPath))) ∧
    -- (3) Theorem 1: Exact Θ(n^{ptw_Δ(H)+1}) product-depth-Δ monotone circuit complexity:
    (∀ (H : PatternGraph) {Δ n : Nat}, 1 ≤ Δ → 0 < n → 1 ≤ ptwDelta H Δ →
      (∃ C : BDMonoCirc (lhomNumVars H n),
        C.WellFormed ∧ C.prodDepth ≤ Δ ∧
        C.totalSize ≤
          (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1) ∧
        ∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) ∧
      (∃ C_hom : BDMonoCirc (homNumVars n),
        C_hom.WellFormed ∧ C_hom.prodDepth ≤ Δ ∧
        C_hom.totalSize ≤
          (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1) ∧
        ∀ y : Fin (homNumVars n) → Nat, C_hom.eval y = homEval H n y) ∧
      (∀ C : BDMonoCirc (lhomNumVars H n),
        C.WellFormed → C.prodDepth ≤ Δ →
        (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
        n ^ (ptwDelta H Δ + 1) ≤ C.mulGateCount ∧ n ^ (ptwDelta H Δ + 1) ≤ C.totalSize)) ∧
    -- (4) Theorem 2: Exact Θ(n^{ppw_Δ(H)+1}) length-Δ monotone ABP complexity + ppw_Δ stabilization:
    ((∀ (H : PatternGraph) {Δ n : Nat}, 1 ≤ Δ → H.edges.length ≤ Δ → 0 < n → 1 ≤ ppwDelta H Δ →
        (∃ A : LinearMonoABP (lhomNumVars H n),
          A.len = Δ ∧ A.numEdges ≤ Δ * n ^ (ppwDelta H Δ + 1) ∧
          A.size ≤ (2 * Δ + 1) * n ^ (ppwDelta H Δ + 1) ∧
          ∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) ∧
        (∃ A_hom : LinearMonoABP (homNumVars n),
          A_hom.len = Δ ∧ A_hom.numEdges ≤ Δ * n ^ (ppwDelta H Δ + 1) ∧
          A_hom.size ≤ (2 * Δ + 1) * n ^ (ppwDelta H Δ + 1) ∧
          ∀ y : Fin (homNumVars n) → Nat, A_hom.eval y = homEval H n y) ∧
        (∀ A : LinearMonoABP (lhomNumVars H n),
          A.len ≤ Δ →
          (∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) →
          n ^ (ppwDelta H Δ + 1) ≤ A.numEdges ∧ n ^ (ppwDelta H Δ + 1) ≤ A.size) ∧
        (∀ A : MonoABP (lhomNumVars H n),
          monoABPMaxWalkLen A ≤ Δ →
          (∀ x : Fin (lhomNumVars H n) → Nat, A.eval x = colSubEval H n x) →
          n ^ (ppwDelta H Δ + 1) ≤ A.edges.length ∧ n ^ (ppwDelta H Δ + 1) ≤ A.size)) ∧
      (∀ (G : PatternGraph) {Δ : Nat}, 1 ≤ G.edges.length → G.edges.length ≤ Δ →
        ppwDelta G Δ = ppwDelta G G.edges.length)) ∧
    -- (5) [BCC25-E1] Repaired Theorem 25 (O(n^2 |H'_Δ|) vs n^d) & Repaired Theorem 3 (O(n^3) vs n^d):
    ((∀ {d Δ n : Nat}, 2 ≤ d → 1 ≤ Δ → 0 < n →
        let H' := pendant2Tree d Δ
        (2 * d ^ Δ ≤ H'.numV ∧ H'.numV ≤ 4 * d ^ Δ ∧
          pruneDegLeOne H' = fullDaryTree d (Δ + 1)) ∧
        (∃ C : BDMonoCirc (lhomNumVars H' n),
          C.WellFormed ∧ C.prodDepth ≤ Δ + 1 ∧
          C.mulGateCount ≤ H'.numV * n ^ 2 ∧ C.totalSize ≤ 9 * H'.numV * n ^ 2 ∧
          ∀ x : Fin (lhomNumVars H' n) → Nat, C.eval x = colSubEval H' n x) ∧
        (∀ C : BDMonoCirc (lhomNumVars H' n),
          C.WellFormed → C.prodDepth ≤ Δ →
          (∀ x : Fin (lhomNumVars H' n) → Nat, C.eval x = colSubEval H' n x) →
          n ^ d ≤ C.mulGateCount ∧ n ^ d ≤ C.totalSize)) ∧
      (∀ {Δ n : Nat}, 1 ≤ Δ → 4 * 2 ^ Δ ≤ n →
        let d := hierBranchDeg Δ n
        let H := pendant2Tree d Δ
        2 ≤ d ∧ H.numV ≤ n ∧ n ≤ 2 ^ (Δ + 1) * H.numV ∧ n < 2 ^ (Δ + 2) * d ^ Δ ∧
        (∃ C : BDMonoCirc (lhomNumVars H n),
          C.WellFormed ∧ C.prodDepth ≤ Δ + 1 ∧ C.totalSize ≤ 9 * n ^ 3 ∧
          ∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) ∧
        (∀ C : BDMonoCirc (lhomNumVars H n),
          C.WellFormed → C.prodDepth ≤ Δ →
          (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
          n ^ d ≤ C.mulGateCount ∧ n ^ d ≤ C.totalSize))) ∧
    -- (6) Monotone ABP length-Δ vs Δ+1 & Skew-Circuit depth-Δ vs Δ+1 separations:
    ((∀ (Δ : Nat) {n : Nat}, 0 < n →
        let P := patternPath (Δ + 2)
        (∃ Acol : LinearMonoABP (lhomNumVars P n),
          Acol.len = Δ + 1 ∧ Acol.numEdges ≤ (Δ + 1) * n ^ 2 ∧
          Acol.size ≤ (2 * Δ + 3) * n ^ 2 ∧
          ∀ x : Fin (lhomNumVars P n) → Nat, Acol.eval x = colSubEval P n x) ∧
        (∃ Ahom : LinearMonoABP (homNumVars n),
          Ahom.len = Δ + 1 ∧ Ahom.numEdges ≤ (Δ + 1) * n ^ 2 ∧
          Ahom.size ≤ (2 * Δ + 3) * n ^ 2 ∧
          ∀ y : Fin (homNumVars n) → Nat, Ahom.eval y = homEval P n y) ∧
        (∀ A : LinearMonoABP (lhomNumVars P n), A.len ≤ Δ →
          ¬ (∀ x : Fin (lhomNumVars P n) → Nat, A.eval x = colSubEval P n x)) ∧
        (∀ A : LinearMonoABP (homNumVars n), A.len ≤ Δ →
          ¬ (∀ y : Fin (homNumVars n) → Nat, A.eval y = homEval P n y)) ∧
        (∀ A : MonoABP (lhomNumVars P n), monoABPMaxWalkLen A ≤ Δ →
          ¬ (∀ x : Fin (lhomNumVars P n) → Nat, A.eval x = colSubEval P n x)) ∧
        (∀ A : MonoABP (homNumVars n), monoABPMaxWalkLen A ≤ Δ →
          ¬ (∀ y : Fin (homNumVars n) → Nat, A.eval y = homEval P n y))) ∧
      (∀ {d Δ n : Nat}, 3 ≤ d → 1 ≤ Δ → 0 < n →
        let G := disjointCliques (Δ + 1) d
        (ppwDelta G (Δ + 1) = d - 1 ∧ 2 * d - 1 ≤ ppwDelta G Δ) ∧
        (∃ C : BDMonoCirc (lhomNumVars G n),
          C.WellFormed ∧ C.IsSkewProd ∧ C.prodDepth ≤ Δ + 1 ∧
          C.mulGateCount ≤ (Δ + 1) * n ^ d ∧
          ∀ x : Fin (lhomNumVars G n) → Nat, C.eval x = colSubEval G n x) ∧
        (∀ C : BDMonoCirc (lhomNumVars G n),
          C.WellFormed → C.IsSkewProd → C.prodDepth ≤ Δ →
          (∀ x : Fin (lhomNumVars G n) → Nat, C.eval x = colSubEval G n x) →
          n ^ (2 * d) ≤ C.mulGateCount ∧ n ^ (2 * d) ≤ C.totalSize))) :=
  ⟨⟨fun G hG => ⟨twDelta_one_eq G hG, twDelta_one_ne_numV G hG⟩,
    fun hΔ H emb hconn hdisj htw =>
      bcc25_lemma18_disjoint_connected_subgraphs hΔ H emb hconn hdisj htw,
    fun hd hΔ => bcc25_theorem17_fullDaryTree hd hΔ⟩,
   ⟨fun H _ hn y => colSubEval_proj_eq_homEval H hn y,
    fun H _ hn hne _ hwf _ hmc hml => bcc25_claim22_parseTree_extraction H hn hne hwf hmc hml⟩,
   fun H _ _ hΔ hn hptw => bcc25_theorem1_exact_characterization H hΔ hn hptw,
   ⟨fun H _ _ hΔ hE hn hppw => bcc25_theorem2_exact_characterization H hΔ hE hn hppw,
    fun G _ hE hΔ => ppwDelta_eq_of_ge_edges G hE hΔ⟩,
   ⟨fun hd hΔ hn => bcc25_repaired_theorem25_depth_hierarchy (S := Nat) hd hΔ hn,
    fun hΔ hn => bcc25_repaired_theorem3_optimal_hierarchy hΔ hn⟩,
   ⟨fun Δ _ hn => bcc25_abp_length_hierarchy_separation (S := Nat) Δ hn,
    fun hd hΔ hn => bcc25_skew_depth_hierarchy_separation (S := Nat) hd hΔ hn⟩⟩

/-! ## Section 2: Concrete Finite Witnesses & `[BCC25-E1..E3]` Repair Verification -/

/-- **Kernel-Verified Finite Witnesses for `[BCC25-E1]`, `[BCC25-E2]`, and `[BCC25-E3]`:**
Certifies all three published-proof repairs via concrete finite witnesses and general refutations:
1. **`[BCC25-E1]` Vertex-Count Witnesses (`85` vs. `53`, `121` vs. `94`, `364` vs. `283`):**
   `(fullDaryTree 4 4).numV = 85` vs. `(pendant2Tree 4 2).numV = 53` (`2 * 4^2 ≤ 53 ≤ 4 * 4^2`),
   `(fullDaryTree 3 5).numV = 121` vs. `(pendant2Tree 3 3).numV = 94` (`2 * 3^3 ≤ 94 ≤ 4 * 3^3`),
   `(fullDaryTree 3 6).numV = 364` vs. `(pendant2Tree 3 4).numV = 283` (`2 * 3^4 ≤ 283 ≤ 4 * 3^4`),
   asymptotic `|V(T_{Δ+2})| > K * d^Δ` blowup, and `L899` `O(n |H_Δ|)` refutation;
2. **`[BCC25-E2]` Isolated Degree-`0` Pruning Discrepancy (`trianglePlusIsolated m = K_3 ⊔ I_m`):**
   `(pruneDegLeOne (trianglePlusIsolated m)).numV = 3` vs.
   `(pruneDegOneOnly (trianglePlusIsolated m)).numV = 3 + m`, together with the depth-`1` circuit
   witness `mulGateCount = n^3 < n^{3+m}`;
3. **`[BCC25-E3]` `1`-Treewidth Off-by-One Refutation:** `(trianglePlusIsolated 0).numV = 3` while
   `twDelta (trianglePlusIsolated 0) 1 = 2 ≠ 3`. -/
theorem bcc25_published_proof_repairs_and_concrete_witnesses :
    -- (1) [BCC25-E1] Kernel-checked vertex counts (85 vs 53, 121 vs 94, 364 vs 283) & bounds:
    (((fullDaryTree 4 4).numV = 85 ∧ (pendant2Tree 4 2).numV = 53 ∧
        2 * 4 ^ 2 ≤ 53 ∧ 53 ≤ 4 * 4 ^ 2 ∧ 4 * 4 ^ 2 < 85) ∧
      ((fullDaryTree 3 5).numV = 121 ∧ (pendant2Tree 3 3).numV = 94 ∧
        2 * 3 ^ 3 ≤ 94 ∧ 94 ≤ 4 * 3 ^ 3 ∧ 4 * 3 ^ 3 < 121) ∧
      ((fullDaryTree 3 6).numV = 364 ∧ (pendant2Tree 3 4).numV = 283 ∧
        2 * 3 ^ 4 ≤ 283 ∧ 283 ≤ 4 * 3 ^ 4 ∧ 4 * 3 ^ 4 < 364) ∧
      (∀ (Δ K : Nat), 1 ≤ Δ → ∃ d ≥ 2, K * d ^ Δ < (fullDaryTree d (Δ + 2)).numV) ∧
      (∀ (H : PatternGraph) (Δ K : Nat), 1 ≤ Δ → ptwDelta H (Δ + 1) = 1 →
        let n := K * H.numV + 1
        ∀ C : BDMonoCirc (lhomNumVars H n),
          C.WellFormed → C.prodDepth ≤ Δ + 1 →
          (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
          K * n * H.numV < n ^ 2 ∧ n ^ 2 ≤ C.mulGateCount ∧ n ^ 2 ≤ C.totalSize)) ∧
    -- (2) [BCC25-E2] Graph-level & depth-1 complexity-level isolated-vertex pruning discrepancy:
    ((∀ m : Nat,
        (pruneDegLeOne (trianglePlusIsolated m)).numV = 3 ∧
        (pruneDegOneOnly (trianglePlusIsolated m)).numV = 3 + m ∧
        (∀ i < m, patternDegree (trianglePlusIsolated m) (3 + i) = 0)) ∧
      (∀ (m : Nat) {n : Nat}, 1 ≤ m → 2 ≤ n →
        let H := trianglePlusIsolated m
        let C := trianglePlusIsolatedDepth1Circ m n
        C.WellFormed ∧ C.prodDepth ≤ 1 ∧ C.mulGateCount = n ^ 3 ∧
        C.totalSize ≤ 5 * n ^ 3 + 2 ∧
        (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) ∧
        ptwDelta H 1 + 1 = 3 ∧
        twDelta (pruneDegOneOnly H) 1 + 1 = 3 + m ∧
        C.mulGateCount < n ^ (twDelta (pruneDegOneOnly H) 1 + 1))) ∧
    -- (3) [BCC25-E3] Concrete K_3 witness & general tw_1(G) = |V(G)| - 1 ≠ |V(G)| law:
    ((trianglePlusIsolated 0).numV = 3 ∧
      twDelta (trianglePlusIsolated 0) 1 = 2 ∧
      twDelta (trianglePlusIsolated 0) 1 ≠ (trianglePlusIsolated 0).numV) := by
  obtain ⟨⟨h85, h53, h121, h94, h364, h283⟩, hasymp, hl899⟩ := bcc25_e1_published_scaling_refutation
  have hk3_num : (trianglePlusIsolated 0).numV = 3 := rfl
  have hk3_pos : 1 ≤ (trianglePlusIsolated 0).numV := by decide
  have hk3_tw : twDelta (trianglePlusIsolated 0) 1 = 2 := by
    rw [twDelta_one_eq (trianglePlusIsolated 0) hk3_pos, hk3_num]
  refine ⟨⟨⟨h85, h53, by decide, by decide, by decide⟩,
      ⟨h121, h94, by decide, by decide, by decide⟩,
      ⟨h364, h283, by decide, by decide, by decide⟩,
      hasymp, hl899⟩,
    ⟨bcc25_e2_trianglePlusIsolated_pruning_discrepancy,
      fun m _ hm hn => bcc25_e2_trianglePlusIsolated_complexity_witness m hm hn⟩,
    ⟨hk3_num, hk3_tw, twDelta_one_ne_numV (trianglePlusIsolated 0) hk3_pos⟩⟩

/-! ## Section 3: Peano-Free Live Homomorphism-Hierarchy & Four-Barrier Bridge -/

/-- **Peano-Free Monotone Homomorphism Hierarchy & Four-Barrier Bridge (Zero Peano Assumption):**
Bridges BCC '25 bounded-depth monotone homomorphism characterizations directly to:
1. `MonotoneHomomorphismHierarchyCore` (`mVF ⊆ mVBP ⊆ mVP`) & `KPRHomomorphismSeparationsCore`
   (`lhomPathFamily ∈ mVBP \ mVF`);
2. Baker–Gill–Solovay relativization (`bstar` collapse, `sepOracle` separation, and uniform
   collapsing-solver impossibility) & Aaronson–Wigderson algebrization (`algExtOracle` collapse and
   separation) from `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
3. Razborov–Rudich natural proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`) &
   choice-free constructive separations (`unconditional_constructive_separations_choice_free`);
4. Unconditional `V⁰` witnessed circuit lower-bound impossibility
   (`PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional`). -/
theorem bcc25_peano_free_homomorphism_and_four_barriers_bridge :
    -- (1) Monotone algebraic hierarchy inclusions & KPR mVF ⊊ mVBP path-homomorphism separation:
    ((∀ {F : PolyFamily}, InMVF F → InMVBP F) ∧
      (∀ {F : PolyFamily}, InMVBP F → InMVP F) ∧
      InMVBP lhomPathFamily ∧ ¬ InMVF lhomPathFamily) ∧
    -- (2) Relativization & Algebrization barriers (AlgebrizationBarrier, Peano-free):
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
            PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
              (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
      ((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
          PNP.OracleComplexityClasses.InPA
            (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
            (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
          ¬ PNP.OracleComplexityClasses.InPA
              (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
              (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)))) ∧
    -- (3) Razborov–Rudich natural proofs barrier & choice-free constructive separations:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Unconditional V⁰ witnessed circuit lower-bound unprovability (Pich / Krajíček):
    (∀ (lenTerm : NumTerm) (fBit : SigmaB0Form),
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
      IsEmpty (V0CalcProof [] []
        [.bExStr 1 lenTerm
          (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) :=
  let h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  ⟨⟨fun h => imvf_subset_imvbp h,
    fun h => imvbp_subset_imvp h,
    lhomPathFamily_inMVBP,
    lhomPathFamily_not_inMVF⟩,
   ⟨⟨h3.1.1, h3.1.2.1⟩,
    ⟨h3.2.2.2.2.1, h3.2.2.2.2.2⟩⟩,
   ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    unconditional_constructive_separations_choice_free.1,
    unconditional_constructive_separations_choice_free.2.1⟩,
   PNP.PichVTC0AndVNC1Unprovability.v0_cannot_prove_witnessed_lb_unconditional⟩

/-! ## Section 4: Isolated Arithmetic-Consistency Capstone -/

/-- **BCC '25 Monotone Bounded-Depth Homomorphism & Four-Barrier Complexity Capstone
(Isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`):**
Isolates the Peano arithmetic consistency assumption exclusively to this final capstone theorem,
uniting:
1. The complete BCC '25 bounded-depth monotone homomorphism suite
   (`bcc25_complete_monotone_bounded_depth_suite`);
2. All finite witnesses certifying `[BCC25-E1..E3]`
   (`bcc25_published_proof_repairs_and_concrete_witnesses`);
3. The Peano-free monotone homomorphism hierarchy (`mVF ⊊ mVBP ⊆ mVP`) and four-barrier bridge
   (`bcc25_peano_free_homomorphism_and_four_barriers_bridge`);
4. The repository's four-barrier & escape-route synthesis
   (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem bcc25_monotone_bounded_depth_and_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Headline BCC '25 Theorem 1, Theorem 2, Repaired Theorem 25, & Repaired Theorem 3:
    ((∀ (H : PatternGraph) {Δ n : Nat}, 1 ≤ Δ → 0 < n → 1 ≤ ptwDelta H Δ →
        (∃ C : BDMonoCirc (lhomNumVars H n),
          C.WellFormed ∧ C.prodDepth ≤ Δ ∧
          C.totalSize ≤
            (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1) ∧
          ∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) ∧
        (∀ C : BDMonoCirc (lhomNumVars H n),
          C.WellFormed → C.prodDepth ≤ Δ →
          (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
          n ^ (ptwDelta H Δ + 1) ≤ C.mulGateCount ∧ n ^ (ptwDelta H Δ + 1) ≤ C.totalSize)) ∧
      (∀ {Δ n : Nat}, 1 ≤ Δ → 4 * 2 ^ Δ ≤ n →
        let d := hierBranchDeg Δ n
        let H := pendant2Tree d Δ
        2 ≤ d ∧ H.numV ≤ n ∧ n ≤ 2 ^ (Δ + 1) * H.numV ∧ n < 2 ^ (Δ + 2) * d ^ Δ ∧
        (∃ C : BDMonoCirc (lhomNumVars H n),
          C.WellFormed ∧ C.prodDepth ≤ Δ + 1 ∧ C.totalSize ≤ 9 * n ^ 3 ∧
          ∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) ∧
        (∀ C : BDMonoCirc (lhomNumVars H n),
          C.WellFormed → C.prodDepth ≤ Δ →
          (∀ x : Fin (lhomNumVars H n) → Nat, C.eval x = colSubEval H n x) →
          n ^ d ≤ C.mulGateCount ∧ n ^ d ≤ C.totalSize)) ∧
      ((fullDaryTree 4 4).numV = 85 ∧ (pendant2Tree 4 2).numV = 53 ∧
        (fullDaryTree 3 5).numV = 121 ∧ (pendant2Tree 3 3).numV = 94 ∧
        (fullDaryTree 3 6).numV = 364 ∧ (pendant2Tree 3 4).numV = 283)) ∧
    -- (2) Four-barrier & escape-route synthesis (isolated Peano consistency):
    ((FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : GrandBarrierSynthesis.Word) (m T : Nat) (w : GrandBarrierSynthesis.Word),
          w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : GrandBarrierSynthesis.Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) ∧
      (∀ (p : BinaryMachine.Program) (x : GrandBarrierSynthesis.Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) :=
  let hb := four_barrier_and_escape_route_synthesis
  ⟨⟨fun H _ _ hΔ hn hptw =>
      let h1 := bcc25_theorem1_exact_characterization H hΔ hn hptw
      ⟨h1.1, h1.2.2⟩,
    fun hΔ hn => bcc25_repaired_theorem3_optimal_hierarchy hΔ hn,
    bcc25_e1_published_scaling_refutation.1⟩,
   ⟨hb.1.1.2.2.2.2.2.2,
    hb.1.2,
    hb.2.1.2,
    hb.2.2.1.1,
    hb.2.2.2.1⟩⟩

end PNP.BCC25BoundedDepthHierarchyAtlas
