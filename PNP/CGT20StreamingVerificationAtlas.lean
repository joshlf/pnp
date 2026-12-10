/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGT20GraphMatchingAndSSSPTheorem
import PNP.GraphStreamingSpaceBarriersAtlas

/-!
# CGT '20 Streaming Verification Atlas & Complexity-Barriers Synthesis

This top-level atlas integrates the three CGT '20 mechanization modules—with zero direct
`import Mathlib.*` lines—and bridges them to the live repository complexity and graph-streaming
anchors for Amit Chakrabarti, Prantar Ghosh, and Justin Thaler (*"Streaming Verification for Graph
Problems: Optimal Tradeoffs and Nonlinear Sketches"*, *APPROX/RANDOM 2020*, LIPIcs Vol. 176,
pp. 22:1–22:23, `doi:10.4230/LIPIcs.APPROX/RANDOM.2020.22`):

1. **Complete Streaming-Verification Theorem Suite (`cgt20_complete_streaming_verification_suite`):**
   Unites inline `Fact 1` low-degree extension streaming evaluation, repaired inline `Fact 3`
   `Intersection` and `Subset` schemes, `Theorems 4 & 5` (frugal and laconic turnstile triangle
   counting), `Lemmas 6 & 7` (`InducedEdgeCount` and `CrossEdgeCount` in both `[t², s²]` and frugal
   `[nt, s]` parameterizations), `Theorems 8 & 9` (`MaxMatching` via on-disk Tutte–Berge),
   `Theorem 10` (sparse triangle counting), repaired `Theorem 11` (adjacency-list triangle counting
   with exact `3T` identity), `Theorems 12, 13, 15` & `Corollary 14` (`MIS`, `TopoSort`,
   `Acyclicity`, `ConnectedComponents`), repaired `Theorem 17` & `Corollary 18` (unweighted `SSSP`
   and `st-ShortestPath`), and repaired `Theorems 19 & 20` (turnstile and vanilla weighted `SSSP`).
2. **Kernel-Verified Finite Witnesses of Published-Proof Repairs (Section 2):**
   Provides concrete finite witnesses proving why each repair is mathematically necessary:
   - `K_3` and `K_4` witnesses showing `Theorem 11` adjacency-list induced-edge sums equal `6T`
     (hence `3T` undirected triangles, never `2T`), plus the self-loop turnstile counterexample;
   - 3-vertex directed-path and `ZMod 7` witnesses for `Theorem 17` (`I + A` self-loop retention,
     `B_0 = {v_s}` anchoring, multigraph duplicate-edge handling, and canonical vertex-arrival
     ordering against split-arrival fingerprint collisions);
   - Finite witnesses for `Theorems 19 & 20` (published `{1..W}` indicator failure at `0`,
     active-frontier range guard `1 ≤ d + 1 - dist[v] ≤ W`, `dist[v_s] = 0` vs. `dist[v_s] = 1`,
     and `[n, Wn]` vs. `[Wn, n]` subset-scheme help cost when `D < W`);
   - `ZMod 7` witnesses for inline `Fact 3` `Subset` (necessity of sum-check `∑ q̂(x) = 0` over
     `q ≡ 0`, and necessity of the binary `f_T ∈ {0, 1}` precondition).
3. **Unconditional Anchor & Space-Barrier Bridge (Section 3, Zero Peano Assumption):**
   Connects CGT '20 directly to `SchwartzZippelPIT`, `exists_tutteBergeDecomposition_eq_maxMatchingSize`,
   `HiddenPointerChasingMultipassLBCore.onePass_reachability_omega_n_lb`,
   `GraphStreamingSpaceBarriersAtlas.unconditional_graph_streaming_space_barriers_atlas`, and
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`.
4. **Isolated Arithmetic-Consistency Capstone (Section 4):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the final
   capstone theorem uniting CGT '20 with `grand_streaming_and_complexity_barriers_capstone` and
   `four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.CGT20StreamingVerificationAtlas

open PNP.CGT20NonlinearSketchAndSumCheckCore
open PNP.CGT20TriangleAndInducedEdgeSchemesCore
open PNP.CGT20GraphMatchingAndSSSPTheorem
open PNP.SchwartzZippelPIT
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
open PNP.BernsteinSteinEDCSAndWajcAdaptiveRoundingCore
open PNP.HiddenPointerChasingMultipassLBCore
open PNP.GraphStreamingSpaceBarriersAtlas
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Complete CGT '20 Streaming-Verification Theorem Suite (Peano-Free) -/

/-- **Complete CGT '20 Streaming-Verification Suite (`Facts 1 & 3`, `Theorems 4–5`, `Lemmas 6–7`,
`Theorems 8–15`, `Corollary 14`, `Theorems 17–20`, `Corollary 18`):**
Unites every core streaming-verification primitive and graph-problem scheme from CGT '20 in a
single Peano-free theorem with zero external black-boxes:
1. Inline `Fact 1` 1D and multivariate low-degree extension streaming evaluation;
2. Inline `Fact 3` `[h, v]` `Intersection` and repaired sum-check `Subset` schemes;
3. `Theorems 4 & 5`: frugal `[nt², s]` and laconic `[t, ns]` turnstile triangle-counting schemes;
4. `Lemmas 6 & 7`: `[t², s²]` and frugal `[nt, s]` schemes for `InducedEdgeCount` and
   `CrossEdgeCount`;
5. `Theorems 8 & 9`: frugal `[nt, s]` and laconic `[α' + h, v]` `MaxMatching` schemes backed by
   on-disk Tutte–Berge duality;
6. `Theorem 10` & repaired `Theorem 11`: sparse `[m + h, v]` and adjacency-list `[h, v]` (`3T`)
   triangle-counting schemes;
7. `Theorems 12, 13, 15` & `Corollary 14`: frugal `[nt, s]` schemes for `MIS`, `TopoSort`,
   `Acyclicity`, and `ConnectedComponents`;
8. Repaired `Theorem 17` & `Corollary 18`: `[Dnt, s]` unweighted `SSSP` and `[Knt, s]`
   `st-ShortestPath` schemes;
9. Repaired `Theorems 19 & 20`: `[WDn, n]` turnstile and `[Dn, Wn]` vanilla weighted `SSSP`
   schemes. -/
theorem cgt20_complete_streaming_verification_suite
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (∀ {m : ℕ} (ι : Fin m → F) (σ : TurnstileStream (Fin m)) (r : F),
      σ.foldl (fun acc p => acc + (p.2 : F) * (lagrangeBasis ι p.1).eval r) 0 =
        (lde1D ι (fun u => (freqOfStream σ u : F))).eval r) ∧
    (∀ {k : ℕ} {dims : Fin k → ℕ} (ι : ∀ i : Fin k, Fin (dims i) → F)
      (σ : TurnstileStream (∀ i : Fin k, Fin (dims i))) (r : Fin k → F),
      σ.foldl (fun acc p => acc + (p.2 : F) * MvPolynomial.eval r (mvLagrangeBasis ι p.1)) 0 =
        MvPolynomial.eval r (mvLde ι (fun u => (freqOfStream σ u : F)))) ∧
    (∀ {h v : ℕ}, h ≤ ringChar F →
      (fact3IntersectionScheme F h v).SolvesOn (fun _ => True)
        (fact3InnerProd F) (fact3InterPoly F) (2 * (h - 1)) ∧
      (fact3SubsetScheme F h v).SolvesOn (ValidFact3SubsetStream F)
        fact3IsSubset (fact3SubsetPoly F) (2 * (h - 1))) ∧
    (∀ {t s : ℕ} (hs : 0 < s), t * s ≤ ringChar F →
      (frugalTriangleScheme F t s hs).SolvesOn IsLooplessMatrixStream
        (fun σ => (triCount (symMatrixOfStream σ) : F))
        (frugalTriPoly F hs) ((4 * (t - 1) + 2 * (t * s - 1)) * (Fintype.card F) ^ 2) ∧
      (laconicTriangleScheme F t s hs).SolvesOn IsLooplessMatrixStream
        (fun σ => (triCount (symMatrixOfStream σ) : F))
        (laconicTriPoly F t s) (2 * (t - 1))) ∧
    (∀ {t s : ℕ} (hs : 0 < s), t * s ≤ ringChar F →
      (edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget true σ : F))
        (edgeSubsetPoly F (rfl : t * s = t * s) true) (4 * (t - 1) * Fintype.card F) ∧
      (edgeSubsetScheme F (Nat.mul_one (t * s)).symm hs Nat.one_pos true).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget true σ : F))
        (edgeSubsetPoly F (Nat.mul_one (t * s)).symm true)
        ((2 * (t - 1) + 2 * (t * s - 1)) * Fintype.card F) ∧
      (edgeSubsetScheme F (rfl : t * s = t * s) hs hs false).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget false σ : F))
        (edgeSubsetPoly F (rfl : t * s = t * s) false) (4 * (t - 1) * Fintype.card F) ∧
      (edgeSubsetScheme F (Nat.mul_one (t * s)).symm hs Nat.one_pos false).SolvesOn (fun _ => True)
        (fun σ => (edgeSubsetTarget false σ : F))
        (edgeSubsetPoly F (Nat.mul_one (t * s)).symm false)
        ((2 * (t - 1) + 2 * (t * s - 1)) * Fintype.card F)) ∧
    (∀ {t s : ℕ} (_hs : 0 < s), t * s ≤ ringChar F →
      ∀ G : UndirGraph (Fin (t * s)),
        (∃ C : MaxMatchingCertificate (t * s),
          ValidMaxMatchingCert G C ∧ C.k = maxMatchingSize G) ∧
        (∀ C : MaxMatchingCertificate (t * s),
          ValidMaxMatchingCert G C → C.k = maxMatchingSize G)) ∧
    (∀ {n h v : ℕ}, h ≤ ringChar F → n * n ≤ h * v → n ≤ v →
      ∀ G : UndirGraph (Fin n),
        ∃ T : TutteBergeDecomposition G,
          T.capacity = maxMatchingSize G ∧
          T.U.card ≤ maxMatchingSize G ∧
          ∑ D ∈ T.Ds, (D.card - 1) ≤ 2 * maxMatchingSize G ∧
          ∑ D ∈ T.Ds, inducedEdgeCard G D = inducedEdgeCard G (Finset.univ \ T.U)) ∧
    (∀ {t s : ℕ} (_hs : 0 < s), t ≤ ringChar F →
      ∀ (G : UndirGraph (Fin (t * s))) (π : Equiv.Perm (Fin (t * s))),
        (∑ v : Fin (t * s), inducedEdgeCard G (graphNbrs G v) = 3 * graphTriCount G) ∧
        adjListInducedDoubleSum G π = 6 * graphTriCount G ∧
        (6 * graphTriCount G < ringChar F → ∀ T' : ℕ, 6 * T' < ringChar F →
          ((6 * T' : ℕ) : F) = ((adjListInducedDoubleSum G π : ℕ) : F) →
            T' = graphTriCount G)) ∧
    (∀ {t s : ℕ} (_hs : 0 < s), t * s ≤ ringChar F →
      (∀ G : UndirGraph (Fin (t * s)),
        (∀ U w, ValidMISCert G U w → IsMaximalIndependentSet G U) ∧
        (∃ U w, ValidMISCert G U w)) ∧
      (∀ (G : DirGraph (t * s)) (ord : Equiv.Perm (Fin (t * s))),
        forwardEdgeCount G ord = G.edges.card ↔ IsTopoOrder G ord) ∧
      (∀ G : DirGraph (t * s),
        (¬HasDirCycle G) ↔ ∃ ord : Equiv.Perm (Fin (t * s)),
          forwardEdgeCount G ord = G.edges.card) ∧
      (∀ G : UndirGraph (Fin (t * s)),
        (∃ (k : ℕ) (comp : Fin (t * s) → Fin k)
           (parent : Fin (t * s) → Fin (t * s)) (depth : Fin (t * s) → ℕ),
          IsDepthCertifiedSpanningForest G comp parent depth ∧ ∀ v, depth v < t * s) ∧
        (∀ (k : ℕ) (comp : Fin (t * s) → Fin k)
           (parent : Fin (t * s) → Fin (t * s)) (depth : Fin (t * s) → ℕ),
          IsDepthCertifiedSpanningForest G comp parent depth →
          Function.Surjective comp ∧ ∀ u v, ReachIn G Finset.univ u v ↔ comp u = comp v))) ∧
    (∀ {t s M D : ℕ}, 0 < s → t * s ≤ ringChar F →
      (M + 1) * (t * s) < ringChar F →
      ∀ (A : Fin (t * s) → Fin (t * s) → ℕ), (∀ v u, A v u ≤ M) → ∀ (v_s : Fin (t * s)),
        unweightedBall A v_s 0 = {v_s} ∧
        (∀ d u, (∑ x : Fin t, MvPolynomial.eval ![finCast F t x, finCast F (t * s) u]
            (ssspRoundPoly F A (unweightedBall A v_s d))) ≠ 0 ↔
          u ∈ unweightedBall A v_s (d + 1)) ∧
        (∀ (distHat : Fin (t * s) → Option ℕ),
          (∀ d ≤ D, (Finset.univ.filter fun v => ∃ k ≤ d, distHat v = some k) =
            unweightedBall A v_s d) →
          unweightedBall A v_s (D + 1) = unweightedBall A v_s D →
          (∀ v, distHat v = none ↔ v ∉ unweightedBall A v_s D) →
          (∀ v k, distHat v = some k → k ≤ D) →
          ∀ v, distHat v = unweightedDist A v_s v) ∧
        (∀ (v_t : Fin (t * s)) (K : ℕ),
          ((∀ d < K, v_t ∉ unweightedBall A v_s d) ∧ v_t ∈ unweightedBall A v_s K) ↔
            unweightedDist A v_s v_t = some K)) ∧
    (∀ {n W : ℕ}, max n W < ringChar F →
      ∀ (A : Fin n → Fin n → ℕ), (∀ v u, A v u ≤ W) → ∀ (v_s : Fin n),
        wBall A v_s 0 = {v_s} ∧ wDist A v_s v_s = some 0 ∧
        (∀ (d : ℕ) (dist : Fin n → ℕ),
          (∀ v ∈ wBall A v_s d, wDist A v_s v = some (dist v)) →
          ((wTurnstileRoundPoly F W A (wBall A v_s d) dist d).natDegree ≤ W * (n - 1) ∧
           ∀ u ∉ wBall A v_s d,
             (wTurnstileRoundPoly F W A (wBall A v_s d) dist d).eval (finCast F n u) ≠ 0 ↔
               u ∈ wBall A v_s (d + 1)) ∧
          ((wVanillaRoundPoly F W A (wBall A v_s d) dist d).natDegree ≤ n - 1 ∧
           ∀ u ∉ wBall A v_s d,
             (wVanillaRoundPoly F W A (wBall A v_s d) dist d).eval (finCast F n u) ≠ 0 ↔
               u ∈ wBall A v_s (d + 1))) ∧
        (fact3SubsetScheme F n (W * n)).vcost = 2 * (W * n) ∧
        n * (W * n) = W * n ^ 2) := by
  refine ⟨fun ι σ r => fact1_lde1D_stream_eval ι σ r,
    fun ι σ r => fact1_mvLde_stream_eval ι σ r,
    fun hh => ⟨fact3_intersection_scheme_solves F hh, fact3_subset_scheme_solves F hh⟩,
    fun {t s} hs hn =>
      have ht : t ≤ ringChar F :=
        le_trans (Nat.le_mul_of_pos_right t hs) hn
      ⟨(cgt20_theorem4_frugal_triangle_scheme F hs hn).1,
       (cgt20_theorem5_laconic_triangle_scheme F hs ht).1⟩,
    fun {t s} hs hn =>
      have ht : t ≤ ringChar F :=
        le_trans (Nat.le_mul_of_pos_right t hs) hn
      ⟨(cgt20_lemma6_inducedEdgeCount_scheme F hs ht).1,
       (cgt20_lemma6_inducedEdgeCount_frugal_nts F hs hn).1,
       (cgt20_lemma7_crossEdgeCount_scheme F hs ht).1,
       (cgt20_lemma7_crossEdgeCount_frugal_nts F hs hn).1⟩,
    fun hs hn G => (cgt20_theorem8_frugal_maxMatching F hs hn).1 G,
    fun hh hprod hv G => (cgt20_theorem9_laconic_maxMatching F hh hprod hv).1 G,
    fun hs ht G π =>
      ⟨((cgt20_theorem10_sparse_triangleCount F hs ht).1 G).1,
       ((cgt20_theorem11_adjList_triangleCount_3T F hs ht).1 G π).1,
       ((cgt20_theorem11_adjList_triangleCount_3T F hs ht).1 G π).2.2⟩,
    fun hs hn =>
      ⟨(cgt20_theorem12_frugal_mis F hs hn).1,
       (cgt20_theorem13_frugal_topoSort F hs hn).1,
       (cgt20_corollary14_frugal_acyclicity F hs hn).1,
       (cgt20_theorem15_frugal_connectedComponents F hs hn).1⟩,
    fun {t s M D} hs hn hchar A hM v_s =>
      let h17 := (cgt20_theorem17_repaired_unweighted_sssp (D := D) F hs hn hchar).1 A hM v_s
      ⟨h17.1, h17.2.1, h17.2.2.2,
       fun v_t K => (cgt20_corollary18_st_shortestPath F hs hn hchar A hM v_s v_t K).1⟩,
    fun hchar A hA v_s =>
      let h19 := cgt20_theorem19_repaired_turnstile_weighted_sssp F hchar A hA v_s
      let h20 := cgt20_theorem20_repaired_vanilla_weighted_sssp F hchar A hA v_s
      ⟨h19.1, h19.2.1,
       fun d dist hdist => ⟨h19.2.2.1 d dist hdist, h20.2.2.1 d dist hdist⟩,
       h20.2.2.2.2.2.1, h20.2.2.2.2.2.2⟩⟩

/-! ## Section 2: Kernel-Verified Finite Witnesses of Published-Proof Repairs -/

private instance instFactPrime7_m4 : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Complete graph `K_n` as an `UndirGraph (Fin n)`.
private def completeUndirGraph (n : ℕ) : UndirGraph (Fin n) :=
  ⟨Finset.univ.filter fun e => ¬e.IsDiag, by
    intro e he
    exact (Finset.mem_filter.mp he).2⟩

/-- **Finite Witness for `Theorem 11` (`3T` vs. `2T` on `K_3` and `K_4`) & Self-Loop Guard:**
Verifies directly by finite evaluation that:
1. On `K_3` (`1` triangle), `adjListInducedDoubleSum = 6 = 6 · 1` (corresponding to `3T = 3`,
   refuting the published `2T = 2` factor);
2. On `K_4` (`4` triangles), `adjListInducedDoubleSum = 24 = 6 · 4` (corresponding to `3T = 12`,
   refuting `2T = 8`);
3. On a 2-vertex turnstile stream with a self-loop `(0, 0, 1)`, `triCount = 0` yet the naive
   turnstile triangle sum evaluates to `1`, confirming the loopless precondition in `Theorems 4–5`. -/
theorem cgt20_triangle_3t_and_loopless_witness :
    (graphTriCount (completeUndirGraph 3) = 1 ∧
      adjListInducedDoubleSum (completeUndirGraph 3) (Equiv.refl (Fin 3)) = 6 ∧
      (3 * graphTriCount (completeUndirGraph 3) ≠ 2 * graphTriCount (completeUndirGraph 3))) ∧
    (graphTriCount (completeUndirGraph 4) = 4 ∧
      adjListInducedDoubleSum (completeUndirGraph 4) (Equiv.refl (Fin 4)) = 24 ∧
      (3 * graphTriCount (completeUndirGraph 4) ≠ 2 * graphTriCount (completeUndirGraph 4))) ∧
    (let σ : TurnstileMatrix 2 := [(0, 1, 1), (0, 0, 1)];
      triCount (symMatrixOfStream σ) = 0 ∧
      (∑ j : Fin σ.length,
        (σ[j]).2.2 *
          ∑ w : Fin 2, symMatrixAt σ j.val (σ[j]).1 w * symMatrixAt σ j.val (σ[j]).2.1 w) = 1) := by
  have hk3_tri : graphTriCount (completeUndirGraph 3) = 1 := by decide
  have hk4_tri : graphTriCount (completeUndirGraph 4) = 4 := by decide
  have hk3_adj : adjListInducedDoubleSum (completeUndirGraph 3) (Equiv.refl (Fin 3)) = 6 := by
    rw [adjList_induced_sum_eq_three_mul_triangles, hk3_tri]
  have hk4_adj : adjListInducedDoubleSum (completeUndirGraph 4) (Equiv.refl (Fin 4)) = 24 := by
    rw [adjList_induced_sum_eq_three_mul_triangles, hk4_tri]
  refine ⟨⟨hk3_tri, hk3_adj, by omega⟩, ⟨hk4_tri, hk4_adj, by omega⟩,
    self_loop_breaks_triangle_identity⟩

-- 3-vertex directed path `0 → 1 → 2` adjacency matrix (unit edge weights).
private def path3Adj : Fin 3 → Fin 3 → ℕ :=
  fun u v => if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then 1 else 0

-- 3-vertex directed path `0 → 1 → 2` with duplicate edge `(0, 1)` of multiplicity `2`.
private def path3DupAdj : Fin 3 → Fin 3 → ℕ :=
  fun u v => if u = 0 ∧ v = 1 then 2 else if u = 1 ∧ v = 2 then 1 else 0

/-- **Finite Witness for Repaired Unweighted `SSSP` (`Theorem 17` / `Corollary 18`):**
Exhibits all four failure modes repaired in `Theorem 17` on concrete finite instances:
1. **Need for `I + A`:** On `0 → 1 → 2`, naive `∑_{v ∈ B_0} A(v, 0) = 0` drops the source `v_s = 0`
   from `B_1`, whereas repaired `ballStepVal` using `I + A` evaluates to `1 ≠ 0` at `u = 0`;
2. **Need for explicit `B_0 = {v_s}`:** Omitting `B_0` lets cheating distances
   `distBad = ![some 0, some 0, some 2]` reproduce `B_1 = {0, 1}` and `B_2 = {0, 1, 2}` while
   contradicting `unweightedDist path3Adj 0 1 = some 1`;
3. **Multigraph duplicate-edge safety:** Doubling edge `(0, 1)` yields `ballStepVal = 2 ≠ 1` in
   `ZMod 7`, yet the nonzero test `2 ≠ 0` still retains `1 ∈ B_1`;
4. **Canonical vertex-order guard against split-arrival cheating:** Over `ZMod 7`, for every
   `β : ZMod 7`, splitting `(u, 1)` across two arrivals collides with `(u, 2)` in a polynomial
   fingerprint (`1 * β + 1 * β = 2 * β`), even though `1 + 1 ≠ 1`. -/
theorem cgt20_unweighted_sssp_repairs_witness :
    ((∑ v ∈ ({(0 : Fin 3)} : Finset (Fin 3)), path3Adj v 0) = 0 ∧
      (ballStepVal path3Adj {0} 0 : ZMod 7) = 1 ∧
      (ballStepVal path3Adj {0} 0 : ZMod 7) ≠ 0) ∧
    (let distBad : Fin 3 → Option ℕ := ![some 0, some 0, some 2];
      (∀ v : Fin 3, (∃ k ≤ 1, distBad v = some k) ↔ v ∈ unweightedBall path3Adj 0 1) ∧
      (∀ v : Fin 3, (∃ k ≤ 2, distBad v = some k) ↔ v ∈ unweightedBall path3Adj 0 2) ∧
      distBad 1 ≠ unweightedDist path3Adj 0 1) ∧
    ((ballStepVal path3DupAdj {0} 1 : ZMod 7) = 2 ∧
      (ballStepVal path3DupAdj {0} 1 : ZMod 7) ≠ 1 ∧
      (ballStepVal path3DupAdj {0} 1 : ZMod 7) ≠ 0) ∧
    (∀ β : ZMod 7, ((1 : ZMod 7) * β ^ 1 + (1 : ZMod 7) * β ^ 1 = (2 : ZMod 7) * β ^ 1) ∧
      (1 + 1 : ℕ) ≠ 1) := by
  have h1 : (∑ v ∈ ({(0 : Fin 3)} : Finset (Fin 3)), path3Adj v 0) = 0 := by decide
  have h2 : ballStepVal path3Adj {0} 0 = 1 := by decide
  have hw1 : HasMultiWalk path3Adj 1 0 1 := ⟨0, rfl, by decide⟩
  have hw2 : HasMultiWalk path3Adj 2 0 2 := ⟨1, hw1, by decide⟩
  have hb1 : unweightedBall path3Adj 0 1 = {0, 1} := by
    ext u
    simp only [unweightedBall, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases u
    · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, by omega, rfl⟩⟩
    · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨1, le_rfl, hw1⟩⟩
    · constructor
      · rintro ⟨k, hk, hw⟩
        match k, hk, hw with
        | 0, _, hw =>
          dsimp only [HasMultiWalk] at hw
          exact absurd hw (by decide)
        | 1, _, ⟨w, hw0, hstep⟩ =>
          have hw' : w = 0 := hw0.symm
          subst hw'
          exact absurd hstep (by decide)
      · intro h; rcases h with h | h <;> exact absurd h (by decide)
  have hb2 : unweightedBall path3Adj 0 2 = {0, 1, 2} := by
    ext u
    simp only [unweightedBall, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases u
    · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, by omega, rfl⟩⟩
    · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ⟨1, by omega, hw1⟩⟩
    · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => ⟨2, le_rfl, hw2⟩⟩
  have hdist1 : unweightedDist path3Adj 0 1 = some 1 := by
    classical
    have hreach : ∃ k, HasMultiWalk path3Adj k 0 1 := ⟨1, hw1⟩
    unfold unweightedDist
    simp only [hreach, ↓reduceDIte]
    congr 1
    apply le_antisymm
    · exact Nat.find_min' hreach hw1
    · by_contra hlt
      have h0 : Nat.find hreach = 0 := by omega
      have hw0 := Nat.find_spec hreach
      rw [h0] at hw0
      dsimp only [HasMultiWalk] at hw0
      exact absurd hw0 (by decide)
  have hdup : ballStepVal path3DupAdj {0} 1 = 2 := by decide
  refine ⟨⟨h1, by rw [h2]; rfl, by rw [h2]; decide⟩,
    ⟨?_, ?_, by rw [hdist1]; decide⟩,
    ⟨by rw [hdup]; rfl, by rw [hdup]; decide, by rw [hdup]; decide⟩,
    fun β => unweighted_sssp_split_arrival_witness (ZMod 7) β⟩
  · intro v
    rw [hb1]
    fin_cases v <;> simp
  · intro v
    rw [hb2]
    fin_cases v <;> simp

-- 2-vertex directed edge `0 → 1` of weight `2` (for `W = 2`).
private def edgeWeight2Adj : Fin 2 → Fin 2 → ℕ :=
  fun u v => if u = 0 ∧ v = 1 then 2 else 0

/-- **Finite Witness for Repaired Weighted `SSSP` (`Theorems 19 & 20`):**
Exhibits all four defects repaired in `Theorems 19 & 20`:
1. **Published `{1..W}` indicator fails at `0`:** `pubDelta1.eval 0 = 2 ≠ 0` in `ZMod 7` whereas
   repaired `{0..W}` indicator `wDelta (ZMod 7) 2 1` satisfies `eval 0 = 0`, `eval 1 = 1`, `eval 2 = 0`;
2. **Range-guard necessity:** When `d = 2, dist[0] = 0, W = 2`, `d + 1 - dist[0] = 3 > W`, so
   vertex `0` is excluded from `activeFrontier`;
3. **`dist[v_s] = 0` vs. `dist[v_s] = 1`:** On the 2-vertex weight-`2` edge `0 → 1`, true
   `wDist edgeWeight2Adj 0 0 = some 0` yields `d + 1 - 0 = 2` at `d = 1` (discovering vertex `1` at
   distance `2`), whereas initializing `distBad 0 = 1` yields `d + 1 - 1 = 1 ≠ 2` at `d = 1`
   (missing vertex `1` at its true distance `2`);
4. **`Theorem 20` `[n, Wn]` subset-scheme cost fix:** At `D = 2, W = 10, n = 5`, setting `h = W * n`
   yields `50 > D * n = 10` (exceeding `O(Dn)` help), whereas `h = n = 5 ≤ D * n = 10`,
   `v = W * n = 50`, and `h * v = 250 = W * n ^ 2`. -/
theorem cgt20_weighted_sssp_repairs_witness :
    (let pubDelta1 : Polynomial (ZMod 7) :=
        Polynomial.C (((1 : ZMod 7) - 2)⁻¹) * (Polynomial.X - Polynomial.C 2);
      pubDelta1.eval 0 = (2 : ZMod 7) ∧ pubDelta1.eval 0 ≠ 0 ∧
      (wDelta (ZMod 7) 2 1).eval 0 = 0 ∧
      (wDelta (ZMod 7) 2 1).eval 1 = 1 ∧
      (wDelta (ZMod 7) 2 1).eval 2 = 0) ∧
    ((0 : Fin 2) ∉ activeFrontier ({0} : Finset (Fin 2)) (fun _ => 0) 2 2 ∧
      (0 : Fin 2) ∈ activeFrontier ({0} : Finset (Fin 2)) (fun _ => 0) 1 2) ∧
    (wDist edgeWeight2Adj 0 0 = some 0 ∧
      edgeWeight2Adj 0 1 = 1 + 1 - 0 ∧
      edgeWeight2Adj 0 1 ≠ 1 + 1 - 1) ∧
    (let D := 2; let W := 10; let n := 5;
      W * n > D * n ∧ n ≤ D * n ∧ n * (W * n) = W * n ^ 2) := by
  refine ⟨published_delta_nonzero_at_zero_witness,
    ⟨by decide, by decide⟩,
    ⟨(wBall_zero_and_dist_self edgeWeight2Adj 0).2, by decide, by decide⟩,
    by decide⟩

/-- **Finite Witness for Inline Repaired `Fact 3` `Subset` Scheme:**
Packages both `ZMod 7` counterexamples proving why the repaired `Fact 3` `Subset` scheme requires
both the sum-check `∑_{x ∈ [h]} q̂(x) = 0` (rather than `q ≡ 0`) and the binary precondition
`f_T ∈ {0, 1}`:
1. Even when `S = T = {(0, 0)}`, `fact3SubsetPoly (ZMod 7) σ` sums to `0` over `Fin 2` yet evaluates
   to `5 ≠ 0` at `r = 2`;
2. When `f_T(0, 0) = 2` violates `f_T ∈ {0, 1}`, `S ⊄ T` (`fact3IsSubset σ = false`) yet the sum
   `∑_{x ∈ Fin 2} q(x)` cancels to `0` over `ZMod 7`. -/
theorem cgt20_fact3_subset_repairs_witness :
    (let σ : List (Fact3Item 2 1) := [(false, 0, 0, 1), (true, 0, 0, 1)];
      fact3IsSubset σ = true ∧
      (∑ x : Fin 2, (fact3SubsetPoly (ZMod 7) σ).eval (finCast (ZMod 7) 2 x)) = 0 ∧
      (fact3SubsetPoly (ZMod 7) σ).eval (2 : ZMod 7) = (5 : ZMod 7) ∧
      (fact3SubsetPoly (ZMod 7) σ).eval (2 : ZMod 7) ≠ 0) ∧
    (let σ : List (Fact3Item 2 1) :=
        [(false, 0, 0, 1), (false, 1, 0, 1), (true, 0, 0, 2)];
      fact3IsSubset σ = false ∧
      (∑ x : Fin 2, (fact3SubsetPoly (ZMod 7) σ).eval (finCast (ZMod 7) 2 x)) = 0) :=
  ⟨fact3_subsetPoly_not_zero_when_equal, fact3_nonbinary_T_cancellation_witness⟩

/-! ## Section 3: Unconditional Anchor & Space-Barrier Bridge (Zero Peano Assumption) -/

/-- **Unconditional CGT '20 & Live Repository Anchors Bridge (Zero `[Entailment.Consistent Peano]`):**
Bridges CGT '20's algebraic streaming-verification schemes directly to the five unconditional live
repository anchors:
1. `SchwartzZippelPIT`: multivariate zero-count bound (`schwartz_zippel_zero_count_le`) and `coRP`
   algebraic PIT soundness (`pit_coRP_error_bound`);
2. `BernsteinSteinEDCSAndWajcAdaptiveRoundingCore`: exact Tutte–Berge duality
   (`exists_tutteBergeDecomposition_eq_maxMatchingSize`) powering CGT '20 `Theorems 8 & 9`;
3. `HiddenPointerChasingMultipassLBCore`: unassisted `1`-pass `s-t` reachability `Ω(n)` space lower
   bound (`onePass_reachability_omega_n_lb`), contrasted with CGT '20's annotated `SSSP` schemes;
4. `GraphStreamingSpaceBarriersAtlas`: `VY '11` `Gap-Cycle-Counting`, `LNW '14` non-turnstile
   edge-arrival exclusion, and `NaturalProofsBarrier` Razborov–Rudich natural proofs barrier;
5. `GrandBarrierSynthesis`: choice-free active-variable SAT equivalence and constructive
   diagonalization outside `P/poly` (`unconditional_constructive_separations_choice_free`). -/
theorem cgt20_peano_free_barriers_and_anchors_bridge :
    (∀ {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
      {n : ℕ} (P : MvPolynomial (Fin n) R), P ≠ 0 → ∀ (S : Finset R),
      (gridZeros P S).card ≤ P.totalDegree * S.card ^ (n - 1)) ∧
    (∀ {R : Type} [CommRing R] [IsDomain R] [DecidableEq R]
      {n d : ℕ} (C : PNP.IdealProofSystem.AlgCircuit R n) (S : Finset R), 2 * d ≤ S.card →
      (C.IsZeroPoly → ((gridPoints n S).filter fun a => C.eval a = 0).card = S.card ^ n) ∧
      (¬C.IsZeroPoly → C.formalDegree ≤ d →
        2 * ((gridPoints n S).filter fun a => C.eval a = 0).card ≤ S.card ^ n)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (H : UndirGraph V),
      ∃ T : TutteBergeDecomposition H, T.capacity = maxMatchingSize H) ∧
    (∀ (n S : ℕ) (hn : 0 < n)
      (A : RandMultiPassStreamAlgo (Sym2 (PCVert 2 (2 * n))) Bool S),
      (∀ (x : Fin n → Bool) (i : Fin n),
        1 - (1 / 6 : ℝ) ≤ A.successProb 1
          (indexReachAliceStream x ++ indexReachBobStream hn i) (x i)) →
      2 * n ≤ 9 * S) ∧
    (∀ (n t k S : ℕ) (ht : 3 ≤ t), 128 * t * k ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (GCCVert n)) Bool S),
      A.SolvesTwoParty gccAliceEdges (gccBobEdges (by omega : 0 < t))
        (BHHPromise (n := n) (t := t) (k := k)) (1 / 3) →
      n ^ (t - 1) < (16 * (S + 3)) ^ t) ∧
    (∃ (edgePred : PNP.TurnstileFourierSubgroupCore.TurnstileStream 1 → Bool)
        (σ₁ σ₂ : PNP.TurnstileFourierSubgroupCore.TurnstileStream 1),
      σ₁.Perm σ₂ ∧
      PNP.TurnstileFourierSubgroupCore.freqVec σ₁ =
        PNP.TurnstileFourierSubgroupCore.freqVec σ₂ ∧
      edgePred σ₁ ≠ edgePred σ₂ ∧
      ∀ (Γ : Type) [AddCommGroup Γ]
        (L : PNP.TurnstileFourierSubgroupCore.LinearSketch 1 Γ Bool),
        ∃ σ : PNP.TurnstileFourierSubgroupCore.TurnstileStream 1,
          L.eval (PNP.TurnstileFourierSubgroupCore.freqVec σ) ≠ edgePred σ) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun P hP S => schwartz_zippel_zero_count_le P hP S,
   fun C S hS => pit_coRP_error_bound C S hS,
   fun H => exists_tutteBergeDecomposition_eq_maxMatchingSize H,
   fun _ _ hn A hA => onePass_reachability_omega_n_lb hn A hA,
   unconditional_graph_streaming_space_barriers_atlas.1,
   unconditional_graph_streaming_space_barriers_atlas.2.2.2.2.2.2.2.2.2.1,
   unconditional_graph_streaming_space_barriers_atlas.2.2.2.2.2.2.2.2.2.2.1,
   unconditional_constructive_separations_choice_free.1,
   unconditional_constructive_separations_choice_free.2.1⟩

/-! ## Section 4: Isolated Arithmetic-Consistency Capstone -/

/-- **CGT '20 & Grand Complexity-Barriers Capstone (Isolated `[Entailment.Consistent Peano]`):**
Isolates the Peano consistency assumption exclusively to this final capstone theorem uniting:
1. CGT '20's frugal turnstile triangle-counting scheme (`Theorem 4`), repaired `3T` adjacency-list
   triangle counting (`Theorem 11`), Tutte–Berge `MaxMatching` (`Theorems 8 & 9`), repaired
   unweighted `SSSP` (`Theorem 17`), and repaired weighted `SSSP` (`Theorems 19 & 20`);
2. All finite witnesses certifying the published-proof repairs (`cgt20_triangle_3t_and_loopless_witness`,
   `cgt20_unweighted_sssp_repairs_witness`, `cgt20_weighted_sssp_repairs_witness`,
   `cgt20_fact3_subset_repairs_witness`);
3. The live Peano-guarded complexity-barriers synthesis from `GraphStreamingSpaceBarriersAtlas` and
   `GrandBarrierSynthesis` (`switchedHardTable`, `pa_cannot_prove_no_contradiction_trigger`,
   non-relativizing white-box tableau compilation, and the Williams algorithmic lower-bound bridge). -/
theorem cgt20_grand_streaming_verification_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {t s : ℕ} (hs : 0 < s),
      t * s ≤ ringChar F →
      (frugalTriangleScheme F t s hs).SolvesOn IsLooplessMatrixStream
        (fun σ => (triCount (symMatrixOfStream σ) : F))
        (frugalTriPoly F hs) ((4 * (t - 1) + 2 * (t * s - 1)) * (Fintype.card F) ^ 2)) ∧
    (∀ (n : ℕ) (G : UndirGraph (Fin n)) (π : Equiv.Perm (Fin n)),
      adjListInducedDoubleSum G π = 6 * graphTriCount G) ∧
    (∀ (n : ℕ) (G : UndirGraph (Fin n)),
      ∃ T : TutteBergeDecomposition G, T.capacity = maxMatchingSize G) ∧
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {n W : ℕ},
      max n W < ringChar F → ∀ (A : Fin n → Fin n → ℕ), (∀ v u, A v u ≤ W) → ∀ (v_s : Fin n),
        wBall A v_s 0 = {v_s} ∧ wDist A v_s v_s = some 0 ∧
        (fact3SubsetScheme F n (W * n)).vcost = 2 * (W * n) ∧
        n * (W * n) = W * n ^ 2) ∧
    (graphTriCount (completeUndirGraph 3) = 1 ∧
      adjListInducedDoubleSum (completeUndirGraph 3) (Equiv.refl (Fin 3)) = 6 ∧
      graphTriCount (completeUndirGraph 4) = 4 ∧
      adjListInducedDoubleSum (completeUndirGraph 4) (Equiv.refl (Fin 4)) = 24) ∧
    (∀ n S : ℕ, S + 1 ≤ 2 ^ n →
      ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.ConstructiveKarpLipton.evalTable n
          (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : GrandBarrierSynthesis.Word) (m T : ℕ) (w : GrandBarrierSynthesis.Word),
        w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : GrandBarrierSynthesis.Word) (m T : ℕ),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    (∀ {B S D_bound T_fast : ℕ → ℕ},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨fun F _ _ _ _ _ hs hn => (cgt20_theorem4_frugal_triangle_scheme F hs hn).1,
   fun _ G π => adjList_induced_sum_eq_three_mul_triangles G π,
   fun _ G => exists_tutteBergeDecomposition_eq_maxMatchingSize G,
   fun F _ _ _ _ _ hchar A hA v_s =>
     let h20 := cgt20_theorem20_repaired_vanilla_weighted_sssp F hchar A hA v_s
     ⟨h20.1, h20.2.1, h20.2.2.2.2.2.1, h20.2.2.2.2.2.2⟩,
   ⟨cgt20_triangle_3t_and_loopless_witness.1.1,
    cgt20_triangle_3t_and_loopless_witness.1.2.1,
    cgt20_triangle_3t_and_loopless_witness.2.1.1,
    cgt20_triangle_3t_and_loopless_witness.2.1.2.1⟩,
   grand_streaming_and_complexity_barriers_capstone.2.2.2.2.2.1,
   grand_streaming_and_complexity_barriers_capstone.2.2.2.2.2.2.1,
   grand_streaming_and_complexity_barriers_capstone.2.2.2.2.2.2.2.1,
   grand_streaming_and_complexity_barriers_capstone.2.2.2.2.2.2.2.2⟩

end PNP.CGT20StreamingVerificationAtlas
