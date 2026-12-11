/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DarkKonrad20AugBiIndexCommCore
import PNP.DarkKonrad20DynamicMatchingStreamingLB
import PNP.DarkKonrad20DynamicVertexCoverStreamingLB
import PNP.LNW14LinearSketchCollapseCore
import PNP.TurnstileLinearSketchAndROBPAtlas
import PNP.DynamicMatchingVertexCoverAndEDCSAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Dynamic Simple-Graph Matching & Vertex Cover Streaming Atlas (`Dark & Konrad '20`)

This zero-direct-Mathlib synthesis module unifies the `Dark & Konrad '20` (`CCC 2020`, LIPIcs Vol. 169,
pp. 30:1–30:14, `doi:10.4230/LIPIcs.CCC.2020.30`) optimal space lower bounds and matching deterministic
upper bound for dynamic graph streams, constructed in the three companion modules:
- `PNP.DarkKonrad20AugBiIndexCommCore`: one-way communication problem `BInd_{n,k}` (`Theorem 4`:
  `Ω((n - k)^2)` bits via Shannon–Fano prefix/suffix packing onto `Fin (n - k) × Fin (n - k)`),
  weighted `ProbDist` discretization into `DBIPW.OneWayRandProtocol`, product-distribution
  concentration helpers, and concrete `decide` witness `witness_dk20_fig2_n9_k4` (`n = 9, k = 4`).
- `PNP.DarkKonrad20DynamicMatchingStreamingLB`: simple-graph dynamic streaming model
  (`IsValidSimpleGraphStream`, `IsMatchingDynApproxAlgo`), bipartite edge-stream construction
  `matchFullStream` of length `≤ 2 * n^2`, `Lemma 5` (`0.99 k / 2 ≤ μ ≤ 1.01 k / 2 + 2(n - k)` with
  repaired `k ≥ 5_000_000` and `G - F` endpoint sandwich), `Lemma 6` diagonal permutation symmetry via
  `phiSwap`, repaired `Theorem 7` (`l = 400 * ⌈C⌉` parallel runs) and `Corollary 8`
  (`3 * n^(2 - 3ε) ≤ 81_920_000 * S`, i.e., `Ω(n^{2 - 3ε})` space on `O(n^2)` simple-graph streams),
  alongside counterexamples `[DK20-E4]` (`dk20_e4_equality_reset_counterexample`) and `[DK20-E5]`
  (`dk20_e5_l100_chernoff_shortfall_witness`).
- `PNP.DarkKonrad20DynamicVertexCoverStreamingLB`: `IsVCDynApproxAlgo`, `Lemma 9`
  (`τ(G(A') - E_S) ≤ 2(n - k) + 1`), `Lemma 10` (zero-diagonal endpoint cover bound via `phiSwap`),
  `Theorem 11` (`40`-run reduction to `BInd_{n,k}` with error `≤ 3 / 10 < 1 / 3`), `Corollary 12`
  (`3 * n^(2 - 2ε) ≤ 297_011_200 * S`, i.e., `Ω(n^{2 - 2ε})` space), and `[DK20-E6]` `Theorem 13`
  deterministic `O(n^{2 - 2ε} log n)` algorithm maintaining all `m(m + 1) / 2` intra- and cross-block
  counters (`dk20_e6_four_vertex_intra_block_counterexample`, `contractedPairIdx_card`,
  `dk20_theorem13_det_vc_upper_bound`), matching `Corollary 12` up to an `O(log n)` factor.

## Prior-Art Credit & Cross-Paper Landscape

- Existing external Lean formalizations in `cslib-frontier` cover static turnstile frequency
  estimators (`AMS`, `CountSketch`, `DistinctElements`, `FkEstimator`) rather than dynamic graph
  matching/vertex cover (`O(n^2)` simple-graph streams) or Augmented Bi-Index `BInd_{n,k}`.
- Within `PNP.*`, this atlas bridges Dark & Konrad '20 to:
  1. `PNP.LNW14LinearSketchCollapseCore` & `PNP.TurnstileLinearSketchAndROBPAtlas` (`LNW '14`
     transition-semigroup linear-sketch collapse on arbitrary-length turnstile streams vs.
     `Dark & Konrad '20`'s explicit `≤ 2 * n^2`-length simple-graph stream lower bounds that evade
     the triple-exponential `LNW '14` turnstile length barrier, and non-turnstile edge-arrival
     separation);
  2. `PNP.DynamicMatchingVertexCoverAndEDCSAtlas` (update-time & ratio landscape — `Solomon '16`,
     `BHN '16/'17`, `Bernstein–Stein '15/'16` `EDCS(β, (1 - λ)β)`, `BKSW '23`, `OMv` barrier, and
     single-pass streaming chain `1 / 2 < 1 / (1 + ln 2) < 1 - 1 / e < 2 / 3` — paired with `Dark &
     Konrad '20`'s complementary dynamic **space** upper and lower bounds);
  3. `PNP.AlgebrizationBarrier`, `PNP.NaturalProofsBarrier`, `PNP.PichVTC0AndVNC1Unprovability`,
     and the strictly isolated Peano-conditional capstone `PNP.GrandBarrierSynthesis`.
-/

set_option autoImplicit false

namespace PNP.DarkKonrad20DynamicGraphStreamAtlas

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
open PNP.Solomon16LevelHierarchyMaximalMatchingCore
open PNP.TurnstileFourierSubgroupCore
open PNP.DarkKonrad20AugBiIndexCommCore
open PNP.DarkKonrad20DynamicMatchingStreamingLB
open PNP.DarkKonrad20DynamicVertexCoverStreamingLB
open PNP.LNW14LinearSketchCollapseCore
open PNP.TurnstileLinearSketchAndROBPAtlas
open PNP.DynamicMatchingVertexCoverAndEDCSAtlas
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76SimplifiedNPCompleteTheorem

/-! ## Section 1: Concrete Witnesses & Errata Validations (`Figure 2`, `[DK20-E4..E6]`) -/

/-- **Concrete Witnesses & Paper Errata Validations (`dk20_witness_and_errata_showcase`):**
Packages five self-contained concrete checks across the CCC 2020 paper:
1. **`Figure 2` (`n = 9, k = 4`) `decide` witness:** `unpackRow`/`unpackCol` maps index `l = 7` to
   `(x = 1, y = 2)` in `Fin 5 × Fin 5`, `packMatrix` recovers `fig2SampleVec 7`, `inS` excludes
   `(1, 2)` while including `(2, 2)`, and `bobReconstructSub` matches `trueBIndQuery` everywhere.
2. **`[DK20-E4]` Strict `<` vs. `≤` Reset Counterexample (`k = 200, C = 1`):** when `|M'| = 99`
   equals `0.99 * k / (2 * C) = 99`, the paper's `|M'| ≤ 0.99 k / (2 C)` condition fails by
   resetting `M = ∅`, whereas strict `< mTarget k C = 99` preserves `M'`.
3. **`[DK20-E5]` `l = 100 C` Chernoff Shortfall Witness (`C = 1`):** proves exact lower bounds
   `1 / 29 < exp(-10 / 3)`, `1 / 7 < exp(-121 / 64)`, `1 / 10 < exp(-9 / 4)`, and
   `1 / 100 < exp(-100 * klDiv (1 / 5) (1 / 10))`, demonstrating why `l = 400 * ⌈C⌉` is needed.
4. **`[DK20-E6]` `4`-Vertex Intra-Block Self-Loop Counterexample:** on `(V₀ = {0, 1}, V₁ = {2, 3})`
   with single edge `{0, 1}`, omitting self-loop counters `(V_i, V_i)` yields `∅` (not a cover),
   whereas tracking all `m(m + 1) / 2` pairs returns valid cover `{0, 1}`.
5. **Exact Contracted Block-Pair Count (`contractedPairIdx_card`):** `Fintype.card (ContractedPairIdx m) =
   m * (m + 1) / 2` for every `m : Nat`. -/
theorem dk20_witness_and_errata_showcase :
    -- (1) Figure 2 n = 9, k = 4 concrete packing/reconstruction witness:
    (unpackRow 9 4 (by decide) ⟨7, by decide⟩ = ⟨1, by decide⟩ ∧
      unpackCol 9 4 (by decide) ⟨7, by decide⟩ = ⟨2, by decide⟩ ∧
      packMatrix 9 4 fig2SampleVec ⟨1, by decide⟩ ⟨2, by decide⟩ = fig2SampleVec ⟨7, by decide⟩ ∧
      inS 9 4 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ = false ∧
      inS 9 4 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩ = true ∧
      (bobReconstructSub 9 4 (by decide) (trueSuffix fig2SampleVec ⟨7, by decide⟩)).x =
        (trueBIndQuery 9 4 (packMatrix 9 4 fig2SampleVec) ⟨1, by decide⟩ ⟨2, by decide⟩).x ∧
      (bobReconstructSub 9 4 (by decide) (trueSuffix fig2SampleVec ⟨7, by decide⟩)).y =
        (trueBIndQuery 9 4 (packMatrix 9 4 fig2SampleVec) ⟨1, by decide⟩ ⟨2, by decide⟩).y ∧
      (∀ i j : Fin 9,
        (bobReconstructSub 9 4 (by decide) (trueSuffix fig2SampleVec ⟨7, by decide⟩)).sub i j =
          (trueBIndQuery 9 4 (packMatrix 9 4 fig2SampleVec) ⟨1, by decide⟩ ⟨2, by decide⟩).sub i j)) ∧
    -- (2) [DK20-E4] Equality-reset counterexample at k = 200, C = 1, |M'| = 99:
    (((99 : Nat) : ℝ) ≤ (99 : ℝ) * ((200 : Nat) : ℝ) / (200 * (1 : ℝ)) ∧
      ¬((99 : Nat) < mTarget 200 1) ∧
      mTarget 200 1 = 99) ∧
    -- (3) [DK20-E5] l = 100 * C Chernoff/KL shortfall at C = 1:
    (((1 : ℝ) / 29 < Real.exp (-10 / 3) ∧ (1 : ℝ) / 100 < 1 / 29) ∧
      ((1 : ℝ) / 7 < Real.exp (-121 / 64) ∧ (1 : ℝ) / 50 < 1 / 7) ∧
      ((1 : ℝ) / 10 < Real.exp (-9 / 4) ∧ (1 : ℝ) / 50 < 1 / 10) ∧
      (1 : ℝ) / 100 < Real.exp (-100 * klDiv (1 / 5) (1 / 10))) ∧
    -- (4) [DK20-E6] 4-vertex intra-block counterexample & missing self-loop witness:
    (let σ : DynGraphStream (Fin 4) := [{ edge := s((0 : Fin 4), 1), isInsert := true }];
      IsValidSimpleGraphStream σ ∧
      vc4OffDiagOnly σ = ∅ ∧
      ¬(∀ e ∈ (Finset.univ.filter fun e : Sym2 (Fin 4) => streamGraphFrom (fun _ => false) σ e),
          ∃ v ∈ e, v ∈ vc4OffDiagOnly σ) ∧
      (∀ e ∈ (Finset.univ.filter fun e : Sym2 (Fin 4) => streamGraphFrom (fun _ => false) σ e),
          ∃ v ∈ e, v ∈ vc4WithSelfLoops σ) ∧
      (vc4WithSelfLoops σ).card = 2) ∧
    -- (5) Exact count m(m + 1)/2 of intra- and cross-block contracted edge counters:
    (∀ m : Nat, Fintype.card (ContractedPairIdx m) = m * (m + 1) / 2) :=
  ⟨witness_dk20_fig2_n9_k4,
   dk20_e4_equality_reset_counterexample,
   dk20_e5_l100_chernoff_shortfall_witness,
   dk20_e6_four_vertex_intra_block_counterexample,
   contractedPairIdx_card⟩

/-! ## Section 2: Main `Dark & Konrad '20` Dynamic Simple-Graph Streaming Dichotomy -/

/-- **`Dark & Konrad '20` Communication & Structural Lemma Core
(`dk20_bInd_communication_and_lemma_core`):**
Bundles the five foundational components of the `Dark & Konrad '20` dynamic graph lower bounds:
1. **`Theorem 4` (`err ≤ 1 / 20`):** `3 * (n - k)^2 ≤ 8 * π.msgBits + 8`;
2. **`Theorem 4` (`err ≤ 3 / 10`):** `3 * (n - k)^2 ≤ 1160 * π.msgBits + 8`;
3. **`Lemma 5` (`5_000_000 ≤ k < n`):** failure probability at most `1 / k^10` for
   `0.99 k / 2 ≤ μ(G(A') - E_del) ≤ 1.01 k / 2 + 2(n - k)`;
4. **`Lemma 6`:** `phiSwap` diagonal permutation symmetry sandwich relating `Pr[Ev ∧ Q = true]` to
   `(mTarget k C - 2(n - k)) * Pr[Ev]` and `mTarget k C * Pr[Ev]`;
5. **`Lemma 9` & `Lemma 10`:** deterministic upper bound `τ(G(A') - E_S) ≤ 2(n - k) + 1` and
   zero-entry cover probability bound `(0.99 k / 2) * Pr[...] ≤ C * (2(n - k) + 1) * Pr[ZeroAt0]`. -/
theorem dk20_bInd_communication_and_lemma_core :
    -- (1) Theorem 4 (err ≤ 1 / 20):
    (∀ {n k : Nat}, k < n →
      ∀ (π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool),
        SolvesBIndProbReal π (1 / 20) → 3 * (n - k) ^ 2 ≤ 8 * π.msgBits + 8) ∧
    -- (2) Theorem 4 (err ≤ 3 / 10):
    (∀ {n k : Nat}, k < n →
      ∀ (π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool),
        SolvesBIndProbReal π (3 / 10) → 3 * (n - k) ^ 2 ≤ 1160 * π.msgBits + 8) ∧
    -- (3) Lemma 5 (k ≥ 5_000_000, k < n):
    (∀ {n k : Nat}, 5_000_000 ≤ k → k < n →
      ∀ (A : BIndMatrix n) (x y : Fin (n - k)),
        open Classical in
        probEvent (unifProbDist (BIndMatrix n)) (fun X => ¬(
          (99 : ℝ) * (k : ℝ) / 200 ≤
            (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ∧
          (maxMatchingSize (unpermMatchGraph n k A X x y) : ℝ) ≤
            (101 : ℝ) * (k : ℝ) / 200 + 2 * ((n - k : Nat) : ℝ))) ≤ 1 / (k : ℝ) ^ 10) ∧
    -- (4) Lemma 6 diagonal symmetry:
    (∀ {n k S : Nat} (hk : k ≤ n)
      (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S)
      {C : ℝ}, 1 ≤ C → ∀ (A : BIndMatrix n) (x y : Fin (n - k))
      (Ev : MatchRunCoin n A_alg.Coin → Prop) [DecidablePred Ev],
      (∀ q : Fin k, ∀ ω, Ev (phiSwap hk A x y q ω) ↔ Ev ω) →
      ((k : ℝ) * probEvent (matchRunDist n A_alg.coinDist)
          (fun ω => Ev ω ∧ runReportedTarget A_alg C A x y ω = true) ≤
        (mTarget k C : ℝ) * probEvent (matchRunDist n A_alg.coinDist) Ev) ∧
      ((∀ ω, Ev ω → runGoodGraph A x y ω ∧ runAlgoSucc A_alg C A x y ω) →
        ((mTarget k C : ℝ) - 2 * ((n - k : Nat) : ℝ)) *
            probEvent (matchRunDist n A_alg.coinDist) Ev ≤
          (k : ℝ) * probEvent (matchRunDist n A_alg.coinDist)
            (fun ω => Ev ω ∧ runReportedTarget A_alg C A x y ω = true))) ∧
    -- (5) Lemma 9 & Lemma 10:
    (∀ {n k : Nat}, k ≤ n → ∀ (A X : BIndMatrix n) (x y : Fin (n - k)),
      minVertexCoverSize (unpermVCGraph n k A X x y) ≤ 2 * (n - k) + 1) ∧
    (∀ {n k S : Nat} (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S)
      {C : ℝ}, 1 ≤ C → ∀ (hk : k < n) (A : BIndMatrix n) (x y : Fin (n - k)),
      open Classical in
      (99 : ℝ) * (k : ℝ) / 200 *
        probEvent (matchRunDist n B_alg.coinDist) (fun ω =>
          vcZeroAt0 A x y ω = true ∧ vcAlgoSucc B_alg C A x y ω ∧
            vcGoodDiag (le_of_lt hk) A x y ω ∧ vcCovered0 B_alg A x y ω = true) ≤
        C * (2 * ((n - k : Nat) : ℝ) + 1) *
          probEvent (matchRunDist n B_alg.coinDist) (fun ω => vcZeroAt0 A x y ω = true)) :=
  ⟨dk20_theorem4_bInd_prob_lb_twentieth,
   dk20_theorem4_bInd_prob_lb_three_tenths,
   dk20_lemma5_matching_number_bounds,
   dk20_lemma6_diagonal_symmetry,
   dk20_lemma9_vc_upper_bound,
   dk20_lemma10_zero_diag_cover_prob⟩

/-- **Main `Dark & Konrad '20` CCC 2020 Dynamic Simple-Graph Streaming Landscape
(`dk20_dynamic_matching_and_vc_landscape`):**
Unifies the three headline CCC 2020 results under Peano-free standard Lean axioms:
1. **`Theorem 7` & `Corollary 8` (Matching Lower Bound):** valid simple-graph streams of length
   `≤ 2 * n^2` yield a `(400 * ⌈C⌉) * S`-bit `BInd_{n,k}` protocol (`err ≤ 1 / 20`) and enforce
   `3 * n^(2 - 3ε) ≤ 81_920_000 * S` (`Ω(n^{2 - 3ε})` space) for `n^ε`-approximate randomized
   dynamic Maximum Matching (`1 / 10` error).
2. **`Theorem 11` & `Corollary 12` (Vertex Cover Lower Bound):** valid simple-graph streams of length
   `≤ 2 * n^2` yield a `40 * S`-bit `BInd_{n,k}` protocol (`err ≤ 3 / 10`) and enforce
   `3 * n^(2 - 2ε) ≤ 297_011_200 * S` (`Ω(n^{2 - 2ε})` space) for `n^ε`-approximate randomized
   dynamic Minimum Vertex Cover (`1 / 400` error).
3. **`Theorem 13` (Matching Deterministic Vertex Cover Algorithm, `[DK20-E6]`):** an explicit
   deterministic one-pass streaming algorithm on `n`-vertex valid simple-graph streams achieving
   exact `n^ε`-approximation in `S ≤ 6 * n^(2 - 2ε) * Nat.clog 2 (n * n + 1)` bits
   (`O(n^{2 - 2ε} log n)`), tight with `Corollary 12` up to an `O(log n)` factor. -/
theorem dk20_dynamic_matching_and_vc_landscape :
    -- (1) Valid O(n^2) simple-graph stream invariants for both reductions:
    (∀ {n k : Nat} (A X : BIndMatrix n) (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n)),
      IsValidSimpleGraphStream (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) ∧
      (matchFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)).length ≤ 2 * (n * n)) ∧
    (∀ {n k : Nat} (A X : BIndMatrix n) (x y : Fin (n - k)) (σ₁ σ₂ : Equiv.Perm (Fin n)),
      IsValidSimpleGraphStream (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)) ∧
      (vcFullStream A X σ₁ σ₂ (trueBIndQuery n k A x y)).length ≤ 2 * (n * n)) ∧
    -- (2) Theorem 7 & Corollary 8 (Ω(n^{2 - 3ε}) Matching lower bound):
    (∀ {n k S : Nat}
      (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S)
      {C : ℝ}, 1 ≤ C → 5_000_000 ≤ k → k < n → 200 * C ≤ (k : ℝ) →
      40 * C * ((n - k : Nat) : ℝ) ≤ (n : ℝ) →
      IsMatchingDynApproxAlgo A_alg C 1 10 (2 * (n * n)) →
      ∃ π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool,
        π.msgBits = (400 * Nat.ceil C) * S ∧ SolvesBIndProbReal π (1 / 20)) ∧
    (∀ {n S : Nat} {ε : ℝ}, 0 < ε → ε < 1 →
      (80 : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      (5_000_000 : ℝ) ≤ (n : ℝ) * (39 / 40) →
      (200 : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) * (39 / 40) →
      ∀ (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S),
        IsMatchingDynApproxAlgo A_alg ((n : ℝ) ^ ε) 1 10 (2 * (n * n)) →
        (3 : ℝ) * (n : ℝ) ^ (2 - 3 * ε) ≤ 81_920_000 * (S : ℝ)) ∧
    -- (3) Theorem 11 & Corollary 12 (Ω(n^{2 - 2ε}) Vertex Cover lower bound):
    (∀ {n k S : Nat}
      (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S)
      {C : ℝ}, 1 ≤ C → 5_000_000 ≤ k → k < n → 200 * C ≤ (k : ℝ) →
      40 * C * ((n - k : Nat) : ℝ) ≤ (n : ℝ) →
      IsVCDynApproxAlgo B_alg C 1 400 (2 * (n * n)) →
      ∃ π : ProbOneWayProtocol (BIndMatrix n) (BIndQuery n k) Bool,
        π.msgBits = 40 * S ∧ SolvesBIndProbReal π (3 / 10)) ∧
    (∀ {n S : Nat} {ε : ℝ}, 0 < ε → ε < 1 →
      (80 : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      (5_000_000 : ℝ) ≤ (n : ℝ) * (39 / 40) →
      (200 : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) * (39 / 40) →
      ∀ (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S),
        IsVCDynApproxAlgo B_alg ((n : ℝ) ^ ε) 1 400 (2 * (n * n)) →
        (3 : ℝ) * (n : ℝ) ^ (2 - 2 * ε) ≤ 297_011_200 * (S : ℝ)) ∧
    -- (4) Theorem 13 (O(n^{2 - 2ε} log n) Deterministic Vertex Cover upper bound):
    (∀ {n : Nat}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ (S : Nat) (algo : OnePassStreamAlgo (GraphUpdate (Fin n)) (Finset (Fin n)) S),
        (S : ℝ) ≤ 6 * (n : ℝ) ^ (2 - 2 * ε) * (Nat.clog 2 (n * n + 1) : ℝ) ∧
        ∀ (σ : DynGraphStream (Fin n)) (hval : IsValidSimpleGraphStream σ),
          let G := streamFinalGraph σ hval
          let I := algo.eval σ
          IsGraphVertexCover G I ∧
            (I.card : ℝ) ≤ (n : ℝ) ^ ε * (minVertexCoverSize G : ℝ)) :=
  ⟨fun {n k} A X x y σ₁ σ₂ =>
     ⟨isValidSimpleGraphStream_match A X x y σ₁ σ₂,
      matchFullStream_length_le A X σ₁ σ₂ (trueBIndQuery n k A x y)⟩,
   fun {n k} A X x y σ₁ σ₂ =>
     ⟨isValidSimpleGraphStream_vc A X x y σ₁ σ₂,
      vcFullStream_length_le A X σ₁ σ₂ (trueBIndQuery n k A x y)⟩,
   dk20_theorem7_matching_to_bInd,
   dk20_corollary8_dynamic_matching_lb,
   dk20_theorem11_vc_to_bInd,
   dk20_corollary12_dynamic_vc_lb,
   dk20_theorem13_det_vc_upper_bound⟩

/-! ## Section 3: Cross-Paper Bridges to Turnstile Sketching & Dynamic/EDCS Matching -/

/-- **Bridge 1 (`dk20_to_turnstile_and_robp_bridge`):**
Contrasts `Dark & Konrad '20`'s explicit `O(n^2)` simple-graph dynamic streaming lower bounds
(`Corollary 8` and `Corollary 12`) against `LNW '14`'s arbitrary-length turnstile linear-sketch
collapse (`PNP.LNW14LinearSketchCollapseCore`, `PNP.TurnstileLinearSketchAndROBPAtlas`):
- On **unrestricted arbitrary-length** turnstile streams (`TurnstileAlgo n Out`), `LNW '14` collapses
  every uniform streaming algorithm to an exact abelian `LinearSketch` (`lnw14_turnstile_to_modular_sketch`,
  `lnw14_zmodule_to_modular_matrix`), whereas `DK '20` shows that `O(n^2)`-length promise-free
  simple-graph insertion-deletion streams already force `Ω(n^{2 - 3ε})` matching space and
  `Ω(n^{2 - 2ε})` vertex-cover space without needing triple-exponential stream lengths.
- Conversely, width-2 `ROBP`s (`lnw14_uniform_vs_nonuniform_robp_gap`), insertion-only history
  predicates (`insertionOnly_vs_turnstile_gap`), and order-sensitive non-turnstile edge-arrival
  predicates (`lnw14_excludes_non_turnstile_edge_arrival`) separate non-turnstile models from
  abelian linear sketches. -/
theorem dk20_to_turnstile_and_robp_bridge :
    -- (1) Dark & Konrad '20 O(n^2) simple-graph matching and vertex-cover space lower bounds:
    (∀ {n S : Nat} {ε : ℝ}, 0 < ε → ε < 1 →
      (80 : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      (5_000_000 : ℝ) ≤ (n : ℝ) * (39 / 40) →
      (200 : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) * (39 / 40) →
      ∀ (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S),
        IsMatchingDynApproxAlgo A_alg ((n : ℝ) ^ ε) 1 10 (2 * (n * n)) →
        (3 : ℝ) * (n : ℝ) ^ (2 - 3 * ε) ≤ 81_920_000 * (S : ℝ)) ∧
    (∀ {n S : Nat} {ε : ℝ}, 0 < ε → ε < 1 →
      (80 : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
      (5_000_000 : ℝ) ≤ (n : ℝ) * (39 / 40) →
      (200 : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) * (39 / 40) →
      ∀ (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S),
        IsVCDynApproxAlgo B_alg ((n : ℝ) ^ ε) 1 400 (2 * (n * n)) →
        (3 : ℝ) * (n : ℝ) ^ (2 - 2 * ε) ≤ 297_011_200 * (S : ℝ)) ∧
    -- (2) LNW '14 arbitrary-length turnstile linear-sketch collapse & Z-module factoring:
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out),
      (∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) →
      ∃ (inst : Fintype (LNWQuot f)) (L : LinearSketch n (LNWQuot f) Out),
        @Fintype.card (LNWQuot f) inst ≤ A.numStates ∧ ∀ x : Fin n → Int, L.eval x = f x) ∧
    (∀ {n : Nat} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {Out : Type}
      (L : LinearSketch n Γ Out),
      let q := Fintype.card Γ
      0 < q ∧
      (∀ x : Fin n → Int, L.sketch x = ∑ i : Fin n, x i • L.sketch (Pi.single i 1)) ∧
      (∀ x y : Fin n → Int, (∀ i : Fin n, (x i : ZMod q) = (y i : ZMod q)) →
        L.eval x = L.eval y)) ∧
    -- (3) Separation of non-turnstile edge-arrival, insertion-only history, & O(n) ROBP:
    (∃ (edgePred : TurnstileStream 1 → Bool) (σ₁ σ₂ : TurnstileStream 1),
      σ₁.Perm σ₂ ∧ freqVec σ₁ = freqVec σ₂ ∧ edgePred σ₁ ≠ edgePred σ₂ ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ edgePred σ) ∧
    (seenPosAlgo.numStates = 2 ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ seenPosAlgo.eval σ) ∧
    (∀ m : Nat, 2 * (m + 1) < 2 ^ m ↔ 4 ≤ m) :=
  ⟨dk20_corollary8_dynamic_matching_lb,
   dk20_corollary12_dynamic_vc_lb,
   turnstile_linear_sketch_and_robp_atlas.2.2.1,
   lnw14_zmodule_to_modular_matrix,
   lnw14_excludes_non_turnstile_edge_arrival,
   insertionOnly_vs_turnstile_gap,
   turnstile_linear_sketch_and_robp_atlas.2.2.2.2.2⟩

/-- **Bridge 2 (`dk20_to_dynamic_edcs_and_streaming_bridge`):**
Connects `Dark & Konrad '20`'s dynamic **space** complexity (`Theorem 13` `O(n^{2 - 2ε} log n)`
deterministic `n^ε`-approximate vertex cover matching `Corollary 12`'s `Ω(n^{2 - 2ε})` bound, plus
`Corollary 8`'s `Ω(n^{2 - 3ε})` matching lower bound) with `PNP.DynamicMatchingVertexCoverAndEDCSAtlas`'s
**update-time**, **approximation-ratio**, and **single-pass** streaming landscape:
- `Yannakakis–Gavril '80` `MinimumMaximalMatching` `NP`-completeness
  (`hasVertexCover_iff_minMaximalMatching`),
- `Solomon '16` oblivious vs. adaptive dynamic matching & vertex cover,
- `Bernstein–Stein '15/'16` two-parameter `EDCS(β, (1 - λ)β)` `2 / 3 - O(λ + 1 / β)` matching
  theorem and `C_4` / `K_6` witnesses,
- `BKSW '23` sub-`2` value-only oblivious estimation, and
- single-pass insertion-only streaming matching chain `1 / 2 < 1 / (1 + ln 2) < 1 - 1 / e < 2 / 3`. -/
theorem dk20_to_dynamic_edcs_and_streaming_bridge :
    -- (1) Tight Ω(n^{2 - 2ε}) vs O(n^{2 - 2ε} log n) dynamic Vertex Cover & Ω(n^{2 - 3ε}) Matching:
    (∀ {n : Nat}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ (S : Nat) (algo : OnePassStreamAlgo (GraphUpdate (Fin n)) (Finset (Fin n)) S),
        (S : ℝ) ≤ 6 * (n : ℝ) ^ (2 - 2 * ε) * (Nat.clog 2 (n * n + 1) : ℝ) ∧
        ∀ (σ : DynGraphStream (Fin n)) (hval : IsValidSimpleGraphStream σ),
          let G := streamFinalGraph σ hval
          let I := algo.eval σ
          IsGraphVertexCover G I ∧
            (I.card : ℝ) ≤ (n : ℝ) ^ ε * (minVertexCoverSize G : ℝ)) ∧
    -- (2) Single-pass streaming matching barrier chain (1/2 < 1/(1 + ln 2) < 1 - 1/e < 2/3):
    ((1 / 2 : ℝ) < 1 / (1 + Real.log 2) ∧
      1 / (1 + Real.log 2) < 1 - Real.exp (-1) ∧
      1 - Real.exp (-1) < 2 / 3) ∧
    -- (3) Bernstein–Stein '16 general-graph non-bipartite EDCS(β, (1 - λ)β) 2/3 theorem:
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G H : UndirGraph V} {β β_minus : Nat} {lam : ℚ},
      BernsteinSteinEDCSAndWajcAdaptiveRoundingCore.IsEDCS G H β β_minus →
      1 ≤ β → 0 ≤ lam → (1 - lam) * (β : ℚ) ≤ (β_minus : ℚ) →
      ((2 : ℚ) / 3) * (1 - 2 * lam - 4 / (β : ℚ)) * (maxMatchingSize G : ℚ) ≤
        (maxMatchingSize H : ℚ)) ∧
    -- (4) MinimumMaximalMatching NP-completeness & cubic VC reduction:
    (∀ {n : Nat} (G : GJS76PlanarAndDegreeGraphCore.GJSGraph n) (s : Nat),
      IndependentSetAndVertexCoverCNFCore.HasVertexCover G s ↔
        HasMinMaximalMatching (vcToMMMGraph G s) (s + 1)) ∧
    (∀ w : List Bool,
      cubicVCLang w = minMaximalMatchingLang (cubicVC_to_minMaximalMatching.map w)) :=
  ⟨dk20_theorem13_det_vc_upper_bound,
   dynamic_matching_four_regime_landscape.2.2.2.2.2.2,
   dynamic_matching_four_regime_landscape.2.2.2.1,
   dynamic_matching_atlas_barrier_synthesis.1,
   dynamic_matching_atlas_barrier_synthesis.2.2.1⟩

/-! ## Section 4: Classical Complexity Barriers & Bounded-Arithmetic Bridge (Peano-Free) -/

/-- **Bridge 3 (`dk20_classical_barriers_and_bounded_arithmetic_bridge`):**
Places `Dark & Konrad '20`'s unconditional communication-complexity lower bounds (`Corollary 8` and
`Corollary 12` on `O(n^2)` simple-graph streams) alongside the classical `P vs NP` barriers and
second-order bounded-arithmetic unprovability results under standard Lean axioms alone
(`{propext, Classical.choice, Quot.sound}`):
1. `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
   `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`;
2. `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`;
3. `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`, plus Pich's
   `VTC⁰` (`≡ TC⁰-Frege`) and `VNC¹` (`≡ Frege`) conditional circuit-lower-bound unprovability
   theorems from `TC0PRF` / `NC1PRF` and `NC1RefutationResistant`. -/
theorem dk20_classical_barriers_and_bounded_arithmetic_bridge :
    -- (1) Relativization + Razborov–Rudich + Algebrization bidirectional barrier:
    ((∀ L : List Bool → Bool,
        OracleComplexityClasses.InNPA CircuitClosureOracle.bstar L →
          OracleComplexityClasses.InPA CircuitClosureOracle.bstar L) ∧
      (OracleComplexityClasses.InNPA sepOracle (CircuitClosureOracle.satBool sepOracle) ∧
        ¬ OracleComplexityClasses.InPA (algExtOracle sepOracle)
          (CircuitClosureOracle.satBool sepOracle)) ∧
      (OracleComplexityClasses.InNPA (algExtOracle sepOracle)
          (CircuitClosureOracle.satBool (algExtOracle sepOracle)) ∧
        ¬ OracleComplexityClasses.InPA sepOracle
          (CircuitClosureOracle.satBool (algExtOracle sepOracle)))) ∧
    -- (2) Razborov–Rudich natural proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    -- (3) Unconditional V⁰ vs VTC⁰ vs VNC¹ witnessing contrast:
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
    -- (4) Pich's VTC⁰ & VNC¹ PRF-conditional unprovability of superpolynomial circuit lower bounds:
    (∀ {d A k : Nat} {invDenom : Nat → Nat} (F : TC0PRF d A k),
      TC0PRFSecure F invDenom →
      ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false →
          nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
          sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
          sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
          ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
            (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
            (∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
            ∀ (P : List Bool → Bool), InUniformTC0 P → LargeDensity (fun _ T => P T) invDenom →
            (∀ n ≥ n₀, ∀ T : List Bool, T.length = 2 ^ n → P T = true →
              satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                premForm = true) →
            IsEmpty (SecondOrderKPTProof .vtc0
              [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
               (cVar, circuitEncLenTerm nTerm sTerm)]
              [isPow2TableForm mVar nTerm pow2Term
                 (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
               premForm,
               circuitWellFormedForm cVar nTerm sTerm
                 (max (max nTerm.maxVar sTerm.maxVar)
                   (ttBitAtWord tVar mVar xVar nTerm pow2Term
                     (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
              [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
    (∀ {c d A k : Nat} {invDenom : Nat → Nat} (F : NC1PRF c d A k),
      NC1PRFSecure F invDenom →
      ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false →
          nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
          sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
          sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
          ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
            (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
            (∀ n ≥ n₀, nc1CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
            ∀ (P : List Bool → Bool), InUniformNC1 P → LargeDensity (fun _ T => P T) invDenom →
            (∀ n ≥ n₀, ∀ T : List Bool, T.length = 2 ^ n → P T = true →
              satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                premForm = true) →
            IsEmpty (SecondOrderKPTProof .vnc1
              [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
               (cVar, circuitEncLenTerm nTerm sTerm)]
              [isPow2TableForm mVar nTerm pow2Term
                 (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
               premForm,
               circuitWellFormedForm cVar nTerm sTerm
                 (max (max nTerm.maxVar sTerm.maxVar)
                   (ttBitAtWord tVar mVar xVar nTerm pow2Term
                     (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
              [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : NumTerm},
      nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
      nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
      nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
      ∀ (f : List Bool → Bool) (fBit : SigmaB0Form),
        fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : List Bool), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
          NC1RefutationResistant f s →
          IsEmpty (SecondOrderKPTProof .vnc1
            [(cVar, circuitEncLenTerm nTerm sTerm)]
            [circuitWellFormedForm cVar nTerm sTerm
               (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) :=
  ⟨⟨three_barriers_p_vs_np_synthesis.1.1,
    algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1,
    algebrization_prevents_p_eq_np_and_p_neq_np.2.1.2⟩,
   razborov_rudich_natural_proofs_barrier,
   ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
   vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant⟩

/-! ## Section 5: Strictly Isolated Peano-Conditional Capstone -/

/-- **Isolated Peano-Conditional Grand Barrier Capstone
(`dk20_dynamic_graph_stream_peano_capstone`):**
The sole declaration across the entire four-module `Dark & Konrad '20` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing:
1. Unconditional CCC 2020 `Ω(n^{2 - 3ε})` dynamic matching lower bound (`Corollary 8`),
   `Ω(n^{2 - 2ε})` dynamic vertex cover lower bound (`Corollary 12`), and matching deterministic
   `O(n^{2 - 2ε} log n)` algorithm (`Theorem 13`);
2. The constructive separations `satActiveVars = sat` and `¬ InPPoly diagonalHardLang` from
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`;
3. The conservativity separation `Peano ⊢ ClassLevelPolyAdvice` from
   `GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`; and
4. The four-barrier synthesis (`Relativization`, `Natural Proofs`, `Indirect Diagonalization`,
   `Williams / Meta-Complexity`) from `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
while leaving unrelativized `P vs NP` completely neutral and unresolved. -/
theorem dk20_dynamic_graph_stream_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Dark & Konrad '20 Matching LB, Vertex Cover LB, & Deterministic VC UB:
    ((∀ {n S : Nat} {ε : ℝ}, 0 < ε → ε < 1 →
        (80 : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        (5_000_000 : ℝ) ≤ (n : ℝ) * (39 / 40) →
        (200 : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) * (39 / 40) →
        ∀ (A_alg : RandDynStreamAlgo (BipVert n) (Finset (Sym2 (BipVert n))) S),
          IsMatchingDynApproxAlgo A_alg ((n : ℝ) ^ ε) 1 10 (2 * (n * n)) →
          (3 : ℝ) * (n : ℝ) ^ (2 - 3 * ε) ≤ 81_920_000 * (S : ℝ)) ∧
      (∀ {n S : Nat} {ε : ℝ}, 0 < ε → ε < 1 →
        (80 : ℝ) ≤ (n : ℝ) ^ (1 - ε) →
        (5_000_000 : ℝ) ≤ (n : ℝ) * (39 / 40) →
        (200 : ℝ) * (n : ℝ) ^ ε ≤ (n : ℝ) * (39 / 40) →
        ∀ (B_alg : RandDynStreamAlgo (BipVert n) (Finset (BipVert n)) S),
          IsVCDynApproxAlgo B_alg ((n : ℝ) ^ ε) 1 400 (2 * (n * n)) →
          (3 : ℝ) * (n : ℝ) ^ (2 - 2 * ε) ≤ 297_011_200 * (S : ℝ)) ∧
      (∀ {n : Nat}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ (S : Nat) (algo : OnePassStreamAlgo (GraphUpdate (Fin n)) (Finset (Fin n)) S),
          (S : ℝ) ≤ 6 * (n : ℝ) ^ (2 - 2 * ε) * (Nat.clog 2 (n * n + 1) : ℝ) ∧
          ∀ (σ : DynGraphStream (Fin n)) (hval : IsValidSimpleGraphStream σ),
            let G := streamFinalGraph σ hval
            let I := algo.eval σ
            IsGraphVertexCover G I ∧
              (I.card : ℝ) ≤ (n : ℝ) ^ ε * (minVertexCoverSize G : ℝ))) ∧
    -- (2) Repository-wide constructive separations & Peano conservativity:
    (¬ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊢
        Pi2AdviceVsSigma2Uniform.ClassLevelPolyAdvice)) ∧
    -- (3) Four-barrier synthesis (Relativization, Natural Proofs, Indirect Diag., Williams):
    (OracleComplexityClasses.InPA OracleCounterexample.counterexampleOracle
        (CircuitClosureOracle.satBool OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      SATTimeSpaceTradeoff.SATInDTIMESpace SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  let hc := GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hp := GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama
  let hb := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨dk20_dynamic_matching_and_vc_landscape.2.2.2.1,
    dk20_dynamic_matching_and_vc_landscape.2.2.2.2.2.1,
    dk20_dynamic_matching_and_vc_landscape.2.2.2.2.2.2⟩,
   ⟨hc.2.1, hp.2.2.1.2.1⟩,
   ⟨hb.1.1.1, hb.1.1.2.2.2.2.2.2, hb.2.2.1.2.2, hb.2.2.2.1⟩⟩

end PNP.DarkKonrad20DynamicGraphStreamAtlas
