/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HiddenPointerChasingMultipassLBCore
import PNP.LNW14LinearSketchCollapseCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Graph Streaming Space Barriers Atlas (`VY '11`, `GKK '12`, `KKS '15`, `KK '19`, `AR '20`–`AS '23`)

This top-level atlas bridges the three graph-streaming lower-bound core modules—with zero direct
`import Mathlib.*` lines—to the six live repository anchors:

1. **Dynamic Turnstile Linear-Sketch Collapse vs. Order-Sensitive Edge Arrival
   (`PNP.LNW14LinearSketchCollapseCore`):**
   Pairs `lnw14_transition_semigroup_collapse`, `lnw14_turnstile_to_modular_sketch`,
   `lnw14_uniform_vs_nonuniform_robp_gap`, `insertionOnly_vs_turnstile_gap`, and
   `lnw14_excludes_non_turnstile_edge_arrival` with the order-sensitive edge-arrival barriers in
   `BooleanHiddenHypermatchingAndMaxCutLBCore`, `RuzsaSzemerediEdgeArrivalMatchingCore`, and
   `HiddenPointerChasingMultipassLBCore`.
2. **Information-Theoretic Lower-Bound Engines
   (`PNP.GKKRWHypercontractivityKKLCore`, `PNP.GKKRWOneWayQuantumSeparation`,
   `PNP.MNSW98RoundEliminationCore`):**
   Connects Bonami–Beckner KKL level-`k` Fourier bounds (`kkl_level_k_bound`), the `BHM`
   quantum-vs-classical one-way exponential separation (`gkkrw_one_way_exponential_separation`),
   and MNSW round elimination (`mnsw_round_elimination_alice_dist`,
   `mnsw_round_elimination_bob_dist`, `randProto_to_det_distErr`,
   `mnsw_round_elimination_joint_block_bob`) to `VY '11` `Gap-Cycle-Counting`, `GKK '12`
   `RS(r, t)` matching compression, and `p`-pass pointer chasing (`iterBlockSelect`).
3. **`GkstMatchingCut` Falsifier Bridge & Choice-Free `decide` Kernel Witnesses
   (`PNP.GrandBarrierSynthesis`):**
   Unites the positive `C_{12}` `RS(2, 6)` `𝔽₂` cut-indicator witness
   (`rs_c12_satisfies_gkst_witness`) with the dense `K_{5,5} \ M₀` contrapositive falsifier
   (`rs_dense_k55_minus_m0_violates_gkst_witness`), `vy11_gcc_decide_witness`,
   `kks15_kk19_maxcut_decide_witness`, `hidden_permutations_decide_witness`, and the choice-free
   constructive core (`satActiveVars_eq_sat`, `diagonalHardLang_not_inPPoly`).
4. **Master Unconditional & Conditional Barriers + Isolated `[Entailment.Consistent Peano]` Capstone
   (`PNP.NaturalProofsBarrier`, `PNP.GrandBarrierSynthesis`):**
   Separates unconditional graph-streaming & natural-proofs theorems
   (`unconditional_graph_streaming_space_barriers_atlas`) and explicit conditional tradeoffs
   (`conditional_graph_streaming_tradeoffs_synthesis`) cleanly from the isolated arithmetic
   consistency capstone (`grand_streaming_and_complexity_barriers_capstone` via
   `switchedHardTable_genuinely_hard_in_nat`, `pa_cannot_prove_no_contradiction_trigger`, and
   `four_barrier_and_escape_route_synthesis`).
-/

set_option autoImplicit false

namespace PNP.GraphStreamingSpaceBarriersAtlas

open PNP.TurnstileFourierSubgroupCore
open PNP.LNW14LinearSketchCollapseCore
open PNP.GKKRWHypercontractivityKKLCore
open PNP.GKKRWHiddenMatchingQuantumCore
open PNP.GKKRWOneWayQuantumSeparation
open PNP.MNSW98AsymmetricCommCore
open PNP.MNSW98RoundEliminationCore
open PNP.MNSW98CellProbePredecessorTheorem
open PNP.BooleanHiddenHypermatchingAndMaxCutLBCore
open PNP.RuzsaSzemerediEdgeArrivalMatchingCore
open PNP.HiddenPointerChasingMultipassLBCore
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: `LNW '14` Turnstile Linear-Sketch Collapse vs. Order-Sensitive Edge Arrival -/

/-- **Turnstile Collapse vs. Edge-Arrival Graph Streaming Separation (`LNW '14` + `VY '11` / `GKK '12` / `AR '20`):**
Unites the dynamic turnstile transition-semigroup collapse into finite abelian linear sketches over
`freqVec` (`lnw14_transition_semigroup_collapse`, `lnw14_turnstile_to_modular_sketch`), uniform
vs. non-uniform `ROBP` separation (`lnw14_uniform_vs_nonuniform_robp_gap`), insertion-only history
gap (`insertionOnly_vs_turnstile_gap`), and exclusion of permutation-sensitive edge-arrival streams
(`lnw14_excludes_non_turnstile_edge_arrival`) with the unconditional order-sensitive lower bounds
for `Gap-Cycle-Counting` (`vy11_gap_cycle_counting_streaming_lb`), `RS(2s, t)` bipartite matching
(`gkk12_rs_one_way_matching_lb`), and `1`-pass `s-t` reachability (`onePass_reachability_omega_n_lb`). -/
theorem lnw14_turnstile_vs_graph_edge_arrival_separation :
    (∀ {n : Nat} {Out : Type} (f : (Fin n → Int) → Out) (A : TurnstileAlgo n Out),
      (∀ σ : TurnstileStream n, A.eval σ = f (freqVec σ)) →
      (∃ e : LNWQuot f → Fin A.numStates, Function.Injective e) ∧
      (∃ (inst : Fintype (LNWQuot f)) (L : LinearSketch n (LNWQuot f) Out),
        @Fintype.card (LNWQuot f) inst ≤ A.numStates ∧ ∀ x : Fin n → Int, L.eval x = f x)) ∧
    (∀ {n : Nat} {Γ : Type} [AddCommGroup Γ] {Out : Type},
      (∀ (L₁ L₂ : LinearSketch n Γ Out),
        (∀ i : Fin n, L₁.sketch (Pi.single i 1) = L₂.sketch (Pi.single i 1)) →
        L₁.sketch = L₂.sketch) ∧
      (∃ (P : TurnstileROBP 1 2 Bool) (σ₁ σ₂ : TurnstileStream 1),
        P.width = 2 ∧ σ₁.length = 2 ∧ σ₂.length = 2 ∧
        freqVec σ₁ = freqVec σ₂ ∧ P.eval σ₁ ≠ P.eval σ₂)) ∧
    (seenPosAlgo.numStates = 2 ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ seenPosAlgo.eval σ) ∧
    (∃ (edgePred : TurnstileStream 1 → Bool) (σ₁ σ₂ : TurnstileStream 1),
      σ₁.Perm σ₂ ∧ freqVec σ₁ = freqVec σ₂ ∧ edgePred σ₁ ≠ edgePred σ₂ ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ edgePred σ) ∧
    (∀ (n t k S : Nat) (ht : 3 ≤ t), 128 * t * k ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (GCCVert n)) Bool S),
      A.SolvesTwoParty gccAliceEdges (gccBobEdges (by omega : 0 < t))
        (BHHPromise (n := n) (t := t) (k := k)) (1 / 3) →
      n ^ (t - 1) < (16 * (S + 3)) ^ t) ∧
    (∀ (n s t k₀ c R : Nat), 0 < t → 0 < R → 2 * s ≤ n → k₀ ≤ s →
      ∀ (D : RSDecomposition (Fin (2 * n)) (2 * s) t)
        (μ : Fin R → ℝ), (∀ r, 0 ≤ μ r) → ∑ r, μ r = 1 →
      ∀ (alice : Fin R →
          ((i : Fin t) → {A : Finset (Sym2 (Fin (2 * n))) // A ⊆ D.M i ∧ A.card = s}) →
          Fin (2 ^ c))
        (bob : Fin R → Fin (2 ^ c) → Fin t → Finset (Sym2 (GKKVert n (2 * s)))),
      (∀ S i, (2 / 3 : ℝ) ≤ ∑ r : Fin R, if
        (IsMatching (bob r (alice r S) i) ∧
         (∃ hcard : (Finset.univ \ edgeVerts (D.M i)).card = 2 * (n - 2 * s),
           bob r (alice r S) i ⊆
             (Finset.univ.biUnion (fun j => (S j).1)).image (liftEdge (r := 2 * s)) ∪
               gkkDummyEdges D i hcard) ∧
         2 * (n - 2 * s) + k₀ ≤ (bob r (alice r S) i).card)
        then μ r else 0) →
      k₀ * ((t + 1) / 2) ≤ c + t + 2) ∧
    (∀ (n S : Nat) (hn : 0 < n)
      (A : RandMultiPassStreamAlgo (Sym2 (PCVert 2 (2 * n))) Bool S),
      (∀ (x : Fin n → Bool) (i : Fin n),
        1 - (1 / 6 : ℝ) ≤ A.successProb 1
          (indexReachAliceStream x ++ indexReachBobStream hn i) (x i)) →
      2 * n ≤ 9 * S) := by
  refine ⟨fun f A hcorr =>
      ⟨lnw14_transition_semigroup_collapse f A hcorr,
       lnw14_turnstile_to_modular_sketch f A hcorr⟩,
    fun {n Γ} _ {Out} => lnw14_uniform_vs_nonuniform_robp_gap,
    insertionOnly_vs_turnstile_gap,
    lnw14_excludes_non_turnstile_edge_arrival,
    fun n t k S ht hk A hA => vy11_gap_cycle_counting_streaming_lb n t k S ht hk A hA,
    fun _ _ _ _ _ _ ht hR h2sn hk₀ D μ hnn hsum alice bob hprob =>
      gkk12_rs_one_way_matching_lb ht hR h2sn hk₀ D μ hnn hsum alice bob hprob,
    fun _ _ hn A hA => onePass_reachability_omega_n_lb hn A hA⟩

/-! ## Section 2: `GKKRW '08` Quantum Separation, `KKL` Hypercontractivity, & `MNSW '98` Round Elimination -/

/-- **Information-Theoretic Lower-Bound Engines Atlas
(`GKKRWHypercontractivityKKLCore`, `GKKRWOneWayQuantumSeparation`, `MNSW98RoundEliminationCore`):**
Unites the three analytical lower-bound engines with the streaming cores built atop them:
1. Bonami–Beckner `KKL` level-`k` Fourier bound (`kkl_level_k_bound`) powering `VY '11` `BHH_t`
   (`vy11_bhh_classical_one_way_lb`) for `t ≥ 3`;
2. `GKKRW '08` quantum `O(log n)` vs. classical `Ω(√n)` exponential one-way separation on
   `BHM` (`gkkrw_one_way_exponential_separation`) and `BHH₂ ↔ BHM` (`bhh_two_reduces_to_bhm`);
3. `MNSW '98` distributional, deterministic, and joint-block round elimination
   (`mnsw_round_elimination_alice_dist`, `mnsw_round_elimination_bob_dist`,
   `mnsw_round_elimination_det`, `mnsw_round_elimination_bob_det`,
   `mnsw_round_elimination_joint_block_bob`, `randProto_to_det_distErr`) powering `p`-pass
   streaming lower bounds (`multipass_iterBlockSelect_wrong_start_lb`,
   `multipass_iterBlockSelect_r_minus_1_lb`). -/
theorem streaming_info_theoretic_engines_atlas :
    (∀ {n : Nat} (A : Finset (Fin n → Bool)) (k C : Nat), 1 ≤ k →
      (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * A.card →
      levelWeight A k ≤ (A.card : ℝ) ^ 2 * (2 * (2 * (C : ℝ) / k + 1)) ^ k) ∧
    (∀ (k : Nat), 0 < k →
      (∃ P : OneWayQuantumProtocol (Fin (64 * k) → Bool) (BHMInput (64 * k) k),
        P.SolvesWithError BHMPromise (1 / 3) ∧ P.qubits ≤ 13 * Nat.clog 2 (64 * k)) ∧
      (∀ c : Nat, HasRandOneWayCost (BHMPromise (n := 64 * k) (k := k)) c (1 / 3) →
        64 * k < 128 * (c + 3) ^ 2 + 256)) ∧
    (∀ {n k : Nat} (x : Fin n → Bool) (M : Matching n k) (w : Fin k → Bool) (b : Bool),
      BHHPromise x ⟨Hypermatching.ofMatching M, w⟩ b ↔ BHMPromise x ⟨M, w⟩ b) ∧
    (∀ (n t k c : Nat), 3 ≤ t → 128 * t * k ≤ n →
      HasRandOneWayCost (BHHPromise (n := n) (t := t) (k := k)) c (1 / 3) →
      n ^ (t - 1) < (16 * (c + 3)) ^ t) ∧
    (∀ {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat}, 0 < k →
      ∀ {μX : X → ℝ} {μY : Y → ℝ}, IsDist μX → IsDist μY →
      ∀ (P : AsymDetProto (Fin k → X) (Fin k × Y) α a b (r + 1) .alice) (f : X → Y → α),
      ∃ Q : AsymDetProto X Y α a b r .bob,
        distErr μX μY Q f ≤
          distErr (prodDist μX k) (pairDist (@unifDist (Fin k) _) μY) P (blockSelectA f k) +
            Real.sqrt ((a : ℝ) * Real.log 2 / (2 * (k : ℝ)))) ∧
    (∀ {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r k : Nat}, 0 < k →
      ∀ {μX : X → ℝ} {μY : Y → ℝ}, IsDist μX → IsDist μY →
      ∀ (P : AsymDetProto (Fin k × X) (Fin k → Y) α a b (r + 1) .bob) (f : X → Y → α),
      ∃ Q : AsymDetProto X Y α a b r .alice,
        distErr μX μY Q f ≤
          distErr (pairDist (@unifDist (Fin k) _) μX) (prodDist μY k) P (blockSelectB f k) +
            Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ)))) ∧
    (∀ {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq α] {a b r R p q : Nat} {t : Turn},
      0 < q → ∀ {μX : X → ℝ} {μY : Y → ℝ}, IsDist μX → IsDist μY →
      ∀ (P : AsymRandProto X Y α a b r t R) {f : X → Y → α}, P.HasErrorLe f p q →
      ∃ c : Fin R, distErr μX μY (P.proto c) f ≤ (p : ℝ) / (q : ℝ)) ∧
    (∀ {X Y α : Type} [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq α]
      {a b r k : Nat}, 0 < k → ∀ {ν : X × Y → ℝ}, IsDist ν →
      ∀ (P : AsymDetProto (Fin k × X) (Fin k → Y) α a b (r + 1) .bob) (f : X → Y → α),
      ∃ Q : AsymDetProto X Y α a b r .alice,
        jointDistErr ν Q f ≤
          jointDistErr (liftBlockBobDist k ν) P (blockSelectB f k) +
            Real.sqrt ((b : ℝ) * Real.log 2 / (2 * (k : ℝ)))) ∧
    (∀ {Item : Type} {m k S : Nat}, 0 < k →
      ∀ (sA : IterAlice (List.replicate (2 * m + 2) k) .alice → List Item)
        (sB : IterBob (List.replicate (2 * m + 2) k) .alice → List Item)
        (A : RandMultiPassStreamAlgo Item Bool S),
      (∀ x y, 1 - (1 / 6 : ℝ) ≤ A.successProb (m + 1) (sB y ++ sA x)
        (iterBlockSelect (List.replicate (2 * m + 2) k) .alice x y)) →
      2 * k ≤ 9 * (2 * m + 2) ^ 2 * S) := by
  refine ⟨fun A k C hk hdens => kkl_level_k_bound A k C hk hdens,
    fun k hk => gkkrw_one_way_exponential_separation k hk,
    fun x M w b => bhh_two_reduces_to_bhm x M w b,
    fun n t k c ht hk hcost => vy11_bhh_classical_one_way_lb n t k c ht hk hcost,
    by intro _ _ _ _ _ _ _ _ _ _ hk _ _ hX hY P f
       exact mnsw_round_elimination_alice_dist hk hX hY P f,
    by intro _ _ _ _ _ _ _ _ _ _ hk _ _ hX hY P f
       exact mnsw_round_elimination_bob_dist hk hX hY P f,
    by intro _ _ _ _ _ _ _ _ _ _ _ _ _ hq _ _ hX hY P _ hP
       exact randProto_to_det_distErr hq hX hY P hP,
    by intro _ _ _ _ _ _ _ _ _ _ _ hk _ hν P f
       exact mnsw_round_elimination_joint_block_bob hk hν P f,
    fun hk sA sB A hA => multipass_iterBlockSelect_r_minus_1_lb hk sA sB A hA⟩

/-! ## Section 3: `GkstMatchingCut` Falsifier Bridge & Choice-Free `decide` Kernel Witnesses -/

/-- **`GkstMatchingCut` Falsifier Bridge (`formal-papers` Credit & Contrapositive Boundary):**
Directly packages:
1. The exact `GkstMatchingCut.lean` upper bound (`∑ |M_i| ≤ (1/2) |S| log₂ |S|`) under
   `HasF2CutIndicators` (`gkst_matching_cut_bound`);
2. Its formal contrapositive exclusion on dense `RSDecomposition` families
   (`rs_dense_violates_gkst_f2_cut_contrapositive`);
3. The sparse positive `C_{12}` `RS(2, 6)` witness satisfying `HasF2CutIndicators` (`decide`);
4. The dense `K_{5,5} \ M₀` `RS(2, 10)` falsifier witness provably admitting NO `𝔽₂` cut
   indicator (`rs_dense_k55_minus_m0_violates_gkst_witness`). -/
theorem gkst_f2_cut_falsifier_vs_rs_bridge :
    (∀ {V ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq V]
      (S : Finset V) (M : ι → Finset (Sym2 V)) (φ : ι → V → ZMod 2),
      (∀ i, IsMatching (M i)) → (∀ i e, e ∈ M i → ∀ v ∈ e, v ∈ S) →
      HasF2CutIndicators M φ →
      ∑ i : ι, ((M i).card : ℝ) ≤ (1 / 2 : ℝ) * (S.card : ℝ) * Real.logb 2 (S.card : ℝ)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {r t : Nat} (D : RSDecomposition V r t),
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) < ((t * r : Nat) : ℝ) →
      ¬∃ φ : Fin t → V → ZMod 2, HasF2CutIndicators D.M φ) ∧
    ((∀ i, IsMatching (c12Matchings i)) ∧
      (∀ i, (c12Matchings i).card = 2) ∧
      (∀ i j, i ≠ j → Disjoint (c12Matchings i) (c12Matchings j)) ∧
      (∀ i u v j, u ∈ edgeVerts (c12Matchings i) → v ∈ edgeVerts (c12Matchings i) →
        s(u, v) ∈ c12Matchings j → s(u, v) ∈ c12Matchings i) ∧
      HasF2CutIndicators c12Matchings c12Phi ∧
      (12 : ℝ) ≤ (1 / 2 : ℝ) * (12 : ℝ) * Real.logb 2 (12 : ℝ)) ∧
    ((k55MinusM0RS.M 0).card = 2 ∧
      (Finset.univ.biUnion k55MinusM0RS.M).card = 20 ∧
      (1 / 2 : ℝ) * (10 : ℝ) * Real.logb 2 (10 : ℝ) < (20 : ℝ) ∧
      ¬∃ φ : Fin 10 → Fin 10 → ZMod 2, HasF2CutIndicators k55MinusM0RS.M φ) :=
  ⟨fun S M φ hM hMS hcut => gkst_matching_cut_bound S M φ hM hMS hcut,
   fun D hdense => rs_dense_violates_gkst_f2_cut_contrapositive D hdense,
   rs_c12_satisfies_gkst_witness,
   rs_dense_k55_minus_m0_violates_gkst_witness⟩

/-- **Choice-Free `decide` Kernel Witness & Constructive Separation Atlas (`Classical.choice`-free):**
Unites every ground finite witness across all three streaming modules together with the
`Classical.choice`-free constructive core of `GrandBarrierSynthesis`:
1. `VY '11` `t = 3` `Gap-Cycle-Counting` witness (`vy11_gcc_decide_witness`);
2. `KKS '15` / `KK '19` `C_5` (`maxCut = 4`) vs. `K_{2,2}` (`maxCut = 4 = |E|`) witness
   (`kks15_kk19_maxcut_decide_witness`);
3. Sparse `C_{12}` `RS(2, 6)` `HasF2CutIndicators` verification (`decide`);
4. Dense `K_{5,5} \ M₀` `RS(2, 10)` decomposition check (`k55MinusM0RS`) with `20` edges;
5. `AS '23` 3-layer `Fin 4` hidden permutation witness (`hidden_permutations_decide_witness`);
6. `GrandBarrierSynthesis` choice-free active-variable SAT equivalence & constructive non-uniform
   diagonal separation (`unconditional_constructive_separations_choice_free`). -/
theorem graph_streaming_choice_free_witness_atlas :
    (let M : Hypermatching 4 3 1 :=
      ⟨fun _ r => ⟨r.1, by omega⟩, fun ⟨_, r₁⟩ ⟨_, r₂⟩ h => by
        fin_cases r₁ <;> fin_cases r₂ <;> simp_all [Fin.ext_iff]⟩
     let y : BHHInput 4 3 1 := ⟨M, fun _ => false⟩
     let xEven : Fin 4 → Bool := fun i => i.1 == 0 || i.1 == 2
     let xOdd : Fin 4 → Bool := fun i => i.1 == 2
     (gccIter (by omega : 0 < 3) xEven y ⟨0, by omega⟩ 3 (⟨0, by omega⟩, false) =
       (⟨0, by omega⟩, false)) ∧
     (gccIter (by omega : 0 < 3) xOdd y ⟨0, by omega⟩ 3 (⟨0, by omega⟩, false) =
       (⟨0, by omega⟩, true)) ∧
     (gccIter (by omega : 0 < 3) xOdd y ⟨0, by omega⟩ 6 (⟨0, by omega⟩, false) =
       (⟨0, by omega⟩, false))) ∧
    (let edgesC5 : Finset (Sym2 (Fin 5)) :=
       {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)}
     let Gc5 : UndirGraph (Fin 5) := ⟨edgesC5, by decide⟩
     let edgesK22 : Finset (Sym2 (Fin 4)) :=
       {s(0, 2), s(0, 3), s(1, 2), s(1, 3)}
     let Gk22 : UndirGraph (Fin 4) := ⟨edgesK22, by decide⟩
     (Gc5.edges.card = 5 ∧ (∀ C : Fin 5 → Bool, Gc5.cutSize C ≤ 4) ∧
       ∃ C : Fin 5 → Bool, Gc5.cutSize C = 4) ∧
     (Gk22.edges.card = 4 ∧ ∃ C : Fin 4 → Bool, Gk22.cutSize C = 4)) ∧
    ((∀ i, IsMatching (c12Matchings i)) ∧
      (∀ i, (c12Matchings i).card = 2) ∧
      HasF2CutIndicators c12Matchings c12Phi) ∧
    ((k55MinusM0RS.M 0).card = 2 ∧
      (Finset.univ.biUnion k55MinusM0RS.M).card = 20) ∧
    (let σ₀ : PermTable 4 := ⟨fun i => ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩, by decide⟩
     let σ₁ : PermTable 4 := ⟨fun i => ⟨3 - i.1, by omega⟩, by decide⟩
     let σ₂ : PermTable 4 := ⟨fun i => match i.1 with
       | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1, by decide⟩
     let σ₂' : PermTable 4 := ⟨fun i => match i.1 with
       | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1, by decide⟩
     let πA : Fin 3 → PermTable 4 := ![σ₀, σ₁, σ₂]
     let πB : Fin 3 → PermTable 4 := ![σ₀, σ₁, σ₂']
     ((iterPermCompose 3 πA).fn 0 = 3) ∧
     ((iterPermCompose 3 πB).fn 0 = 0) ∧
     ((iterPermCompose 3 πA).fn 0 ≠ (iterPermCompose 3 πB).fn 0)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨vy11_gcc_decide_witness,
   kks15_kk19_maxcut_decide_witness,
   ⟨rs_c12_satisfies_gkst_witness.1, rs_c12_satisfies_gkst_witness.2.1,
    rs_c12_satisfies_gkst_witness.2.2.2.2.1⟩,
   ⟨rs_dense_k55_minus_m0_violates_gkst_witness.1,
    rs_dense_k55_minus_m0_violates_gkst_witness.2.1⟩,
   hidden_permutations_decide_witness,
   unconditional_constructive_separations_choice_free.1,
   unconditional_constructive_separations_choice_free.2.1⟩

/-! ## Section 4: Master Unconditional, Conditional, & Grand-Barrier Synthesis -/

/-- **Unconditional Graph Streaming Space Barriers & Natural Proofs Pillar (Zero `[Entailment.Consistent Peano]`):**
Packages every unconditional theorem proved across Modules 1–3 alongside the anchored theorems from
`LNW14LinearSketchCollapseCore`, `GKKRWOneWayQuantumSeparation`, and `NaturalProofsBarrier`:
1. `VY '11` `BHH_t` (`t ≥ 3`) one-way and `Gap-Cycle-Counting` `Ω(n^{1 - 1/t})` lower bounds;
2. `KKS '15` probabilistic `1/2`-cut, `O(log m)` trivial `1/2`-approx `MAX-CUT`, and exact `BHM`-to-`MAX-CUT`
   gap reduction;
3. `M2` greedy maximal matching `≥ (1/2) OPT`, strict streaming hierarchy `1/2 < 1/(1 + ln 2) < 1 - 1/e < 2/3`,
   `GKK '12` `RS(2s, t)` `Ω(k₀ · t)` communication wall, and `GkstMatchingCut` contrapositive falsifier;
4. `M3` `(m + 1)`-pass `Ω(k / p^2)` lower bound, `O(log((r+1)n))`-bit `r`-pass reachability vs. `1`-pass
   `Ω(n)` wall, strict `passDoublingExp` halving and `O(log log n)` collapse, and `Ω(n log n)` hidden
   permutation factorial compression;
5. `LNW '14` non-turnstile edge-arrival exclusion and `NaturalProofsBarrier` Razborov–Rudich +
   anti-largeness separation (`razborov_rudich_natural_proofs_barrier`,
   `firstHardTable_useful_yet_anti_large`). -/
theorem unconditional_graph_streaming_space_barriers_atlas :
    (∀ (n t k S : Nat) (ht : 3 ≤ t), 128 * t * k ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (GCCVert n)) Bool S),
      A.SolvesTwoParty gccAliceEdges (gccBobEdges (by omega : 0 < t))
        (BHHPromise (n := n) (t := t) (k := k)) (1 / 3) →
      n ^ (t - 1) < (16 * (S + 3)) ^ t) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (mBound : Nat) (es : List (Sym2 V)),
      es.length ≤ mBound → ∀ (G : UndirGraph V), G.edges.card = es.length →
      let out := (edgeCounterHalfCutAlgo V mBound).eval es
      2 * out + 1 ≥ G.edges.card ∧ out ≤ G.maxCut) ∧
    (∀ {n k : Nat} (expGraph : (Fin n → Bool) → UndirGraph (KKS2Vert n)),
      (∀ x, IsBipartiteCutExpander (expGraph x) (balancedCut x) 2) →
      ∀ (x : Fin n → Bool) (y : BHHInput n 2 k),
      (BHHPromise x y false →
        (expGraph x).cutSize (balancedCut x) + (kksBobGraph y).cutSize (balancedCut x) =
          (expGraph x).edges.card + 2 * k) ∧
      (BHHPromise x y true → ∀ C : KKS2Vert n → Bool,
        (expGraph x).cutSize C + (kksBobGraph y).cutSize C ≤ (expGraph x).edges.card)) ∧
    ((1 / 2 : ℝ) < 1 / (1 + Real.log 2) ∧
      1 / (1 + Real.log 2) < 1 - Real.exp (-1) ∧
      1 - Real.exp (-1) < 2 / 3) ∧
    (∀ {V : Type} [DecidableEq V] (G : UndirGraph V) (M Mopt : Finset (Sym2 V)),
      IsMaximalMatching G M → Mopt ⊆ G.edges → IsMatching Mopt → Mopt.card ≤ 2 * M.card) ∧
    (∀ (r n : Nat) (hn : 0 < n) (target : Fin n) (P : PCInstance r n),
      ((pcStreamAlgo r n hn target).evalPasses r (pcEdgeStream P) = true ↔
        pcChase P r ⟨0, hn⟩ = target)) ∧
    (∀ p : Nat, 1 ≤ p → 2 * passDoublingExp (p + 1) < passDoublingExp p) ∧
    (∀ n p : Nat, 2 ≤ n → Nat.clog 2 (Nat.clog 2 n + 1) ≤ p →
      (n : ℝ) ^ passDoublingExp p ≤ 2) ∧
    (∀ {n c : Nat} (encode : PermTable n → Fin (2 ^ c)),
      Function.Injective encode → n.factorial ≤ 2 ^ c) ∧
    (∃ (edgePred : TurnstileStream 1 → Bool) (σ₁ σ₂ : TurnstileStream 1),
      σ₁.Perm σ₂ ∧ freqVec σ₁ = freqVec σ₂ ∧ edgePred σ₁ ≠ edgePred σ₂ ∧
      ∀ (Γ : Type) [AddCommGroup Γ] (L : LinearSketch 1 Γ Bool),
        ∃ σ : TurnstileStream 1, L.eval (freqVec σ) ≠ edgePred σ) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom → ∀ P : TruthTableProperty,
        ¬(ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)) :=
  ⟨fun n t k S ht hk A hA => vy11_gap_cycle_counting_streaming_lb n t k S ht hk A hA,
   fun mBound es hes G hG => half_approx_maxcut_trivial_stream mBound es hes G hG,
   fun expGraph hexp x y => kks15_bhm_to_maxcut_gap_reduction expGraph hexp x y,
   matching_streaming_barrier_chain,
   fun G M Mopt hMax hSub hMopt =>
     maximal_matching_ge_half_max_matching G M Mopt hMax hSub hMopt,
   fun _ _ hn target P => (pcStreamAlgo_correct hn target P).1,
   fun _ hp => passDoublingExp_halving_lt hp,
   fun _ _ hn hp => passDoublingExp_loglog_collapse hn hp,
   fun encode henc => factorial_le_pow_of_perm_encode encode henc,
   lnw14_excludes_non_turnstile_edge_arrival,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩⟩

/-- **Conditional Graph Streaming Tradeoffs Synthesis
(`KKS '15`, `KK '19`, `Kap '21`, `ACK '19`, `AR '20`, `AKSY '20`, `Assadi '22`, `AS '23`):**
Packages the clean conditional streaming lower bounds under explicit hypotheses:
- `KKS '15` `Ω(√n)` `MAX-CUT` lower bound (`kks15_maxcut_sqrt_streaming_lb`);
- `KK '19` optimal `(1/2 + ε)` `Ω(n)` `MAX-CUT` lower bound (`kk19_optimal_half_plus_eps_maxcut_lb`);
- `Kapralov '21` `1/(1 + ln 2) + ε` edge-arrival `n^{1 + Ω(1/log log n)}` vs. `ACK '19` (*STOC '19*);
- `AR '20` `2`-pass reachability (`AssadiRaz20TwoPassReachabilityHypothesis`),
  `MultiPassHPCSpaceExponentHypothesis`, `AKSY '20` multi-pass `Gap-Cycle-Counting`,
  `Assadi '22` `2`-pass matching (`Assadi22TwoPassMatchingLBHypothesis`), and
  `AS '23` Hidden Permutations (`AssadiSundaresan23HiddenPermLBHypothesis`). -/
theorem conditional_graph_streaming_tradeoffs_synthesis {ε c₀ εK cK cA dA α β cAS δ : ℝ}
    (hε : 0 < ε) (hKK : KK19IHPStreamingLBHypothesis ε c₀)
    (hεK : 0 < εK) (hKap : Kapralov21EdgeArrivalLBHypothesis εK cK)
    (hAKSY : AKSY20MultiPassCycleCountingHypothesis cA dA)
    (hAR : AssadiRaz20TwoPassReachabilityHypothesis δ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hHPC : MultiPassHPCSpaceExponentHypothesis cA)
    (hA22 : Assadi22TwoPassMatchingLBHypothesis α) (hα : 0 < α)
    (hAS23 : AssadiSundaresan23HiddenPermLBHypothesis β cAS) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ {n k S : Nat}, 64 * k ≤ n →
      ∀ (expGraph : (Fin n → Bool) → UndirGraph (KKS2Vert n)),
      (∀ x, IsBipartiteCutExpander (expGraph x) (balancedCut x) 2) →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (KKS2Vert n)) Bool S)
        (streamA : (Fin n → Bool) → List (Sym2 (KKS2Vert n)))
        (streamB : BHMInput n k → List (Sym2 (KKS2Vert n))),
      A.SolvesTwoParty streamA streamB
        (fun x y b => b = false ∧
          (expGraph x).cutSize (balancedCut x) +
              (kksBobGraph ⟨Hypermatching.ofMatching y.M, y.w⟩).cutSize (balancedCut x) ≥
            (expGraph x).edges.card + 2 * k ∨
          b = true ∧ ∀ C,
            (expGraph x).cutSize C +
              (kksBobGraph ⟨Hypermatching.ofMatching y.M, y.w⟩).cutSize C ≤
                (expGraph x).edges.card) (1 / 3) →
      n < 128 * (S + 3) ^ 2 + 256) ∧
    (0 < c₀ ∧ ∀ (n S : Nat) (A : RandOnePassStreamAlgo (Sym2 (KKS2Vert n)) Bool S),
      (∀ G : UndirGraph (KKS2Vert n),
        (G.IsBipartite → 2 / 3 ≤ A.successProb G.edges.toList true) ∧
        ((G.maxCut : ℝ) ≤ (1 / 2 + ε) * G.edges.card →
          2 / 3 ≤ A.successProb G.edges.toList false)) →
      c₀ * (n : ℝ) ≤ (S : ℝ)) ∧
    (0 < cK ∧ ∀ (n S : Nat), 16 ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
      (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
        es.toFinset = G.edges →
        (∑ r, if ((1 / (1 + Real.log 2) + εK) * (maxMatchingSize G : ℝ) ≤
            ((A.algo r).eval es : ℝ) ∧ ((A.algo r).eval es : ℝ) ≤ maxMatchingSize G)
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + cK / Real.log (Real.log n)) ≤ (S : ℝ)) ∧
    (∃ N₀ : Nat, ∀ (N S : Nat) (s t : Fin N), N₀ ≤ N →
      ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin N)) Bool S),
      (∀ (G : UndirGraph (Fin N)) (es : List (Sym2 (Fin N))), es.toFinset = G.edges →
        ∀ (reach : Bool), (reach = true ↔ ∃ r₀, r₀ ≤ N ∧ HasGraphWalk G r₀ s t) →
          1 - (1 / 3 : ℝ) ≤ A.successProb 2 es reach) →
      (N : ℝ) ^ (2 - δ) ≤ (S : ℝ)) ∧
    (0 < cA ∧ 0 < dA ∧
      ∀ (n p S : Nat) (_hn : 16 ≤ n), 1 ≤ p →
        ∀ (A : RandMultiPassStreamAlgo (Sym2 (PCVert (p + 1) n)) Bool S),
        (∀ (P : PCInstance (p + 1) n) (target : Fin n),
          1 - (1 / 3 : ℝ) ≤ A.successProb p (pcEdgeStream P)
            (decide (pcChase P (p + 1) ⟨0, by omega⟩ = target))) →
        (n : ℝ) ^ (1 + cA * passDoublingExp (p + 1)) ≤ (S : ℝ)) ∧
    (∃ n₀ : Nat, ∀ (n S : Nat), n₀ ≤ n →
      ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
      (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
        es.toFinset = G.edges →
        (∑ r, if ((1 - α) * (maxMatchingSize G : ℝ) ≤
            ((A.algo r).evalPasses 2 es : ℝ) ∧
            ((A.algo r).evalPasses 2 es : ℝ) ≤ maxMatchingSize G)
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + α) ≤ (S : ℝ)) ∧
    (0 < cAS ∧ ∀ (ε' : ℝ), 0 < ε' → ε' < 1 / 4 →
      ∀ (C k : Nat), ∃ n₀ : Nat, ∀ (n p S : Nat), n₀ ≤ n → 1 ≤ p →
        (S : ℝ) ≤ (C : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ k →
        ∀ (A : RandMultiPassStreamAlgo (Sym2 (Fin (2 * n))) ℕ S),
        (∀ (G : UndirGraph (Fin (2 * n))) (es : List (Sym2 (Fin (2 * n)))),
          es.toFinset = G.edges →
          (∑ r, if ((1 - ε') * (maxMatchingSize G : ℝ) ≤
              ((A.algo r).evalPasses p es : ℝ) ∧
              ((A.algo r).evalPasses p es : ℝ) ≤ maxMatchingSize G)
            then A.μ r else 0) ≥ 2 / 3) →
        cAS * (Real.log (1 / ε') / Real.log (1 / β)) ≤ (p : ℝ)) :=
  have hM3 := multipass_hpc_hidden_perm_tradeoff_synthesis hAKSY hA22 hα hAS23 hβ0 hβ1
  ⟨fun hk expGraph hexp A sA sB hsol =>
     kks15_maxcut_sqrt_streaming_lb hk expGraph hexp A sA sB hsol,
   (kk19_optimal_half_plus_eps_maxcut_lb hε hKK).2,
   (ack19_stoc_citation_and_pass_contrast hεK hKap).2.2.2,
   hAR hδ0 hδ1,
   ⟨hM3.2.2.2.2.1.1, hM3.2.2.2.2.1.2, hHPC.2⟩,
   hM3.2.2.2.2.2.1,
   hM3.2.2.2.2.2.2⟩

/-- **Grand Streaming & Complexity Barriers Capstone (Isolated `[Entailment.Consistent Peano]`):**
Bridges the full unconditional graph-streaming space-barrier pillar
(`unconditional_graph_streaming_space_barriers_atlas`) and information-theoretic engines
(`streaming_info_theoretic_engines_atlas`) with the consistency-guarded non-natural-proofs and
four-barrier theorems of `NaturalProofsBarrier` and `GrandBarrierSynthesis` (`switchedHardTable`,
`pa_cannot_prove_no_contradiction_trigger`, `four_barrier_and_escape_route_synthesis`). -/
theorem grand_streaming_and_complexity_barriers_capstone [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (n t k S : Nat) (ht : 3 ≤ t), 128 * t * k ≤ n →
      ∀ (A : RandOnePassStreamAlgo (Sym2 (GCCVert n)) Bool S),
      A.SolvesTwoParty gccAliceEdges (gccBobEdges (by omega : 0 < t))
        (BHHPromise (n := n) (t := t) (k := k)) (1 / 3) →
      n ^ (t - 1) < (16 * (S + 3)) ^ t) ∧
    (∀ (k : Nat), 0 < k →
      (∃ P : OneWayQuantumProtocol (Fin (64 * k) → Bool) (BHMInput (64 * k) k),
        P.SolvesWithError BHMPromise (1 / 3) ∧ P.qubits ≤ 13 * Nat.clog 2 (64 * k)) ∧
      (∀ c : Nat, HasRandOneWayCost (BHMPromise (n := 64 * k) (k := k)) c (1 / 3) →
        64 * k < 128 * (c + 3) ^ 2 + 256)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {r t : Nat} (D : RSDecomposition V r t),
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) < ((t * r : Nat) : ℝ) →
      ¬∃ φ : Fin t → V → ZMod 2, HasF2CutIndicators D.M φ) ∧
    (∀ (r n : Nat) (hn : 0 < n) (target : Fin n) (P : PCInstance r n),
      ((pcStreamAlgo r n hn target).evalPasses r (pcEdgeStream P) = true ↔
        pcChase P r ⟨0, hn⟩ = target)) ∧
    (∀ (n S : Nat) (hn : 0 < n)
      (A : RandMultiPassStreamAlgo (Sym2 (PCVert 2 (2 * n))) Bool S),
      (∀ (x : Fin n → Bool) (i : Fin n),
        1 - (1 / 6 : ℝ) ≤ A.successProb 1
          (indexReachAliceStream x ++ indexReachBobStream hn i) (x i)) →
      2 * n ≤ 9 * S) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedGuardASTSentence) ∧
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : GrandBarrierSynthesis.Word) (m T : Nat) (w : GrandBarrierSynthesis.Word),
        w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : GrandBarrierSynthesis.Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨unconditional_graph_streaming_space_barriers_atlas.1,
   streaming_info_theoretic_engines_atlas.2.1,
   gkst_f2_cut_falsifier_vs_rs_bridge.2.1,
   unconditional_graph_streaming_space_barriers_atlas.2.2.2.2.2.1,
   lnw14_turnstile_vs_graph_edge_arrival_separation.2.2.2.2.2.2,
   switchedHardTable_genuinely_hard_in_nat.2.2,
   pa_cannot_prove_no_contradiction_trigger.2.1,
   four_barrier_and_escape_route_synthesis.1.2,
   four_barrier_and_escape_route_synthesis.2.2.2.1⟩

end PNP.GraphStreamingSpaceBarriersAtlas
