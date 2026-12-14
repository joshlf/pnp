/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HPV77ComputationDAGPebbleCore
import PNP.Cook74PyramidPebbleLowerBoundCore
import PNP.AggarwalVitterExternalSortingCore
import PNP.BD22DAGVisitBoundaryCore
import PNP.BD22UniversalBoundaryBoundsCore
import PNP.BD22VisitPartitionIOTheorem

/-!
# Bilardi-De Stefani (2022) Atlas: The DAG Visit Approach for Pebbling and I/O Lower Bounds

This top-level atlas integrates the complete formalization of Gianfranco Bilardi and Lorenzo De
Stefani, *"The DAG Visit Approach for Pebbling and I/O Lower Bounds"* (*FSTTCS 2022*, LIPIcs Vol.
250, Art. 7, pp. 7:1-7:23, `https://doi.org/10.4230/LIPIcs.FSTTCS.2022.7`; full version
`https://arxiv.org/abs/2210.01897`), across three clean public anchor bridges and a unified
`BD22ScopeRecord`:

1. **Core I (`PNP.BD22DAGVisitBoundaryCore`):**
   - `VisitDAG`, reversal `rev`, induced subgraphs `induce`, paths, reachability, descendants,
     ancestors, DAG depth `dagDepth`, visit rules (`VisitRule`, `ruleTop`, `ruleSin`,
     `StandardRule`), visits (`IsVisit`), visit boundary `visitBoundary`, and boundary complexity
     `boundaryComplexity`.
   - Theorem 5 (`bd22_thm5_pebbling_lower_bound`, `bd22_thm5_hpv77_pebbleTrace_lb`): every
     black-pebbling schedule (or `HPV77.PebbleTrace`) of `G` has peak pebble count at least
     `boundaryComplexity (ofBoundedDAG G).rev r`.
   - Lemma 6 (`bd22_lem6_visit_from_pebbling_schedule`): conversely, every `r`-visit of
     `(ofBoundedDAG G).rev` is realized as the extracted visit of a complete pebbling schedule.
   - Lemma 8 (`bd22_lem8_boundary_empty_after_visit`) and Theorem 9
     (`bd22_thm9_general_depth_upper_bound`): exact empty-remainder boundary property and general
     depth upper bound `boundaryComplexity G r ≤ (G.maxOutDeg - 1) * G.dagDepth + 1` (with the
     restored `+ 1` additive term).
2. **Core II (`PNP.BD22UniversalBoundaryBoundsCore`):**
   - Theorem 10 / arXiv Theorem 14 (`bd22_thm10_singleton_upper_bound`): universal singleton-rule
     bound `boundaryComplexity G (ruleSin G) ^ 2 ≤ 196 * G.maxOutDeg * Fintype.card V` via the
     repaired inclusive peeling set `K_l = {u_l} ∪ reach_{r^(sin)}(u_l | prev)` (`γ = 3/4`,
     `c = 14`), avoiding the `K_{1, d_out}` Case 2.2.a bug.
   - Lemma 11 and Theorem 12 / arXiv Theorem 16 (`bd22_thm12a_top_deg0`, `bd22_thm12b_top_deg1`,
     `bd22_thm12c_top_nat_upper_bound`, `bd22_thm12c_top_log_corollary`): chain-peeling proof of
     `boundaryComplexity G (ruleTop G) ≤ 1` for all `d_out ≤ 1` DAGs (including merging in-trees),
     plus the pure-`ℕ` bound `D ^ (boundaryComplexity G (ruleTop G) - 1) ≤ (Fintype.card V) ^ (D - 1)`
     and its `Real.logb 2` corollary for `2 ≤ D`.
   - Tight families and exponential rule separation: `q`-pyramid (`bd22_thm9_qPyramid_singleton_lb`),
     `q`-arborescence (`bd22_thm10_qArb_top_exact`), and `fig4SepDAG h` achieving exact
     `boundaryComplexity (fig4SepDAG h) (ruleSin _) = 2` (correcting the FSTTCS text claim of `1`)
     versus `boundaryComplexity (fig4SepDAG h) (ruleTop _) = h + 1 = Nat.log 2 (n + 2) - 1`.
   - Five concrete counterexample controls for the excluded boundary cases (`c ≤ 13`, extra `+1`
     peel at `c = 14`, star `K_{1, d}` peeling failure, merging in-tree `d_out = 1, d_in = 2`,
     and `fig4SepDAG 1` having `b_{r^(sin)} = 2 ≠ 1`).
3. **Core III (`PNP.BD22VisitPartitionIOTheorem`):**
   - Lemma 14 / Theorem 15 (`bd22_lem14_visit_partition`, `bd22_thm15_io_lower_bound`): inline
     two-level cache red-blue I/O model (`IOComp G M`) with sentinel timestamp `τ_0 = T` and
     mandatory `Disjoint G.inputs G.outputs` guard.
   - Theorem 17 / arXiv Theorem 21 (`bd22_thm17_hong_kung_generalization`): full proofs of both
     omitted monotonicity lemmas (`minPD` and `sms` `+1` bounds) and recovery of the Hong-Kung
     `S`-partition lower bound `M * (hkMinPartition G (2 * M) - 1) ≤ comp.total` under `1 ≤ M`.
   - Diamond DAG separation (`bd22_diamond_hk_collapse`, `bd22_lem22_diamond_monotone_rays`,
     `bd22_thm23_diamond_io_lower_bound`, `bd22_thm24_diamond_tile_upper_bound`): Hong-Kung
     collapses to `hkMinPartition = 1` (bound `0`), whereas the visit-partition method establishes
     `2 * (b / (2 * M)) ^ 2 * M ≤ comp.total` (fixing the dropped square in FSTTCS), matching the
     explicit tile algorithm `A*` bound `comp.total ≤ 4 * M * ((b + M - 3) / (M - 2)) ^ 2` for
     `3 ≤ M`.
   - Two I/O counterexample controls (`isolatedDAG (M + 1)` zero-write witness for `I ∩ O ≠ ∅`,
     and `edge2DAG` impossibility of a `0`-partition for `M = 0`).
4. **Public Anchor Bridges (`Section 1`):**
   - `PNP.HPV77ComputationDAGPebbleCore` (`BoundedDAG`, `PebbleTrace`, `maxPebbles`),
   - `PNP.Cook74PyramidPebbleLowerBoundCore` (`cook74_pyramid_exact_min_space`),
   - `PNP.AggarwalVitterExternalSortingCore` (`hong_kung_loomis_whitney_3d`).
-/

set_option autoImplicit false

namespace PNP.BD22DAGVisitPebblingAtlas

open PNP.HPV77ComputationDAGPebbleCore
open PNP.Cook74PathSystemCore
open PNP.Cook74PyramidPebbleLowerBoundCore
open PNP.AggarwalVitterExternalSortingCore
open PNP.BD22DAGVisitBoundaryCore
open PNP.BD22UniversalBoundaryBoundsCore
open PNP.BD22VisitPartitionIOTheorem

/-! ## Section 1: Clean Public Anchor Bridges -/

/-- **Bridge 1 (`HPV77` Computation-DAG Pebbling ↔ BD22 Visit Boundary Duality):**
Links every `HPV77ComputationDAGPebbleCore.BoundedDAG` and `PebbleTrace` directly to BD22's
boundary-complexity lower bound (Theorem 5) and converse realization (Lemma 6). -/
theorem bd22_anchor_hpv77_pebble_bridge :
    (∀ {n d : ℕ} {G : BoundedDAG n d} (r : VisitRule (ofBoundedDAG G).rev)
        (sched : CompletePebbleSchedule G),
      boundaryComplexity (ofBoundedDAG G).rev r ≤ peakPebbles ∅ sched.moves) ∧
    (∀ {n d : ℕ} {G : BoundedDAG n d} {o : Fin n}
        (_ : (ofBoundedDAG G).outputs = {o})
        (r : VisitRule (ofBoundedDAG G).rev) (tr : PebbleTrace G o),
      boundaryComplexity (ofBoundedDAG G).rev r ≤ tr.maxPebbles) ∧
    (∀ {n d : ℕ} (G : BoundedDAG n d) (r : VisitRule (ofBoundedDAG G).rev)
        {ψ : List (Fin n)} (_ : IsVisit (ofBoundedDAG G).rev r ψ),
      ∃ sched : CompletePebbleSchedule G, extractVisit G r sched.moves = ψ) :=
  ⟨fun r sched => bd22_thm5_pebbling_lower_bound r sched,
   fun huniq r tr => bd22_thm5_hpv77_pebbleTrace_lb huniq r tr,
   bd22_lem6_visit_from_pebbling_schedule⟩

/-- **Bridge 2 (`Cook '74` Pyramid / Tree / Chain Pebbling ↔ BD22 Tight Families & Rule
Separation):**
Juxtaposes Cook's exact marking-game pebble hierarchy on pyramids (`h + 1 = Θ(√n)`), complete
binary trees (`h + 1 = Nat.log 2 (n + 1)`), and chains (`1`) with BD22's exact boundary-complexity
families: `q`-pyramids under `r^(sin)`, `q`-arborescences under `r^(top)`, all `d_out ≤ 1` DAGs,
and `fig4SepDAG h` separating `b_{r^(sin)} = 2` from `b_{r^(top)} = h + 1 = Nat.log 2 (n + 2) - 1`.
-/
theorem bd22_anchor_cook74_pyramid_tree_bridge :
    ((∀ h : ℕ,
        HasMinPebbleSpace (pyramidPS h) (h + 1) ∧
        (h + 1) ^ 2 ≤ 2 * pyramidSize h ∧
        2 * pyramidSize h ≤ 2 * (h + 1) ^ 2) ∧
     (∀ h : ℕ,
        HasMinPebbleSpace (completeBinTree h) (h + 1) ∧
        binTreeSize h = 2 ^ (h + 1) - 1 ∧
        h + 1 = Nat.log 2 (binTreeSize h + 1)) ∧
     (∀ m : ℕ, HasMinPebbleSpace (chainPS m) 1) ∧
     (∀ C k : ℕ, ∃ h : ℕ, C * (Nat.log 2 (pyramidSize h) + 1) ^ k < h + 1)) ∧
    (∀ {q b : ℕ}, 2 ≤ q → 2 ≤ b →
      (q - 1) * (b - 1) + 1 ≤
        boundaryComplexity (qPyramidDAG q b).rev (ruleSin (qPyramidDAG q b).rev)) ∧
    (∀ {q h : ℕ}, 2 ≤ q → 1 ≤ h →
      boundaryComplexity (qArbDAG q h) (ruleTop (qArbDAG q h)) = (q - 1) * h + 1) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V},
      G.maxOutDeg ≤ 1 → boundaryComplexity G (ruleTop G) ≤ 1) ∧
    (∀ {h : ℕ}, 1 ≤ h →
      boundaryComplexity (fig4SepDAG h) (ruleSin (fig4SepDAG h)) = 2 ∧
      boundaryComplexity (fig4SepDAG h) (ruleTop (fig4SepDAG h)) = h + 1 ∧
      Nat.log 2 (Fintype.card (Fig4Vert h) + 2) - 1 = h + 1) :=
  ⟨cook74_pyramid_exact_min_space,
   fun hq hb => bd22_thm9_qPyramid_singleton_lb hq hb,
   fun hq hh => bd22_thm10_qArb_top_exact hq hh,
   fun h1 => bd22_thm12b_top_deg1 h1,
   fun hh => ⟨bd22_fig4_singleton_exact hh, bd22_fig4_top_exact hh, log2_card_fig4Vert _⟩⟩

/-- **Bridge 3 (`Aggarwal-Vitter / Hong-Kung '81` ↔ BD22 `S`-Partition Generalization and Diamond
DAG Separation):**
Unites the pure-`ℕ` 3D Loomis-Whitney combinatorial core of Hong-Kung '81
(`hong_kung_loomis_whitney_3d`) with BD22's strict generalization of the Hong-Kung `S`-partition
method (Theorem 17 under `1 ≤ M`) and the strict separation on `diamondDAG b`, where Hong-Kung
collapses to `hkMinPartition = 1` (bound `0`) while BD22 pins `IO(diamondDAG b, M) = Θ(b^2 / M)`
with matching lower (Theorem 23) and constructive tile upper (Theorem 24) bounds. -/
theorem bd22_anchor_hong_kung_diamond_bridge :
    (∀ (n : ℕ) (T : Finset (Fin n × Fin n × Fin n)),
      let U_A := T.image fun p => (p.1, p.2.2)
      let U_B := T.image fun p => (p.2.2, p.2.1)
      let U_C := T.image fun p => (p.1, p.2.1)
      T.card ^ 2 ≤ U_A.card * U_B.card * U_C.card) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) {M : ℕ},
      1 ≤ M → Disjoint G.inputs G.outputs → ∀ comp : IOComp G M,
        M * (hkMinPartition G (2 * M) - 1) ≤ comp.total) ∧
    (∀ {b S : ℕ}, 1 ≤ b → 1 ≤ S →
      IsHKPartition (diamondDAG b) S [Finset.univ] ∧ hkMinPartition (diamondDAG b) S = 1) ∧
    (∀ {b M : ℕ}, 1 ≤ M → 2 ≤ b → ∀ comp : IOComp (diamondDAG b) M,
      (b / (2 * M)) ^ 2 * M ≤ comp.writes ∧
      (b / (2 * M)) ^ 2 * M ≤ comp.reads ∧
      2 * (b / (2 * M)) ^ 2 * M ≤ comp.total ∧
      (2 * M ∣ b → b ^ 2 ≤ 2 * M * comp.total)) ∧
    (∀ {b M : ℕ}, 3 ≤ M → 2 ≤ b →
      ∃ comp : IOComp (diamondDAG b) M,
        comp.total ≤ 4 * M * ((b + M - 3) / (M - 2)) ^ 2) :=
  ⟨fun n T => hong_kung_loomis_whitney_3d n T,
   fun {_ _ _} G {_} hM hdisj comp => (bd22_thm17_hong_kung_generalization G hM).2 hdisj comp,
   fun hb hS => bd22_diamond_hk_collapse hb hS,
   fun hM hb comp => bd22_thm23_diamond_io_lower_bound hM hb comp,
   fun hM hb => bd22_thm24_diamond_tile_upper_bound hM hb⟩

/-! ## Section 2: Unified Scope Record -/

/-- Complete `Prop`-valued specification record bundling every main theorem and repaired
counterexample control of Bilardi-De Stefani (2022) across Cores I-III. -/
structure BD22ScopeRecord : Prop where
  -- Theorem 5 & Lemma 6: black-pebbling lower bound, HPV77 trace bridge, and visit realization.
  pebbling_visit_duality :
    (∀ {n d : ℕ} {G : BoundedDAG n d} (r : VisitRule (ofBoundedDAG G).rev)
        (sched : CompletePebbleSchedule G),
      boundaryComplexity (ofBoundedDAG G).rev r ≤ peakPebbles ∅ sched.moves) ∧
    (∀ {n d : ℕ} {G : BoundedDAG n d} {o : Fin n}
        (_ : (ofBoundedDAG G).outputs = {o})
        (r : VisitRule (ofBoundedDAG G).rev) (tr : PebbleTrace G o),
      boundaryComplexity (ofBoundedDAG G).rev r ≤ tr.maxPebbles) ∧
    (∀ {n d : ℕ} (G : BoundedDAG n d) (r : VisitRule (ofBoundedDAG G).rev)
        {ψ : List (Fin n)} (_ : IsVisit (ofBoundedDAG G).rev r ψ),
      ∃ sched : CompletePebbleSchedule G, extractVisit G r sched.moves = ψ)
  -- Lemma 8 (empty-remainder property) & Theorem 9 (depth bound with restored `+ 1`).
  general_depth_upper_bound :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (r : VisitRule G)
        {ψ : List V} (_ : IsVisitSeq G r ψ) (v : V)
        {ψ' : List { x : V // x ∈ enabledReach G r ψ v }}
        (_ : IsVisit (G.induce (enabledReach G r ψ v)) (inducedRule G r ψ v) ψ')
        (_ : visitBoundary G r ψ.toFinset ⊆ enabledReach G r ψ v),
      visitBoundary G r (ψ ++ ψ'.map Subtype.val).toFinset = ∅) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (r : VisitRule G),
      boundaryComplexity G r ≤ (G.maxOutDeg - 1) * G.dagDepth + 1)
  -- Theorem 10 / arXiv Theorem 14: universal singleton bound `b_{r^(sin)}(G)^2 ≤ 196 * d_out * n`.
  singleton_universal_upper_bound :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V),
      boundaryComplexity G (ruleSin G) ^ 2 ≤ 196 * G.maxOutDeg * Fintype.card V
  -- Lemma 11 & Theorem 12 (a, b, c): `d_out = 0`, chain-peeling `d_out ≤ 1`, and pure-`ℕ` + log
  -- upper bounds for `2 ≤ D`.
  topological_universal_bounds :
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V},
      G.maxOutDeg = 0 → boundaryComplexity G (ruleTop G) = 0) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V},
      G.maxOutDeg ≤ 1 → boundaryComplexity G (ruleTop G) ≤ 1) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V},
      G.maxOutDeg = 1 → boundaryComplexity G (ruleTop G) = 1) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V} {D : ℕ},
      2 ≤ D → 1 ≤ Fintype.card V → G.maxOutDeg ≤ D →
      D ^ (boundaryComplexity G (ruleTop G) - 1) ≤ (Fintype.card V) ^ (D - 1)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V} {D : ℕ},
      2 ≤ D → 1 ≤ Fintype.card V → G.maxOutDeg ≤ D →
      (boundaryComplexity G (ruleTop G) : ℝ) ≤
        ((D - 1 : ℕ) : ℝ) / Real.logb 2 (D : ℝ) * Real.logb 2 (Fintype.card V : ℝ) + 1)
  -- Tight families (`q`-pyramid, `q`-arborescence) and `fig4SepDAG` exponential separation.
  tight_families_and_separation :
    (∀ {q b : ℕ}, 2 ≤ q → 2 ≤ b →
      (q - 1) * (b - 1) + 1 ≤
        boundaryComplexity (qPyramidDAG q b).rev (ruleSin (qPyramidDAG q b).rev)) ∧
    (∀ {q h : ℕ}, 2 ≤ q → 1 ≤ h →
      boundaryComplexity (qArbDAG q h) (ruleTop (qArbDAG q h)) = (q - 1) * h + 1) ∧
    (∀ {h : ℕ}, 1 ≤ h →
      boundaryComplexity (fig4SepDAG h) (ruleSin (fig4SepDAG h)) = 2 ∧
      boundaryComplexity (fig4SepDAG h) (ruleTop (fig4SepDAG h)) = h + 1 ∧
      Nat.log 2 (Fintype.card (Fig4Vert h) + 2) - 1 = h + 1)
  -- Lemma 14, Theorem 15, and Theorem 17 (Hong-Kung `S`-partition generalization under `1 ≤ M`).
  visit_partition_io_and_hong_kung :
    (∀ {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V} {M qW qR : ℕ},
      Disjoint G.inputs G.outputs → (r : VisitRule G.rev) →
      (∀ ψ : List V, IsVisit G.rev r ψ →
        ∃ P : SegPartition ψ.length, qW ≤ writeLB G r ψ P M ∧ qR ≤ readLB G ψ P M) →
      ∀ comp : IOComp G M,
        qW ≤ comp.writes ∧
        max qR (qW + G.inputs.card - G.outputs.card) ≤ comp.reads ∧
        qW + max qR (qW + G.inputs.card - G.outputs.card) ≤ comp.total) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) {M : ℕ},
      1 ≤ M →
      (∀ ψ : List V, IsVisit G.rev (ruleTop G.rev) ψ →
        ∃ P : SegPartition ψ.length,
          M * (hkMinPartition G (2 * M) - 1) ≤
            writeLB G (ruleTop G.rev) ψ P M + readLB G ψ P M) ∧
      (Disjoint G.inputs G.outputs → ∀ comp : IOComp G M,
        M * (hkMinPartition G (2 * M) - 1) ≤ comp.total))
  -- Diamond DAG Hong-Kung collapse, Lemma 22 rays, Theorem 23 lower bound, Theorem 24 tile upper.
  diamond_separation_and_upper_bound :
    (∀ {b S : ℕ}, 1 ≤ b → 1 ≤ S →
      IsHKPartition (diamondDAG b) S [Finset.univ] ∧ hkMinPartition (diamondDAG b) S = 1) ∧
    (∀ {b M : ℕ} (hM : 1 ≤ M) {ψ : List (Fin b × Fin b)},
      IsVisit (diamondDAG b).rev (tileRule b M hM) ψ →
      ∀ tx ty : Fin (b / (2 * M)),
        ∃ (p : ℕ) (hp : p < ψ.length) (W : Finset (Fin b × Fin b)),
          0 < p ∧
          inTile b M tx.val ty.val (ψ.get ⟨p, hp⟩) ∧
          W.card = 2 * M ∧
          (∀ w ∈ W, inTile b M tx.val ty.val w) ∧
          W ⊆ visitBoundary (diamondDAG b).rev (tileRule b M hM) (ψ.take p).toFinset) ∧
    (∀ {b M : ℕ}, 1 ≤ M → 2 ≤ b → ∀ comp : IOComp (diamondDAG b) M,
      (b / (2 * M)) ^ 2 * M ≤ comp.writes ∧
      (b / (2 * M)) ^ 2 * M ≤ comp.reads ∧
      2 * (b / (2 * M)) ^ 2 * M ≤ comp.total ∧
      (2 * M ∣ b → b ^ 2 ≤ 2 * M * comp.total)) ∧
    (∀ {b M : ℕ}, 3 ≤ M → 2 ≤ b →
      ∃ comp : IOComp (diamondDAG b) M,
        comp.total ≤ 4 * M * ((b + M - 3) / (M - 2)) ^ 2)
  -- All seven concrete counterexample controls certifying necessity of repaired guards & constants.
  repaired_counterexample_controls :
    (∀ γ c : ℚ, 0 < γ → c ≤ 13 →
      ¬ (2 * γ + 1 / γ + 1 ≤ c ∧ c ^ 2 ≤ 2 * (c - (2 * γ + 1 / γ + 1)) ^ 2)) ∧
    (∀ γ : ℚ, 0 < γ →
      ¬ (2 * γ + 1 / γ + 2 ≤ 14 ∧ (14 : ℚ) ^ 2 ≤ 2 * (14 - (2 * γ + 1 / γ + 2)) ^ 2)) ∧
    (∀ {d : ℕ}, 1 ≤ d →
      boundaryComplexity (starDAG d) (ruleSin (starDAG d)) = d ∧
      boundaryComplexity ((starDAG d).induce
        (Finset.univ.filter fun v : Fin (d + 1) => 0 < v.val)) (ruleSin _) = 0) ∧
    (mergeInTree3.maxOutDeg = 1 ∧ mergeInTree3.maxInDeg = 2 ∧
      boundaryComplexity mergeInTree3 (ruleTop mergeInTree3) = 1) ∧
    (Fintype.card (Fig4Vert 1) = 6 ∧
      boundaryComplexity (fig4SepDAG 1) (ruleSin (fig4SepDAG 1)) = 2 ∧
      boundaryComplexity (fig4SepDAG 1) (ruleSin (fig4SepDAG 1)) ≠ 1 ∧
      boundaryComplexity (fig4SepDAG 1) (ruleTop (fig4SepDAG 1)) = 2) ∧
    (∀ M : ℕ, ∃ (comp : IOComp (isolatedDAG (M + 1)) M) (ψ : List (Fin (M + 1)))
        (P : SegPartition ψ.length),
      ¬ Disjoint (isolatedDAG (M + 1)).inputs (isolatedDAG (M + 1)).outputs ∧
      IsVisit (isolatedDAG (M + 1)).rev (ruleTop _) ψ ∧
      comp.writes = 0 ∧
      1 ≤ writeLB (isolatedDAG (M + 1)) (ruleTop _) ψ P M) ∧
    (Disjoint edge2DAG.inputs edge2DAG.outputs ∧
      (∀ U : Finset (Fin 2), U.Nonempty → 1 ≤ sms edge2DAG U) ∧
      (∀ parts : List (Finset (Fin 2)), ¬ IsHKPartition edge2DAG 0 parts))

/-- Constructive witness proving every component of `BD22ScopeRecord`. -/
theorem bd22_scope_record_holds : BD22ScopeRecord where
  pebbling_visit_duality := bd22_anchor_hpv77_pebble_bridge
  general_depth_upper_bound :=
    ⟨bd22_lem8_boundary_empty_after_visit,
     bd22_thm9_general_depth_upper_bound⟩
  singleton_universal_upper_bound := bd22_thm10_singleton_upper_bound
  topological_universal_bounds :=
    ⟨fun h0 => bd22_thm12a_top_deg0 h0,
     fun h1 => bd22_thm12b_top_deg1 h1,
     fun h1 => bd22_thm12b_top_deg1_exact h1,
     fun hD hV hdeg => bd22_thm12c_top_nat_upper_bound hD hV hdeg,
     fun hD hV hdeg => bd22_thm12c_top_log_corollary hD hV hdeg⟩
  tight_families_and_separation :=
    ⟨fun hq hb => bd22_thm9_qPyramid_singleton_lb hq hb,
     fun hq hh => bd22_thm10_qArb_top_exact hq hh,
     fun hh => ⟨bd22_fig4_singleton_exact hh, bd22_fig4_top_exact hh, log2_card_fig4Vert _⟩⟩
  visit_partition_io_and_hong_kung :=
    ⟨fun hdisj r hpart comp => bd22_thm15_io_lower_bound hdisj r hpart comp,
     bd22_thm17_hong_kung_generalization⟩
  diamond_separation_and_upper_bound :=
    ⟨fun hb hS => bd22_diamond_hk_collapse hb hS,
     by
       intro b M hM ψ hψ tx ty
       obtain ⟨p, hp, W, hpos, htile, _, hcard, hWtile, hWB⟩ :=
         bd22_lem22_diamond_monotone_rays hM hψ tx ty
       exact ⟨p, hp, W, hpos, htile, hcard, hWtile, hWB⟩,
     fun hM hb comp => bd22_thm23_diamond_io_lower_bound hM hb comp,
     fun hM hb => bd22_thm24_diamond_tile_upper_bound hM hb⟩
  repaired_counterexample_controls :=
    ⟨bd22_ctrl_E1_c13_fails,
     bd22_ctrl_P2_1_extra_peel_breaks_c14,
     fun hd => bd22_ctrl_P2_1_star_peeling_fails hd,
     bd22_ctrl_E3_mergeInTree3,
     bd22_ctrl_E9_fig4_h1,
     bd22_ctrl_E6_isolated_zero_writes,
     bd22_ctrl_Thm17_M0_no_partition⟩

/-! ## Section 3: Master Synthesis Theorem -/

/-- **Master Synthesis Theorem (`bd22_dag_visit_pebbling_atlas`):**
Jointly establishes the complete Bilardi-De Stefani (2022) DAG-visit framework (`BD22ScopeRecord`)
together with all three public anchor bridges (`HPV77` pebbling traces, `Cook '74` pyramid/tree
hierarchy, and `Hong-Kung '81` Loomis-Whitney / `S`-partition vs. Diamond DAG I/O separation). -/
theorem bd22_dag_visit_pebbling_atlas :
    BD22ScopeRecord ∧
    (∀ {n d : ℕ} {G : BoundedDAG n d} {o : Fin n}
        (_ : (ofBoundedDAG G).outputs = {o})
        (r : VisitRule (ofBoundedDAG G).rev) (tr : PebbleTrace G o),
      boundaryComplexity (ofBoundedDAG G).rev r ≤ tr.maxPebbles) ∧
    (∀ h : ℕ, HasMinPebbleSpace (pyramidPS h) (h + 1) ∧
      HasMinPebbleSpace (completeBinTree h) (h + 1)) ∧
    (∀ (n : ℕ) (T : Finset (Fin n × Fin n × Fin n)),
      let U_A := T.image fun p => (p.1, p.2.2)
      let U_B := T.image fun p => (p.2.2, p.2.1)
      let U_C := T.image fun p => (p.1, p.2.1)
      T.card ^ 2 ≤ U_A.card * U_B.card * U_C.card) :=
  ⟨bd22_scope_record_holds,
   bd22_anchor_hpv77_pebble_bridge.2.1,
   fun h => ⟨(cook74_pyramid_exact_min_space.1 h).1, (cook74_pyramid_exact_min_space.2.1 h).1⟩,
   bd22_anchor_hong_kung_diamond_bridge.1⟩

end PNP.BD22DAGVisitPebblingAtlas
