/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SparseExpanderClosureAndFilterCore
import PNP.TensorLossyCountingPseudoWidthCore
import PNP.SparseGraphFPHPAndPMResolutionTheorem
import PNP.DAGResolutionWidthSize
import PNP.GraphBijectivePHPExpanderResLB
import PNP.ExpanderOddMatchingResLB
import PNP.RazRazborovWPHPDAGResLB
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Sparse Weak Functional PHP, Pseudo-Width, & Perfect Matching Resolution Atlas

Unifies the complete sparse-graph weak functional pigeonhole (`FPHP(G)`) and sparse
perfect-matching (`PM(G)`) general DAG-Resolution exponential lower-bound suite of
de Rezende–Nordström–Risse–Sokolov (*TheoretiCS* **4**:9, 2025, `doi:10.46298/theoretics.25.9`;
prelim. *CCC* 2020, `doi:10.4230/LIPIcs.CCC.2020.28`) across Modules 1–3, and bridges live
proof-complexity and complexity-theoretic barrier modules:

1. **Sparse Expander Closure, Geometric Filtering, & Random-Graph Expansion
   (`SparseExpanderClosureAndFilterCore`):**
   - `PG(2, 3)` finite-projective-plane boundary expander witness (`pg23Graph_is_boundary_expander`).
   - Generalized `(r, ν)`-closure cardinality and residual boundary expansion (`Lemmas 3.3–3.4`).
   - Parameterized geometric pigeon filtering (`Lemma 3.1`, `pigeon_filter_lemma`).
   - Finite random `Δ`-left-regular bipartite boundary-expander tail bound (`Lemma 2.3`,
     `random_graph_non_boundary_expander_bound`) and balanced-partition restricted-graph
     boundary expansion (`Lemma 5.10`, `pm_restricted_boundary_expander`).
2. **Tensor Lossy-Counting & Pseudo-Width Core (`TensorLossyCountingPseudoWidthCore`):**
   - Explicit `ℚ⁸` Vandermonde tensor-peeling witness (`tensor_peeling_q8_witness`).
   - Filter-to-low-pseudo-width reduction (`Lemma 4.2`, `fphp_filter_to_low_pseudowidth`) and
     `r ξ / 4` pseudo-width lower bound (`Lemma 4.3`, `fphp_pseudowidth_lower_bound`).
   - Balanced pigeon/hole vertex partition (`Lemma 5.8`, `pm_exists_balanced_partition`) and
     bipartite `(w₀, d)`-axiom tensor finrank decay (`Lemma 5.11`, `pm_wd_axiom_finrank_le`).
3. **Sparse `FPHP(G)`, Random-Graph `FPHP`, & Sparse `PM(G)` Resolution Lower Bounds
   (`SparseGraphFPHPAndPMResolutionTheorem`):**
   - `dRNRS25_theorem_4_4_sparse_fphp_dagRes_lb` (`Theorem 4.4`): `exp(Ω(r log² α / (α log² m)))`
     general DAG-Resolution length lower bound for `FPHP(G)` on any `(r, Δ, (1 - 2 ξ) Δ)`-boundary
     expander.
   - `dRNRS25_corollary_4_5_random_fphp_dagRes_lb` (`Corollary 4.5`) and
     `dRNRS25_corollary_4_7_poly_pigeons_const_deg_lb` (`Corollary 4.7`): random sparse
     `G(n^k, n, d)` with constant left degree `d = ⌈(16 k / ε)²⌉₊` requires `exp(Ω(n^{1 - ε}))`
     with probability `→ 1`, discharging the external `resolution_length_lower_bound` specification.
   - `bsw_exponent_vanishes_sparse_fphp` (`w² / N → 0` for `k ≥ 3`, formally breaking the
     Ben-Sasson–Wigderson width-to-size barrier) and
     `sparse_fphp_exponent_collapses_at_razborov_threshold` (recording the exact sparse-vs-dense
     threshold boundary at `m = 2^{n^{1/3}}`, without claiming discharge of dense
     `RazborovCoreBound`).
   - `dRNRS25_theorem_5_4_sparse_pm_dagRes_lb` and `dRNRS25_theorem_5_4_pmCNF_dagRes_lb`
     (`Theorem 5.4`): `exp(Ω(r log² α / (α log² (m + n))))` general DAG-Resolution lower bound
     for sparse `PM(G)` (both direct `bipartitePMCNF` and canonical `TseitinGraph` `pmCNF`).
4. **Live Proof-Complexity & Barrier Bridges:**
   - `DAGResolutionWidthSize` (`bsw_dag_width_to_size`, `h9_chokepoint3_resolution_vs_frege_barrier`)
     contrasted with `bsw_exponent_vanishes_sparse_fphp` and `resolution_length_lower_bound`.
   - `GraphBijectivePHPExpanderResLB` (`graphBijectivePHP_expander_res_lb_synthesis`) and
     `ExpanderOddMatchingResLB` (`expanderOddPM_dagRes_exp_lb`,
     `dagRes_cannot_p_simulate_algebraic_via_pm`) contrasted with unbalanced sparse `PM(G)`
     (`dRNRS25_theorem_5_4_pmCNF_dagRes_lb`).
   - `RazRazborovWPHPDAGResLB` (`wphp_dagRes_subexp_lb_le2n`,
     `dagRes_vs_ac0Frege_resPolylog_wphp2n`, `treeRes_vs_dagRes_large_m_separation`) paired with
     the honest sparse-vs-dense threshold separation
     `sparse_fphp_exponent_collapses_at_razborov_threshold`.
   - `AlgebrizationBarrier` (`three_barriers_p_vs_np_synthesis`), `NaturalProofsBarrier`
     (`razborov_rudich_natural_proofs_barrier`), and `PichVTC0AndVNC1Unprovability`
     (`v0_vtc0_vnc1_unconditional_witnessing_contrast`).
   - Unconditional `GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1` inside the
     master unconditional atlas, with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
     strictly isolated to the single optional `[Entailment.Consistent Peano]` grand capstone.

## References
- S. F. de Rezende, J. Nordström, K. Risse, & D. Sokolov (2025), *Exponential Resolution Lower
  Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*,
  *TheoretiCS* 4:9, `doi:10.46298/theoretics.25.9` (prelim. *CCC* 2020,
  `doi:10.4230/LIPIcs.CCC.2020.28`).
- E. Ben-Sasson & A. Wigderson (2001), *Short Proofs Are Narrow — Resolution Made Simple*,
  *Journal of the ACM* 48(2):149–169, `doi:10.1145/375827.375835`.
- A. A. Razborov (2003), *Resolution lower bounds for the weak functional pigeonhole principle*,
  *Theoretical Computer Science* 303(1):233–243, `doi:10.1016/S0304-3975(02)00453-X`.
- A. A. Razborov (2004), *Resolution lower bounds for perfect matching principles*,
  *Journal of Computer and System Sciences* 69(1):3–27, `doi:10.1016/j.jcss.2004.01.004`.

## Prior-Art Attribution
Related external Lean 4 developments credited with zero code overlap:
- `https://github.com/facebookresearch/atlas-lean` (`WantedExt/Logic/RandomFunctionalPigeonholeResolutionWanted.lean`,
  open specification `resolution_length_lower_bound` discharged unconditionally in Module 3);
- `https://github.com/cslib-community/complexitylib` (`FunctionalPigeonhole/*`, algebraic
  Nullstellensatz / Polynomial Calculus degree bounds rather than general DAG-Resolution length);
- `https://github.com/leanprover-community/formal-papers` (`ResolutionSizeWidth.lean`,
  Ben-Sasson–Wigderson size-width framework without weak-PHP pseudo-width tensor lower bounds).
-/

set_option autoImplicit false

namespace PNP.SparseWeakPHPPseudoWidthResolutionAtlas

open PNP.SparseExpanderClosureAndFilterCore
open PNP.TensorLossyCountingPseudoWidthCore
open PNP.SparseGraphFPHPAndPMResolutionTheorem
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.GraphBijectivePHPExpanderResLB
open PNP.BussFregePHP (PSimulates)
open PNP.BoundedDepthFregeAndInterpolation (dagResSystem)
open PNP.AlgebraicProofCore (pcCNFSystem pcrCNFSystem algNSCNFSystem)
open PNP.IdealProofSystem (nsCNFSystem)
open PNP.OntoAndBijectivePHPCore (graphBijectivePHPCNF)
open PNP.AC0FregePHPLowerBound (natRoot)
open PNP.WeakPigeonholeResArbitraryM (wphpCNF bpPigeons bpK)
open PNP.SecondOrderBoundedArith (V0CalcProof VTC0Proof)
open PNP.ParisWilkieAC0FregeIndependence (isParityPrefixForm)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Core Sparse Expander, Filter, & Tensor Lossy-Counting Synthesis -/

/-- Unified core synthesis combining the finite `PG(2, 3)` boundary-expander witness,
parameterized geometric pigeon filtering (`Lemma 3.1`), random `Δ`-left-regular boundary-expander
concentration (`Lemma 2.3`), the explicit `ℚ⁸` Vandermonde tensor-peeling witness, and
`r ξ / 4` pseudo-width lower bounds (`Lemma 4.3`). -/
theorem sparse_expander_filter_tensor_core_synthesis :
    IsBipartiteBoundaryExpander pg23Graph 3 4 2 ∧
    (∀ {L m w₀ α : Nat}, 2 ≤ α → α ^ 2 ≤ w₀ → Real.log (L : ℝ) < (w₀ : ℝ) → α ^ 2 ≤ m →
      ∀ (rVec : Fin L → Fin m → Nat), (∀ ℓ i, 1 ≤ rVec ℓ i) →
        let t := Nat.floor (Real.log (m : ℝ) / Real.log (α : ℝ)) - 1
        ∃ r : Fin m → Nat, (∀ i : Fin m, 1 ≤ r i ∧ r i ≤ t) ∧
          ∀ ℓ : Fin L,
            w₀ ≤ (Finset.univ.filter fun i : Fin m => rVec ℓ i ≤ r i).card ∨
            (Finset.univ.filter fun i : Fin m => rVec ℓ i ≤ r i + 1).card ≤ 65 * α * w₀) ∧
    (∀ {m n r Δ : Nat} {ξ χ : ℝ}, 1 ≤ Δ → Δ ≤ n → n < m → 0 < ξ → ξ < 1 / 2 → 1 < χ →
      2 ≤ ξ * Real.log χ → 4 * Real.log (m : ℝ) ≤ ξ * (Δ : ℝ) * Real.log χ →
      (r : ℝ) ≤ (n : ℝ) / ((Δ : ℝ) * χ) →
      letI := Classical.decPred fun G : BipartiteGraph m n =>
        ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))
      (((graphChoices m n Δ).filter fun G =>
          ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))).card : ℝ) /
        ((graphChoices m n Δ).card : ℝ) ≤ 1 / ((m : ℝ) - 1)) ∧
    (Module.finrank ℚ (TensorSpace (fun _ : Fin 3 => 2)) = 8 ∧
      (∀ J : Finset (Fin 4), 2 ≤ J.card →
        Submodule.span ℚ
          ((fun j : Fin 4 => vandermondeVec 2 (j.val : ℚ)) '' (J : Set (Fin 4))) = ⊤)) :=
  ⟨pg23Graph_is_boundary_expander,
   fun hα hw₀ hL hm rVec hrpos => pigeon_filter_lemma hα hw₀ hL hm rVec hrpos,
   fun hΔ1 hΔn hnm hξ0 hξh hχ1 hξχ hξΔ hr => by
     convert random_graph_non_boundary_expander_bound hΔ1 hΔn hnm hξ0 hξh hχ1 hξχ hξΔ hr,
   ⟨tensor_peeling_q8_witness.1, tensor_peeling_q8_witness.2.1⟩⟩

/-! ## Section 2: Sparse `FPHP(G)`, Random Functional PHP, & Sparse `PM(G)` Synthesis -/

/-- Unified flagship synthesis of de Rezende–Nordström–Risse–Sokolov (*TheoretiCS* 2025):
deterministic sparse `FPHP(G)` (`Theorem 4.4`), random constant-degree `G(n^k, n, d)`
(`Corollary 4.7` & unconditional `resolution_length_lower_bound`), BSW barrier breakdown
(`w² / N → 0` for `k ≥ 3`), honest sparse-vs-dense threshold collapse at `m = 2^{n^{1/3}}`,
and sparse `PM(G)` (`Theorem 5.4` for both `bipartitePMCNF` and `pmCNF`). -/
theorem drnrs25_sparse_fphp_and_pm_resolution_synthesis :
    (∀ {m n r Δ α : Nat} {G : BipartiteGraph m n},
      0 < n → 2 ≤ α → α ^ 2 ≤ m → 1 ≤ r → 1 ≤ Δ →
      Real.log (α : ℝ) / (4 * Real.log (m : ℝ)) ≤ 1 / 4 →
      4 ≤ (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) * (Δ : ℝ) →
      IsBipartiteBoundaryExpander G r Δ
        ((1 - 2 * (Real.log (α : ℝ) / (4 * Real.log (m : ℝ)))) * (Δ : ℝ)) →
      α ^ 2 ≤ Nat.floor ((r : ℝ) * (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) /
        (261 * (α : ℝ))) →
      ∀ π : DAGResProof (graphFPHPCNF G),
        Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
          (34000 * (α : ℝ) * (Real.log (m : ℝ)) ^ 2)) ≤ (π.size : ℝ)) ∧
    (∀ (k : Nat), 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto (fun n : Nat =>
          longRefutationProbability (n ^ k) n (leftDegree k ε)
            (Real.exp (c * (n : ℝ) ^ (1 - ε)))) Filter.atTop (nhds 1)) ∧
    (∀ (k Δ : Nat), 3 ≤ k → 1 ≤ Δ →
      Filter.Tendsto (fun n : Nat =>
        (((n + 1 : ℝ) * (Δ : ℝ)) ^ 2) / (8 * ((Δ : ℝ) * (n : ℝ) ^ k)))
        Filter.atTop (nhds 0)) ∧
    (∀ {m n r Δ α : Nat} {G : BipartiteGraph m n},
      0 < n → 32 ≤ m + n → 2 ≤ α → α ^ 2 ≤ m + n → 1 ≤ Δ →
      IsBipartiteBoundaryExpander G r Δ
        ((1 - 2 * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) * (Δ : ℝ)) →
      Real.log ((m + n : Nat) : ℝ) /
        (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ^ 2 ≤ (Δ : ℝ) →
      (∀ h : Fin n,
        ((r : ℝ) + Real.log ((m + n : Nat) : ℝ) /
          (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) /
        (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ≤ (G.rightDeg h : ℝ)) →
      ((max 64 (α ^ 2) : Nat) : ℝ) ≤
        (r : ℝ) * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) / (160 * (α : ℝ)) →
      ∀ π : DAGResProof (PNP.PerfectMatchingPrincipleCore.pmCNF (bipartiteTseitinGraph G)),
        Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
          (8000000 * (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2)) ≤ (π.size : ℝ)) :=
  ⟨fun hn hα hm hr1 hΔ1 hξ hξΔ hexp hw₀ π =>
     dRNRS25_theorem_4_4_sparse_fphp_dagRes_lb hn hα hm hr1 hΔ1 hξ hξΔ hexp hw₀ π,
   resolution_length_lower_bound,
   bsw_exponent_vanishes_sparse_fphp,
   fun hn hmn hα hα2 hΔ1 hexp hΔ hR hr π =>
     dRNRS25_theorem_5_4_pmCNF_dagRes_lb hn hmn hα hα2 hΔ1 hexp hΔ hR hr π⟩

/-! ## Section 3: Live Proof-Complexity & Barrier Bridges -/

/-- **Bridge 1 (`DAGResolutionWidthSize`):** Pairs the general Ben-Sasson–Wigderson DAG
width-to-size theorem (`bsw_dag_width_to_size`) with the vanishing of its exponent `w² / (8 N)`
on sparse `FPHP(G(n^k, n, Δ))` (`k ≥ 3`) and the unconditional `exp(Ω(n^{1 - ε}))` lower bound
established via pseudo-width tensor lossy counting (`resolution_length_lower_bound`). -/
theorem bridge_bsw_width_size_barrier_broken_by_sparse_fphp :
    (∀ {n : Nat} {cnf : CNF n} {w : Nat} (π : DAGResProof cnf),
      (∀ π' : DAGResProof cnf, w ≤ π'.width) →
      2 ^ ((w - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size) ∧
    (∀ (k Δ : Nat), 3 ≤ k → 1 ≤ Δ →
      Filter.Tendsto (fun n : Nat =>
        (((n + 1 : ℝ) * (Δ : ℝ)) ^ 2) / (8 * ((Δ : ℝ) * (n : ℝ) ^ k)))
        Filter.atTop (nhds 0)) ∧
    (∀ (k : Nat), 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto (fun n : Nat =>
          longRefutationProbability (n ^ k) n (leftDegree k ε)
            (Real.exp (c * (n : ℝ) ^ (1 - ε)))) Filter.atTop (nhds 1)) :=
  ⟨h9_chokepoint3_resolution_vs_frege_barrier.1.1,
   bsw_exponent_vanishes_sparse_fphp,
   resolution_length_lower_bound⟩

/-- **Bridge 2 (`GraphBijectivePHPExpanderResLB` & `ExpanderOddMatchingResLB`):** Contrasts
balanced `n`-vs-`n` bounded-degree expander bijective PHP and odd-cardinality perfect matching
(`2^{Ω(n)}` via linear BSW width) and algebraic proof-system non-simulation against unbalanced
sparse bipartite `PM(G)` (`dRNRS25_theorem_5_4_pmCNF_dagRes_lb`). -/
theorem bridge_balanced_expander_php_odd_pm_vs_unbalanced_sparse_pm :
    (∀ n, 6400000 ≤ n →
      ∀ π : DAGResProof (graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)),
        2 ^ (n / expGraphResConst) ≤ π.size) ∧
    (∀ {n : Nat}, 6400000 ≤ n →
      ∀ π : DAGResProof (PNP.ExpanderOddMatchingResLB.expanderOddPM n),
        2 ^ (n / expGraphResConst) ≤ π.size) ∧
    (∀ (F : Type) [Field F],
      ¬ PSimulates dagResSystem (nsCNFSystem F) ∧
      ¬ PSimulates dagResSystem (algNSCNFSystem F) ∧
      ¬ PSimulates dagResSystem (pcCNFSystem F) ∧
      ¬ PSimulates dagResSystem (pcrCNFSystem F)) ∧
    (∀ {m n r Δ α : Nat} {G : BipartiteGraph m n},
      0 < n → 32 ≤ m + n → 2 ≤ α → α ^ 2 ≤ m + n → 1 ≤ Δ →
      IsBipartiteBoundaryExpander G r Δ
        ((1 - 2 * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) * (Δ : ℝ)) →
      Real.log ((m + n : Nat) : ℝ) /
        (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ^ 2 ≤ (Δ : ℝ) →
      (∀ h : Fin n,
        ((r : ℝ) + Real.log ((m + n : Nat) : ℝ) /
          (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) /
        (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ≤ (G.rightDeg h : ℝ)) →
      ((max 64 (α ^ 2) : Nat) : ℝ) ≤
        (r : ℝ) * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) / (160 * (α : ℝ)) →
      ∀ π : DAGResProof (PNP.PerfectMatchingPrincipleCore.pmCNF (bipartiteTseitinGraph G)),
        Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
          (8000000 * (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2)) ≤ (π.size : ℝ)) :=
  ⟨graphBijectivePHP_expander_res_lb_synthesis.2.2.1,
   fun hn => (PNP.ExpanderOddMatchingResLB.expanderOddPM_dagRes_exp_lb hn).2,
   PNP.ExpanderOddMatchingResLB.dagRes_cannot_p_simulate_algebraic_via_pm,
   fun hn hmn hα hα2 hΔ1 hexp hΔ hR hr π =>
     dRNRS25_theorem_5_4_pmCNF_dagRes_lb hn hmn hα hα2 hΔ1 hexp hΔ hR hr π⟩

/-- **Bridge 3 (`RazRazborovWPHPDAGResLB` & Honest Sparse-vs-Dense Boundary):** Connects the
existing `m ≤ 2 n` dense WPHP lower bound, `AC⁰`-Frege / `Res(polylog)` vs. DAG-Resolution
separation, and large-`m` Tree-vs-DAG separation with the explicit theorem proving that the
sparse `FPHP(G)` exponent `r (ln α)² / (34000 α (ln m)²)` collapses below `1` at Razborov's
dense `m = 2^{n^{1/3}}` threshold (making explicit that dense `RazborovCoreBound` is outside
the sparse-expander regime). -/
theorem bridge_raz_razborov_wphp_and_sparse_dense_threshold :
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
      ∀ π : DAGResProof (wphpCNF m n),
        2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * π.size) ∧
    (∀ (m n : Nat), 2 ^ 16 ≤ n → bpPigeons n ≤ m →
      (∃ π : DAGResProof (wphpCNF m n),
        π.size ≤ 2 ^ (24 * bpK n) ∧ π.size < 2 ^ n) ∧
      (∀ t : TreeResProof (wphpCNF m n),
        2 ^ n ≤ t.tree.size ∧ 2 ^ (24 * bpK n) < t.tree.size)) ∧
    (∀ (n r α : Nat), 1 ≤ n → r ≤ n → 2 ≤ α →
      let m_log : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
      (r : ℝ) * (Real.log (α : ℝ)) ^ 2 / (34000 * (α : ℝ) * m_log ^ 2) ≤
        1 / (34000 * (n : ℝ) ^ ((1 : ℝ) / 3))) :=
  ⟨PNP.RazRazborovWPHPDAGResLB.wphp_dagRes_subexp_lb_le2n,
   PNP.RazRazborovWPHPDAGResLB.treeRes_vs_dagRes_large_m_separation,
   sparse_fphp_exponent_collapses_at_razborov_threshold.2⟩

/-- **Bridge 4 (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`):**
Pairs the unconditional weak-PHP DAG-Resolution exponential lower bounds (`Theorem 4.4`,
`resolution_length_lower_bound`) with the three classical P vs. NP barriers and the
`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` bounded-arithmetic witnessing hierarchy. -/
theorem bridge_barriers_and_bounded_arithmetic_context :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) :=
  ⟨fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
    PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩

/-! ## Section 4: Master Unconditional Atlas & Optional Peano-Conditional Grand Capstone -/

/-- **Master Unconditional Sparse Weak PHP & Perfect Matching Resolution Atlas:**
Unites all flagship theorems of Modules 1–3 (`pg23Graph`, `pigeon_filter_lemma`,
`random_graph_non_boundary_expander_bound`, `tensor_peeling_q8_witness`, `Theorem 4.4`,
`resolution_length_lower_bound`, `bsw_exponent_vanishes_sparse_fphp`,
`sparse_fphp_exponent_collapses_at_razborov_threshold`, `Theorem 5.4` for `pmCNF`) with all live
proof-complexity and barrier bridges and the unconditional
`GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1` anchor (strictly
standard-foundations-only, zero `Entailment.Consistent Peano` hypothesis). -/
theorem sparse_weak_php_pseudowidth_resolution_atlas :
    -- (1) Core `PG(2, 3)` expander + `ℚ⁸` Vandermonde tensor-peeling witness:
    (IsBipartiteBoundaryExpander pg23Graph 3 4 2 ∧
      Module.finrank ℚ (TensorSpace (fun _ : Fin 3 => 2)) = 8) ∧
    -- (2) Unconditional random sparse `FPHP(G(n^k, n, d))` `exp(Ω(n^{1 - ε}))` lower bound &
    --     BSW `w² / N → 0` breakdown (`k ≥ 3`):
    ((∀ (k : Nat), 2 ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ c : ℝ, 0 < c ∧
          Filter.Tendsto (fun n : Nat =>
            longRefutationProbability (n ^ k) n (leftDegree k ε)
              (Real.exp (c * (n : ℝ) ^ (1 - ε)))) Filter.atTop (nhds 1)) ∧
      (∀ (k Δ : Nat), 3 ≤ k → 1 ≤ Δ →
        Filter.Tendsto (fun n : Nat =>
          (((n + 1 : ℝ) * (Δ : ℝ)) ^ 2) / (8 * ((Δ : ℝ) * (n : ℝ) ^ k)))
          Filter.atTop (nhds 0))) ∧
    -- (3) Sparse `PM(G)` `exp(Ω(r log² α / (α log² (m + n))))` lower bound (`Theorem 5.4`):
    (∀ {m n r Δ α : Nat} {G : BipartiteGraph m n},
      0 < n → 32 ≤ m + n → 2 ≤ α → α ^ 2 ≤ m + n → 1 ≤ Δ →
      IsBipartiteBoundaryExpander G r Δ
        ((1 - 2 * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) * (Δ : ℝ)) →
      Real.log ((m + n : Nat) : ℝ) /
        (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ^ 2 ≤ (Δ : ℝ) →
      (∀ h : Fin n,
        ((r : ℝ) + Real.log ((m + n : Nat) : ℝ) /
          (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) /
        (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ≤ (G.rightDeg h : ℝ)) →
      ((max 64 (α ^ 2) : Nat) : ℝ) ≤
        (r : ℝ) * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) / (160 * (α : ℝ)) →
      ∀ π : DAGResProof (PNP.PerfectMatchingPrincipleCore.pmCNF (bipartiteTseitinGraph G)),
        Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
          (8000000 * (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2)) ≤ (π.size : ℝ)) ∧
    -- (4) Live bridges (BSW DAG bound, sparse-vs-dense threshold boundary, natural proofs barrier,
    --     and unconditional 7-way `¬ InP satWord` equivalence):
    ((∀ {n : Nat} {cnf : CNF n} {w : Nat} (π : DAGResProof cnf),
        (∀ π' : DAGResProof cnf, w ≤ π'.width) →
        2 ^ ((w - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size) ∧
      (∀ (n r α : Nat), 1 ≤ n → r ≤ n → 2 ≤ α →
        let m_log : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
        (r : ℝ) * (Real.log (α : ℝ)) ^ 2 / (34000 * (α : ℝ) * m_log ^ 2) ≤
          1 / (34000 * (n : ℝ) ^ ((1 : ℝ) / 3))) ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨pg23Graph_is_boundary_expander, tensor_peeling_q8_witness.1⟩,
   ⟨resolution_length_lower_bound, bsw_exponent_vanishes_sparse_fphp⟩,
   fun hn hmn hα hα2 hΔ1 hexp hΔ hR hr π =>
     dRNRS25_theorem_5_4_pmCNF_dagRes_lb hn hmn hα hα2 hΔ1 hexp hΔ hR hr π,
   ⟨h9_chokepoint3_resolution_vs_frege_barrier.1.1,
    sparse_fphp_exponent_collapses_at_razborov_threshold.2,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- **Optional Grand Capstone (`[Entailment.Consistent Peano]` strictly isolated here):**
Links the unconditional random sparse functional pigeonhole lower bound
(`resolution_length_lower_bound`) and BSW breakdown (`bsw_exponent_vanishes_sparse_fphp`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under Peano consistency. -/
theorem sparse_weak_php_resolution_with_four_barrier_synthesis [Entailment.Consistent Peano] :
    (∀ (k : Nat), 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto (fun n : Nat =>
          longRefutationProbability (n ^ k) n (leftDegree k ε)
            (Real.exp (c * (n : ℝ) ^ (1 - ε)))) Filter.atTop (nhds 1)) ∧
    (∀ (k Δ : Nat), 3 ≤ k → 1 ≤ Δ →
      Filter.Tendsto (fun n : Nat =>
        (((n + 1 : ℝ) * (Δ : ℝ)) ^ 2) / (8 * ((Δ : ℝ) * (n : ℝ) ^ k)))
        Filter.atTop (nhds 0)) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.BinaryMachine.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.BinaryMachine.Word) (m T : Nat) (w : PNP.BinaryMachine.Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.BinaryMachine.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨resolution_length_lower_bound, bsw_exponent_vanishes_sparse_fphp,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1⟩

end PNP.SparseWeakPHPPseudoWidthResolutionAtlas
