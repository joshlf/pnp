/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGPSSW23ShortCycleDecompCore
import PNP.CGPSSW23CorrelatedCycleSparsifierCore
import PNP.CGPSSW23GraphicalSketchAndResistanceTheorem
import PNP.DynamicExpanderPruningAndMSFAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.KRV09CutMatchingExpanderDecompCore

/-!
# Short-Cycle Decompositions, Correlated Cycle Sparsifiers, and Spectral Sketches Atlas

This integration atlas unites the three foundational short-cycle graph sparsification and
spectral-sketch cores (`CGPSSW '23`, *SIAM J. Comput.* **52**(1), 2023,
`doi:10.1137/19M1247632`), bridges them directly to dynamic expander pruning, static spectral
expanders, and proof-complexity lower bounds, and connects the unconditional suite to the
complexity-barrier infrastructure using **zero direct `Mathlib.*` imports**.

1. **Pillar I — Short-Cycle Decompositions (`CGPSSW23ShortCycleDecompCore`):**
   - `Theorem 3.10` (`naiveCycleDecomposition_exists`): every finite simple graph has an
     edge-disjoint `(2 * n, 2 * Nat.log2 n)`-short-cycle decomposition;
   - `Algorithm 2` / `Lemma 4.3`: greedy bipartition (`totalVol / 4 ≤ cut S Sᶜ`) and bipartite
     even-cycle parity (`bipartite_cycle_even_length`);
   - `Lemma 8.2` (`partialCycleDecomp_lift`) and `Theorem 3.11` (`naiveCycleDecompAlgSpec`),
     together with finite `K_4` and `K_{3,3}` decomposition witnesses.
2. **Pillar II — Correlated Cycle Sparsification (`CGPSSW23CorrelatedCycleSparsifierCore`):**
   - `Eq. (5)` directed Eulerian symmetrization (`eulerian_symmetrized_laplacian_eq`) and
     `Fact 2.1` (`specApprox_loewner_iff`, `specApprox_congr`);
   - Foster leverage filtering (`foster_high_leverage_card_bound`), deterministic degree
     preservation (`halfCycleFlow_deg_eq`), Eulerian flip balance (`eulerian_cycle_flip_balance`),
     and `Lemma 5.3` (`matrix_cauchy_schwarz_sum_le`);
   - Centered `Lemma 6.2` energy cancellation (`signedCycleQuad_abs_le`, `sum_cycleQuad_sq_le`),
     `Lemma 6.3` finite Rademacher Bernstein inequality (`rademacher_bernstein_bound`), and the
     `C_6 ⊂ K_{3,3}` zero-variance (`Var_cyc = 0`) vs. positive independent-edge variance witness.
3. **Pillar III — Spectral Sketches, Effective Resistances, & Schur Complements
   (`CGPSSW23GraphicalSketchAndResistanceTheorem`):**
   - `Fact 2.2` pseudoinverse equivalence (`specApprox_pinv_iff`) and Loewner inversion
     antitonicity (`posDef_inv_le_inv`);
   - Verified `Lemma 6.8` `Q⁺` spectral-sketch sandwich (`spectral_sketch_pinv_sandwich`, both
     `≈_{4ε}` and `≈_{7ε}`), explicit primary-paper `(1 - 4ε) ≥ e^{-5ε}` counterexample, and
     rational `C_4 + I_4` witness (`c4PlusEye_lemma_6_8_witness`);
   - Unconditional Cheeger inequalities (`expander_cheeger_quadForm_ge` / `Lemma 6.6` and
     `cheeger_normalized_spectral_gap` / `Lemma 6.5`), Rayleigh–Foster edge bound, and
     `Theorem 3.6` / `Corollary 3.7` graphical spectral sketch and resistance oracle interfaces;
   - Exact `Lemma 7.3` biclique matching variance (`biclique_matching_variance_identity`, plus
     `K_{2,2}` witness), `Theorem 3.8` Schur resistance preservation
     (`schur_effective_resistance_exact`), and `Corollary 3.9` (`laplacian_cofactor_scale`).
4. **Pillar IV — Static-to-Dynamic Bridges, Prior-Art Scope Attribution, & Complexity Barriers:**
   - Bridges `CGPSSW '23` Cheeger quadratic bounds and `INW '94` spectral `cubeExpander`s with
     `SW '19` deterministic online expander pruning and dynamic `MSF` threshold equivalence;
   - Pairs the unconditional `CGPSSW '23` core and prior-art attribution guards (explicitly
     crediting Spielman–Srivastava `doi:10.1137/080734029`, Batson–Spielman–Srivastava
     `doi:10.1137/090772873`, Spielman–Teng `doi:10.1137/08074489x`, Kyng–Sachdeva
     `doi:10.1109/focs.2016.68`, Durfee–Gao–Goranci–Peng `doi:10.1145/3313276.3316379`, and
     Chen–Goranci–Henzinger–Peng–Saranurak `doi:10.1109/focs46700.2020.00109`) with all four
     Peano-free barriers (`AlgebrizationBarrier`, `NaturalProofsBarrier`,
     `PichVTC0AndVNC1Unprovability`) and ONE isolated `Peano`-consistent capstone
     (`short_cycle_spectral_sketches_grand_barrier_capstone`) via `GrandBarrierSynthesis`.

## References

- Timothy Chu, Yu Gao, Richard Peng, Sushant Sachdeva, Saurabh Sawlani, and Junxing Wang (2023),
  *Graph sparsification, spectral sketches, and faster resistance computation via short cycle
  decompositions*, *SIAM Journal on Computing* 52(1):115–190 (`doi:10.1137/19M1247632`).
- Rohit Khandekar, Satish Rao, and Umesh Vazirani (2009), *Graph partitioning using single
  commodity flows*, *Journal of the ACM* 56(4):Article 19 (`doi:10.1145/1538902.1538903`).
- Thatchaphol Saranurak and Di Wang (2019), *Expander Decomposition and Pruning: Faster,
  Stronger, and Simpler*, *SODA 2019*, pp. 2616–2635 (`doi:10.1137/1.9781611975482.162`).
- David Durfee, Yu Gao, Gramoz Goranci, and Richard Peng (2019), *Fully dynamic spectral vertex
  sparsifiers and applications*, *STOC 2019*, pp. 914–925 (`doi:10.1145/3313276.3316379`).
- Li Chen, Gramoz Goranci, Monika Henzinger, Richard Peng, and Thatchaphol Saranurak (2020),
  *Fast dynamic cuts, distances and effective resistances via vertex sparsifiers*, *FOCS 2020*,
  pp. 1135–1146 (`doi:10.1109/focs46700.2020.00109`).
- Daniel A. Spielman and Nikhil Srivastava (2011), *Graph sparsification by effective
  resistances*, *SIAM Journal on Computing* 40(6):1913–1926 (`doi:10.1137/080734029`).
- Joshua Batson, Daniel A. Spielman, and Nikhil Srivastava (2012), *Twice-Ramanujan sparsifiers*,
  *SIAM Journal on Computing* 41(6):1704–1721 (`doi:10.1137/090772873`).
- Rasmus Kyng and Sushant Sachdeva (2016), *Approximate Gaussian elimination for Laplacians —
  fast, sparse, and simple*, *FOCS 2016*, pp. 573–582 (`doi:10.1109/focs.2016.68`).
-/

set_option autoImplicit false

namespace PNP.ShortCycleSpectralSketchesAtlas

open scoped BigOperators Matrix MatrixOrder
open Finset
open PNP.KRV09CutMatchingExpanderDecompCore
open PNP.CGPSSW23ShortCycleDecompCore
open PNP.CGPSSW23CorrelatedCycleSparsifierCore
open PNP.CGPSSW23GraphicalSketchAndResistanceTheorem

/-! ## Section 1: Short-cycle decomposition & correlated sparsifier synthesis -/

section ShortCycleAndCorrelatedSparsifierSynthesis

/-- **Pillar I Synthesis (`CGPSSW '23`, Short-Cycle Decompositions):**
Unites `Theorem 3.10` (`(2n, 2 log2 n)` decomposition for all finite simple graphs), greedy
half-edge bipartition (`totalVol / 4 ≤ cut S Sᶜ`), `Lemma 4.3` bipartite even-cycle parity,
`Lemma 8.2` porting contraction lift, and finite `K_4` / `K_{3,3}` decomposition witnesses. -/
theorem cgpssw23_short_cycle_decomp_pillar :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Nonempty (ShortCycleDecomp G (2 * Fintype.card V) (2 * Nat.log2 (Fintype.card V)))) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : FlowGraph V),
      ∃ S : Finset V, G.totalVol / 4 ≤ G.cut S Sᶜ) ∧
    (∀ {V : Type} [DecidableEq V] (C : GraphCycle V) (S : Finset V),
      (∀ i : Fin C.verts.length, (C.verts[i.1]'i.2 ∈ S) ↔ (C.nextVert i ∉ S)) →
      Even C.len) ∧
    (∀ {lBar kBar mBar l : ℕ}, 1 ≤ lBar → ∀ {cycleLens : List ℕ},
      (∀ c ∈ cycleLens, c ≤ l) → kBar ≤ cycleLens.sum + mBar →
      (∀ c ∈ cycleLens, c * lBar ≤ l * lBar) ∧
        kBar - mBar ≤ (cycleLens.map (· * lBar)).sum) ∧
    (k33C6.InGraph k33Graph ∧ Even k33C6.len ∧ k33C6.len = 6 ∧
      k33C4.InGraph k33Graph ∧ k33C4.len = 2 * Nat.log2 6) ∧
    (k4ShortCycleWitness.cycles.foldl (fun s C => s \ C.edges) k4Graph.edgeFinset).card = 3 :=
  ⟨fun G => naiveCycleDecomposition_exists G,
   fun G => greedy_bipartition_half_edges G,
   fun C S hcross => bipartite_cycle_even_length C S hcross,
   fun {_ _ _ _} hl {_} hle hcov => partialCycleDecomp_lift hl hle hcov,
   ⟨k33_cycle_decomp_witness.1, k33_cycle_decomp_witness.2.1, k33_cycle_decomp_witness.2.2.1,
    k33_cycle_decomp_witness.2.2.2.1, k33_cycle_decomp_witness.2.2.2.2.1⟩,
   false_friend_deduction_guard.2.2⟩

/-- **Pillar II Synthesis (`CGPSSW '23`, Correlated Cycle Sparsifiers):**
Unites Eulerian `Eq. (5)` undirectification, `Fact 2.1` Loewner characterization, Foster
high-leverage cardinality filtering, deterministic cycle degree preservation, Eulerian flip
balance, `Lemma 5.3` matrix Cauchy–Schwarz sum, centered `Lemma 6.2` energy cancellation,
`Lemma 6.3` finite Rademacher Bernstein, and the `C_6 ⊂ K_{3,3}` zero-variance (`Var_cyc = 0`)
vs. positive independent-edge variance witness. -/
theorem cgpssw23_correlated_cycle_sparsifier_pillar :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : DirFlowGraph V), G.IsEulerian →
      (1 / 2 : ℝ) • (G.dirLaplacian + G.dirLaplacianᵀ) = flowLaplacian G.undirect) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {δ : ℝ} {A B : Matrix V V ℝ},
      A.PosSemidef → B.PosSemidef →
      (SpecApprox δ A B ↔ Real.exp (-δ) • B ≤ A ∧ A ≤ Real.exp δ • B)) ∧
    (∀ {ι : Type} [DecidableEq ι] (E : Finset ι) (lev : ι → ℝ),
      (∀ e ∈ E, 0 ≤ lev e) → ∀ {B τ : ℝ}, ∑ e ∈ E, lev e ≤ B → 0 < τ →
      ((E.filter fun e => τ < lev e).card : ℝ) ≤ B / τ ∧
        ∀ e ∈ E \ (E.filter fun e => τ < lev e), lev e ≤ τ) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (C : GraphCycle V), Even C.len →
      ∀ par : Bool, ∀ v : V, (halfCycleFlow C par).deg v = (cycleToFlowGraph C).deg v) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V]
      (C : GraphCycle V) (orient : Fin C.verts.length → Bool) (cw : Bool) (v : V),
      (dirCycleOfWeights C orient (fun i => if orient i == cw then 2 else 0)
        (fun i => by split_ifs <;> norm_num)).outDeg v -
      (dirCycleOfWeights C orient (fun i => if orient i == cw then 2 else 0)
        (fun i => by split_ifs <;> norm_num)).inDeg v =
      (dirCycleOfWeights C orient (fun _ => 1) (fun _ => zero_le_one)).outDeg v -
      (dirCycleOfWeights C orient (fun _ => 1) (fun _ => zero_le_one)).inDeg v) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (C : GraphCycle V), Even C.len →
      ∀ (par : Bool) (x : V → ℝ) (b : ℝ),
        |x ⬝ᵥ (signedCycleLaplacian C par *ᵥ x)| ≤
          2 * ∑ u ∈ C.verts.toFinset, (x u - b) ^ 2) ∧
    (∀ {t : ℕ} (a : Fin t → ℝ) {V M z : ℝ},
      0 < V → ∑ i : Fin t, a i ^ 2 ≤ V → 0 ≤ M → 0 ≤ z →
      (((Finset.univ : Finset (Fin t → Bool)).filter fun σ =>
        z ≤ |∑ i : Fin t, (if σ i then (1 : ℝ) else -1) * a i|).card : ℝ) ≤
      2 * (2 : ℝ) ^ t * Real.exp (- z ^ 2 / (2 * (V + M * z / 3)))) ∧
    ((∀ par : Bool, ∀ v : Fin 6, (k33SampleFlow par).deg v = 3) ∧
      (∑ σ : Fin 6 → Bool, (k33IndepDeg0 σ - 3) ^ 2) / 64 = 2 ∧
      (∑ σ : Fin 6 → Bool, (k33IndepCutL σ - 9) ^ 2) / 64 = 6) :=
  ⟨fun G hE => DirFlowGraph.eulerian_symmetrized_laplacian_eq G hE,
   fun hA hB => specApprox_loewner_iff hA hB,
   fun {_} _ E lev hnn {_ _} hB hτ => (foster_high_leverage_card_bound E lev hnn hB hτ).2,
   fun C hC par v => halfCycleFlow_deg_eq C hC par v,
   fun C orient cw v => eulerian_cycle_flip_balance C orient cw v,
   fun C hC par x b => signedCycleQuad_abs_le C hC par x b,
   fun {_} a {_ _ _} hV_pos hV hM hz => rademacher_bernstein_bound a hV_pos hV hM hz,
   ⟨fun par v => (k33_c6_zero_variance_witness.1 par v).1,
    k33_indep_edge_variance_positive⟩⟩

end ShortCycleAndCorrelatedSparsifierSynthesis

/-! ## Section 2: Graphical spectral sketches, resistances, & Schur determinants -/

section SpectralSketchesResistanceAndSchurSynthesis

/-- **Pillar III Synthesis (`CGPSSW '23`, Spectral Sketches, Resistances, & Schur Complements):**
Unites `Fact 2.2` pseudoinverse equivalence, verified `Lemma 6.8` `Q⁺` sandwich (`≈_{4ε}` and
`≈_{7ε}`) with its `(1 - 4ε) < e^{-5ε}` counterexample and `C_4 + I_4` witness, unconditional
Cheeger bounds (`Lemmas 6.5 & 6.6`), Rayleigh–Foster edge bound, `Theorem 3.6` / `Corollary 3.7`
resistance sketch reduction, exact `Lemma 7.3` biclique matching variance + `K_{2,2}` witness,
`Theorem 3.8` Schur resistance exactness, and `Corollary 3.9` determinant scaling. -/
theorem cgpssw23_spectral_sketches_and_schur_pillar :
    (∀ {V : Type} [Fintype V] [DecidableEq V] {δ : ℝ}, 0 ≤ δ →
      ∀ {P Q : Matrix V V ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef),
        SpecApprox δ P Q ↔ SpecApprox δ (pinvMat hP.1) (pinvMat hQ.1)) ∧
    (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 10 ∧ 1 - 4 * ε < Real.exp (-5 * ε)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {ε : ℝ}, 0 < ε → ε ≤ 1 / 10 →
      ∀ {P Q : Matrix V V ℝ} (hPQ : SpecApprox (Real.sqrt ε) P Q) (x : V → ℝ),
        (Real.exp (-ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ≤
            (pinvMat hPQ.2.2.1.1 *ᵥ x) ⬝ᵥ (Q *ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ∧
          (pinvMat hPQ.2.2.1.1 *ᵥ x) ⬝ᵥ (Q *ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ≤
            Real.exp ε * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x))) →
        (Real.exp (-4 * ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ≤
            x ⬝ᵥ (pinvMat hPQ.2.2.2.1.1 *ᵥ x) ∧
          x ⬝ᵥ (pinvMat hPQ.2.2.2.1.1 *ᵥ x) ≤
            Real.exp (4 * ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x))) ∧
        (Real.exp (-7 * ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)) ≤
            x ⬝ᵥ (pinvMat hPQ.2.2.2.1.1 *ᵥ x) ∧
          x ⬝ᵥ (pinvMat hPQ.2.2.2.1.1 *ᵥ x) ≤
            Real.exp (7 * ε) * (x ⬝ᵥ (pinvMat hPQ.2.2.1.1 *ᵥ x)))) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : FlowGraph V) {φ : ℝ},
      G.IsPhiExpander φ → ∀ x : V → ℝ,
        let bx : ℝ := if G.totalVol = 0 then 0 else (∑ u : V, G.deg u * x u) / G.totalVol
        ((1 / 2 : ℝ) * φ ^ 2) * ∑ u : V, G.deg u * (x u - bx) ^ 2 ≤
          x ⬝ᵥ (flowLaplacian G *ᵥ x)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : FlowGraph V) (u v : V),
      G.w u v * EffectiveResistance G u v ≤ 1) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] {ε : ℝ}, 0 < ε → ε ≤ 1 / 10 →
      ∀ {G H : FlowGraph V},
        SpecApprox (Real.sqrt ε) (flowLaplacian G) (flowLaplacian H) →
        (∀ u v : V,
          let z := pinvMat (flowLaplacian_isHermitian G) *ᵥ pairDemand u v
          Real.exp (-ε) * EffectiveResistance G u v ≤ z ⬝ᵥ (flowLaplacian H *ᵥ z) ∧
            z ⬝ᵥ (flowLaplacian H *ᵥ z) ≤ Real.exp ε * EffectiveResistance G u v) →
        ∀ u v : V,
          Real.exp (-7 * ε) * EffectiveResistance G u v ≤ EffectiveResistance H u v ∧
            EffectiveResistance H u v ≤ Real.exp (7 * ε) * EffectiveResistance G u v) ∧
    (∀ (r : ℕ), 2 ≤ r → ∀ (xA xB : Fin r → ℝ),
      let X : Equiv.Perm (Fin r) → ℝ := fun π => ∑ a : Fin r, xA a * xB (π a)
      let SA := ∑ a : Fin r, xA a
      let SB := ∑ b : Fin r, xB b
      let QA := ∑ a : Fin r, xA a ^ 2
      let QB := ∑ b : Fin r, xB b ^ 2
      (1 / ((Nat.factorial r : ℕ) : ℝ)) * ∑ π : Equiv.Perm (Fin r), (r * X π - SA * SB) ^ 2 =
        (r * QA - SA ^ 2) * (r * QB - SB ^ 2) / ((r : ℝ) - 1) ∧
      4 * ((1 / ((Nat.factorial r : ℕ) : ℝ)) * ∑ π : Equiv.Perm (Fin r), (r * X π - SA * SB) ^ 2) ≤
        8 * (r : ℝ) * QA * QB) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      {M : Matrix (Sum α β) (Sum α β) ℝ} (hM : M.PosSemidef) (hA : (blockTL M).PosDef)
      (d : β → ℝ),
      (∃ yT : β → ℝ, blockSchurComp M hA *ᵥ yT = d) →
      (Sum.elim 0 d) ⬝ᵥ (pinvMat hM.1 *ᵥ Sum.elim 0 d) =
        d ⬝ᵥ (pinvMat (blockSchurComp_posSemidef hM hA).1 *ᵥ d)) ∧
    (∀ {β : Type} [Fintype β] [DecidableEq β] {δ : ℝ} {P₀ Q₀ : Matrix β β ℝ},
      P₀.PosDef → Q₀.PosDef → SpecApprox δ P₀ Q₀ →
      Real.exp (-δ * (Fintype.card β : ℝ)) * Q₀.det ≤ P₀.det ∧
        P₀.det ≤ Real.exp (δ * (Fintype.card β : ℝ)) * Q₀.det) :=
  ⟨fun {_} _ _ {_} hδ {_ _} hP hQ => specApprox_pinv_iff hδ hP hQ,
   lemma_6_8_paper_bound_counterexample,
   fun {_} _ _ {_} hε0 hε10 {_ _} hPQ x hxQ => spectral_sketch_pinv_sandwich hε0 hε10 hPQ x hxQ,
   fun {_} _ _ G {_} hphi x => expander_cheeger_quadForm_ge G hphi x,
   fun G u v => effectiveResistance_mul_weight_le_one G u v,
   fun {_} _ _ {_} hε0 hε10 {_ _} hsp hquad u v =>
     sketch_and_sparsifier_implies_resistance_sparsifier hε0 hε10 hsp hquad u v,
   fun r hr xA xB =>
     ⟨(biclique_matching_variance_identity r hr xA xB).1,
      (biclique_matching_variance_identity r hr xA xB).2.2.2⟩,
   fun hM hA d hrange => schur_effective_resistance_exact hM hA d hrange,
   fun hP hQ hPQ => laplacian_cofactor_scale hP hQ hPQ⟩

end SpectralSketchesResistanceAndSchurSynthesis

/-! ## Section 3: Expander-sketch dynamic pruning & complexity-barrier bridges -/

section ExpanderSketchAndComplexityBarrierBridges

/-- **Bridge A (`CGPSSW '23` Cheeger Spectral Gap + `INW '94` Expanders + `SW '19` Pruning & `MSF`):**
For every hypercube dimension `m : ℕ` and spectral parameter `t ≥ 1`, the symmetrized `INW '94`
`cubeExpander` `H = labelledToFlowGraph (cubeExpander m (Nat.log 2 m + 1 + t))` simultaneously:
1. Satisfies the `CGPSSW '23` `Lemma 6.6` quadratic spectral gap
   `((1 / 2) * φ^2) * ∑ u, H.deg u * (x u - bx)^2 ≤ xᵀ L_H x` for all `x`, with
   `φ = (1 - 1 / 2^t) / 2 ≥ 1 / 4`;
2. Survives arbitrary adversarial edge-deletion sequences within `φ * H.totalVol / 20` under
   `SW '19` online expander pruning (`Φ_surv ≥ φ / 6`) and connects with the `KRV '09` / `NSW '17`
   / `CGLNPS '20` dynamic `MSF` threshold hierarchy (`dynamic_expander_pruning_and_msf_atlas`). -/
theorem cgpssw23_dynamic_expander_and_pruning_bridge (m t : ℕ) (ht : 1 ≤ t) :
    let ℓ := Nat.log 2 m + 1 + t
    let H := PNP.DynamicExpanderPruningAndMSFAtlas.labelledToFlowGraph
      (PNP.INW94SpectralExpanderCore.cubeExpander m ℓ)
    let φ : ℝ := (1 - 1 / (2 : ℝ) ^ t) / 2
    1 / 4 ≤ φ ∧ φ ≤ 1 ∧
    H.IsPhiExpander φ ∧
    (∀ x : PNP.INW94SpectralExpanderCore.Cube m → ℝ,
      let bx : ℝ := if H.totalVol = 0 then 0 else (∑ u, H.deg u * x u) / H.totalVol
      ((1 / 2 : ℝ) * φ ^ 2) * ∑ u, H.deg u * (x u - bx) ^ 2 ≤
        x ⬝ᵥ (flowLaplacian H *ᵥ x)) ∧
    (∀ ds : List (PNP.SW19ExpanderPruningUnitFlowCore.EdgeDeletion
        (PNP.INW94SpectralExpanderCore.Cube m)),
      (∀ u v, (PNP.SW19ExpanderPruningUnitFlowCore.deletedPrefixGraph ds ds.length).w u v ≤
          H.w u v) →
      PNP.SW19ExpanderPruningUnitFlowCore.deletedPrefixWeight ds ds.length ≤ φ * H.totalVol / 20 →
      ∃ (P : Fin (ds.length + 1) → Finset (PNP.INW94SpectralExpanderCore.Cube m))
        (hD : ∀ i : Fin (ds.length + 1), ∀ u v,
          (PNP.SW19ExpanderPruningUnitFlowCore.deletedPrefixGraph ds i.val).w u v ≤ H.w u v),
        P ⟨0, Nat.zero_lt_succ _⟩ = ∅ ∧
        (∀ i j : Fin (ds.length + 1), i.val ≤ j.val → P i ⊆ P j) ∧
        (∀ i : Fin (ds.length + 1),
          H.vol (P i) ≤ (8 / φ) * PNP.SW19ExpanderPruningUnitFlowCore.deletedPrefixWeight ds i.val ∧
          H.boundary (P i) ≤ 4 * PNP.SW19ExpanderPruningUnitFlowCore.deletedPrefixWeight ds i.val ∧
          (H.subGraph (PNP.SW19ExpanderPruningUnitFlowCore.deletedPrefixGraph ds i.val)
            (hD i)).IsInducedPhiExpander (P i)ᶜ (φ / 6))) := by
  intro ℓ H φ
  obtain ⟨hlo, hhi, hphi, hprun⟩ :=
    PNP.DynamicExpanderPruningAndMSFAtlas.inw94_cubeExpander_online_pruning_bridge m t ht
  exact ⟨hlo, hhi, hphi, fun x => expander_cheeger_quadForm_ge H hphi x, hprun⟩

/-- **Bridge B (Prior-Art Scope Guards + Static/Dynamic Proof Complexity + 4 Peano-Free Barriers):**
Unites all three prior-art deduction guards (short cycles vs. random `d`-regular / directed
cycles, correlated cycle sampling vs. independent resistance sampling & dynamic vertex sparsifiers,
and `Lemma 6.8` / `Lemma 7.3` constant improvements) with:
1. `PNP.DynamicExpanderPruningAndMSFAtlas.proof_complexity_static_vs_dynamic_pruning_bridge`;
2. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` (relativization & algebrization);
3. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` (Razborov–Rudich natural proofs);
4. `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant` and
   `v0_vtc0_vnc1_unconditional_witnessing_contrast` (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing tiers). -/
theorem cgpssw23_four_peano_free_barriers_bridge :
    -- (1) Prior-art guards & concrete Lemma 6.8 / Lemma 7.3 witnesses
    ((∀ {V : Type} [Fintype V] [DecidableEq V] (C : GraphCycle V), Even C.len →
        ∀ par : Bool, ∀ v : V, (halfCycleFlow C par).deg v = (cycleToFlowGraph C).deg v) ∧
      (4 * ((1 / ((Nat.factorial 2 : ℕ) : ℝ)) *
        ∑ π : Equiv.Perm (Fin 2),
          (2 * (∑ a : Fin 2, (if a = 0 then (1 : ℝ) else -1) *
            (if π a = 0 then (1 : ℝ) else -1)) -
            (∑ a : Fin 2, if a = 0 then (1 : ℝ) else -1) *
            (∑ b : Fin 2, if b = 0 then (1 : ℝ) else -1)) ^ 2) = 64) ∧
      SpecApprox (1 / 4 : ℝ) c4PlusEye c4PlusEyeScaled) ∧
    -- (2) Static SoS / SA / DAG-Res expander LB vs. dynamic SW '19 pruning contrast
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n →
      ∀ π : PNP.DAGResolutionWidthSize.DAGResProof
          (PNP.BoundaryExpanderKCNFCore.universalExpanderKCNF n),
        n / 604 < π.width ∧ 2 ^ (n / C) ≤ π.size) ∧
    -- (3) Relativization & algebrization synthesis (`AlgebrizationBarrier`)
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (4) Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`)
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (5) Krajíček–Pich `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing & `VTC⁰` KPT unprovability
    ((Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
      (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
          ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
            (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
            fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
            ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
              (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
              (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
              (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
              (∀ n, 1 ≤ s n) →
              (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
                PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
                  (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit =
                    f x) →
              PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
              IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
                [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
                [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
                  (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
                [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm
                  fBit]))) := by
  refine ⟨⟨correlated_sparsifier_prior_art_deduction_guard.{0, 0}.1,
      biclique_matching_r2_laplacian_witness.1, c4PlusEye_lemma_6_8_witness.1⟩,
    ?_,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
      PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.2⟩,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    ⟨⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
        PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
      fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s
          hPoly hn hs hpos hf hRes =>
        PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
          hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes⟩⟩
  obtain ⟨C, hC, hall⟩ :=
    PNP.DynamicExpanderPruningAndMSFAtlas.proof_complexity_static_vs_dynamic_pruning_bridge.2.2.1
  exact ⟨C, hC, fun n hn => (hall n hn).2.2⟩

end ExpanderSketchAndComplexityBarrierBridges

/-! ## Section 4: Master Peano-free atlas & single isolated grand-barrier capstone -/

section MasterSynthesisAndIsolatedCapstone

/-- **Unconditional Four-Pillar Short-Cycle Spectral Sketches Atlas (`short_cycle_spectral_sketches_atlas`):**
Zero-assumption synthesis uniting:
1. Short-cycle decompositions (`Theorem 3.10`, `Algorithm 2`, `Lemma 4.3`, `Lemma 8.2`, `K_4`/`K_{3,3}`);
2. Correlated cycle sparsification (`Eq. (5)`, `Fact 2.1`, Foster splitting, `Lemma 5.3`,
   `Lemmas 6.2 & 6.3`, `C_6 ⊂ K_{3,3}` zero-variance vs. independent-edge separation);
3. Spectral sketches & resistance sparsifiers (`Fact 2.2`, verified `Lemma 6.8` `4ε` & `7ε`
   sandwiches + `(1 - 4ε)` counterexample, `Lemmas 6.5 & 6.6` Cheeger, `Lemma 7.3` biclique
   matching variance, `Theorem 3.8` Schur resistance, `Corollary 3.9` determinant scaling);
4. Static-to-dynamic expander/pruning bridges and all four Peano-free complexity barriers. -/
theorem short_cycle_spectral_sketches_atlas :
    -- Pillar I: Short-cycle decomposition & bipartite even-cycle parity
    ((∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty (ShortCycleDecomp G (2 * Fintype.card V) (2 * Nat.log2 (Fintype.card V)))) ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : FlowGraph V),
        ∃ S : Finset V, G.totalVol / 4 ≤ G.cut S Sᶜ) ∧
      (k33C6.InGraph k33Graph ∧ Even k33C6.len ∧ k33C6.len = 6 ∧
        k33C4.InGraph k33Graph ∧ k33C4.len = 2 * Nat.log2 6)) ∧
    -- Pillar II: Correlated cycle sparsification & C_6 zero-variance separation
    ((∀ {V : Type} [Fintype V] [DecidableEq V] (G : DirFlowGraph V), G.IsEulerian →
        (1 / 2 : ℝ) • (G.dirLaplacian + G.dirLaplacianᵀ) = flowLaplacian G.undirect) ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V] (C : GraphCycle V), Even C.len →
        ∀ par : Bool, ∀ v : V, (halfCycleFlow C par).deg v = (cycleToFlowGraph C).deg v) ∧
      ((∀ par : Bool, ∀ v : Fin 6, (k33SampleFlow par).deg v = 3) ∧
        (∑ σ : Fin 6 → Bool, (k33IndepDeg0 σ - 3) ^ 2) / 64 = 2 ∧
        (∑ σ : Fin 6 → Bool, (k33IndepCutL σ - 9) ^ 2) / 64 = 6)) ∧
    -- Pillar III: Spectral sketches, Cheeger, Schur resistance, & cofactor determinant scaling
    ((∀ {V : Type} [Fintype V] [DecidableEq V] {δ : ℝ}, 0 ≤ δ →
        ∀ {P Q : Matrix V V ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef),
          SpecApprox δ P Q ↔ SpecApprox δ (pinvMat hP.1) (pinvMat hQ.1)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 10 ∧ 1 - 4 * ε < Real.exp (-5 * ε)) ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V] (G : FlowGraph V) {φ : ℝ},
        G.IsPhiExpander φ → ∀ x : V → ℝ,
          let bx : ℝ := if G.totalVol = 0 then 0 else (∑ u : V, G.deg u * x u) / G.totalVol
          ((1 / 2 : ℝ) * φ ^ 2) * ∑ u : V, G.deg u * (x u - bx) ^ 2 ≤
            x ⬝ᵥ (flowLaplacian G *ᵥ x)) ∧
      (∀ {β : Type} [Fintype β] [DecidableEq β] {δ : ℝ} {P₀ Q₀ : Matrix β β ℝ},
        P₀.PosDef → Q₀.PosDef → SpecApprox δ P₀ Q₀ →
        Real.exp (-δ * (Fintype.card β : ℝ)) * Q₀.det ≤ P₀.det ∧
          P₀.det ≤ Real.exp (δ * (Fintype.card β : ℝ)) * Q₀.det)) ∧
    -- Pillar IV: Static/dynamic INW '94 -> SW '19 bridge, dynamic MSF, & 4 Peano-free barriers
    ((∀ (m t : ℕ), 1 ≤ t →
        let ℓ := Nat.log 2 m + 1 + t
        let H := PNP.DynamicExpanderPruningAndMSFAtlas.labelledToFlowGraph
          (PNP.INW94SpectralExpanderCore.cubeExpander m ℓ)
        let φ : ℝ := (1 - 1 / (2 : ℝ) ^ t) / 2
        (H.IsPhiExpander φ ∧
          ∀ x : PNP.INW94SpectralExpanderCore.Cube m → ℝ,
            let bx : ℝ := if H.totalVol = 0 then 0 else (∑ u, H.deg u * x u) / H.totalVol
            ((1 / 2 : ℝ) * φ ^ 2) * ∑ u, H.deg u * (x u - bx) ^ 2 ≤
              x ⬝ᵥ (flowLaplacian H *ᵥ x))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) :=
  ⟨⟨cgpssw23_short_cycle_decomp_pillar.1, cgpssw23_short_cycle_decomp_pillar.2.1,
    cgpssw23_short_cycle_decomp_pillar.2.2.2.2.1⟩,
   ⟨cgpssw23_correlated_cycle_sparsifier_pillar.1,
    cgpssw23_correlated_cycle_sparsifier_pillar.2.2.2.1,
    cgpssw23_correlated_cycle_sparsifier_pillar.2.2.2.2.2.2.2⟩,
   ⟨cgpssw23_spectral_sketches_and_schur_pillar.1,
    cgpssw23_spectral_sketches_and_schur_pillar.2.1,
    cgpssw23_spectral_sketches_and_schur_pillar.2.2.2.1,
    cgpssw23_spectral_sketches_and_schur_pillar.2.2.2.2.2.2.2.2⟩,
   ⟨fun m t ht =>
      ⟨(cgpssw23_dynamic_expander_and_pruning_bridge m t ht).2.2.1,
       (cgpssw23_dynamic_expander_and_pruning_bridge m t ht).2.2.2.1⟩,
    cgpssw23_four_peano_free_barriers_bridge.2.2.2.1,
    cgpssw23_four_peano_free_barriers_bridge.2.2.2.2.1⟩⟩

/-- **Isolated `Peano`-Consistent Grand-Barrier Capstone (`short_cycle_spectral_sketches_grand_barrier_capstone`):**
The **sole** theorem across all four short-cycle spectral-sketch modules taking an explicit
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption: unites the
unconditional `CGPSSW '23` short-cycle, correlated-sparsifier, spectral-sketch, resistance, Schur,
and dynamic-pruning atlas (`short_cycle_spectral_sketches_atlas`) with
`PNP.DynamicExpanderPruningAndMSFAtlas.dynamic_expander_pruning_and_grand_barrier_capstone` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem short_cycle_spectral_sketches_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (A) Unconditional short-cycle decomposition, correlated cycle sparsification, & Lemma 6.8/7.3
    ((∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Nonempty (ShortCycleDecomp G (2 * Fintype.card V) (2 * Nat.log2 (Fintype.card V)))) ∧
      (∀ par : Bool, ∀ v : Fin 6, (k33SampleFlow par).deg v = 3) ∧
      SpecApprox (1 / 4 : ℝ) c4PlusEye c4PlusEyeScaled ∧
      (∀ {β : Type} [Fintype β] [DecidableEq β] {δ : ℝ} {P₀ Q₀ : Matrix β β ℝ},
        P₀.PosDef → Q₀.PosDef → SpecApprox δ P₀ Q₀ →
        Real.exp (-δ * (Fintype.card β : ℝ)) * Q₀.det ≤ P₀.det ∧
          P₀.det ≤ Real.exp (δ * (Fintype.card β : ℝ)) * Q₀.det)) ∧
    -- (B) Dynamic expander pruning, subpolynomial hierarchy, & MSF threshold connectivity
    ((∀ (m t : ℕ), 1 ≤ t →
        (PNP.DynamicExpanderPruningAndMSFAtlas.labelledToFlowGraph
          (PNP.INW94SpectralExpanderCore.cubeExpander m (Nat.log 2 m + 1 + t))).IsPhiExpander
          ((1 - 1 / (2 : ℝ) ^ t) / 2)) ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V]
        {G : FlowGraph V} {wt : V → V → ℝ} (hwt : ∀ u v, wt u v = wt v u) {F : Finset (V × V)},
        PNP.CGLNPS20DetExpanderDynamicMSFTheorem.IsMSF G wt F → ∀ (W : ℝ) (u v : V),
          PNP.CGLNPS20DetExpanderDynamicMSFTheorem.FlowReach
              (PNP.CGLNPS20DetExpanderDynamicMSFTheorem.edgeSetGraph
                (PNP.CGLNPS20DetExpanderDynamicMSFTheorem.thresholdSubforest wt W F)) u v ↔
            PNP.CGLNPS20DetExpanderDynamicMSFTheorem.FlowReach
              (PNP.CGLNPS20DetExpanderDynamicMSFTheorem.thresholdGraph G wt hwt W) u v)) ∧
    -- (C) Four-barrier and white-box non-extensionality synthesis (`GrandBarrierSynthesis`)
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.GrandBarrierSynthesis.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T =
            PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  let hdyn := PNP.DynamicExpanderPruningAndMSFAtlas.dynamic_expander_pruning_and_grand_barrier_capstone
  let hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨short_cycle_spectral_sketches_atlas.1.1,
    short_cycle_spectral_sketches_atlas.2.1.2.2.1,
    c4PlusEye_lemma_6_8_witness.1,
    short_cycle_spectral_sketches_atlas.2.2.1.2.2.2⟩,
   ⟨hdyn.1.1, hdyn.1.2.2⟩,
   ⟨hdyn.2.1, hdyn.2.2, hgb.2.2.1.2.2, hgb.2.2.2.1⟩⟩

end MasterSynthesisAndIsolatedCapstone

end PNP.ShortCycleSpectralSketchesAtlas
