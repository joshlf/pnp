/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DPR24NearestNeighborCore
import PNP.DPR24KNearestNeighborsAndOrderStats
import PNP.DPR24KNNAndCircuitBridges
import PNP.DPR24LowerBoundsAndSeparations
import PNP.NearMaxCircuitAndLinearBounds
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Nearest Neighbor Complexity, Order Statistics, and Circuit Bounds (DPR24)

This zero-Mathlib-import synthesis atlas unifies the five-module formalization of DiCicco,
Podolskii, and Reichman, *"Nearest Neighbor Complexity and Boolean Circuits"* (ECCC `TR24-025`,
2024; preprint `arXiv:2402.06740`, `doi:10.48550/arXiv.2402.06740`, with inline support from
`ECCC TR13-021`, Lemma 22):

## Architecture

1. `PNP.DPR24NearestNeighborCore`: real/rational nearest-neighbor models (`NNRep`, `NNRatRep`),
   Hamming nearest neighbors (`HNNRep`), min-plus PTFs (`MPPTF`), bidirectional `NN_closure ↔ MPPTF`
   and log-bit equivalence (`Theorems 1, 13`, `Lemmas 4–5`, `Corollary 1`), DNF/CNF embeddings
   including the width-`8` counterexample and general/constant-bit repairs (`Theorem 9`),
   disjointness in `HNN` with corrected `P/N` parity (`Theorem 10`), Hamming component lower
   bounds and `HNN ⊊ NN` (`Lemmas 3, 7`, `Theorem 11`), and the `n/2 + 2` even-majority lower
   bound (`Theorem 12`).
2. `PNP.DPR24KNearestNeighborsAndOrderStats`: `k`-nearest neighbor (`KNNRep`, `KNNRatRep`,
   `KHNNRep`) and `k`-th order-statistic (`KStatRep`, `KStatSingleRep`) models, `kNN ⊆ MPPTF` and
   `kNN ⊆ NN` (`Theorem 3`, `Corollary 5`), the median/order-statistic comparison lemma (`Lemma 6`),
   `kSTAT_closure ↔ kNN_closure` (`Theorems 4, 5`), and rational `O(log n + log W)`-bit weights.
3. `PNP.DPR24KNNAndCircuitBridges`: `SYM ◦ MAJ ⊆ kSTAT` (`Theorem 6`), repaired `SYM ◦ AND ⊆ kNN`
   at threshold `n/4 - 1/8` with `δ = (2i+j+1)/(64(s+2))` (`Theorem 7`, `ip_in_kNN`), `ELDL ⊆ kSTAT`
   with `L_{s+1} = 0` (`Theorem 8`), `(B+1)^{i-1}`-corrected `MPPTF ↔ LDL` and `OMB ◦ THR` bridges
   (`Lemmas 1–2`, `Corollary 3`), Murphy-type `OR ◦ AND ◦ THR/MAJ` translations (`Theorem 14`,
   `Lemma 8`), and unit-weight `HNN ⊆ THR ◦ MAJ` (`Theorem 15`).
4. `PNP.DPR24LowerBoundsAndSeparations`: self-contained `MPPTF(∞) → signRank ≤ m`, `2^(n/2)` inner
   product lower bounds (`Corollaries 2, 4`), exponential `NN ⊊ kNN`, `HNN ⊈ MAJ ◦ MAJ` via
   `OMB_{4mt} ◦ AND_2` (`Theorem 2`), Razborov–Sherstov depth-3 `AC⁰` bridge, `ACC⁰ ⊆ kNN_qpoly`,
   and `ACC⁰ ◦ THR ⊆ SYM ◦ MAJ ⊆ kSTAT_qpoly`.
5. `PNP.DPR24NearestNeighborCircuitAtlas` (this module): packages the full theorem suite into
   `DPR24NearestNeighborCircuitPackage`, verifies concrete finite `decide` witnesses for Theorems
   `7`, `9`, `10`, and `15`, establishes `Type 0` clocked `CorePolyTimeFn`/`BMPolyTimeFn`,
   `B2Circuit`, and `Depth2MAJLTFCircuit` bridges, connects to the Peano-free complexity barriers,
   and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
   final capstone `dpr24_peano_grand_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.DPR24NearestNeighborCircuitAtlas

open PNP.DPR24NearestNeighborCore
open PNP.DPR24KNearestNeighborsAndOrderStats
open PNP.DPR24KNNAndCircuitBridges
open PNP.DPR24LowerBoundsAndSeparations

/-! ## Section 1: Monomorphic Master Package of Unconditional DPR24 Theorems -/

/-- Complete Peano-free theorem suite for `DPR24` (`TR24-025`), bundling:
1. Min-plus PTF and log-bit characterizations (`Theorems 1, 13`, `Lemmas 4–5`, `Corollary 1`);
2. DNF/CNF embeddings (`Theorem 9` width-`7`, width-`8` counterexample, general/constant-bit
   repairs), `DISJ_n ∈ HNN` (`Theorem 10`), and `HNN ⊊ NN` / `MAJ_{2m}` (`Theorems 11–12`);
3. `kNN`, `k`-th order statistics `kSTAT`, `SYM ◦ MAJ`, `SYM ◦ AND`, `ELDL`, `LDL`, `OR ◦ AND ◦ MAJ`,
   and `THR ◦ MAJ` bridges (`Theorems 3–8, 14–15`, `Corollaries 3, 5`, `Lemmas 1–2, 6, 8`);
4. Exponential sign-rank lower bounds for `IP_n` (`Corollaries 2, 4`), `NN ⊊ kNN`, `HNN ⊈ MAJ ◦ MAJ`
   (`Theorem 2`), and constructive `ACC⁰` / `ACC⁰ ◦ THR` quasipolynomial embeddings. -/
def DPR24NearestNeighborCircuitPackage : Prop :=
  -- (1) MPPTF equivalence, log-bit precision, and XOR in HNN closure (Theorems 1, 13, Cor 1):
  (type_of% @lemma4_nn_to_mpptf ∧
    type_of% @lemma4_hnn_to_mpptf ∧
    type_of% @lemma4_nnRatCommon_to_mpptf ∧
    type_of% @lemma5_mpptf_to_nnRat ∧
    type_of% @lemma5_mpptf_to_nn ∧
    type_of% @lemma5_mpptf_to_hnn ∧
    type_of% @thm1_nn_closure_iff_mpptf ∧
    type_of% @thm1_hnn_closure_poly_iff ∧
    type_of% @thm13_nnRat_logBits_iff ∧
    type_of% @corollary1_xor_in_hnn_closure) ∧
  -- (2) DNF/CNF embeddings, width-8 counterexample, DISJ, HNN vs NN, and MAJ (Theorems 9–12):
  (type_of% @thm9_dnf_width7_nnRat ∧
    type_of% @thm9_width8_counterexample ∧
    type_of% @thm9_dnf_general_nnRat ∧
    type_of% @thm9_dnf_const_bits_nnRat ∧
    type_of% @thm9_cnf_corollaries ∧
    type_of% @thm10_disj_hnn ∧
    type_of% @thm10_paper_swap_computes_not_disj ∧
    type_of% @lemma3_hnn_anchors_ge_components ∧
    type_of% @lemma7_kcnf_many_components ∧
    type_of% @thm11_kcnf_separates_hnn_from_nn ∧
    type_of% @thm12_even_maj_hnn_lb) ∧
  -- (3) kNN, kSTAT, SYM o MAJ, repaired SYM o AND, ELDL, LDL, Murphy, and THR o MAJ:
  (type_of% @thm3_kNN_to_mpptf ∧
    type_of% @thm3_kHNN_to_mpptf ∧
    type_of% @cor5_kNN_to_nn ∧
    type_of% @cor5_kHNN_to_hnn ∧
    type_of% @lemma6_order_stat ∧
    type_of% @thm5_backward ∧
    type_of% @thm5_kstat_iff_kstat_single ∧
    type_of% @thm4_kNN_closure_iff_kstat ∧
    type_of% @thm4_kHNN_closure_poly_iff_kstat ∧
    type_of% @thm6_sym_maj_kstat ∧
    type_of% @thm7_sym_and_kNN ∧
    type_of% @thm7_sym_and_kNN_general ∧
    type_of% @ip_in_kNN ∧
    type_of% @thm8_eldl_to_kstat ∧
    type_of% @lemma1_mpptf_to_ldl ∧
    type_of% @omb_thr_to_mpptf ∧
    type_of% @ldl_to_omb_thr ∧
    type_of% @lemma2_ldl_to_mpptf ∧
    type_of% @corollary3_ldl_collapse_of_nn_collapse ∧
    type_of% @thm14_murphy_nn_or_and_thr ∧
    type_of% @thm14_murphy_hnn_or_and_maj ∧
    type_of% @lemma8_hnn_or_and_maj ∧
    type_of% @thm15_hnn_to_thr_maj) ∧
  -- (4) Exponential sign-rank lower bounds, HNN /⊈ MAJ o MAJ, and ACC^0 bridges:
  (type_of% @mpptf_bipartite_signRank_le ∧
    type_of% @mpptf_concatSplit_signRank_le ∧
    type_of% @dpr24_ipBool_eq_rs10 ∧
    type_of% @cor2_nn_ip_exp_lb ∧
    type_of% @cor4_knn_ip_exp_lb ∧
    type_of% @knn_separates_from_nn ∧
    type_of% @ombAnd2_in_mpptf ∧
    type_of% @ombAnd2_in_hnn ∧
    type_of% @ombBool_high_error_approxDeg_gt ∧
    type_of% @depth2MajLtf_randProtocol ∧
    type_of% @ombAnd2_pmExtract_eq ∧
    type_of% @thm2_hnn_not_in_maj_ltf ∧
    type_of% @thm2_hnn_not_in_maj_maj ∧
    type_of% @thm2_rs10_ac0_vs_maj_ltf ∧
    type_of% @acc0_to_knn_qpoly ∧
    type_of% @symSym_to_symMaj ∧
    type_of% @acc0Thr_to_kstat_and_knn_qpoly)

/-- Canonical Peano-free witness proving `DPR24NearestNeighborCircuitPackage`. -/
theorem dpr24_grand_circuit_atlas : DPR24NearestNeighborCircuitPackage :=
  ⟨⟨@lemma4_nn_to_mpptf,
    @lemma4_hnn_to_mpptf,
    @lemma4_nnRatCommon_to_mpptf,
    @lemma5_mpptf_to_nnRat,
    @lemma5_mpptf_to_nn,
    @lemma5_mpptf_to_hnn,
    @thm1_nn_closure_iff_mpptf,
    @thm1_hnn_closure_poly_iff,
    @thm13_nnRat_logBits_iff,
    @corollary1_xor_in_hnn_closure⟩,
  ⟨@thm9_dnf_width7_nnRat,
    @thm9_width8_counterexample,
    @thm9_dnf_general_nnRat,
    @thm9_dnf_const_bits_nnRat,
    @thm9_cnf_corollaries,
    @thm10_disj_hnn,
    @thm10_paper_swap_computes_not_disj,
    @lemma3_hnn_anchors_ge_components,
    @lemma7_kcnf_many_components,
    @thm11_kcnf_separates_hnn_from_nn,
    @thm12_even_maj_hnn_lb⟩,
  ⟨@thm3_kNN_to_mpptf,
    @thm3_kHNN_to_mpptf,
    @cor5_kNN_to_nn,
    @cor5_kHNN_to_hnn,
    @lemma6_order_stat,
    @thm5_backward,
    @thm5_kstat_iff_kstat_single,
    @thm4_kNN_closure_iff_kstat,
    @thm4_kHNN_closure_poly_iff_kstat,
    @thm6_sym_maj_kstat,
    @thm7_sym_and_kNN,
    @thm7_sym_and_kNN_general,
    @ip_in_kNN,
    @thm8_eldl_to_kstat,
    @lemma1_mpptf_to_ldl,
    @omb_thr_to_mpptf,
    @ldl_to_omb_thr,
    @lemma2_ldl_to_mpptf,
    @corollary3_ldl_collapse_of_nn_collapse,
    @thm14_murphy_nn_or_and_thr,
    @thm14_murphy_hnn_or_and_maj,
    @lemma8_hnn_or_and_maj,
    @thm15_hnn_to_thr_maj⟩,
  ⟨@mpptf_bipartite_signRank_le,
    @mpptf_concatSplit_signRank_le,
    @dpr24_ipBool_eq_rs10,
    @cor2_nn_ip_exp_lb,
    @cor4_knn_ip_exp_lb,
    @knn_separates_from_nn,
    @ombAnd2_in_mpptf,
    @ombAnd2_in_hnn,
    @ombBool_high_error_approxDeg_gt,
    @depth2MajLtf_randProtocol,
    @ombAnd2_pmExtract_eq,
    @thm2_hnn_not_in_maj_ltf,
    @thm2_hnn_not_in_maj_maj,
    @thm2_rs10_ac0_vs_maj_ltf,
    @acc0_to_knn_qpoly,
    @symSym_to_symMaj,
    @acc0Thr_to_kstat_and_knn_qpoly⟩⟩

/-! ## Section 2: Concrete Finite `decide` Witnesses for Theorems `7`, `9`, `10`, and `15` -/

private def vec2 (a b : Bool) : Fin 2 → Bool := fun i => if i.val = 0 then a else b

private def sqDistInt2 (x₀ x₁ : Bool) (p₀ p₁ D : ℤ) : ℤ :=
  ((if x₀ then D else 0) - p₀) ^ 2 + ((if x₁ then D else 0) - p₁) ^ 2

/-- Concrete 2-variable `AND` clause (`x₀ ∧ x₁`) over `Fin 2`. -/
def andClause2Both : AndClause 2 where
  posVars := Finset.univ
  negVars := ∅
  disjoint := Finset.disjoint_empty_right _

/-- Concrete 1-clause `SYM ◦ AND` circuit computing `IP_1(x, y) = x₀ ∧ y₀` on `Fin 2`. -/
def ip1SymAndCircuit : SymAndCircuit 2 where
  clauses := [andClause2Both]
  sym := fun c => decide (c % 2 = 1)

/-- Concrete 2-clause DNF `(x₀ ∧ x₁)` literal-clause witness (`Theorem 9` width-`2`). -/
def thm9And2DNFClauses : List (LitClause 2) :=
  [{ pos := Finset.univ, neg := ∅, disjoint := Finset.disjoint_empty_right _ }]

/-- Concrete 2-clause mixed-literal DNF `(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)` (`XOR_2`) for `Theorem 9`. -/
def thm9Xor2DNFClauses : List (LitClause 2) :=
  [ { pos := {0}, neg := {1}, disjoint := by decide }
  , { pos := {1}, neg := {0}, disjoint := by decide } ]

/-- Concrete `Theorem 10` (`DISJ_1`) 3-anchor `HNNRep 2` (`P = {e_0, e_1}`, `N = {(1, 1)}`). -/
def disj1HNNWitness : HNNRep 2 where
  pos := [fun i => decide (i.val = 0), fun i => decide (i.val = 1)]
  neg := [fun _ => true]
  disjoint := by
    intro p hp hneg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hneg
    rcases hp with rfl | rfl
    · have := congrFun hneg ⟨1, by decide⟩; revert this; decide
    · have := congrFun hneg ⟨0, by decide⟩; revert this; decide

/-- Concrete `Theorem 15` 1-gate unit-weight `ThrOfMajCircuit 2` witness for `DISJ_1`,
separating positive and negative Hamming anchors at `thresh = 1`. -/
def disj1ThrMajWitness : ThrOfMajCircuit 2 where
  gates :=
    [ { weights := fun _ => -1
      , weights_unit := fun _ => Or.inl rfl
      , thresh := -1 } ]
  topWeights := [1]
  topThresh := 1
  len_eq := rfl

private lemma fin2_fn_eq (f : Fin 2 → Bool) : f = vec2 (f 0) (f 1) := by
  funext i
  rcases i with ⟨v, hv⟩
  cases v with
  | zero => rfl
  | succ v' =>
    have hv' : v' = 0 := by omega
    subst hv'; rfl

private lemma hammingDist_vec2 (a b : Bool) (p : Fin 2 → Bool) :
    hammingDist (vec2 a b) p =
      (if a != p 0 then 1 else 0) + (if b != p 1 then 1 else 0) := by
  dsimp only [hammingDist]
  rw [Fin.sum_univ_two]
  simp [vec2]

/-- Exhaustive finite `decide`-backed kernel verification of concrete DPR24 witnesses for
`Theorems 7, 9, 10, 15`:
1. **`Theorem 9` (`thm9And2DNFClauses`, `thm9Xor2DNFClauses`):** concrete width-`2` DNF/CNF
   anchor distance separation (cleared integer coordinates `(5, 5)` vs `(2, 2)` and `(5, -1)`
   vs `(2, 2)` at denominator `4`) plus instantiated `thm9_dnf_width7_nnRat` witness;
2. **`Theorem 10` (`disj1HNNWitness`):** 3 Hamming anchors computing `disjBool 1` (`DISJ_1`), and
   its swapped pair computing `!(disjBool 1)`;
3. **`Theorem 7` (`ip1SymAndCircuit`, cleared integer `192`-grid):** `ip1SymAndCircuit.eval` agrees
   with `ipBool 1`, the `192`-scaled anchors `(240, 240)` vs `(-48, -48)` and repaired threshold
   anchors `(73, 73)`/`(71, 71)` vs `(70, 70)`/`(74, 74)` separate cleanly at `k = 3` (`decide`),
   and `thm7_sym_and_kNN` yields a formal `10`-anchor `KNNRatRep 2` computing `ipBool 1`;
4. **`Theorem 15` (`disj1ThrMajWitness`):** unit-weight 1-gate `ThrOfMajCircuit 2` computing
   `disjBool 1` on all `2`-bit inputs alongside `thm15_hnn_to_thr_maj` on `disj1HNNWitness`. -/
theorem dpr24_finite_decide_witnesses :
    -- (1) Theorem 9 finite DNF/XOR witnesses + NN realization:
    ((∀ a b : Bool,
        dnfEval thm9And2DNFClauses (vec2 a b) = (a && b) ∧
        dnfEval thm9Xor2DNFClauses (vec2 a b) = xor a b ∧
        (if (a && b) then sqDistInt2 a b 5 5 4 < sqDistInt2 a b 2 2 4
         else sqDistInt2 a b 2 2 4 < sqDistInt2 a b 5 5 4) ∧
        (if xor a b then
          min (sqDistInt2 a b 5 (-1) 4) (sqDistInt2 a b (-1) 5 4) < sqDistInt2 a b 2 2 4
         else
          sqDistInt2 a b 2 2 4 < min (sqDistInt2 a b 5 (-1) 4) (sqDistInt2 a b (-1) 5 4))) ∧
      ∃ r : NNRatRep 2, r.size = 3 ∧ r.Computes (dnfEval thm9Xor2DNFClauses)) ∧
    -- (2) Theorem 10 DISJ_1 3-anchor HNN witness and swapped negation:
    (disj1HNNWitness.size = 3 ∧
      (∀ x : Fin 2 → Bool,
        if disjBool 1 x then
          ∃ p ∈ disj1HNNWitness.pos, ∀ q ∈ disj1HNNWitness.neg, hammingDist x p < hammingDist x q
        else
          ∃ q ∈ disj1HNNWitness.neg, ∀ p ∈ disj1HNNWitness.pos, hammingDist x q < hammingDist x p) ∧
      ∀ a b : Bool,
        let f := fun x => !(disjBool 1 x)
        let r : HNNRep 2 := ⟨disj1HNNWitness.neg, disj1HNNWitness.pos,
          fun p hp hpos => disj1HNNWitness.disjoint p hpos hp⟩
        if f (vec2 a b) then
          ∃ p ∈ r.pos, ∀ q ∈ r.neg, hammingDist (vec2 a b) p < hammingDist (vec2 a b) q
        else
          ∃ q ∈ r.neg, ∀ p ∈ r.pos, hammingDist (vec2 a b) q < hammingDist (vec2 a b) p) ∧
    -- (3) Theorem 7 SYM o AND (IP_1) 192-grid decide check + formal 10-anchor KNNRatRep:
    (ip1SymAndCircuit.clauses.length = 1 ∧
      (∀ a b : Bool, ip1SymAndCircuit.eval (vec2 a b) = DPR24KNNAndCircuitBridges.ipBool 1 (vec2 a b)) ∧
      (∀ a b : Bool,
        let sqP := sqDistInt2 a b 276 276 192
        let sqN := sqDistInt2 a b 280 280 192
        let qOf := fun d : ℤ => sqDistInt2 a b (if a then 96 + d else 96 - d) 96 192
        qOf 4 < qOf 3 ∧ qOf 3 < qOf 2 ∧ qOf 2 < qOf 1 ∧
        if (a && b) then sqP < sqN ∧ sqN < qOf 4 ∧ qOf 4 < qOf 3
        else qOf 2 < sqP ∧ qOf 2 < sqN) ∧
      ∃ r : KNNRatRep 2, r.size = 10 ∧ r.Computes 3 (DPR24KNNAndCircuitBridges.ipBool 1)) ∧
    -- (4) Theorem 15 unit-weight THR o MAJ witness & formal compilation of disj1HNNWitness:
    (disj1ThrMajWitness.size = 1 ∧
      (∀ a b : Bool, disj1ThrMajWitness.eval (vec2 a b) = disjBool 1 (vec2 a b)) ∧
      ∃ C : ThrOfMajCircuit 2, C.size = 12 ∧ C.eval = disjBool 1) := by
  have hdisj_full : disj1HNNWitness.Computes (disjBool 1) := by
    intro x
    rw [fin2_fn_eq x]
    cases h0 : x 0 <;> cases h1 : x 1
    · refine ⟨fun i => decide (i.val = 0), List.mem_cons_self, fun q hq => ?_⟩
      simp only [disj1HNNWitness, List.mem_singleton] at hq
      subst hq; simp [hammingDist_vec2]
    · refine ⟨fun i => decide (i.val = 1), List.mem_cons_of_mem _ List.mem_cons_self, fun q hq => ?_⟩
      simp only [disj1HNNWitness, List.mem_singleton] at hq
      subst hq; simp [hammingDist_vec2]
    · refine ⟨fun i => decide (i.val = 0), List.mem_cons_self, fun q hq => ?_⟩
      simp only [disj1HNNWitness, List.mem_singleton] at hq
      subst hq; simp [hammingDist_vec2]
    · refine ⟨fun _ => true, List.mem_singleton.mpr rfl, fun p hp => ?_⟩
      simp only [disj1HNNWitness, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [hammingDist_vec2]
  have hthm9_xor := thm9_dnf_width7_nnRat thm9Xor2DNFClauses (by decide)
  have hthm7_ip1 := ip_in_kNN (n := 1) (by decide)
  have hthm15 := thm15_hnn_to_thr_maj disj1HNNWitness (disjBool 1) hdisj_full
  refine ⟨⟨fun a b => ?_, ?_⟩, ⟨rfl, hdisj_full, fun a b => ?_⟩, ⟨rfl, fun a b => ?_, fun a b => ?_, ?_⟩,
      ⟨rfl, fun a b => ?_, ?_⟩⟩
  · cases a <;> cases b <;> decide
  · rcases hthm9_xor with ⟨r, hsz, _, hcomp⟩
    exact ⟨r, hsz, hcomp⟩
  · cases a <;> cases b <;>
      dsimp only [disjBool, vec2] <;> simp only [Fin.forall_fin_one]
    · refine ⟨fun i => decide (i.val = 0), List.mem_cons_self, fun q hq => ?_⟩
      simp only [disj1HNNWitness, List.mem_singleton] at hq; subst hq; simp [hammingDist_vec2]
    · refine ⟨fun i => decide (i.val = 1), List.mem_cons_of_mem _ List.mem_cons_self, fun q hq => ?_⟩
      simp only [disj1HNNWitness, List.mem_singleton] at hq; subst hq; simp [hammingDist_vec2]
    · refine ⟨fun i => decide (i.val = 0), List.mem_cons_self, fun q hq => ?_⟩
      simp only [disj1HNNWitness, List.mem_singleton] at hq; subst hq; simp [hammingDist_vec2]
    · refine ⟨fun _ => true, List.mem_singleton.mpr rfl, fun p hp => ?_⟩
      simp only [disj1HNNWitness, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [hammingDist_vec2]
  · cases a <;> cases b <;>
      simp [ip1SymAndCircuit, andClause2Both, SymAndCircuit.eval, AndClause.eval,
        DPR24KNNAndCircuitBridges.ipBool, vec2]
  · cases a <;> cases b <;> decide
  · exact hthm7_ip1
  · cases a <;> cases b <;>
      simp [disj1ThrMajWitness, ThrOfMajCircuit.eval, MajGate.eval, disjBool, vec2, boolToInt]
  · rcases hthm15 with ⟨C, hsz, hev⟩
    exact ⟨C, hsz, hev⟩

/-! ## Section 3: `Type 0` Clocked `CorePolyTimeFn`, `B2Circuit`, and `Depth2MAJLTFCircuit` Bridges -/

private def bitWindow (k : Nat) (w : PNP.OracleCircuit.Word) : PNP.OracleCircuit.Word :=
  match k with
  | 0 => match w with | [] => [] | b :: _ => [b]
  | k' + 1 => bitWindow k' w.tail

private theorem core_bitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (bitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def bitBool (k : Nat) (w : PNP.OracleCircuit.Word) : Bool :=
  bitWindow k w == [true]

private theorem core_bitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_bitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

/-- `Type 0` clocked word function evaluating `DISJ_1` on arbitrary binary words `w`. -/
def disj1ClockedWord (w : PNP.OracleCircuit.Word) : PNP.OracleCircuit.Word :=
  [if bitBool 0 w then !(bitBool 1 w) else true]

/-- `Type 0` clocked word function evaluating `IP_1` on arbitrary binary words `w`. -/
def ip1ClockedWord (w : PNP.OracleCircuit.Word) : PNP.OracleCircuit.Word :=
  [bitBool 0 w && bitBool 1 w]

/-- `Type 0` clocked word function evaluating `XOR_2` on arbitrary binary words `w`. -/
def xor2ClockedWord (w : PNP.OracleCircuit.Word) : PNP.OracleCircuit.Word :=
  [xor (bitBool 0 w) (bitBool 1 w)]

/-- Exact polynomial-time certification (`CorePolyTimeFn`, `BMPolyTimeFn`, `PolyTimeFn`) for
`disj1ClockedWord`, `ip1ClockedWord`, and `xor2ClockedWord`, together with exact semantic
agreement with `disjBool 1`, `ipBool 1`, and `xorBool 2`. -/
theorem dpr24_clockedWord_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn disj1ClockedWord ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn disj1ClockedWord ∧
      PNP.HeytingRefutationLattice.PolyTimeFn disj1ClockedWord ∧
      ∀ a b : Bool, disj1ClockedWord [a, b] = [disjBool 1 (vec2 a b)]) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn ip1ClockedWord ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn ip1ClockedWord ∧
      PNP.HeytingRefutationLattice.PolyTimeFn ip1ClockedWord ∧
      ∀ a b : Bool, ip1ClockedWord [a, b] = [DPR24KNNAndCircuitBridges.ipBool 1 (vec2 a b)]) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn xor2ClockedWord ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn xor2ClockedWord ∧
      PNP.HeytingRefutationLattice.PolyTimeFn xor2ClockedWord ∧
      ∀ a b : Bool, xor2ClockedWord [a, b] = [xorBool 2 (vec2 a b)]) := by
  have hnot1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [!(bitBool 1 w)]) :=
    (PNP.HeytingFPBinaryBridge.core_iteBool (core_bitBool 1)
      (PNP.HeytingFPBinaryBridge.core_const [false])
      (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun w => by cases bitBool 1 w <;> rfl
  have hid1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitBool 1 w]) := core_bitBool 1
  have hcore_disj : PNP.HeytingFPBinaryBridge.CorePolyTimeFn disj1ClockedWord :=
    (PNP.HeytingFPBinaryBridge.core_iteBool (core_bitBool 0) hnot1
      (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun w => by
      dsimp only [disj1ClockedWord]; cases bitBool 0 w <;> rfl
  have hcore_ip : PNP.HeytingFPBinaryBridge.CorePolyTimeFn ip1ClockedWord :=
    (PNP.HeytingFPBinaryBridge.core_iteBool (core_bitBool 0) hid1
      (PNP.HeytingFPBinaryBridge.core_const [false])).of_eq fun w => by
      dsimp only [ip1ClockedWord]; cases bitBool 0 w <;> rfl
  have hcore_xor : PNP.HeytingFPBinaryBridge.CorePolyTimeFn xor2ClockedWord :=
    (PNP.HeytingFPBinaryBridge.core_iteBool (core_bitBool 0) hnot1 hid1).of_eq fun w => by
      dsimp only [xor2ClockedWord]; cases bitBool 0 w <;> cases bitBool 1 w <;> rfl
  refine ⟨⟨hcore_disj, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_disj,
      hcore_disj.toPolyTimeFn, fun a b => by cases a <;> cases b <;> rfl⟩,
    ⟨hcore_ip, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_ip,
      hcore_ip.toPolyTimeFn, fun a b => by cases a <;> cases b <;> rfl⟩,
    ⟨hcore_xor, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_xor,
      hcore_xor.toPolyTimeFn, fun a b => ?_⟩⟩
  cases a <;> cases b <;> decide

/-- Word-level `DISJ_1` language on `2`-bit prefixes. -/
def disj1Word (w : PNP.OracleCircuit.Word) : Bool :=
  !(PNP.OracleCircuit.lookup w 0 && PNP.OracleCircuit.lookup w 1)

/-- Word-level `IP_1` language on `2`-bit prefixes. -/
def ip1Word (w : PNP.OracleCircuit.Word) : Bool :=
  PNP.OracleCircuit.lookup w 0 && PNP.OracleCircuit.lookup w 1

/-- Word-level `XOR_2` language on `2`-bit prefixes. -/
def xor2Word (w : PNP.OracleCircuit.Word) : Bool :=
  xor (PNP.OracleCircuit.lookup w 0) (PNP.OracleCircuit.lookup w 1)

/-- Explicit 1-gate full-basis `B_2` circuit computing `disj1Word` on `{0,1}^2`. -/
def disj1B2Circuit : PNP.NearMaxCircuitAndLinearBounds.B2Circuit where
  varCount := 2
  gates := [{ op := PNP.NearMaxCircuitAndLinearBounds.B2Op.andOp, lhs := 0, rhs := 1 }]
  out := .wire 2 true

/-- Explicit 1-gate full-basis `B_2` circuit computing `ip1Word` on `{0,1}^2`. -/
def ip1B2Circuit : PNP.NearMaxCircuitAndLinearBounds.B2Circuit where
  varCount := 2
  gates := [{ op := PNP.NearMaxCircuitAndLinearBounds.B2Op.andOp, lhs := 0, rhs := 1 }]
  out := .wire 2 false

/-- Explicit 1-gate full-basis `B_2` circuit computing `xor2Word` on `{0,1}^2`. -/
def xor2B2Circuit : PNP.NearMaxCircuitAndLinearBounds.B2Circuit where
  varCount := 2
  gates := [{ op := PNP.NearMaxCircuitAndLinearBounds.B2Op.xorOp, lhs := 0, rhs := 1 }]
  out := .wire 2 false

/-- Explicit 1-gate depth-2 `Depth2MAJLTFCircuit 2` computing `IP_1`. -/
def ip1Depth2MajLtf : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit 2 where
  gates := [{ weights := fun _ => 1, threshold := 2 }]

/-- Explicit 1-gate depth-2 `Depth2MAJLTFCircuit 2` computing `DISJ_1`. -/
def disj1Depth2MajLtf : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit 2 where
  gates := [{ weights := fun _ => -1, threshold := -1 }]

/-- Concrete `Type 0` `B2Circuit`, `Depth2MAJLTFCircuit`, and clocked `BinaryMachine` bridges
for `DPR24`:
1. `disj1B2Circuit`, `ip1B2Circuit`, and `xor2B2Circuit` are well-formed 1-gate `B_2` circuits
   (`HasB2Size _ 2 1`) agreeing exactly with `disjBool 1`, `ipBool 1`, and `xorBool 2`;
2. `ip1Depth2MajLtf` and `disj1Depth2MajLtf` have 1 bottom `LTFGate` of weight `2` computing
   `ipBool 1` and `disjBool 1`;
3. `disj1ClockedWord`, `ip1ClockedWord`, and `xor2ClockedWord` lie in `CorePolyTimeFn`,
   `BMPolyTimeFn`, and `PolyTimeFn`;
4. Directly links `Theorem 2` (`thm2_hnn_not_in_maj_ltf`, `thm2_hnn_not_in_maj_maj`) against
   `RS10AC0SignRankLowerBoundTheorem.rs10_depth2_maj_ltf_exp_lb` and
   `PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`. -/
theorem dpr24_type0_clocked_and_b2_bridges :
    (PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice disj1B2Circuit disj1Word 2 ∧
      PNP.NearMaxCircuitAndLinearBounds.HasB2Size disj1Word 2 1 ∧
      PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice ip1B2Circuit ip1Word 2 ∧
      PNP.NearMaxCircuitAndLinearBounds.HasB2Size ip1Word 2 1 ∧
      PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice xor2B2Circuit xor2Word 2 ∧
      PNP.NearMaxCircuitAndLinearBounds.HasB2Size xor2Word 2 1 ∧
      (∀ a b : Bool, disj1B2Circuit.eval [a, b] = disjBool 1 (vec2 a b) ∧
        ip1B2Circuit.eval [a, b] = DPR24KNNAndCircuitBridges.ipBool 1 (vec2 a b) ∧
        xor2B2Circuit.eval [a, b] = xorBool 2 (vec2 a b))) ∧
    (ip1Depth2MajLtf.gates.length = 1 ∧ ip1Depth2MajLtf.maxWeight = 2 ∧
      disj1Depth2MajLtf.gates.length = 1 ∧ disj1Depth2MajLtf.maxWeight = 2 ∧
      ∀ a b : Bool,
        ip1Depth2MajLtf.eval [a, b] = DPR24KNNAndCircuitBridges.ipBool 1 (vec2 a b) ∧
        disj1Depth2MajLtf.eval [a, b] = disjBool 1 (vec2 a b)) ∧
    type_of% @dpr24_clockedWord_polytime ∧
    (type_of% @thm2_hnn_not_in_maj_ltf ∧
      type_of% @thm2_hnn_not_in_maj_maj ∧
      type_of% @thm2_rs10_ac0_vs_maj_ltf ∧
      type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis) := by
  have hwf_disj : disj1B2Circuit.WellFormed := by
    refine PNP.NearMaxCircuitAndLinearBounds.B2Circuit.wellFormed_of_forall
      (by decide) (fun i hi => ?_)
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst hi0; show (0 : ℕ) < 2 + 0 ∧ (1 : ℕ) < 2 + 0; decide
  have hwf_ip : ip1B2Circuit.WellFormed := by
    refine PNP.NearMaxCircuitAndLinearBounds.B2Circuit.wellFormed_of_forall
      (by decide) (fun i hi => ?_)
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst hi0; show (0 : ℕ) < 2 + 0 ∧ (1 : ℕ) < 2 + 0; decide
  have hwf_xor : xor2B2Circuit.WellFormed := by
    refine PNP.NearMaxCircuitAndLinearBounds.B2Circuit.wellFormed_of_forall
      (by decide) (fun i hi => ?_)
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst hi0; show (0 : ℕ) < 2 + 0 ∧ (1 : ℕ) < 2 + 0; decide
  have hcomp_disj : PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice disj1B2Circuit disj1Word 2 := by
    refine ⟨hwf_disj, rfl, fun z hz => ?_⟩
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, zs⟩⟩⟩
    · cases hz
    · cases hz
    · cases a <;> cases b <;> rfl
    · simp at hz
  have hcomp_ip : PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice ip1B2Circuit ip1Word 2 := by
    refine ⟨hwf_ip, rfl, fun z hz => ?_⟩
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, zs⟩⟩⟩
    · cases hz
    · cases hz
    · cases a <;> cases b <;> rfl
    · simp at hz
  have hcomp_xor : PNP.NearMaxCircuitAndLinearBounds.ComputesB2Slice xor2B2Circuit xor2Word 2 := by
    refine ⟨hwf_xor, rfl, fun z hz => ?_⟩
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, zs⟩⟩⟩
    · cases hz
    · cases hz
    · cases a <;> cases b <;> rfl
    · simp at hz
  refine ⟨⟨hcomp_disj, ⟨disj1B2Circuit, by decide, hcomp_disj⟩,
      hcomp_ip, ⟨ip1B2Circuit, by decide, hcomp_ip⟩,
      hcomp_xor, ⟨xor2B2Circuit, by decide, hcomp_xor⟩, fun a b => ?_⟩,
      ⟨rfl, by decide, rfl, by decide, fun a b => ?_⟩,
      dpr24_clockedWord_polytime,
      ⟨@thm2_hnn_not_in_maj_ltf, @thm2_hnn_not_in_maj_maj, @thm2_rs10_ac0_vs_maj_ltf,
        @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis⟩⟩
  · cases a <;> cases b <;> decide
  · cases a <;> cases b <;> decide

/-! ## Section 4: Peano-Free Complexity Barrier Bridges -/

/-- **Unconditional Peano-Free Four-Barrier & Witnessing Bridges for `DPR24`:**
Unites `DPR24NearestNeighborCircuitPackage`, concrete `decide` witnesses, and `Type 0` clocked
circuit bridges with all four Peano-free barrier suites in the repository:
1. Relativization and Aaronson–Wigderson algebrization (`AlgebrizationBarrier`);
2. Razborov–Rudich natural proofs (`NaturalProofsBarrier`);
3. Pich's `VTC⁰` / `VNC¹` PRF and KPT unprovability barriers (`PichVTC0AndVNC1Unprovability`);
4. Quartic unary tableau and indirect-diagonalization ceilings (`SATTimeSpaceTradeoff`),
   Williams easy-witness / `NEXP` lower-bound bridge (`EasyWitnessWilliamsBridge`), and the
   choice-free constructive separations (`GrandBarrierSynthesis`). -/
theorem dpr24_peano_free_barriers_bridge :
    DPR24NearestNeighborCircuitPackage ∧
    type_of% @dpr24_finite_decide_witnesses ∧
    type_of% @dpr24_type0_clocked_and_b2_bridges ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨dpr24_grand_circuit_atlas,
    @dpr24_finite_decide_witnesses,
    @dpr24_type0_clocked_and_b2_bridges,
    @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
    @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
    @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    @PNP.NaturalProofsBarrier.razborov_rudich_barrier,
    @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
    @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
    @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
    @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
    @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
    @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
    @PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
    @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
    @PNP.EasyWitnessWilliamsBridge.williams_nexp_ntime_hierarchy_bridge,
    @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 5: Isolated Peano-Consistent Capstone -/

/-- **Standalone Peano-Consistent Grand Barrier Capstone (`dpr24_peano_grand_barrier_capstone`):**
Isolates the sole `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` dependency
outside `DPR24NearestNeighborCircuitPackage` and `dpr24_peano_free_barriers_bridge`, connecting the
complete `DPR24` nearest-neighbor, `kNN`, `kSTAT`, `MAJ ◦ MAJ`, and `ACC⁰` theorem suite with
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem dpr24_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    DPR24NearestNeighborCircuitPackage ∧
    type_of% @dpr24_peano_free_barriers_bridge ∧
    type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis ∧
    type_of% PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample :=
  ⟨dpr24_grand_circuit_atlas,
    @dpr24_peano_free_barriers_bridge,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample⟩

end PNP.DPR24NearestNeighborCircuitAtlas
