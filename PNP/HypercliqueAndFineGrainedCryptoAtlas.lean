/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HypercliqueAndKCliqueMatrixMultCore
import PNP.EditDistanceSETHAndKCliqueCFGCore
import PNP.BRSVFineGrainedWorstToAverageCore
import PNP.Lee02BMMToCFGParsingTheorem
import PNP.BogdanovTrevisanBlackBoxBarrier
import PNP.Lipton91PermAverageCaseHardTheorem
import PNP.IPZSERFReductionsAndETHSETH
import PNP.LMSPathwidthSETHReductionCore
import PNP.FineGrainedTreewidthAndMotifAtlas
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis
import PNP.SharpW1MotifDichotomyCore
import PNP.HomomorphismBasisMobiusCore
import PNP.GraphOrderingPrincipleCore

/-!
# Hyperclique, Edit Distance / CFG `SETH`, and `BRSV` Fine-Grained Crypto Atlas

This synthesis module unites the three core modules (`HypercliqueAndKCliqueMatrixMultCore`,
`EditDistanceSETHAndKCliqueCFGCore`, and `BRSVFineGrainedWorstToAverageCore`) with live repository
anchors across fast matrix multiplication, `SETH` / `ETH` reductions, context-free parsing,
average-case hardness, and complexity-theoretic barriers:

1. **Bridge 1 (`np85_eg04_lvw18_kclique_vs_hyperclique_bridge`):**
   Unites Nešetřil–Poljak (`1985`) `3r`-Clique via matrix multiplication (`O(n^{ω k / 3})`,
   concrete `6`-Clique ↔ `K_2`-pair-triangle witness, `SharpW1MotifDichotomyCore` trace identity
   and sharpness guard), Eisenbrand–Grandoni (`2004`) balanced rectangular matrix multiplication,
   Williams (`2005`) split-and-list `2`-CSP (`O^*(2^{ω n / 3})`), and the
   Lincoln–Vassilevska Williams–Williams (`2018`) `k ≥ 3` hyperclique threshold (`k = 2`
   refutation, `3`-uniform shadow separation witness, link-intersection downward reduction, and
   `(k, k + 1)`-hyperclique equivalence with sparse directed `(k + 1)`-cycle detection).
2. **Bridge 2 (`seth_ov_edit_dist_lcs_cfg_lee02_bridge`):**
   Unites `IPZSERFReductionsAndETHSETH` (`ETH`) and `LMSPathwidthSETHReductionCore` (`SETH`) with
   Williams (`2005`) `k-SAT → OV`, Backurs–Indyk (`2015`) `OV → EditDistance`,
   Abboud–Backurs–Vassilevska Williams (`2015`) `OV → LCS`, `ABW '15` constant-size-grammar
   `k`-Clique → CFG (`|G| = 147`, concrete `K₃` vs `P₃` and `fastValiantComplete` witness), and
   Lee (`2002`) / Valiant (`1975`) quadratic-grammar Boolean matrix multiplication equivalence
   (`Lee02BMMToCFGParsingTheorem`, crediting and remaining disjoint from
   `https://github.com/cslib-community/cslib-frontier`).
3. **Bridge 3 (`brsv_fgc_lipton91_bogdanov_trevisan_bridge`):**
   Unites Ball–Rosen–Sabin–Vasudevan (`2017`/`2018`) worst-to-average-case reductions (`OV`,
   `3SUM`, `k`-Clique) over `ZMod p` with the mandatory `p > N²` guard and `p = 2` vs `p = 101`
   `decide` falsifier, `Lipton91PermAverageCaseHardTheorem` random self-reducibility (`ZMod 7`
   witness and `ZMod 2` sharpness), `BogdanovTrevisanBlackBoxBarrier`, `brsv_inP_evades_bogdanov_trevisan`
   inside `P`/`NC¹`, and Razborov–Rudich natural proofs (`NaturalProofsBarrier`).
4. **Unconditional Core (`hyperclique_fine_grained_crypto_unconditional_core`):**
   Packages Bridges 1–3 with zero arithmetic consistency assumptions.
5. **Isolated Consistency Capstone (`hyperclique_fine_grained_crypto_peano_capstone`):**
   Isolated in the final section, combining the unconditional core with
   `FineGrainedTreewidthAndMotifAtlas.fine_grained_treewidth_and_motif_grand_barrier_capstone` and
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under
   `[Entailment.Consistent Peano]`.

**Scope boundary.** Every fine-grained lower bound proved here is strictly conditional on `ETH`,
`SETH`, `HypercliqueHypothesis`, or `KRWConjecture` via explicit reductions; no unconditional
separation of `P` from `NP` or non-monotone Boolean circuit lower bound is claimed.
-/

namespace PNP.HypercliqueAndFineGrainedCryptoAtlas

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.HomomorphismBasisMobiusCore (homCount completeGraph)
open PNP.SharpW1MotifDichotomyCore (adjMat encodeTuple cliqueTupleGraph fmm_clique_sharpness_guard)
open PNP.IPZSERFReductionsAndETHSETH
  (TimeModel ParamProblem ETH SETH SubExp HasClique kSAT indSetProblem vertexCoverProblem
   cliqueProblem threeSATtoIndSet indSetToVertexCover indSetToClique
   not_subExp_indSet_of_eth not_subExp_vc_clique_of_eth)
open PNP.GraphBranchWidthAndTreeWidthCore (FiniteHypergraph treeWidth)
open PNP.LMSPathwidthSETHReductionCore
  (InBaseTime pwIndSetProblem lmsISReduce not_inBaseTime_pwIndSet_of_seth pathWidth)
open PNP.HypercliqueAndKCliqueMatrixMultCore
open PNP.EditDistanceSETHAndKCliqueCFGCore
open PNP.BRSVFineGrainedWorstToAverageCore
open PNP.Val75CNFNonAssocClosureCore (CNFGrammar Accepts Derives BoolMat bmmMul wordSlice)
open PNP.Val75SubcubicDivideConquerCore (valiantPow2Exp le_pow_valiantPow2Exp)
open PNP.Lee02BMMToCFGParsingTheorem
  (CFGCParser HasSubcubicBMM HasSubcubicCFGCParser leeG leeEll leeG_pos leeEll_pos
   le_leeG_mul_leeEll padBoolMat leeString leeGrammar fastValiantComplete fastInitPad
   dyckGrammar lee02_bmm_reduces_to_cfg_parsing lee02_poly_grammar_threshold
   valiant75_lee02_cfg_bmm_equivalence dyck_valiant_witness lee02_concrete_bmm_witnesses)
open PNP.Lipton91PermRandomSelfRedCore (permMat)
open PNP.Lipton91AvgToWorstPermCore (lineSelfCorrect)
open PNP.Lipton91PermAverageCaseHardTheorem
  (OracleSelfCorrector lipton91_perm_worst_to_avg_line lipton91_mvpoly_random_self_reducible
   concrete_perm_zmod7_witness small_field_zmod2_sharpness)
open PNP.ImpagliazzoFiveWorldsCore (Word InP InNP PTimeSampler)
open PNP.BogdanovTrevisanAMDerandCore (InNPPoly InCoNPPoly)
open PNP.BogdanovTrevisanBlackBoxBarrier
  (SmoothNonAdaptiveBBReduction bogdanov_trevisan_bb_implies_coNP_poly
   satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly)
open PNP.AlogtimeAndBFVP (bfvpWord cvpWord ProjReduces)
open PNP.SecondOrderBoundedArith (InNC1 InBM_P)
open PNP.MultiplexorAndKRWToPNotInNC1 (KRWConjecture)
open PNP.NaturalProofsBarrier
  (PRFEnsemble PRFSecure TruthTableProperty ConstructiveProperty LargeDensity UsefulAgainstBitSize
   isFirstHardProp uniformHits razborov_rudich_natural_proofs_barrier
   firstHardTable_useful_yet_anti_large)

/-! ## Section 1: Bridge 1 — Matrix-Multiplication `k`-Clique vs. `k ≥ 3` Hyperclique -/

/-- **Bridge 1 (`np85_eg04_lvw18_kclique_vs_hyperclique_bridge`):**
Unites Nešetřil–Poljak (`'85`) `3r`-clique via triangle detection, concrete `6`-clique ↔ `K₂`
witnesses, `SharpW1MotifDichotomyCore` trace identity and `ω` sharpness guard,
Eisenbrand–Grandoni (`'04`) rectangular MM, Williams (`'05`) `2`-CSP, and `LVW '18`
`k ≥ 3` hyperclique vs. directed `(k + 1)`-cycle theory (`k = 2` refutation and `3`-uniform
shadow separation). -/
theorem np85_eg04_lvw18_kclique_vs_hyperclique_bridge :
    -- (1) Nešetřil–Poljak (`'85`) + `SharpW1MotifDichotomyCore` trace & sharpness guard:
    ((∀ {r b : ℕ}, 1 ≤ r → ∀ (G : SimpleGraphSpec b),
        HasClique G (3 * r) ↔ HasTriangle (cliqueTupleGraph r G)) ∧
      (∀ (r : ℕ), 1 ≤ r → ∀ {b : ℕ} (G : SimpleGraphSpec b),
        homCount (completeGraph (3 * r)) G = Matrix.trace (adjMat (cliqueTupleGraph r G) ^ 3)) ∧
      (∀ (r ωNum ωDen : ℕ), 1 ≤ r → 1 ≤ ωDen → ωNum < 3 * ωDen →
        ωNum * r < (3 * r) * ωDen ∧ (3 * r) * ωDen < (3 * r + 1) * ωDen) ∧
      (HasClique complete6Graph 6 ∧ HasTriangle (cliqueTupleGraph 2 complete6Graph) ∧
        ¬ HasClique almostComplete6Graph 6 ∧ ¬ HasTriangle (cliqueTupleGraph 2 almostComplete6Graph) ∧
        HasTriangle twoTriangles6Graph ∧ ¬ HasClique twoTriangles6Graph 6)) ∧
    -- (2) Eisenbrand–Grandoni (`'04`) rectangular MM & Williams (`'05`) `2`-CSP:
    ((∀ {k n : ℕ} (_hk : 3 ≤ k) (hn : 0 < n) (G : SimpleGraphSpec n),
        let p := egPartition k
        HasClique G k ↔
          ∃ (x : Fin (n ^ p.1)) (z : Fin (n ^ p.2.2)),
            0 < ((egTupleMatrix hn p.1 p.2.1 G * egTupleMatrix hn p.2.1 p.2.2 G) x z) ∧
            egTupleMatrix hn p.1 p.2.2 G x z = 1) ∧
      (∀ (k : ℕ), 3 ≤ k → ∀ {ω : ℝ}, 2 ≤ ω → ω < 3 →
        ω * ((k / 3 : ℕ) : ℝ) + ((k % 3 : ℕ) : ℝ) < (k : ℝ)) ∧
      (∀ {m : ℕ} (hm : 0 < m) (ψ : TwoCSPInstance m),
        ψ.Satisfiable ↔ HasTriangle (twoCSPTripartiteGraph hm ψ))) ∧
    -- (3) `LVW '18` `k ≥ 3` hyperclique (`k = 2` refutation, shadow separation, cycles):
    ((∀ {n ℓ : ℕ} (H : UniformHypergraph n 2),
        HasHyperclique H ℓ ↔ HasClique (hypergraphToSimpleGraph H) ℓ) ∧
      ((∀ u v : Fin 4,
          (hypergraphTwoShadow complete3Hyper4).adj u v =
            (hypergraphTwoShadow punctured3Hyper4).adj u v) ∧
        HasHyperclique complete3Hyper4 4 ∧ ¬ HasHyperclique punctured3Hyper4 4) ∧
      (∀ (M : TimeModel) (k ℓ : ℕ) (hk : 3 ≤ k) (hkl : k < ℓ),
        (∀ b : ℕ, 1 ≤ b →
          ∃ U : (hypercliqueProblem k (ℓ + 1) hk).Inst → ℕ, ∃ Ku : ℕ,
            (∀ x, U x ^ b ≤ Ku * (x.1 + 1) ^ (b * (ℓ + 1) - 1)) ∧
            M.Computes (fun x : (hypercliqueProblem k (ℓ + 1) hk).Inst =>
              match x with
              | ⟨0, _⟩ => []
              | ⟨m + 1, H⟩ => (List.finRange (m + 1)).map fun v =>
                  (⟨m, linkRestrictedHypergraph H v⟩ : (hypercliqueProblem k ℓ hk).Inst)) U) →
        HypercliqueHypothesis M k (ℓ + 1) hk (Nat.lt_succ_of_lt hkl) →
        HypercliqueHypothesis M k ℓ hk hkl) ∧
      (∀ {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k) (H : PartiteUniformHypergraph n k (k + 1)),
        (hypercliqueCycleGraph hn hk H).edgeCount ≤ (k + 1) * n ^ k ∧
        (HasPartiteHyperclique H ↔
          HasDirectedCycle (hypercliqueCycleGraph hn hk H) (k + 1) (Nat.succ_pos k))) ∧
      (∀ {n k r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) (H : PartiteUniformHypergraph n k ((k + 1) * r)),
        HasPartiteHyperclique H ↔ HasPartiteHyperclique (groupPartiteHypergraph hn hr H)) ∧
      (HasPartiteHyperclique (toPartiteHypergraph complete3Hyper4 4) ∧
        ¬ HasPartiteHyperclique (toPartiteHypergraph punctured3Hyper4 4))) :=
  have h6 := sixClique_k2_pair_triangle_witness
  have hSh := three_uniform_shadow_separation_witness
  have hLvw := lvw18_concrete_3_4_hyperclique_cycle_witness
  ⟨⟨fun hr G => hasClique_3r_iff_hasTriangle_tuple _ hr G,
    fmm_clique_sharpness_guard.1,
    fmm_clique_sharpness_guard.2.1,
    ⟨h6.1.1, h6.1.2.1, h6.2.1.1, h6.2.1.2.1, h6.2.2.1, h6.2.2.2.1⟩⟩,
   ⟨fun hk hn G => hasClique_iff_egRectMM hk hn G,
    fun k hk _ hω2 hω3 => (eg04_exponent_beats_naive k hk hω2 hω3).2.1,
    fun hm ψ => twoCSP_sat_iff_hasTriangle hm ψ⟩,
   ⟨fun H => two_uniform_hyperclique_iff_hasClique H,
    ⟨hSh.1, hSh.2.2.1, hSh.2.2.2⟩,
    fun M k ℓ hk hkl hRed hHyp => hyperclique_hypothesis_downward M k ℓ hk hkl hRed hHyp,
    fun hn hk H => ⟨hypercliqueCycleGraph_edgeCount_le hn hk H,
      hasPartiteHyperclique_iff_directedCycle hn hk H⟩,
    fun hn hr H => hasPartiteHyperclique_grouped_iff hn hr H,
    ⟨hLvw.1, hLvw.2.2.1⟩⟩⟩

/-! ## Section 2: Bridge 2 — `SETH` / `OV` / `EditDistance` / `LCS` & `ABW '15` vs. `Lee '02` CFG -/

/-- **Bridge 2 (`seth_ov_edit_dist_lcs_cfg_lee02_bridge`):**
Unites `ETH` (`IPZ`), `SETH` pathwidth (`LMS`), Williams `'05` `k-SAT → OV`, Backurs–Indyk
`'15` `OV → EditDistance`, `ABW '15` `OV → LCS`, `ABW '15` constant-size-grammar (`|G| = 147`)
`k`-Clique → CFG with `K₃`/`P₃` and `fastValiantComplete` witnesses, and Lee `'02` / Valiant `'75`
subcubic CFG–BMM equivalence. -/
theorem seth_ov_edit_dist_lcs_cfg_lee02_bridge :
    -- (1) Upstream `ETH` & `SETH` pathwidth anchors:
    ((∀ (M : TimeModel), threeSATtoIndSet.Efficient M → ETH M → ¬ SubExp M indSetProblem) ∧
      (∀ (M : TimeModel), threeSATtoIndSet.Efficient M →
        indSetToVertexCover.Efficient M → indSetToClique.Efficient M → ETH M →
        ¬ SubExp M vertexCoverProblem ∧ ¬ SubExp M cliqueProblem) ∧
      (∀ {M : TimeModel}, SETH M →
        (∀ k : ℕ, ∃ U Ku cu,
          (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [lmsISReduce x]) U) →
        ∀ {num den : ℕ}, 1 ≤ den → num < 2 * den → ¬ InBaseTime M pwIndSetProblem num den)) ∧
    -- (2) `SETH` lower bounds for `OV`, `EditDistance`, & `LCS` + gadgets & `d = 2` witnesses:
    ((∀ (M : TimeModel), SETH M →
        (∀ k : ℕ, ∃ (U : (kSAT k).Inst → ℕ) (Ku cu : ℕ),
          (∀ x : (kSAT k).Inst, U x ≤ Ku * 2 ^ (x.1 - x.1 / 2) * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [ksatToOV x]) U) →
        ¬ HasSubquadraticTime M ovProblem) ∧
      ((∀ u v : Bool × Bool, editDist (biVecU u) (biVecV v) = 4 + 2 * innerProdPair u v) ∧
        (∀ x : ovProblem.Inst, 1 ≤ x.1 → (ovProblem.Yes x ↔ editDistProblem.Yes (ovToEditDist x))) ∧
        (∀ (M : TimeModel), SETH M →
          (∀ k : ℕ, ∃ (U : (kSAT k).Inst → ℕ) (Ku cu : ℕ),
            (∀ x : (kSAT k).Inst, U x ≤ Ku * 2 ^ (x.1 - x.1 / 2) * ((kSAT k).size x + 1) ^ cu) ∧
            M.Computes (fun x => [ksatToOV x]) U) →
          (∃ (U : ovProblem.Inst → ℕ) (Ku cu : ℕ),
            (∀ x : ovProblem.Inst, U x ≤ Ku * (ovProblem.param x + 1) * (ovProblem.size x + 1) ^ cu) ∧
            M.Computes (fun x => [ovToEditDist x]) U) →
          ¬ HasSubquadraticTime M editDistProblem)) ∧
      ((∀ (xs ys : List (Fin 7)),
          editDistNoSub xs ys + 2 * lcsLen xs ys = xs.length + ys.length) ∧
        (∀ u v : Bool × Bool, lcsLen (lcsVecU u) (lcsVecV v) = 7 - innerProdPair u v) ∧
        (∀ x : ovProblem.Inst, 1 ≤ x.1 → (ovProblem.Yes x ↔ lcsProblem.Yes (ovToLCS x))) ∧
        (∀ (M : TimeModel), SETH M →
          (∀ k : ℕ, ∃ (U : (kSAT k).Inst → ℕ) (Ku cu : ℕ),
            (∀ x : (kSAT k).Inst, U x ≤ Ku * 2 ^ (x.1 - x.1 / 2) * ((kSAT k).size x + 1) ^ cu) ∧
            M.Computes (fun x => [ksatToOV x]) U) →
          (∃ (U : ovProblem.Inst → ℕ) (Ku cu : ℕ),
            (∀ x : ovProblem.Inst, U x ≤ Ku * (ovProblem.param x + 1) * (ovProblem.size x + 1) ^ cu) ∧
            M.Computes (fun x => [ovToLCS x]) U) →
          ¬ HasSubquadraticTime M lcsProblem))) ∧
    -- (3) `ABW '15` constant grammar (`|G| = 147`) vs. `Lee '02` / `Valiant '75` BMM–CFG:
    ((abwGrammar.ruleCount = 147 ∧
      (∀ {n r : ℕ} (_hn : 1 ≤ n) (_hr : 1 ≤ r) (G : Fin n → Fin n → Bool)
        (_hG : ∀ u v : Fin n, G u v = G v u) (A B C : List (Fin r → Fin n)),
        Accepts abwGrammar (abwWord n r G A B C) ↔ HasTripartiteRClique n r G A B C) ∧
      (∀ {n r : ℕ} (G : Fin n → Fin n → Bool) (A B C : List (Fin r → Fin n)),
        (abwWord n r G A B C).length ≤ (2 * A.length + B.length + C.length) * (2 * r * r * (n + 2) + 3)) ∧
      (∀ {m : ℕ} (hm : 1 ≤ m) (A B : BoolMat m),
        (leeGrammar (leeG_pos hm) (leeEll_pos m)
          (padBoolMat (le_leeG_mul_leeEll hm) A) (padBoolMat (le_leeG_mul_leeEll hm) B)).ruleCount ≤ 25 * m ^ 2) ∧
      (HasSubcubicCFGCParser ↔ HasSubcubicBMM) ∧
      (∀ (c : ℝ), 0 ≤ c → ∀ (P : CFGCParser) (C ε : ℝ), 0 ≤ C → 0 < ε → 2 * c + (1 - min (ε / 3) 1) < 3 →
        (∀ {Alpha V : Type} [Fintype V] [Fintype Alpha] [DecidableEq V] [DecidableEq Alpha]
          (G : CNFGrammar Alpha V) (w : List Alpha),
          P.cost G w ≤ C * ((G.ruleCount + 1 : ℕ) : ℝ) ^ c * ((w.length + 1 : ℕ) : ℝ) ^ (3 - ε)) →
        HasSubcubicBMM)) ∧
      (let wK := abwWord 3 1 abwK3 abwTriplesA3 abwTriplesA3 abwTriplesA3
       let wP := abwWord 3 1 abwP3 abwTriplesA3 abwTriplesA3 abwTriplesA3
       HasTripartiteRClique 3 1 abwK3 abwTriplesA3 abwTriplesA3 abwTriplesA3 ∧ Accepts abwGrammar wK ∧
       ¬ HasTripartiteRClique 3 1 abwP3 abwTriplesA3 abwTriplesA3 abwTriplesA3 ∧ ¬ Accepts abwGrammar wP ∧
       fastValiantComplete abwGrammar (valiantPow2Exp wK.length) (fastInitPad abwGrammar wK)
         ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ _) (le_pow_valiantPow2Exp wK.length)⟩
         ⟨wK.length, lt_of_lt_of_le (Nat.lt_succ_self _) (le_pow_valiantPow2Exp wK.length)⟩
         abwGrammar.start = true ∧
       fastValiantComplete abwGrammar (valiantPow2Exp wP.length) (fastInitPad abwGrammar wP)
         ⟨0, lt_of_lt_of_le (Nat.zero_lt_succ _) (le_pow_valiantPow2Exp wP.length)⟩
         ⟨wP.length, lt_of_lt_of_le (Nat.lt_succ_self _) (le_pow_valiantPow2Exp wP.length)⟩
         abwGrammar.start = false) ∧
      (Accepts dyckGrammar [false, false, true, false, true, true] ∧
        ¬ Accepts dyckGrammar [false, true, true, false]) ∧
      (∀ {m : ℕ} (hm : 1 ≤ m) (A B : BoolMat m) (i j : Fin m),
        let ℓ := leeEll m; let g := leeG m
        let A' := padBoolMat (le_leeG_mul_leeEll hm) A
        let B' := padBoolMat (le_leeG_mul_leeEll hm) B
        let i₁ : Fin g := ⟨i.val / ℓ, Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]; exact lt_of_lt_of_le i.isLt (le_leeG_mul_leeEll hm))⟩
        let i₂ : Fin ℓ := ⟨i.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
        let j₁ : Fin g := ⟨j.val / ℓ, Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_comm]; exact lt_of_lt_of_le j.isLt (le_leeG_mul_leeEll hm))⟩
        let j₂ : Fin ℓ := ⟨j.val % ℓ, Nat.mod_lt _ (leeEll_pos m)⟩
        bmmMul A B i j = true ↔
          Derives (leeGrammar (leeG_pos hm) (leeEll_pos m) A' B') (.S i₁ j₁)
            (wordSlice (leeString ℓ) (ℓ - 1 - i₂.val) (2 * ℓ + 2 + j₂.val)))) :=
  ⟨⟨not_subExp_indSet_of_eth, not_subExp_vc_clique_of_eth,
    fun {_} hseth himpl {_ _} hden hlt => not_inBaseTime_pwIndSet_of_seth hseth himpl hden hlt⟩,
   ⟨ov_not_subquadratic_of_seth,
    ⟨ed_vector_gadget_d2_witness.1, editDist_ovToEditDist_le_iff, editDistance_not_subquadratic_of_seth⟩,
    ⟨fun xs ys => editDistNoSub_add_two_lcsLen xs ys, lcs_vector_gadget_d2_witness.2,
     lcs_ovToLCS_ge_iff, lcs_not_subquadratic_of_seth⟩⟩,
   ⟨abw15_kclique_to_cfg_and_lee02_contrast, abw15_concrete_k3_vs_p3_witness,
    dyck_valiant_witness, lee02_bmm_reduces_to_cfg_parsing.1⟩⟩

/-! ## Section 3: Bridge 3 — `BRSV` Fine-Grained Crypto vs. `Bogdanov–Trevisan` & Natural Proofs -/

/-- **Bridge 3 (`brsv_fgc_lipton91_bogdanov_trevisan_bridge`):**
Unites `BRSV '17/'18` worst-to-average-case reductions (`OV`, `3SUM`, `k`-Clique) with the `p > N²`
non-wrapping guard and `ZMod 2` vs `ZMod 101` falsifier, `Lipton '91` random self-reducibility,
`Bogdanov–Trevisan` barrier evasion for `InP`/`InNC1`, and Razborov–Rudich natural proofs. -/
theorem brsv_fgc_lipton91_bogdanov_trevisan_bridge :
    -- (1) `BRSV '17/'18` polynomial worst-to-average-case (`OV`, `3SUM`, `k`-Clique):
    ((∀ (N d p : ℕ) [Fact (Nat.Prime p)], N * N < p → 2 * d + 1 < p →
        ∀ O : (Fin (2 * N * d) → ZMod p) → ZMod p,
          ((Finset.univ.filter fun y => O y ≠ MvPolynomial.eval y (ovMvPoly N d (ZMod p))).card : ℚ) /
              (Fintype.card (Fin (2 * N * d) → ZMod p) : ℚ) ≤ (1 : ℚ) / (3 * ((2 * d + 1 : ℕ) : ℚ)) →
          ∃ α : Fin (2 * d + 1) → ZMod p, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
            ∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card (Fin (2 * N * d) → ZMod p) : ℕ) : ℚ) < 1 →
              ∃ C : OracleSelfCorrector (X := Fin (2 * N * d) → ZMod p)
                  (Ω := Fin (2 * N * d) → ZMod p) (F := ZMod p) k (2 * d + 1),
                C.trial = lineSelfCorrect O α ∧
                ∀ U V : Fin N → Fin d → Bool,
                  let x := packOVVecs (ZMod p) (fun i c => boolToField (ZMod p) (U i c))
                    (fun j c => boolToField (ZMod p) (V j c))
                  C.eval x = (orthPairCount U V : ZMod p) ∧ (HasOrthPair U V ↔ C.eval x ≠ 0)) ∧
      (∀ (N t Q p : ℕ) (m : Fin t → ℕ) [Fact (Nat.Prime p)],
        N * N < p → 9 * t * Q + 1 < p → 3 * Q ≤ p → (∀ r : Fin t, 1 ≤ m r ∧ m r ≤ Q) →
        ∀ (C_tgt : Fin N → ℤ), Function.Injective C_tgt →
        (∀ (A B : Fin N → ℤ) (i j k : Fin N),
          A i + B j + C_tgt k = 0 ↔ ∀ r : Fin t, (A i + B j + C_tgt k) % (m r : ℤ) = 0) →
        ∀ O : (Fin (3 * N * t) → ZMod p) → ZMod p,
          ((Finset.univ.filter fun y =>
              O y ≠ MvPolynomial.eval y (threeSumMvPoly N t Q m (ZMod p))).card : ℚ) /
              (Fintype.card (Fin (3 * N * t) → ZMod p) : ℚ) ≤
              (1 : ℚ) / (3 * ((9 * t * Q + 1 : ℕ) : ℚ)) →
          ∃ α : Fin (9 * t * Q + 1) → ZMod p, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
            ∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card (Fin (3 * N * t) → ZMod p) : ℕ) : ℚ) < 1 →
              ∃ C : OracleSelfCorrector (X := Fin (3 * N * t) → ZMod p)
                  (Ω := Fin (3 * N * t) → ZMod p) (F := ZMod p) k (9 * t * Q + 1),
                C.trial = lineSelfCorrect O α ∧
                ∀ A B : Fin N → ℤ,
                  let x := packThreeSumResidues (ZMod p) (threeSumResidueTable (ZMod p) A m)
                    (threeSumResidueTable (ZMod p) B m) (threeSumResidueTable (ZMod p) C_tgt m)
                  C.eval x = (threeSumCount A B C_tgt : ZMod p) ∧
                  (HasThreeSum A B C_tgt ↔ C.eval x ≠ 0)) ∧
      (∀ (n k p : ℕ) [Fact (Nat.Prime p)], Nat.choose n k < p → k * (k - 1) / 2 + 1 < p →
        ∀ O : (Fin (n * n) → ZMod p) → ZMod p,
          ((Finset.univ.filter fun y => O y ≠ MvPolynomial.eval y (kCliqueMvPoly n k (ZMod p))).card : ℚ) /
              (Fintype.card (Fin (n * n) → ZMod p) : ℚ) ≤
              (1 : ℚ) / (3 * ((k * (k - 1) / 2 + 1 : ℕ) : ℚ)) →
          ∃ α : Fin (k * (k - 1) / 2 + 1) → ZMod p, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
            ∀ r : ℕ, ((8 : ℚ) / 9) ^ r * ((Fintype.card (Fin (n * n) → ZMod p) : ℕ) : ℚ) < 1 →
              ∃ C : OracleSelfCorrector (X := Fin (n * n) → ZMod p)
                  (Ω := Fin (n * n) → ZMod p) (F := ZMod p) r (k * (k - 1) / 2 + 1),
                C.trial = lineSelfCorrect O α ∧
                ∀ G : SimpleGraphSpec n,
                  C.eval (packGraphAdj (ZMod p) G) = (kCliqueCount G k : ZMod p) ∧
                  (HasClique G k ↔ C.eval (packGraphAdj (ZMod p) G) ≠ 0))) ∧
    -- (2) Mandatory `p > N²` small-field `ZMod 2` vs `ZMod 101` falsifier + `Lipton '91` witnesses:
    ((∃ U V : Fin 2 → Fin 2 → Bool, HasOrthPair U V ∧ orthPairCount U V = 2 ∧
        (orthPairCount U V : ZMod 2) = 0 ∧ (orthPairCount U V : ZMod 101) ≠ 0) ∧
      (∃ A B C : Fin 2 → ℤ, Function.Injective C ∧ HasThreeSum A B C ∧
        threeSumCount A B C = 2 ∧ (threeSumCount A B C : ZMod 2) = 0 ∧
        (threeSumCount A B C : ZMod 101) ≠ 0) ∧
      (∃ G : SimpleGraphSpec 4, HasClique G 3 ∧ kCliqueCount G 3 = 4 ∧
        (kCliqueCount G 3 : ZMod 2) = 0 ∧ (kCliqueCount G 3 : ZMod 101) ≠ 0) ∧
      (∀ {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F],
        n + 1 < Fintype.card F → ∀ O : Matrix (Fin n) (Fin n) F → F,
        ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F => O M ≠ permMat M).card : ℚ) /
            (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤ (1 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ)) →
        ∃ α : Fin (n + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
          (∀ A : Matrix (Fin n) (Fin n) F,
            (2 : ℚ) / 3 ≤
              ((Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F =>
                  lineSelfCorrect O α A R = permMat A).card : ℚ) /
                (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ)) ∧
          (∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card F ^ (n * n) : ℕ) : ℚ) < 1 →
            ∃ C : OracleSelfCorrector
                (X := Matrix (Fin n) (Fin n) F) (Ω := Matrix (Fin n) (Fin n) F) (F := F) k (n + 1),
              C.trial = lineSelfCorrect O α ∧ C.totalQueries = (2 * k + 1) * (n + 1) ∧
              ∀ A : Matrix (Fin n) (Fin n) F, C.eval A = permMat A)) ∧
      (Fintype.card (ZMod 2) = 2 ∧
        ¬ (∃ α : Fin 3 → ZMod 2, Function.Injective α ∧ ∀ j, α j ≠ 0) ∧
        (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)), permMat M = M.det))) ∧
    -- (3) `Bogdanov–Trevisan` vs `BRSV` in `P`/`NC¹`, plus Razborov–Rudich natural proofs:
    ((((∃ (L' : Word → Bool) (D : PTimeSampler),
          InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
        InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord) ∧
      (∀ L : Word → Bool, InP L →
        InCoNPPoly L ∧ InNPPoly L ∧
        (∀ (L' : Word → Bool) (D : PTimeSampler), InNP L' → SmoothNonAdaptiveBBReduction L L' D →
          InCoNPPoly L ∧ InNPPoly L)) ∧
      (InNC1 bfvpWord ∧
        (InBM_P cvpWord ∧ (∀ L : Word → Bool, InBM_P L → ProjReduces L cvpWord)) ∧
        (ProjReduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InBM_P L → InNC1 L) ∧
        (KRWConjecture → ¬ ProjReduces cvpWord bfvpWord))) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
          ∀ P : TruthTableProperty,
            ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
        (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
          UsefulAgainstBitSize (isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1)))) :=
  have hf := brsv_small_field_p2_falsifier
  have hbt := brsv_inP_evades_bogdanov_trevisan
  have hz2 := small_field_zmod2_sharpness
  ⟨⟨fun N d p _hp hpN2 hpd O herr => brsv_ov_worst_to_avg N d p hpN2 hpd O herr,
    fun N t Q p m _hp hpN2 hpDeg hpQ hm C_tgt hC hcrt O herr =>
      brsv_threeSum_worst_to_avg N t Q p m hpN2 hpDeg hpQ hm C_tgt hC hcrt O herr,
    fun n k p _hp hpCh hpDeg O herr => brsv_kClique_worst_to_avg n k p hpCh hpDeg O herr⟩,
   ⟨⟨_, _, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩,
    ⟨_, _, _, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.1⟩,
    ⟨_, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    brsv_perm_and_poly_worst_to_avg_bridge.1,
    ⟨hz2.1, hz2.2.1, hz2.2.2.2⟩⟩,
   ⟨hbt,
    ⟨razborov_rudich_natural_proofs_barrier,
      fun S hS => let h := firstHardTable_useful_yet_anti_large S hS; ⟨h.1, h.2.1⟩⟩⟩⟩

/-! ## Section 4: Unconditional Combined Core -/

/-- **Unconditional Combined Core (`hyperclique_fine_grained_crypto_unconditional_core`):**
Packages Bridges 1–3 with `FineGrainedTreewidthAndMotifAtlas` unconditional core and
`GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence` without Peano consistency. -/
theorem hyperclique_fine_grained_crypto_unconditional_core :
    -- (1) `NP '85` / `EG '04` `k`-Clique vs. `LVW '18` `k ≥ 3` Hyperclique:
    (∀ {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k) (H : PartiteUniformHypergraph n k (k + 1)),
      HasPartiteHyperclique H ↔
        HasDirectedCycle (hypercliqueCycleGraph hn hk H) (k + 1) (Nat.succ_pos k)) ∧
    -- (2) `SETH` lower bounds (`OV`, `EditDistance`, `LCS`), `ABW '15` CFG (`|G| = 147`), & `Lee '02`:
    ((∀ {n r : ℕ} (_hn : 1 ≤ n) (_hr : 1 ≤ r) (G : Fin n → Fin n → Bool)
        (_hG : ∀ u v : Fin n, G u v = G v u) (A B C : List (Fin r → Fin n)),
        Accepts abwGrammar (abwWord n r G A B C) ↔ HasTripartiteRClique n r G A B C) ∧
      abwGrammar.ruleCount = 147 ∧
      (HasSubcubicCFGCParser ↔ HasSubcubicBMM) ∧
      (∀ (M : TimeModel), SETH M →
        (∀ k : ℕ, ∃ (U : (kSAT k).Inst → ℕ) (Ku cu : ℕ),
          (∀ x : (kSAT k).Inst, U x ≤ Ku * 2 ^ (x.1 - x.1 / 2) * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [ksatToOV x]) U) →
        (∃ (U : ovProblem.Inst → ℕ) (Ku cu : ℕ),
          (∀ x : ovProblem.Inst, U x ≤ Ku * (ovProblem.param x + 1) * (ovProblem.size x + 1) ^ cu) ∧
          M.Computes (fun x => [ovToEditDist x]) U) →
        ¬ HasSubquadraticTime M editDistProblem)) ∧
    -- (3) `BRSV '17/'18` worst-to-average reductions & `Bogdanov–Trevisan` evasion inside `P`/`NC¹`:
    ((∀ L : Word → Bool, InP L →
        InCoNPPoly L ∧ InNPPoly L ∧
        (∀ (L' : Word → Bool) (D : PTimeSampler), InNP L' → SmoothNonAdaptiveBBReduction L L' D →
          InCoNPPoly L ∧ InNPPoly L)) ∧
      ((∃ (L' : Word → Bool) (D : PTimeSampler),
          InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
        InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord)) ∧
    -- (4) Upstream `SETH` treewidth / `#W[1]` motif core & `¬InP satWord` characterization:
    ((∀ (H : FiniteHypergraph), treeWidth H ≤ pathWidth H) ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  have hb1 := np85_eg04_lvw18_kclique_vs_hyperclique_bridge
  have hb2 := seth_ov_edit_dist_lcs_cfg_lee02_bridge
  have hb3 := brsv_fgc_lipton91_bogdanov_trevisan_bridge.{0}
  have hft := FineGrainedTreewidthAndMotifAtlas.fine_grained_treewidth_and_motif_unconditional_core
  ⟨fun hn hk H => (hb1.2.2.2.2.2.1 hn hk H).2,
   ⟨hb2.2.2.1.2.1, hb2.2.2.1.1, hb2.2.2.1.2.2.2.2.1, hb2.2.1.2.1.2.2⟩,
   ⟨hb3.2.2.1.2.1, hb3.2.2.1.1⟩,
   ⟨hft.1.2.1, hft.2.2.2.2.2⟩⟩

/-! ## Section 5: Isolated Peano Grand-Barrier Capstone -/

section PeanoCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated Peano Grand-Barrier Capstone (`hyperclique_fine_grained_crypto_peano_capstone`):**
Isolated in the final section so Bridges 1–3 and the unconditional core remain strictly free of
`Entailment.Consistent Peano`. Combines `hyperclique_fine_grained_crypto_unconditional_core`,
`FineGrainedTreewidthAndMotifAtlas.fine_grained_treewidth_and_motif_grand_barrier_capstone`, and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under `[Entailment.Consistent Peano]`. -/
theorem hyperclique_fine_grained_crypto_peano_capstone [Entailment.Consistent Peano] :
    -- (1) Full unconditional hyperclique / `SETH` / `CFG` / `BRSV` core:
    ((∀ {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k) (H : PartiteUniformHypergraph n k (k + 1)),
        HasPartiteHyperclique H ↔
          HasDirectedCycle (hypercliqueCycleGraph hn hk H) (k + 1) (Nat.succ_pos k)) ∧
      ((∀ {n r : ℕ} (_hn : 1 ≤ n) (_hr : 1 ≤ r) (G : Fin n → Fin n → Bool)
          (_hG : ∀ u v : Fin n, G u v = G v u) (A B C : List (Fin r → Fin n)),
          Accepts abwGrammar (abwWord n r G A B C) ↔ HasTripartiteRClique n r G A B C) ∧
        abwGrammar.ruleCount = 147 ∧
        (HasSubcubicCFGCParser ↔ HasSubcubicBMM)) ∧
      (∀ L : Word → Bool, InP L →
        InCoNPPoly L ∧ InNPPoly L ∧
        (∀ (L' : Word → Bool) (D : PTimeSampler), InNP L' → SmoothNonAdaptiveBBReduction L L' D →
          InCoNPPoly L ∧ InNPPoly L))) ∧
    -- (2) Cross-frontier four-barrier & relativization synthesis (`GrandBarrierSynthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  have hu := hyperclique_fine_grained_crypto_unconditional_core
  have hf := FineGrainedTreewidthAndMotifAtlas.fine_grained_treewidth_and_motif_grand_barrier_capstone
  ⟨⟨hu.1, ⟨hu.2.1.1, hu.2.1.2.1, hu.2.1.2.2.1⟩, hu.2.2.1.1⟩, hf.2⟩

end PeanoCapstone

end PNP.HypercliqueAndFineGrainedCryptoAtlas
