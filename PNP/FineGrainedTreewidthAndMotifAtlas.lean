/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.LMSPathwidthSETHReductionCore
import PNP.LMSBlockEncodingColoringCore
import PNP.LMSDomSetAndCKNSharpnessCore
import PNP.HomomorphismBasisMobiusCore
import PNP.DalmauJonssonTreewidthDichotomyCore
import PNP.SharpW1MotifDichotomyCore
import PNP.IPZSERFReductionsAndETHSETH
import PNP.GraphBranchWidthAndTreeWidthCore
import PNP.CanonicalGraphWidthFamilies
import PNP.Val79CountingReductionCore
import PNP.ParameterizedProofSystemsCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Fine-Grained Pathwidth/Treewidth SETH Bounds and `#W[1]` Homomorphism-Basis Atlas

This synthesis module unites the fine-grained `SETH`-conditional pathwidth/treewidth lower bounds
(Lokshtanov–Marx–Saurabh 2011/2018; Cygan–Kratsch–Nederlof 2018) with the homomorphism-basis
framework for parameterized subgraph counting (Lovász 1967; Dalmau–Jonsson 2004; Curticapean–Marx
2014; Curticapean–Dell–Marx 2017) and existing repository anchors across width theory, counting
reductions, parameterized proof systems, and complexity-theoretic barriers.

## Module Structure

1. **Bridge 1 (`seth_pathwidth_treewidth_branchwidth_bridge`):**
   Unites the `SETH`-conditional `(2 - ε)^{pw}` Independent Set, `(q - ε)^{pw}` `q`-Coloring,
   `(3 - ε)^{pw}` `3`-Coloring, `(3 - ε)^{pw}` Dominating Set, and `(2 + √2 - ε)^{pw}` Undirected
   Hamiltonian Cycle lower bounds with the variable-count `SETH` clocking guard, the width chain
   `bw ≤ tw + 1 ≤ pw + 1`, the `ETH` lower bounds from `IPZSERFReductionsAndETHSETH`, and finite
   choice-free synchronization and gadget witnesses.
2. **Bridge 2 (`cdm17_motif_basis_and_sharpW1_dichotomy_bridge`):**
   Unites the partition-lattice Möbius inversion identity, the choice-free `5 × 5` Lovász
   nonsingularity witness (`det(L) = 384 ≠ 0`), complexity monotonicity via counting Turing
   reductions (`Val79CountingReductionCore.CountTuringRed`), the Dalmau–Jonsson `#Hom(ℋ)`
   treewidth dichotomy, the Curticapean–Marx unbounded-matching quotient treewidth jump, the
   exact universal `P_4` and `3K_2` Möbius expansions and finite host-graph witnesses, the
   `m × m` grid exact treewidth/branchwidth anchors (`CanonicalGraphWidthFamilies`), and the
   parameterized proof-system simulation chain (`ParameterizedProofSystemsCore`).
3. **Bridge 3 (`natural_proofs_and_sharpness_guards_bridge`):**
   Pairs the Razborov–Rudich natural-proofs barrier and anti-large usefulness witness
   (`NaturalProofsBarrier`) with explicit fine-grained sharpness guards: the `CKN '18`
   `2 + √2 < 7/2 < 4` upper-bound guard against naive `4^{tw}` claims, the Nešetřil–Poljak
   fast-matrix-multiplication `O(n^{ωk/3})` clique-counting sharpness guard, and the parameter-
   padding clocking guard.
4. **Unconditional Core (`fine_grained_treewidth_and_motif_unconditional_core`):**
   Packages Bridges 1–3 with no arithmetic consistency assumptions.
5. **Isolated Consistency Capstone (`fine_grained_treewidth_and_motif_grand_barrier_capstone`):**
   Isolated in the final section; combines the unconditional core with the cross-module barrier
   syntheses from `GrandBarrierSynthesis`.

**Scope boundary.** Every fine-grained and parameterized hardness result proved here is strictly
conditional on `ETH`, `SETH`, or `#W[1]`-hardness via explicit reductions; no unconditional
separation of `P` from `NP` or non-monotone Boolean circuit lower bound is claimed.
-/

namespace PNP.FineGrainedTreewidthAndMotifAtlas

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IndependentSetAndVertexCoverCNFCore (IsIndSet)
open PNP.GraphKColoringCNFCore (IsProperKColoring)
open PNP.IPZSERFReductionsAndETHSETH
  (TimeModel ParamProblem ExpBound ETH SETH SubExp kSAT indSetProblem vertexCoverProblem
   cliqueProblem threeSATtoIndSet indSetToVertexCover indSetToClique
   not_subExp_indSet_of_eth not_subExp_vc_clique_of_eth)
open PNP.GraphBranchWidthAndTreeWidthCore
  (FiniteHypergraph TreeDecomp HasTreeWidth HasBranchWidth treeWidth branchWidth
   tseitinToHypergraph bw_le_tw_plus_one tw_le_three_halves_bw)
open PNP.CanonicalGraphWidthFamilies
  (grid2Graph grid2Graph_tw_exact grid2Graph_bw_bounds)
open PNP.Val79CountingReductionCore (CountProblem CountTuringRed)
open PNP.ParameterizedProofSystemsCore
  (ParamCNFFamily FPTPSimulates fptDAGResSystem fptTreeResSystem fptCPSystem
   InFPTTreeRes InFPTDAGRes InFPTCP fpt_simulation_chain)
open PNP.NaturalProofsBarrier
  (PRFEnsemble PRFSecure TruthTableProperty ConstructiveProperty LargeDensity
   UsefulAgainstBitSize isFirstHardProp uniformHits
   razborov_rudich_natural_proofs_barrier firstHardTable_useful_yet_anti_large)
open PNP.LMSPathwidthSETHReductionCore
  (simpleGraphToHypergraph HasPathWidth pathWidth
   hasTreeWidth_of_hasPathWidth treeWidth_le_pathWidth hasBranchWidth_of_hasPathWidth
   kSAT_param_eq_varCount padded_param_collapses_exp InBaseTime
   pwIndSetProblem lmsISReduce not_inBaseTime_pwIndSet_of_seth
   syncPathGraph LitStep lmsScheduleGraph lmsScheduleTarget)
open PNP.LMSBlockEncodingColoringCore
  (pwKColProblem lmsColorReduce not_inBaseTime_pwKCol_of_seth not_inBaseTime_pw3Col_of_seth
   ColorStep forbidColorGraph)
open PNP.LMSDomSetAndCKNSharpnessCore
  (pwDomSetProblem lmsDomReduce not_inBaseTime_pwDomSet_of_seth
   pwHamCycleProblem cknPellA LtTwoPlusSqrtTwo GtTwoPlusSqrtTwo
   not_inBaseTime_pwHamCycle_of_ckn_packing ckn18_undirected_hamCycle_sharpness_guard
   IsDomSet HasHamCycle cycle4Graph starK13Graph
   witness_syncPath_P6_valid witness_block_packing_inequalities
   witness_lmsIS_small_sat_and_unsat witness_forbid3Col_single_coord
   witness_domSync_P6_monotonicity witness_hamCycle_C4_vs_K13)
open PNP.HomomorphismBasisMobiusCore
  (GraphObj graphObjSize GraphIso SetPartition fintypeSetPartition
   homCount injCount subCount quotHomCount quotientGraph IsIndepPart mobiusPart
   completeGraph graphK2 graphP3 graphK3 graphP4 graphC4 cycleGraph homCountExec
   injCount_eq_sum_mobius_quotHom cdm17_complexity_monotonicity_countTuringRed
   lovasz5Matrix lovasz5Matrix_det_eq_384 lovasz5Matrix_det_ne_zero)
open PNP.DalmauJonssonTreewidthDichotomyCore
  (homCountDP dpTableEntries grid2Simple GraphMinor dj04_hom_treewidth_dichotomy)
open PNP.SharpW1MotifDichotomyCore
  (IsVertexCoverGraph starGraph matchingGraph graph2K2 graph3K2 graphK13 graphP3PlusK2
   prismGraph k33Graph adjMat cliqueTupleGraph
   quotient_hasTreeWidth_of_vertexCover starGraph_quotient_tw_le_one matchingGraph_tw_le_one
   grouped_mobius_ne_zero_of_exists_quotient sub_to_quotient_hom_countTuringRed
   cm14_matching_sub_clique_countTuringRed sub_P4_mobius_exact sub_3K2_mobius_exact
   witness_motif_homCountExec_values witness_sub_3K2_and_P4_host_graphs
   fmm_clique_sharpness_guard)

/-! ## Section 1: SETH Pathwidth/Treewidth/Branchwidth Bridge -/

/-- **Bridge 1 (`seth_pathwidth_treewidth_branchwidth_bridge`):**
Unites the variable-count `SETH` clocking guard, the constructive width hierarchy
`bw(H) ≤ tw(H) + 1 ≤ pw(H) + 1`, the `LMS '11/'18` `SETH`-conditional pathwidth lower bounds for
Independent Set (`(2 - ε)^{pw}`), `q`-Coloring (`(q - ε)^{pw}` for `q ≥ 3`), `3`-Coloring
(`(3 - ε)^{pw}`), and Dominating Set (`(3 - ε)^{pw}`), the `CKN '18` `(2 + √2 - ε)^{pw}`
Undirected Hamiltonian Cycle lower bound and sharpness guard, the `IPZ` `ETH` lower bounds for
Independent Set / Vertex Cover / Clique, and all six choice-free finite synchronization and
gadget witnesses. -/
theorem seth_pathwidth_treewidth_branchwidth_bridge :
    -- (1) Variable-count `SETH` clocking discipline and width hierarchy `bw ≤ tw + 1 ≤ pw + 1`:
    ((∀ (k : Nat) (x : (kSAT k).Inst), (kSAT k).param x = x.1) ∧
      (∀ (H : FiniteHypergraph), treeWidth H ≤ pathWidth H) ∧
      (∀ (H : FiniteHypergraph) (k : Nat), HasPathWidth H k → HasTreeWidth H k) ∧
      (∀ (H : FiniteHypergraph) (k : Nat), HasPathWidth H k → HasBranchWidth H (k + 1)) ∧
      (∀ (H : FiniteHypergraph) (k : Nat), HasTreeWidth H k → HasBranchWidth H (k + 1)) ∧
      (∀ (H : FiniteHypergraph) (r w : Nat),
        H.HasMaxRank r → HasBranchWidth H w → HasTreeWidth H (max (r - 1) (3 * w / 2 - 1)))) ∧
    -- (2) `LMS '11/'18` `(2 - ε)^{pw}` IS, `(q - ε)^{pw}` `q`-Col, `(3 - ε)^{pw}` `3`-Col & DomSet:
    ((∀ {M : TimeModel}, SETH M →
        (∀ k : Nat, ∃ U Ku cu,
          (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [lmsISReduce x]) U) →
        ∀ {num den : Nat}, 1 ≤ den → num < 2 * den → ¬ InBaseTime M pwIndSetProblem num den) ∧
      (∀ {M : TimeModel} {q : Nat} (hq : 3 ≤ q), SETH M →
        (∀ (k b g : Nat) (hb : 1 ≤ b), ∃ U Ku cu,
          (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [lmsColorReduce q b g (Nat.le_trans (by decide) hq) hb x]) U) →
        ∀ {num den : Nat}, 1 ≤ den → num < q * den → ¬ InBaseTime M (pwKColProblem q) num den) ∧
      (∀ {M : TimeModel}, SETH M →
        (∀ (k b g : Nat) (hb : 1 ≤ b), ∃ U Ku cu,
          (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [lmsColorReduce 3 b g (by decide) hb x]) U) →
        ∀ {num den : Nat}, 1 ≤ den → num < 3 * den → ¬ InBaseTime M (pwKColProblem 3) num den) ∧
      (∀ {M : TimeModel}, SETH M →
        (∀ (k b g : Nat) (hb : 1 ≤ b), ∃ U Ku cu,
          (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [lmsDomReduce b g hb x]) U) →
        ∀ {num den : Nat}, 1 ≤ den → num < 3 * den → ¬ InBaseTime M pwDomSetProblem num den)) ∧
    -- (3) `CKN '18` `(2 + √2 - ε)^{pw}` Undirected HamCycle bound & `2 + √2 < 7/2 < 4` guard:
    ((∀ {M : TimeModel}, SETH M →
        (∀ (k b g : Nat), 2 ≤ b → 1 ≤ g → 2 ^ b ≤ cknPellA g →
          ∃ (C S e : Nat) (f : (kSAT k).Inst → pwHamCycleProblem.Inst),
            (∀ x, (kSAT k).Yes x ↔ pwHamCycleProblem.Yes (f x)) ∧
            (∀ x, b * pwHamCycleProblem.param (f x) ≤ g * x.1 + C) ∧
            (∀ x, pwHamCycleProblem.size (f x) + 1 ≤ S * ((kSAT k).size x + 1) ^ e) ∧
            (∃ U Ku cu, (∀ x, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
              M.Computes (fun x => [f x]) U)) →
        ∀ {num den : Nat}, LtTwoPlusSqrtTwo num den → ¬ InBaseTime M pwHamCycleProblem num den) ∧
      (LtTwoPlusSqrtTwo 34142 10000 ∧ GtTwoPlusSqrtTwo 34143 10000 ∧
        GtTwoPlusSqrtTwo 7 2 ∧ GtTwoPlusSqrtTwo 4 1 ∧ 34143 * 2 < 7 * 10000 ∧ 7 * 1 < 4 * 2)) ∧
    -- (4) `IPZ` `ETH` lower bounds for Independent Set, Vertex Cover, and Clique:
    ((∀ (M : TimeModel), threeSATtoIndSet.Efficient M → ETH M → ¬ SubExp M indSetProblem) ∧
      (∀ (M : TimeModel), threeSATtoIndSet.Efficient M → indSetToVertexCover.Efficient M →
        indSetToClique.Efficient M → ETH M →
        ¬ SubExp M vertexCoverProblem ∧ ¬ SubExp M cliqueProblem)) ∧
    -- (5) Choice-free finite synchronization, packing, IS, `3`-Col, DomSet, & HamCycle witnesses:
    (((IsIndSet (syncPathGraph 3) ({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩} : Finset (Fin 6)) ∧
        ¬ IsIndSet (syncPathGraph 3)
            ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩} : Finset (Fin 6))) ∧
        (∀ S : Finset (Fin 6), IsIndSet (syncPathGraph 3) S → S.card ≤ 3)) ∧
      (2 ^ 3 ≤ 3 ^ 2 ∧ 2 ^ 11 ≤ 3 ^ 7 ∧ 2 ^ 2 ≤ 4 ^ 1 ∧ 2 ^ 9 ≤ 5 ^ 4 ∧
        cknPellA 3 = 20 ∧ 2 ^ 4 ≤ cknPellA 3 ∧ cknPellA 4 = 68 ∧ 2 ^ 6 ≤ cknPellA 4) ∧
      (IsDomSet (syncPathGraph 3) ({⟨1, by decide⟩, ⟨4, by decide⟩} : Finset (Fin 6)) ∧
        IsDomSet (syncPathGraph 3) ({⟨0, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩} : Finset (Fin 6)) ∧
        ¬ IsDomSet (syncPathGraph 3) ({⟨0, by decide⟩, ⟨4, by decide⟩} : Finset (Fin 6)) ∧
        ¬ IsDomSet (syncPathGraph 3) ({⟨1, by decide⟩, ⟨5, by decide⟩} : Finset (Fin 6))) ∧
      (HasHamCycle cycle4Graph ∧ ¬ HasHamCycle starK13Graph)) :=
  ⟨⟨kSAT_param_eq_varCount, treeWidth_le_pathWidth,
      fun _ _ h => hasTreeWidth_of_hasPathWidth h,
      fun _ _ h => hasBranchWidth_of_hasPathWidth h,
      fun _ _ h => bw_le_tw_plus_one h,
      fun _ _ _ hr hbw => tw_le_three_halves_bw hr hbw⟩,
   ⟨fun {_} hseth himpl {_ _} hden hlt => not_inBaseTime_pwIndSet_of_seth hseth himpl hden hlt,
    fun {_ _} hq hseth himpl {_ _} hden hlt => not_inBaseTime_pwKCol_of_seth hq hseth himpl hden hlt,
    fun {_} hseth himpl {_ _} hden hlt => not_inBaseTime_pw3Col_of_seth hseth himpl hden hlt,
    fun {_} hseth himpl {_ _} hden hlt => not_inBaseTime_pwDomSet_of_seth hseth himpl hden hlt⟩,
   ⟨fun {_} hseth hpack {_ _} hlt => not_inBaseTime_pwHamCycle_of_ckn_packing hseth hpack hlt,
    ckn18_undirected_hamCycle_sharpness_guard⟩,
   ⟨not_subExp_indSet_of_eth, not_subExp_vc_clique_of_eth⟩,
   ⟨witness_syncPath_P6_valid, witness_block_packing_inequalities,
    witness_domSync_P6_monotonicity, witness_hamCycle_C4_vs_K13⟩⟩

/-! ## Section 2: `CDM '17` Homomorphism-Basis & `#W[1]` Motif Dichotomy Bridge -/

/-- **Bridge 2 (`cdm17_motif_basis_and_sharpW1_dichotomy_bridge`):**
Unites the partition-lattice Möbius inversion theorem, the `5 × 5` Lovász nonsingularity witness
(`det(L) = 384 ≠ 0`), complexity monotonicity via counting Turing reductions, the Dalmau–Jonsson
`#Hom(ℋ)` treewidth dichotomy, the Curticapean–Marx unbounded-matching quotient treewidth jump,
the exact universal `P_4` and `3K_2` Möbius expansions with finite host-graph witnesses, the
canonical `m × m` grid treewidth/branchwidth anchors (`CanonicalGraphWidthFamilies`), and the
parameterized proof-system simulation chain (`ParameterizedProofSystemsCore`). -/
theorem cdm17_motif_basis_and_sharpW1_dichotomy_bridge :
    -- (1) Möbius inversion, `5 × 5` Lovász witness (`det = 384 ≠ 0`), & complexity monotonicity:
    ((∀ {a b : Nat} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b),
        (injCount H G : Int) =
          letI := fintypeSetPartition a
          ∑ θ : SetPartition a, mobiusPart θ * (quotHomCount H θ G : Int)) ∧
      (lovasz5Matrix.det = 384 ∧ lovasz5Matrix.det ≠ 0) ∧
      (∀ {m : Nat} (H : Fin m → GraphObj),
        (∀ i j : Fin m, i ≠ j → ¬ GraphIso (H i).2 (H j).2) →
        ∀ (α : Fin m → Rat) (f : CountProblem GraphObj),
          (∀ G : GraphObj, (f G : Rat) = ∑ j : Fin m, α j * (homCount (H j).2 G.2 : Rat)) →
          ∀ (i₀ : Fin m), α i₀ ≠ 0 →
            Nonempty (CountTuringRed graphObjSize graphObjSize
              (fun G => homCount (H i₀).2 G.2) f))) ∧
    -- (2) Dalmau–Jonsson '04 `#Hom(ℋ)` treewidth dichotomy & canonical grid width anchors:
    (((∀ {a : Nat} (H : SimpleGraphSpec a) (w : Nat),
          HasTreeWidth (simpleGraphToHypergraph H) w →
          ∃ td : TreeDecomp (simpleGraphToHypergraph H), td.width ≤ w ∧
            ∀ {b : Nat} (G : SimpleGraphSpec b),
              homCountDP H td G = homCount H G ∧
              dpTableEntries td.root b ≤ td.root.treeSize * (b + 1) ^ (w + 1)) ∧
        (∀ m : Nat, 2 ≤ m → treeWidth (simpleGraphToHypergraph (grid2Simple m)) = m) ∧
        (∀ {a : Nat} (H : SimpleGraphSpec a) (k : Nat), 2 ≤ k →
          Nonempty (GraphMinor (grid2Simple k) H) →
          Nonempty (CountTuringRed graphObjSize graphObjSize
            (fun G => subCount (completeGraph k) G.2) (fun G => homCount H G.2)))) ∧
      (∀ m : Nat, 2 ≤ m → treeWidth (tseitinToHypergraph (grid2Graph m)) = m) ∧
      (∀ m : Nat, 2 ≤ m →
        2 * (m + 1) ≤ 3 * branchWidth (tseitinToHypergraph (grid2Graph m)) ∧
        branchWidth (tseitinToHypergraph (grid2Graph m)) ≤ m + 1)) ∧
    -- (3) Vertex-cover quotient bound, partition non-cancellation, & `CM '14` matching `#W[1]`:
    ((∀ {a : Nat} (H : SimpleGraphSpec a) (C : Finset (Fin a)),
        IsVertexCoverGraph H C → ∀ τ : Nat, C.card ≤ τ → ∀ θ : SetPartition a,
          HasTreeWidth (simpleGraphToHypergraph (quotientGraph H θ)) τ) ∧
      (∀ (k : Nat) (θ : SetPartition (k + 1)),
        HasTreeWidth (simpleGraphToHypergraph (quotientGraph (starGraph k) θ)) 1) ∧
      (∀ m : Nat, HasTreeWidth (simpleGraphToHypergraph (matchingGraph m)) 1) ∧
      (∀ {a nF : Nat} (H : SimpleGraphSpec a) (F : SimpleGraphSpec nF),
        (∃ θ : SetPartition a, IsIndepPart H θ ∧ GraphIso (quotientGraph H θ) F) →
        Nonempty (CountTuringRed graphObjSize graphObjSize
          (fun G => homCount F G.2) (fun G => subCount H G.2))) ∧
      (∀ r : Nat, 2 ≤ r →
        Nonempty (CountTuringRed graphObjSize graphObjSize
          (fun G => subCount (completeGraph r) G.2)
          (fun G => subCount (matchingGraph (r * (r - 1) + (r - 1) * r)) G.2)))) ∧
    -- (4) Universal exact `P_4` & `3K_2` Möbius expansions & choice-free host-graph witnesses:
    ((∀ {b : Nat} (G : SimpleGraphSpec b),
        2 * (subCount graphP4 G : Int) =
          (homCount graphP4 G : Int) - (homCount graphK3 G : Int) -
            2 * (homCount graphP3 G : Int) + (homCount graphK2 G : Int)) ∧
      (∀ {b : Nat} (G : SimpleGraphSpec b),
        48 * (subCount graph3K2 G : Int) =
          (homCount graph3K2 G : Int) - 12 * (homCount graphP3PlusK2 G : Int) +
            6 * (homCount graph2K2 G : Int) + 24 * (homCount graphP4 G : Int) +
            16 * (homCount graphK13 G : Int) - 8 * (homCount graphK3 G : Int) -
            48 * (homCount graphP3 G : Int) + 16 * (homCount graphK2 G : Int)) ∧
      (subCount graph3K2 prismGraph = 4 ∧ subCount graph3K2 (cycleGraph 6) = 2 ∧
        subCount graph3K2 k33Graph = 6 ∧ subCount graphP4 graphK3 = 0 ∧
        subCount graphP4 graphC4 = 4 ∧ subCount graphP4 (completeGraph 4) = 12 ∧
        subCount graphP4 prismGraph = 30)) ∧
    -- (5) Parameterized proof-system `FPT` simulation chain (`ParameterizedProofSystemsCore`):
    (FPTPSimulates fptDAGResSystem fptTreeResSystem ∧
      FPTPSimulates fptCPSystem fptDAGResSystem ∧
      FPTPSimulates fptCPSystem fptTreeResSystem ∧
      (∀ ℐ : ParamCNFFamily, InFPTTreeRes ℐ → InFPTDAGRes ℐ) ∧
      (∀ ℐ : ParamCNFFamily, InFPTDAGRes ℐ → InFPTCP ℐ)) :=
  ⟨⟨fun H G => injCount_eq_sum_mobius_quotHom H G,
    ⟨lovasz5Matrix_det_eq_384, lovasz5Matrix_det_ne_zero⟩,
    fun H hnoniso α f hf i₀ hα =>
      ⟨cdm17_complexity_monotonicity_countTuringRed H hnoniso α f hf i₀ hα⟩⟩,
   ⟨dj04_hom_treewidth_dichotomy, grid2Graph_tw_exact, grid2Graph_bw_bounds⟩,
   ⟨fun H C hvc τ hC θ => quotient_hasTreeWidth_of_vertexCover H C hvc τ hC θ,
    starGraph_quotient_tw_le_one, matchingGraph_tw_le_one,
    fun H F hex => ⟨sub_to_quotient_hom_countTuringRed H F hex⟩,
    fun r hr => ⟨cm14_matching_sub_clique_countTuringRed r hr⟩⟩,
   ⟨fun G => sub_P4_mobius_exact G, fun G => sub_3K2_mobius_exact G,
    witness_sub_3K2_and_P4_host_graphs⟩,
   fpt_simulation_chain⟩

/-! ## Section 3: Natural-Proofs Barrier & Fine-Grained Sharpness Guards Bridge -/

/-- **Bridge 3 (`natural_proofs_and_sharpness_guards_bridge`):**
Unites the Razborov–Rudich natural-proofs barrier and anti-large usefulness escape witness
(`NaturalProofsBarrier`) with the three fine-grained sharpness and clocking guards established in
this formalization: (a) the `CKN '18` `2 + √2 < 7/2 < 4` upper-bound guard ruling out naive
`4^{tw}` tightness for Undirected Hamiltonian Cycle, (b) the Nešetřil–Poljak fast-matrix-
multiplication `O(n^{ωk/3})` clique-counting sharpness guard (`ω < 3`), and (c) the
parameter-padding clocking guard proving that replacing variable count `n` by padded formula size
collapses exponential bounds. -/
theorem natural_proofs_and_sharpness_guards_bridge :
    -- (1) Razborov–Rudich natural-proofs barrier & anti-large usefulness witness:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        UsefulAgainstBitSize (isFirstHardProp S) S ∧
          (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
          (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
            ¬ LargeDensity (isFirstHardProp S) invDenom))) ∧
    -- (2) `CKN '18` `2 + √2 < 7/2 < 4` Undirected Hamiltonian Cycle sharpness guard:
    (LtTwoPlusSqrtTwo 34142 10000 ∧ GtTwoPlusSqrtTwo 34143 10000 ∧
      GtTwoPlusSqrtTwo 7 2 ∧ GtTwoPlusSqrtTwo 4 1 ∧ 34143 * 2 < 7 * 10000 ∧ 7 * 1 < 4 * 2) ∧
    -- (3) Nešetřil–Poljak fast-matrix-multiplication `O(n^{ωk/3})` clique sharpness guard:
    ((∀ (r : Nat), 1 ≤ r → ∀ {b : Nat} (G : SimpleGraphSpec b),
        homCount (completeGraph (3 * r)) G = Matrix.trace (adjMat (cliqueTupleGraph r G) ^ 3)) ∧
      (∀ (r ωNum ωDen : Nat), 1 ≤ r → 1 ≤ ωDen → ωNum < 3 * ωDen →
        ωNum * r < (3 * r) * ωDen ∧ (3 * r) * ωDen < (3 * r + 1) * ωDen) ∧
      (281 < 3 * 100 ∧ 2372 < 3 * 1000)) ∧
    -- (4) Parameter-padding clocking guard & finite choice-free witnesses:
    ((∀ (A : ParamProblem) (T : A.Inst → Nat),
        (∃ K c : Nat, ∀ x, T x ≤ K * 2 ^ A.param x * (A.size x + 1) ^ c) →
        let A_pad : ParamProblem :=
          { Inst := A.Inst, param := fun x => A.param x * A.param x, size := A.size, Yes := A.Yes };
        ∀ b : Nat, 1 ≤ b → ExpBound A_pad 1 b T) ∧
      (let satSteps : List (LitStep 1) :=
          [⟨0, 0, 0, 2, ⟨⟨0, by decide⟩, true⟩⟩, ⟨0, 0, 1, 2, ⟨⟨0, by decide⟩, false⟩⟩];
        let unsatSteps : List (LitStep 1) :=
          [⟨0, 0, 0, 1, ⟨⟨0, by decide⟩, false⟩⟩, ⟨0, 1, 0, 1, ⟨⟨0, by decide⟩, true⟩⟩];
        (∃ S : Finset (Fin (5 * satSteps.length)),
          S.card = lmsScheduleTarget satSteps ∧ IsIndSet (lmsScheduleGraph satSteps) S) ∧
        (∀ S : Finset (Fin (5 * unsatSteps.length)),
          IsIndSet (lmsScheduleGraph unsatSteps) S → S.card < lmsScheduleTarget unsatSteps)) ∧
      (let steps : List (ColorStep 1 3) := [⟨⟨0, by decide⟩, ⟨1, by decide⟩, true, true⟩];
        (∃ χ : Fin (3 + 1 + 6 * steps.length) → Fin 3,
          IsProperKColoring (forbidColorGraph 3 steps) 3 χ ∧
          χ ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ χ ⟨1, by decide⟩ = ⟨1, by decide⟩ ∧
          χ ⟨2, by decide⟩ = ⟨2, by decide⟩ ∧ χ ⟨3, by decide⟩ = ⟨0, by decide⟩) ∧
        (∀ χ : Fin (3 + 1 + 6 * steps.length) → Fin 3,
          IsProperKColoring (forbidColorGraph 3 steps) 3 χ →
          χ ⟨0, by decide⟩ = ⟨0, by decide⟩ → χ ⟨1, by decide⟩ = ⟨1, by decide⟩ →
          χ ⟨2, by decide⟩ = ⟨2, by decide⟩ → χ ⟨3, by decide⟩ ≠ ⟨1, by decide⟩)) ∧
      (homCountExec graphK2 prismGraph = 18 ∧ homCountExec graphP3 prismGraph = 54 ∧
        homCountExec graphK3 prismGraph = 12 ∧ homCountExec graphP4 prismGraph = 162 ∧
        homCountExec graphK13 prismGraph = 162 ∧ homCountExec graphK2 (cycleGraph 6) = 12 ∧
        homCountExec graphP3 (cycleGraph 6) = 24 ∧ homCountExec graphK3 (cycleGraph 6) = 0 ∧
        homCountExec graphP4 (cycleGraph 6) = 48 ∧ homCountExec graphK13 (cycleGraph 6) = 48 ∧
        homCountExec graphK2 k33Graph = 18 ∧ homCountExec graphP3 k33Graph = 54 ∧
        homCountExec graphK3 k33Graph = 0 ∧ homCountExec graphP4 k33Graph = 162 ∧
        homCountExec graphK13 k33Graph = 162 ∧ homCountExec graphK2 graphK3 = 6 ∧
        homCountExec graphP3 graphK3 = 12 ∧ homCountExec graphK3 graphK3 = 6 ∧
        homCountExec graphP4 graphK3 = 24 ∧ homCountExec graphK2 graphC4 = 8 ∧
        homCountExec graphP3 graphC4 = 16 ∧ homCountExec graphK3 graphC4 = 0 ∧
        homCountExec graphP4 graphC4 = 32 ∧ homCountExec graphK2 (completeGraph 4) = 12 ∧
        homCountExec graphP3 (completeGraph 4) = 36 ∧
        homCountExec graphK3 (completeGraph 4) = 24 ∧
        homCountExec graphP4 (completeGraph 4) = 108)) :=
  ⟨⟨fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
    firstHardTable_useful_yet_anti_large⟩,
   ckn18_undirected_hamCycle_sharpness_guard,
   fmm_clique_sharpness_guard,
   ⟨padded_param_collapses_exp, witness_lmsIS_small_sat_and_unsat,
    witness_forbid3Col_single_coord, witness_motif_homCountExec_values⟩⟩

/-! ## Section 4: Unconditional Synthesis Core (Zero Arithmetic Consistency Hypotheses) -/

/-- **Unconditional Synthesis Core (`fine_grained_treewidth_and_motif_unconditional_core`):**
Packages Bridges 1–3 together with the seven-way `¬InP satWord` equivalence from
`GrandBarrierSynthesis` without any arithmetic consistency hypothesis. -/
theorem fine_grained_treewidth_and_motif_unconditional_core :
    -- (1) Variable-count `SETH` clocking, width chain, & `LMS '11/'18` + `CKN '18` bounds:
    ((∀ (k : Nat) (x : (kSAT k).Inst), (kSAT k).param x = x.1) ∧
      (∀ (H : FiniteHypergraph), treeWidth H ≤ pathWidth H) ∧
      (∀ (H : FiniteHypergraph) (k : Nat), HasPathWidth H k → HasBranchWidth H (k + 1)) ∧
      (∀ {M : TimeModel}, SETH M →
        (∀ k : Nat, ∃ U Ku cu,
          (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [lmsISReduce x]) U) →
        ∀ {num den : Nat}, 1 ≤ den → num < 2 * den → ¬ InBaseTime M pwIndSetProblem num den) ∧
      (∀ {M : TimeModel}, SETH M →
        (∀ (k b g : Nat) (hb : 1 ≤ b), ∃ U Ku cu,
          (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [lmsColorReduce 3 b g (by decide) hb x]) U) →
        ∀ {num den : Nat}, 1 ≤ den → num < 3 * den → ¬ InBaseTime M (pwKColProblem 3) num den) ∧
      (∀ {M : TimeModel}, SETH M →
        (∀ (k b g : Nat) (hb : 1 ≤ b), ∃ U Ku cu,
          (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
          M.Computes (fun x => [lmsDomReduce b g hb x]) U) →
        ∀ {num den : Nat}, 1 ≤ den → num < 3 * den → ¬ InBaseTime M pwDomSetProblem num den) ∧
      (LtTwoPlusSqrtTwo 34142 10000 ∧ GtTwoPlusSqrtTwo 34143 10000 ∧
        GtTwoPlusSqrtTwo 7 2 ∧ GtTwoPlusSqrtTwo 4 1 ∧ 34143 * 2 < 7 * 10000 ∧ 7 * 1 < 4 * 2)) ∧
    -- (2) `CDM '17` homomorphism basis, `DJ '04` dichotomy, `CM '14` matching `#W[1]`, & motifs:
    ((lovasz5Matrix.det = 384 ∧ lovasz5Matrix.det ≠ 0) ∧
      (∀ m : Nat, 2 ≤ m → treeWidth (simpleGraphToHypergraph (grid2Simple m)) = m) ∧
      (∀ m : Nat, 2 ≤ m → treeWidth (tseitinToHypergraph (grid2Graph m)) = m) ∧
      (∀ r : Nat, 2 ≤ r →
        Nonempty (CountTuringRed graphObjSize graphObjSize
          (fun G => subCount (completeGraph r) G.2)
          (fun G => subCount (matchingGraph (r * (r - 1) + (r - 1) * r)) G.2))) ∧
      (subCount graph3K2 prismGraph = 4 ∧ subCount graph3K2 (cycleGraph 6) = 2 ∧
        subCount graph3K2 k33Graph = 6 ∧ subCount graphP4 graphK3 = 0 ∧
        subCount graphP4 graphC4 = 4 ∧ subCount graphP4 (completeGraph 4) = 12 ∧
        subCount graphP4 prismGraph = 30)) ∧
    -- (3) Natural-proofs barrier, FMM sharpness guard, & seven-way `¬InP satWord` equivalence:
    ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ (r : Nat), 1 ≤ r → ∀ {b : Nat} (G : SimpleGraphSpec b),
        homCount (completeGraph (3 * r)) G = Matrix.trace (adjMat (cliqueTupleGraph r G) ^ 3)) ∧
      (281 < 3 * 100 ∧ 2372 < 3 * 1000) ∧
      ((¬ SATCertificate.InP SATCertificate.satWord) ↔
        (¬ SATCertificate.satExists.Evalb (M := Nat) ![]))) := by
  have h1 := seth_pathwidth_treewidth_branchwidth_bridge
  have h2 := cdm17_motif_basis_and_sharpW1_dichotomy_bridge
  have h3 := natural_proofs_and_sharpness_guards_bridge
  have h7 := GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  exact ⟨⟨h1.1.1, h1.1.2.1, h1.1.2.2.2.1, h1.2.1.1, h1.2.1.2.2.1, h1.2.1.2.2.2, h1.2.2.1.2⟩,
    ⟨h2.1.2.1, h2.2.1.1.2.1, h2.2.1.2.1, h2.2.2.1.2.2.2.2, h2.2.2.2.1.2.2⟩,
    ⟨h3.1.1, h3.2.2.1.1, h3.2.2.1.2.2, h7.1⟩⟩

/-! ## Section 5: Isolated Peano Grand-Barrier Capstone -/

section PeanoGrandBarrierCapstone

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated Peano Grand-Barrier Capstone
(`fine_grained_treewidth_and_motif_grand_barrier_capstone`):**
Isolated in the final section so that the entire fine-grained treewidth, `SETH`, `CKN '18`,
`CDM '17`, `DJ '04`, and `CM '14` core remains free of `Entailment.Consistent Peano`. Combines
`fine_grained_treewidth_and_motif_unconditional_core` with the four-barrier synthesis from
`GrandBarrierSynthesis` under `[Entailment.Consistent Peano]`. -/
theorem fine_grained_treewidth_and_motif_grand_barrier_capstone [Entailment.Consistent Peano] :
    -- (1) Full unconditional fine-grained treewidth, `SETH`, and `#W[1]` motif synthesis core:
    (((∀ (k : Nat) (x : (kSAT k).Inst), (kSAT k).param x = x.1) ∧
        (∀ (H : FiniteHypergraph), treeWidth H ≤ pathWidth H) ∧
        (∀ (H : FiniteHypergraph) (k : Nat), HasPathWidth H k → HasBranchWidth H (k + 1)) ∧
        (∀ {M : TimeModel}, SETH M →
          (∀ k : Nat, ∃ U Ku cu,
            (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
            M.Computes (fun x => [lmsISReduce x]) U) →
          ∀ {num den : Nat}, 1 ≤ den → num < 2 * den → ¬ InBaseTime M pwIndSetProblem num den) ∧
        (∀ {M : TimeModel}, SETH M →
          (∀ (k b g : Nat) (hb : 1 ≤ b), ∃ U Ku cu,
            (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
            M.Computes (fun x => [lmsColorReduce 3 b g (by decide) hb x]) U) →
          ∀ {num den : Nat}, 1 ≤ den → num < 3 * den → ¬ InBaseTime M (pwKColProblem 3) num den) ∧
        (∀ {M : TimeModel}, SETH M →
          (∀ (k b g : Nat) (hb : 1 ≤ b), ∃ U Ku cu,
            (∀ x : (kSAT k).Inst, U x ≤ Ku * ((kSAT k).size x + 1) ^ cu) ∧
            M.Computes (fun x => [lmsDomReduce b g hb x]) U) →
          ∀ {num den : Nat}, 1 ≤ den → num < 3 * den → ¬ InBaseTime M pwDomSetProblem num den) ∧
        (LtTwoPlusSqrtTwo 34142 10000 ∧ GtTwoPlusSqrtTwo 34143 10000 ∧
          GtTwoPlusSqrtTwo 7 2 ∧ GtTwoPlusSqrtTwo 4 1 ∧
          34143 * 2 < 7 * 10000 ∧ 7 * 1 < 4 * 2)) ∧
      ((lovasz5Matrix.det = 384 ∧ lovasz5Matrix.det ≠ 0) ∧
        (∀ m : Nat, 2 ≤ m → treeWidth (simpleGraphToHypergraph (grid2Simple m)) = m) ∧
        (∀ m : Nat, 2 ≤ m → treeWidth (tseitinToHypergraph (grid2Graph m)) = m) ∧
        (∀ r : Nat, 2 ≤ r →
          Nonempty (CountTuringRed graphObjSize graphObjSize
            (fun G => subCount (completeGraph r) G.2)
            (fun G => subCount (matchingGraph (r * (r - 1) + (r - 1) * r)) G.2))) ∧
        (subCount graph3K2 prismGraph = 4 ∧ subCount graph3K2 (cycleGraph 6) = 2 ∧
          subCount graph3K2 k33Graph = 6 ∧ subCount graphP4 graphK3 = 0 ∧
          subCount graphP4 graphC4 = 4 ∧ subCount graphP4 (completeGraph 4) = 12 ∧
          subCount graphP4 prismGraph = 30)) ∧
      ((∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
          ∀ P : TruthTableProperty,
            ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
        (∀ (r : Nat), 1 ≤ r → ∀ {b : Nat} (G : SimpleGraphSpec b),
          homCount (completeGraph (3 * r)) G = Matrix.trace (adjMat (cliqueTupleGraph r G) ^ 3)) ∧
        (281 < 3 * 100 ∧ 2372 < 3 * 1000) ∧
        ((¬ SATCertificate.InP SATCertificate.satWord) ↔
          (¬ SATCertificate.satExists.Evalb (M := Nat) ![])))) ∧
    -- (2) Relativization unprovability & four-barrier synthesis (`GrandBarrierSynthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
        ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hcore := fine_grained_treewidth_and_motif_unconditional_core
  have hbar := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hcore, ⟨⟨hbar.1.1.1, hbar.1.1.2.2.2.2.2.2⟩, hbar.2.1.1, hbar.2.2.1.2.2, hbar.2.2.2.1⟩⟩

end PeanoGrandBarrierCapstone

end PNP.FineGrainedTreewidthAndMotifAtlas
