/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07PebbleBlockCore
import PNP.EngelfrietH07StratificationCore
import PNP.EngelfrietH07NestedPebbleDTCAtlas
import PNP.EngelfrietH07SearchableGraphCore
import PNP.EngelfrietH07SearchableFamiliesCore
import PNP.EngelfrietH07GraphLemma71Core
import PNP.EngelfrietH07GraphBlockCore
import PNP.EngelfrietH07GuideOrderCore
import PNP.EngelfrietH07GraphGuideToolkitCore
import PNP.EngelfrietH07GraphLogicToPebbleCore
import PNP.EngelfrietH07GraphCharacterizationTheorem

/-!
# Searchable Graphs and Complete Capstone Atlas (Engelfriet-Hoogeboom 2007, Sections 2-5 and 7)

This capstone module provides the unified, standalone, zero-Mathlib, zero-black-box atlas for
Section 7 (searchable and `k`-searchable graphs) and combines it with the Sections 2-5 ranked-tree
and monadic-string atlas into a complete formalization certificate for:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Contents

1. **Concrete Searchable Family Characterizations (Section 7, pp. 19-22):**
   - Direct specializations of Theorem 7.3, always-halting normal form, positive normal form,
     and jump backward compatibility to rooted tree graphs (`rootedTreeGraph_characterization`),
     ranked-tree graphs (`rankedTreeGraph_characterization`), Example 7.2 bracelet graphs
     (`example7_2_bracelets_characterization`), and 2D toruses / cyclic grids
     (`torus2D_characterization`).
   - General inclusion chain and searchability monotonicity (`searchable_and_kSearchable_inclusions`).
2. **Structured Summaries of Lemma 7.1, Theorem 7.3, and Theorem 7.4:**
   - `lemma7_1_summary`: all universal-start, existential-start, and start-independent
     automaton-to-logic inclusions (with and without head-jump instructions).
   - `theorem7_3_summary`: `DPW_k A = FO+DTC^k`, `NPW_k A = FO+posTC^k`, always-halting normal
     form, Boolean closure, zero-black-box positive normal form `FO+posDTC^k = FO+DTC^k`,
     Footnote 7 start-node independence elimination, and backward compatibility of head-jumps on
     searchable graph families (`k >= 1`).
   - `theorem7_4_summary`: `DPW_k A = FO+DTC^k` and corrected `NPW_k A = FO+posTC^k` (rectifying
     the p. 23 typographical misprint `FO+posDTC^k`) on `k`-searchable graph families with
     head-jump instructions (`k >= 1`), together with always-halting normal form, Boolean closure,
     Footnote 7 equivalence, and the elementary `L_0` searchability converses.
3. **Zero-Assumption Master Certificates:**
   - `EngelfrietH07SearchableGraphsAtlas` / `engelfriet07_searchable_graphs_atlas`: bundles all
     Section 7 results, concrete searchable families and witnesses (5-node charm bracelet, 3x3
     torus), and both concrete negative controls (NC1 blind `0`-pebble cycle failure and NC2
     start-node dependence witness).
   - `EngelfrietH07CompleteAtlas` / `engelfriet07_complete_atlas`: combines `EngelfrietH07Atlas`
     (Sections 2-5 trees and strings) and `EngelfrietH07SearchableGraphsAtlas` (Section 7
     searchable and `k`-searchable graphs) into a single zero-assumption formal certificate, plus
     the dual ranked-tree bridge `engelfriet07_rankedTree_dual_capture`.
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07PebbleBlockCore
open PNP.EngelfrietH07StratificationCore
open PNP.EngelfrietH07NestedPebbleDTCAtlas
open PNP.EngelfrietH07SearchableGraphCore
open PNP.EngelfrietH07SearchableFamiliesCore
open PNP.EngelfrietH07GraphLemma71Core
open PNP.EngelfrietH07GuideOrderCore
open PNP.EngelfrietH07GraphGuideToolkitCore
open PNP.EngelfrietH07GraphLogicToPebbleCore
open PNP.EngelfrietH07GraphCharacterizationTheorem

namespace PNP.EngelfrietH07SearchableGraphsAtlas

/-! ## Section 1: Concrete Searchable Family Characterizations (Section 7, pp. 19-22) -/

/-- Full Section 7 characterization specialized to rooted tree graphs over `Fin S` (`k >= 1`):
searchability, node-label insensitivity, `DPW_k A = FO+DTC^k`, `NPW_k A = FO+posTC^k`,
`jump` backward compatibility, and `FO+posDTC^k = FO+DTC^k`. -/
theorem rootedTreeGraph_characterization (S : Nat) {k : Nat} (hk : 1 <= k) :
    Searchable (@IsRootedTreeGraph S) /\
    NodeLabelInsensitive (@IsRootedTreeGraph S) /\
    (forall L : LabeledGraph S -> Prop,
      InGDPWkAOn (@IsRootedTreeGraph S) k L <-> InGFODTCOn (@IsRootedTreeGraph S) k L) /\
    (forall L : LabeledGraph S -> Prop,
      InGNPWkAOn (@IsRootedTreeGraph S) k L <-> InGFOposTCOn (@IsRootedTreeGraph S) k L) /\
    (forall L : LabeledGraph S -> Prop,
      InGDPWkAJumpOn (@IsRootedTreeGraph S) k L <-> InGDPWkAOn (@IsRootedTreeGraph S) k L) /\
    (forall L : LabeledGraph S -> Prop,
      InGFOposDTCOn (@IsRootedTreeGraph S) k L <-> InGFODTCOn (@IsRootedTreeGraph S) k L) := by
  have hS := rootedTreeGraph_searchable S
  exact And.intro hS
    (And.intro (rootedTreeGraph_nodeLabelInsensitive S)
      (And.intro (theorem7_3_dpwkA_eq_foDTC hS hk)
        (And.intro (theorem7_3_npwkA_eq_foPosTC hS hk)
          (And.intro (fun L => (theorem7_3_jump_backward_compat hS hk L).1)
            (theorem7_3_foPosDTC_eq_foDTC hS hk)))))

/-- Full Section 7 characterization specialized to ranked-tree graphs over any ranked alphabet `A`
(`k >= 1`): searchability, `DPW_k A = FO+DTC^k`, `NPW_k A = FO+posTC^k`, and `jump` backward
compatibility. -/
theorem rankedTreeGraph_characterization (A : RankedAlphabet) {k : Nat} (hk : 1 <= k) :
    Searchable (IsRankedTreeGraph A) /\
    (forall L : LabeledGraph (treeGraphSyms A) -> Prop,
      InGDPWkAOn (IsRankedTreeGraph A) k L <-> InGFODTCOn (IsRankedTreeGraph A) k L) /\
    (forall L : LabeledGraph (treeGraphSyms A) -> Prop,
      InGNPWkAOn (IsRankedTreeGraph A) k L <-> InGFOposTCOn (IsRankedTreeGraph A) k L) /\
    (forall L : LabeledGraph (treeGraphSyms A) -> Prop,
      InGDPWkAJumpOn (IsRankedTreeGraph A) k L <-> InGDPWkAOn (IsRankedTreeGraph A) k L) := by
  have hS := rankedTreeGraph_searchable A
  exact And.intro hS
    (And.intro (theorem7_3_dpwkA_eq_foDTC hS hk)
      (And.intro (theorem7_3_npwkA_eq_foPosTC hS hk)
        (fun L => (theorem7_3_jump_backward_compat hS hk L).1)))

/-- Full Section 7 characterization specialized to Example 7.2 bracelet graphs over `Fin S`
(`k >= 1`): `1`-pebble searchability, node-label insensitivity, `DPW_k A = FO+DTC^k`,
`NPW_k A = FO+posTC^k`, `jump` backward compatibility, and `FO+posDTC^k = FO+DTC^k`. -/
theorem example7_2_bracelets_characterization (S : Nat) {k : Nat} (hk : 1 <= k) :
    Searchable (@IsBraceletGraph S) /\
    NodeLabelInsensitive (@IsBraceletGraph S) /\
    (forall L : LabeledGraph S -> Prop,
      InGDPWkAOn (@IsBraceletGraph S) k L <-> InGFODTCOn (@IsBraceletGraph S) k L) /\
    (forall L : LabeledGraph S -> Prop,
      InGNPWkAOn (@IsBraceletGraph S) k L <-> InGFOposTCOn (@IsBraceletGraph S) k L) /\
    (forall L : LabeledGraph S -> Prop,
      InGDPWkAJumpOn (@IsBraceletGraph S) k L <-> InGDPWkAOn (@IsBraceletGraph S) k L) /\
    (forall L : LabeledGraph S -> Prop,
      InGFOposDTCOn (@IsBraceletGraph S) k L <-> InGFODTCOn (@IsBraceletGraph S) k L) := by
  have hS := example7_2_bracelets_searchable S
  exact And.intro hS
    (And.intro (braceletGraph_nodeLabelInsensitive S)
      (And.intro (theorem7_3_dpwkA_eq_foDTC hS hk)
        (And.intro (theorem7_3_npwkA_eq_foPosTC hS hk)
          (And.intro (fun L => (theorem7_3_jump_backward_compat hS hk L).1)
            (theorem7_3_foPosDTC_eq_foDTC hS hk)))))

/-- Full Section 7 characterization specialized to 2D toruses / cyclic grids (`numSyms >= 2`,
`k >= 1`): `2`-pebble searchability, node-label insensitivity, `DPW_k A = FO+DTC^k`,
`NPW_k A = FO+posTC^k`, `jump` backward compatibility, `FO+posDTC^k = FO+DTC^k`, and concrete
`L_0` recognizability in `DPW_1 A`. -/
theorem torus2D_characterization (numSyms : Nat) (h2 : 2 <= numSyms) {k : Nat} (hk : 1 <= k) :
    Searchable (IsTorus2DGraph numSyms h2) /\
    NodeLabelInsensitive (IsTorus2DGraph numSyms h2) /\
    (forall L : LabeledGraph numSyms -> Prop,
      InGDPWkAOn (IsTorus2DGraph numSyms h2) k L <-> InGFODTCOn (IsTorus2DGraph numSyms h2) k L) /\
    (forall L : LabeledGraph numSyms -> Prop,
      InGNPWkAOn (IsTorus2DGraph numSyms h2) k L <-> InGFOposTCOn (IsTorus2DGraph numSyms h2) k L) /\
    (forall L : LabeledGraph numSyms -> Prop,
      InGDPWkAJumpOn (IsTorus2DGraph numSyms h2) k L <-> InGDPWkAOn (IsTorus2DGraph numSyms h2) k L) /\
    (forall L : LabeledGraph numSyms -> Prop,
      InGFOposDTCOn (IsTorus2DGraph numSyms h2) k L <-> InGFODTCOn (IsTorus2DGraph numSyms h2) k L) /\
    InGDPWkAOn (IsTorus2DGraph numSyms h2) 1 (gLangL0 (by omega)) := by
  have hS := torus2D_searchable numSyms h2
  have hins := torus2D_nodeLabelInsensitive numSyms h2
  have hL0 := (theorem7_4_converse_searchable hins h2).1.mp hS
  exact And.intro hS
    (And.intro hins
      (And.intro (theorem7_3_dpwkA_eq_foDTC hS hk)
        (And.intro (theorem7_3_npwkA_eq_foPosTC hS hk)
          (And.intro (fun L => (theorem7_3_jump_backward_compat hS hk L).1)
            (And.intro (theorem7_3_foPosDTC_eq_foDTC hS hk) hL0)))))

/-- Structural inclusion chain and searchability monotonicity across arbitrary graph families `F`
(`k >= 1`). -/
theorem searchable_and_kSearchable_inclusions {numSyms k : Nat} (hk : 1 <= k)
    (F : GraphFamily numSyms) (L : LabeledGraph numSyms -> Prop) :
    (InGDPWkAOn F k L -> InGDPWkAJumpOn F k L) /\
    (InGDPWkAJumpOn F k L -> InGFOposDTCOn F k L) /\
    (InGFOposDTCOn F k L -> InGFODTCOn F k L) /\
    (InGFODTCOn F k L -> InGFODTCRel F k L) /\
    (InGNPWkAOn F k L -> InGNPWkAJumpOn F k L) /\
    (InGNPWkAJumpOn F k L -> InGFOposTCOn F k L) /\
    (InGFOposTCOn F k L -> InGFOTCOn F k L) /\
    (Searchable F -> KSearchableJump F k) :=
  And.intro gDpwkAOn_subseteq_gDpwkAJumpOn
    (And.intro lemma7_1_dpwkAJump_subseteq_foPosDTC
      (And.intro gFoPosDTCOn_subseteq_gFoDTCOn
        (And.intro gFoDTCOn_subseteq_gFoDTCRel
          (And.intro gNpwkAOn_subseteq_gNpwkAJumpOn
            (And.intro lemma7_1_npwkAJump_subseteq_foPosTC
              (And.intro gFoPosTCOn_subseteq_gFoTCOn (searchable_implies_kSearchableJump hk)))))))

/-! ## Section 2: Public Summaries of Lemma 7.1, Theorem 7.3, and Theorem 7.4 -/

/-- Public summary of Lemma 7.1 (Section 7, pp. 19, 23): all automaton-to-logic inclusions for
deterministic and nondeterministic `k`-head nested-pebble graph-walking automata (with and without
head-jumps, under start-independent, universal-start, and existential-start acceptance). -/
theorem lemma7_1_summary {numSyms k : Nat} (F : GraphFamily numSyms)
    (L : LabeledGraph numSyms -> Prop) :
    (InGDPWkAJumpAllOn F k L -> InGFOposDTCOn F k L) /\
    (InGDPWkAJumpExistsOn F k L -> InGFOposDTCOn F k L) /\
    (InGDPWkAJumpOn F k L -> InGFOposDTCOn F k L) /\
    (InGDPWkAOn F k L -> InGFODTCOn F k L) /\
    (InGNPWkAJumpAllOn F k L -> InGFOposTCOn F k L) /\
    (InGNPWkAJumpExistsOn F k L -> InGFOposTCOn F k L) /\
    (InGNPWkAJumpOn F k L -> InGFOposTCOn F k L) /\
    (InGNPWkAOn F k L -> InGFOTCOn F k L) :=
  And.intro lemma7_1_dpwkAJump_all_subseteq_foPosDTC
    (And.intro lemma7_1_dpwkAJump_exists_subseteq_foPosDTC
      (And.intro lemma7_1_dpwkAJump_subseteq_foPosDTC
        (And.intro lemma7_1_dpwkA_subseteq_foDTC
          (And.intro lemma7_1_npwkAJump_all_subseteq_foPosTC
            (And.intro lemma7_1_npwkAJump_exists_subseteq_foPosTC
              (And.intro lemma7_1_npwkAJump_subseteq_foPosTC lemma7_1_npwkA_subseteq_foTC))))))

/-- Public summary of Theorem 7.3 (Section 7, pp. 21-23) on any searchable graph family `F`
(`k >= 1`): `DPW_k A = FO+DTC^k = FO+DTC^k_rel = FO+posDTC^k`, `NPW_k A = FO+posTC^k`,
always-halting deterministic normal form, Boolean closure, Footnote 7 start-node independence
elimination, and backward compatibility of head-jump instructions. -/
theorem theorem7_3_summary {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) :
    (forall L, InGDPWkAOn F k L <-> InGFODTCOn F k L) /\
    (forall L, InGDPWkAOn F k L <-> InGFODTCRel F k L) /\
    (forall L, InGNPWkAOn F k L <-> InGFOposTCOn F k L) /\
    (forall L, InGDPWkAOn F k L ->
      Exists fun M : GNPWA numSyms k =>
        M.IsDet /\ M.NoJumps /\ GAlwaysHaltsOn M F /\ StartIndependentOn M F /\
          forall g, F g -> (GAcceptsAll M g <-> L g)) /\
    (forall L, InGDPWkAOn F k L -> InGDPWkAOn F k (fun g => Not (L g))) /\
    (forall L1 L2, InGDPWkAOn F k L1 -> InGDPWkAOn F k L2 ->
      InGDPWkAOn F k (fun g => L1 g \/ L2 g)) /\
    (forall L1 L2, InGDPWkAOn F k L1 -> InGDPWkAOn F k L2 ->
      InGDPWkAOn F k (fun g => L1 g /\ L2 g)) /\
    (forall L, InGFOposDTCOn F k L <-> InGFODTCOn F k L) /\
    (forall L, (InGDPWkAJumpAllOn F k L <-> InGDPWkAOn F k L) /\
      (InGDPWkAJumpExistsOn F k L <-> InGDPWkAOn F k L)) /\
    (forall L, (InGNPWkAJumpAllOn F k L <-> InGNPWkAOn F k L) /\
      (InGNPWkAJumpExistsOn F k L <-> InGNPWkAOn F k L)) /\
    (forall L, (InGDPWkAJumpOn F k L <-> InGDPWkAOn F k L) /\
      (InGNPWkAJumpOn F k L <-> InGNPWkAOn F k L)) :=
  And.intro (theorem7_3_dpwkA_eq_foDTC hS hk)
    (And.intro (theorem7_3_dpwkA_eq_foDTCRel hS hk)
      (And.intro (theorem7_3_npwkA_eq_foPosTC hS hk)
        (And.intro (fun _ hL => theorem7_3_dpwkA_alwaysHalts hS hk hL)
          (And.intro (fun _ hL => theorem7_3_dpwkA_closed_compl hS hk hL)
            (And.intro (fun _ _ h1 h2 => theorem7_3_dpwkA_closed_union hS hk h1 h2)
              (And.intro (fun _ _ h1 h2 => theorem7_3_dpwkA_closed_inter hS hk h1 h2)
                (And.intro (theorem7_3_foPosDTC_eq_foDTC hS hk)
                  (And.intro (theorem7_3_footnote7_det hS hk)
                    (And.intro (theorem7_3_footnote7_ndet hS hk)
                      (theorem7_3_jump_backward_compat hS hk))))))))))

/-- Public summary of Theorem 7.4 (Section 7, pp. 22-23) on any `k`-searchable graph family `F`
(`k >= 1`) with head-jump instructions: `DPW_k A = FO+DTC^k = FO+DTC^k_rel = FO+posDTC^k`,
corrected `NPW_k A = FO+posTC^k` (rectifying the p. 23 typographical misprint `FO+posDTC^k`),
always-halting deterministic normal form, Boolean closure, and Footnote 7 equivalence. -/
theorem theorem7_4_summary {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) :
    (forall L, InGDPWkAJumpOn F k L <-> InGFODTCOn F k L) /\
    (forall L, InGDPWkAJumpOn F k L <-> InGFODTCRel F k L) /\
    (forall L, InGNPWkAJumpOn F k L <-> InGFOposTCOn F k L) /\
    (forall L, InGDPWkAJumpOn F k L ->
      Exists fun M : GNPWA numSyms k =>
        M.IsDet /\ GAlwaysHaltsOn M F /\ StartIndependentOn M F /\
          forall g, F g -> (GAcceptsAll M g <-> L g)) /\
    (forall L, InGDPWkAJumpOn F k L -> InGDPWkAJumpOn F k (fun g => Not (L g))) /\
    (forall L1 L2, InGDPWkAJumpOn F k L1 -> InGDPWkAJumpOn F k L2 ->
      InGDPWkAJumpOn F k (fun g => L1 g \/ L2 g)) /\
    (forall L1 L2, InGDPWkAJumpOn F k L1 -> InGDPWkAJumpOn F k L2 ->
      InGDPWkAJumpOn F k (fun g => L1 g /\ L2 g)) /\
    (forall L, InGFOposDTCOn F k L <-> InGFODTCOn F k L) /\
    (forall L, (InGDPWkAJumpAllOn F k L <-> InGDPWkAJumpOn F k L) /\
      (InGDPWkAJumpExistsOn F k L <-> InGDPWkAJumpOn F k L)) /\
    (forall L, (InGNPWkAJumpAllOn F k L <-> InGNPWkAJumpOn F k L) /\
      (InGNPWkAJumpExistsOn F k L <-> InGNPWkAJumpOn F k L)) :=
  And.intro (theorem7_4_dpwkAJump_eq_foDTC hKS hk)
    (And.intro (theorem7_4_dpwkAJump_eq_foDTCRel hKS hk)
      (And.intro (theorem7_4_npwkAJump_eq_foPosTC hKS hk)
        (And.intro (fun _ hL => theorem7_4_dpwkAJump_alwaysHalts hKS hk hL)
          (And.intro (fun _ hL => theorem7_4_dpwkAJump_closed_compl hKS hk hL)
            (And.intro (fun _ _ h1 h2 => theorem7_4_dpwkAJump_closed_union hKS hk h1 h2)
              (And.intro (fun _ _ h1 h2 => theorem7_4_dpwkAJump_closed_inter hKS hk h1 h2)
                (And.intro (theorem7_4_foPosDTC_eq_foDTC hKS hk)
                  (And.intro (theorem7_4_footnote7_det hKS hk)
                    (theorem7_4_footnote7_ndet hKS hk)))))))))

/-! ## Section 3: Zero-Assumption Section 7 Atlas (`EngelfrietH07SearchableGraphsAtlas`) -/

/-- Master capstone structure bundling all Section 7 results of Engelfriet-Hoogeboom (LMCS 2007,
pp. 18-24): Lemma 7.1, ranked/rooted trees, Example 7.2 bracelet graphs (with leaf-to-root
construction and 5-node charm-bracelet witness), 2D toruses (with 3x3 witness), Theorem 7.3 and
corollaries (always-halting, Boolean closure, `FO+posDTC^k = FO+DTC^k`, Footnote 7, `jump`
backward compatibility), Theorem 7.4 and corrected `FO+posTC^k` characterization, elementary
zero-black-box `L_0` searchability converses, and both negative controls NC1 and NC2. -/
structure EngelfrietH07SearchableGraphsAtlas : Prop where
  -- Lemma 7.1 core formula `gAcceptsFromFormula M` capturing `GAcceptsFrom M g u` in NNF `FO+posTC^k` / `FO+posDTC^k`.
  lemma7_1_acceptsFrom_cert :
    forall {numSyms k : Nat} (M : GNPWA numSyms k),
      GIsNNFPosTC (gAcceptsFromFormula M) /\
      GIsPosTC true (gAcceptsFromFormula M) /\
      (M.IsDet -> GIsPosDTC (gAcceptsFromFormula M)) /\
      forall (g : LabeledGraph numSyms) (u : Fin g.numNodes),
        evalGFormula g (gAcceptsFromFormula M) (fun _ => u) <-> GAcceptsFrom M g u
  -- Lemma 7.1 full inclusion suite (with/without jumps, start-independent, universal-start, existential-start).
  lemma7_1_inclusions_cert :
    forall {numSyms k : Nat} (F : GraphFamily numSyms) (L : LabeledGraph numSyms -> Prop),
      (InGDPWkAJumpAllOn F k L -> InGFOposDTCOn F k L) /\
      (InGDPWkAJumpExistsOn F k L -> InGFOposDTCOn F k L) /\
      (InGDPWkAJumpOn F k L -> InGFOposDTCOn F k L) /\
      (InGDPWkAOn F k L -> InGFODTCOn F k L) /\
      (InGNPWkAJumpAllOn F k L -> InGFOposTCOn F k L) /\
      (InGNPWkAJumpExistsOn F k L -> InGFOposTCOn F k L) /\
      (InGNPWkAJumpOn F k L -> InGFOposTCOn F k L) /\
      (InGNPWkAOn F k L -> InGFOTCOn F k L)
  -- Rooted tree graphs and ranked-tree embeddings are searchable (`0`-pebble `1`-head `NoJumps` guide).
  rooted_and_ranked_trees_searchable :
    (forall S : Nat, Searchable (@IsRootedTreeGraph S) /\ NodeLabelInsensitive (@IsRootedTreeGraph S)) /\
    (forall (A : RankedAlphabet) (t : RankedTree A), IsRootedTreeGraph (rankedTreeToGraph t)) /\
    (forall A : RankedAlphabet, Searchable (IsRankedTreeGraph A))
  -- Example 7.2 (p. 20): bracelet graphs are searchable (`1`-pebble guide), closed under leaf-to-root
  -- identification on non-trivial ranked trees, and inhabited by the 5-node charm-bracelet witness.
  example7_2_bracelets_cert :
    (forall S : Nat, Searchable (@IsBraceletGraph S) /\ NodeLabelInsensitive (@IsBraceletGraph S)) /\
    (forall (A : RankedAlphabet) (t : RankedTree A) (leaf : Node t)
      (hleaf : A.rank (nodeLabel t leaf) = 0) (hneRoot : Not (leaf = rootNode t)),
      IsBraceletGraph (rankedTreeLeafToBracelet t leaf hleaf hneRoot)) /\
    (example7_2_witnessGraph.numNodes = 5 /\ IsBraceletGraph example7_2_witnessGraph)
  -- 2D toruses / cyclic grids (pp. 20-21): searchable (`2`-pebble guide), node-label-insensitive,
  -- and inhabited by the concrete `3 x 3` torus witness.
  torus2D_cert :
    (forall (numSyms : Nat) (h2 : 2 <= numSyms),
      Searchable (IsTorus2DGraph numSyms h2) /\ NodeLabelInsensitive (IsTorus2DGraph numSyms h2)) /\
    (torus3x3Witness.numNodes = 9 /\ IsTorus2DGraph 2 (Nat.le_refl 2) torus3x3Witness)
  -- Structural searchability closure: subset closure, `k`-monotonicity, and `Searchable -> KSearchableJump`.
  searchability_structural_cert :
    (forall {numSyms : Nat} {F F' : GraphFamily numSyms},
      (forall g, F' g -> F g) -> Searchable F -> Searchable F') /\
    (forall {numSyms k : Nat} {F F' : GraphFamily numSyms},
      (forall g, F' g -> F g) -> KSearchableJump F k -> KSearchableJump F' k) /\
    (forall {numSyms k' k : Nat} {F : GraphFamily numSyms},
      k' <= k -> KSearchableJump F k' -> KSearchableJump F k) /\
    (forall {numSyms k : Nat} {F : GraphFamily numSyms},
      1 <= k -> Searchable F -> KSearchableJump F k)
  -- Theorem 7.3 (pp. 21-22): `DPW_k A = FO+DTC^k = FO+DTC^k_rel` on every searchable family (`k >= 1`).
  theorem7_3_dpwkA_eq_foDTC_cert :
    forall {numSyms k : Nat} {F : GraphFamily numSyms},
      Searchable F -> 1 <= k ->
      forall L : LabeledGraph numSyms -> Prop,
        (InGDPWkAOn F k L <-> InGFODTCOn F k L) /\ (InGDPWkAOn F k L <-> InGFODTCRel F k L)
  -- Theorem 7.3 (nondeterministic, p. 22): `NPW_k A = FO+posTC^k` on every searchable family (`k >= 1`).
  theorem7_3_npwkA_eq_foPosTC_cert :
    forall {numSyms k : Nat} {F : GraphFamily numSyms},
      Searchable F -> 1 <= k ->
      forall L : LabeledGraph numSyms -> Prop, InGNPWkAOn F k L <-> InGFOposTCOn F k L
  -- Theorem 7.3 corollaries: always-halting normal form, Boolean/positive closure, and `FO+posDTC^k = FO+DTC^k`.
  theorem7_3_alwaysHalts_and_boolean_cert :
    forall {numSyms k : Nat} {F : GraphFamily numSyms},
      Searchable F -> 1 <= k ->
      (forall L, InGDPWkAOn F k L ->
        Exists fun M : GNPWA numSyms k =>
          M.IsDet /\ M.NoJumps /\ GAlwaysHaltsOn M F /\ StartIndependentOn M F /\
            forall g, F g -> (GAcceptsAll M g <-> L g)) /\
      (forall L, InGDPWkAOn F k L -> InGDPWkAOn F k (fun g => Not (L g))) /\
      (forall L1 L2, InGDPWkAOn F k L1 -> InGDPWkAOn F k L2 ->
        InGDPWkAOn F k (fun g => L1 g \/ L2 g)) /\
      (forall L1 L2, InGDPWkAOn F k L1 -> InGDPWkAOn F k L2 ->
        InGDPWkAOn F k (fun g => L1 g /\ L2 g)) /\
      (forall L1 L2, InGNPWkAOn F k L1 -> InGNPWkAOn F k L2 ->
        InGNPWkAOn F k (fun g => L1 g \/ L2 g)) /\
      (forall L1 L2, InGNPWkAOn F k L1 -> InGNPWkAOn F k L2 ->
        InGNPWkAOn F k (fun g => L1 g /\ L2 g)) /\
      (forall L, InGFOposDTCOn F k L <-> InGFODTCOn F k L)
  -- Theorem 7.3 Footnote 7 elimination and backward compatibility of head-jump instructions (pp. 18, 23).
  theorem7_3_footnote7_and_jump_compat_cert :
    forall {numSyms k : Nat} {F : GraphFamily numSyms},
      Searchable F -> 1 <= k ->
      forall L : LabeledGraph numSyms -> Prop,
        (InGDPWkAJumpAllOn F k L <-> InGDPWkAOn F k L) /\
        (InGDPWkAJumpExistsOn F k L <-> InGDPWkAOn F k L) /\
        (InGNPWkAJumpAllOn F k L <-> InGNPWkAOn F k L) /\
        (InGNPWkAJumpExistsOn F k L <-> InGNPWkAOn F k L) /\
        (InGDPWkAJumpOn F k L <-> InGDPWkAOn F k L) /\
        (InGNPWkAJumpOn F k L <-> InGNPWkAOn F k L)
  -- Theorem 7.4 (pp. 22-23): `DPW_k A = FO+DTC^k = FO+DTC^k_rel` with head-jumps on `k`-searchable families (`k >= 1`).
  theorem7_4_dpwkAJump_eq_foDTC_cert :
    forall {numSyms k : Nat} {F : GraphFamily numSyms},
      KSearchableJump F k -> 1 <= k ->
      forall L : LabeledGraph numSyms -> Prop,
        (InGDPWkAJumpOn F k L <-> InGFODTCOn F k L) /\ (InGDPWkAJumpOn F k L <-> InGFODTCRel F k L)
  -- Theorem 7.4 (nondeterministic, p. 23): corrected `NPW_k A = FO+posTC^k` (fixing p. 23 misprint `FO+posDTC^k`).
  theorem7_4_npwkAJump_eq_foPosTC_cert :
    forall {numSyms k : Nat} {F : GraphFamily numSyms},
      KSearchableJump F k -> 1 <= k ->
      forall L : LabeledGraph numSyms -> Prop, InGNPWkAJumpOn F k L <-> InGFOposTCOn F k L
  -- Theorem 7.4 corollaries: always-halting, Boolean/positive closure, `FO+posDTC^k = FO+DTC^k`, Footnote 7.
  theorem7_4_alwaysHalts_and_boolean_cert :
    forall {numSyms k : Nat} {F : GraphFamily numSyms},
      KSearchableJump F k -> 1 <= k ->
      (forall L, InGDPWkAJumpOn F k L ->
        Exists fun M : GNPWA numSyms k =>
          M.IsDet /\ GAlwaysHaltsOn M F /\ StartIndependentOn M F /\
            forall g, F g -> (GAcceptsAll M g <-> L g)) /\
      (forall L, InGDPWkAJumpOn F k L -> InGDPWkAJumpOn F k (fun g => Not (L g))) /\
      (forall L1 L2, InGDPWkAJumpOn F k L1 -> InGDPWkAJumpOn F k L2 ->
        InGDPWkAJumpOn F k (fun g => L1 g \/ L2 g)) /\
      (forall L1 L2, InGDPWkAJumpOn F k L1 -> InGDPWkAJumpOn F k L2 ->
        InGDPWkAJumpOn F k (fun g => L1 g /\ L2 g)) /\
      (forall L1 L2, InGNPWkAJumpOn F k L1 -> InGNPWkAJumpOn F k L2 ->
        InGNPWkAJumpOn F k (fun g => L1 g \/ L2 g)) /\
      (forall L1 L2, InGNPWkAJumpOn F k L1 -> InGNPWkAJumpOn F k L2 ->
        InGNPWkAJumpOn F k (fun g => L1 g /\ L2 g)) /\
      (forall L, InGFOposDTCOn F k L <-> InGFODTCOn F k L) /\
      (forall L, (InGDPWkAJumpAllOn F k L <-> InGDPWkAJumpOn F k L) /\
        (InGDPWkAJumpExistsOn F k L <-> InGDPWkAJumpOn F k L)) /\
      (forall L, (InGNPWkAJumpAllOn F k L <-> InGNPWkAJumpOn F k L) /\
        (InGNPWkAJumpExistsOn F k L <-> InGNPWkAJumpOn F k L))
  -- Theorem 7.4 elementary zero-black-box `L_0` converse for `KSearchableJump` (pp. 23-24).
  theorem7_4_converse_kSearchableJump_cert :
    forall {numSyms k : Nat} {F : GraphFamily numSyms}
      (_hins : NodeLabelInsensitive F) (h2 : 2 <= numSyms), 1 <= k ->
      (KSearchableJump F k <-> InGDPWkAJumpOn F k (gLangL0 (by omega))) /\
      (KSearchableJump F k <->
        (forall L : LabeledGraph numSyms -> Prop, InGDPWkAJumpOn F k L <-> InGFODTCOn F k L))
  -- Theorem 7.3 elementary zero-black-box `L_0` converse for `Searchable` (`NoJumps`, `k = 1`, pp. 23-24).
  theorem7_4_converse_searchable_cert :
    forall {numSyms : Nat} {F : GraphFamily numSyms}
      (_hins : NodeLabelInsensitive F) (h2 : 2 <= numSyms),
      (Searchable F <-> InGDPWkAOn F 1 (gLangL0 (by omega))) /\
      (Searchable F <->
        (forall L : LabeledGraph numSyms -> Prop, InGDPWkAOn F 1 L <-> InGFODTCOn F 1 L))
  -- Negative Control 1: every `0`-pebble `1`-head `S`-state deterministic GWA (`S < n`) fails `L_0` on `n`-cycles,
  -- instantiated concretely for `S = 2` on the binary `5`-cycle family.
  negative_control_nc1_blind0Pebble_cycle :
    (forall {numSyms n : Nat} (h2 : 2 <= numSyms) (hn : 0 < n) (M : GNPWA numSyms 1),
      M.IsDet -> M.numPebbles = 0 -> M.numStates < n ->
      StartIndependentOn M (IsCycleFamily numSyms n (by omega) hn) ->
      Not (forall g, IsCycleFamily numSyms n (by omega) hn g ->
        (GAcceptsAll M g <-> gLangL0 (by omega) g))) /\
    (forall M : GNPWA 2 1, M.IsDet -> M.numPebbles = 0 -> M.numStates = 2 ->
      StartIndependentOn M (IsCycleFamily 2 5 (by decide) (by decide)) ->
      Not (forall g, IsCycleFamily 2 5 (by decide) (by decide) g ->
        (GAcceptsAll M g <-> gLangL0 (by decide) g)))
  -- Negative Control 2: concrete `2`-state `0`-pebble `NoJumps` deterministic witness of start-node dependence.
  negative_control_nc2_startDependent :
    nc2Aut.IsDet /\ nc2Aut.NoJumps /\ GAcceptsExists nc2Aut nc2Graph /\
      Not (GAcceptsAll nc2Aut nc2Graph)

/-- Zero-assumption master theorem certifying the complete formalization of Section 7
(searchable and `k`-searchable graphs) of Engelfriet-Hoogeboom (LMCS 2007). -/
theorem engelfriet07_searchable_graphs_atlas : EngelfrietH07SearchableGraphsAtlas where
  lemma7_1_acceptsFrom_cert := fun M => lemma7_1_acceptsFrom_formula M
  lemma7_1_inclusions_cert := fun F L => lemma7_1_summary F L
  rooted_and_ranked_trees_searchable :=
    And.intro (fun S => And.intro (rootedTreeGraph_searchable S) (rootedTreeGraph_nodeLabelInsensitive S))
      (And.intro (fun _ t => rankedTreeToGraph_isRootedTreeGraph t) rankedTreeGraph_searchable)
  example7_2_bracelets_cert :=
    And.intro (fun S => And.intro (example7_2_bracelets_searchable S) (braceletGraph_nodeLabelInsensitive S))
      (And.intro (fun _ t leaf hleaf hneRoot => rankedTreeLeafToBracelet_isBracelet t leaf hleaf hneRoot)
        (And.intro rfl example7_2_witnessGraph_isBracelet))
  torus2D_cert :=
    And.intro (fun numSyms h2 => And.intro (torus2D_searchable numSyms h2) (torus2D_nodeLabelInsensitive numSyms h2))
      (And.intro rfl torus3x3Witness_isTorus2D)
  searchability_structural_cert :=
    And.intro (fun hsub hS => searchable_subset hsub hS)
      (And.intro (fun hsub hS => kSearchableJump_subset hsub hS)
        (And.intro (fun hle hS => kSearchableJump_mono hle hS)
          (fun hk hS => searchable_implies_kSearchableJump hk hS)))
  theorem7_3_dpwkA_eq_foDTC_cert := fun hS hk L =>
    And.intro (theorem7_3_dpwkA_eq_foDTC hS hk L) (theorem7_3_dpwkA_eq_foDTCRel hS hk L)
  theorem7_3_npwkA_eq_foPosTC_cert := fun hS hk L => theorem7_3_npwkA_eq_foPosTC hS hk L
  theorem7_3_alwaysHalts_and_boolean_cert := fun hS hk =>
    And.intro (fun _ hL => theorem7_3_dpwkA_alwaysHalts hS hk hL)
      (And.intro (fun _ hL => theorem7_3_dpwkA_closed_compl hS hk hL)
        (And.intro (fun _ _ h1 h2 => theorem7_3_dpwkA_closed_union hS hk h1 h2)
          (And.intro (fun _ _ h1 h2 => theorem7_3_dpwkA_closed_inter hS hk h1 h2)
            (And.intro (fun _ _ h1 h2 => theorem7_3_npwkA_closed_union hS hk h1 h2)
              (And.intro (fun _ _ h1 h2 => theorem7_3_npwkA_closed_inter hS hk h1 h2)
                (theorem7_3_foPosDTC_eq_foDTC hS hk))))))
  theorem7_3_footnote7_and_jump_compat_cert := fun hS hk L =>
    And.intro (theorem7_3_footnote7_det hS hk L).1
      (And.intro (theorem7_3_footnote7_det hS hk L).2
        (And.intro (theorem7_3_footnote7_ndet hS hk L).1
          (And.intro (theorem7_3_footnote7_ndet hS hk L).2
            (theorem7_3_jump_backward_compat hS hk L))))
  theorem7_4_dpwkAJump_eq_foDTC_cert := fun hKS hk L =>
    And.intro (theorem7_4_dpwkAJump_eq_foDTC hKS hk L) (theorem7_4_dpwkAJump_eq_foDTCRel hKS hk L)
  theorem7_4_npwkAJump_eq_foPosTC_cert := fun hKS hk L => theorem7_4_npwkAJump_eq_foPosTC hKS hk L
  theorem7_4_alwaysHalts_and_boolean_cert := fun hKS hk =>
    And.intro (fun _ hL => theorem7_4_dpwkAJump_alwaysHalts hKS hk hL)
      (And.intro (fun _ hL => theorem7_4_dpwkAJump_closed_compl hKS hk hL)
        (And.intro (fun _ _ h1 h2 => theorem7_4_dpwkAJump_closed_union hKS hk h1 h2)
          (And.intro (fun _ _ h1 h2 => theorem7_4_dpwkAJump_closed_inter hKS hk h1 h2)
            (And.intro (fun _ _ h1 h2 => theorem7_4_npwkAJump_closed_union hKS hk h1 h2)
              (And.intro (fun _ _ h1 h2 => theorem7_4_npwkAJump_closed_inter hKS hk h1 h2)
                (And.intro (theorem7_4_foPosDTC_eq_foDTC hKS hk)
                  (And.intro (theorem7_4_footnote7_det hKS hk)
                    (theorem7_4_footnote7_ndet hKS hk))))))))
  theorem7_4_converse_kSearchableJump_cert := fun hins h2 hk =>
    theorem7_4_converse_kSearchableJump hins h2 hk
  theorem7_4_converse_searchable_cert := fun hins h2 =>
    theorem7_4_converse_searchable hins h2
  negative_control_nc1_blind0Pebble_cycle :=
    And.intro (fun h2 hn M hdet hp0 hS hind => blind0Pebble_fails_L0_on_cycle h2 hn M hdet hp0 hS hind)
      (fun M hdet hp0 hS hind => blind0Pebble_2state_fails_5cycle_L0 M hdet hp0 hS hind)
  negative_control_nc2_startDependent := startDependent_witness

/-! ## Section 4: Complete Combined Atlas (`EngelfrietH07CompleteAtlas`, Sections 2-5 + Section 7) -/

/-- Dual ranked-tree bridge: for every ranked alphabet `A` and `k >= 1`, `FO+DTC^k` and
`FO+posTC^k` are captured both in the native ranked-tree model (Theorem 5.3 & Corollary 5.6) and
in the searchable locally-injective graph model on `IsRankedTreeGraph A` (Theorem 7.3). -/
theorem engelfriet07_rankedTree_dual_capture (A : RankedAlphabet) {k : Nat} (hk : 1 <= k) :
    (forall L : RankedTree A -> Prop, InDPWkA A k L <-> InFODTC A k L) /\
    (forall L : RankedTree A -> Prop, InNPWkA A k L <-> InFOposTC A k L) /\
    (forall L : LabeledGraph (treeGraphSyms A) -> Prop,
      InGDPWkAOn (IsRankedTreeGraph A) k L <-> InGFODTCOn (IsRankedTreeGraph A) k L) /\
    (forall L : LabeledGraph (treeGraphSyms A) -> Prop,
      InGNPWkAOn (IsRankedTreeGraph A) k L <-> InGFOposTCOn (IsRankedTreeGraph A) k L) :=
  And.intro (theorem5_3_dpwkA_eq_foDTC hk)
    (And.intro (corollary5_6_npwkA_eq_foPosTC hk)
      (And.intro (theorem7_3_dpwkA_eq_foDTC (rankedTreeGraph_searchable A) hk)
        (theorem7_3_npwkA_eq_foPosTC (rankedTreeGraph_searchable A) hk)))

/-- Complete combined capstone certificate unifying Sections 2-5 (`EngelfrietH07Atlas` on ranked
trees and monadic strings) and Section 7 (`EngelfrietH07SearchableGraphsAtlas` on searchable and
`k`-searchable graphs) of Engelfriet-Hoogeboom (LMCS 2007). -/
structure EngelfrietH07CompleteAtlas : Prop where
  -- Complete Sections 2-5 certificate (ranked trees, monadic strings, Lemmas 4.1 & 5.1-5.2,
  -- Theorems 5.3 & 5.5, Corollaries 5.4 & 5.6, local/positive normal forms, Examples 2.1 & 3.2,
  -- and tree/Sipser/normalizer negative controls).
  treesAndStrings : EngelfrietH07Atlas
  -- Complete Section 7 certificate (Lemma 7.1, ranked trees, Example 7.2 bracelets, 2D toruses,
  -- Theorems 7.3 & 7.4, corrected `FO+posTC^k`, `L_0` converses, Footnote 7, and NC1 & NC2).
  searchableGraphs : EngelfrietH07SearchableGraphsAtlas
  -- Direct dual capture bridge linking Theorem 5.3 / Corollary 5.6 and Theorem 7.3 on ranked trees.
  rankedTreeDualCapture :
    forall (A : RankedAlphabet) {k : Nat}, 1 <= k ->
      (forall L : RankedTree A -> Prop, InDPWkA A k L <-> InFODTC A k L) /\
      (forall L : RankedTree A -> Prop, InNPWkA A k L <-> InFOposTC A k L) /\
      (forall L : LabeledGraph (treeGraphSyms A) -> Prop,
        InGDPWkAOn (IsRankedTreeGraph A) k L <-> InGFODTCOn (IsRankedTreeGraph A) k L) /\
      (forall L : LabeledGraph (treeGraphSyms A) -> Prop,
        InGNPWkAOn (IsRankedTreeGraph A) k L <-> InGFOposTCOn (IsRankedTreeGraph A) k L)

/-- Zero-assumption master theorem certifying the complete formalization of Engelfriet-Hoogeboom
(LMCS 2007, Sections 2-5 and Section 7). -/
theorem engelfriet07_complete_atlas : EngelfrietH07CompleteAtlas where
  treesAndStrings := engelfriet07_atlas
  searchableGraphs := engelfriet07_searchable_graphs_atlas
  rankedTreeDualCapture := fun A {_} hk => engelfriet07_rankedTree_dual_capture A hk

end PNP.EngelfrietH07SearchableGraphsAtlas
