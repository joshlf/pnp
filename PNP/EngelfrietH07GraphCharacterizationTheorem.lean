/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07PebbleBlockCore
import PNP.EngelfrietH07StratificationCore
import PNP.EngelfrietH07SearchableGraphCore
import PNP.EngelfrietH07SearchableFamiliesCore
import PNP.EngelfrietH07GraphLemma71Core
import PNP.EngelfrietH07GraphBlockCore
import PNP.EngelfrietH07GuideOrderCore
import PNP.EngelfrietH07GraphGuideToolkitCore
import PNP.EngelfrietH07GraphLogicToPebbleCore

/-!
# Characterization Theorems on Searchable and `k`-Searchable Graphs (Engelfriet-Hoogeboom 2007, Section 7)

This module seals Theorems 7.3 and 7.4, their always-halting / Boolean-closure / positive-normal-form /
Footnote 7 / jump-compatibility corollaries, the elementary zero-black-box `L_0` searchability converses,
and two concrete negative controls for Section 7 (pp. 21-24) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Main Components

1. **Logic Closure Helpers and Theorem 7.3 (`Searchable F`, `1 <= k`, `NoJumps`, pp. 21-22):**
   - Boolean closure of `InGFODTCOn` and positive closure of `InGFOposTCOn`.
   - `theorem7_3_dpwkA_eq_foDTC` (`DPW_k A = FO+DTC^k`), `theorem7_3_dpwkA_eq_foDTCRel`,
     `theorem7_3_npwkA_eq_foPosTC` (`NPW_k A = FO+posTC^k`), always-halting normal form,
     Boolean closure, zero-black-box positive normal form `FO+posDTC^k = FO+DTC^k`, Footnote 7
     universal/existential start-node equivalence, and backward compatibility of head-jump
     instructions on searchable families.
2. **Theorem 7.4 (`KSearchableJump F k`, `1 <= k`, with `jump`, pp. 22-23):**
   - `theorem7_4_dpwkAJump_eq_foDTC` (`DPW_k A = FO+DTC^k` with jumps) and
     `theorem7_4_npwkAJump_eq_foPosTC` (`NPW_k A = FO+posTC^k` with jumps, correcting the
     typographical misprint `FO+posDTC^k` on p. 23 of the published paper).
   - Always-halting normal form, Boolean closure, positive normal form, and Footnote 7 equivalence.
3. **Elementary Zero-Black-Box `L_0` Searchability Converses (pp. 23-24):**
   - `relabelZeroSimAutomaton`: simulates any automaton `M` on `relabelAllZero g` using one
     never-dropped dummy pebble, preserving `IsDet` and `NoJumps`.
   - `theorem7_4_converse_kSearchableJump` and `theorem7_4_converse_searchable`: for any
     node-label-insensitive family `F` over `numSyms >= 2`, searchability is equivalent to
     recognizing `L_0` and to capturing `FO+DTC^k`.
4. **Concrete Negative Controls:**
   - **NC1 (`blind0Pebble_fails_L0_on_cycle`, `blind0Pebble_2state_fails_5cycle_L0`):** Every
     `0`-pebble `1`-head `S`-state deterministic graph-walking automaton with `S < n` fails to
     recognize `L_0` on the directed `n`-cycle family.
   - **NC2 (`startDependent_witness`):** Concrete `2`-state `0`-pebble `1`-head `NoJumps`
     deterministic automaton on a `2`-node graph accepting from node `0` and rejecting from node `1`
     (`GAcceptsExists /\ Not GAcceptsAll`).
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07PebbleBlockCore
open PNP.EngelfrietH07StratificationCore
open PNP.EngelfrietH07SearchableGraphCore
open PNP.EngelfrietH07SearchableFamiliesCore
open PNP.EngelfrietH07GraphLemma71Core
open PNP.EngelfrietH07GraphBlockCore
open PNP.EngelfrietH07GuideOrderCore
open PNP.EngelfrietH07GraphGuideToolkitCore
open PNP.EngelfrietH07GraphLogicToPebbleCore

namespace PNP.EngelfrietH07GraphCharacterizationTheorem

/-! ## Section 1: Logic Closure Helpers and Theorem 7.3 (Searchable Families, No Jumps) -/

/-- `InGFODTCOn F k` is closed under complement. -/
theorem gFoDTCOn_closed_compl {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGFODTCOn F k L) :
    InGFODTCOn F k (fun g => Not (L g)) := by
  cases hL with | intro phi hphi =>
    exact Exists.intro (.neg phi) (And.intro hphi.1 fun g hg => not_congr (hphi.2 g hg))

/-- `InGFODTCOn F k` is closed under union. -/
theorem gFoDTCOn_closed_union {numSyms k : Nat} {F : GraphFamily numSyms}
    {L1 L2 : LabeledGraph numSyms -> Prop} (h1 : InGFODTCOn F k L1) (h2 : InGFODTCOn F k L2) :
    InGFODTCOn F k (fun g => L1 g \/ L2 g) := by
  cases h1 with | intro phi1 hp1 =>
  cases h2 with | intro phi2 hp2 =>
    exact Exists.intro (.disj phi1 phi2)
      (And.intro (And.intro hp1.1 hp2.1) fun g hg => or_congr (hp1.2 g hg) (hp2.2 g hg))

/-- `InGFODTCOn F k` is closed under intersection. -/
theorem gFoDTCOn_closed_inter {numSyms k : Nat} {F : GraphFamily numSyms}
    {L1 L2 : LabeledGraph numSyms -> Prop} (h1 : InGFODTCOn F k L1) (h2 : InGFODTCOn F k L2) :
    InGFODTCOn F k (fun g => L1 g /\ L2 g) := by
  cases h1 with | intro phi1 hp1 =>
  cases h2 with | intro phi2 hp2 =>
    exact Exists.intro (.conj phi1 phi2)
      (And.intro (And.intro hp1.1 hp2.1) fun g hg => and_congr (hp1.2 g hg) (hp2.2 g hg))

/-- `InGFOposTCOn F k` is closed under union. -/
theorem gFoPosTCOn_closed_union {numSyms k : Nat} {F : GraphFamily numSyms}
    {L1 L2 : LabeledGraph numSyms -> Prop} (h1 : InGFOposTCOn F k L1) (h2 : InGFOposTCOn F k L2) :
    InGFOposTCOn F k (fun g => L1 g \/ L2 g) := by
  cases h1 with | intro phi1 hp1 =>
  cases h2 with | intro phi2 hp2 =>
    exact Exists.intro (.disj phi1 phi2)
      (And.intro (And.intro hp1.1 hp2.1) fun g hg => or_congr (hp1.2 g hg) (hp2.2 g hg))

/-- `InGFOposTCOn F k` is closed under intersection. -/
theorem gFoPosTCOn_closed_inter {numSyms k : Nat} {F : GraphFamily numSyms}
    {L1 L2 : LabeledGraph numSyms -> Prop} (h1 : InGFOposTCOn F k L1) (h2 : InGFOposTCOn F k L2) :
    InGFOposTCOn F k (fun g => L1 g /\ L2 g) := by
  cases h1 with | intro phi1 hp1 =>
  cases h2 with | intro phi2 hp2 =>
    exact Exists.intro (.conj phi1 phi2)
      (And.intro (And.intro hp1.1 hp2.1) fun g hg => and_congr (hp1.2 g hg) (hp2.2 g hg))

/-- Every `InGFOposDTCOn F k` language belongs to `InGFODTCOn F k`. -/
theorem gFoPosDTCOn_subseteq_gFoDTCOn {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGFOposDTCOn F k L) : InGFODTCOn F k L := by
  cases hL with | intro phi hphi => exact Exists.intro phi (And.intro hphi.1.1 hphi.2)

/-- Every global `InGFODTCOn F k` language belongs to the family-functional class `InGFODTCRel F k`. -/
theorem gFoDTCOn_subseteq_gFoDTCRel {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGFODTCOn F k L) : InGFODTCRel F k L := by
  cases hL with | intro phi hphi =>
    exact Exists.intro phi (And.intro (gIsDTC_implies_on hphi.1) hphi.2)

/-- Every `InGFOposDTCOn F k` language belongs to `InGFOposTCOn F k`. -/
theorem gFoPosDTCOn_subseteq_gFoPosTCOn {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGFOposDTCOn F k L) : InGFOposTCOn F k L := by
  cases hL with | intro phi hphi => exact Exists.intro phi (And.intro hphi.1.2 hphi.2)

/-- Every `InGFOposTCOn F k` language belongs to `InGFOTCOn F k`. -/
theorem gFoPosTCOn_subseteq_gFoTCOn {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGFOposTCOn F k L) : InGFOTCOn F k L := by
  cases hL with | intro phi hphi => exact Exists.intro phi hphi.2

/-- Every `NoJumps` deterministic language belongs to `InGDPWkAJumpOn F k`. -/
theorem gDpwkAOn_subseteq_gDpwkAJumpOn {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGDPWkAOn F k L) : InGDPWkAJumpOn F k L := by
  cases hL with | intro M hM => exact Exists.intro M (And.intro hM.1 hM.2.2)

/-- Every `NoJumps` nondeterministic language belongs to `InGNPWkAJumpOn F k`. -/
theorem gNpwkAOn_subseteq_gNpwkAJumpOn {numSyms k : Nat} {F : GraphFamily numSyms}
    {L : LabeledGraph numSyms -> Prop} (hL : InGNPWkAOn F k L) : InGNPWkAJumpOn F k L := by
  cases hL with | intro M hM => exact Exists.intro M hM.2

/-- Theorem 7.3 (always-halting compiler, pp. 21-22): on any searchable graph family `F` and
`k >= 1`, every closed `GIsDTCOn F` sentence is decided by a deterministic, `NoJumps`,
always-halting, start-independent `GNPWA`. -/
theorem theorem7_3_foDTC_alwaysHalts {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) (phi : GFormula numSyms k 0) (hdtc : GIsDTCOn F phi) :
    Exists fun M : GNPWA numSyms k =>
      M.IsDet /\ M.NoJumps /\ GAlwaysHaltsOn M F /\ StartIndependentOn M F /\
        forall g, F g -> (GAcceptsAll M g <-> GFormulaLang phi g) := by
  cases hS with | intro G hG =>
    cases tk_foDTC_alwaysHalts (searchableToolkit G hG.1 hG.2) hk phi hdtc with | intro M hM =>
      exact Exists.intro M (And.intro hM.1 (And.intro (hM.2.1 rfl) hM.2.2))

/-- Theorem 7.3 (`FO+DTC^k` relative to `F` inclusion): `InGFODTCRel F k <= InGDPWkAOn F k`. -/
theorem theorem7_3_foDTCRel_subseteq_dpwkA {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) {L : LabeledGraph numSyms -> Prop}
    (hL : InGFODTCRel F k L) : InGDPWkAOn F k L := by
  cases hL with | intro phi hphi =>
    cases theorem7_3_foDTC_alwaysHalts hS hk phi hphi.1 with | intro M hM =>
      exact Exists.intro M (And.intro hM.1 (And.intro hM.2.1 (And.intro hM.2.2.2.1
        (fun g hg => (hM.2.2.2.2 g hg).trans (hphi.2 g hg)))))

/-- Theorem 7.3 (Engelfriet-Hoogeboom 2007, pp. 21-22): for every searchable family `F` and
`k >= 1`, deterministic `k`-head nested-pebble automata without jumps capture `FO+DTC^k`. -/
theorem theorem7_3_dpwkA_eq_foDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    InGDPWkAOn F k L <-> InGFODTCOn F k L :=
  Iff.intro lemma7_1_dpwkA_subseteq_foDTC
    (fun hL => theorem7_3_foDTCRel_subseteq_dpwkA hS hk (gFoDTCOn_subseteq_gFoDTCRel hL))

/-- Theorem 7.3 (family-functional variant): on any searchable family `F` and `k >= 1`,
`InGDPWkAOn F k L <-> InGFODTCRel F k L` (so family-functional and globally functional `FO+DTC^k`
coincide on `F`). -/
theorem theorem7_3_dpwkA_eq_foDTCRel {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    InGDPWkAOn F k L <-> InGFODTCRel F k L :=
  Iff.intro (fun hL => gFoDTCOn_subseteq_gFoDTCRel (lemma7_1_dpwkA_subseteq_foDTC hL))
    (theorem7_3_foDTCRel_subseteq_dpwkA hS hk)

/-- Theorem 7.3 (nondeterministic counterpart, p. 22): for every searchable family `F` and
`k >= 1`, nondeterministic `k`-head nested-pebble automata without jumps capture `FO+posTC^k`. -/
theorem theorem7_3_npwkA_eq_foPosTC {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    InGNPWkAOn F k L <-> InGFOposTCOn F k L := by
  constructor
  . exact lemma7_1_npwkA_subseteq_foPosTC
  . intro hL
    cases hS with | intro G hG =>
      cases tk_foPosTC_subseteq_npwkA (searchableToolkit G hG.1 hG.2) hk hL with | intro M hM =>
        exact Exists.intro M (And.intro (hM.1 rfl) hM.2)

/-- Theorem 7.3 always-halting normal form: every language in `InGDPWkAOn F k` on a searchable
family (`k >= 1`) is recognized by an always-halting deterministic `NoJumps` automaton. -/
theorem theorem7_3_dpwkA_alwaysHalts {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) {L : LabeledGraph numSyms -> Prop}
    (hL : InGDPWkAOn F k L) :
    Exists fun M : GNPWA numSyms k =>
      M.IsDet /\ M.NoJumps /\ GAlwaysHaltsOn M F /\ StartIndependentOn M F /\
        forall g, F g -> (GAcceptsAll M g <-> L g) := by
  cases lemma7_1_dpwkA_subseteq_foDTC hL with | intro phi hphi =>
    cases theorem7_3_foDTC_alwaysHalts hS hk phi (gIsDTC_implies_on hphi.1) with | intro M hM =>
      exact Exists.intro M (And.intro hM.1 (And.intro hM.2.1 (And.intro hM.2.2.1
        (And.intro hM.2.2.2.1 (fun g hg => (hM.2.2.2.2 g hg).trans (hphi.2 g hg))))))

/-- Complement closure of `InGDPWkAOn F k` on searchable families (`k >= 1`). -/
theorem theorem7_3_dpwkA_closed_compl {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) {L : LabeledGraph numSyms -> Prop}
    (hL : InGDPWkAOn F k L) : InGDPWkAOn F k (fun g => Not (L g)) :=
  (theorem7_3_dpwkA_eq_foDTC hS hk _).mpr
    (gFoDTCOn_closed_compl ((theorem7_3_dpwkA_eq_foDTC hS hk L).mp hL))

/-- Union closure of `InGDPWkAOn F k` on searchable families (`k >= 1`). -/
theorem theorem7_3_dpwkA_closed_union {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) {L1 L2 : LabeledGraph numSyms -> Prop}
    (h1 : InGDPWkAOn F k L1) (h2 : InGDPWkAOn F k L2) : InGDPWkAOn F k (fun g => L1 g \/ L2 g) :=
  (theorem7_3_dpwkA_eq_foDTC hS hk _).mpr
    (gFoDTCOn_closed_union ((theorem7_3_dpwkA_eq_foDTC hS hk L1).mp h1)
      ((theorem7_3_dpwkA_eq_foDTC hS hk L2).mp h2))

/-- Intersection closure of `InGDPWkAOn F k` on searchable families (`k >= 1`). -/
theorem theorem7_3_dpwkA_closed_inter {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) {L1 L2 : LabeledGraph numSyms -> Prop}
    (h1 : InGDPWkAOn F k L1) (h2 : InGDPWkAOn F k L2) : InGDPWkAOn F k (fun g => L1 g /\ L2 g) :=
  (theorem7_3_dpwkA_eq_foDTC hS hk _).mpr
    (gFoDTCOn_closed_inter ((theorem7_3_dpwkA_eq_foDTC hS hk L1).mp h1)
      ((theorem7_3_dpwkA_eq_foDTC hS hk L2).mp h2))

/-- Union closure of `InGNPWkAOn F k` on searchable families (`k >= 1`). -/
theorem theorem7_3_npwkA_closed_union {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) {L1 L2 : LabeledGraph numSyms -> Prop}
    (h1 : InGNPWkAOn F k L1) (h2 : InGNPWkAOn F k L2) : InGNPWkAOn F k (fun g => L1 g \/ L2 g) :=
  (theorem7_3_npwkA_eq_foPosTC hS hk _).mpr
    (gFoPosTCOn_closed_union ((theorem7_3_npwkA_eq_foPosTC hS hk L1).mp h1)
      ((theorem7_3_npwkA_eq_foPosTC hS hk L2).mp h2))

/-- Intersection closure of `InGNPWkAOn F k` on searchable families (`k >= 1`). -/
theorem theorem7_3_npwkA_closed_inter {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) {L1 L2 : LabeledGraph numSyms -> Prop}
    (h1 : InGNPWkAOn F k L1) (h2 : InGNPWkAOn F k L2) : InGNPWkAOn F k (fun g => L1 g /\ L2 g) :=
  (theorem7_3_npwkA_eq_foPosTC hS hk _).mpr
    (gFoPosTCOn_closed_inter ((theorem7_3_npwkA_eq_foPosTC hS hk L1).mp h1)
      ((theorem7_3_npwkA_eq_foPosTC hS hk L2).mp h2))

/-- Zero-black-box Gradel-McColm positive normal form on searchable graph families (`k >= 1`):
`FO+posDTC^k = FO+DTC^k`. -/
theorem theorem7_3_foPosDTC_eq_foDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    InGFOposDTCOn F k L <-> InGFODTCOn F k L :=
  Iff.intro gFoPosDTCOn_subseteq_gFoDTCOn
    (fun hL => lemma7_1_dpwkA_subseteq_foPosDTC ((theorem7_3_dpwkA_eq_foDTC hS hk L).mpr hL))

/-- Footnote 7 equivalence (deterministic case, searchable families): dropping start-node
independence and using either universal-start or existential-start acceptance yields the same
deterministic class `InGDPWkAOn F k` (`k >= 1`). -/
theorem theorem7_3_footnote7_det {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    (InGDPWkAJumpAllOn F k L <-> InGDPWkAOn F k L) /\
    (InGDPWkAJumpExistsOn F k L <-> InGDPWkAOn F k L) := by
  constructor
  . constructor
    . intro hL
      exact (theorem7_3_dpwkA_eq_foDTC hS hk L).mpr
        (gFoPosDTCOn_subseteq_gFoDTCOn (lemma7_1_dpwkAJump_all_subseteq_foPosDTC hL))
    . intro hL
      cases hL with | intro M hM => exact Exists.intro M (And.intro hM.1 hM.2.2.2)
  . constructor
    . intro hL
      exact (theorem7_3_dpwkA_eq_foDTC hS hk L).mpr
        (gFoPosDTCOn_subseteq_gFoDTCOn (lemma7_1_dpwkAJump_exists_subseteq_foPosDTC hL))
    . intro hL
      cases hL with | intro M hM =>
        exact Exists.intro M (And.intro hM.1 fun g hg =>
          (gAcceptsAll_iff_exists_of_startIndep hM.2.2.1 hg).symm.trans (hM.2.2.2 g hg))

/-- Footnote 7 equivalence (nondeterministic case, searchable families): universal-start and
existential-start acceptance without start-node independence both equal `InGNPWkAOn F k` (`k >= 1`). -/
theorem theorem7_3_footnote7_ndet {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    (InGNPWkAJumpAllOn F k L <-> InGNPWkAOn F k L) /\
    (InGNPWkAJumpExistsOn F k L <-> InGNPWkAOn F k L) := by
  constructor
  . constructor
    . intro hL
      exact (theorem7_3_npwkA_eq_foPosTC hS hk L).mpr (lemma7_1_npwkAJump_all_subseteq_foPosTC hL)
    . intro hL
      cases hL with | intro M hM => exact Exists.intro M hM.2.2
  . constructor
    . intro hL
      exact (theorem7_3_npwkA_eq_foPosTC hS hk L).mpr (lemma7_1_npwkAJump_exists_subseteq_foPosTC hL)
    . intro hL
      cases hL with | intro M hM =>
        exact Exists.intro M fun g hg =>
          (gAcceptsAll_iff_exists_of_startIndep hM.2.1 hg).symm.trans (hM.2.2 g hg)

/-- Backward compatibility of head-jump instructions on searchable families (Section 7, p. 23):
for every searchable family `F` and `k >= 1`, allowing `jump` changes neither `DPW_k A` nor
`NPW_k A`. -/
theorem theorem7_3_jump_backward_compat {numSyms k : Nat} {F : GraphFamily numSyms}
    (hS : Searchable F) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    (InGDPWkAJumpOn F k L <-> InGDPWkAOn F k L) /\
    (InGNPWkAJumpOn F k L <-> InGNPWkAOn F k L) := by
  constructor
  . constructor
    . intro hL
      exact (theorem7_3_dpwkA_eq_foDTC hS hk L).mpr (lemma7_1_dpwkAJump_subseteq_foDTC hL)
    . exact gDpwkAOn_subseteq_gDpwkAJumpOn
  . constructor
    . intro hL
      exact (theorem7_3_npwkA_eq_foPosTC hS hk L).mpr (lemma7_1_npwkAJump_subseteq_foPosTC hL)
    . exact gNpwkAOn_subseteq_gNpwkAJumpOn

/-! ## Section 2: Theorem 7.4 (`k`-Searchable Families with Head-Jumps, pp. 22-23) -/

/-- Theorem 7.4 (always-halting compiler, pp. 22-23): on any `k`-searchable family `F` (`k >= 1`),
every closed `GIsDTCOn F` sentence is decided by a deterministic, always-halting,
start-independent `GNPWA` with head-jumps. -/
theorem theorem7_4_foDTC_alwaysHalts {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) (phi : GFormula numSyms k 0)
    (hdtc : GIsDTCOn F phi) :
    Exists fun M : GNPWA numSyms k =>
      M.IsDet /\ GAlwaysHaltsOn M F /\ StartIndependentOn M F /\
        forall g, F g -> (GAcceptsAll M g <-> GFormulaLang phi g) := by
  cases hKS with | intro G hG =>
    cases tk_foDTC_alwaysHalts (kSearchableJumpToolkit G hG hk) hk phi hdtc with | intro M hM =>
      exact Exists.intro M (And.intro hM.1 hM.2.2)

/-- Theorem 7.4 (`FO+DTC^k` relative to `F` inclusion): `InGFODTCRel F k <= InGDPWkAJumpOn F k`. -/
theorem theorem7_4_foDTCRel_subseteq_dpwkAJump {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) {L : LabeledGraph numSyms -> Prop}
    (hL : InGFODTCRel F k L) : InGDPWkAJumpOn F k L := by
  cases hL with | intro phi hphi =>
    cases theorem7_4_foDTC_alwaysHalts hKS hk phi hphi.1 with | intro M hM =>
      exact Exists.intro M (And.intro hM.1 (And.intro hM.2.2.1
        (fun g hg => (hM.2.2.2 g hg).trans (hphi.2 g hg))))

/-- Theorem 7.4 (Engelfriet-Hoogeboom 2007, p. 23): for every `k`-searchable family `F` (`k >= 1`),
deterministic `k`-head nested-pebble automata extended with head-jumps capture `FO+DTC^k`. -/
theorem theorem7_4_dpwkAJump_eq_foDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    InGDPWkAJumpOn F k L <-> InGFODTCOn F k L :=
  Iff.intro lemma7_1_dpwkAJump_subseteq_foDTC
    (fun hL => theorem7_4_foDTCRel_subseteq_dpwkAJump hKS hk (gFoDTCOn_subseteq_gFoDTCRel hL))

/-- Theorem 7.4 (family-functional variant): on any `k`-searchable family `F` (`k >= 1`),
`InGDPWkAJumpOn F k L <-> InGFODTCRel F k L`. -/
theorem theorem7_4_dpwkAJump_eq_foDTCRel {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    InGDPWkAJumpOn F k L <-> InGFODTCRel F k L :=
  Iff.intro (fun hL => gFoDTCOn_subseteq_gFoDTCRel (lemma7_1_dpwkAJump_subseteq_foDTC hL))
    (theorem7_4_foDTCRel_subseteq_dpwkAJump hKS hk)

/-- Theorem 7.4 (nondeterministic counterpart, p. 23): for every `k`-searchable family `F`
(`k >= 1`), nondeterministic `k`-head nested-pebble automata with head-jumps capture `FO+posTC^k`.
This formalizes the corrected statement `FO+posTC^k`, rectifying the typographical misprint
`FO+posDTC^k` on p. 23 of Engelfriet-Hoogeboom (LMCS 2007). -/
theorem theorem7_4_npwkAJump_eq_foPosTC {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    InGNPWkAJumpOn F k L <-> InGFOposTCOn F k L := by
  constructor
  . exact lemma7_1_npwkAJump_subseteq_foPosTC
  . intro hL
    cases hKS with | intro G hG =>
      cases tk_foPosTC_subseteq_npwkA (kSearchableJumpToolkit G hG hk) hk hL with | intro M hM =>
        exact Exists.intro M hM.2

/-- Theorem 7.4 always-halting normal form: every language in `InGDPWkAJumpOn F k` on a
`k`-searchable family (`k >= 1`) is recognized by an always-halting deterministic automaton. -/
theorem theorem7_4_dpwkAJump_alwaysHalts {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) {L : LabeledGraph numSyms -> Prop}
    (hL : InGDPWkAJumpOn F k L) :
    Exists fun M : GNPWA numSyms k =>
      M.IsDet /\ GAlwaysHaltsOn M F /\ StartIndependentOn M F /\
        forall g, F g -> (GAcceptsAll M g <-> L g) := by
  cases lemma7_1_dpwkAJump_subseteq_foDTC hL with | intro phi hphi =>
    cases theorem7_4_foDTC_alwaysHalts hKS hk phi (gIsDTC_implies_on hphi.1) with | intro M hM =>
      exact Exists.intro M (And.intro hM.1 (And.intro hM.2.1 (And.intro hM.2.2.1
        (fun g hg => (hM.2.2.2 g hg).trans (hphi.2 g hg)))))

/-- Complement closure of `InGDPWkAJumpOn F k` on `k`-searchable families (`k >= 1`). -/
theorem theorem7_4_dpwkAJump_closed_compl {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) {L : LabeledGraph numSyms -> Prop}
    (hL : InGDPWkAJumpOn F k L) : InGDPWkAJumpOn F k (fun g => Not (L g)) :=
  (theorem7_4_dpwkAJump_eq_foDTC hKS hk _).mpr
    (gFoDTCOn_closed_compl ((theorem7_4_dpwkAJump_eq_foDTC hKS hk L).mp hL))

/-- Union closure of `InGDPWkAJumpOn F k` on `k`-searchable families (`k >= 1`). -/
theorem theorem7_4_dpwkAJump_closed_union {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) {L1 L2 : LabeledGraph numSyms -> Prop}
    (h1 : InGDPWkAJumpOn F k L1) (h2 : InGDPWkAJumpOn F k L2) :
    InGDPWkAJumpOn F k (fun g => L1 g \/ L2 g) :=
  (theorem7_4_dpwkAJump_eq_foDTC hKS hk _).mpr
    (gFoDTCOn_closed_union ((theorem7_4_dpwkAJump_eq_foDTC hKS hk L1).mp h1)
      ((theorem7_4_dpwkAJump_eq_foDTC hKS hk L2).mp h2))

/-- Intersection closure of `InGDPWkAJumpOn F k` on `k`-searchable families (`k >= 1`). -/
theorem theorem7_4_dpwkAJump_closed_inter {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) {L1 L2 : LabeledGraph numSyms -> Prop}
    (h1 : InGDPWkAJumpOn F k L1) (h2 : InGDPWkAJumpOn F k L2) :
    InGDPWkAJumpOn F k (fun g => L1 g /\ L2 g) :=
  (theorem7_4_dpwkAJump_eq_foDTC hKS hk _).mpr
    (gFoDTCOn_closed_inter ((theorem7_4_dpwkAJump_eq_foDTC hKS hk L1).mp h1)
      ((theorem7_4_dpwkAJump_eq_foDTC hKS hk L2).mp h2))

/-- Union closure of `InGNPWkAJumpOn F k` on `k`-searchable families (`k >= 1`). -/
theorem theorem7_4_npwkAJump_closed_union {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) {L1 L2 : LabeledGraph numSyms -> Prop}
    (h1 : InGNPWkAJumpOn F k L1) (h2 : InGNPWkAJumpOn F k L2) :
    InGNPWkAJumpOn F k (fun g => L1 g \/ L2 g) :=
  (theorem7_4_npwkAJump_eq_foPosTC hKS hk _).mpr
    (gFoPosTCOn_closed_union ((theorem7_4_npwkAJump_eq_foPosTC hKS hk L1).mp h1)
      ((theorem7_4_npwkAJump_eq_foPosTC hKS hk L2).mp h2))

/-- Intersection closure of `InGNPWkAJumpOn F k` on `k`-searchable families (`k >= 1`). -/
theorem theorem7_4_npwkAJump_closed_inter {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) {L1 L2 : LabeledGraph numSyms -> Prop}
    (h1 : InGNPWkAJumpOn F k L1) (h2 : InGNPWkAJumpOn F k L2) :
    InGNPWkAJumpOn F k (fun g => L1 g /\ L2 g) :=
  (theorem7_4_npwkAJump_eq_foPosTC hKS hk _).mpr
    (gFoPosTCOn_closed_inter ((theorem7_4_npwkAJump_eq_foPosTC hKS hk L1).mp h1)
      ((theorem7_4_npwkAJump_eq_foPosTC hKS hk L2).mp h2))

/-- Zero-black-box positive normal form on `k`-searchable families (`k >= 1`):
`FO+posDTC^k = FO+DTC^k`. -/
theorem theorem7_4_foPosDTC_eq_foDTC {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    InGFOposDTCOn F k L <-> InGFODTCOn F k L :=
  Iff.intro gFoPosDTCOn_subseteq_gFoDTCOn
    (fun hL => lemma7_1_dpwkAJump_subseteq_foPosDTC ((theorem7_4_dpwkAJump_eq_foDTC hKS hk L).mpr hL))

/-- Footnote 7 equivalence (deterministic case, `k`-searchable families): universal-start and
existential-start acceptance without start-node independence coincide with `InGDPWkAJumpOn F k`. -/
theorem theorem7_4_footnote7_det {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    (InGDPWkAJumpAllOn F k L <-> InGDPWkAJumpOn F k L) /\
    (InGDPWkAJumpExistsOn F k L <-> InGDPWkAJumpOn F k L) := by
  constructor
  . constructor
    . intro hL
      exact (theorem7_4_dpwkAJump_eq_foDTC hKS hk L).mpr
        (gFoPosDTCOn_subseteq_gFoDTCOn (lemma7_1_dpwkAJump_all_subseteq_foPosDTC hL))
    . intro hL
      cases hL with | intro M hM => exact Exists.intro M (And.intro hM.1 hM.2.2)
  . constructor
    . intro hL
      exact (theorem7_4_dpwkAJump_eq_foDTC hKS hk L).mpr
        (gFoPosDTCOn_subseteq_gFoDTCOn (lemma7_1_dpwkAJump_exists_subseteq_foPosDTC hL))
    . intro hL
      cases hL with | intro M hM =>
        exact Exists.intro M (And.intro hM.1 fun g hg =>
          (gAcceptsAll_iff_exists_of_startIndep hM.2.1 hg).symm.trans (hM.2.2 g hg))

/-- Footnote 7 equivalence (nondeterministic case, `k`-searchable families): universal-start and
existential-start acceptance without start-node independence coincide with `InGNPWkAJumpOn F k`. -/
theorem theorem7_4_footnote7_ndet {numSyms k : Nat} {F : GraphFamily numSyms}
    (hKS : KSearchableJump F k) (hk : 1 <= k) (L : LabeledGraph numSyms -> Prop) :
    (InGNPWkAJumpAllOn F k L <-> InGNPWkAJumpOn F k L) /\
    (InGNPWkAJumpExistsOn F k L <-> InGNPWkAJumpOn F k L) := by
  constructor
  . constructor
    . intro hL
      exact (theorem7_4_npwkAJump_eq_foPosTC hKS hk L).mpr (lemma7_1_npwkAJump_all_subseteq_foPosTC hL)
    . intro hL
      cases hL with | intro M hM => exact Exists.intro M hM.2
  . constructor
    . intro hL
      exact (theorem7_4_npwkAJump_eq_foPosTC hKS hk L).mpr
        (lemma7_1_npwkAJump_exists_subseteq_foPosTC hL)
    . intro hL
      cases hL with | intro M hM =>
        exact Exists.intro M fun g hg =>
          (gAcceptsAll_iff_exists_of_startIndep hM.1 hg).symm.trans (hM.2 g hg)

/-! ## Section 3: Elementary Zero-Black-Box `L_0` Searchability Converses (pp. 23-24) -/

/-- Lift pebble indices `Fin P` into `Fin (P + 1)` by preserving values, leaving pebble `P` free
as a never-dropped dummy pebble. -/
def relabelZeroLiftPeb {P : Nat} (x : Fin P) : Fin (P + 1) :=
  Fin.mk x.val (Nat.lt_succ_of_lt x.isLt)

/-- The fresh never-dropped dummy pebble `P : Fin (P + 1)`. -/
def relabelZeroDummyPeb (P : Nat) : Fin (P + 1) :=
  Fin.mk P (Nat.lt_succ_self P)

/-- `relabelZeroLiftPeb` is injective. -/
theorem relabelZeroLiftPeb_inj {P : Nat} {x y : Fin P}
    (h : relabelZeroLiftPeb x = relabelZeroLiftPeb y) : x = y :=
  Fin.ext (by have hv := congrArg Fin.val h; exact hv)

/-- Every lifted pebble is distinct from `relabelZeroDummyPeb P`. -/
theorem relabelZeroLiftPeb_ne_dummy {P : Nat} (x : Fin P) :
    Not (relabelZeroLiftPeb x = relabelZeroDummyPeb P) := fun h => by
  have hv := congrArg Fin.val h
  dsimp only [relabelZeroLiftPeb, relabelZeroDummyPeb] at hv
  have := x.isLt
  omega

/-- Rewrite an instruction label so every node-label test behaves as if every node had label `0`,
replacing `.lab _ s` with constant-true/false tests against the never-dropped dummy pebble. -/
def relabelZeroLabel {numSyms k P : Nat} (hk : 1 <= k) :
    GPebLabel numSyms k P -> GPebLabel numSyms k (P + 1)
  | .op o => .op (gMapPebOp relabelZeroLiftPeb o)
  | .posTest (.lab _ s) =>
    if s.val = 0 then .negTest (.peb (Fin.mk 0 hk) (relabelZeroDummyPeb P))
    else .posTest (.peb (Fin.mk 0 hk) (relabelZeroDummyPeb P))
  | .posTest (.inedge i s) => .posTest (.inedge i s)
  | .posTest (.outedge i s) => .posTest (.outedge i s)
  | .posTest (.peb i x) => .posTest (.peb i (relabelZeroLiftPeb x))
  | .negTest (.lab _ s) =>
    if s.val = 0 then .posTest (.peb (Fin.mk 0 hk) (relabelZeroDummyPeb P))
    else .negTest (.peb (Fin.mk 0 hk) (relabelZeroDummyPeb P))
  | .negTest (.inedge i s) => .negTest (.inedge i s)
  | .negTest (.outedge i s) => .negTest (.outedge i s)
  | .negTest (.peb i x) => .negTest (.peb i (relabelZeroLiftPeb x))

/-- Rewrite a single `GPebInstr` using `relabelZeroLabel`. -/
def relabelZeroInstr {numSyms k Q P : Nat} (hk : 1 <= k)
    (ins : GPebInstr numSyms k Q P) : GPebInstr numSyms k Q (P + 1) :=
  GPebInstr.mk ins.src (relabelZeroLabel hk ins.lbl) ins.dst

/-- Automaton transformation simulating `M` on `relabelAllZero g h0` while running on an arbitrary
graph `g` (Section 7, p. 23). -/
def relabelZeroSimAutomaton {numSyms k : Nat} (M : GNPWA numSyms k) (hk : 1 <= k) :
    GNPWA numSyms k where
  numStates := M.numStates
  numPebbles := M.numPebbles + 1
  init := M.init
  acc := M.acc
  instrs := M.instrs.map (relabelZeroInstr hk)

/-- `relabelZeroLabel` maps complementary test labels to complementary test labels. -/
theorem relabelZeroLabel_isComplement {numSyms k P : Nat} (hk : 1 <= k)
    {l1 l2 : GPebLabel numSyms k P} (hc : l1.IsComplement l2) :
    (relabelZeroLabel hk l1).IsComplement (relabelZeroLabel hk l2) := by
  cases l1 with
  | op _ => cases l2 <;> exact False.elim hc
  | posTest t1 =>
    cases l2 with
    | op _ => exact False.elim hc
    | posTest _ => exact False.elim hc
    | negTest t2 =>
      have ht : t1 = t2 := hc
      subst ht
      cases t1 with
      | lab _ s =>
        dsimp only [relabelZeroLabel]
        by_cases hs : s.val = 0
        . simp only [hs, ite_true]; exact rfl
        . simp only [hs, ite_false]; exact rfl
      | inedge _ _ | outedge _ _ | peb _ _ => exact rfl
  | negTest t1 =>
    cases l2 with
    | op _ => exact False.elim hc
    | negTest _ => exact False.elim hc
    | posTest t2 =>
      have ht : t1 = t2 := hc
      subst ht
      cases t1 with
      | lab _ s =>
        dsimp only [relabelZeroLabel]
        by_cases hs : s.val = 0
        . simp only [hs, ite_true]; exact rfl
        . simp only [hs, ite_false]; exact rfl
      | inedge _ _ | outedge _ _ | peb _ _ => exact rfl

/-- `relabelZeroSimAutomaton` preserves `GNPWA.IsDet`. -/
theorem relabelZeroSimAutomaton_isDet {numSyms k : Nat} {M : GNPWA numSyms k}
    (hk : 1 <= k) (hdet : M.IsDet) : (relabelZeroSimAutomaton M hk).IsDet := by
  intro i1 i2 hm1 hm2 hsrc hne
  cases List.mem_map.mp hm1 with | intro a1 ha1 =>
  cases List.mem_map.mp hm2 with | intro a2 ha2 =>
  rw [<- ha1.2, <- ha2.2] at hsrc hne |-
  have hneA : Not (a1 = a2) := fun he => hne (congrArg (relabelZeroInstr hk) he)
  exact relabelZeroLabel_isComplement hk (hdet a1 a2 ha1.1 ha2.1 hsrc hneA)

/-- `relabelZeroSimAutomaton` preserves `GNPWA.NoJumps`. -/
theorem relabelZeroSimAutomaton_noJumps {numSyms k : Nat} {M : GNPWA numSyms k}
    (hk : 1 <= k) (hnj : M.NoJumps) : (relabelZeroSimAutomaton M hk).NoJumps := by
  intro ins hm
  cases List.mem_map.mp hm with | intro a ha =>
  rw [<- ha.2]
  have ha' := hnj a ha.1
  dsimp only [relabelZeroInstr]
  cases hlbl : a.lbl with
  | op o =>
    rw [hlbl] at ha'
    cases o <;> simp [relabelZeroLabel, gMapPebOp, GPebLabel.IsNoJump, GPebOp.IsNoJump] at ha' |-
  | posTest t =>
    cases t with
    | lab _ s =>
      dsimp only [relabelZeroLabel]
      by_cases hs : s.val = 0
      . simp only [hs, ite_true]; trivial
      . simp only [hs, ite_false]; trivial
    | inedge _ _ | outedge _ _ | peb _ _ => trivial
  | negTest t =>
    cases t with
    | lab _ s =>
      dsimp only [relabelZeroLabel]
      by_cases hs : s.val = 0
      . simp only [hs, ite_true]; trivial
      . simp only [hs, ite_false]; trivial
    | inedge _ _ | outedge _ _ | peb _ _ => trivial

/-- Lift a pebble stack of `M` on `relabelAllZero g h0` to `relabelZeroSimAutomaton M hk` on `g`. -/
def relabelZeroLiftStack {numSyms P : Nat} {g : LabeledGraph numSyms} {h0 : 0 < numSyms}
    (alpha : GPebStack (relabelAllZero g h0) P) : GPebStack g (P + 1) :=
  alpha.map fun p => Prod.mk (relabelZeroLiftPeb p.1) p.2

/-- Lift a configuration of `M` on `relabelAllZero g h0` to `relabelZeroSimAutomaton M hk` on `g`. -/
def relabelZeroLiftCfg {numSyms k : Nat} {M : GNPWA numSyms k} {g : LabeledGraph numSyms}
    {h0 : 0 < numSyms} (hk : 1 <= k) (c : GConfig M (relabelAllZero g h0)) :
    GConfig (relabelZeroSimAutomaton M hk) g :=
  GConfig.mk c.state c.heads (relabelZeroLiftStack c.stack)

/-- The dummy pebble never appears on any lifted pebble stack. -/
theorem not_mem_relabelZeroLiftStack_dummy {numSyms P : Nat} {g : LabeledGraph numSyms}
    {h0 : 0 < numSyms} (alpha : GPebStack (relabelAllZero g h0) P) (v : Fin g.numNodes) :
    Not (Membership.mem (relabelZeroLiftStack alpha) (Prod.mk (relabelZeroDummyPeb P) v)) := by
  intro hm
  cases List.mem_map.mp hm with | intro p hp =>
  exact relabelZeroLiftPeb_ne_dummy p.1 (Prod.mk.inj hp.2).1

/-- Membership of a lifted pebble pair in `relabelZeroLiftStack` is equivalent to membership in
the original stack. -/
theorem mem_relabelZeroLiftStack_iff {numSyms P : Nat} {g : LabeledGraph numSyms}
    {h0 : 0 < numSyms} (alpha : GPebStack (relabelAllZero g h0) P)
    (x : Fin P) (v : Fin g.numNodes) :
    Membership.mem (relabelZeroLiftStack alpha) (Prod.mk (relabelZeroLiftPeb x) v) <->
      Membership.mem alpha (Prod.mk x v) := by
  constructor
  . intro hm
    cases List.mem_map.mp hm with | intro p hp =>
    have h1 := relabelZeroLiftPeb_inj (Prod.mk.inj hp.2).1
    have h2 : p.2 = v := (Prod.mk.inj hp.2).2
    cases p with | mk px pw =>
    dsimp only at h1 h2; subst h1; subst h2; exact hp.1
  . intro hm
    exact List.mem_map.mpr (Exists.intro (Prod.mk x v) (And.intro hm rfl))

/-- Key membership in `(relabelZeroLiftStack alpha).map Prod.fst` is equivalent to key membership
in `alpha.map Prod.fst`. -/
theorem mem_fst_relabelZeroLiftStack_iff {numSyms P : Nat} {g : LabeledGraph numSyms}
    {h0 : 0 < numSyms} (alpha : GPebStack (relabelAllZero g h0) P) (x : Fin P) :
    Membership.mem ((relabelZeroLiftStack alpha).map Prod.fst) (relabelZeroLiftPeb x) <->
      Membership.mem (alpha.map Prod.fst) x := by
  constructor
  . intro hm
    cases List.mem_map.mp hm with | intro p hp =>
    cases List.mem_map.mp hp.1 with | intro q hq =>
    have h1 : relabelZeroLiftPeb q.1 = relabelZeroLiftPeb x := by
      rw [<- hp.2, <- hq.2]
    exact List.mem_map.mpr (Exists.intro q (And.intro hq.1 (relabelZeroLiftPeb_inj h1)))
  . intro hm
    cases List.mem_map.mp hm with | intro q hq =>
    refine List.mem_map.mpr (Exists.intro (Prod.mk (relabelZeroLiftPeb q.1) q.2)
      (And.intro (List.mem_map.mpr (Exists.intro q (And.intro hq.1 rfl))) ?_))
    dsimp only; rw [hq.2]

/-- `gStackLookup` commutes with `relabelZeroLiftStack`. -/
theorem gStackLookup_relabelZeroLiftStack {numSyms P : Nat} {g : LabeledGraph numSyms}
    {h0 : 0 < numSyms} :
    forall (alpha : GPebStack (relabelAllZero g h0) P) (x : Fin P),
      gStackLookup (relabelZeroLiftStack alpha) (relabelZeroLiftPeb x) = gStackLookup alpha x
  | [], _ => rfl
  | (y, w) :: rest, x => by
    unfold relabelZeroLiftStack
    simp only [List.map_cons, gStackLookup]
    by_cases hyx : y = x
    . subst hyx; simp only [ite_true]; rfl
    . have hne : Not (relabelZeroLiftPeb y = relabelZeroLiftPeb x) :=
        fun h => hyx (relabelZeroLiftPeb_inj h)
      simp only [hyx, hne, ite_false]
      exact gStackLookup_relabelZeroLiftStack rest x

/-- Forward single-step simulation: any step of `M` on `relabelAllZero g h0` lifts to a step of
`relabelZeroSimAutomaton M hk` on `g`. -/
theorem gStep_relabelZeroSim_fwd {numSyms k : Nat} {M : GNPWA numSyms k}
    {g : LabeledGraph numSyms} {h0 : 0 < numSyms} (hk : 1 <= k)
    {c1 c2 : GConfig M (relabelAllZero g h0)}
    (hst : GStep M (relabelAllZero g h0) c1 c2) :
    GStep (relabelZeroSimAutomaton M hk) g
      (relabelZeroLiftCfg hk c1) (relabelZeroLiftCfg hk c2) := by
  cases hst with | intro ins hi =>
  refine Exists.intro (relabelZeroInstr hk ins)
    (And.intro (List.mem_map.mpr (Exists.intro ins (And.intro hi.1 rfl)))
      (And.intro hi.2.1 (And.intro hi.2.2.1 ?_)))
  have hb := hi.2.2.2
  dsimp only [relabelZeroInstr, relabelZeroLiftCfg] at hb |-
  cases hlbl : ins.lbl with
  | op o =>
    rw [hlbl] at hb
    cases o with
    | stay =>
      simp only [relabelZeroLabel, gMapPebOp]
      exact And.intro hb.1 (congrArg relabelZeroLiftStack hb.2)
    | inmove i s =>
      simp only [relabelZeroLabel, gMapPebOp]
      exact And.intro hb.1 (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
    | outmove i s =>
      simp only [relabelZeroLabel, gMapPebOp]
      exact And.intro hb.1 (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
    | drop i x =>
      simp only [relabelZeroLabel, gMapPebOp]
      refine And.intro (fun hm => hb.1 ((mem_fst_relabelZeroLiftStack_iff c1.stack x).mp hm))
        (And.intro hb.2.1 ?_)
      rw [hb.2.2]; rfl
    | retrieve x =>
      simp only [relabelZeroLabel, gMapPebOp]
      cases hb.2 with | intro w hw =>
      refine And.intro hb.1 (Exists.intro w ?_)
      rw [hw]; rfl
    | jump i x =>
      simp only [relabelZeroLabel, gMapPebOp]
      refine And.intro ?_ (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
      exact (gStackLookup_relabelZeroLiftStack c1.stack x).trans hb.1
  | posTest tst =>
    rw [hlbl] at hb
    cases tst with
    | lab i s =>
      dsimp only [gEvalTest, relabelAllZero, relabelNodes] at hb
      dsimp only [relabelZeroLabel]
      have hs0 : s.val = 0 := (congrArg Fin.val hb.1).symm
      simp only [hs0, ite_true, gEvalTest]
      exact And.intro (not_mem_relabelZeroLiftStack_dummy c1.stack _)
        (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
    | inedge i s =>
      exact And.intro hb.1 (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
    | outedge i s =>
      exact And.intro hb.1 (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
    | peb i x =>
      exact And.intro ((mem_relabelZeroLiftStack_iff c1.stack x (c1.heads i)).mpr hb.1)
        (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
  | negTest tst =>
    rw [hlbl] at hb
    cases tst with
    | lab i s =>
      dsimp only [gEvalTest, relabelAllZero, relabelNodes] at hb
      dsimp only [relabelZeroLabel]
      have hsne : Not (s.val = 0) := fun hs0 => hb.1 (Fin.ext hs0.symm)
      simp only [hsne, ite_false, gEvalTest]
      exact And.intro (not_mem_relabelZeroLiftStack_dummy c1.stack _)
        (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
    | inedge i s =>
      exact And.intro hb.1 (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
    | outedge i s =>
      exact And.intro hb.1 (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))
    | peb i x =>
      exact And.intro (fun hm => hb.1 ((mem_relabelZeroLiftStack_iff c1.stack x (c1.heads i)).mp hm))
        (And.intro hb.2.1 (congrArg relabelZeroLiftStack hb.2.2))

/-- Backward single-step simulation: any step of `relabelZeroSimAutomaton M hk` from a lifted
configuration corresponds to a step of `M` on `relabelAllZero g h0`. -/
theorem gStep_relabelZeroSim_bwd {numSyms k : Nat} {M : GNPWA numSyms k}
    {g : LabeledGraph numSyms} {h0 : 0 < numSyms} (hk : 1 <= k)
    {c1 : GConfig M (relabelAllZero g h0)} {c2' : GConfig (relabelZeroSimAutomaton M hk) g}
    (hst : GStep (relabelZeroSimAutomaton M hk) g (relabelZeroLiftCfg hk c1) c2') :
    Exists fun c2 : GConfig M (relabelAllZero g h0) =>
      GStep M (relabelAllZero g h0) c1 c2 := by
  cases hst with | intro ins' hi =>
  cases List.mem_map.mp hi.1 with | intro ins hins =>
  rw [<- hins.2] at hi
  have hb := hi.2.2.2
  dsimp only [relabelZeroInstr, relabelZeroLiftCfg] at hi hb
  cases hlbl : ins.lbl with
  | op o =>
    rw [hlbl] at hb
    cases o with
    | stay =>
      simp only [relabelZeroLabel, gMapPebOp] at hb
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]; exact And.intro hb.1 rfl
    | inmove i s =>
      simp only [relabelZeroLabel, gMapPebOp] at hb
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]; exact And.intro hb.1 (And.intro hb.2.1 rfl)
    | outmove i s =>
      simp only [relabelZeroLabel, gMapPebOp] at hb
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]; exact And.intro hb.1 (And.intro hb.2.1 rfl)
    | drop i x =>
      simp only [relabelZeroLabel, gMapPebOp] at hb
      refine Exists.intro (GConfig.mk ins.dst c2'.heads (Prod.mk x (c1.heads i) :: c1.stack))
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]
      exact And.intro (fun hm => hb.1 ((mem_fst_relabelZeroLiftStack_iff c1.stack x).mpr hm))
        (And.intro hb.2.1 rfl)
    | retrieve x =>
      simp only [relabelZeroLabel, gMapPebOp] at hb
      cases hb.2 with | intro w hw =>
      cases hst1 : c1.stack with
      | nil => rw [hst1] at hw; cases hw
      | cons p rest =>
        rw [hst1] at hw
        unfold relabelZeroLiftStack at hw
        simp only [List.map_cons] at hw
        have hhd := (List.cons.inj hw).1
        have hpx : p.1 = x := relabelZeroLiftPeb_inj (Prod.mk.inj hhd).1
        cases p with | mk px pw =>
        dsimp only at hpx
        subst hpx
        refine Exists.intro (GConfig.mk ins.dst c2'.heads rest)
          (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
        rw [hlbl]; exact And.intro hb.1 (Exists.intro pw hst1)
    | jump i x =>
      simp only [relabelZeroLabel, gMapPebOp] at hb
      have hlu := gStackLookup_relabelZeroLiftStack c1.stack x
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]; exact And.intro (hlu.symm.trans hb.1) (And.intro hb.2.1 rfl)
  | posTest tst =>
    rw [hlbl] at hb
    cases tst with
    | lab i s =>
      dsimp only [relabelZeroLabel] at hb
      by_cases hs : s.val = 0
      . refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
          (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
        rw [hlbl]
        simp only [hs, ite_true] at hb
        exact And.intro (Fin.ext hs.symm) (And.intro hb.2.1 rfl)
      . simp only [hs, ite_false, gEvalTest] at hb
        exact False.elim (not_mem_relabelZeroLiftStack_dummy c1.stack _ hb.1)
    | inedge i s =>
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]; exact And.intro hb.1 (And.intro hb.2.1 rfl)
    | outedge i s =>
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]; exact And.intro hb.1 (And.intro hb.2.1 rfl)
    | peb i x =>
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]
      exact And.intro ((mem_relabelZeroLiftStack_iff c1.stack x (c1.heads i)).mp hb.1)
        (And.intro hb.2.1 rfl)
  | negTest tst =>
    rw [hlbl] at hb
    cases tst with
    | lab i s =>
      dsimp only [relabelZeroLabel] at hb
      by_cases hs : s.val = 0
      . simp only [hs, ite_true, gEvalTest] at hb
        exact False.elim (not_mem_relabelZeroLiftStack_dummy c1.stack _ hb.1)
      . refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
          (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
        rw [hlbl]
        simp only [hs, ite_false] at hb
        exact And.intro (fun he => hs (congrArg Fin.val he).symm) (And.intro hb.2.1 rfl)
    | inedge i s =>
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]; exact And.intro hb.1 (And.intro hb.2.1 rfl)
    | outedge i s =>
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]; exact And.intro hb.1 (And.intro hb.2.1 rfl)
    | peb i x =>
      refine Exists.intro (GConfig.mk ins.dst c2'.heads c1.stack)
        (Exists.intro ins (And.intro hins.1 (And.intro hi.2.1 (And.intro rfl ?_))))
      rw [hlbl]
      exact And.intro (fun hm => hb.1 ((mem_relabelZeroLiftStack_iff c1.stack x (c1.heads i)).mpr hm))
        (And.intro hb.2.1 rfl)

/-- Cast a configuration of `M` from `g` to `relabelNodes g f` (same underlying node type). -/
def castGConfigRelabel {numSyms k : Nat} {M : GNPWA numSyms k}
    {g : LabeledGraph numSyms} (f : Fin g.numNodes -> Fin numSyms)
    (c : GConfig M g) : GConfig M (relabelNodes g f) :=
  GConfig.mk c.state c.heads c.stack

/-- Uncast a configuration of `M` from `relabelNodes g f` back to `g`. -/
def uncastGConfigRelabel {numSyms k : Nat} {M : GNPWA numSyms k}
    {g : LabeledGraph numSyms} {f : Fin g.numNodes -> Fin numSyms}
    (c : GConfig M (relabelNodes g f)) : GConfig M g :=
  GConfig.mk c.state c.heads c.stack

/-- `gStackLookup` is invariant under `relabelNodes`. -/
theorem gStackLookup_relabelNodes {numSyms P : Nat} {g : LabeledGraph numSyms}
    (f : Fin g.numNodes -> Fin numSyms) :
    forall (alpha : GPebStack g P) (x : Fin P),
      gStackLookup (g := relabelNodes g f) alpha x = gStackLookup (g := g) alpha x
  | [], _ => rfl
  | (y, w) :: rest, x => by
    simp only [gStackLookup]
    by_cases hyx : y = x
    . subst hyx; simp only [ite_true]; rfl
    . simp only [hyx, ite_false]; exact gStackLookup_relabelNodes f rest x

/-- Single-step locality under `relabelOne`: changing the label of an unvisited node `w` leaves
`GStepInstr` invariant whenever no head of `c1` sits on `w`. -/
theorem gStepInstr_relabelOne_iff {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (w : Fin g.numNodes) (sym : Fin numSyms)
    (ins : GPebInstr numSyms k M.numStates M.numPebbles) {c1 c2 : GConfig M g}
    (havoid : forall i : Fin k, Not (c1.heads i = w)) :
    GStepInstr M g ins c1 c2 <->
      GStepInstr M (relabelOne g w sym) ins
        (castGConfigRelabel _ c1) (castGConfigRelabel _ c2) := by
  unfold GStepInstr castGConfigRelabel
  cases ins.lbl with
  | op o =>
    cases o with
    | stay | inmove _ _ | outmove _ _ | drop _ _ | retrieve _ => exact Iff.rfl
    | jump i x =>
      dsimp only [relabelOne]
      rw [gStackLookup_relabelNodes]
      exact Iff.rfl
  | posTest tst =>
    cases tst with
    | lab i s =>
      dsimp only [gEvalTest, relabelOne, relabelNodes]
      simp only [havoid i, ite_false]
    | inedge _ _ | outedge _ _ | peb _ _ => exact Iff.rfl
  | negTest tst =>
    cases tst with
    | lab i s =>
      dsimp only [gEvalTest, relabelOne, relabelNodes]
      simp only [havoid i, ite_false]
    | inedge _ _ | outedge _ _ | peb _ _ => exact Iff.rfl

/-- Single-step locality for `GStep` under `relabelOne`. -/
theorem gStep_relabelOne_iff {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (w : Fin g.numNodes) (sym : Fin numSyms)
    {c1 c2 : GConfig M g} (havoid : forall i : Fin k, Not (c1.heads i = w)) :
    GStep M g c1 c2 <->
      GStep M (relabelOne g w sym) (castGConfigRelabel _ c1) (castGConfigRelabel _ c2) := by
  unfold GStep
  constructor
  . intro h; cases h with | intro ins hi =>
    exact Exists.intro ins (And.intro hi.1 ((gStepInstr_relabelOne_iff M g w sym ins havoid).mp hi.2))
  . intro h; cases h with | intro ins hi =>
    exact Exists.intro ins (And.intro hi.1 ((gStepInstr_relabelOne_iff M g w sym ins havoid).mpr hi.2))

/-- Multi-step locality for `GReach` under `relabelOne`: a run whose reachable configurations never
place any head on `w` executes identically on `relabelOne g w sym`. -/
theorem gReach_relabelOne {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (w : Fin g.numNodes) (sym : Fin numSyms)
    {c1 c2 : GConfig M g} (hr : GReach M g c1 c2)
    (havoid : forall c, GReach M g c1 c -> forall i : Fin k, Not (c.heads i = w)) :
    GReach M (relabelOne g w sym) (castGConfigRelabel _ c1) (castGConfigRelabel _ c2) := by
  induction hr with
  | refl _ => exact RTC.refl _
  | step hst _ ih =>
    exact RTC.step ((gStep_relabelOne_iff M g w sym (havoid _ (RTC.refl _))).mp hst)
      (ih fun c hc => havoid c (RTC.step hst hc))

/-- Acceptance locality under `relabelOne`: if `M` accepts `g` from `u` without any reachable
configuration from `u` placing a head on `w`, then `M` also accepts `relabelOne g w sym` from `u`. -/
theorem gAcceptsFrom_relabelOne {numSyms k : Nat} (M : GNPWA numSyms k)
    (g : LabeledGraph numSyms) (u w : Fin g.numNodes) (sym : Fin numSyms)
    (hacc : GAcceptsFrom M g u)
    (havoid : forall c, GReach M g (gInitConfig M g u) c -> forall i : Fin k, Not (c.heads i = w)) :
    GAcceptsFrom M (relabelOne g w sym) u := by
  cases hacc with | intro c hc =>
  refine Exists.intro (castGConfigRelabel _ c)
    (And.intro (gReach_relabelOne M g w sym hc.1 havoid) (And.intro ?_ hc.2.2))
  intro c' hst'
  exact hc.2.1 (uncastGConfigRelabel c')
    ((gStep_relabelOne_iff M g w sym (havoid c hc.1)).mpr hst')

/-- Core `L_0`-to-guide lemma (Section 7, p. 23): any deterministic, start-independent `GNPWA`
recognizing `gLangL0` on a node-label-insensitive family `F` (`2 <= numSyms`, `1 <= k`) turns via
`relabelZeroSimAutomaton` into a guide for `F` (requiring zero extra halting hypothesis). -/
theorem relabelZeroSimAutomaton_isGuideOn {numSyms k : Nat} {F : GraphFamily numSyms}
    (hins : NodeLabelInsensitive F) (h2 : 2 <= numSyms) (hk : 1 <= k)
    {M : GNPWA numSyms k} (hdet : M.IsDet) (hind : StartIndependentOn M F)
    (hL0 : forall g, F g -> (GAcceptsAll M g <-> gLangL0 (by omega) g)) :
    IsGuideOn (relabelZeroSimAutomaton M hk) F := by
  have h0 : 0 < numSyms := by omega
  have h1 : 1 < numSyms := by omega
  refine And.intro (relabelZeroSimAutomaton_isDet hk hdet) ?_
  intro g hg u
  let g0 : LabeledGraph numSyms := relabelAllZero g h0
  have hg0 : F g0 := hins g (fun _ => Fin.mk 0 h0) hg
  have hacc0 : GAcceptsFrom M g0 u := (hL0 g0 hg0).mpr (fun _ => rfl) u
  constructor
  . cases hacc0 with | intro cAcc hcAcc =>
    refine Exists.intro (relabelZeroLiftCfg hk cAcc) (And.intro ?_ ?_)
    . exact RTC.map (relabelZeroLiftCfg hk) (fun _ _ h => gStep_relabelZeroSim_fwd hk h) hcAcc.1
    . intro c' hst'
      cases gStep_relabelZeroSim_bwd hk hst' with | intro cNext hcNext =>
        exact hcAcc.2.1 cNext hcNext
  . intro w
    apply Classical.byContradiction
    intro hnoVisit
    have havoid : forall c, GReach M g0 (gInitConfig M g0 u) c ->
        forall i : Fin k, Not (c.heads i = w) := by
      intro c hc i hi
      exact hnoVisit (Exists.intro (relabelZeroLiftCfg hk c)
        (And.intro (RTC.map (relabelZeroLiftCfg hk) (fun _ _ h => gStep_relabelZeroSim_fwd hk h) hc)
          (Exists.intro i hi)))
    let sym1 : Fin numSyms := Fin.mk 1 h1
    let w0 : Fin (relabelAllZero g h0).numNodes := w
    have hacc1u : GAcceptsFrom M (relabelOne (relabelAllZero g h0) w0 sym1) u :=
      gAcceptsFrom_relabelOne M (relabelAllZero g h0) u w0 sym1 hacc0 havoid
    have hg1 : F (relabelOne (relabelAllZero g h0) w0 sym1) :=
      hins (relabelAllZero g h0) _ hg0
    have hacc1All : GAcceptsAll M (relabelOne (relabelAllZero g h0) w0 sym1) :=
      fun u' => hind _ hg1 u u' hacc1u
    have hl01 : gLangL0 h0 (relabelOne (relabelAllZero g h0) w0 sym1) := (hL0 _ hg1).mp hacc1All
    have hwEq := hl01 w0
    dsimp only [relabelOne, relabelNodes, sym1] at hwEq
    have hite : (if w0 = w0 then Fin.mk 1 h1 else (relabelAllZero g h0).nodeLabel w0) = Fin.mk 1 h1 := by
      simp
    rw [hite] at hwEq
    have hv := congrArg Fin.val hwEq
    dsimp only at hv
    omega

/-- Theorem 7.4 converse (Section 7, pp. 23-24): for every node-label-insensitive family `F` over
`numSyms >= 2` and `k >= 1`, `k`-searchability is equivalent both to `L_0 in DPW_k A` (with jumps)
and to the full characterization `DPW_k A = FO+DTC^k`. -/
theorem theorem7_4_converse_kSearchableJump {numSyms k : Nat} {F : GraphFamily numSyms}
    (hins : NodeLabelInsensitive F) (h2 : 2 <= numSyms) (hk : 1 <= k) :
    (KSearchableJump F k <-> InGDPWkAJumpOn F k (gLangL0 (by omega))) /\
    (KSearchableJump F k <->
      (forall L : LabeledGraph numSyms -> Prop, InGDPWkAJumpOn F k L <-> InGFODTCOn F k L)) := by
  have h0 : 0 < numSyms := by omega
  have hL0FO : InGFODTCOn F k (gLangL0 h0) :=
    Exists.intro (formulaL0 k h0)
      (And.intro (formulaL0_spec k h0).2.1.1 (fun g _ => (formulaL0_spec k h0).2.2 g))
  have hPart1 : KSearchableJump F k <-> InGDPWkAJumpOn F k (gLangL0 h0) := by
    constructor
    . intro hKS
      exact (theorem7_4_dpwkAJump_eq_foDTC hKS hk (gLangL0 h0)).mpr hL0FO
    . intro hM
      cases hM with | intro M hM =>
        exact Exists.intro (relabelZeroSimAutomaton M hk)
          (relabelZeroSimAutomaton_isGuideOn hins h2 hk hM.1 hM.2.1 hM.2.2)
  refine And.intro hPart1 (Iff.intro (fun hKS => theorem7_4_dpwkAJump_eq_foDTC hKS hk) ?_)
  intro heq
  exact hPart1.mpr ((heq (gLangL0 h0)).mpr hL0FO)

/-- Searchability converse for Theorem 7.3 (Section 7, pp. 23-24, `NoJumps`, `k = 1`): for every
node-label-insensitive family `F` over `numSyms >= 2`, `Searchable F` is equivalent both to
`L_0 in DPW_1 A` (without jumps) and to `DPW_1 A = FO+DTC^1`. -/
theorem theorem7_4_converse_searchable {numSyms : Nat} {F : GraphFamily numSyms}
    (hins : NodeLabelInsensitive F) (h2 : 2 <= numSyms) :
    (Searchable F <-> InGDPWkAOn F 1 (gLangL0 (by omega))) /\
    (Searchable F <->
      (forall L : LabeledGraph numSyms -> Prop, InGDPWkAOn F 1 L <-> InGFODTCOn F 1 L)) := by
  have h0 : 0 < numSyms := by omega
  have hL0FO : InGFODTCOn F 1 (gLangL0 h0) :=
    Exists.intro (formulaL0 1 h0)
      (And.intro (formulaL0_spec 1 h0).2.1.1 (fun g _ => (formulaL0_spec 1 h0).2.2 g))
  have hPart1 : Searchable F <-> InGDPWkAOn F 1 (gLangL0 h0) := by
    constructor
    . intro hS
      exact (theorem7_3_dpwkA_eq_foDTC hS (Nat.le_refl 1) (gLangL0 h0)).mpr hL0FO
    . intro hM
      cases hM with | intro M hM =>
        exact Exists.intro (relabelZeroSimAutomaton M (Nat.le_refl 1))
          (And.intro (relabelZeroSimAutomaton_noJumps (Nat.le_refl 1) hM.2.1)
            (relabelZeroSimAutomaton_isGuideOn hins h2 (Nat.le_refl 1) hM.1 hM.2.2.1 hM.2.2.2))
  refine And.intro hPart1 (Iff.intro (fun hS => theorem7_3_dpwkA_eq_foDTC hS (Nat.le_refl 1)) ?_)
  intro heq
  exact hPart1.mpr ((heq (gLangL0 h0)).mpr hL0FO)

/-! ## Section 4: Concrete Negative Controls (NC1: Blind 0-Pebble Cycle Failure, NC2: Start-Dependence) -/

/-- Directed `n`-cycle graph over `Fin numSyms` (`0 < numSyms`, `0 < n`), with `0`-labeled forward
edges `u -> (u + 1) % n` and arbitrary node labeling `lbl`. -/
def cycleGraph (numSyms n : Nat) (h0 : 0 < numSyms) (hn : 0 < n)
    (lbl : Fin n -> Fin numSyms) : LabeledGraph numSyms where
  numNodes := n
  numNodes_pos := hn
  nodeLabel := lbl
  outEdge := fun s u =>
    if s.val = 0 then some (Fin.mk ((u.val + 1) % n) (Nat.mod_lt _ hn)) else none
  inEdge := fun s v =>
    if s.val = 0 then some (Fin.mk ((v.val + n - 1) % n) (Nat.mod_lt _ hn)) else none
  out_in_iff := by
    intro s u v
    by_cases hs : s.val = 0
    . simp only [hs, ite_true, Option.some.injEq]
      constructor
      . intro h
        exact Fin.ext ((mod_succ_iff_pred u.isLt v.isLt).mp (congrArg Fin.val h))
      . intro h
        exact Fin.ext ((mod_succ_iff_pred u.isLt v.isLt).mpr (congrArg Fin.val h))
    . simp only [hs, ite_false]
      exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  weaklyConnected := by
    let s0 : Fin numSyms := Fin.mk 0 h0
    let outF : Fin numSyms -> Fin n -> Option (Fin n) := fun s u =>
      if s.val = 0 then some (Fin.mk ((u.val + 1) % n) (Nat.mod_lt _ hn)) else none
    have hstep : forall (r : Nat) (hrlt : r + 1 < n),
        outF s0 (Fin.mk r (by omega)) = some (Fin.mk (r + 1) hrlt) := by
      intro r hrlt
      dsimp only [outF, s0]
      simp only [ite_true, Option.some.injEq]
      exact Fin.ext (Nat.mod_eq_of_lt hrlt)
    have hfrom0 : forall (r : Nat) (hrlt : r < n),
        RTC (fun x y => Exists fun s : Fin numSyms => outF s x = some y \/ outF s y = some x)
          (Fin.mk 0 hn) (Fin.mk r hrlt) := by
      intro r
      induction r with
      | zero => intro _; exact RTC.refl _
      | succ r' ih =>
        intro hrlt
        exact RTC.trans (ih (by omega))
          (RTC.of_rel (Exists.intro s0 (Or.inl (hstep r' hrlt))))
    have hsym : forall {x y : Fin n},
        RTC (fun a b => Exists fun s : Fin numSyms => outF s a = some b \/ outF s b = some a) x y ->
        RTC (fun a b => Exists fun s : Fin numSyms => outF s a = some b \/ outF s b = some a) y x := by
      intro x y hr
      induction hr with
      | refl _ => exact RTC.refl _
      | step h _ ih =>
        cases h with | intro s hs =>
          exact RTC.trans ih (RTC.of_rel (Exists.intro s (Or.symm hs)))
    intro u v
    exact RTC.trans (hsym (hfrom0 u.val u.isLt)) (hfrom0 v.val v.isLt)

/-- Family of all node-labeled directed `n`-cycles over `Fin numSyms`. -/
def IsCycleFamily (numSyms n : Nat) (h0 : 0 < numSyms) (hn : 0 < n) : GraphFamily numSyms :=
  fun g => Exists fun lbl : Fin n -> Fin numSyms => g = cycleGraph numSyms n h0 hn lbl

/-- Cyclic shift `v -> (v + d) % n` on `Fin n`. -/
def cycleShift {n : Nat} (hn : 0 < n) (d : Nat) (v : Fin n) : Fin n :=
  Fin.mk ((v.val + d) % n) (Nat.mod_lt _ hn)

/-- `cycleShift` commutes with forward cyclic increment `(u + 1) % n`. -/
theorem cycleShift_succ {n : Nat} (hn : 0 < n) (d : Nat) (u : Fin n) :
    cycleShift hn d (Fin.mk ((u.val + 1) % n) (Nat.mod_lt _ hn)) =
      Fin.mk (((cycleShift hn d u).val + 1) % n) (Nat.mod_lt _ hn) := by
  apply Fin.ext
  dsimp only [cycleShift]
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

/-- `cycleShift` commutes with backward cyclic decrement `(v + n - 1) % n`. -/
theorem cycleShift_pred {n : Nat} (hn : 0 < n) (d : Nat) (v : Fin n) :
    cycleShift hn d (Fin.mk ((v.val + n - 1) % n) (Nat.mod_lt _ hn)) =
      Fin.mk (((cycleShift hn d v).val + n - 1) % n) (Nat.mod_lt _ hn) := by
  apply Fin.ext
  dsimp only [cycleShift]
  have h1 : v.val + n - 1 = v.val + (n - 1) := by omega
  have h2 : (v.val + d) % n + n - 1 = (v.val + d) % n + (n - 1) := by omega
  rw [h1, h2, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

/-- `cycleShift hn (n - d % n)` is a left inverse to `cycleShift hn d`. -/
theorem cycleShift_inv {n : Nat} (hn : 0 < n) (d : Nat) (v : Fin n) :
    cycleShift hn (n - d % n) (cycleShift hn d v) = v := by
  apply Fin.ext
  dsimp only [cycleShift]
  rw [Nat.mod_add_mod]
  have hdm : d % n < n := Nat.mod_lt d hn
  have hdiv := Nat.div_add_mod d n
  have hsum : v.val + d + (n - d % n) = v.val + (d / n + 1) * n := by
    have : d = n * (d / n) + d % n := hdiv.symm
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (d / n) n]
    omega
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]

/-- Shift every head of a configuration on the all-zero `n`-cycle by `d` (with empty stack). -/
def cycleShiftCfg {numSyms k n : Nat} {h0 : 0 < numSyms} {hn : 0 < n} {M : GNPWA numSyms k}
    (d : Nat) (c : GConfig M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0))) :
    GConfig M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0)) :=
  GConfig.mk c.state (fun i => cycleShift hn d (c.heads i)) []

/-- Any `0`-pebble configuration has an empty pebble stack. -/
theorem stack_eq_nil_of_zero_pebbles {numSyms k : Nat} {M : GNPWA numSyms k}
    (hp0 : M.numPebbles = 0) {g : LabeledGraph numSyms} (c : GConfig M g) : c.stack = [] := by
  cases hs : c.stack with
  | nil => rfl
  | cons p _ =>
    exfalso
    have := p.1.isLt
    omega

/-- Shift equivariance of single steps for any `0`-pebble automaton on the all-zero `n`-cycle. -/
theorem gStep_cycleShift_zeroPeb {numSyms k n : Nat} {h0 : 0 < numSyms} {hn : 0 < n}
    {M : GNPWA numSyms k} (hp0 : M.numPebbles = 0) (d : Nat)
    {c1 c2 : GConfig M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0))}
    (hst : GStep M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0)) c1 c2) :
    GStep M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0))
      (cycleShiftCfg d c1) (cycleShiftCfg d c2) := by
  cases hst with | intro ins hi =>
  refine Exists.intro ins (And.intro hi.1 (And.intro hi.2.1 (And.intro hi.2.2.1 ?_)))
  have hb := hi.2.2.2
  dsimp only [cycleShiftCfg]
  cases hlbl : ins.lbl with
  | op o =>
    rw [hlbl] at hb
    cases o with
    | stay =>
      exact And.intro (funext fun i => congrArg (cycleShift hn d) (congrFun hb.1 i)) rfl
    | inmove i s =>
      refine And.intro ?_ (And.intro (fun h hne => congrArg (cycleShift hn d) (hb.2.1 h hne)) rfl)
      have hin := hb.1
      dsimp only [cycleGraph] at hin |-
      by_cases hs : s.val = 0
      . simp only [hs, ite_true, Option.some.injEq] at hin |-
        rw [<- hin]
        exact (cycleShift_pred hn d (c1.heads i)).symm
      . simp only [hs, ite_false] at hin
        cases hin
    | outmove i s =>
      refine And.intro ?_ (And.intro (fun h hne => congrArg (cycleShift hn d) (hb.2.1 h hne)) rfl)
      have hout := hb.1
      dsimp only [cycleGraph] at hout |-
      by_cases hs : s.val = 0
      . simp only [hs, ite_true, Option.some.injEq] at hout |-
        rw [<- hout]
        exact (cycleShift_succ hn d (c1.heads i)).symm
      . simp only [hs, ite_false] at hout
        cases hout
    | drop _ x => exfalso; have := x.isLt; omega
    | retrieve x => exfalso; have := x.isLt; omega
    | jump _ x => exfalso; have := x.isLt; omega
  | posTest tst =>
    rw [hlbl] at hb
    refine And.intro ?_ (And.intro (funext fun i => congrArg (cycleShift hn d) (congrFun hb.2.1 i)) rfl)
    cases tst with
    | lab i s => exact hb.1
    | inedge i s =>
      have hin := hb.1
      dsimp only [gEvalTest, cycleGraph] at hin |-
      by_cases hs : s.val = 0
      . simp only [hs, ite_true, Option.isSome_some]
      . simp only [hs, ite_false] at hin |-; exact hin
    | outedge i s =>
      have hout := hb.1
      dsimp only [gEvalTest, cycleGraph] at hout |-
      by_cases hs : s.val = 0
      . simp only [hs, ite_true, Option.isSome_some]
      . simp only [hs, ite_false] at hout |-; exact hout
    | peb _ x => exfalso; have := x.isLt; omega
  | negTest tst =>
    rw [hlbl] at hb
    refine And.intro ?_ (And.intro (funext fun i => congrArg (cycleShift hn d) (congrFun hb.2.1 i)) rfl)
    cases tst with
    | lab i s => exact hb.1
    | inedge i s =>
      intro htr
      apply hb.1
      dsimp only [gEvalTest, cycleGraph] at htr |-
      by_cases hs : s.val = 0
      . simp only [hs, ite_true, Option.isSome_some]
      . simp only [hs, ite_false] at htr |-; exact htr
    | outedge i s =>
      intro htr
      apply hb.1
      dsimp only [gEvalTest, cycleGraph] at htr |-
      by_cases hs : s.val = 0
      . simp only [hs, ite_true, Option.isSome_some]
      . simp only [hs, ite_false] at htr |-; exact htr
    | peb _ x => exfalso; have := x.isLt; omega

/-- Shift equivariance of halting configurations for `0`-pebble automata on the all-zero `n`-cycle. -/
theorem gIsHalting_cycleShift_zeroPeb {numSyms k n : Nat} {h0 : 0 < numSyms} {hn : 0 < n}
    {M : GNPWA numSyms k} (hp0 : M.numPebbles = 0) (d : Nat)
    {c : GConfig M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0))}
    (hh : GIsHalting M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0)) c) :
    GIsHalting M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0)) (cycleShiftCfg d c) := by
  intro c' hst'
  have hback := gStep_cycleShift_zeroPeb hp0 (n - d % n) hst'
  have hinv : cycleShiftCfg (n - d % n) (cycleShiftCfg d c) = c := by
    cases c with | mk cs ch cst =>
      have hnil : cst = [] := stack_eq_nil_of_zero_pebbles hp0 (GConfig.mk cs ch cst)
      subst hnil
      dsimp only [cycleShiftCfg]
      congr 1
      funext i
      exact cycleShift_inv hn d (ch i)
  rw [hinv] at hback
  exact hh _ hback

/-- Shift equivariance of `gDetNext` for deterministic `0`-pebble automata on the all-zero `n`-cycle. -/
theorem gDetNext_cycleShift_zeroPeb {numSyms k n : Nat} {h0 : 0 < numSyms} {hn : 0 < n}
    {M : GNPWA numSyms k} (hdet : M.IsDet) (hp0 : M.numPebbles = 0) (d : Nat)
    (c : GConfig M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0))) :
    gDetNext M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0)) (cycleShiftCfg d c) =
      cycleShiftCfg d (gDetNext M (cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0)) c) := by
  let g0 := cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0)
  cases Classical.em (GIsHalting M g0 c) with
  | inl hh =>
    rw [gDetNext_of_halting M g0 (gIsHalting_cycleShift_zeroPeb hp0 d hh),
      gDetNext_of_halting M g0 hh]
  | inr hnh =>
    have hex : Exists fun c' => GStep M g0 c c' :=
      Classical.byContradiction fun hno => hnh fun x hx => hno (Exists.intro x hx)
    cases hex with | intro c' hc' =>
      rw [gDetNext_of_step hdet g0 (gStep_cycleShift_zeroPeb hp0 d hc'),
        gDetNext_of_step hdet g0 hc']

/-- Filtering out a member of a list strictly decreases its length. -/
theorem length_filter_ne_lt {alpha : Type} [DecidableEq alpha] :
    forall (xs : List alpha) (a : alpha),
      Membership.mem xs a -> (xs.filter (fun y => !(decide (y = a)))).length < xs.length
  | [], _, hm => by cases hm
  | x :: rest, a, hm => by
    simp only [List.filter_cons]
    by_cases hxa : x = a
    . subst hxa
      simp only [decide_true, Bool.not_true]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    . have hmRest : Membership.mem rest a := by
        cases List.mem_cons.mp hm with
        | inl he => exact absurd he.symm hxa
        | inr hr => exact hr
      simp only [hxa, decide_false, Bool.not_false, List.length_cons]
      exact Nat.succ_lt_succ (length_filter_ne_lt rest a hmRest)

/-- Any duplicate-free list covered by `xs` has length at most `xs.length`. -/
theorem nodup_length_le_of_subset {alpha : Type} [DecidableEq alpha] :
    forall (L xs : List alpha), L.Nodup ->
      (forall x, Membership.mem L x -> Membership.mem xs x) -> L.length <= xs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, xs, hnd, hsub => by
    have hnc := List.nodup_cons.mp hnd
    let xs' := xs.filter (fun y => !(decide (y = a)))
    have hlt : xs'.length < xs.length := length_filter_ne_lt xs a (hsub a (List.Mem.head _))
    have hsub' : forall x, Membership.mem rest x -> Membership.mem xs' x := by
      intro x hx
      refine List.mem_filter.mpr (And.intro (hsub x (List.Mem.tail _ hx)) ?_)
      have hne : Not (x = a) := fun he => by subst he; exact hnc.1 hx
      simp only [hne, decide_false, Bool.not_false]
    have hih := nodup_length_le_of_subset rest xs' hnc.2 hsub'
    simp only [List.length_cons]
    omega

/-- Any list of elements of `Fin n` of length `< n` misses at least one element of `Fin n`. -/
theorem exists_not_mem_fin_of_length_lt (n : Nat) (xs : List (Fin n)) (hlt : xs.length < n) :
    Exists fun w : Fin n => Not (Membership.mem xs w) := by
  apply Classical.byContradiction
  intro hno
  have hall : forall x : Fin n, Membership.mem (List.finRange n) x -> Membership.mem xs x := by
    intro x _
    exact Classical.byContradiction fun hnm => hno (Exists.intro x hnm)
  have hle := nodup_length_le_of_subset (List.finRange n) xs (List.nodup_finRange n) hall
  rw [List.length_finRange] at hle
  omega

/-- Negative Control 1 (blind `0`-pebble cycle failure): every `0`-pebble `1`-head `S`-state
deterministic graph-walking automaton with `S < n` fails to recognize `gLangL0` on the directed
`n`-cycle family (`numSyms >= 2`). -/
theorem blind0Pebble_fails_L0_on_cycle {numSyms n : Nat} (h2 : 2 <= numSyms) (hn : 0 < n)
    (M : GNPWA numSyms 1) (hdet : M.IsDet) (hp0 : M.numPebbles = 0) (hS : M.numStates < n)
    (hind : StartIndependentOn M (IsCycleFamily numSyms n (by omega) hn)) :
    Not (forall g, IsCycleFamily numSyms n (by omega) hn g ->
      (GAcceptsAll M g <-> gLangL0 (by omega) g)) := by
  have h0 : 0 < numSyms := by omega
  have h1 : 1 < numSyms := by omega
  intro hrec
  let g0 : LabeledGraph numSyms := cycleGraph numSyms n h0 hn (fun _ => Fin.mk 0 h0)
  have hg0 : IsCycleFamily numSyms n h0 hn g0 := Exists.intro (fun _ => Fin.mk 0 h0) rfl
  let u0 : Fin n := Fin.mk 0 hn
  let hHead : Fin 1 := Fin.mk 0 (Nat.zero_lt_one)
  have hacc0 : GAcceptsFrom M g0 u0 := (hrec g0 hg0).mpr (fun _ => rfl) u0
  have hhalt : Exists fun c : GConfig M g0 =>
      GReach M g0 (gInitConfig M g0 u0) c /\ GIsHalting M g0 c := by
    cases hacc0 with | intro c hc => exact Exists.intro c (And.intro hc.1 hc.2.1)
  let T := guideHaltTime hdet g0 u0 hhalt
  have hTspec := guideHaltTime_spec hdet g0 u0 hhalt
  have hTltS : T < M.numStates := by
    apply Classical.byContradiction
    intro hnotLt
    have hSleT : M.numStates <= T := Nat.le_of_not_lt hnotLt
    cases nat_seq_fin_pigeonhole (fun t => (guideRun M g0 u0 t).state) with | intro i hi =>
    cases hi with | intro j hij =>
    let a : Fin n := (guideRun M g0 u0 i).heads hHead
    let b : Fin n := (guideRun M g0 u0 j).heads hHead
    cases mod_exists_offset b.isLt a.isLt with | intro d hd =>
    have hshift0 : cycleShiftCfg d (guideRun M g0 u0 j) = guideRun M g0 u0 i := by
      cases hci : guideRun M g0 u0 i with | mk si hi' sti =>
      cases hcj : guideRun M g0 u0 j with | mk sj hj' stj =>
      have hstEq : sj = si := by
        have := hij.2.2; rw [hci, hcj] at this; exact this.symm
      have hnilI : sti = [] := stack_eq_nil_of_zero_pebbles hp0 (GConfig.mk si hi' sti)
      subst hnilI
      dsimp only [cycleShiftCfg]
      rw [hstEq]
      congr 1
      funext r
      rw [fin1_eq_zero r]
      apply Fin.ext
      dsimp only [cycleShift]
      have haEq : hi' hHead = a := by dsimp only [a]; rw [hci]
      have hbEq : hj' hHead = b := by dsimp only [b]; rw [hcj]
      rw [haEq, hbEq]
      exact hd.2
    have hshiftM : forall m : Nat,
        cycleShiftCfg d (guideRun M g0 u0 (j + m)) = guideRun M g0 u0 (i + m) := by
      intro m
      induction m with
      | zero => simp only [Nat.add_zero]; exact hshift0
      | succ m' ih =>
        have e1 : j + (m' + 1) = (j + m') + 1 := by omega
        have e2 : i + (m' + 1) = (i + m') + 1 := by omega
        rw [e1, e2]
        dsimp only [guideRun]
        rw [<- ih, <- gDetNext_cycleShift_zeroPeb hdet hp0 d]
    have hTm : j + (T - j) = T := by omega
    have hhaltShift : GIsHalting M g0 (guideRun M g0 u0 (i + (T - j))) := by
      rw [<- hshiftM (T - j), hTm]
      exact gIsHalting_cycleShift_zeroPeb hp0 d hTspec.1
    exact hTspec.2 (i + (T - j)) (by omega) hhaltShift
  let visited : List (Fin n) :=
    (List.range (T + 1)).map (fun t => (guideRun M g0 u0 t).heads hHead)
  have hvisLen : visited.length < n := by
    have hlen : visited.length = T + 1 :=
      (List.length_map (fun t => (guideRun M g0 u0 t).heads hHead)).trans List.length_range
    omega
  cases exists_not_mem_fin_of_length_lt n visited hvisLen with | intro w hwNot =>
  have hnotAt : forall t : Nat, Not ((guideRun M g0 u0 t).heads hHead = w) := by
    intro t ht
    cases Nat.lt_or_ge t (T + 1) with
    | inl hlt =>
      exact hwNot (List.mem_map.mpr (Exists.intro t (And.intro (List.mem_range.mpr hlt) ht)))
    | inr hge =>
      have heq := guideRun_halting_eq M g0 u0 hTspec.1 t (by omega)
      rw [heq] at ht
      exact hwNot (List.mem_map.mpr
        (Exists.intro T (And.intro (List.mem_range.mpr (Nat.lt_succ_self T)) ht)))
  have havoid : forall c, GReach M g0 (gInitConfig M g0 u0) c ->
      forall i : Fin 1, Not (c.heads i = w) := by
    intro c hc i
    cases guideRun_of_gReach hdet g0 u0 hc with | intro t ht =>
    rw [<- ht, fin1_eq_zero i]
    exact hnotAt t
  let sym1 : Fin numSyms := Fin.mk 1 h1
  let w0 : Fin g0.numNodes := w
  have hacc1u : GAcceptsFrom M (relabelOne g0 w0 sym1) u0 :=
    gAcceptsFrom_relabelOne M g0 u0 w0 sym1 hacc0 havoid
  have hg1 : IsCycleFamily numSyms n h0 hn (relabelOne g0 w0 sym1) :=
    Exists.intro (fun v => if v = w then sym1 else Fin.mk 0 h0) rfl
  have hacc1All : GAcceptsAll M (relabelOne g0 w0 sym1) := fun u' => hind _ hg1 u0 u' hacc1u
  have hl01 : gLangL0 h0 (relabelOne g0 w0 sym1) := (hrec _ hg1).mp hacc1All
  have hwEq := hl01 w0
  dsimp only [relabelOne, relabelNodes, sym1] at hwEq
  have hite : (if w0 = w0 then Fin.mk 1 h1 else g0.nodeLabel w0) = Fin.mk 1 h1 := by
    simp
  rw [hite] at hwEq
  have hv := congrArg Fin.val hwEq
  dsimp only at hv
  omega

/-- Concrete corollary of NC1: no `2`-state `0`-pebble `1`-head deterministic automaton can
recognize `gLangL0` on the binary-labeled directed `5`-cycle family. -/
theorem blind0Pebble_2state_fails_5cycle_L0 (M : GNPWA 2 1) (hdet : M.IsDet)
    (hp0 : M.numPebbles = 0) (hS : M.numStates = 2)
    (hind : StartIndependentOn M (IsCycleFamily 2 5 (by decide) (by decide))) :
    Not (forall g, IsCycleFamily 2 5 (by decide) (by decide) g ->
      (GAcceptsAll M g <-> gLangL0 (by decide) g)) :=
  blind0Pebble_fails_L0_on_cycle (Nat.le_refl 2) (by decide) M hdet hp0 (by omega) hind

/-- Concrete `2`-node labeled graph for NC2: directed `2`-cycle with node `0` labeled `0` and
node `1` labeled `1`. -/
def nc2Graph : LabeledGraph 2 :=
  cycleGraph 2 2 (by decide) (by decide) (fun v => Fin.mk v.val v.isLt)

/-- Concrete `2`-state `0`-pebble `1`-head `NoJumps` deterministic automaton for NC2: accepts
immediately in state `1` iff the initial node has label `0`, and halts non-accepting otherwise. -/
def nc2Aut : GNPWA 2 1 where
  numStates := 2
  numPebbles := 0
  init := Fin.mk 0 (by decide)
  acc := fun q => decide (q.val = 1)
  instrs := [GPebInstr.mk (Fin.mk 0 (by decide))
    (.posTest (.lab (Fin.mk 0 (by decide)) (Fin.mk 0 (by decide)))) (Fin.mk 1 (by decide))]

/-- Negative Control 2 (start-node dependence witness, illustrating Footnote 7): `nc2Aut` is a
deterministic `NoJumps` `1`-head `0`-pebble automaton that accepts `nc2Graph` from node `0`
(`GAcceptsExists`) yet rejects from node `1` (`Not GAcceptsAll`). -/
theorem startDependent_witness :
    nc2Aut.IsDet /\ nc2Aut.NoJumps /\ GAcceptsExists nc2Aut nc2Graph /\
      Not (GAcceptsAll nc2Aut nc2Graph) := by
  let q0 : Fin 2 := Fin.mk 0 (by decide)
  let q1 : Fin 2 := Fin.mk 1 (by decide)
  let h0 : Fin 1 := Fin.mk 0 (by decide)
  let s0 : Fin 2 := Fin.mk 0 (by decide)
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . intro i1 i2 hm1 hm2 _ hne
    exact absurd ((List.mem_singleton.mp hm1).trans (List.mem_singleton.mp hm2).symm) hne
  . intro ins hm
    rw [List.mem_singleton.mp hm]
    trivial
  . refine Exists.intro q0 (Exists.intro (GConfig.mk q1 (constTuple 1 q0) []) (And.intro ?_ ?_))
    . refine RTC.of_rel (Exists.intro (GPebInstr.mk q0 (.posTest (.lab h0 s0)) q1)
        (And.intro (List.Mem.head _) (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl))))))
    . refine And.intro ?_ (And.intro rfl rfl)
      intro c' hst
      cases hst with | intro ins hi =>
      rw [List.mem_singleton.mp hi.1] at hi
      have hv := congrArg Fin.val hi.2.1
      dsimp only [q0, q1] at hv
      omega
  . intro hall
    cases hall q1 with | intro c hc =>
    have hhaltInit : GIsHalting nc2Aut nc2Graph (gInitConfig nc2Aut nc2Graph q1) := by
      intro c' hst
      cases hst with | intro ins hi =>
      rw [List.mem_singleton.mp hi.1] at hi
      have hlab := hi.2.2.2.1
      dsimp only [gEvalTest, gInitConfig, constTuple, nc2Graph, cycleGraph] at hlab
      have hv := congrArg Fin.val hlab
      dsimp only [q1, s0] at hv
      omega
    cases hc.1 with
    | refl _ =>
      have haccF := hc.2.2.2
      dsimp only [gInitConfig, nc2Aut] at haccF
      cases haccF
    | step hst _ => exact hhaltInit _ hst

end PNP.EngelfrietH07GraphCharacterizationTheorem
