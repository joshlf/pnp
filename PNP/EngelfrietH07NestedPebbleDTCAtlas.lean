/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EngelfrietH07TreeAndLogicCore
import PNP.EngelfrietH07PebbleBlockCore
import PNP.EngelfrietH07LogicToPebbleCore
import PNP.EngelfrietH07StratificationCore
import PNP.EngelfrietH07PebbleToLogicCore

/-!
# Nested-Pebble Automata Capture FO+DTC (Engelfriet-Hoogeboom 2007, Sections 2-5 Atlas)

This capstone module provides the unified, standalone, zero-Mathlib, zero-black-box atlas for
Sections 2-5 (ranked trees and monadic strings) of:
- Joost Engelfriet and Hendrik Jan Hoogeboom, *"Automata with Nested Pebbles Capture First-Order
  Logic with Transitive Closure"*, *Logical Methods in Computer Science* (LMCS), Vol. 3(2:3),
  pp. 1-27 (2007), `doi:10.2168/LMCS-3(2:3)2007`.

## Contents

1. **Main Characterization Theorems (Section 5, pp. 14-15):**
   - `theorem5_3_dpwkA_eq_foDTC`: For every ranked alphabet `A` and `k >= 1`,
     `DPW_k A = FO+DTC^k`.
   - `corollary5_4_dpwkA_alwaysHalts` and `corollary5_4_dpwkA_alwaysHalts_of_automaton`: Every
     deterministic `k`-head nested-pebble automaton (`k >= 1`) admits an equivalent always-halting
     deterministic automaton, transferring Boolean closure (complement, union, intersection) from
     `FO+DTC^k` to `DPW_k A`.
   - `theorem5_5_npwkA_subseteq_foTC`: For `k >= 1`, `NPW_k A <= FO+TC^k`.
   - `corollary5_6_npwkA_eq_foPosTC`: For `k >= 1`, `NPW_k A = FO+posTC^k`, together with positive
     Boolean closure (union, intersection) and the inclusion chain
     `FO <= FO+DTC^1 = DPW_1 A <= FO+posTC^1 = NPW_1 A <= FO+TC^1`.
2. **Positive Normal Form and Local-Logic Equivalences (Zero Black Boxes):**
   - `foPosDTC_eq_foDTC`: Direct Gradel-McColm (1995) positive normal form
     `FO+posDTC^k = FO+DTC^k` (`k >= 1`), proved without external assumptions from Lemma 4.1 and
     positive Lemma 5.2.
   - `lfoPosDTC_eq_dpwkA`, `lfoDTC_eq_dpwkA`, `lfoPosTC_eq_npwkA`, and `lfoTC_eq_foTC`:
     Elimination of the ancestor predicate `anc`, showing that every `DPW_k A` language is
     definable by a local (`IsLocal`) positive NNF `FO+posDTC^k` sentence and every `NPW_k A`
     language is definable by a local positive NNF `FO+posTC^k` sentence.
3. **Monadic-String Corollaries (Sections 2 and 5):**
   - Transport of Theorem 5.3, Corollary 5.4 (always-halting normal form and Boolean closure),
     Theorem 5.5, Corollary 5.6, and `FO+posDTC^k = FO+DTC^k` to string languages
     `List (Fin m) -> Prop` via the `stringToTree` / `treeToString` bijection over
     `stringAlphabet m`.
4. **Unified Capstone (`EngelfrietH07Atlas` / `engelfriet07_atlas`):**
   - Zero-assumption certificate bundling Lemma 4.1, Lemma 5.1, Lemma 5.2, Theorem 5.3,
     Corollary 5.4, Theorem 5.5, Corollary 5.6, positive/local normal forms, monadic-string
     corollaries, concrete paper examples (Examples 2.1 and 3.2), the `maxRank = 0` aliased-`tc`
     edge-case witness, and all three concrete negative controls (Sipser omission of `z' != v`,
     non-functional Sipser miss, and naive accepting-state instruction deletion alongside both
     nondeterministic and deterministic guarded normalizers).
-/

set_option autoImplicit false

open PNP.EngelfrietH07TreeAndLogicCore
open PNP.EngelfrietH07PebbleBlockCore
open PNP.EngelfrietH07LogicToPebbleCore
open PNP.EngelfrietH07StratificationCore
open PNP.EngelfrietH07PebbleToLogicCore

namespace PNP.EngelfrietH07NestedPebbleDTCAtlas

/-! ## Section 1: Main Characterization Theorems (Section 5, pp. 14-15) -/

/-- Theorem 5.3 (Engelfriet-Hoogeboom 2007, p. 14): for every ranked alphabet `A` and `k >= 1`,
deterministic `k`-head tree-walking automata with nested pebbles capture `FO+DTC^k`, i.e.,
`DPW_k A = FO+DTC^k`. -/
theorem theorem5_3_dpwkA_eq_foDTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InDPWkA A k L <-> InFODTC A k L :=
  Iff.intro (lemma5_2_dpwkA_subseteq_foDTC hk) (lemma4_1_foDTC_subseteq_dpwkA hk)

/-- Corollary 5.4 (language form, p. 14): every tree language in `DPW_k A` (`k >= 1`) is accepted
by a deterministic `k`-head nested-pebble automaton that always halts on every input tree with all
heads at the root and an empty pebble stack. -/
theorem corollary5_4_dpwkA_alwaysHalts {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InDPWkA A k L) :
    Exists fun M : NPWA A k =>
      M.IsDet /\ AlwaysHalts M /\ forall t : RankedTree A, Accepts M t <-> L t := by
  cases lemma5_2_dpwkA_subseteq_foDTC hk hL with
  | intro phi hphi =>
    cases lemma4_1_foDTC_alwaysHalts hk phi hphi.1 with
    | intro M hM =>
      exact Exists.intro M (And.intro hM.1 (And.intro hM.2.1 (fun t => (hM.2.2 t).trans (hphi.2 t))))

/-- Corollary 5.4 (automaton form, p. 14): for every deterministic `k`-head tree-walking automaton
with nested pebbles (`k >= 1`), there exists an equivalent deterministic automaton that always
halts. -/
theorem corollary5_4_dpwkA_alwaysHalts_of_automaton {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (M : NPWA A k) (hdet : M.IsDet) :
    Exists fun M' : NPWA A k =>
      M'.IsDet /\ AlwaysHalts M' /\ forall t : RankedTree A, Accepts M' t <-> Accepts M t :=
  corollary5_4_dpwkA_alwaysHalts hk (Exists.intro M (And.intro hdet (fun _ => Iff.rfl)))

/-- `FO+DTC^k` is closed under complement. -/
theorem foDTC_closed_compl {A : RankedAlphabet} {k : Nat} {L : RankedTree A -> Prop}
    (hL : InFODTC A k L) : InFODTC A k (fun t => Not (L t)) := by
  cases hL with
  | intro phi hphi =>
    exact Exists.intro (.neg phi) (And.intro hphi.1 (fun t => not_congr (hphi.2 t)))

/-- `FO+DTC^k` is closed under finite union. -/
theorem foDTC_closed_union {A : RankedAlphabet} {k : Nat} {L1 L2 : RankedTree A -> Prop}
    (h1 : InFODTC A k L1) (h2 : InFODTC A k L2) : InFODTC A k (fun t => L1 t \/ L2 t) := by
  cases h1 with
  | intro phi1 hp1 =>
    cases h2 with
    | intro phi2 hp2 =>
      exact Exists.intro (.disj phi1 phi2)
        (And.intro (And.intro hp1.1 hp2.1) (fun t => or_congr (hp1.2 t) (hp2.2 t)))

/-- `FO+DTC^k` is closed under finite intersection. -/
theorem foDTC_closed_inter {A : RankedAlphabet} {k : Nat} {L1 L2 : RankedTree A -> Prop}
    (h1 : InFODTC A k L1) (h2 : InFODTC A k L2) : InFODTC A k (fun t => L1 t /\ L2 t) := by
  cases h1 with
  | intro phi1 hp1 =>
    cases h2 with
    | intro phi2 hp2 =>
      exact Exists.intro (.conj phi1 phi2)
        (And.intro (And.intro hp1.1 hp2.1) (fun t => and_congr (hp1.2 t) (hp2.2 t)))

/-- Closure of `DPW_k A` (`k >= 1`) under complement (Section 5, p. 14), transferred from
`FO+DTC^k` via Theorem 5.3. -/
theorem corollary5_4_dpwkA_closed_compl {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InDPWkA A k L) :
    InDPWkA A k (fun t => Not (L t)) :=
  (theorem5_3_dpwkA_eq_foDTC hk _).mpr (foDTC_closed_compl ((theorem5_3_dpwkA_eq_foDTC hk L).mp hL))

/-- Closure of `DPW_k A` (`k >= 1`) under union (Section 5, p. 14), transferred from `FO+DTC^k`
via Theorem 5.3. -/
theorem corollary5_4_dpwkA_closed_union {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L1 L2 : RankedTree A -> Prop} (h1 : InDPWkA A k L1) (h2 : InDPWkA A k L2) :
    InDPWkA A k (fun t => L1 t \/ L2 t) :=
  (theorem5_3_dpwkA_eq_foDTC hk _).mpr
    (foDTC_closed_union ((theorem5_3_dpwkA_eq_foDTC hk L1).mp h1)
      ((theorem5_3_dpwkA_eq_foDTC hk L2).mp h2))

/-- Closure of `DPW_k A` (`k >= 1`) under intersection (Section 5, p. 14), transferred from
`FO+DTC^k` via Theorem 5.3. -/
theorem corollary5_4_dpwkA_closed_inter {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L1 L2 : RankedTree A -> Prop} (h1 : InDPWkA A k L1) (h2 : InDPWkA A k L2) :
    InDPWkA A k (fun t => L1 t /\ L2 t) :=
  (theorem5_3_dpwkA_eq_foDTC hk _).mpr
    (foDTC_closed_inter ((theorem5_3_dpwkA_eq_foDTC hk L1).mp h1)
      ((theorem5_3_dpwkA_eq_foDTC hk L2).mp h2))

/-- Theorem 5.5 (Engelfriet-Hoogeboom 2007, p. 14): for every ranked alphabet `A` and `k >= 1`,
every tree language accepted by a nondeterministic `k`-head nested-pebble automaton is definable
in `FO+TC^k`, i.e., `NPW_k A <= FO+TC^k`. -/
theorem theorem5_5_npwkA_subseteq_foTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L : RankedTree A -> Prop} (hL : InNPWkA A k L) :
    InFOTC A k L :=
  lemma5_2_npwkA_subseteq_foTC hk hL

/-- Corollary 5.6 (Engelfriet-Hoogeboom 2007, p. 14): for every ranked alphabet `A` and `k >= 1`,
nondeterministic `k`-head tree-walking automata with nested pebbles capture positive `FO+TC^k`,
i.e., `NPW_k A = FO+posTC^k`. -/
theorem corollary5_6_npwkA_eq_foPosTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InNPWkA A k L <-> InFOposTC A k L :=
  Iff.intro (lemma5_2_npwkA_subseteq_foPosTC hk) (foPosTC_subseteq_npwkA hk)

/-- `FO+posTC^k` is closed under union. -/
theorem foPosTC_closed_union {A : RankedAlphabet} {k : Nat} {L1 L2 : RankedTree A -> Prop}
    (h1 : InFOposTC A k L1) (h2 : InFOposTC A k L2) :
    InFOposTC A k (fun t => L1 t \/ L2 t) := by
  cases h1 with
  | intro phi1 hp1 =>
    cases h2 with
    | intro phi2 hp2 =>
      exact Exists.intro (.disj phi1 phi2)
        (And.intro (And.intro hp1.1 hp2.1) (fun t => or_congr (hp1.2 t) (hp2.2 t)))

/-- `FO+posTC^k` is closed under intersection. -/
theorem foPosTC_closed_inter {A : RankedAlphabet} {k : Nat} {L1 L2 : RankedTree A -> Prop}
    (h1 : InFOposTC A k L1) (h2 : InFOposTC A k L2) :
    InFOposTC A k (fun t => L1 t /\ L2 t) := by
  cases h1 with
  | intro phi1 hp1 =>
    cases h2 with
    | intro phi2 hp2 =>
      exact Exists.intro (.conj phi1 phi2)
        (And.intro (And.intro hp1.1 hp2.1) (fun t => and_congr (hp1.2 t) (hp2.2 t)))

/-- Closure of `NPW_k A` (`k >= 1`) under union via Corollary 5.6. -/
theorem npwkA_closed_union {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L1 L2 : RankedTree A -> Prop} (h1 : InNPWkA A k L1) (h2 : InNPWkA A k L2) :
    InNPWkA A k (fun t => L1 t \/ L2 t) :=
  (corollary5_6_npwkA_eq_foPosTC hk _).mpr
    (foPosTC_closed_union ((corollary5_6_npwkA_eq_foPosTC hk L1).mp h1)
      ((corollary5_6_npwkA_eq_foPosTC hk L2).mp h2))

/-- Closure of `NPW_k A` (`k >= 1`) under intersection via Corollary 5.6. -/
theorem npwkA_closed_inter {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    {L1 L2 : RankedTree A -> Prop} (h1 : InNPWkA A k L1) (h2 : InNPWkA A k L2) :
    InNPWkA A k (fun t => L1 t /\ L2 t) :=
  (corollary5_6_npwkA_eq_foPosTC hk _).mpr
    (foPosTC_closed_inter ((corollary5_6_npwkA_eq_foPosTC hk L1).mp h1)
      ((corollary5_6_npwkA_eq_foPosTC hk L2).mp h2))

/-- Every deterministic nested-pebble automaton language is a nondeterministic one:
`DPW_k A <= NPW_k A`. -/
theorem dpwkA_subseteq_npwkA {A : RankedAlphabet} {k : Nat} {L : RankedTree A -> Prop}
    (hL : InDPWkA A k L) : InNPWkA A k L := by
  cases hL with
  | intro M hM => exact Exists.intro M hM.2

/-- Every `FO+posDTC^k` language belongs to `FO+posTC^k`. -/
theorem foPosDTC_subseteq_foPosTC {A : RankedAlphabet} {k : Nat} {L : RankedTree A -> Prop}
    (hL : InFOposDTC A k L) : InFOposTC A k L := by
  cases hL with
  | intro phi hphi => exact Exists.intro phi (And.intro hphi.1.2 hphi.2)

/-- Every `FO+posTC^k` language belongs to `FO+TC^k`. -/
theorem foPosTC_subseteq_foTC {A : RankedAlphabet} {k : Nat} {L : RankedTree A -> Prop}
    (hL : InFOposTC A k L) : InFOTC A k L := by
  cases hL with
  | intro phi hphi => exact Exists.intro phi hphi.2

/-- Every pure first-order formula (`IsFO`) satisfies `IsDTC` and `IsPosTC pol` for both polarities. -/
theorem isFO_implies_isDTC_and_isPosTC {A : RankedAlphabet} {k : Nat} :
    forall {n : Nat} (phi : Formula A k n),
      IsFO phi -> IsDTC phi /\ forall pol : Bool, IsPosTC pol phi
  | _, .ff, _ | _, .tt, _ | _, .lab _ _, _
  | _, .edg _ _ _, _ | _, .anc _ _, _ | _, .eq _ _, _ =>
    And.intro trivial (fun _ => trivial)
  | _, .neg phi, h =>
    let ih := isFO_implies_isDTC_and_isPosTC phi h
    And.intro ih.1 (fun pol => ih.2 (!pol))
  | _, .conj phi psi, h =>
    let ih1 := isFO_implies_isDTC_and_isPosTC phi h.1
    let ih2 := isFO_implies_isDTC_and_isPosTC psi h.2
    And.intro (And.intro ih1.1 ih2.1) (fun pol => And.intro (ih1.2 pol) (ih2.2 pol))
  | _, .disj phi psi, h =>
    let ih1 := isFO_implies_isDTC_and_isPosTC phi h.1
    let ih2 := isFO_implies_isDTC_and_isPosTC psi h.2
    And.intro (And.intro ih1.1 ih2.1) (fun pol => And.intro (ih1.2 pol) (ih2.2 pol))
  | _, .ex phi, h | _, .all phi, h =>
    let ih := isFO_implies_isDTC_and_isPosTC phi h
    And.intro ih.1 ih.2
  | _, .tc _ _ _, h => False.elim h

/-- Inclusion chain for single-head tree languages (Section 6 diagram):
`LFO <= FO <= FO+DTC^1 = DPW_1 A <= FO+posTC^1 = NPW_1 A <= FO+TC^1`. -/
theorem singleHead_inclusion_chain {A : RankedAlphabet} (L : RankedTree A -> Prop) :
    (InLFO A L -> InFO A L) /\
    (InFO A L -> InFODTC A 1 L) /\
    (InFODTC A 1 L -> InDPWkA A 1 L) /\
    (InDPWkA A 1 L -> InNPWkA A 1 L) /\
    (InNPWkA A 1 L -> InFOposTC A 1 L) /\
    (InFOposTC A 1 L -> InFOTC A 1 L) := by
  refine And.intro ?_ (And.intro ?_ (And.intro (lemma4_1_foDTC_subseteq_dpwkA (Nat.le_refl 1))
    (And.intro dpwkA_subseteq_npwkA
      (And.intro (lemma5_2_npwkA_subseteq_foPosTC (Nat.le_refl 1)) foPosTC_subseteq_foTC))))
  . intro hL; cases hL with | intro phi hphi => exact Exists.intro phi (And.intro hphi.1.1 hphi.2)
  . intro hL; cases hL with | intro phi hphi =>
      exact Exists.intro phi (And.intro (isFO_implies_isDTC_and_isPosTC phi hphi.1).1 hphi.2)

/-! ## Section 2: Direct Zero-Black-Box Corollaries (Positive Normal Form and Local Logic) -/

/-- Direct zero-black-box Gradel-McColm (1995) positive normal form for deterministic transitive
closure on ranked trees (Section 5, p. 14): `FO+posDTC^k = FO+DTC^k` for all `k >= 1`, proved by
routing `FO+DTC^k -> DPW_k A` (Lemma 4.1) and `DPW_k A -> FO+posDTC^k` (positive Lemma 5.2). -/
theorem foPosDTC_eq_foDTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InFOposDTC A k L <-> InFODTC A k L := by
  constructor
  . intro hL
    cases hL with
    | intro phi hphi => exact Exists.intro phi (And.intro hphi.1.1 hphi.2)
  . intro hL
    exact lemma5_2_dpwkA_subseteq_foPosDTC hk (lemma4_1_foDTC_subseteq_dpwkA hk hL)

/-- Positive deterministic characterization: `DPW_k A = FO+posDTC^k` for all `k >= 1`. -/
theorem dpwkA_eq_foPosDTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InDPWkA A k L <-> InFOposDTC A k L :=
  (theorem5_3_dpwkA_eq_foDTC hk L).trans (foPosDTC_eq_foDTC hk L).symm

/-- Local deterministic transitive closure language class `LFO+DTC^k` (no `anc` atom). -/
def InLFODTC (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A k 0 =>
    IsLocal phi /\ IsDTC phi /\ forall t : RankedTree A, FormulaLang phi t <-> L t

/-- Local positive deterministic transitive closure language class `LFO+posDTC^k` (no `anc` atom). -/
def InLFOposDTC (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A k 0 =>
    IsLocal phi /\ IsPosDTC phi /\ forall t : RankedTree A, FormulaLang phi t <-> L t

/-- Local positive transitive closure language class `LFO+posTC^k` (no `anc` atom). -/
def InLFOposTC (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A k 0 =>
    IsLocal phi /\ IsPosTC true phi /\ forall t : RankedTree A, FormulaLang phi t <-> L t

/-- Local general transitive closure language class `LFO+TC^k` (no `anc` atom). -/
def InLFOTC (A : RankedAlphabet) (k : Nat) (L : RankedTree A -> Prop) : Prop :=
  Exists fun phi : Formula A k 0 =>
    IsLocal phi /\ forall t : RankedTree A, FormulaLang phi t <-> L t

/-- Ancestor elimination for `FO+DTC^k` (Section 2, p. 5): `LFO+DTC^k = FO+DTC^k` for `k >= 1`. -/
theorem lfoDTC_eq_foDTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InLFODTC A k L <-> InFODTC A k L := by
  constructor
  . intro hL
    cases hL with
    | intro phi hphi => exact Exists.intro phi (And.intro hphi.2.1 hphi.2.2)
  . intro hL
    cases hL with
    | intro phi hphi =>
      have helim := elimAnc_spec hk phi
      exact Exists.intro (elimAnc hk phi)
        (And.intro helim.1 (And.intro (helim.2.1 hphi.1)
          (fun t => (helim.2.2 t emptyEnv).trans (hphi.2 t))))

/-- Ancestor elimination for `FO+TC^k` (Section 2, p. 5): `LFO+TC^k = FO+TC^k` for `k >= 1`. -/
theorem lfoTC_eq_foTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InLFOTC A k L <-> InFOTC A k L := by
  constructor
  . intro hL
    cases hL with
    | intro phi hphi => exact Exists.intro phi hphi.2
  . intro hL
    cases hL with
    | intro phi hphi =>
      have helim := elimAnc_spec hk phi
      exact Exists.intro (elimAnc hk phi)
        (And.intro helim.1 (fun t => (helim.2.2 t emptyEnv).trans (hphi t)))

/-- Local positive deterministic equivalence: `LFO+posDTC^k = DPW_k A` for `k >= 1`. -/
theorem lfoPosDTC_eq_dpwkA {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InLFOposDTC A k L <-> InDPWkA A k L := by
  constructor
  . intro hL
    cases hL with
    | intro phi hphi =>
      exact lemma4_1_foDTC_subseteq_dpwkA hk (Exists.intro phi (And.intro hphi.2.1.1 hphi.2.2))
  . intro hL
    cases lemma5_2_dpwkA_subseteq_foPosDTC_local hk hL with
    | intro phi hphi =>
      exact Exists.intro phi (And.intro hphi.1 (And.intro hphi.2.1 hphi.2.2.2))

/-- Local deterministic equivalence: `LFO+DTC^k = DPW_k A` for `k >= 1`. -/
theorem lfoDTC_eq_dpwkA {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InLFODTC A k L <-> InDPWkA A k L :=
  (lfoDTC_eq_foDTC hk L).trans (theorem5_3_dpwkA_eq_foDTC hk L).symm

/-- Local positive nondeterministic equivalence: `LFO+posTC^k = NPW_k A` for `k >= 1`. -/
theorem lfoPosTC_eq_npwkA {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InLFOposTC A k L <-> InNPWkA A k L := by
  constructor
  . intro hL
    cases hL with
    | intro phi hphi =>
      exact foPosTC_subseteq_npwkA hk (Exists.intro phi (And.intro hphi.2.1 hphi.2.2))
  . intro hL
    cases lemma5_2_npwkA_subseteq_foPosTC_local hk hL with
    | intro phi hphi =>
      exact Exists.intro phi (And.intro hphi.1 (And.intro hphi.2.1 hphi.2.2.2))

/-- Ancestor elimination for positive `FO+posTC^k`: `LFO+posTC^k = FO+posTC^k` for `k >= 1`. -/
theorem lfoPosTC_eq_foPosTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InLFOposTC A k L <-> InFOposTC A k L :=
  (lfoPosTC_eq_npwkA hk L).trans (corollary5_6_npwkA_eq_foPosTC hk L)

/-- Strongest local positive NNF characterization for `DPW_k A` (`k >= 1`): every deterministic
nested-pebble tree language is defined by a local, positive-DTC, NNF sentence. -/
theorem dpwkA_iff_local_nnf_posDTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InDPWkA A k L <->
      Exists fun phi : Formula A k 0 =>
        IsLocal phi /\ IsPosDTC phi /\ IsNNFPosTC phi /\ forall t, FormulaLang phi t <-> L t := by
  constructor
  . exact lemma5_2_dpwkA_subseteq_foPosDTC_local hk
  . intro h
    cases h with
    | intro phi hphi =>
      exact lemma4_1_foDTC_subseteq_dpwkA hk
        (Exists.intro phi (And.intro hphi.2.1.1 hphi.2.2.2))

/-- Strongest local positive NNF characterization for `NPW_k A` (`k >= 1`): every nondeterministic
nested-pebble tree language is defined by a local, positive-TC, NNF sentence. -/
theorem npwkA_iff_local_nnf_posTC {A : RankedAlphabet} {k : Nat} (hk : 1 <= k)
    (L : RankedTree A -> Prop) :
    InNPWkA A k L <->
      Exists fun phi : Formula A k 0 =>
        IsLocal phi /\ IsPosTC true phi /\ IsNNFPosTC phi /\ forall t, FormulaLang phi t <-> L t := by
  constructor
  . exact lemma5_2_npwkA_subseteq_foPosTC_local hk
  . intro h
    cases h with
    | intro phi hphi =>
      exact foPosTC_subseteq_npwkA hk (Exists.intro phi (And.intro hphi.2.1 hphi.2.2.2))

/-! ## Section 3: Monadic-String Corollaries (Sections 2 and 5) -/

/-- Lift a string language `L : List (Fin m) -> Prop` to the corresponding monadic tree language
over `stringAlphabet m` via `treeToString`. -/
def stringLangAsTree {m : Nat} (L : List (Fin m) -> Prop) :
    RankedTree (stringAlphabet m) -> Prop :=
  fun t => L (treeToString t)

/-- `stringLangAsTree L` agrees with `L` on every encoded string `stringToTree w`. -/
theorem stringLangAsTree_stringToTree {m : Nat} (L : List (Fin m) -> Prop) (w : List (Fin m)) :
    stringLangAsTree L (stringToTree w) <-> L w := by
  unfold stringLangAsTree
  rw [treeToString_stringToTree w]

/-- Predicate equivalence transport between monadic trees and strings via the `stringToTree` /
`treeToString` bijection. -/
theorem forall_string_iff_forall_monadicTree {m : Nat}
    (P : RankedTree (stringAlphabet m) -> Prop) (L : List (Fin m) -> Prop) :
    (forall w : List (Fin m), P (stringToTree w) <-> L w) <->
      (forall t : RankedTree (stringAlphabet m), P t <-> stringLangAsTree L t) := by
  constructor
  . intro h t
    have ht := h (treeToString t)
    rw [stringToTree_treeToString t] at ht
    exact ht
  . intro h w
    exact (h (stringToTree w)).trans (stringLangAsTree_stringToTree L w)

/-- String language class `DPW_k A` over alphabet `Fin m` (encoded as monadic trees). -/
def InStrDPWkA (m k : Nat) (L : List (Fin m) -> Prop) : Prop :=
  Exists fun M : NPWA (stringAlphabet m) k =>
    M.IsDet /\ forall w : List (Fin m), Accepts M (stringToTree w) <-> L w

/-- String language class `NPW_k A` over alphabet `Fin m` (encoded as monadic trees). -/
def InStrNPWkA (m k : Nat) (L : List (Fin m) -> Prop) : Prop :=
  Exists fun M : NPWA (stringAlphabet m) k =>
    forall w : List (Fin m), Accepts M (stringToTree w) <-> L w

/-- String language class `FO+DTC^k` over alphabet `Fin m`. -/
def InStrFODTC (m k : Nat) (L : List (Fin m) -> Prop) : Prop :=
  Exists fun phi : Formula (stringAlphabet m) k 0 =>
    IsDTC phi /\ forall w : List (Fin m), FormulaLang phi (stringToTree w) <-> L w

/-- String language class `FO+posDTC^k` over alphabet `Fin m`. -/
def InStrFOposDTC (m k : Nat) (L : List (Fin m) -> Prop) : Prop :=
  Exists fun phi : Formula (stringAlphabet m) k 0 =>
    IsPosDTC phi /\ forall w : List (Fin m), FormulaLang phi (stringToTree w) <-> L w

/-- String language class `FO+posTC^k` over alphabet `Fin m`. -/
def InStrFOposTC (m k : Nat) (L : List (Fin m) -> Prop) : Prop :=
  Exists fun phi : Formula (stringAlphabet m) k 0 =>
    IsPosTC true phi /\ forall w : List (Fin m), FormulaLang phi (stringToTree w) <-> L w

/-- String language class `FO+TC^k` over alphabet `Fin m`. -/
def InStrFOTC (m k : Nat) (L : List (Fin m) -> Prop) : Prop :=
  Exists fun phi : Formula (stringAlphabet m) k 0 =>
    forall w : List (Fin m), FormulaLang phi (stringToTree w) <-> L w

/-- Equivalence between `InStrDPWkA` and `InDPWkA` on `stringLangAsTree L`. -/
theorem inStrDPWkA_iff_tree {m k : Nat} (L : List (Fin m) -> Prop) :
    InStrDPWkA m k L <-> InDPWkA (stringAlphabet m) k (stringLangAsTree L) := by
  constructor
  . intro h; cases h with | intro M hM =>
      exact Exists.intro M (And.intro hM.1
        ((forall_string_iff_forall_monadicTree (Accepts M) L).mp hM.2))
  . intro h; cases h with | intro M hM =>
      exact Exists.intro M (And.intro hM.1
        ((forall_string_iff_forall_monadicTree (Accepts M) L).mpr hM.2))

/-- Equivalence between `InStrNPWkA` and `InNPWkA` on `stringLangAsTree L`. -/
theorem inStrNPWkA_iff_tree {m k : Nat} (L : List (Fin m) -> Prop) :
    InStrNPWkA m k L <-> InNPWkA (stringAlphabet m) k (stringLangAsTree L) := by
  constructor
  . intro h; cases h with | intro M hM =>
      exact Exists.intro M ((forall_string_iff_forall_monadicTree (Accepts M) L).mp hM)
  . intro h; cases h with | intro M hM =>
      exact Exists.intro M ((forall_string_iff_forall_monadicTree (Accepts M) L).mpr hM)

/-- Equivalence between `InStrFODTC` and `InFODTC` on `stringLangAsTree L`. -/
theorem inStrFODTC_iff_tree {m k : Nat} (L : List (Fin m) -> Prop) :
    InStrFODTC m k L <-> InFODTC (stringAlphabet m) k (stringLangAsTree L) := by
  constructor
  . intro h; cases h with | intro phi hp =>
      exact Exists.intro phi (And.intro hp.1
        ((forall_string_iff_forall_monadicTree (FormulaLang phi) L).mp hp.2))
  . intro h; cases h with | intro phi hp =>
      exact Exists.intro phi (And.intro hp.1
        ((forall_string_iff_forall_monadicTree (FormulaLang phi) L).mpr hp.2))

/-- Equivalence between `InStrFOposDTC` and `InFOposDTC` on `stringLangAsTree L`. -/
theorem inStrFOposDTC_iff_tree {m k : Nat} (L : List (Fin m) -> Prop) :
    InStrFOposDTC m k L <-> InFOposDTC (stringAlphabet m) k (stringLangAsTree L) := by
  constructor
  . intro h; cases h with | intro phi hp =>
      exact Exists.intro phi (And.intro hp.1
        ((forall_string_iff_forall_monadicTree (FormulaLang phi) L).mp hp.2))
  . intro h; cases h with | intro phi hp =>
      exact Exists.intro phi (And.intro hp.1
        ((forall_string_iff_forall_monadicTree (FormulaLang phi) L).mpr hp.2))

/-- Equivalence between `InStrFOposTC` and `InFOposTC` on `stringLangAsTree L`. -/
theorem inStrFOposTC_iff_tree {m k : Nat} (L : List (Fin m) -> Prop) :
    InStrFOposTC m k L <-> InFOposTC (stringAlphabet m) k (stringLangAsTree L) := by
  constructor
  . intro h; cases h with | intro phi hp =>
      exact Exists.intro phi (And.intro hp.1
        ((forall_string_iff_forall_monadicTree (FormulaLang phi) L).mp hp.2))
  . intro h; cases h with | intro phi hp =>
      exact Exists.intro phi (And.intro hp.1
        ((forall_string_iff_forall_monadicTree (FormulaLang phi) L).mpr hp.2))

/-- Equivalence between `InStrFOTC` and `InFOTC` on `stringLangAsTree L`. -/
theorem inStrFOTC_iff_tree {m k : Nat} (L : List (Fin m) -> Prop) :
    InStrFOTC m k L <-> InFOTC (stringAlphabet m) k (stringLangAsTree L) := by
  constructor
  . intro h; cases h with | intro phi hp =>
      exact Exists.intro phi ((forall_string_iff_forall_monadicTree (FormulaLang phi) L).mp hp)
  . intro h; cases h with | intro phi hp =>
      exact Exists.intro phi ((forall_string_iff_forall_monadicTree (FormulaLang phi) L).mpr hp)

/-- Monadic-string Theorem 5.3 (Sections 2 and 5, p. 14): for every alphabet size `m` and `k >= 1`,
`DPW_k A = FO+DTC^k` on finite strings `List (Fin m)`. -/
theorem string_theorem5_3_dpwkA_eq_foDTC {m k : Nat} (hk : 1 <= k)
    (L : List (Fin m) -> Prop) :
    InStrDPWkA m k L <-> InStrFODTC m k L :=
  (inStrDPWkA_iff_tree L).trans
    ((theorem5_3_dpwkA_eq_foDTC hk (stringLangAsTree L)).trans (inStrFODTC_iff_tree L).symm)

/-- Monadic-string Corollary 5.4 (always-halting normal form on strings, `k >= 1`). -/
theorem string_corollary5_4_alwaysHalts {m k : Nat} (hk : 1 <= k)
    {L : List (Fin m) -> Prop} (hL : InStrDPWkA m k L) :
    Exists fun M : NPWA (stringAlphabet m) k =>
      M.IsDet /\ AlwaysHalts M /\ forall w : List (Fin m), Accepts M (stringToTree w) <-> L w := by
  cases corollary5_4_dpwkA_alwaysHalts hk ((inStrDPWkA_iff_tree L).mp hL) with
  | intro M hM =>
    exact Exists.intro M (And.intro hM.1 (And.intro hM.2.1
      ((forall_string_iff_forall_monadicTree (Accepts M) L).mpr hM.2.2)))

/-- Monadic-string Corollary 5.4 Boolean closure (complement, union, intersection) for
`InStrDPWkA m k` (`k >= 1`). -/
theorem string_corollary5_4_booleanClosure {m k : Nat} (hk : 1 <= k)
    (L L1 L2 : List (Fin m) -> Prop) :
    (InStrDPWkA m k L -> InStrDPWkA m k (fun w => Not (L w))) /\
    (InStrDPWkA m k L1 -> InStrDPWkA m k L2 -> InStrDPWkA m k (fun w => L1 w \/ L2 w)) /\
    (InStrDPWkA m k L1 -> InStrDPWkA m k L2 -> InStrDPWkA m k (fun w => L1 w /\ L2 w)) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro h
    exact (inStrDPWkA_iff_tree _).mpr
      (corollary5_4_dpwkA_closed_compl hk ((inStrDPWkA_iff_tree L).mp h))
  . intro h1 h2
    exact (inStrDPWkA_iff_tree _).mpr
      (corollary5_4_dpwkA_closed_union hk
        ((inStrDPWkA_iff_tree L1).mp h1) ((inStrDPWkA_iff_tree L2).mp h2))
  . intro h1 h2
    exact (inStrDPWkA_iff_tree _).mpr
      (corollary5_4_dpwkA_closed_inter hk
        ((inStrDPWkA_iff_tree L1).mp h1) ((inStrDPWkA_iff_tree L2).mp h2))

/-- Monadic-string Theorem 5.5 (`NPW_k A <= FO+TC^k` on strings, `k >= 1`). -/
theorem string_theorem5_5_npwkA_subseteq_foTC {m k : Nat} (hk : 1 <= k)
    {L : List (Fin m) -> Prop} (hL : InStrNPWkA m k L) :
    InStrFOTC m k L :=
  (inStrFOTC_iff_tree L).mpr (theorem5_5_npwkA_subseteq_foTC hk ((inStrNPWkA_iff_tree L).mp hL))

/-- Monadic-string Corollary 5.6 (`NPW_k A = FO+posTC^k` on strings, `k >= 1`). -/
theorem string_corollary5_6_npwkA_eq_foPosTC {m k : Nat} (hk : 1 <= k)
    (L : List (Fin m) -> Prop) :
    InStrNPWkA m k L <-> InStrFOposTC m k L :=
  (inStrNPWkA_iff_tree L).trans
    ((corollary5_6_npwkA_eq_foPosTC hk (stringLangAsTree L)).trans (inStrFOposTC_iff_tree L).symm)

/-- Monadic-string Gradel-McColm positive normal form (`FO+posDTC^k = FO+DTC^k` on strings,
`k >= 1`). -/
theorem string_foPosDTC_eq_foDTC {m k : Nat} (hk : 1 <= k)
    (L : List (Fin m) -> Prop) :
    InStrFOposDTC m k L <-> InStrFODTC m k L :=
  (inStrFOposDTC_iff_tree L).trans
    ((foPosDTC_eq_foDTC hk (stringLangAsTree L)).trans (inStrFODTC_iff_tree L).symm)

/-! ## Section 4: Concrete Example Consequences and Unified Capstone Atlas -/

/-- Direct application of Theorem 5.3 to Example 2.1: the even-branching tree language
`EvenBranchingSpec` (defined in `FO+DTC^1` by `example21Formula`) belongs to `DPW_1 A` and is
accepted by an always-halting deterministic 1-head nested-pebble automaton. -/
theorem example21_in_dpw1A_alwaysHalts :
    InDPWkA abcAlphabet 1 EvenBranchingSpec /\
    Exists fun M : NPWA abcAlphabet 1 =>
      M.IsDet /\ AlwaysHalts M /\ forall t : RankedTree abcAlphabet, Accepts M t <-> EvenBranchingSpec t := by
  have hfo : InFODTC abcAlphabet 1 EvenBranchingSpec :=
    Exists.intro example21Formula (And.intro example21Formula_isDTC example21_equiv)
  have hdpw : InDPWkA abcAlphabet 1 EvenBranchingSpec :=
    (theorem5_3_dpwkA_eq_foDTC (Nat.le_refl 1) EvenBranchingSpec).mpr hfo
  exact And.intro hdpw (corollary5_4_dpwkA_alwaysHalts (Nat.le_refl 1) hdpw)

/-- Direct application of Lemma 5.2 to Example 3.2: the language `allLeavesA` (accepted by the
deterministic 1-head 0-pebble automaton `example32Automaton`) is definable in local positive
`FO+posDTC^1`. -/
theorem example32_in_lfoPosDTC1 :
    InLFOposDTC abcAlphabet 1 allLeavesA /\ InFOposDTC abcAlphabet 1 allLeavesA := by
  have hdpw : InDPWkA abcAlphabet 1 allLeavesA :=
    Exists.intro example32Automaton (And.intro example32Automaton_isDet example32_accepts_iff)
  exact And.intro ((lfoPosDTC_eq_dpwkA (Nat.le_refl 1) allLeavesA).mpr hdpw)
    ((dpwkA_eq_foPosDTC (Nat.le_refl 1) allLeavesA).mp hdpw)

/-- Public summary of the main Section 5 characterizations (Theorem 5.3, Corollary 5.4 always-halting
normal form and Boolean closure, Theorem 5.5, and Corollary 5.6). -/
theorem main_characterizations_summary {A : RankedAlphabet} {k : Nat} (hk : 1 <= k) :
    (forall L : RankedTree A -> Prop, InDPWkA A k L <-> InFODTC A k L) /\
    (forall (M : NPWA A k), M.IsDet ->
      Exists fun M' : NPWA A k =>
        M'.IsDet /\ AlwaysHalts M' /\ forall t : RankedTree A, Accepts M' t <-> Accepts M t) /\
    (forall L : RankedTree A -> Prop, InDPWkA A k L -> InDPWkA A k (fun t => Not (L t))) /\
    (forall L1 L2 : RankedTree A -> Prop,
      InDPWkA A k L1 -> InDPWkA A k L2 -> InDPWkA A k (fun t => L1 t \/ L2 t)) /\
    (forall L1 L2 : RankedTree A -> Prop,
      InDPWkA A k L1 -> InDPWkA A k L2 -> InDPWkA A k (fun t => L1 t /\ L2 t)) /\
    (forall L : RankedTree A -> Prop, InNPWkA A k L -> InFOTC A k L) /\
    (forall L : RankedTree A -> Prop, InNPWkA A k L <-> InFOposTC A k L) :=
  And.intro (theorem5_3_dpwkA_eq_foDTC hk)
    (And.intro (corollary5_4_dpwkA_alwaysHalts_of_automaton hk)
      (And.intro (fun _ h => corollary5_4_dpwkA_closed_compl hk h)
        (And.intro (fun _ _ h1 h2 => corollary5_4_dpwkA_closed_union hk h1 h2)
          (And.intro (fun _ _ h1 h2 => corollary5_4_dpwkA_closed_inter hk h1 h2)
            (And.intro (fun _ h => theorem5_5_npwkA_subseteq_foTC hk h)
              (corollary5_6_npwkA_eq_foPosTC hk))))))

/-- Public summary of the zero-black-box positive normal form (`FO+posDTC^k = FO+DTC^k`) and
local-logic equivalences (`anc`-free `LFO+posDTC^k = LFO+DTC^k = DPW_k A`,
`LFO+posTC^k = FO+posTC^k = NPW_k A`, and `LFO+TC^k = FO+TC^k`). -/
theorem positive_and_local_normal_forms_summary {A : RankedAlphabet} {k : Nat} (hk : 1 <= k) :
    (forall L : RankedTree A -> Prop, InFOposDTC A k L <-> InFODTC A k L) /\
    (forall L : RankedTree A -> Prop, InLFOposDTC A k L <-> InDPWkA A k L) /\
    (forall L : RankedTree A -> Prop, InLFODTC A k L <-> InDPWkA A k L) /\
    (forall L : RankedTree A -> Prop, InLFOposTC A k L <-> InNPWkA A k L) /\
    (forall L : RankedTree A -> Prop, InLFOposTC A k L <-> InFOposTC A k L) /\
    (forall L : RankedTree A -> Prop, InLFOTC A k L <-> InFOTC A k L) :=
  And.intro (foPosDTC_eq_foDTC hk)
    (And.intro (lfoPosDTC_eq_dpwkA hk)
      (And.intro (lfoDTC_eq_dpwkA hk)
        (And.intro (lfoPosTC_eq_npwkA hk)
          (And.intro (lfoPosTC_eq_foPosTC hk) (lfoTC_eq_foTC hk)))))

/-- Master capstone structure bundling all main theorems, intermediate lemmas, positive/local
normal forms, monadic-string corollaries, concrete paper examples, edge-case witnesses, and
concrete negative controls with their repaired normalizers for Engelfriet-Hoogeboom (LMCS 2007,
Sections 2-5). -/
structure EngelfrietH07Atlas : Prop where
  -- Lemma 4.1 (always-halting): every closed `FO+DTC^k` formula (`k >= 1`) is decided by an always-halting `DPW_k`.
  lemma4_1_alwaysHalts :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      forall (phi : Formula A k 0), IsDTC phi ->
        Exists fun M : NPWA A k =>
          M.IsDet /\ AlwaysHalts M /\ forall t : RankedTree A, Accepts M t <-> FormulaLang phi t
  -- Positive nondeterministic translation (Section 4, p. 11): `FO+posTC^k <= NPW_k A` for `k >= 1`.
  foPosTC_subseteq_npwkA_cert :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      forall {L : RankedTree A -> Prop}, InFOposTC A k L -> InNPWkA A k L
  -- Lemma 5.1 (pp. 11-12): `Phi#` preserves semi-det, positive/local NNF, and `IsPosDTC`.
  lemma5_1_compClosure :
    forall {A : RankedAlphabet} {k n m : Nat} (Phi : MatrixPhi A k n m),
      (IsDetMatrix Phi -> IsSemiDetMatrix (compClosure Phi)) /\
      (forall t env p q x y,
        evalFormula t (compClosure Phi p q) (append2k env x y) <-> MatrixPath Phi t env p x q y) /\
      ((forall a b, IsPosTC true (Phi a b)) -> forall p q, IsPosTC true (compClosure Phi p q)) /\
      ((forall a b, IsNNFPosTC (Phi a b)) -> forall p q, IsNNFPosTC (compClosure Phi p q)) /\
      ((forall a b, IsLocal (Phi a b)) -> forall p q, IsLocal (compClosure Phi p q)) /\
      (IsDetMatrix Phi -> (forall a b, IsDTC (Phi a b)) ->
        forall p q, IsDTC (compClosure Phi p q)) /\
      (IsDetMatrix Phi -> (forall a b, IsPosDTC (Phi a b)) ->
        forall p q, IsPosDTC (compClosure Phi p q))
  -- Lemma 5.2 (deterministic, local positive NNF): `DPW_k A <= LFO+posDTC^k` (`k >= 1`).
  lemma5_2_dpwkA_local :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      forall {L : RankedTree A -> Prop}, InDPWkA A k L ->
        Exists fun phi : Formula A k 0 =>
          IsLocal phi /\ IsPosDTC phi /\ IsNNFPosTC phi /\ forall t, FormulaLang phi t <-> L t
  -- Lemma 5.2 (nondeterministic, local positive NNF): `NPW_k A <= LFO+posTC^k` (`k >= 1`).
  lemma5_2_npwkA_local :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      forall {L : RankedTree A -> Prop}, InNPWkA A k L ->
        Exists fun phi : Formula A k 0 =>
          IsLocal phi /\ IsPosTC true phi /\ IsNNFPosTC phi /\ forall t, FormulaLang phi t <-> L t
  -- Theorem 5.3 (p. 14): `DPW_k A = FO+DTC^k` for every ranked alphabet `A` and `k >= 1`.
  theorem5_3_dpwkA_eq_foDTC_cert :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      forall L : RankedTree A -> Prop, InDPWkA A k L <-> InFODTC A k L
  -- Corollary 5.4 (p. 14): always-halting deterministic normal form for every `DPW_k` (`k >= 1`).
  corollary5_4_alwaysHalts_cert :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      forall (M : NPWA A k), M.IsDet ->
        Exists fun M' : NPWA A k =>
          M'.IsDet /\ AlwaysHalts M' /\ forall t : RankedTree A, Accepts M' t <-> Accepts M t
  -- Corollary 5.4 Boolean closure: `DPW_k A` (`k >= 1`) is closed under complement, union, and intersection.
  corollary5_4_boolean_closure :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      (forall L : RankedTree A -> Prop, InDPWkA A k L -> InDPWkA A k (fun t => Not (L t))) /\
      (forall L1 L2 : RankedTree A -> Prop,
        InDPWkA A k L1 -> InDPWkA A k L2 -> InDPWkA A k (fun t => L1 t \/ L2 t)) /\
      (forall L1 L2 : RankedTree A -> Prop,
        InDPWkA A k L1 -> InDPWkA A k L2 -> InDPWkA A k (fun t => L1 t /\ L2 t))
  -- Theorem 5.5 (p. 14): `NPW_k A <= FO+TC^k` for `k >= 1`.
  theorem5_5_npwkA_subseteq_foTC_cert :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      forall {L : RankedTree A -> Prop}, InNPWkA A k L -> InFOTC A k L
  -- Corollary 5.6 (p. 14): `NPW_k A = FO+posTC^k` for `k >= 1`, plus union/intersection closure.
  corollary5_6_npwkA_eq_foPosTC_cert :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      (forall L : RankedTree A -> Prop, InNPWkA A k L <-> InFOposTC A k L) /\
      (forall L1 L2 : RankedTree A -> Prop,
        InNPWkA A k L1 -> InNPWkA A k L2 -> InNPWkA A k (fun t => L1 t \/ L2 t)) /\
      (forall L1 L2 : RankedTree A -> Prop,
        InNPWkA A k L1 -> InNPWkA A k L2 -> InNPWkA A k (fun t => L1 t /\ L2 t))
  -- Direct zero-black-box Gradel-McColm (1995) positive normal form: `FO+posDTC^k = FO+DTC^k` (`k >= 1`).
  gradel_mccolm_foPosDTC_eq_foDTC :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      forall L : RankedTree A -> Prop, InFOposDTC A k L <-> InFODTC A k L
  -- Local-logic (`anc`-free) equivalences for `DPW_k A`, `NPW_k A`, and `FO+TC^k`.
  local_logic_equivalences :
    forall {A : RankedAlphabet} {k : Nat}, 1 <= k ->
      (forall L : RankedTree A -> Prop, InLFOposDTC A k L <-> InDPWkA A k L) /\
      (forall L : RankedTree A -> Prop, InLFODTC A k L <-> InDPWkA A k L) /\
      (forall L : RankedTree A -> Prop, InLFOposTC A k L <-> InNPWkA A k L) /\
      (forall L : RankedTree A -> Prop, InLFOTC A k L <-> InFOTC A k L)
  -- Monadic-string transport (Sections 2 and 5): Theorems 5.3-5.5, Corollaries 5.4 & 5.6, and positive normal form.
  monadic_string_corollaries :
    forall {m k : Nat}, 1 <= k ->
      (forall L : List (Fin m) -> Prop, InStrDPWkA m k L <-> InStrFODTC m k L) /\
      (forall L : List (Fin m) -> Prop, InStrDPWkA m k L ->
        Exists fun M : NPWA (stringAlphabet m) k =>
          M.IsDet /\ AlwaysHalts M /\ forall w : List (Fin m), Accepts M (stringToTree w) <-> L w) /\
      (forall L : List (Fin m) -> Prop, InStrNPWkA m k L -> InStrFOTC m k L) /\
      (forall L : List (Fin m) -> Prop, InStrNPWkA m k L <-> InStrFOposTC m k L) /\
      (forall L : List (Fin m) -> Prop, InStrFOposDTC m k L <-> InStrFODTC m k L)
  -- Paper Example 2.1 (p. 5): even-branching `FO+DTC^1` formula, accept/reject witnesses, and `DPW_1` membership.
  example21_even_branching :
    IsDTC example21Formula /\
    (forall t : RankedTree abcAlphabet, FormulaLang example21Formula t <-> EvenBranchingSpec t) /\
    FormulaLang example21Formula (treeC treeA treeB) /\
    Not (FormulaLang example21Formula (treeC treeA treeA)) /\
    InDPWkA abcAlphabet 1 EvenBranchingSpec
  -- Paper Example 3.2 (p. 7): deterministic all-leaves-`a` automaton, witnesses, and `LFO+posDTC^1` definability.
  example32_all_leaves_a :
    example32Automaton.IsDet /\
    (forall t : RankedTree abcAlphabet, Accepts example32Automaton t <-> allLeavesA t) /\
    Accepts example32Automaton (treeC treeA (treeC treeA treeA)) /\
    Not (Accepts example32Automaton (treeC treeA (treeC treeA treeB))) /\
    InLFOposDTC abcAlphabet 1 allLeavesA
  -- Edge-case witness: `maxRank = 0` (`1`-node tree) with aliased `tc` arguments (`u = v`) under `Lemma 4.1`.
  edge_case_maxRank0_aliased_tc :
    singleNodeAlphabet.maxRank = 0 /\
    Exists fun M : NPWA singleNodeAlphabet 1 =>
      M.IsDet /\ AlwaysHalts M /\ Accepts M singleNodeTree
  -- Negative Control 1: omitting `z' != v` loops infinitely in a 3-cycle; repaired step halts in 4 steps.
  negative_control_sipser_loop :
    let v1 : Fin 3 := Fin.mk 1 (by decide)
    let x2 : Fin 3 := Fin.mk 2 (by decide)
    let f := buggySipserStep loopCEGraph v1 x2
    (forall n : Nat, iterOpt f (3 * n) (Prod.mk .descend v1) = some (Prod.mk .descend v1)) /\
    (forall n : Nat, Not (iterOpt f n (Prod.mk .descend v1) = none)) /\
    iterOpt (repairedSipserStep loopCEGraph v1 x2) 4 (Prod.mk .descend v1) = none
  -- Negative Control 2: non-functional relation causes Sipser backward DFS to miss reachable vertex `2 -> 3`.
  negative_control_sipser_nonfunc :
    let v2 : Fin 4 := Fin.mk 2 (by decide)
    let v3 : Fin 4 := Fin.mk 3 (by decide)
    let f := repairedSipserStep nonFuncCEGraph v3 v2
    RTC (fun a b => nonFuncCEGraph a b = true) v2 v3 /\
    iterOpt f 4 (Prod.mk .descend v3) = none /\
    (forall n : Nat, Not (iterOpt f n (Prod.mk .descend v3) = some (Prod.mk .descend v2)))
  -- Negative Control 3: naive deletion of outgoing instructions from accepting states flips acceptance on `c(a, a)`.
  negative_control_naive_delete :
    naiveDeleteCEAutomaton.IsDet /\
    Accepts naiveDeleteCEAutomaton (treeC treeA treeA) /\
    Not (Accepts (naiveDeleteAccOutgoing naiveDeleteCEAutomaton) (treeC treeA treeA))
  -- Guarded nondeterministic normalizer fix: preserves acceptance on `c(a, a)` with assumptions (1)-(3).
  guarded_normalize_ndet_fix :
    let N := normalizeNDet (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1)
      (stratifyNPWA (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1) naiveDeleteCEAutomaton)
    (forall q, N.M.acc q = true -> forall ins, Membership.mem N.M.instrs ins -> Not (ins.src = q)) /\
    N.M.acc N.M.init = false /\
    Accepts N.M (treeC treeA treeA)
  -- Guarded deterministic normalizer fix: preserves `IsDet` and acceptance on `c(a, a)` with assumptions (1)-(3).
  guarded_normalize_det_fix :
    let N := normalizeDet (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1)
      (stratifyNPWA (by decide : 0 < abcAlphabet.numSyms) (Nat.le_refl 1) naiveDeleteCEAutomaton)
    N.M.IsDet /\
    (forall q, N.M.acc q = true -> forall ins, Membership.mem N.M.instrs ins -> Not (ins.src = q)) /\
    N.M.acc N.M.init = false /\
    Accepts N.M (treeC treeA treeA)

/-- Zero-assumption master theorem certifying the complete formalization of Engelfriet-Hoogeboom
(LMCS 2007, Sections 2-5). -/
theorem engelfriet07_atlas : EngelfrietH07Atlas where
  lemma4_1_alwaysHalts := fun hk phi hdtc => lemma4_1_foDTC_alwaysHalts hk phi hdtc
  foPosTC_subseteq_npwkA_cert := fun {_ _} hk {_} hL => foPosTC_subseteq_npwkA hk hL
  lemma5_1_compClosure := fun Phi =>
    let hp := lemma5_1_part2_foTC Phi
    And.intro (fun hdet => lemma5_1_part1_semiDet hdet)
      (And.intro hp.1 (And.intro hp.2.1 (And.intro hp.2.2.1 (And.intro hp.2.2.2
        (And.intro (fun hdet hdtc => lemma5_1_part3_foDTC hdet hdtc)
          (fun hdet hpos => lemma5_1_part3_foPosDTC hdet hpos))))))
  lemma5_2_dpwkA_local := fun {_ _} hk {_} hL => lemma5_2_dpwkA_subseteq_foPosDTC_local hk hL
  lemma5_2_npwkA_local := fun {_ _} hk {_} hL => lemma5_2_npwkA_subseteq_foPosTC_local hk hL
  theorem5_3_dpwkA_eq_foDTC_cert := fun hk L => theorem5_3_dpwkA_eq_foDTC hk L
  corollary5_4_alwaysHalts_cert := fun hk M hdet => corollary5_4_dpwkA_alwaysHalts_of_automaton hk M hdet
  corollary5_4_boolean_closure := fun hk =>
    And.intro (fun _ h => corollary5_4_dpwkA_closed_compl hk h)
      (And.intro (fun _ _ h1 h2 => corollary5_4_dpwkA_closed_union hk h1 h2)
        (fun _ _ h1 h2 => corollary5_4_dpwkA_closed_inter hk h1 h2))
  theorem5_5_npwkA_subseteq_foTC_cert := fun {_ _} hk {_} hL => theorem5_5_npwkA_subseteq_foTC hk hL
  corollary5_6_npwkA_eq_foPosTC_cert := fun hk =>
    And.intro (corollary5_6_npwkA_eq_foPosTC hk)
      (And.intro (fun _ _ h1 h2 => npwkA_closed_union hk h1 h2)
        (fun _ _ h1 h2 => npwkA_closed_inter hk h1 h2))
  gradel_mccolm_foPosDTC_eq_foDTC := fun hk L => foPosDTC_eq_foDTC hk L
  local_logic_equivalences := fun hk =>
    And.intro (lfoPosDTC_eq_dpwkA hk)
      (And.intro (lfoDTC_eq_dpwkA hk)
        (And.intro (lfoPosTC_eq_npwkA hk) (lfoTC_eq_foTC hk)))
  monadic_string_corollaries := fun hk =>
    And.intro (string_theorem5_3_dpwkA_eq_foDTC hk)
      (And.intro (fun _ h => string_corollary5_4_alwaysHalts hk h)
        (And.intro (fun _ h => string_theorem5_5_npwkA_subseteq_foTC hk h)
          (And.intro (string_corollary5_6_npwkA_eq_foPosTC hk) (string_foPosDTC_eq_foDTC hk))))
  example21_even_branching :=
    And.intro example21Formula_isDTC
      (And.intro example21_equiv
        (And.intro example21_witness_cab
          (And.intro example21_witness_caa_not example21_in_dpw1A_alwaysHalts.1)))
  example32_all_leaves_a :=
    And.intro example32Automaton_isDet
      (And.intro example32_accepts_iff
        (And.intro example32_witness_accept
          (And.intro example32_witness_reject example32_in_lfoPosDTC1.1)))
  edge_case_maxRank0_aliased_tc := lemma4_1_maxRank0_aliased_witness
  negative_control_sipser_loop := buggySipser_loops_forever
  negative_control_sipser_nonfunc := sipser_nonfunc_misses_reachable
  negative_control_naive_delete := naiveDeleteAccOutgoing_unsound
  guarded_normalize_ndet_fix := guardedNormalizeNDet_fixes_CE
  guarded_normalize_det_fix := guardedNormalizeDet_fixes_CE

end PNP.EngelfrietH07NestedPebbleDTCAtlas
