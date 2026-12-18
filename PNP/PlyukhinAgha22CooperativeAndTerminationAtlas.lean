/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PlyukhinAgha22FinalizationAndSafetyTheorem

/-!
# Cooperative Termination, Repaired Summaries, and Complete Paper Atlas (Plyukhin and Agha 2022)

Formalizes Section 8 (cooperative termination detection for open actor systems and summary-based
composition) and certifies the complete `32`-theorem formalization of:
- Dan Plyukhin and Gul Agha, *"A Scalable Algorithm for Decentralized Actor Termination Detection"*,
  *Logical Methods in Computer Science (LMCS)*, Vol. 18, Issue 1, Art. 39, pp. 39:1-39:35, 2022
  (`doi:10.46298/lmcs-18(1:39)2022`, `arXiv:2104.05128v4`).

## Main Contents

1. **Open Systems and Potentially Finalized Snapshots (`Section 1`):**
   - `IsPotentiallyFinalized` (`Definition 8.1`), `IsSnapReceptionist`, and decidable checkers.
   - `Lemmas 8.2-8.5`, `Theorem 8.6`, and `Corollary 8.7` establishing non-receptionist isolation,
     cooperative closure, safety, and multi-coordinator liveness.
2. **Repaired Summary Construction and Cooperative Detection (`Section 2`):**
   - `fakeRefob` via `pairNat` injectivity, boundary-preserving `snapSummary` with explicit `0`
     `Sent`/`Received` facts (`Definition 8.8`).
   - `Lemmas 8.9-8.11`, `Corollary 8.12`, `Lemma 8.13`, `Theorem 8.14`, and the universal
     every-receptionist criterion (`Step 5`).
3. **Complete Paper Atlas and Counterexample Witnesses (`Section 3`):**
   - Bundled `32`-result paper atlas (`21` Lemmas, `8` Theorems, `3` Corollaries).
   - Executable cycle witness, `Algo 2` vs `Algo 1` separation witness, and concrete boundary
     witnesses demonstrating why each repair condition is necessary.
-/

set_option autoImplicit false

namespace PNP.PlyukhinAgha22

open PNP.GayMP24CAMPBroadcastCore
open PNP.Waldburger23SharedMemoryCore

/-! ## Section 1: Open Systems and Potentially Finalized Snapshots -/

section OpenSystemsAndCooperativeDetection

/-- Definition 8.1: a snapshot map `Q` is potentially finalized when every internal `SnapChain Q x`
    (with `x.owner in Q.dom` and `x.target in Q.dom`) satisfies `SnapRelevant Q x`. -/
def IsPotentiallyFinalized (Q : SnapshotMap) : Prop :=
  forall B x, LMem B Q.dom -> x.target = B -> SnapChain Q x ->
    LMem x.owner Q.dom -> SnapRelevant Q x

/-- Actor `B in Q.dom` is a snapshot receptionist of `Q` when some capability `x : A -> B` from an
    external actor `A not in Q.dom` has `SnapChain Q x`. -/
def IsSnapReceptionist (Q : SnapshotMap) (B : ActorId) : Prop :=
  LMem B Q.dom /\ Exists fun x => x.target = B /\ SnapChain Q x /\ Not (LMem x.owner Q.dom)

/-- Decidable Boolean checker for `IsPotentiallyFinalized Q`. -/
def isPotentiallyFinalizedB (Q : SnapshotMap) : Bool :=
  Q.dom.all (fun B => (snapAllRefs Q).all (fun x =>
    !(x.target == B) || !snapChainB Q x || !Q.dom.contains x.owner || snapRelevantB Q x))

/-- Soundness and completeness of `isPotentiallyFinalizedB` with respect to
    `IsPotentiallyFinalized`. -/
theorem isPotentiallyFinalizedB_eq_true_iff (Q : SnapshotMap) :
    isPotentiallyFinalizedB Q = true <-> IsPotentiallyFinalized Q := by
  unfold isPotentiallyFinalizedB IsPotentiallyFinalized
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', <- Bool.not_eq_true,
    beq_iff_eq, List.contains_iff_mem, snapChainB_eq_true_iff, snapRelevantB_eq_true_iff]
  constructor
  . intro h B x hB hxt hch hown
    cases h B hB x (snapChain_mem_allRefs hch) with
    | inl h0 =>
      cases h0 with
      | inl h1 =>
        cases h1 with
        | inl hne => exact absurd hxt hne
        | inr hnch => exact absurd hch hnch
      | inr hno => exact absurd hown hno
    | inr hr => exact hr
  . intro h B hB x _
    by_cases hxt : x.target = B
    . by_cases hch : SnapChain Q x
      . by_cases hown : LMem x.owner Q.dom
        . exact Or.inr (h B x hB hxt hch hown)
        . exact Or.inl (Or.inr hown)
      . exact Or.inl (Or.inl (Or.inr hch))
    . exact Or.inl (Or.inl (Or.inl hxt))

/-- Decidable Boolean checker for `IsSnapReceptionist Q B`. -/
def isSnapReceptionistB (Q : SnapshotMap) (B : ActorId) : Bool :=
  Q.dom.contains B && (snapAllRefs Q).any (fun x =>
    (x.target == B) && snapChainB Q x && !Q.dom.contains x.owner)

/-- Soundness and completeness of `isSnapReceptionistB` with respect to `IsSnapReceptionist`. -/
theorem isSnapReceptionistB_eq_true_iff (Q : SnapshotMap) (B : ActorId) :
    isSnapReceptionistB Q B = true <-> IsSnapReceptionist Q B := by
  unfold isSnapReceptionistB IsSnapReceptionist
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.not_eq_true',
    <- Bool.not_eq_true, beq_iff_eq, snapChainB_eq_true_iff]
  constructor
  . intro h
    cases h.2 with | intro x hx =>
    exact And.intro h.1 (Exists.intro x (And.intro hx.2.1.1 (And.intro hx.2.1.2 hx.2.2)))
  . intro h
    cases h.2 with | intro x hx =>
    exact And.intro h.1 (Exists.intro x
      (And.intro (snapChain_mem_allRefs hx.2.1) (And.intro (And.intro hx.1 hx.2.1) hx.2.2)))

/-- Every `Finalized Q` is `IsPotentiallyFinalized Q`. -/
theorem finalized_implies_potentiallyFinalized {Q : SnapshotMap} (hfin : Finalized Q) :
    IsPotentiallyFinalized Q := fun B x hB hxt hch _ => (hfin B x hB hxt hch).2

/-- A snapshot set `Q` is `Finalized` iff it is `IsPotentiallyFinalized` and has no
    receptionists. -/
theorem finalized_iff_potFin_no_receptionists {Q : SnapshotMap} :
    Finalized Q <-> IsPotentiallyFinalized Q /\ forall B, Not (IsSnapReceptionist Q B) := by
  constructor
  . intro hfin
    refine And.intro (finalized_implies_potentiallyFinalized hfin) (fun B hR => ?_)
    cases hR.2 with | intro x hx => exact hx.2.2 (hfin B x hR.1 hx.1 hx.2.1).1
  . intro h B x hB hxt hch
    have hown : LMem x.owner Q.dom := by
      by_cases ho : LMem x.owner Q.dom
      . exact ho
      . exact absurd (And.intro hB (Exists.intro x (And.intro hxt (And.intro hch ho)))) (h.2 B)
    exact And.intro hown (h.1 B x hB hxt hch hown)

/-- Lemma 8.2: in a potentially finalized set `Q`, any `B in Q.dom` that does not depend on any
    snapshot receptionist of `Q` has all of its `DependsOn Q B`-ancestors inside `Q.dom` and
    satisfies `ActorFinalizedIn Q B` (hence belongs to `(alg1 Q).dom`). -/
theorem lemma8_2_potFin_nonRecept_dependsOn_closed {Q : SnapshotMap}
    (hpf : IsPotentiallyFinalized Q) {B : ActorId} (hB : LMem B Q.dom)
    (hnoR : forall R, DependsOn Q B R -> Not (IsSnapReceptionist Q R)) :
    (forall A, DependsOn Q B A -> LMem A Q.dom) /\
    ActorFinalizedIn Q B /\ LMem B (alg1 Q).dom := by
  have hdomA : forall A, DependsOn Q B A -> LMem A Q.dom := by
    intro A hdep
    induction hdep with
    | refl => exact hB
    | @step B0 A0 x hBB0 hxo hxt hch ih =>
      by_cases ho : LMem A0 Q.dom
      . exact ho
      . exfalso
        apply hnoR B0 hBB0
        exact And.intro ih (Exists.intro x (And.intro hxt (And.intro hch (by rw [hxo]; exact ho))))
  have hfinB : ActorFinalizedIn Q B := fun A hdep =>
    And.intro (hdomA A hdep) (fun x hxt hch =>
      hpf A x (hdomA A hdep) hxt hch (hdomA x.owner (DependsOn.step hdep rfl hxt hch)))
  exact And.intro hdomA (And.intro hfinB (((theorem7_7_alg1 Q).2.2.2 B).2 hfinB))

/-- Lemma 8.3: in an execution `E` where `Q` (`IsPotentiallyFinalized Q`) was recorded before `tf`,
    every actor `B in Q.dom` free of dependencies on receptionists of `Q` is `Blocked` from after
    its snapshot through `tf`, forms part of a `ClosedBlocked` set, and is `OperTerminated` at `tf`. -/
theorem lemma8_3_potFin_nonRecept_blocked (E : Exec) {tf : Nat} (htf : tf <= E.len)
    (Q : SnapshotMap) (tSnap : ActorId -> Nat)
    (hrec : forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hpf : IsPotentiallyFinalized Q) {B : ActorId} (hB : LMem B Q.dom)
    (hnoR : forall R, DependsOn Q B R -> Not (IsSnapReceptionist Q R)) :
    ClosedBlocked (E.cfgAt tf) (alg1 Q).dom /\
    (forall t, tSnap B < t -> t <= tf -> Blocked (E.cfgAt t) B) /\
    OperTerminated (E.cfgAt tf) B := by
  have halg := theorem7_7_alg1 Q
  have hB_alg : LMem B (alg1 Q).dom := (lemma8_2_potFin_nonRecept_dependsOn_closed hpf hB hnoR).2.2
  have hrec1 : forall A PhiA, (alg1 Q).get A = some PhiA ->
      tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA :=
    fun A PhiA hA => hrec A PhiA (halg.1 A PhiA hA)
  have hinv := theorem6_8_finalized_invariant E htf (alg1 Q) tSnap hrec1 halg.2.1
  have hsafe := corollary6_11_safety E htf (alg1 Q) tSnap hrec1 halg.2.1
  refine And.intro hsafe.1 (And.intro (fun t hlt hle => ?_) (hsafe.2 B hB_alg))
  exact (hinv t hle t (Nat.le_refl t) B hB_alg hlt).2

/-- Disjointness of two `SnapshotMap` domains. -/
def DisjointDom (Q1 Q2 : SnapshotMap) : Prop :=
  forall A, LMem A Q1.dom -> Not (LMem A Q2.dom)

/-- Two disjoint `SnapshotMap`s trivially satisfy `AgreeOnIntersect`. -/
theorem disjointDom_implies_agreeOnIntersect {Q1 Q2 : SnapshotMap} (hdis : DisjointDom Q1 Q2) :
    AgreeOnIntersect Q1 Q2 := fun A _ _ h1 h2 =>
  absurd (SnapshotMap.get_some_mem h2) (hdis A (SnapshotMap.get_some_mem h1))

/-- Lemma 8.4: two potentially finalized snapshot sets agreeing on their intersection yield a
    `Finalized` union whenever every cross-boundary chain targeting `Q1 U Q2` has its owner in
    the union and satisfies `SnapRelevant`. -/
theorem lemma8_4_potFin_union_closed {Q1 Q2 : SnapshotMap} (hagree : AgreeOnIntersect Q1 Q2)
    (hpf1 : IsPotentiallyFinalized Q1) (hpf2 : IsPotentiallyFinalized Q2)
    (hcross : forall B x, (LMem B Q1.dom \/ LMem B Q2.dom) -> x.target = B ->
      SnapChain (snapUnion Q1 Q2) x ->
      (Not (LMem B Q1.dom) \/ IsSnapReceptionist Q1 B) ->
      (Not (LMem B Q2.dom) \/ IsSnapReceptionist Q2 B) ->
      LMem x.owner (snapUnion Q1 Q2).dom /\ SnapRelevant (snapUnion Q1 Q2) x) :
    Finalized (snapUnion Q1 Q2) := by
  have hsub1 := snapSub_union_left Q1 Q2
  have hsub2 := snapSub_union_right hagree
  have hcollapse : forall (Q : SnapshotMap), SnapSub Q (snapUnion Q1 Q2) -> IsPotentiallyFinalized Q ->
      forall B x, LMem B Q.dom -> Not (IsSnapReceptionist Q B) -> x.target = B ->
      SnapChain (snapUnion Q1 Q2) x -> SnapChain Q x /\ LMem x.owner Q.dom := by
    intro Q hsub hpf B x hB hnR hxt hch
    cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiUB h3 =>
    cases SnapshotMap.mem_dom_exists hB with | intro PhiB hQB =>
    have hUeqB := Option.some.inj (Eq.trans h3.1.symm (by rw [hxt]; exact hsub B PhiB hQB))
    have hQB1 : Q.get B = some PhiUB := by rw [hUeqB]; exact hQB
    have hx1t : x1.target = B := by rw [h3.2.1, hxt]
    have hx1_ch : SnapChain Q x1 := snapChain_singleton (by rw [hx1t]; exact hQB1) h3.2.2.1 h3.2.2.2.1
    have hwalk : forall a as, SnapChain Q a -> a.target = B -> SnapChainSteps (snapUnion Q1 Q2) a as ->
        SnapChain Q (chainEnd a as) := by
      intro a as ha hat hst
      induction hst with
      | nil _ => exact ha
      | @cons a0 b0 _ hstep hnr _ ih =>
        have hbt : b0.target = B := Eq.trans hstep.1.symm hat
        apply ih _ hbt
        have ha_own : LMem a0.owner Q.dom := by
          by_cases ho : LMem a0.owner Q.dom
          . exact ho
          . exact absurd (And.intro hB (Exists.intro a0 (And.intro hat (And.intro ha ho)))) hnR
        cases hstep.2 with | intro PhiUA hUA =>
        cases SnapshotMap.mem_dom_exists ha_own with | intro PhiA hQA =>
        have hUeqA := Option.some.inj (Eq.trans hUA.1.symm (hsub a0.owner PhiA hQA))
        cases hnr with | intro PhiUB0 hUB0 =>
        have hUeqB0 := Option.some.inj (Eq.trans hUB0.1.symm (by rw [hbt]; exact hsub B PhiB hQB))
        exact snapChain_extend ha
          (And.intro hstep.1 (Exists.intro PhiUA (And.intro (by rw [hUeqA]; exact hQA) hUA.2)))
          (Exists.intro PhiUB0 (And.intro (by rw [hUeqB0, hbt]; exact hQB) hUB0.2))
    have hchQ : SnapChain Q x := by rw [<- h3.2.2.2.2.2]; exact hwalk x1 xs hx1_ch hx1t h3.2.2.2.2.1
    have hownQ : LMem x.owner Q.dom := by
      by_cases ho : LMem x.owner Q.dom
      . exact ho
      . exact absurd (And.intro hB (Exists.intro x (And.intro hxt (And.intro hchQ ho)))) hnR
    exact And.intro hchQ hownQ
  intro B x hB hxt hch
  have hmem12 : LMem B Q1.dom \/ LMem B Q2.dom := by
    have hs := ((snapUnion Q1 Q2).mem_dom_iff B).1 hB
    cases hg1 : Q1.get B with
    | some _ => exact Or.inl (SnapshotMap.get_some_mem hg1)
    | none =>
      dsimp only [snapUnion] at hs; rw [hg1] at hs
      cases hg2 : Q2.get B with
      | none => rw [hg2] at hs; cases hs
      | some _ => exact Or.inr (SnapshotMap.get_some_mem hg2)
  by_cases hc1 : LMem B Q1.dom /\ Not (IsSnapReceptionist Q1 B)
  . have h1 := hcollapse Q1 hsub1 hpf1 B x hc1.1 hc1.2 hxt hch
    exact And.intro (snapSub_dom hsub1 h1.2) (snapRelevant_mono hsub1 (hpf1 B x hc1.1 hxt h1.1 h1.2))
  . by_cases hc2 : LMem B Q2.dom /\ Not (IsSnapReceptionist Q2 B)
    . have h2 := hcollapse Q2 hsub2 hpf2 B x hc2.1 hc2.2 hxt hch
      exact And.intro (snapSub_dom hsub2 h2.2) (snapRelevant_mono hsub2 (hpf2 B x hc2.1 hxt h2.1 h2.2))
    . refine hcross B x hmem12 hxt hch ?_ ?_
      . by_cases h1 : LMem B Q1.dom
        . refine Or.inr ?_
          by_cases hr1 : IsSnapReceptionist Q1 B
          . exact hr1
          . exact absurd (And.intro h1 hr1) hc1
        . exact Or.inl h1
      . by_cases h2 : LMem B Q2.dom
        . refine Or.inr ?_
          by_cases hr2 : IsSnapReceptionist Q2 B
          . exact hr2
          . exact absurd (And.intro h2 hr2) hc2
        . exact Or.inl h2

/-- Lemma 8.5: combining a potentially finalized snapshot `Q1` with a second snapshot `Q2`
    taken cleanly (every boundary `SnapChain` targeting a receptionist or `Q2`-actor is closed and
    relevant in the union) yields a `Finalized` union that is `StronglyFinalized` in `E`. -/
theorem lemma8_5_potFin_staged_extension (E : Exec) {tf : Nat} (htf : tf <= E.len)
    (Q1 Q2 : SnapshotMap) (tSnap : ActorId -> Nat)
    (hrec : forall A PhiA, (snapUnion Q1 Q2).get A = some PhiA ->
      tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA)
    (hagree : AgreeOnIntersect Q1 Q2)
    (hpf1 : IsPotentiallyFinalized Q1) (hpf2 : IsPotentiallyFinalized Q2)
    (hcross : forall B x, (LMem B Q1.dom \/ LMem B Q2.dom) -> x.target = B ->
      SnapChain (snapUnion Q1 Q2) x ->
      (Not (LMem B Q1.dom) \/ IsSnapReceptionist Q1 B) ->
      (Not (LMem B Q2.dom) \/ IsSnapReceptionist Q2 B) ->
      LMem x.owner (snapUnion Q1 Q2).dom /\ SnapRelevant (snapUnion Q1 Q2) x) :
    Finalized (snapUnion Q1 Q2) /\ StronglyFinalized (snapUnion Q1 Q2) := by
  have hfin := lemma8_4_potFin_union_closed hagree hpf1 hpf2 hcross
  exact And.intro hfin (theorem6_14_finalized_implies_stronglyFinalized E htf (snapUnion Q1 Q2) tSnap hrec hfin)

/-- Theorem 8.6 (Cooperative Finalization Safety): for potentially finalized `Q1, Q2` recorded
    before `tf` whose union closes boundary receptionists, every actor in `Q1 U Q2` forms a
    `ClosedBlocked` set and is `OperTerminated` at `tf`; independently, every actor in `Q1` with no
    dependency on receptionists of `Q1` is `OperTerminated` at `tf` without waiting for `Q2`. -/
theorem theorem8_6_cooperative_finalization_safety (E : Exec) {tf : Nat} (htf : tf <= E.len)
    (Q1 Q2 : SnapshotMap) (tSnap1 tSnapU : ActorId -> Nat)
    (hrec1 : forall A PhiA, Q1.get A = some PhiA -> tSnap1 A < tf /\ E.evAt (tSnap1 A) = Event.snapshot A PhiA)
    (hrecU : forall A PhiA, (snapUnion Q1 Q2).get A = some PhiA ->
      tSnapU A < tf /\ E.evAt (tSnapU A) = Event.snapshot A PhiA)
    (hagree : AgreeOnIntersect Q1 Q2)
    (hpf1 : IsPotentiallyFinalized Q1) (hpf2 : IsPotentiallyFinalized Q2)
    (hcross : forall B x, (LMem B Q1.dom \/ LMem B Q2.dom) -> x.target = B ->
      SnapChain (snapUnion Q1 Q2) x ->
      (Not (LMem B Q1.dom) \/ IsSnapReceptionist Q1 B) ->
      (Not (LMem B Q2.dom) \/ IsSnapReceptionist Q2 B) ->
      LMem x.owner (snapUnion Q1 Q2).dom /\ SnapRelevant (snapUnion Q1 Q2) x) :
    (ClosedBlocked (E.cfgAt tf) (snapUnion Q1 Q2).dom /\
      forall B, LMem B (snapUnion Q1 Q2).dom -> OperTerminated (E.cfgAt tf) B) /\
    (forall B, LMem B Q1.dom -> (forall R, DependsOn Q1 B R -> Not (IsSnapReceptionist Q1 R)) ->
      ActorFinalizedIn Q1 B /\ OperTerminated (E.cfgAt tf) B) := by
  have hfinU := (lemma8_5_potFin_staged_extension E htf Q1 Q2 tSnapU hrecU hagree hpf1 hpf2 hcross).1
  have hsafe := corollary6_11_safety E htf (snapUnion Q1 Q2) tSnapU hrecU hfinU
  refine And.intro hsafe (fun B hB hnoR => ?_)
  exact And.intro (lemma8_2_potFin_nonRecept_dependsOn_closed hpf1 hB hnoR).2.1
    (lemma8_3_potFin_nonRecept_blocked E htf Q1 tSnap1 hrec1 hpf1 hB hnoR).2.2

/-- Corollary 8.7 (Cooperative Liveness): if `S1 ++ S2` is `ClosedBlocked` at `t0 <= tf` and
    subsets `Q1` (`S1`) and `Q2` (`S2`) take snapshots in `[t0, tf)`, then both `Q1` and `Q2` are
    `IsPotentiallyFinalized` and `snapUnion Q1 Q2` is `Finalized`. -/
theorem corollary8_7_cooperative_liveness_and_closure (E : Exec) {t0 tf : Nat}
    (h0f : t0 <= tf) (htf : tf <= E.len)
    {S1 S2 : List ActorId} (hcb0 : ClosedBlocked (E.cfgAt t0) (S1 ++ S2))
    (Q1 Q2 : SnapshotMap) (tSnap : ActorId -> Nat)
    (hagree : AgreeOnIntersect Q1 Q2)
    (hdom1 : forall A, LMem A Q1.dom <-> LMem A S1)
    (hdom2 : forall A, LMem A Q2.dom <-> LMem A S2)
    (hsnap : forall A PhiA, (snapUnion Q1 Q2).get A = some PhiA ->
      LMem A (S1 ++ S2) /\ t0 <= tSnap A /\ tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) :
    Finalized (snapUnion Q1 Q2) /\ IsPotentiallyFinalized Q1 /\ IsPotentiallyFinalized Q2 := by
  have hdomU : forall A, LMem A (snapUnion Q1 Q2).dom <-> LMem A (S1 ++ S2) := by
    intro A
    have hmemU : LMem A (snapUnion Q1 Q2).dom <-> LMem A Q1.dom \/ LMem A Q2.dom := by
      constructor
      . intro hA
        have hs := ((snapUnion Q1 Q2).mem_dom_iff A).1 hA
        cases hg1 : Q1.get A with
        | some _ => exact Or.inl (SnapshotMap.get_some_mem hg1)
        | none =>
          dsimp only [snapUnion] at hs; rw [hg1] at hs
          cases hg2 : Q2.get A with
          | none => rw [hg2] at hs; cases hs
          | some _ => exact Or.inr (SnapshotMap.get_some_mem hg2)
      . intro h
        cases h with
        | inl h1 => exact snapSub_dom (snapSub_union_left Q1 Q2) h1
        | inr h2 => exact snapSub_dom (snapSub_union_right hagree) h2
    rw [hmemU]; dsimp only [LMem]; rw [List.mem_append]
    exact Iff.intro (fun h => h.elim (fun h1 => Or.inl ((hdom1 A).1 h1)) (fun h2 => Or.inr ((hdom2 A).1 h2)))
      (fun h => h.elim (fun h1 => Or.inl ((hdom1 A).2 h1)) (fun h2 => Or.inr ((hdom2 A).2 h2)))
  have hfinU := theorem6_12_liveness E h0f htf hcb0 (snapUnion Q1 Q2) tSnap hdomU hsnap
  refine And.intro hfinU (And.intro ?_ ?_)
  . intro B x hB hxt hch hown
    have hsub1 := snapSub_union_left Q1 Q2
    have hr := (hfinU B x (snapSub_dom hsub1 hB) hxt (snapChain_mono hsub1 hch)).2
    cases hr with | intro PhiA h1 => cases h1 with | intro PhiB h2 => cases h2 with | intro n hn =>
    cases SnapshotMap.mem_dom_exists hown with | intro PhiQA hQA =>
    cases SnapshotMap.mem_dom_exists hB with | intro PhiQB hQB =>
    have hAeq := Option.some.inj (Eq.trans (hsub1 x.owner PhiQA hQA).symm hn.1)
    have hQB' : (snapUnion Q1 Q2).get x.target = some PhiQB := by rw [hxt]; exact hsub1 B PhiQB hQB
    have hBeq := Option.some.inj (Eq.trans hQB'.symm hn.2.1)
    exact Exists.intro PhiQA (Exists.intro PhiQB (Exists.intro n
      (And.intro hQA (And.intro (by rw [hxt]; exact hQB) (by rw [hAeq, hBeq]; exact hn.2.2)))))
  . intro B x hB hxt hch hown
    have hsub2 := snapSub_union_right hagree
    have hr := (hfinU B x (snapSub_dom hsub2 hB) hxt (snapChain_mono hsub2 hch)).2
    cases hr with | intro PhiA h1 => cases h1 with | intro PhiB h2 => cases h2 with | intro n hn =>
    cases SnapshotMap.mem_dom_exists hown with | intro PhiQA hQA =>
    cases SnapshotMap.mem_dom_exists hB with | intro PhiQB hQB =>
    have hAeq := Option.some.inj (Eq.trans (hsub2 x.owner PhiQA hQA).symm hn.1)
    have hQB' : (snapUnion Q1 Q2).get x.target = some PhiQB := by rw [hxt]; exact hsub2 B PhiQB hQB
    have hBeq := Option.some.inj (Eq.trans hQB'.symm hn.2.1)
    exact Exists.intro PhiQA (Exists.intro PhiQB (Exists.intro n
      (And.intro hQA (And.intro (by rw [hxt]; exact hQB) (by rw [hAeq, hBeq]; exact hn.2.2)))))

end OpenSystemsAndCooperativeDetection

/-! ## Section 2: Repaired Summary Construction and Cooperative Detection -/

section SummaryConstructionAndAtlas

/-- Collision-free fake reference object linking receptionist `A` to summary actor `B`, using
    `tokOffset + pairNat A B` (`[PlyukhinAgha22-P2-3]`). -/
def fakeRefob (tokOffset : Nat) (A B : ActorId) : Refob :=
  Refob.mk (tokOffset + pairNat A B) A B

/-- Distinct actor pairs `(A, B)` never collide in fake-refob token space. -/
theorem fakeRefob_tok_inj {tokOffset A1 B1 A2 B2 : Nat}
    (h : (fakeRefob tokOffset A1 B1).tok = (fakeRefob tokOffset A2 B2).tok) :
    A1 = A2 /\ B1 = B2 :=
  pairNat_inj (Nat.add_left_cancel h)

/-- Lower bound on tokens generated by `fakeRefob`. -/
theorem fakeRefob_ge_offset (tokOffset A B : Nat) :
    tokOffset <= (fakeRefob tokOffset A B).tok :=
  Nat.le_add_right tokOffset (pairNat A B)

private theorem mem_snapAllRefs_of_fact_m4 {Q : SnapshotMap} {A : ActorId} {Phi : KnowledgeSet}
    {f : Fact} {x : Refob} (hA : Q.get A = some Phi) (hf : LMem f Phi)
    (hx : LMem x (factRefs f)) : LMem x (snapAllRefs Q) := by
  unfold snapAllRefs
  rw [LMem, List.mem_flatMap]
  refine Exists.intro A (And.intro (SnapshotMap.get_some_mem hA) ?_)
  rw [hA]
  exact List.mem_flatMap.2 (Exists.intro f (And.intro hf hx))

/-- Freshness condition on `tokOffset` relative to snapshot map `Q`: every refob occurring in `Q`
    has token strictly smaller than `tokOffset`. -/
def FreshTokOffset (tokOffset : Nat) (Q : SnapshotMap) : Prop :=
  forall r, LMem r (snapAllRefs Q) -> r.tok < tokOffset

/-- Upper bound over all reference-object tokens occurring in `Q`. -/
def maxRefTok (Q : SnapshotMap) : Nat :=
  (snapAllRefs Q).foldl (fun acc r => max acc r.tok) 0

/-- `maxRefTok Q + 1` is always a fresh token offset for `Q`. -/
theorem freshTokOffset_succ_maxRefTok (Q : SnapshotMap) : FreshTokOffset (maxRefTok Q + 1) Q := by
  have hfold : forall (l : List Refob) (init : Nat) (r : Refob),
      LMem r l -> r.tok <= l.foldl (fun acc x => max acc x.tok) init := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro init r hr
      dsimp only [List.foldl]
      cases hr with
      | head =>
        have hmono : forall (ys : List Refob) (a : Nat), a <= ys.foldl (fun acc y => max acc y.tok) a := by
          intro ys
          induction ys with
          | nil => intro a; exact Nat.le_refl a
          | cons y ys' ihy =>
            intro a
            exact Nat.le_trans (Nat.le_max_left _ _) (ihy (max a y.tok))
        exact Nat.le_trans (Nat.le_max_right init x.tok) (hmono xs (max init x.tok))
      | tail _ ht => exact ih (max init x.tok) r ht
  intro r hr
  exact Nat.lt_succ_of_le (hfold (snapAllRefs Q) 0 r hr)

/-- Boundary target predicate: `B` is either a snapshot receptionist of `Q` or outside `Q.dom`. -/
def isBoundaryTargetB (Q : SnapshotMap) (B : ActorId) : Bool :=
  isSnapReceptionistB Q B || !Q.dom.contains B

/-- Soundness/completeness of `isBoundaryTargetB`. -/
theorem isBoundaryTargetB_eq_true_iff (Q : SnapshotMap) (B : ActorId) :
    isBoundaryTargetB Q B = true <-> IsSnapReceptionist Q B \/ Not (LMem B Q.dom) := by
  unfold isBoundaryTargetB
  simp only [Bool.or_eq_true, Bool.not_eq_true', <- Bool.not_eq_true,
    List.contains_iff_mem, isSnapReceptionistB_eq_true_iff]

/-- Fact retention filter for `snapSummary`: keeps outgoing `active`/`createdUsing`/`sent` facts
    targeting boundary actors (receptionists or external actors) and incoming
    `created`/`released`/`received` facts at receptionists of `Q`. -/
def isSummaryKeptFactB (Q : SnapshotMap) (owner : ActorId) (f : Fact) : Bool :=
  match f with
  | .active x => isBoundaryTargetB Q x.target
  | .createdUsing x y => isBoundaryTargetB Q x.target && isBoundaryTargetB Q y.target
  | .sent x _ => isBoundaryTargetB Q x.target
  | .created x => (x.target == owner) && isSnapReceptionistB Q owner
  | .released x => (x.target == owner) && isSnapReceptionistB Q owner
  | .received x _ => (x.target == owner) && isSnapReceptionistB Q owner
  | .unreleased _ => false

/-- Actor retention filter for `snapSummary`: retains all receptionists of `Q` and all actors in
    `Q.dom` storing at least one kept summary fact (`[PlyukhinAgha22-P2-4]`). -/
def inSummaryDomB (Q : SnapshotMap) (A : ActorId) : Bool :=
  isSnapReceptionistB Q A ||
    match Q.get A with
    | some Phi => Phi.any (isSummaryKeptFactB Q A)
    | none => false

private theorem inSummaryDomB_imp_mem_dom {Q : SnapshotMap} {A : ActorId}
    (h : inSummaryDomB Q A = true) : LMem A Q.dom := by
  unfold inSummaryDomB at h
  cases (Bool.or_eq_true _ _).mp h with
  | inl hr => exact ((isSnapReceptionistB_eq_true_iff Q A).1 hr).1
  | inr ha =>
    cases hg : Q.get A with
    | none => rw [hg] at ha; cases ha
    | some _ => exact SnapshotMap.get_some_mem hg

/-- Outgoing fake facts emitted at receptionist `owner` linking it to dependent summary actors. -/
def summaryFakeOut (tokOffset : Nat) (Q : SnapshotMap) (owner : ActorId) : KnowledgeSet :=
  if isSnapReceptionistB Q owner then
    Q.dom.flatMap (fun B =>
      if !(owner == B) && inSummaryDomB Q B && dependsOnB Q B owner then
        [Fact.active (fakeRefob tokOffset owner B), Fact.sent (fakeRefob tokOffset owner B) 0]
      else [])
  else []

/-- Incoming fake facts emitted at summary actor `owner` for dependent receptionists of `Q`. -/
def summaryFakeIn (tokOffset : Nat) (Q : SnapshotMap) (owner : ActorId) : KnowledgeSet :=
  if inSummaryDomB Q owner then
    Q.dom.flatMap (fun A =>
      if !(A == owner) && isSnapReceptionistB Q A && dependsOnB Q owner A then
        [Fact.created (fakeRefob tokOffset A owner), Fact.received (fakeRefob tokOffset A owner) 0]
      else [])
  else []

/-- Explicit zero-send facts emitted for active boundary capabilities lacking stored `Sent`
    records (`[PlyukhinAgha22-P2-3]`). -/
def summaryZeroSent (Q : SnapshotMap) (owner : ActorId) (Phi : KnowledgeSet) : KnowledgeSet :=
  (snapAllRefs Q).filterMap (fun x =>
    if (x.owner == owner) && isBoundaryTargetB Q x.target &&
        Phi.contains (Fact.active x) && !hasAnySentB Phi x then
      some (Fact.sent x 0)
    else none)

/-- Explicit zero-receive facts emitted at receptionists lacking stored `Received` records
    (`[PlyukhinAgha22-P2-3]`). -/
def summaryZeroRecv (Q : SnapshotMap) (owner : ActorId) (Phi : KnowledgeSet) : KnowledgeSet :=
  if isSnapReceptionistB Q owner then
    (snapAllRefs Q).filterMap (fun x =>
      if (x.target == owner) && !hasAnyRecvB Phi x then
        some (Fact.received x 0)
      else none)
  else []

/-- Explicit summary knowledge set for actor `owner` in `Q` with token offset `tokOffset`,
    combining fake dependency refobs, explicit `0` `Sent`/`Received` facts, and filtered real facts. -/
def summaryFacts (tokOffset : Nat) (Q : SnapshotMap) (owner : ActorId) (Phi : KnowledgeSet) :
    KnowledgeSet :=
  summaryFakeOut tokOffset Q owner ++ summaryFakeIn tokOffset Q owner ++
    summaryZeroSent Q owner Phi ++ summaryZeroRecv Q owner Phi ++
    Phi.filter (isSummaryKeptFactB Q owner)

/-- Definition 8.8 (repaired): computable summary snapshot map `snapSummary tokOffset Q`. -/
def snapSummary (tokOffset : Nat) (Q : SnapshotMap) : SnapshotMap where
  dom := Q.dom.filter (inSummaryDomB Q)
  get := fun A =>
    if inSummaryDomB Q A then
      match Q.get A with
      | some Phi => some (summaryFacts tokOffset Q A Phi)
      | none => none
    else none
  dom_nodup := nodup_filter_list (inSummaryDomB Q) Q.dom_nodup
  mem_dom_iff := fun A => by
    simp only [LMem, List.mem_filter]
    constructor
    . intro h
      have hs := (Q.mem_dom_iff A).1 h.1
      rw [h.2]
      cases hg : Q.get A with
      | none => rw [hg] at hs; cases hs
      | some _ => rfl
    . intro hs
      cases hc : inSummaryDomB Q A with
      | false => rw [hc] at hs; cases hs
      | true =>
        rw [hc] at hs
        refine And.intro (inSummaryDomB_imp_mem_dom hc) rfl

/-- Domain characterization of `snapSummary`. -/
theorem mem_snapSummary_dom_iff (tokOffset : Nat) (Q : SnapshotMap) (A : ActorId) :
    LMem A (snapSummary tokOffset Q).dom <-> inSummaryDomB Q A = true := by
  dsimp only [snapSummary, LMem]
  rw [List.mem_filter]
  exact Iff.intro (fun h => h.2) (fun h => And.intro (inSummaryDomB_imp_mem_dom h) h)

/-- Lookup characterization of `snapSummary`. -/
theorem snapSummary_get_eq {tokOffset : Nat} {Q : SnapshotMap} {A : ActorId}
    (hdom : inSummaryDomB Q A = true) {Phi : KnowledgeSet} (hQ : Q.get A = some Phi) :
    (snapSummary tokOffset Q).get A = some (summaryFacts tokOffset Q A Phi) := by
  dsimp only [snapSummary]; rw [hdom, hQ]; rfl

private theorem mem_summaryFakeOut_iff {tokOffset : Nat} {Q : SnapshotMap} {owner : ActorId} {f : Fact} :
    LMem f (summaryFakeOut tokOffset Q owner) <->
      IsSnapReceptionist Q owner /\ Exists fun B => LMem B Q.dom /\ Not (owner = B) /\
        inSummaryDomB Q B = true /\ DependsOn Q B owner /\
        (f = Fact.active (fakeRefob tokOffset owner B) \/
         f = Fact.sent (fakeRefob tokOffset owner B) 0) := by
  unfold summaryFakeOut
  cases hrec : isSnapReceptionistB Q owner with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Iff.intro (fun h => by cases h)
      (fun h => absurd ((isSnapReceptionistB_eq_true_iff Q owner).2 h.1) (by rw [hrec]; decide))
  | true =>
    simp only [ite_true, LMem, List.mem_flatMap]
    have hR := (isSnapReceptionistB_eq_true_iff Q owner).1 hrec
    constructor
    . intro h
      cases h with | intro B hB =>
      by_cases hcond : (!(owner == B) && inSummaryDomB Q B && dependsOnB Q B owner) = true
      . have h2 := hB.2
        simp only [hcond, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h2
        simp only [Bool.and_eq_true, Bool.not_eq_true', <- Bool.not_eq_true,
          beq_iff_eq, dependsOnB_eq_true_iff] at hcond
        exact And.intro hR (Exists.intro B (And.intro hB.1
          (And.intro hcond.1.1 (And.intro hcond.1.2 (And.intro hcond.2 h2)))))
      . have hf := Bool.eq_false_iff.2 hcond
        have h2 := hB.2; simp only [hf, Bool.false_eq_true, ite_false] at h2; cases h2
    . intro h
      cases h.2 with | intro B hB =>
      refine Exists.intro B (And.intro hB.1 ?_)
      have hcond : (!(owner == B) && inSummaryDomB Q B && dependsOnB Q B owner) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', <- Bool.not_eq_true,
          beq_iff_eq, dependsOnB_eq_true_iff]
        exact And.intro (And.intro hB.2.1 hB.2.2.1) hB.2.2.2.1
      simp only [hcond, ite_true, List.mem_cons, List.not_mem_nil, or_false]
      exact hB.2.2.2.2

private theorem mem_summaryFakeIn_iff {tokOffset : Nat} {Q : SnapshotMap} {owner : ActorId} {f : Fact} :
    LMem f (summaryFakeIn tokOffset Q owner) <->
      inSummaryDomB Q owner = true /\ Exists fun A => LMem A Q.dom /\ Not (A = owner) /\
        IsSnapReceptionist Q A /\ DependsOn Q owner A /\
        (f = Fact.created (fakeRefob tokOffset A owner) \/
         f = Fact.received (fakeRefob tokOffset A owner) 0) := by
  unfold summaryFakeIn
  cases hin : inSummaryDomB Q owner with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Iff.intro (fun h => by cases h) (fun h => by cases h.1)
  | true =>
    simp only [ite_true, LMem, List.mem_flatMap]
    constructor
    . intro h
      cases h with | intro A hA =>
      by_cases hcond : (!(A == owner) && isSnapReceptionistB Q A && dependsOnB Q owner A) = true
      . have h2 := hA.2
        simp only [hcond, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h2
        simp only [Bool.and_eq_true, Bool.not_eq_true', <- Bool.not_eq_true,
          beq_iff_eq, isSnapReceptionistB_eq_true_iff, dependsOnB_eq_true_iff] at hcond
        exact And.intro trivial (Exists.intro A (And.intro hA.1
          (And.intro hcond.1.1 (And.intro hcond.1.2 (And.intro hcond.2 h2)))))
      . have hf := Bool.eq_false_iff.2 hcond
        have h2 := hA.2; simp only [hf, Bool.false_eq_true, ite_false] at h2; cases h2
    . intro h
      cases h.2 with | intro A hA =>
      refine Exists.intro A (And.intro hA.1 ?_)
      have hcond : (!(A == owner) && isSnapReceptionistB Q A && dependsOnB Q owner A) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', <- Bool.not_eq_true,
          beq_iff_eq, isSnapReceptionistB_eq_true_iff, dependsOnB_eq_true_iff]
        exact And.intro (And.intro hA.2.1 hA.2.2.1) hA.2.2.2.1
      simp only [hcond, ite_true, List.mem_cons, List.not_mem_nil, or_false]
      exact hA.2.2.2.2

private theorem mem_summaryZeroSent_iff {Q : SnapshotMap} {owner : ActorId}
    {Phi : KnowledgeSet} {f : Fact} :
    LMem f (summaryZeroSent Q owner Phi) <->
      Exists fun x => LMem x (snapAllRefs Q) /\ x.owner = owner /\
        isBoundaryTargetB Q x.target = true /\ LMem (Fact.active x) Phi /\
        hasAnySentB Phi x = false /\ f = Fact.sent x 0 := by
  unfold summaryZeroSent; rw [LMem, List.mem_filterMap]
  constructor
  . intro h
    cases h with | intro x hx =>
    by_cases hc : ((x.owner == owner) && isBoundaryTargetB Q x.target &&
        Phi.contains (Fact.active x) && !hasAnySentB Phi x) = true
    . have h2 := hx.2; simp only [hc, ite_true, Option.some.injEq] at h2
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true'] at hc
      exact Exists.intro x (And.intro hx.1 (And.intro hc.1.1.1 (And.intro hc.1.1.2
        (And.intro hc.1.2 (And.intro hc.2 h2.symm)))))
    . have hf := Bool.eq_false_iff.2 hc
      have h2 := hx.2; simp only [hf, Bool.false_eq_true, ite_false] at h2; cases h2
  . intro h
    cases h with | intro x hx =>
    refine Exists.intro x (And.intro hx.1 ?_)
    have hc : ((x.owner == owner) && isBoundaryTargetB Q x.target &&
        Phi.contains (Fact.active x) && !hasAnySentB Phi x) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true']
      exact And.intro (And.intro (And.intro hx.2.1 hx.2.2.1) hx.2.2.2.1) hx.2.2.2.2.1
    simp only [hc, ite_true, Option.some.injEq]; exact hx.2.2.2.2.2.symm

private theorem mem_summaryZeroRecv_iff {Q : SnapshotMap} {owner : ActorId}
    {Phi : KnowledgeSet} {f : Fact} :
    LMem f (summaryZeroRecv Q owner Phi) <->
      IsSnapReceptionist Q owner /\ Exists fun x => LMem x (snapAllRefs Q) /\
        x.target = owner /\ hasAnyRecvB Phi x = false /\ f = Fact.received x 0 := by
  unfold summaryZeroRecv
  cases hrec : isSnapReceptionistB Q owner with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Iff.intro (fun h => by cases h)
      (fun h => absurd ((isSnapReceptionistB_eq_true_iff Q owner).2 h.1) (by rw [hrec]; decide))
  | true =>
    simp only [ite_true, LMem, List.mem_filterMap]
    have hR := (isSnapReceptionistB_eq_true_iff Q owner).1 hrec
    constructor
    . intro h
      cases h with | intro x hx =>
      by_cases hc : ((x.target == owner) && !hasAnyRecvB Phi x) = true
      . have h2 := hx.2; simp only [hc, ite_true, Option.some.injEq] at h2
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        exact And.intro hR (Exists.intro x (And.intro hx.1 (And.intro hc.1 (And.intro hc.2 h2.symm))))
      . have hf := Bool.eq_false_iff.2 hc
        have h2 := hx.2; simp only [hf, Bool.false_eq_true, ite_false] at h2; cases h2
    . intro h
      cases h.2 with | intro x hx =>
      refine Exists.intro x (And.intro hx.1 ?_)
      have hc : ((x.target == owner) && !hasAnyRecvB Phi x) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true']
        exact And.intro hx.2.1 hx.2.2.1
      simp only [hc, ite_true, Option.some.injEq]; exact hx.2.2.2.symm

private theorem mem_summaryFacts_split {tokOffset : Nat} {Q : SnapshotMap} {owner : ActorId}
    {Phi : KnowledgeSet} {f : Fact} :
    LMem f (summaryFacts tokOffset Q owner Phi) <->
      LMem f (summaryFakeOut tokOffset Q owner) \/
      LMem f (summaryFakeIn tokOffset Q owner) \/
      LMem f (summaryZeroSent Q owner Phi) \/
      LMem f (summaryZeroRecv Q owner Phi) \/
      (LMem f Phi /\ isSummaryKeptFactB Q owner f = true) := by
  unfold summaryFacts
  simp only [LMem, List.mem_append, List.mem_filter, or_assoc]

private theorem mem_summaryFacts_active {tokOffset : Nat} {Q : SnapshotMap} {owner : ActorId}
    {Phi : KnowledgeSet} {x : Refob} (hlt : x.tok < tokOffset) :
    LMem (Fact.active x) (summaryFacts tokOffset Q owner Phi) <->
      LMem (Fact.active x) Phi /\ isBoundaryTargetB Q x.target = true := by
  rw [mem_summaryFacts_split]
  constructor
  . intro h
    cases h with
    | inl hfo =>
      exfalso; cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro B hB =>
      cases hB.2.2.2.2 with
      | inl heq =>
        have htok : x.tok = (fakeRefob tokOffset owner B).tok := by rw [Fact.active.inj heq]
        exact absurd hlt (by rw [htok]; exact Nat.not_lt_of_ge (fakeRefob_ge_offset tokOffset owner B))
      | inr heq => cases heq
    | inr h1 =>
      cases h1 with
      | inl hfi =>
        exfalso; cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro _ hA =>
        cases hA.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
      | inr h2 =>
        cases h2 with
        | inl hzs => cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz => cases hz.2.2.2.2.2
        | inr h3 =>
          cases h3 with
          | inl hzr => cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz => cases hz.2.2.2
          | inr hkr => exact And.intro hkr.1 hkr.2
  . intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro h.1 h.2))))

private theorem mem_summaryFacts_createdUsing {tokOffset : Nat} {Q : SnapshotMap} {owner : ActorId}
    {Phi : KnowledgeSet} {x y : Refob} :
    LMem (Fact.createdUsing x y) (summaryFacts tokOffset Q owner Phi) <->
      LMem (Fact.createdUsing x y) Phi /\
        isBoundaryTargetB Q x.target = true /\ isBoundaryTargetB Q y.target = true := by
  rw [mem_summaryFacts_split]
  constructor
  . intro h
    cases h with
    | inl hfo =>
      exfalso; cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro _ hB =>
      cases hB.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
    | inr h1 =>
      cases h1 with
      | inl hfi =>
        exfalso; cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro _ hA =>
        cases hA.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
      | inr h2 =>
        cases h2 with
        | inl hzs => cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz => cases hz.2.2.2.2.2
        | inr h3 =>
          cases h3 with
          | inl hzr => cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz => cases hz.2.2.2
          | inr hkr =>
            have hk := (Bool.and_eq_true _ _).mp hkr.2
            exact And.intro hkr.1 hk
  . intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro h.1 ((Bool.and_eq_true _ _).mpr h.2)))))

private theorem mem_summaryFacts_created {tokOffset : Nat} {Q : SnapshotMap} {owner : ActorId}
    {Phi : KnowledgeSet} {x : Refob} (hlt : x.tok < tokOffset) :
    LMem (Fact.created x) (summaryFacts tokOffset Q owner Phi) <->
      LMem (Fact.created x) Phi /\ x.target = owner /\ IsSnapReceptionist Q owner := by
  rw [mem_summaryFacts_split]
  constructor
  . intro h
    cases h with
    | inl hfo =>
      exfalso; cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro _ hB =>
      cases hB.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
    | inr h1 =>
      cases h1 with
      | inl hfi =>
        exfalso; cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro A hA =>
        cases hA.2.2.2.2 with
        | inl heq =>
          have htok : x.tok = (fakeRefob tokOffset A owner).tok := by rw [Fact.created.inj heq]
          exact absurd hlt (by rw [htok]; exact Nat.not_lt_of_ge (fakeRefob_ge_offset tokOffset A owner))
        | inr heq => cases heq
      | inr h2 =>
        cases h2 with
        | inl hzs => cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz => cases hz.2.2.2.2.2
        | inr h3 =>
          cases h3 with
          | inl hzr => cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz => cases hz.2.2.2
          | inr hkr =>
            have hk := (Bool.and_eq_true _ _).mp hkr.2
            exact And.intro hkr.1 (And.intro (beq_iff_eq.1 hk.1)
              ((isSnapReceptionistB_eq_true_iff Q owner).1 hk.2))
  . intro h
    have hk : isSummaryKeptFactB Q owner (Fact.created x) = true := by
      dsimp only [isSummaryKeptFactB]; rw [Bool.and_eq_true]
      exact And.intro (beq_iff_eq.2 h.2.1) ((isSnapReceptionistB_eq_true_iff Q owner).2 h.2.2)
    exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro h.1 hk))))

private theorem mem_summaryFacts_released {tokOffset : Nat} {Q : SnapshotMap} {owner : ActorId}
    {Phi : KnowledgeSet} {x : Refob} :
    LMem (Fact.released x) (summaryFacts tokOffset Q owner Phi) <->
      LMem (Fact.released x) Phi /\ x.target = owner /\ IsSnapReceptionist Q owner := by
  rw [mem_summaryFacts_split]
  constructor
  . intro h
    cases h with
    | inl hfo =>
      exfalso; cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro _ hB =>
      cases hB.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
    | inr h1 =>
      cases h1 with
      | inl hfi =>
        exfalso; cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro _ hA =>
        cases hA.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
      | inr h2 =>
        cases h2 with
        | inl hzs => cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz => cases hz.2.2.2.2.2
        | inr h3 =>
          cases h3 with
          | inl hzr => cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz => cases hz.2.2.2
          | inr hkr =>
            have hk := (Bool.and_eq_true _ _).mp hkr.2
            exact And.intro hkr.1 (And.intro (beq_iff_eq.1 hk.1)
              ((isSnapReceptionistB_eq_true_iff Q owner).1 hk.2))
  . intro h
    have hk : isSummaryKeptFactB Q owner (Fact.released x) = true := by
      dsimp only [isSummaryKeptFactB]; rw [Bool.and_eq_true]
      exact And.intro (beq_iff_eq.2 h.2.1) ((isSnapReceptionistB_eq_true_iff Q owner).2 h.2.2)
    exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro h.1 hk))))

private theorem derives_summaryFacts_sent_iff {tokOffset : Nat} {Q : SnapshotMap} {owner : ActorId}
    {Phi : KnowledgeSet} {x : Refob} (hlt : x.tok < tokOffset)
    (hb : isBoundaryTargetB Q x.target = true) (n : Nat) :
    Derives (summaryFacts tokOffset Q owner Phi) (Fact.sent x n) <-> Derives Phi (Fact.sent x n) := by
  have hmem_gt : forall m, 0 < m ->
      (LMem (Fact.sent x m) (summaryFacts tokOffset Q owner Phi) <-> LMem (Fact.sent x m) Phi) := by
    intro m hm; rw [mem_summaryFacts_split]; constructor
    . intro h
      cases h with
      | inl hfo =>
        exfalso; cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro B hB =>
        cases hB.2.2.2.2 with
        | inl heq => cases heq
        | inr heq =>
          have htok : x.tok = (fakeRefob tokOffset owner B).tok := by rw [(Fact.sent.inj heq).1]
          exact absurd hlt (by rw [htok]; exact Nat.not_lt_of_ge (fakeRefob_ge_offset tokOffset owner B))
      | inr h1 =>
        cases h1 with
        | inl hfi =>
          exfalso; cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro _ hA =>
          cases hA.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
        | inr h2 =>
          cases h2 with
          | inl hzs =>
            cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz =>
            have hn0 := (Fact.sent.inj hz.2.2.2.2.2).2; omega
          | inr h3 =>
            cases h3 with
            | inl hzr => cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz => cases hz.2.2.2
            | inr hkr => exact hkr.1
    . intro hmP
      exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro hmP hb))))
  have hkept_any : forall m, LMem (Fact.sent x m) Phi ->
      LMem (Fact.sent x m) (summaryFacts tokOffset Q owner Phi) := fun m hm =>
    (mem_summaryFacts_split).2 (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hm hb)))))
  constructor
  . intro hd
    cases hd with
    | inl hm =>
      rw [mem_summaryFacts_split] at hm
      cases hm with
      | inl hfo =>
        exfalso; cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro B hB =>
        cases hB.2.2.2.2 with
        | inl heq => cases heq
        | inr heq =>
          have htok : x.tok = (fakeRefob tokOffset owner B).tok := by rw [(Fact.sent.inj heq).1]
          exact absurd hlt (by rw [htok]; exact Nat.not_lt_of_ge (fakeRefob_ge_offset tokOffset owner B))
      | inr h1 =>
        cases h1 with
        | inl hfi =>
          exfalso; cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro _ hA =>
          cases hA.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
        | inr h2 =>
          cases h2 with
          | inl hzs =>
            cases (mem_summaryZeroSent_iff.1 hzs) with | intro y hy =>
            cases Fact.sent.inj hy.2.2.2.2.2 with
            | intro hxy hn0 =>
              rw [hxy]
              exact Or.inr (And.intro hn0 hy.2.2.2.2.1)
          | inr h3 =>
            cases h3 with
            | inl hzr => cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz => cases hz.2.2.2
            | inr hkr => exact Or.inl hkr.1
    | inr hz =>
      refine Or.inr (And.intro hz.1 ?_)
      rw [hasAnySentB_eq_false_iff] at hz; rw [hasAnySentB_eq_false_iff]
      intro m hmP; exact hz.2 m (hkept_any m hmP)
  . intro hd
    cases hd with
    | inl hm => exact Or.inl (hkept_any n hm)
    | inr hz =>
      cases hz.1
      by_cases hzs : LMem (Fact.sent x 0) (summaryZeroSent Q owner Phi)
      . exact Or.inl (mem_summaryFacts_split.2 (Or.inr (Or.inr (Or.inl hzs))))
      . refine Or.inr (And.intro rfl ?_)
        rw [hasAnySentB_eq_false_iff]
        intro m hmS
        by_cases hm0 : m = 0
        . subst hm0; rw [mem_summaryFacts_split] at hmS
          cases hmS with
          | inl hfo =>
            cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro B hB =>
            cases hB.2.2.2.2 with
            | inl heq => cases heq
            | inr heq =>
              have htok : x.tok = (fakeRefob tokOffset owner B).tok := by rw [(Fact.sent.inj heq).1]
              exact absurd hlt (by rw [htok]; exact Nat.not_lt_of_ge (fakeRefob_ge_offset tokOffset owner B))
          | inr h1 =>
            cases h1 with
            | inl hfi =>
              cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro _ hA =>
              cases hA.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
            | inr h2 =>
              cases h2 with
              | inl hzs' => exact absurd hzs' hzs
              | inr h3 =>
                cases h3 with
                | inl hzr => cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz => cases hz.2.2.2
                | inr hkr => exact ((hasAnySentB_eq_false_iff Phi x).1 hz.2 0 hkr.1).elim
        . exact ((hasAnySentB_eq_false_iff Phi x).1 hz.2 m ((hmem_gt m (Nat.pos_of_ne_zero hm0)).1 hmS)).elim

private theorem derives_summaryFacts_recv_iff {tokOffset : Nat} {Q : SnapshotMap} {owner : ActorId}
    {Phi : KnowledgeSet} {x : Refob} (hlt : x.tok < tokOffset)
    (hxt : x.target = owner) (hrec : IsSnapReceptionist Q owner) (n : Nat) :
    Derives (summaryFacts tokOffset Q owner Phi) (Fact.received x n) <-> Derives Phi (Fact.received x n) := by
  have hk_prop : forall m, isSummaryKeptFactB Q owner (Fact.received x m) = true := fun m => by
    dsimp only [isSummaryKeptFactB]; rw [Bool.and_eq_true]
    exact And.intro (beq_iff_eq.2 hxt) ((isSnapReceptionistB_eq_true_iff Q owner).2 hrec)
  have hkept_any : forall m, LMem (Fact.received x m) Phi ->
      LMem (Fact.received x m) (summaryFacts tokOffset Q owner Phi) := fun m hm =>
    mem_summaryFacts_split.2 (Or.inr (Or.inr (Or.inr (Or.inr (And.intro hm (hk_prop m))))))
  have hmem_gt : forall m, 0 < m ->
      (LMem (Fact.received x m) (summaryFacts tokOffset Q owner Phi) <-> LMem (Fact.received x m) Phi) := by
    intro m hm; rw [mem_summaryFacts_split]; constructor
    . intro h
      cases h with
      | inl hfo =>
        exfalso; cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro _ hB =>
        cases hB.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
      | inr h1 =>
        cases h1 with
        | inl hfi =>
          exfalso; cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro A hA =>
          cases hA.2.2.2.2 with
          | inl heq => cases heq
          | inr heq =>
            have htok : x.tok = (fakeRefob tokOffset A owner).tok := by rw [(Fact.received.inj heq).1]
            exact absurd hlt (by rw [htok]; exact Nat.not_lt_of_ge (fakeRefob_ge_offset tokOffset A owner))
        | inr h2 =>
          cases h2 with
          | inl hzs => cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz => cases hz.2.2.2.2.2
          | inr h3 =>
            cases h3 with
            | inl hzr =>
              cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz =>
              have hn0 := (Fact.received.inj hz.2.2.2).2; omega
            | inr hkr => exact hkr.1
    . intro hmP; exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro hmP (hk_prop m)))))
  constructor
  . intro hd
    cases hd with
    | inl hm =>
      rw [mem_summaryFacts_split] at hm
      cases hm with
      | inl hfo =>
        exfalso; cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro _ hB =>
        cases hB.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
      | inr h1 =>
        cases h1 with
        | inl hfi =>
          exfalso; cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro A hA =>
          cases hA.2.2.2.2 with
          | inl heq => cases heq
          | inr heq =>
            have htok : x.tok = (fakeRefob tokOffset A owner).tok := by rw [(Fact.received.inj heq).1]
            exact absurd hlt (by rw [htok]; exact Nat.not_lt_of_ge (fakeRefob_ge_offset tokOffset A owner))
        | inr h2 =>
          cases h2 with
          | inl hzs => cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz => cases hz.2.2.2.2.2
          | inr h3 =>
            cases h3 with
            | inl hzr =>
              cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hy =>
              cases Fact.received.inj hy.2.2.2 with
              | intro hxy hn0 =>
                rw [hxy]
                exact Or.inr (And.intro hn0 hy.2.2.1)
            | inr hkr => exact Or.inl hkr.1
    | inr hz =>
      refine Or.inr (And.intro hz.1 ?_)
      rw [hasAnyRecvB_eq_false_iff] at hz; rw [hasAnyRecvB_eq_false_iff]
      intro m hmP; exact hz.2 m (hkept_any m hmP)
  . intro hd
    cases hd with
    | inl hm => exact Or.inl (hkept_any n hm)
    | inr hz =>
      cases hz.1
      by_cases hzr : LMem (Fact.received x 0) (summaryZeroRecv Q owner Phi)
      . exact Or.inl (mem_summaryFacts_split.2 (Or.inr (Or.inr (Or.inr (Or.inl hzr)))))
      . refine Or.inr (And.intro rfl ?_)
        rw [hasAnyRecvB_eq_false_iff]
        intro m hmS
        by_cases hm0 : m = 0
        . subst hm0; rw [mem_summaryFacts_split] at hmS
          cases hmS with
          | inl hfo =>
            cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro _ hB =>
            cases hB.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
          | inr h1 =>
            cases h1 with
            | inl hfi =>
              cases (mem_summaryFakeIn_iff.1 hfi).2 with | intro A hA =>
              cases hA.2.2.2.2 with
              | inl heq => cases heq
              | inr heq =>
                have htok : x.tok = (fakeRefob tokOffset A owner).tok := by rw [(Fact.received.inj heq).1]
                exact absurd hlt (by rw [htok]; exact Nat.not_lt_of_ge (fakeRefob_ge_offset tokOffset A owner))
            | inr h2 =>
              cases h2 with
              | inl hzs => cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz' => cases hz'.2.2.2.2.2
              | inr h3 =>
                cases h3 with
                | inl hzr' => exact absurd hzr' hzr
                | inr hkr => exact ((hasAnyRecvB_eq_false_iff Phi x).1 hz.2 0 hkr.1).elim
        . exact ((hasAnyRecvB_eq_false_iff Phi x).1 hz.2 m ((hmem_gt m (Nat.pos_of_ne_zero hm0)).1 hmS)).elim

/-- Lemma 8.9: under `FreshTokOffset tokOffset Q`, `snapSummary tokOffset Q` preserves domain
    containment (`<= Q.dom`), has the exact same receptionists as `Q`, and preserves
    `IsPotentiallyFinalized`. -/
theorem lemma8_9_summary_potFin {tokOffset : Nat} {Q : SnapshotMap}
    (hfresh : FreshTokOffset tokOffset Q) (hpf : IsPotentiallyFinalized Q) :
    (forall A, LMem A (snapSummary tokOffset Q).dom -> LMem A Q.dom) /\
    (forall R, IsSnapReceptionist (snapSummary tokOffset Q) R <-> IsSnapReceptionist Q R) /\
    IsPotentiallyFinalized (snapSummary tokOffset Q) := by
  let S := snapSummary tokOffset Q
  have hsubdom : forall A, LMem A S.dom -> LMem A Q.dom := fun A hA =>
    inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q A).1 hA)
  have hfake_rel : forall f B, LMem B S.dom -> f.target = B -> tokOffset <= f.tok ->
      SnapChain S f -> Exists fun A => IsSnapReceptionist Q A /\ Not (A = B) /\
        DependsOn Q B A /\ f = fakeRefob tokOffset A B /\
        LMem A S.dom /\ SnapRelevant S f := by
    intro f B _ hft hge hch
    cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiSB h3 =>
    have hxs_nil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        exfalso
        have hlast : forall a b bs, SnapChainSteps S a (b :: bs) ->
            Exists fun PhiA => Exists fun u => S.get u.owner = some PhiA /\
              LMem (Fact.createdUsing u (chainEnd a (b :: bs))) PhiA := by
          intro a b bs hst; induction bs generalizing a b with
          | nil =>
            cases hst with | cons hstep _ _ =>
            cases hstep.2 with | intro PhiA hA => exact Exists.intro PhiA (Exists.intro a hA)
          | cons c cs ih => cases hst with | cons _ _ hrest => exact ih b c hrest
        cases hlast x1 y ys h3.2.2.2.2.1 with | intro PhiA hA => cases hA with | intro u hu =>
        rw [h3.2.2.2.2.2] at hu
        have hu_mem := (mem_snapSummary_dom_iff tokOffset Q u.owner).1 (SnapshotMap.get_some_mem hu.1)
        cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hu_mem) with | intro PhiQA hQA =>
        rw [snapSummary_get_eq hu_mem hQA, Option.some.injEq] at hu
        rw [<- hu.1] at hu
        have hcuQ := (mem_summaryFacts_createdUsing.1 hu.2).1
        have hflt := hfresh f (mem_snapAllRefs_of_fact_m4 hQA hcuQ (List.Mem.tail _ (List.Mem.head _)))
        exact absurd hflt (Nat.not_lt_of_ge hge)
    have hx1f : x1 = f := by rw [hxs_nil] at h3; exact h3.2.2.2.2.2
    rw [hx1f] at h3
    have hB_in := (mem_snapSummary_dom_iff tokOffset Q f.target).1 (SnapshotMap.get_some_mem h3.1)
    cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hB_in) with | intro PhiQB hQB =>
    have hSBeq : PhiSB = summaryFacts tokOffset Q f.target PhiQB :=
      Option.some.inj (Eq.trans h3.1.symm (snapSummary_get_eq hB_in hQB))
    rw [hSBeq, mem_summaryFacts_split] at h3
    cases h3.2.2.1 with
    | inl hfo =>
      cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro _ hB' =>
      cases hB'.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
    | inr h1 =>
      cases h1 with
      | inl hfi =>
        have hfi' := mem_summaryFakeIn_iff.1 hfi
        cases hfi'.2 with | intro A hA =>
        cases hA.2.2.2.2 with
        | inr heq => cases heq
        | inl heq =>
          have hf_eq : f = fakeRefob tokOffset A B := by rw [Fact.created.inj heq, hft]
          have hAR_in : inSummaryDomB Q A = true := by
            unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q A).2 hA.2.2.1]; rfl
          have hAS : LMem A S.dom := (mem_snapSummary_dom_iff tokOffset Q A).2 hAR_in
          cases SnapshotMap.mem_dom_exists hA.1 with | intro PhiQA hQA =>
          have hSA := @snapSummary_get_eq tokOffset Q A hAR_in PhiQA hQA
          have hB_in' : inSummaryDomB Q B = true := by rw [<- hft]; exact hB_in
          have hSB := @snapSummary_get_eq tokOffset Q B hB_in' PhiQB (by rw [<- hft]; exact hQB)
          have hdepBA : DependsOn Q B A := by rw [<- hft]; exact hA.2.2.2.1
          have hneAB : Not (A = B) := by rw [<- hft]; exact hA.2.1
          have hBm : LMem B Q.dom := inSummaryDomB_imp_mem_dom hB_in'
          have hfo_mem : LMem (Fact.active f) (summaryFacts tokOffset Q A PhiQA) /\
              LMem (Fact.sent f 0) (summaryFacts tokOffset Q A PhiQA) := by
            have hmk : forall ff, (ff = Fact.active (fakeRefob tokOffset A B) \/
                ff = Fact.sent (fakeRefob tokOffset A B) 0) ->
                LMem ff (summaryFacts tokOffset Q A PhiQA) := fun ff hff =>
              mem_summaryFacts_split.2 (Or.inl (mem_summaryFakeOut_iff.2
                (And.intro hA.2.2.1 (Exists.intro B (And.intro hBm
                  (And.intro hneAB (And.intro hB_in' (And.intro hdepBA hff))))))))
            rw [hf_eq]; exact And.intro (hmk _ (Or.inl rfl)) (hmk _ (Or.inr rfl))
          have hfi_mem : LMem (Fact.received f 0) (summaryFacts tokOffset Q B PhiQB) :=
            mem_summaryFacts_split.2 (Or.inr (Or.inl (mem_summaryFakeIn_iff.2
              (And.intro hB_in' (Exists.intro A (And.intro hA.1
                (And.intro hneAB (And.intro hA.2.2.1 (And.intro hdepBA
                  (Or.inr (by rw [hf_eq])))))))))))
          have hr : SnapRelevant S f := Exists.intro (summaryFacts tokOffset Q A PhiQA)
            (Exists.intro (summaryFacts tokOffset Q B PhiQB) (Exists.intro 0
              (And.intro (by rw [hf_eq]; exact hSA) (And.intro (by rw [hf_eq]; exact hSB)
                (And.intro hfo_mem.1 (And.intro (Or.inl hfo_mem.2) (Or.inl hfi_mem)))))))
          exact Exists.intro A (And.intro hA.2.2.1 (And.intro hneAB
            (And.intro hdepBA (And.intro hf_eq (And.intro hAS hr)))))
      | inr h2 =>
        cases h2 with
        | inl hzs => cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz => cases hz.2.2.2.2.2
        | inr h3 =>
          cases h3 with
          | inl hzr => cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz => cases hz.2.2.2
          | inr hkr =>
            have hflt := hfresh f (mem_snapAllRefs_of_fact_m4 hQB hkr.1 (List.Mem.head _))
            exact absurd hflt (Nat.not_lt_of_ge hge)
  have hreal_rev : forall x, x.tok < tokOffset -> SnapChain S x ->
      SnapChain Q x /\ IsSnapReceptionist Q x.target := by
    intro x hlt hch
    cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiSB h3 =>
    have hB_in := (mem_snapSummary_dom_iff tokOffset Q x.target).1 (SnapshotMap.get_some_mem h3.1)
    cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hB_in) with | intro PhiQB hQB =>
    have hSBeq : PhiSB = summaryFacts tokOffset Q x.target PhiQB :=
      Option.some.inj (Eq.trans h3.1.symm (snapSummary_get_eq hB_in hQB))
    have hx1_lt : x1.tok < tokOffset := by
      cases xs with
      | nil => have hx1eq : x1 = x := h3.2.2.2.2.2; rw [hx1eq]; exact hlt
      | cons y _ =>
        have hstep1 : SnapChainStep S x1 y := by cases h3.2.2.2.2.1 with | cons hs _ _ => exact hs
        cases hstep1.2 with | intro PhiSA hSA =>
        have hA_in := (mem_snapSummary_dom_iff tokOffset Q x1.owner).1 (SnapshotMap.get_some_mem hSA.1)
        cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hA_in) with | intro PhiQA hQA =>
        rw [snapSummary_get_eq hA_in hQA, Option.some.injEq] at hSA
        rw [<- hSA.1] at hSA
        exact hfresh x1 (mem_snapAllRefs_of_fact_m4 hQA (mem_summaryFacts_createdUsing.1 hSA.2).1 (List.Mem.head _))
    rw [hSBeq] at h3
    have hcre := (mem_summaryFacts_created hx1_lt).1 h3.2.2.1
    have hrecB : IsSnapReceptionist Q x.target := hcre.2.2
    have hnr1 : Not (LMem (Fact.released x1) PhiQB) := fun hr =>
      h3.2.2.2.1 ((mem_summaryFacts_released).2 (And.intro hr (And.intro h3.2.1 hrecB)))
    have hx1Q := snapChain_singleton (by rw [h3.2.1]; exact hQB) hcre.1 hnr1
    have hwalk : forall a as, SnapChain Q a -> a.target = x.target -> SnapChainSteps S a as ->
        SnapChain Q (chainEnd a as) := by
      intro a as ha hat hst; induction hst with
      | nil _ => exact ha
      | @cons a0 b0 _ hstep hnr _ ih =>
        have hbt : b0.target = x.target := Eq.trans hstep.1.symm hat
        apply ih _ hbt
        cases hstep.2 with | intro PhiSA hSA =>
        have hA_in := (mem_snapSummary_dom_iff tokOffset Q a0.owner).1 (SnapshotMap.get_some_mem hSA.1)
        cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hA_in) with | intro PhiQA hQA =>
        rw [snapSummary_get_eq hA_in hQA, Option.some.injEq] at hSA
        rw [<- hSA.1] at hSA
        have hcuQ := (mem_summaryFacts_createdUsing.1 hSA.2).1
        cases hnr with | intro PhiSB0 hSB0 =>
        have hB0eq : PhiSB0 = summaryFacts tokOffset Q x.target PhiQB :=
          Option.some.inj (Eq.trans hSB0.1.symm (by rw [hbt]; exact snapSummary_get_eq hB_in hQB))
        have hnr_b0 : Not (LMem (Fact.released b0) PhiQB) := fun hr =>
          hSB0.2 (by rw [hB0eq]; exact mem_summaryFacts_released.2 (And.intro hr (And.intro hbt hrecB)))
        exact snapChain_extend ha (And.intro hstep.1 (Exists.intro PhiQA (And.intro hQA hcuQ)))
          (Exists.intro PhiQB (And.intro (by rw [hbt]; exact hQB) hnr_b0))
    exact And.intro (by rw [<- h3.2.2.2.2.2]; exact hwalk x1 xs hx1Q h3.2.1 h3.2.2.2.2.1) hrecB
  have hreal_fwd : forall x, SnapChain Q x -> IsSnapReceptionist Q x.target -> SnapChain S x := by
    intro x hch hrecT
    have hB_in : inSummaryDomB Q x.target = true := by
      unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q x.target).2 hrecT]; rfl
    cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiQB h3 =>
    have hx1_lt := hfresh x1 (mem_snapAllRefs_of_fact_m4 h3.1 h3.2.2.1 (List.Mem.head _))
    have hcreS : LMem (Fact.created x1) (summaryFacts tokOffset Q x.target PhiQB) :=
      (mem_summaryFacts_created hx1_lt).2 (And.intro h3.2.2.1 (And.intro h3.2.1 hrecT))
    have hnrS : Not (LMem (Fact.released x1) (summaryFacts tokOffset Q x.target PhiQB)) := fun hr =>
      h3.2.2.2.1 (mem_summaryFacts_released.1 hr).1
    have hSx1 : S.get x1.target = some (summaryFacts tokOffset Q x.target PhiQB) := by
      rw [h3.2.1]; exact @snapSummary_get_eq tokOffset Q x.target hB_in PhiQB h3.1
    have hx1S := snapChain_singleton hSx1 hcreS hnrS
    have hwalk : forall a as, SnapChain S a -> a.target = x.target -> SnapChainSteps Q a as ->
        SnapChain S (chainEnd a as) := by
      intro a as ha hat hst; induction hst with
      | nil _ => exact ha
      | @cons a0 b0 _ hstep hnr _ ih =>
        have hbt : b0.target = x.target := Eq.trans hstep.1.symm hat
        apply ih _ hbt
        cases hstep.2 with | intro PhiQA hQA =>
        have hbt1 : isBoundaryTargetB Q a0.target = true :=
          (isBoundaryTargetB_eq_true_iff Q a0.target).2 (Or.inl (by rw [hat]; exact hrecT))
        have hbt2 : isBoundaryTargetB Q b0.target = true :=
          (isBoundaryTargetB_eq_true_iff Q b0.target).2 (Or.inl (by rw [hbt]; exact hrecT))
        have hcuS : LMem (Fact.createdUsing a0 b0) (summaryFacts tokOffset Q a0.owner PhiQA) :=
          mem_summaryFacts_createdUsing.2 (And.intro hQA.2 (And.intro hbt1 hbt2))
        have hA_in : inSummaryDomB Q a0.owner = true := by
          unfold inSummaryDomB; rw [hQA.1]; apply (Bool.or_eq_true _ _).mpr; right
          exact List.any_eq_true.2 (Exists.intro (Fact.createdUsing a0 b0)
            (And.intro hQA.2 ((Bool.and_eq_true _ _).mpr (And.intro hbt1 hbt2))))
        cases hnr with | intro PhiQB0 hQB0 =>
        have hnrS0 : Not (LMem (Fact.released b0) (summaryFacts tokOffset Q b0.target PhiQB0)) := fun hr =>
          hQB0.2 (mem_summaryFacts_released.1 hr).1
        exact snapChain_extend ha
          (And.intro hstep.1 (Exists.intro (summaryFacts tokOffset Q a0.owner PhiQA)
            (And.intro (@snapSummary_get_eq tokOffset Q a0.owner hA_in PhiQA hQA.1) hcuS)))
          (Exists.intro (summaryFacts tokOffset Q b0.target PhiQB0)
            (And.intro (@snapSummary_get_eq tokOffset Q b0.target (by rw [hbt]; exact hB_in) PhiQB0 hQB0.1) hnrS0))
    rw [<- h3.2.2.2.2.2]; exact hwalk x1 xs hx1S h3.2.1 h3.2.2.2.2.1
  refine And.intro hsubdom (And.intro (fun R => Iff.intro ?_ ?_) ?_)
  . intro hSR
    cases hSR.2 with | intro x hx =>
    by_cases hge : tokOffset <= x.tok
    . exfalso
      cases hfake_rel x R hSR.1 hx.1 hge hx.2.1 with | intro A hA =>
      have hown : x.owner = A := by rw [hA.2.2.2.1]; rfl
      exact hx.2.2 (by rw [hown]; exact hA.2.2.2.2.1)
    . exact (hreal_rev x (Nat.lt_of_not_ge hge) hx.2.1).2 |> fun h => by rw [<- hx.1]; exact h
  . intro hR
    have hR_in : LMem R S.dom := (mem_snapSummary_dom_iff tokOffset Q R).2 (by
      unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q R).2 hR]; rfl)
    cases hR.2 with | intro x hx =>
    exact And.intro hR_in (Exists.intro x (And.intro hx.1 (And.intro
      (hreal_fwd x hx.2.1 (by rw [hx.1]; exact hR)) (fun hs => hx.2.2 (hsubdom x.owner hs)))))
  . intro B x hB hxt hch hown
    by_cases hge : tokOffset <= x.tok
    . cases hfake_rel x B hB hxt hge hch with | intro _ hA => exact hA.2.2.2.2.2
    . have hlt := Nat.lt_of_not_ge hge
      have hQ := hreal_rev x hlt hch
      have hownQ := hsubdom x.owner hown
      have hrQ := hpf B x (hsubdom B hB) hxt hQ.1 hownQ
      cases hrQ with | intro PhiQA h1 => cases h1 with | intro PhiQB h2 => cases h2 with | intro n hn =>
      have hA_in := (mem_snapSummary_dom_iff tokOffset Q x.owner).1 hown
      have hB_in := (mem_snapSummary_dom_iff tokOffset Q B).1 hB
      have hbdT := (isBoundaryTargetB_eq_true_iff Q x.target).2 (Or.inl hQ.2)
      have hactS := (mem_summaryFacts_active (owner := x.owner) hlt).2 (And.intro hn.2.2.1 hbdT)
      have hsentS := (derives_summaryFacts_sent_iff (owner := x.owner) hlt hbdT n).2 hn.2.2.2.1
      have hrecvS := (derives_summaryFacts_recv_iff (owner := x.target) hlt rfl hQ.2 n).2 hn.2.2.2.2
      exact Exists.intro (summaryFacts tokOffset Q x.owner PhiQA)
        (Exists.intro (summaryFacts tokOffset Q x.target PhiQB) (Exists.intro n
          (And.intro (snapSummary_get_eq hA_in hn.1)
            (And.intro (snapSummary_get_eq (by rw [hxt]; exact hB_in) hn.2.1)
              (And.intro hactS (And.intro hsentS hrecvS))))))

/-- Lemma 8.10: under `FreshTokOffset tokOffset Q`, `snapSummary tokOffset Q` preserves `DependsOn`
    dependencies from any retained summary actor `B in (snapSummary tokOffset Q).dom` to any
    receptionist `A` of `Q`. -/
theorem lemma8_10_summary_dependsOn_preservation {tokOffset : Nat} {Q : SnapshotMap}
    (hfresh : FreshTokOffset tokOffset Q) {B A : ActorId}
    (hB : LMem B (snapSummary tokOffset Q).dom) (hA : IsSnapReceptionist Q A)
    (hdep : DependsOn Q B A) : DependsOn (snapSummary tokOffset Q) B A := by
  by_cases hAB : A = B
  . rw [hAB]; exact DependsOn.refl
  . have hB_in := (mem_snapSummary_dom_iff tokOffset Q B).1 hB
    cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hB_in) with | intro PhiQB hQB =>
    let f := fakeRefob tokOffset A B
    have hcre : LMem (Fact.created f) (summaryFacts tokOffset Q B PhiQB) :=
      mem_summaryFacts_split.2 (Or.inr (Or.inl (mem_summaryFakeIn_iff.2
        (And.intro hB_in (Exists.intro A (And.intro hA.1
          (And.intro hAB (And.intro hA (And.intro hdep (Or.inl rfl))))))))))
    have hnr : Not (LMem (Fact.released f) (summaryFacts tokOffset Q B PhiQB)) := by
      intro hr
      have hrl := (mem_summaryFacts_released.1 hr).1
      have hflt := hfresh f (mem_snapAllRefs_of_fact_m4 hQB hrl (List.Mem.head _))
      exact Nat.not_lt_of_ge (fakeRefob_ge_offset tokOffset A B) hflt
    have hch : SnapChain (snapSummary tokOffset Q) f :=
      snapChain_singleton (snapSummary_get_eq hB_in hQB) hcre hnr
    exact DependsOn.step DependsOn.refl rfl rfl hch

private theorem snapChain_union_real_mem {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hf1 : FreshTokOffset tokOffset Q1) (hf2 : FreshTokOffset tokOffset Q2) {x : Refob}
    (hch : SnapChain (snapUnion Q1 Q2) x) : x.tok < tokOffset := by
  cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiUB h3 =>
  cases xs with
  | nil =>
    have hx1eq : x1 = x := h3.2.2.2.2.2; have hcrex : LMem (Fact.created x) PhiUB := by rw [<- hx1eq]; exact h3.2.2.1
    have hU := h3.1; dsimp only [snapUnion] at hU
    cases hg1 : Q1.get x.target with
    | some Phi1 => rw [hg1, Option.some.injEq] at hU; subst hU
                   exact hf1 x (mem_snapAllRefs_of_fact_m4 hg1 hcrex (List.Mem.head _))
    | none => rw [hg1] at hU; exact hf2 x (mem_snapAllRefs_of_fact_m4 hU hcrex (List.Mem.head _))
  | cons y ys =>
    have hlast : forall a b bs, SnapChainSteps (snapUnion Q1 Q2) a (b :: bs) ->
        Exists fun PhiA => Exists fun u => (snapUnion Q1 Q2).get u.owner = some PhiA /\
          LMem (Fact.createdUsing u (chainEnd a (b :: bs))) PhiA := by
      intro a b bs hst; induction bs generalizing a b with
      | nil =>
        cases hst with | cons hs _ _ => cases hs.2 with | intro PhiA hA => exact Exists.intro PhiA (Exists.intro a hA)
      | cons c cs ih => cases hst with | cons _ _ hrest => exact ih b c hrest
    cases hlast x1 y ys h3.2.2.2.2.1 with | intro PhiA hA => cases hA with | intro u hu =>
    rw [h3.2.2.2.2.2] at hu; have hU := hu.1; dsimp only [snapUnion] at hU
    cases hg1 : Q1.get u.owner with
    | some Phi1 => rw [hg1, Option.some.injEq] at hU; subst hU
                   exact hf1 x (mem_snapAllRefs_of_fact_m4 hg1 hu.2 (List.Mem.tail _ (List.Mem.head _)))
    | none => rw [hg1] at hU; exact hf2 x (mem_snapAllRefs_of_fact_m4 hU hu.2 (List.Mem.tail _ (List.Mem.head _)))

private theorem snapChain_union_summary_fake {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hf1 : FreshTokOffset tokOffset Q1) (hf2 : FreshTokOffset tokOffset Q2) {B : ActorId} {x : Refob}
    (hxt : x.target = B) (hge : tokOffset <= x.tok)
    (hch : SnapChain (snapUnion (snapSummary tokOffset Q1) Q2) x) :
    LMem B (snapSummary tokOffset Q1).dom /\ Exists fun A => IsSnapReceptionist Q1 A /\
      Not (A = B) /\ DependsOn Q1 B A /\ x = fakeRefob tokOffset A B /\
      LMem A (snapSummary tokOffset Q1).dom /\ SnapRelevant (snapUnion (snapSummary tokOffset Q1) Q2) x := by
  let S1 := snapSummary tokOffset Q1
  cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiUB h3 =>
  have hxs_nil : xs = [] := by
    cases xs with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hlast : forall a b bs, SnapChainSteps (snapUnion S1 Q2) a (b :: bs) ->
          Exists fun PhiA => Exists fun u => (snapUnion S1 Q2).get u.owner = some PhiA /\
            LMem (Fact.createdUsing u (chainEnd a (b :: bs))) PhiA := by
        intro a b bs hst; induction bs generalizing a b with
        | nil =>
          cases hst with | cons hs _ _ =>
          cases hs.2 with | intro PhiA hA => exact Exists.intro PhiA (Exists.intro a hA)
        | cons c cs ih => cases hst with | cons _ _ hrest => exact ih b c hrest
      cases hlast x1 y ys h3.2.2.2.2.1 with | intro PhiA hA => cases hA with | intro u hu =>
      rw [h3.2.2.2.2.2] at hu
      have hU := hu.1; dsimp only [snapUnion] at hU
      cases hgS : S1.get u.owner with
      | some PhiS =>
        rw [hgS, Option.some.injEq] at hU; subst hU
        have hu_in := (mem_snapSummary_dom_iff tokOffset Q1 u.owner).1 (SnapshotMap.get_some_mem hgS)
        cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hu_in) with | intro PhiQA hQA =>
        rw [@snapSummary_get_eq tokOffset Q1 u.owner hu_in PhiQA hQA, Option.some.injEq] at hgS
        rw [<- hgS] at hu
        have hflt := hf1 x (mem_snapAllRefs_of_fact_m4 hQA (mem_summaryFacts_createdUsing.1 hu.2).1
          (List.Mem.tail _ (List.Mem.head _)))
        exact absurd hflt (Nat.not_lt_of_ge hge)
      | none =>
        rw [hgS] at hU
        have hflt := hf2 x (mem_snapAllRefs_of_fact_m4 hU hu.2 (List.Mem.tail _ (List.Mem.head _)))
        exact absurd hflt (Nat.not_lt_of_ge hge)
  have hx1x : x1 = x := by rw [hxs_nil] at h3; exact h3.2.2.2.2.2
  rw [hx1x] at h3
  have hU := h3.1; dsimp only [snapUnion] at hU
  cases hgSB : S1.get x.target with
  | none =>
    rw [hgSB] at hU
    exact absurd (hf2 x (mem_snapAllRefs_of_fact_m4 hU h3.2.2.1 (List.Mem.head _))) (Nat.not_lt_of_ge hge)
  | some PhiSB =>
    rw [hgSB, Option.some.injEq] at hU; subst hU
    have hBS1 : LMem B S1.dom := by rw [<- hxt]; exact SnapshotMap.get_some_mem hgSB
    have hB_in := (mem_snapSummary_dom_iff tokOffset Q1 x.target).1 (by rw [hxt]; exact hBS1)
    cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hB_in) with | intro PhiQB hQB =>
    rw [@snapSummary_get_eq tokOffset Q1 x.target hB_in PhiQB hQB, Option.some.injEq] at hgSB
    rw [<- hgSB, mem_summaryFacts_split] at h3
    cases h3.2.2.1 with
    | inl hfo =>
      exfalso; cases (mem_summaryFakeOut_iff.1 hfo).2 with | intro _ hB' =>
      cases hB'.2.2.2.2 with | inl heq => cases heq | inr heq => cases heq
    | inr h1 =>
      cases h1 with
      | inl hfi =>
        have hfi' := mem_summaryFakeIn_iff.1 hfi
        cases hfi'.2 with | intro A hA =>
        cases hA.2.2.2.2 with
        | inr heq => cases heq
        | inl heq =>
          have hf_eq : x = fakeRefob tokOffset A B := by rw [Fact.created.inj heq, hxt]
          have hAR_in : inSummaryDomB Q1 A = true := by
            unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q1 A).2 hA.2.2.1]; rfl
          have hAS : LMem A S1.dom := (mem_snapSummary_dom_iff tokOffset Q1 A).2 hAR_in
          cases SnapshotMap.mem_dom_exists hA.1 with | intro PhiQA hQA =>
          have hSA := @snapSummary_get_eq tokOffset Q1 A hAR_in PhiQA hQA
          have hB_in' : inSummaryDomB Q1 B = true := by rw [<- hxt]; exact hB_in
          have hSB := @snapSummary_get_eq tokOffset Q1 B hB_in' PhiQB (by rw [<- hxt]; exact hQB)
          have hdepBA : DependsOn Q1 B A := by rw [<- hxt]; exact hA.2.2.2.1
          have hneAB : Not (A = B) := by rw [<- hxt]; exact hA.2.1
          have hBm : LMem B Q1.dom := inSummaryDomB_imp_mem_dom hB_in'
          have hfo_mem : LMem (Fact.active x) (summaryFacts tokOffset Q1 A PhiQA) /\
              LMem (Fact.sent x 0) (summaryFacts tokOffset Q1 A PhiQA) := by
            have hmk : forall ff, (ff = Fact.active (fakeRefob tokOffset A B) \/
                ff = Fact.sent (fakeRefob tokOffset A B) 0) ->
                LMem ff (summaryFacts tokOffset Q1 A PhiQA) := fun ff hff =>
              mem_summaryFacts_split.2 (Or.inl (mem_summaryFakeOut_iff.2
                (And.intro hA.2.2.1 (Exists.intro B (And.intro hBm
                  (And.intro hneAB (And.intro hB_in' (And.intro hdepBA hff))))))))
            rw [hf_eq]; exact And.intro (hmk _ (Or.inl rfl)) (hmk _ (Or.inr rfl))
          have hfi_mem : LMem (Fact.received x 0) (summaryFacts tokOffset Q1 B PhiQB) :=
            mem_summaryFacts_split.2 (Or.inr (Or.inl (mem_summaryFakeIn_iff.2
              (And.intro hB_in' (Exists.intro A (And.intro hA.1
                (And.intro hneAB (And.intro hA.2.2.1 (And.intro hdepBA
                  (Or.inr (by rw [hf_eq])))))))))))
          have hsub1 := snapSub_union_left S1 Q2
          have hrel : SnapRelevant (snapUnion S1 Q2) x :=
            Exists.intro (summaryFacts tokOffset Q1 A PhiQA)
              (Exists.intro (summaryFacts tokOffset Q1 B PhiQB) (Exists.intro 0
                (And.intro (by rw [hf_eq]; exact hsub1 A _ hSA)
                  (And.intro (by rw [hf_eq]; exact hsub1 B _ hSB)
                    (And.intro hfo_mem.1 (And.intro (Or.inl hfo_mem.2) (Or.inl hfi_mem)))))))
          exact And.intro hBS1 (Exists.intro A (And.intro hA.2.2.1
            (And.intro hneAB (And.intro hdepBA (And.intro hf_eq (And.intro hAS hrel))))))
      | inr h2 =>
        cases h2 with
        | inl hzs => cases (mem_summaryZeroSent_iff.1 hzs) with | intro _ hz => cases hz.2.2.2.2.2
        | inr h3 =>
          cases h3 with
          | inl hzr => cases (mem_summaryZeroRecv_iff.1 hzr).2 with | intro _ hz => cases hz.2.2.2
          | inr hkr =>
            exact absurd (hf1 x (mem_snapAllRefs_of_fact_m4 hQB hkr.1 (List.Mem.head _)))
              (Nat.not_lt_of_ge hge)

private theorem snapChain_union_summary_real_rev {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1)
    (hf2 : FreshTokOffset tokOffset Q2) {x : Refob} (hlt : x.tok < tokOffset)
    (hch : SnapChain (snapUnion (snapSummary tokOffset Q1) Q2) x) :
    SnapChain (snapUnion Q1 Q2) x /\ isBoundaryTargetB Q1 x.target = true := by
  let S1 := snapSummary tokOffset Q1
  have hsubS1 : forall A, LMem A S1.dom -> LMem A Q1.dom := fun A hA =>
    inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q1 A).1 hA)
  have hsub2 : SnapSub Q2 (snapUnion Q1 Q2) := snapSub_union_right (disjointDom_implies_agreeOnIntersect hdis)
  cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiUB h3 =>
  have hx1_lt : x1.tok < tokOffset := by
    cases xs with
    | nil => have hx1eq : x1 = x := h3.2.2.2.2.2; rw [hx1eq]; exact hlt
    | cons y _ =>
      have hstep1 : SnapChainStep (snapUnion S1 Q2) x1 y := by
        cases h3.2.2.2.2.1 with | cons hs _ _ => exact hs
      cases hstep1.2 with | intro PhiUA hUA =>
      have hU := hUA.1; dsimp only [snapUnion] at hU
      cases hgS : S1.get x1.owner with
      | some PhiS =>
        rw [hgS, Option.some.injEq] at hU; subst hU
        have hA_in := (mem_snapSummary_dom_iff tokOffset Q1 x1.owner).1 (SnapshotMap.get_some_mem hgS)
        cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hA_in) with | intro PhiQA hQA =>
        rw [@snapSummary_get_eq tokOffset Q1 x1.owner hA_in PhiQA hQA, Option.some.injEq] at hgS
        rw [<- hgS] at hUA
        exact hf1 x1 (mem_snapAllRefs_of_fact_m4 hQA (mem_summaryFacts_createdUsing.1 hUA.2).1 (List.Mem.head _))
      | none =>
        rw [hgS] at hU
        exact hf2 x1 (mem_snapAllRefs_of_fact_m4 hU hUA.2 (List.Mem.head _))
  have hbt : isBoundaryTargetB Q1 x.target = true := by
    have hU := h3.1; dsimp only [snapUnion] at hU
    cases hgS : S1.get x.target with
    | some PhiS =>
      rw [hgS, Option.some.injEq] at hU; subst hU
      have hB_in := (mem_snapSummary_dom_iff tokOffset Q1 x.target).1 (SnapshotMap.get_some_mem hgS)
      cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hB_in) with | intro PhiQB hQB =>
      rw [@snapSummary_get_eq tokOffset Q1 x.target hB_in PhiQB hQB, Option.some.injEq] at hgS
      rw [<- hgS] at h3
      have hcre := (mem_summaryFacts_created hx1_lt).1 h3.2.2.1
      exact (isBoundaryTargetB_eq_true_iff Q1 x.target).2 (Or.inl hcre.2.2)
    | none =>
      rw [hgS] at hU
      exact (isBoundaryTargetB_eq_true_iff Q1 x.target).2
        (Or.inr (fun h1 => hdis x.target h1 (SnapshotMap.get_some_mem hU)))
  have hx1_ch : SnapChain (snapUnion Q1 Q2) x1 := by
    have hU := h3.1; dsimp only [snapUnion] at hU
    cases hgS : S1.get x.target with
    | some PhiS =>
      rw [hgS, Option.some.injEq] at hU; subst hU
      have hB_in := (mem_snapSummary_dom_iff tokOffset Q1 x.target).1 (SnapshotMap.get_some_mem hgS)
      cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hB_in) with | intro PhiQB hQB =>
      rw [@snapSummary_get_eq tokOffset Q1 x.target hB_in PhiQB hQB, Option.some.injEq] at hgS
      rw [<- hgS] at h3
      have hcre := (mem_summaryFacts_created hx1_lt).1 h3.2.2.1
      have hnr1 : Not (LMem (Fact.released x1) PhiQB) := fun hr =>
        h3.2.2.2.1 (mem_summaryFacts_released.2 (And.intro hr (And.intro h3.2.1 hcre.2.2)))
      exact snapChain_singleton (by rw [h3.2.1]; exact snapSub_union_left Q1 Q2 x.target PhiQB hQB)
        hcre.1 hnr1
    | none =>
      rw [hgS] at hU
      exact snapChain_singleton (by rw [h3.2.1]; exact hsub2 x.target PhiUB hU) h3.2.2.1 h3.2.2.2.1
  have hwalk : forall a as, SnapChain (snapUnion Q1 Q2) a -> a.target = x.target ->
      SnapChainSteps (snapUnion S1 Q2) a as -> SnapChain (snapUnion Q1 Q2) (chainEnd a as) := by
    intro a as ha hat hst; induction hst with
    | nil _ => exact ha
    | @cons a0 b0 _ hstep hnr _ ih =>
      have hbt0 : b0.target = x.target := Eq.trans hstep.1.symm hat
      apply ih _ hbt0
      have hstepU : SnapChainStep (snapUnion Q1 Q2) a0 b0 := by
        refine And.intro hstep.1 ?_
        cases hstep.2 with | intro PhiUA hUA =>
        have hU := hUA.1; dsimp only [snapUnion] at hU
        cases hgS : S1.get a0.owner with
        | some PhiS =>
          rw [hgS, Option.some.injEq] at hU; subst hU
          have hA_in := (mem_snapSummary_dom_iff tokOffset Q1 a0.owner).1 (SnapshotMap.get_some_mem hgS)
          cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hA_in) with | intro PhiQA hQA =>
          rw [@snapSummary_get_eq tokOffset Q1 a0.owner hA_in PhiQA hQA, Option.some.injEq] at hgS
          rw [<- hgS] at hUA
          exact Exists.intro PhiQA (And.intro (snapSub_union_left Q1 Q2 a0.owner PhiQA hQA)
            (mem_summaryFacts_createdUsing.1 hUA.2).1)
        | none =>
          rw [hgS] at hU
          exact Exists.intro PhiUA (And.intro (hsub2 a0.owner PhiUA hU) hUA.2)
      have hnrU : Exists fun PhiB0 => (snapUnion Q1 Q2).get b0.target = some PhiB0 /\
          Not (LMem (Fact.released b0) PhiB0) := by
        cases hnr with | intro PhiB0 hB0 =>
        have hU := hB0.1; dsimp only [snapUnion] at hU
        cases hgS : S1.get b0.target with
        | some PhiS =>
          rw [hgS, Option.some.injEq] at hU; subst hU
          have hB_in := (mem_snapSummary_dom_iff tokOffset Q1 b0.target).1 (SnapshotMap.get_some_mem hgS)
          cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hB_in) with | intro PhiQB hQB =>
          rw [@snapSummary_get_eq tokOffset Q1 b0.target hB_in PhiQB hQB, Option.some.injEq] at hgS
          have hrecT : IsSnapReceptionist Q1 b0.target := by
            have hT := (isBoundaryTargetB_eq_true_iff Q1 b0.target).1 (by rw [hbt0]; exact hbt)
            cases hT with
            | inl hr => exact hr
            | inr hn1 => exact absurd (inSummaryDomB_imp_mem_dom hB_in) hn1
          have hnr0 : Not (LMem (Fact.released b0) PhiQB) := fun hr =>
            hB0.2 (by rw [<- hgS]; exact mem_summaryFacts_released.2 (And.intro hr (And.intro rfl hrecT)))
          exact Exists.intro PhiQB (And.intro (snapSub_union_left Q1 Q2 b0.target PhiQB hQB) hnr0)
        | none =>
          rw [hgS] at hU
          exact Exists.intro PhiB0 (And.intro (hsub2 b0.target PhiB0 hU) hB0.2)
      exact snapChain_extend ha hstepU hnrU
  exact And.intro (by rw [<- h3.2.2.2.2.2]; exact hwalk x1 xs hx1_ch h3.2.1 h3.2.2.2.2.1) hbt

private theorem snapChain_union_summary_real_fwd {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1) {x : Refob}
    (hbt : isBoundaryTargetB Q1 x.target = true) (hch : SnapChain (snapUnion Q1 Q2) x) :
    SnapChain (snapUnion (snapSummary tokOffset Q1) Q2) x := by
  let S1 := snapSummary tokOffset Q1
  have hsub2S : SnapSub Q2 (snapUnion S1 Q2) :=
    snapSub_union_right (disjointDom_implies_agreeOnIntersect (fun A hA1 hA2 =>
      hdis A (inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q1 A).1 hA1)) hA2))
  cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiUB h3 =>
  have hx1_ch : SnapChain (snapUnion S1 Q2) x1 := by
    have hU := h3.1; dsimp only [snapUnion] at hU
    cases hg1 : Q1.get x.target with
    | some PhiQB =>
      rw [hg1, Option.some.injEq] at hU; subst hU
      have hrecT : IsSnapReceptionist Q1 x.target := by
        cases (isBoundaryTargetB_eq_true_iff Q1 x.target).1 hbt with
        | inl hr => exact hr
        | inr hn1 => exact absurd (SnapshotMap.get_some_mem hg1) hn1
      have hB_in : inSummaryDomB Q1 x.target = true := by
        unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q1 x.target).2 hrecT]; rfl
      have hx1_lt := hf1 x1 (mem_snapAllRefs_of_fact_m4 hg1 h3.2.2.1 (List.Mem.head _))
      have hcreS : LMem (Fact.created x1) (summaryFacts tokOffset Q1 x.target PhiQB) :=
        (mem_summaryFacts_created hx1_lt).2 (And.intro h3.2.2.1 (And.intro h3.2.1 hrecT))
      have hnrS : Not (LMem (Fact.released x1) (summaryFacts tokOffset Q1 x.target PhiQB)) := fun hr =>
        h3.2.2.2.1 (mem_summaryFacts_released.1 hr).1
      have hSx1 : (snapUnion S1 Q2).get x1.target =
          some (summaryFacts tokOffset Q1 x.target PhiQB) := by
        rw [h3.2.1]
        exact snapSub_union_left S1 Q2 x.target _ (@snapSummary_get_eq tokOffset Q1 x.target hB_in PhiQB hg1)
      exact snapChain_singleton hSx1 hcreS hnrS
    | none =>
      rw [hg1] at hU
      exact snapChain_singleton (by rw [h3.2.1]; exact hsub2S x.target PhiUB hU) h3.2.2.1 h3.2.2.2.1
  have hwalk : forall a as, SnapChain (snapUnion S1 Q2) a -> a.target = x.target ->
      SnapChainSteps (snapUnion Q1 Q2) a as -> SnapChain (snapUnion S1 Q2) (chainEnd a as) := by
    intro a as ha hat hst; induction hst with
    | nil _ => exact ha
    | @cons a0 b0 _ hstep hnr _ ih =>
      have hbt0 : b0.target = x.target := Eq.trans hstep.1.symm hat
      apply ih _ hbt0
      have hstepS : SnapChainStep (snapUnion S1 Q2) a0 b0 := by
        refine And.intro hstep.1 ?_
        cases hstep.2 with | intro PhiUA hUA =>
        have hU := hUA.1; dsimp only [snapUnion] at hU
        cases hg1 : Q1.get a0.owner with
        | some PhiQA =>
          rw [hg1, Option.some.injEq] at hU; subst hU
          have hbt1 : isBoundaryTargetB Q1 a0.target = true := by rw [hat]; exact hbt
          have hbt2 : isBoundaryTargetB Q1 b0.target = true := by rw [hbt0]; exact hbt
          have hcuS : LMem (Fact.createdUsing a0 b0) (summaryFacts tokOffset Q1 a0.owner PhiQA) :=
            mem_summaryFacts_createdUsing.2 (And.intro hUA.2 (And.intro hbt1 hbt2))
          have hA_in : inSummaryDomB Q1 a0.owner = true := by
            unfold inSummaryDomB; rw [hg1]; apply (Bool.or_eq_true _ _).mpr; right
            exact List.any_eq_true.2 (Exists.intro (Fact.createdUsing a0 b0)
              (And.intro hUA.2 ((Bool.and_eq_true _ _).mpr (And.intro hbt1 hbt2))))
          exact Exists.intro _ (And.intro (snapSub_union_left S1 Q2 a0.owner _
            (@snapSummary_get_eq tokOffset Q1 a0.owner hA_in PhiQA hg1)) hcuS)
        | none =>
          rw [hg1] at hU
          exact Exists.intro PhiUA (And.intro (hsub2S a0.owner PhiUA hU) hUA.2)
      have hnrS : Exists fun PhiB0 => (snapUnion S1 Q2).get b0.target = some PhiB0 /\
          Not (LMem (Fact.released b0) PhiB0) := by
        cases hnr with | intro PhiB0 hB0 =>
        have hU := hB0.1; dsimp only [snapUnion] at hU
        cases hg1 : Q1.get b0.target with
        | some PhiQB =>
          rw [hg1, Option.some.injEq] at hU; subst hU
          have hrecT : IsSnapReceptionist Q1 b0.target := by
            cases (isBoundaryTargetB_eq_true_iff Q1 b0.target).1 (by rw [hbt0]; exact hbt) with
            | inl hr => exact hr
            | inr hn1 => exact absurd (SnapshotMap.get_some_mem hg1) hn1
          have hB_in : inSummaryDomB Q1 b0.target = true := by
            unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q1 b0.target).2 hrecT]; rfl
          have hnr0 : Not (LMem (Fact.released b0) (summaryFacts tokOffset Q1 b0.target PhiQB)) := fun hr =>
            hB0.2 (mem_summaryFacts_released.1 hr).1
          exact Exists.intro _ (And.intro (snapSub_union_left S1 Q2 b0.target _
            (@snapSummary_get_eq tokOffset Q1 b0.target hB_in PhiQB hg1)) hnr0)
        | none =>
          rw [hg1] at hU
          exact Exists.intro PhiB0 (And.intro (hsub2S b0.target PhiB0 hU) hB0.2)
      exact snapChain_extend ha hstepS hnrS
  rw [<- h3.2.2.2.2.2]; exact hwalk x1 xs hx1_ch h3.2.1 h3.2.2.2.2.1

private theorem snapRelevant_union_summary_rev {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2)
    {x : Refob} (hlt : x.tok < tokOffset) (hbt : isBoundaryTargetB Q1 x.target = true)
    (hrS : SnapRelevant (snapUnion (snapSummary tokOffset Q1) Q2) x) :
    LMem x.owner (snapUnion Q1 Q2).dom /\ SnapRelevant (snapUnion Q1 Q2) x := by
  let S1 := snapSummary tokOffset Q1
  have hsub2 : SnapSub Q2 (snapUnion Q1 Q2) := snapSub_union_right (disjointDom_implies_agreeOnIntersect hdis)
  cases hrS with | intro PhiSA h1 => cases h1 with | intro PhiSB h2 => cases h2 with | intro n hn =>
  have hUA := hn.1; dsimp only [snapUnion] at hUA
  have hUB := hn.2.1; dsimp only [snapUnion] at hUB
  have hown_pair : Exists fun PhiA => (snapUnion Q1 Q2).get x.owner = some PhiA /\
      LMem (Fact.active x) PhiA /\ Derives PhiA (Fact.sent x n) := by
    cases hgSA : S1.get x.owner with
    | some PhiS =>
      rw [hgSA, Option.some.injEq] at hUA; subst hUA
      have hA_in := (mem_snapSummary_dom_iff tokOffset Q1 x.owner).1 (SnapshotMap.get_some_mem hgSA)
      cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hA_in) with | intro PhiQA hQA =>
      rw [@snapSummary_get_eq tokOffset Q1 x.owner hA_in PhiQA hQA, Option.some.injEq] at hgSA
      rw [<- hgSA] at hn
      exact Exists.intro PhiQA (And.intro (snapSub_union_left Q1 Q2 x.owner PhiQA hQA)
        (And.intro ((mem_summaryFacts_active hlt).1 hn.2.2.1).1
          ((derives_summaryFacts_sent_iff hlt hbt n).1 hn.2.2.2.1)))
    | none =>
      rw [hgSA] at hUA
      exact Exists.intro PhiSA (And.intro (hsub2 x.owner PhiSA hUA) (And.intro hn.2.2.1 hn.2.2.2.1))
  have htgt_pair : Exists fun PhiB => (snapUnion Q1 Q2).get x.target = some PhiB /\
      Derives PhiB (Fact.received x n) := by
    cases hgSB : S1.get x.target with
    | some PhiS =>
      rw [hgSB, Option.some.injEq] at hUB; subst hUB
      have hB_in := (mem_snapSummary_dom_iff tokOffset Q1 x.target).1 (SnapshotMap.get_some_mem hgSB)
      cases SnapshotMap.mem_dom_exists (inSummaryDomB_imp_mem_dom hB_in) with | intro PhiQB hQB =>
      rw [@snapSummary_get_eq tokOffset Q1 x.target hB_in PhiQB hQB, Option.some.injEq] at hgSB
      rw [<- hgSB] at hn
      have hrecT : IsSnapReceptionist Q1 x.target := by
        cases (isBoundaryTargetB_eq_true_iff Q1 x.target).1 hbt with
        | inl hr => exact hr
        | inr hn1 => exact absurd (inSummaryDomB_imp_mem_dom hB_in) hn1
      exact Exists.intro PhiQB (And.intro (snapSub_union_left Q1 Q2 x.target PhiQB hQB)
        ((derives_summaryFacts_recv_iff hlt rfl hrecT n).1 hn.2.2.2.2))
    | none =>
      rw [hgSB] at hUB
      exact Exists.intro PhiSB (And.intro (hsub2 x.target PhiSB hUB) hn.2.2.2.2)
  cases hown_pair with | intro PhiA hA => cases htgt_pair with | intro PhiB hB =>
  exact And.intro (SnapshotMap.get_some_mem hA.1)
    (Exists.intro PhiA (Exists.intro PhiB (Exists.intro n
      (And.intro hA.1 (And.intro hB.1 (And.intro hA.2.1 (And.intro hA.2.2 hB.2)))))))

private theorem snapRelevant_union_summary_fwd {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) {x : Refob} (hlt : x.tok < tokOffset)
    (hbt : isBoundaryTargetB Q1 x.target = true) (hrU : SnapRelevant (snapUnion Q1 Q2) x) :
    LMem x.owner (snapUnion (snapSummary tokOffset Q1) Q2).dom /\
      SnapRelevant (snapUnion (snapSummary tokOffset Q1) Q2) x := by
  let S1 := snapSummary tokOffset Q1
  have hsub2S : SnapSub Q2 (snapUnion S1 Q2) :=
    snapSub_union_right (disjointDom_implies_agreeOnIntersect (fun A hA1 hA2 =>
      hdis A (inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q1 A).1 hA1)) hA2))
  cases hrU with | intro PhiUA h1 => cases h1 with | intro PhiUB h2 => cases h2 with | intro n hn =>
  have hUA := hn.1; dsimp only [snapUnion] at hUA
  have hUB := hn.2.1; dsimp only [snapUnion] at hUB
  have hown_pair : Exists fun PhiA => (snapUnion S1 Q2).get x.owner = some PhiA /\
      LMem (Fact.active x) PhiA /\ Derives PhiA (Fact.sent x n) := by
    cases hg1 : Q1.get x.owner with
    | some PhiQA =>
      rw [hg1, Option.some.injEq] at hUA; subst hUA
      have hA_in : inSummaryDomB Q1 x.owner = true := by
        unfold inSummaryDomB; rw [hg1]; apply (Bool.or_eq_true _ _).mpr; right
        exact List.any_eq_true.2 (Exists.intro (Fact.active x) (And.intro hn.2.2.1 hbt))
      have hactS := (mem_summaryFacts_active (owner := x.owner) hlt).2 (And.intro hn.2.2.1 hbt)
      have hsentS := (derives_summaryFacts_sent_iff (owner := x.owner) hlt hbt n).2 hn.2.2.2.1
      exact Exists.intro (summaryFacts tokOffset Q1 x.owner PhiQA)
        (And.intro (snapSub_union_left S1 Q2 x.owner _ (@snapSummary_get_eq tokOffset Q1 x.owner hA_in PhiQA hg1))
          (And.intro hactS hsentS))
    | none =>
      rw [hg1] at hUA
      exact Exists.intro PhiUA (And.intro (hsub2S x.owner PhiUA hUA) (And.intro hn.2.2.1 hn.2.2.2.1))
  have htgt_pair : Exists fun PhiB => (snapUnion S1 Q2).get x.target = some PhiB /\
      Derives PhiB (Fact.received x n) := by
    cases hg1 : Q1.get x.target with
    | some PhiQB =>
      rw [hg1, Option.some.injEq] at hUB; subst hUB
      have hrecT : IsSnapReceptionist Q1 x.target := by
        cases (isBoundaryTargetB_eq_true_iff Q1 x.target).1 hbt with
        | inl hr => exact hr
        | inr hn1 => exact absurd (SnapshotMap.get_some_mem hg1) hn1
      have hB_in : inSummaryDomB Q1 x.target = true := by
        unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q1 x.target).2 hrecT]; rfl
      have hrecvS := (derives_summaryFacts_recv_iff (owner := x.target) hlt rfl hrecT n).2 hn.2.2.2.2
      exact Exists.intro (summaryFacts tokOffset Q1 x.target PhiQB)
        (And.intro (snapSub_union_left S1 Q2 x.target _ (@snapSummary_get_eq tokOffset Q1 x.target hB_in PhiQB hg1))
          hrecvS)
    | none =>
      rw [hg1] at hUB
      exact Exists.intro PhiUB (And.intro (hsub2S x.target PhiUB hUB) hn.2.2.2.2)
  cases hown_pair with | intro PhiA hA => cases htgt_pair with | intro PhiB hB =>
  exact And.intro (SnapshotMap.get_some_mem hA.1)
    (Exists.intro PhiA (Exists.intro PhiB (Exists.intro n
      (And.intro hA.1 (And.intro hB.1 (And.intro hA.2.1 (And.intro hA.2.2 hB.2)))))))

private theorem snapChain_union_nonRecept_collapse {Q1 Q2 : SnapshotMap}
    (hpf1 : IsPotentiallyFinalized Q1) {B : ActorId} {x : Refob}
    (hB : LMem B Q1.dom) (hnR : Not (IsSnapReceptionist Q1 B))
    (hxt : x.target = B) (hch : SnapChain (snapUnion Q1 Q2) x) :
    SnapChain Q1 x /\ LMem x.owner Q1.dom /\ SnapRelevant (snapUnion Q1 Q2) x := by
  have hsub1 := snapSub_union_left Q1 Q2
  cases hch with | intro x1 h1 => cases h1 with | intro xs h2 => cases h2 with | intro PhiUB h3 =>
  cases SnapshotMap.mem_dom_exists hB with | intro PhiB hQB =>
  have hUeqB := Option.some.inj (Eq.trans h3.1.symm (by rw [hxt]; exact hsub1 B PhiB hQB))
  have hQB1 : Q1.get B = some PhiUB := by rw [hUeqB]; exact hQB
  have hx1t : x1.target = B := by rw [h3.2.1, hxt]
  have hx1_ch : SnapChain Q1 x1 := snapChain_singleton (by rw [hx1t]; exact hQB1) h3.2.2.1 h3.2.2.2.1
  have hwalk : forall a as, SnapChain Q1 a -> a.target = B -> SnapChainSteps (snapUnion Q1 Q2) a as ->
      SnapChain Q1 (chainEnd a as) := by
    intro a as ha hat hst; induction hst with
    | nil _ => exact ha
    | @cons a0 b0 _ hstep hnr _ ih =>
      have hbt : b0.target = B := Eq.trans hstep.1.symm hat
      apply ih _ hbt
      have ha_own : LMem a0.owner Q1.dom := by
        by_cases ho : LMem a0.owner Q1.dom
        . exact ho
        . exact absurd (And.intro hB (Exists.intro a0 (And.intro hat (And.intro ha ho)))) hnR
      cases hstep.2 with | intro PhiUA hUA =>
      cases SnapshotMap.mem_dom_exists ha_own with | intro PhiA hQA =>
      have hUeqA := Option.some.inj (Eq.trans hUA.1.symm (hsub1 a0.owner PhiA hQA))
      cases hnr with | intro PhiUB0 hUB0 =>
      have hUeqB0 := Option.some.inj (Eq.trans hUB0.1.symm (by rw [hbt]; exact hsub1 B PhiB hQB))
      exact snapChain_extend ha
        (And.intro hstep.1 (Exists.intro PhiUA (And.intro (by rw [hUeqA]; exact hQA) hUA.2)))
        (Exists.intro PhiUB0 (And.intro (by rw [hUeqB0, hbt]; exact hQB) hUB0.2))
  have hchQ : SnapChain Q1 x := by rw [<- h3.2.2.2.2.2]; exact hwalk x1 xs hx1_ch hx1t h3.2.2.2.2.1
  have hownQ : LMem x.owner Q1.dom := by
    by_cases ho : LMem x.owner Q1.dom
    . exact ho
    . exact absurd (And.intro hB (Exists.intro x (And.intro hxt (And.intro hchQ ho)))) hnR
  exact And.intro hchQ (And.intro hownQ (snapRelevant_mono hsub1 (hpf1 B x hB hxt hchQ hownQ)))

/-- Lemma 8.11: if the union of `snapSummary tokOffset Q1` with disjoint `Q2` is `Finalized`
    (assuming `FreshTokOffset tokOffset` on both snapshots and `IsPotentiallyFinalized Q1`), then
    the full union `snapUnion Q1 Q2` is `Finalized`. -/
theorem lemma8_11_summary_finalized_to_union {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1)
    (hf2 : FreshTokOffset tokOffset Q2) (hpf1 : IsPotentiallyFinalized Q1)
    (hfinS : Finalized (snapUnion (snapSummary tokOffset Q1) Q2)) :
    Finalized (snapUnion Q1 Q2) := by
  let S1 := snapSummary tokOffset Q1
  have hsub2S : SnapSub Q2 (snapUnion S1 Q2) :=
    snapSub_union_right (disjointDom_implies_agreeOnIntersect (fun A hA1 hA2 =>
      hdis A (inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q1 A).1 hA1)) hA2))
  intro B x hB hxt hch
  by_cases hc1 : LMem B Q1.dom /\ Not (IsSnapReceptionist Q1 B)
  . have hc := snapChain_union_nonRecept_collapse hpf1 hc1.1 hc1.2 hxt hch
    exact And.intro (snapSub_dom (snapSub_union_left Q1 Q2) hc.2.1) hc.2.2
  . have hbt : isBoundaryTargetB Q1 x.target = true := by
      rw [isBoundaryTargetB_eq_true_iff, hxt]
      by_cases h1 : LMem B Q1.dom
      . refine Or.inl ?_
        by_cases hr : IsSnapReceptionist Q1 B
        . exact hr
        . exact absurd (And.intro h1 hr) hc1
      . exact Or.inr h1
    have hchS := snapChain_union_summary_real_fwd hdis hf1 hbt hch
    have hBS : LMem B (snapUnion S1 Q2).dom := by
      have hs := ((snapUnion Q1 Q2).mem_dom_iff B).1 hB
      cases hg1 : Q1.get B with
      | some _ =>
        have h1 : LMem B Q1.dom := SnapshotMap.get_some_mem hg1
        have hr : IsSnapReceptionist Q1 B := by
          by_cases hrr : IsSnapReceptionist Q1 B
          . exact hrr
          . exact absurd (And.intro h1 hrr) hc1
        have hB_in : inSummaryDomB Q1 B = true := by
          unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q1 B).2 hr]; rfl
        exact snapSub_dom (snapSub_union_left S1 Q2) ((mem_snapSummary_dom_iff tokOffset Q1 B).2 hB_in)
      | none =>
        dsimp only [snapUnion] at hs; rw [hg1] at hs
        cases hg2 : Q2.get B with
        | none => rw [hg2] at hs; cases hs
        | some _ => exact snapSub_dom hsub2S (SnapshotMap.get_some_mem hg2)
    have hrelS := (hfinS B x hBS hxt hchS).2
    have hlt := snapChain_union_real_mem hf1 hf2 hch
    exact snapRelevant_union_summary_rev hdis hlt hbt hrelS

/-- Corollary 8.12: under disjointness and fresh `tokOffset` for `Q1` and `Q2`, if
    `snapUnion Q1 Q2` is `Finalized`, then `snapUnion (snapSummary tokOffset Q1) Q2` is
    `Finalized`. -/
theorem corollary8_12_union_finalized_to_summary {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1)
    (hf2 : FreshTokOffset tokOffset Q2) (hfinU : Finalized (snapUnion Q1 Q2)) :
    Finalized (snapUnion (snapSummary tokOffset Q1) Q2) := by
  let S1 := snapSummary tokOffset Q1
  have hsub1 : forall A, LMem A S1.dom -> LMem A Q1.dom := fun A hA =>
    inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q1 A).1 hA)
  have hsub2U : SnapSub Q2 (snapUnion Q1 Q2) := snapSub_union_right (disjointDom_implies_agreeOnIntersect hdis)
  intro B x hB hxt hch
  by_cases hge : tokOffset <= x.tok
  . have hfk := snapChain_union_summary_fake hf1 hf2 hxt hge hch
    cases hfk.2 with | intro A hA =>
    have hAS : LMem x.owner (snapUnion S1 Q2).dom := by
      rw [hA.2.2.2.1]; exact snapSub_dom (snapSub_union_left S1 Q2) hA.2.2.2.2.1
    exact And.intro hAS hA.2.2.2.2.2
  . have hlt := Nat.lt_of_not_ge hge
    have hrev := snapChain_union_summary_real_rev hdis hf1 hf2 hlt hch
    have hBU : LMem B (snapUnion Q1 Q2).dom := by
      have hs := ((snapUnion S1 Q2).mem_dom_iff B).1 hB
      cases hgS : S1.get B with
      | some _ => exact snapSub_dom (snapSub_union_left Q1 Q2) (hsub1 B (SnapshotMap.get_some_mem hgS))
      | none =>
        dsimp only [snapUnion] at hs; rw [hgS] at hs
        cases hg2 : Q2.get B with
        | none => rw [hg2] at hs; cases hs
        | some _ => exact snapSub_dom hsub2U (SnapshotMap.get_some_mem hg2)
    have hrelU := (hfinU B x hBU hxt hrev.1).2
    exact snapRelevant_union_summary_fwd hdis hlt hrev.2 hrelU

private theorem actorFinalizedIn_dependsOn {Q : SnapshotMap} {C B : ActorId}
    (hC : ActorFinalizedIn Q C) (hdep : DependsOn Q C B) : ActorFinalizedIn Q B :=
  fun A hBA => hC A (dependsOn_trans hdep hBA)

private theorem dependsOn_mono {Q1 Q2 : SnapshotMap} (hsub : SnapSub Q1 Q2) {C A : ActorId}
    (h : DependsOn Q1 C A) : DependsOn Q2 C A := by
  induction h with
  | refl => exact DependsOn.refl
  | step _ hxo hxt hch ih => exact DependsOn.step ih hxo hxt (snapChain_mono hsub hch)

private theorem mem_summary_union_dom_of_non_nonRecept {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) {B : ActorId} (hBU : LMem B (snapUnion Q1 Q2).dom)
    (hnc : Not (LMem B Q1.dom /\ Not (IsSnapReceptionist Q1 B))) :
    LMem B (snapUnion (snapSummary tokOffset Q1) Q2).dom /\ isBoundaryTargetB Q1 B = true := by
  let S1 := snapSummary tokOffset Q1
  have hsub2S : SnapSub Q2 (snapUnion S1 Q2) :=
    snapSub_union_right (disjointDom_implies_agreeOnIntersect (fun A hA1 hA2 =>
      hdis A (inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q1 A).1 hA1)) hA2))
  have hs := ((snapUnion Q1 Q2).mem_dom_iff B).1 hBU
  cases hg1 : Q1.get B with
  | some _ =>
    have h1 : LMem B Q1.dom := SnapshotMap.get_some_mem hg1
    have hr : IsSnapReceptionist Q1 B := by
      by_cases hrr : IsSnapReceptionist Q1 B
      . exact hrr
      . exact absurd (And.intro h1 hrr) hnc
    have hB_in : inSummaryDomB Q1 B = true := by
      unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q1 B).2 hr]; rfl
    exact And.intro (snapSub_dom (snapSub_union_left S1 Q2) ((mem_snapSummary_dom_iff tokOffset Q1 B).2 hB_in))
      ((isBoundaryTargetB_eq_true_iff Q1 B).2 (Or.inl hr))
  | none =>
    dsimp only [snapUnion] at hs; rw [hg1] at hs
    cases hg2 : Q2.get B with
    | none => rw [hg2] at hs; cases hs
    | some _ =>
      have hn1 : Not (LMem B Q1.dom) := fun h => hdis B h (SnapshotMap.get_some_mem hg2)
      exact And.intro (snapSub_dom hsub2S (SnapshotMap.get_some_mem hg2))
        ((isBoundaryTargetB_eq_true_iff Q1 B).2 (Or.inr hn1))

private theorem actorFinalizedIn_summary_union_of_recepts {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1)
    (hf2 : FreshTokOffset tokOffset Q2) {B : ActorId}
    (hB : LMem B (snapUnion (snapSummary tokOffset Q1) Q2).dom)
    (hno1 : Not (LMem B Q1.dom) -> ActorFinalizedIn (snapUnion (snapSummary tokOffset Q1) Q2) B)
    (hin1 : LMem B Q1.dom -> forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 B R ->
      ActorFinalizedIn (snapUnion (snapSummary tokOffset Q1) Q2) R) :
    ActorFinalizedIn (snapUnion (snapSummary tokOffset Q1) Q2) B := by
  let S1 := snapSummary tokOffset Q1
  by_cases hB1 : LMem B Q1.dom
  . by_cases hRB : IsSnapReceptionist Q1 B
    . exact hin1 hB1 B hRB DependsOn.refl
    . have hinv : forall A, DependsOn (snapUnion S1 Q2) B A ->
          A = B \/ ActorFinalizedIn (snapUnion S1 Q2) A := by
        intro A hdep; induction hdep with
        | refl => exact Or.inl rfl
        | @step B0 A0 x _ hxo hxt hch ih =>
          cases ih with
          | inr hFinB0 =>
            exact Or.inr (actorFinalizedIn_dependsOn hFinB0 (DependsOn.step DependsOn.refl hxo hxt hch))
          | inl hB0eq =>
            have hxtB : x.target = B := by rw [hxt, hB0eq]
            by_cases hge : tokOffset <= x.tok
            . have hfk := snapChain_union_summary_fake hf1 hf2 hxtB hge hch
              cases hfk.2 with | intro R hR =>
              have hA0R : A0 = R := by rw [<- hxo, hR.2.2.2.1]; rfl
              rw [hA0R]; exact Or.inr (hin1 hB1 R hR.1 hR.2.2.1)
            . exfalso
              have hrev := snapChain_union_summary_real_rev hdis hf1 hf2 (Nat.lt_of_not_ge hge) hch
              have hbt : isBoundaryTargetB Q1 B = true := by rw [<- hxtB]; exact hrev.2
              cases (isBoundaryTargetB_eq_true_iff Q1 B).1 hbt with
              | inl hr => exact hRB hr
              | inr hn1 => exact hn1 hB1
      intro A hdep
      cases hinv A hdep with
      | inr hFinA =>
        have hA0 := hFinA A DependsOn.refl
        exact And.intro hA0.1 hA0.2
      | inl hAB =>
        rw [hAB]
        refine And.intro hB (fun x hxt hch => ?_)
        by_cases hge : tokOffset <= x.tok
        . have hfk := snapChain_union_summary_fake hf1 hf2 hxt hge hch
          cases hfk.2 with | intro _ hR => exact hR.2.2.2.2.2
        . exfalso
          have hrev := snapChain_union_summary_real_rev hdis hf1 hf2 (Nat.lt_of_not_ge hge) hch
          have hbt : isBoundaryTargetB Q1 B = true := by rw [<- hxt]; exact hrev.2
          cases (isBoundaryTargetB_eq_true_iff Q1 B).1 hbt with
          | inl hr => exact hRB hr
          | inr hn1 => exact hn1 hB1
  . exact hno1 hB1

private theorem actorFinalizedIn_union_to_summary {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1)
    (hf2 : FreshTokOffset tokOffset Q2) {C : ActorId}
    (hC : LMem C (snapUnion (snapSummary tokOffset Q1) Q2).dom)
    (hfin : ActorFinalizedIn (snapUnion Q1 Q2) C) :
    ActorFinalizedIn (snapUnion (snapSummary tokOffset Q1) Q2) C := by
  let S1 := snapSummary tokOffset Q1
  have hinv : forall A, DependsOn (snapUnion S1 Q2) C A ->
      LMem A (snapUnion S1 Q2).dom /\ ActorFinalizedIn (snapUnion Q1 Q2) A := by
    intro A hdep; induction hdep with
    | refl => exact And.intro hC hfin
    | @step B0 A0 x _ hxo hxt hch ih =>
      by_cases hge : tokOffset <= x.tok
      . have hfk := snapChain_union_summary_fake hf1 hf2 hxt hge hch
        cases hfk.2 with | intro R hR =>
        have hA0R : A0 = R := by rw [<- hxo, hR.2.2.2.1]; rfl
        have hdepU : DependsOn (snapUnion Q1 Q2) B0 A0 := by
          rw [hA0R]; exact dependsOn_mono (snapSub_union_left Q1 Q2) hR.2.2.1
        exact And.intro (by rw [hA0R]; exact snapSub_dom (snapSub_union_left S1 Q2) hR.2.2.2.2.1)
          (actorFinalizedIn_dependsOn ih.2 hdepU)
      . have hrev := snapChain_union_summary_real_rev hdis hf1 hf2 (Nat.lt_of_not_ge hge) hch
        have hdepU : DependsOn (snapUnion Q1 Q2) B0 A0 := DependsOn.step DependsOn.refl hxo hxt hrev.1
        have hFinA0 := actorFinalizedIn_dependsOn ih.2 hdepU
        have hrelU := (ih.2 B0 DependsOn.refl).2 x hxt hrev.1
        have hownS := (snapRelevant_union_summary_fwd hdis (Nat.lt_of_not_ge hge) hrev.2 hrelU).1
        exact And.intro (by rw [<- hxo]; exact hownS) hFinA0
  intro A hdep
  have hA := hinv A hdep
  refine And.intro hA.1 (fun x hxt hch => ?_)
  by_cases hge : tokOffset <= x.tok
  . have hfk := snapChain_union_summary_fake hf1 hf2 hxt hge hch
    cases hfk.2 with | intro _ hR => exact hR.2.2.2.2.2
  . have hlt := Nat.lt_of_not_ge hge
    have hrev := snapChain_union_summary_real_rev hdis hf1 hf2 hlt hch
    exact (snapRelevant_union_summary_fwd hdis hlt hrev.2 ((hA.2 A DependsOn.refl).2 x hxt hrev.1)).2

private theorem coop_actorFinalizedIn_of_invariant {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1)
    (hf2 : FreshTokOffset tokOffset Q2) (hpf1 : IsPotentiallyFinalized Q1) {B : ActorId}
    (hB : LMem B (snapUnion Q1 Q2).dom)
    (hS : LMem B (snapUnion (snapSummary tokOffset Q1) Q2).dom ->
      ActorFinalizedIn (snapUnion (snapSummary tokOffset Q1) Q2) B)
    (hR : LMem B Q1.dom -> forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 B R ->
      ActorFinalizedIn (snapUnion (snapSummary tokOffset Q1) Q2) R) :
    ActorFinalizedIn (snapUnion Q1 Q2) B := by
  let S1 := snapSummary tokOffset Q1
  have hinv : forall A, DependsOn (snapUnion Q1 Q2) B A ->
      LMem A (snapUnion Q1 Q2).dom /\
      (LMem A (snapUnion S1 Q2).dom -> ActorFinalizedIn (snapUnion S1 Q2) A) /\
      (LMem A Q1.dom -> forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 A R ->
        ActorFinalizedIn (snapUnion S1 Q2) R) := by
    intro A hdep; induction hdep with
    | refl => exact And.intro hB (And.intro hS hR)
    | @step B0 A0 x _ hxo hxt hch ih =>
      by_cases hc1 : LMem B0 Q1.dom /\ Not (IsSnapReceptionist Q1 B0)
      . have hc := snapChain_union_nonRecept_collapse hpf1 hc1.1 hc1.2 hxt hch
        have hA0_1 : LMem A0 Q1.dom := by rw [<- hxo]; exact hc.2.1
        have hA0_U : LMem A0 (snapUnion Q1 Q2).dom := snapSub_dom (snapSub_union_left Q1 Q2) hA0_1
        have hA0_R : LMem A0 Q1.dom -> forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 A0 R ->
            ActorFinalizedIn (snapUnion S1 Q2) R := fun _ R hrecR hdepAR =>
          ih.2.2 hc1.1 R hrecR (dependsOn_trans (DependsOn.step DependsOn.refl hxo hxt hc.1) hdepAR)
        have hA0_S : LMem A0 (snapUnion S1 Q2).dom -> ActorFinalizedIn (snapUnion S1 Q2) A0 :=
          fun hA0S => actorFinalizedIn_summary_union_of_recepts hdis hf1 hf2 hA0S
            (fun hn1 => absurd hA0_1 hn1) hA0_R
        exact And.intro hA0_U (And.intro hA0_S hA0_R)
      . have hBS := @mem_summary_union_dom_of_non_nonRecept tokOffset Q1 Q2 hdis B0 ih.1 hc1
        have hFinB0 := ih.2.1 hBS.1
        have hchS := snapChain_union_summary_real_fwd hdis hf1 (by rw [hxt]; exact hBS.2) hch
        have hFinA0 := actorFinalizedIn_dependsOn hFinB0 (DependsOn.step DependsOn.refl hxo hxt hchS)
        have hA0_S : LMem A0 (snapUnion S1 Q2).dom := (hFinA0 A0 DependsOn.refl).1
        have hA0_U : LMem A0 (snapUnion Q1 Q2).dom := by
          have hs := ((snapUnion S1 Q2).mem_dom_iff A0).1 hA0_S
          cases hgS : S1.get A0 with
          | some _ =>
            exact snapSub_dom (snapSub_union_left Q1 Q2)
              (inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q1 A0).1
                (SnapshotMap.get_some_mem hgS)))
          | none =>
            dsimp only [snapUnion] at hs; rw [hgS] at hs
            cases hg2 : Q2.get A0 with
            | none => rw [hg2] at hs; cases hs
            | some _ =>
              exact snapSub_dom (snapSub_union_right (disjointDom_implies_agreeOnIntersect hdis))
                (SnapshotMap.get_some_mem hg2)
        have hA0_R : LMem A0 Q1.dom -> forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 A0 R ->
            ActorFinalizedIn (snapUnion S1 Q2) R := fun hA01 R hrecR hdepAR => by
          have hA0_S1 : LMem A0 S1.dom := by
            have hs := ((snapUnion S1 Q2).mem_dom_iff A0).1 hA0_S
            cases hgS : S1.get A0 with
            | some _ => exact SnapshotMap.get_some_mem hgS
            | none =>
              dsimp only [snapUnion] at hs; rw [hgS] at hs
              cases hg2 : Q2.get A0 with
              | none => rw [hg2] at hs; cases hs
              | some _ => exact absurd (SnapshotMap.get_some_mem hg2) (hdis A0 hA01)
          have hdepS1 := lemma8_10_summary_dependsOn_preservation hf1 hA0_S1 hrecR hdepAR
          exact actorFinalizedIn_dependsOn hFinA0 (dependsOn_mono (snapSub_union_left S1 Q2) hdepS1)
        exact And.intro hA0_U (And.intro (fun _ => hFinA0) hA0_R)
  intro A hdep
  have hA := hinv A hdep
  refine And.intro hA.1 (fun x hxt hch => ?_)
  by_cases hc1 : LMem A Q1.dom /\ Not (IsSnapReceptionist Q1 A)
  . exact (snapChain_union_nonRecept_collapse hpf1 hc1.1 hc1.2 hxt hch).2.2
  . have hAS := @mem_summary_union_dom_of_non_nonRecept tokOffset Q1 Q2 hdis A hA.1 hc1
    have hbt : isBoundaryTargetB Q1 x.target = true := by rw [hxt]; exact hAS.2
    have hchS := snapChain_union_summary_real_fwd hdis hf1 hbt hch
    have hrelS := ((hA.2.1 hAS.1) A DependsOn.refl).2 x hxt hchS
    exact (snapRelevant_union_summary_rev hdis (snapChain_union_real_mem hf1 hf2 hch) hbt hrelS).2

/-- Lemma 8.13: every actor `B` finalized by Algorithm 1 on `snapUnion (snapSummary tokOffset Q1) Q2`
    remains finalized by Algorithm 1 on the full union `snapUnion Q1 Q2`, and when `B` lies in
    `(snapSummary tokOffset Q1).dom`, every receptionist `R` of `Q1` on which `B` depends also
    lies in `(alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom` (`[PlyukhinAgha22-P2-4]`). -/
theorem lemma8_13_summary_alg1_receptionists {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1)
    (hf2 : FreshTokOffset tokOffset Q2) (hpf1 : IsPotentiallyFinalized Q1) {B : ActorId}
    (hB : LMem B (alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom) :
    LMem B (alg1 (snapUnion Q1 Q2)).dom /\
    (LMem B (snapSummary tokOffset Q1).dom -> forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 B R ->
      LMem R (alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom) := by
  let S1 := snapSummary tokOffset Q1
  have halgS := theorem7_7_alg1 (snapUnion S1 Q2)
  have halgU := theorem7_7_alg1 (snapUnion Q1 Q2)
  have hBFin : ActorFinalizedIn (snapUnion S1 Q2) B := (halgS.2.2.2 B).1 hB
  have hB_Sdom : LMem B (snapUnion S1 Q2).dom := (hBFin B DependsOn.refl).1
  have hB_Udom : LMem B (snapUnion Q1 Q2).dom := by
    have hs := ((snapUnion S1 Q2).mem_dom_iff B).1 hB_Sdom
    cases hgS : S1.get B with
    | some _ =>
      exact snapSub_dom (snapSub_union_left Q1 Q2)
        (inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q1 B).1
          (SnapshotMap.get_some_mem hgS)))
    | none =>
      dsimp only [snapUnion] at hs; rw [hgS] at hs
      cases hg2 : Q2.get B with
      | none => rw [hg2] at hs; cases hs
      | some _ =>
        exact snapSub_dom (snapSub_union_right (disjointDom_implies_agreeOnIntersect hdis))
          (SnapshotMap.get_some_mem hg2)
  have hrecepts : LMem B Q1.dom -> forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 B R ->
      ActorFinalizedIn (snapUnion S1 Q2) R := fun hB1 R hrecR hdepBR => by
    have hBS1 : LMem B S1.dom := by
      have hs := ((snapUnion S1 Q2).mem_dom_iff B).1 hB_Sdom
      cases hgS : S1.get B with
      | some _ => exact SnapshotMap.get_some_mem hgS
      | none =>
        dsimp only [snapUnion] at hs; rw [hgS] at hs
        cases hg2 : Q2.get B with
        | none => rw [hg2] at hs; cases hs
        | some _ => exact absurd (SnapshotMap.get_some_mem hg2) (hdis B hB1)
    have hdepS := lemma8_10_summary_dependsOn_preservation hf1 hBS1 hrecR hdepBR
    exact actorFinalizedIn_dependsOn hBFin (dependsOn_mono (snapSub_union_left S1 Q2) hdepS)
  have hUFin := coop_actorFinalizedIn_of_invariant hdis hf1 hf2 hpf1 hB_Udom (fun _ => hBFin) hrecepts
  refine And.intro ((halgU.2.2.2 B).2 hUFin) (fun hBS1 R hrecR hdepBR => ?_)
  exact (halgS.2.2.2 R).2 (hrecepts (inSummaryDomB_imp_mem_dom ((mem_snapSummary_dom_iff tokOffset Q1 B).1 hBS1))
    R hrecR hdepBR)

/-- Theorem 8.14 (Complete Cooperative Detection): under disjointness, fresh `tokOffset`, and
    `IsPotentiallyFinalized Q1`, an actor `B in Q1.dom` is detected by Algorithm 1 on `snapUnion Q1 Q2`
    iff every receptionist `R` of `Q1` on which `B` depends is detected by Algorithm 1 on
    `snapUnion (snapSummary tokOffset Q1) Q2` (`[PlyukhinAgha22-P2-4]`). -/
theorem theorem8_14_complete_cooperative_detection {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1)
    (hf2 : FreshTokOffset tokOffset Q2) (hpf1 : IsPotentiallyFinalized Q1) {B : ActorId}
    (hB : LMem B Q1.dom) :
    (forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 B R ->
      LMem R (alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom) <->
    LMem B (alg1 (snapUnion Q1 Q2)).dom := by
  let S1 := snapSummary tokOffset Q1
  have halgS := theorem7_7_alg1 (snapUnion S1 Q2)
  have halgU := theorem7_7_alg1 (snapUnion Q1 Q2)
  constructor
  . intro hrec
    have hR : LMem B Q1.dom -> forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 B R ->
        ActorFinalizedIn (snapUnion S1 Q2) R := fun _ R hrecR hdepBR =>
      (halgS.2.2.2 R).1 (hrec R hrecR hdepBR)
    have hS : LMem B (snapUnion S1 Q2).dom -> ActorFinalizedIn (snapUnion S1 Q2) B := fun hBS =>
      actorFinalizedIn_summary_union_of_recepts hdis hf1 hf2 hBS (fun hn1 => absurd hB hn1) hR
    exact (halgU.2.2.2 B).2
      (coop_actorFinalizedIn_of_invariant hdis hf1 hf2 hpf1 (snapSub_dom (snapSub_union_left Q1 Q2) hB) hS hR)
  . intro hBU R hrecR hdepBR
    have hFinU := (halgU.2.2.2 B).1 hBU
    have hFinR := actorFinalizedIn_dependsOn hFinU (dependsOn_mono (snapSub_union_left Q1 Q2) hdepBR)
    have hR_in : inSummaryDomB Q1 R = true := by
      unfold inSummaryDomB; rw [(isSnapReceptionistB_eq_true_iff Q1 R).2 hrecR]; rfl
    have hR_Sdom : LMem R (snapUnion S1 Q2).dom :=
      snapSub_dom (snapSub_union_left S1 Q2) ((mem_snapSummary_dom_iff tokOffset Q1 R).2 hR_in)
    exact (halgS.2.2.2 R).2 (actorFinalizedIn_union_to_summary hdis hf1 hf2 hR_Sdom hFinR)

/-- Repaired Step 5 criterion (`[PlyukhinAgha22-P2-5]`): every actor in `Q1.dom` belongs to
    `(alg1 (snapUnion Q1 Q2)).dom` iff every receptionist `R` of `Q1` belongs to
    `(alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom`. -/
theorem step5_every_receptionist_iff {tokOffset : Nat} {Q1 Q2 : SnapshotMap}
    (hdis : DisjointDom Q1 Q2) (hf1 : FreshTokOffset tokOffset Q1)
    (hf2 : FreshTokOffset tokOffset Q2) (hpf1 : IsPotentiallyFinalized Q1) :
    (forall B, LMem B Q1.dom -> LMem B (alg1 (snapUnion Q1 Q2)).dom) <->
    (forall R, IsSnapReceptionist Q1 R -> LMem R (alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom) := by
  constructor
  . intro hall R hrecR
    exact (theorem8_14_complete_cooperative_detection hdis hf1 hf2 hpf1 hrecR.1).2
      (hall R hrecR.1) R hrecR DependsOn.refl
  . intro hall B hB
    exact (theorem8_14_complete_cooperative_detection hdis hf1 hf2 hpf1 hB).1
      (fun R hrecR _ => hall R hrecR)

end SummaryConstructionAndAtlas

/-! ## Section 3: Complete Paper Atlas and Counterexample Witnesses -/

section CompletePaperAtlasAndWitnesses

private theorem mem_assocFind_iff {entries : List (Prod ActorId KnowledgeSet)} {A : ActorId} :
    LMem A (entries.map Prod.fst) <-> (entries.find? (fun p => p.1 == A)).isSome = true := by
  induction entries with
  | nil => simp [LMem, List.find?]
  | cons p ps ih =>
    dsimp only [List.map, List.find?]
    by_cases hpa : (p.1 == A) = true
    . simp only [hpa, LMem, List.mem_cons, Option.isSome_some]
      exact Iff.intro (fun _ => trivial) (fun _ => Or.inl (beq_iff_eq.1 hpa).symm)
    . have hpf : (p.1 == A) = false := Bool.eq_false_iff.2 hpa
      have hne : Not (A = p.1) := fun h => hpa (beq_iff_eq.2 h.symm)
      simp only [hpf, LMem, List.mem_cons]
      exact Iff.intro (fun h => match h with | Or.inl heq => absurd heq hne | Or.inr hm => ih.1 hm)
        (fun h => Or.inr (ih.2 h))

/-- Construct a `SnapshotMap` directly from a finite association list `(ActorId, KnowledgeSet)`. -/
def snapOfAssoc (entries : List (Prod ActorId KnowledgeSet)) : SnapshotMap where
  dom := dedupList (entries.map Prod.fst)
  get := fun A => (entries.find? (fun p => p.1 == A)).map Prod.snd
  dom_nodup := nodup_dedupList (entries.map Prod.fst)
  mem_dom_iff := fun A => by
    rw [mem_dedupList_iff, mem_assocFind_iff]
    cases entries.find? (fun p => p.1 == A) <;> simp

/-- Complete `32`-result certification bundle (plus Step 5) for Plyukhin and Agha (LMCS 2022). -/
structure PlyukhinAgha22PaperBundle : Prop where
  -- Lemma 4.1: every in-flight message refob is created and unreleased (or null to rho).
  lem4_1 : forall {cfg : Config}, Reachable cfg -> forall B m, LMem m (cfg.msgs B) ->
    match m with
    | .app (some x) _ => LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) /\ x.target = B
    | .app none _ => LMem B cfg.rho
    | .info y _ => LMem y cfg.createdRefs /\ Not (LMem y cfg.releasedRefs) /\ y.target = B
    | .release x _ => LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) /\ x.target = B
  -- Lemma 4.2 (stored unreleased): un-released stored `Created(x)` implies created and target-owned.
  lem4_2 : forall {cfg : Config}, Reachable cfg -> forall {A : ActorId} {st : ActorState} {x : Refob},
    cfg.actors A = some st -> LMem (Fact.created x) st.ks -> Not (LMem (Fact.released x) st.ks) ->
    LMem x cfg.createdRefs /\ Not (LMem x cfg.releasedRefs) /\ x.target = A
  -- Lemma 4.3: in-transit message count along `x` equals cumulative sent minus received count.
  lem4_3 : forall {cfg : Config}, Reachable cfg -> forall {x : Refob}, LMem x cfg.createdRefs ->
    (cfg.actors x.owner).isSome = true -> (cfg.actors x.target).isSome = true ->
    countAlong x (cfg.msgs x.target) + cfg.recvCnt x = cfg.sentCnt x /\
      countAlong x (cfg.msgs x.target) = cfg.sentCnt x - cfg.recvCnt x
  -- Lemma 5.2 (Chain Lemma): reachable internal actors possess operational chains to unreleased refs.
  lem5_2 : forall {cfg : Config}, Reachable cfg -> UnrelHasChain cfg
  -- Theorem 5.3 (repaired simple garbage): `SimpleGarbage` implies `ClosedBlocked` and `OperTerminated`.
  thm5_3 : forall {cfg : Config}, Reachable cfg -> forall {B : ActorId} {Phi : KnowledgeSet},
    SimpleGarbage cfg B Phi -> ClosedBlocked cfg [B] /\ OperTerminated cfg B
  -- Lemma 6.2 (repaired mod compaction): idle snapshot sets agree modulo compaction at `tf`.
  lem6_2 : forall (E : Exec) {tf : Nat}, tf <= E.len -> forall (Q : SnapshotMap) (tSnap : ActorId -> Nat),
    (forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA /\
      (forall u, tSnap A <= u -> u <= tf -> Exists fun PhiU =>
        (E.cfgAt u).actors A = some (ActorState.mk ActorMode.idle PhiU)) /\
      (forall u, tSnap A <= u -> u < tf ->
        (forall y z o, Not (E.evAt u = Event.info y z o A)) /\
        (forall x o n, Not (E.evAt u = Event.release x o A n)))) ->
    ConsistentModCompactionAt (E.cfgAt tf) Q
  -- Lemma 6.3: characterization of `ClosedBlocked` on a `ClosedSet` via `MutuallyQuiescent`.
  lem6_3 : forall {cfg : Config}, Reachable cfg -> forall {S : List ActorId}, ClosedSet cfg S ->
    forall {A : ActorId}, LMem A S ->
    (ClosedBlocked cfg S <-> ((forall B, LMem B S ->
      (Exists fun Phi => cfg.actors B = some (ActorState.mk ActorMode.idle Phi)) /\
      Not (LMem B cfg.rho)) /\ MutuallyQuiescent cfg S)) /\
    (((forall B, LMem B S ->
      (Exists fun Phi => cfg.actors B = some (ActorState.mk ActorMode.idle Phi)) /\
      Not (LMem B cfg.rho)) /\ MutuallyQuiescent cfg S) -> OperTerminated cfg A)
  -- Theorem 6.7: snapshots `ConsistentModCompactionAt` over a `ClosedBlocked` set are `Finalized`.
  thm6_7 : forall {cfg : Config}, Reachable cfg -> forall {S : List ActorId}, ClosedBlocked cfg S ->
    forall (Q : SnapshotMap), ConsistentModCompactionAt cfg Q ->
    (forall A, LMem A Q.dom <-> LMem A S) -> Finalized Q
  -- Theorem 6.8: finalized snapshot invariant across all 14 DRL transition rules.
  thm6_8 : forall (E : Exec) {tf : Nat}, tf <= E.len -> forall (Q : SnapshotMap) (tSnap : ActorId -> Nat),
    (forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    Finalized Q -> forall t, t <= tf -> Thm68Inv E Q tSnap t
  -- Lemma 6.9: no undelivered messages and no deactivation along chains in a finalized set.
  lem6_9 : forall (E : Exec) {tf t : Nat}, tf <= E.len -> t < tf ->
    forall (Q : SnapshotMap) (tSnap : ActorId -> Nat),
    (forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    Finalized Q -> Thm68Inv E Q tSnap t -> forall {B : ActorId}, LMem B Q.dom -> tSnap B = t ->
    forall {x : Refob}, x.target = B -> SnapChain Q x ->
    Not (LMem x (E.cfgAt t).deactivatedRefs) /\ Not (LMem x (E.cfgAt t).releasedRefs) /\
      countAlong x ((E.cfgAt t).msgs B) = 0 /\
      (t < tSnap x.owner -> forall u, t <= u -> u <= tSnap x.owner ->
        Not (LMem x (E.cfgAt u).deactivatedRefs) /\ countAlong x ((E.cfgAt u).msgs B) = 0 /\
        (E.cfgAt u).sentCnt x = (E.cfgAt (tSnap x.owner)).sentCnt x)
  -- Lemma 6.10: operational chains at `tSnap B` lift to snapshot chains in `Q`.
  lem6_10 : forall (E : Exec) {tf t : Nat}, tf <= E.len -> t < tf ->
    forall (Q : SnapshotMap) (tSnap : ActorId -> Nat),
    (forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    Finalized Q -> Thm68Inv E Q tSnap t -> forall {B : ActorId}, LMem B Q.dom -> tSnap B = t ->
    forall {x : Refob}, x.target = B -> ChainTo (E.cfgAt t) x -> SnapChain Q x
  -- Corollary 6.11 (Safety): finalized sets are `ClosedBlocked` and `OperTerminated` at `tf`.
  cor6_11 : forall (E : Exec) {tf : Nat}, tf <= E.len -> forall (Q : SnapshotMap) (tSnap : ActorId -> Nat),
    (forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    Finalized Q -> ClosedBlocked (E.cfgAt tf) Q.dom /\ (forall B, LMem B Q.dom -> OperTerminated (E.cfgAt tf) B)
  -- Theorem 6.12 (Liveness): snapshots recorded after `ClosedBlocked` reach `Finalized`.
  thm6_12 : forall (E : Exec) {t0 tf : Nat}, t0 <= tf -> tf <= E.len ->
    forall {S : List ActorId}, ClosedBlocked (E.cfgAt t0) S ->
    forall (Q : SnapshotMap) (tSnap : ActorId -> Nat), (forall A, LMem A Q.dom <-> LMem A S) ->
    (forall A PhiA, Q.get A = some PhiA ->
      LMem A S /\ t0 <= tSnap A /\ tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    Finalized Q
  -- Theorem 6.14: every `Finalized` recorded set is `StronglyFinalized`.
  thm6_14 : forall (E : Exec) {tf : Nat}, tf <= E.len -> forall (Q : SnapshotMap) (tSnap : ActorId -> Nat),
    (forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    Finalized Q -> StronglyFinalized Q
  -- Lemma 7.1: union of finalized snapshots agreeing on intersection is `Finalized`.
  lem7_1 : forall {Q1 Q2 : SnapshotMap}, AgreeOnIntersect Q1 Q2 ->
    Finalized Q1 -> Finalized Q2 -> Finalized (snapUnion Q1 Q2)
  -- Lemma 7.3: chains targeting a finalized sub-map collapse inside it.
  lem7_3 : forall {Qf Q : SnapshotMap}, SnapSub Qf Q -> Finalized Qf ->
    forall {B : ActorId}, LMem B Qf.dom -> forall {x : Refob}, x.target = B ->
    SnapChain Q x -> SnapChain Qf x
  -- Lemma 7.4: finalized sub-maps are downward-closed under `DependsOn`.
  lem7_4 : forall {Qf Q : SnapshotMap}, SnapSub Qf Q -> Finalized Qf ->
    forall {B A : ActorId}, LMem B Qf.dom -> DependsOn Q B A -> LMem A Qf.dom
  -- Lemma 7.6: characterization of `ActorFinalizedIn` via existence of a finalized sub-map.
  lem7_6 : forall (Q : SnapshotMap) (C : ActorId),
    ActorFinalizedIn Q C <-> Exists fun Qf => SnapSub Qf Q /\ Finalized Qf /\ LMem C Qf.dom
  -- Theorem 7.7 (Algorithm 1): `alg1 Q` is the maximum finalized sub-map of `Q`.
  thm7_7 : forall (Q : SnapshotMap), SnapSub (alg1 Q) Q /\ Finalized (alg1 Q) /\
    (forall Qf, SnapSub Qf Q -> Finalized Qf -> SnapSub Qf (alg1 Q)) /\
    (forall C, LMem C (alg1 Q).dom <-> ActorFinalizedIn Q C)
  -- Lemma 7.9 (Algorithm 2): staged execution soundness of `alg2`.
  lem7_9 : forall (E : Exec) {t tf : Nat}, tf <= E.len -> forall (Qf Q' : SnapshotMap) (tSnap tSnap' : ActorId -> Nat),
    (forall A PhiA, Qf.get A = some PhiA -> tSnap A < t /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    Finalized Qf -> t <= tf -> AgreeOnIntersect Q' Qf ->
    (forall A PhiA, Q'.get A = some PhiA ->
      LMem A Qf.dom \/ (t <= tSnap' A /\ tSnap' A < tf /\ E.evAt (tSnap' A) = Event.snapshot A PhiA)) ->
    (forall B x, LMem B Qf.dom -> x.target = B -> SnapUnreleased (snapUnion Q' Qf) x ->
      SnapChain Qf x /\ SnapRelevant (snapUnion Q' Qf) x) /\ SnapSub Qf (alg2 (snapUnion Q' Qf))
  -- Lemma 8.2: non-receptionist isolation inside `IsPotentiallyFinalized` snapshots.
  lem8_2 : forall {Q : SnapshotMap}, IsPotentiallyFinalized Q -> forall {B : ActorId}, LMem B Q.dom ->
    (forall R, DependsOn Q B R -> Not (IsSnapReceptionist Q R)) ->
    (forall A, DependsOn Q B A -> LMem A Q.dom) /\ ActorFinalizedIn Q B /\ LMem B (alg1 Q).dom
  -- Lemma 8.3: non-receptionist operational blocking and termination.
  lem8_3 : forall (E : Exec) {tf : Nat}, tf <= E.len -> forall (Q : SnapshotMap) (tSnap : ActorId -> Nat),
    (forall A PhiA, Q.get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    IsPotentiallyFinalized Q -> forall {B : ActorId}, LMem B Q.dom ->
    (forall R, DependsOn Q B R -> Not (IsSnapReceptionist Q R)) ->
    ClosedBlocked (E.cfgAt tf) (alg1 Q).dom /\
      (forall t, tSnap B < t -> t <= tf -> Blocked (E.cfgAt t) B) /\ OperTerminated (E.cfgAt tf) B
  -- Lemma 8.4: cooperative closure of potentially finalized snapshots.
  lem8_4 : forall {Q1 Q2 : SnapshotMap}, AgreeOnIntersect Q1 Q2 ->
    IsPotentiallyFinalized Q1 -> IsPotentiallyFinalized Q2 ->
    (forall B x, (LMem B Q1.dom \/ LMem B Q2.dom) -> x.target = B -> SnapChain (snapUnion Q1 Q2) x ->
      (Not (LMem B Q1.dom) \/ IsSnapReceptionist Q1 B) -> (Not (LMem B Q2.dom) \/ IsSnapReceptionist Q2 B) ->
      LMem x.owner (snapUnion Q1 Q2).dom /\ SnapRelevant (snapUnion Q1 Q2) x) ->
    Finalized (snapUnion Q1 Q2)
  -- Lemma 8.5: staged extension yields `Finalized` and `StronglyFinalized` union.
  lem8_5 : forall (E : Exec) {tf : Nat}, tf <= E.len -> forall (Q1 Q2 : SnapshotMap) (tSnap : ActorId -> Nat),
    (forall A PhiA, (snapUnion Q1 Q2).get A = some PhiA -> tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    AgreeOnIntersect Q1 Q2 -> IsPotentiallyFinalized Q1 -> IsPotentiallyFinalized Q2 ->
    (forall B x, (LMem B Q1.dom \/ LMem B Q2.dom) -> x.target = B -> SnapChain (snapUnion Q1 Q2) x ->
      (Not (LMem B Q1.dom) \/ IsSnapReceptionist Q1 B) -> (Not (LMem B Q2.dom) \/ IsSnapReceptionist Q2 B) ->
      LMem x.owner (snapUnion Q1 Q2).dom /\ SnapRelevant (snapUnion Q1 Q2) x) ->
    Finalized (snapUnion Q1 Q2) /\ StronglyFinalized (snapUnion Q1 Q2)
  -- Theorem 8.6 (Cooperative Finalization Safety): global and local safety combined.
  thm8_6 : forall (E : Exec) {tf : Nat}, tf <= E.len ->
    forall (Q1 Q2 : SnapshotMap) (tSnap1 tSnapU : ActorId -> Nat),
    (forall A PhiA, Q1.get A = some PhiA -> tSnap1 A < tf /\ E.evAt (tSnap1 A) = Event.snapshot A PhiA) ->
    (forall A PhiA, (snapUnion Q1 Q2).get A = some PhiA ->
      tSnapU A < tf /\ E.evAt (tSnapU A) = Event.snapshot A PhiA) ->
    AgreeOnIntersect Q1 Q2 -> IsPotentiallyFinalized Q1 -> IsPotentiallyFinalized Q2 ->
    (forall B x, (LMem B Q1.dom \/ LMem B Q2.dom) -> x.target = B -> SnapChain (snapUnion Q1 Q2) x ->
      (Not (LMem B Q1.dom) \/ IsSnapReceptionist Q1 B) -> (Not (LMem B Q2.dom) \/ IsSnapReceptionist Q2 B) ->
      LMem x.owner (snapUnion Q1 Q2).dom /\ SnapRelevant (snapUnion Q1 Q2) x) ->
    (ClosedBlocked (E.cfgAt tf) (snapUnion Q1 Q2).dom /\
      forall B, LMem B (snapUnion Q1 Q2).dom -> OperTerminated (E.cfgAt tf) B) /\
    (forall B, LMem B Q1.dom -> (forall R, DependsOn Q1 B R -> Not (IsSnapReceptionist Q1 R)) ->
      ActorFinalizedIn Q1 B /\ OperTerminated (E.cfgAt tf) B)
  -- Corollary 8.7 (Cooperative Liveness): `ClosedBlocked` yields potentially finalized parts and finalized union.
  cor8_7 : forall (E : Exec) {t0 tf : Nat}, t0 <= tf -> tf <= E.len ->
    forall {S1 S2 : List ActorId}, ClosedBlocked (E.cfgAt t0) (S1 ++ S2) ->
    forall (Q1 Q2 : SnapshotMap) (tSnap : ActorId -> Nat), AgreeOnIntersect Q1 Q2 ->
    (forall A, LMem A Q1.dom <-> LMem A S1) -> (forall A, LMem A Q2.dom <-> LMem A S2) ->
    (forall A PhiA, (snapUnion Q1 Q2).get A = some PhiA ->
      LMem A (S1 ++ S2) /\ t0 <= tSnap A /\ tSnap A < tf /\ E.evAt (tSnap A) = Event.snapshot A PhiA) ->
    Finalized (snapUnion Q1 Q2) /\ IsPotentiallyFinalized Q1 /\ IsPotentiallyFinalized Q2
  -- Lemma 8.9: `snapSummary` preserves domain inclusion, receptionists, and `IsPotentiallyFinalized`.
  lem8_9 : forall {tokOffset : Nat} {Q : SnapshotMap}, FreshTokOffset tokOffset Q ->
    IsPotentiallyFinalized Q ->
    (forall A, LMem A (snapSummary tokOffset Q).dom -> LMem A Q.dom) /\
    (forall R, IsSnapReceptionist (snapSummary tokOffset Q) R <-> IsSnapReceptionist Q R) /\
    IsPotentiallyFinalized (snapSummary tokOffset Q)
  -- Lemma 8.10: `snapSummary` preserves dependencies onto receptionists of `Q`.
  lem8_10 : forall {tokOffset : Nat} {Q : SnapshotMap}, FreshTokOffset tokOffset Q ->
    forall {B A : ActorId}, LMem B (snapSummary tokOffset Q).dom -> IsSnapReceptionist Q A ->
    DependsOn Q B A -> DependsOn (snapSummary tokOffset Q) B A
  -- Lemma 8.11: finalized summary union implies finalized full union.
  lem8_11 : forall {tokOffset : Nat} {Q1 Q2 : SnapshotMap}, DisjointDom Q1 Q2 ->
    FreshTokOffset tokOffset Q1 -> FreshTokOffset tokOffset Q2 -> IsPotentiallyFinalized Q1 ->
    Finalized (snapUnion (snapSummary tokOffset Q1) Q2) -> Finalized (snapUnion Q1 Q2)
  -- Corollary 8.12: finalized full union implies finalized summary union.
  cor8_12 : forall {tokOffset : Nat} {Q1 Q2 : SnapshotMap}, DisjointDom Q1 Q2 ->
    FreshTokOffset tokOffset Q1 -> FreshTokOffset tokOffset Q2 ->
    Finalized (snapUnion Q1 Q2) -> Finalized (snapUnion (snapSummary tokOffset Q1) Q2)
  -- Lemma 8.13: summary `alg1` membership preserves full-union `alg1` and covers receptionists.
  lem8_13 : forall {tokOffset : Nat} {Q1 Q2 : SnapshotMap}, DisjointDom Q1 Q2 ->
    FreshTokOffset tokOffset Q1 -> FreshTokOffset tokOffset Q2 -> IsPotentiallyFinalized Q1 ->
    forall {B : ActorId}, LMem B (alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom ->
    LMem B (alg1 (snapUnion Q1 Q2)).dom /\
      (LMem B (snapSummary tokOffset Q1).dom -> forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 B R ->
        LMem R (alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom)
  -- Theorem 8.14: complete cooperative detection via summary receptionists.
  thm8_14 : forall {tokOffset : Nat} {Q1 Q2 : SnapshotMap}, DisjointDom Q1 Q2 ->
    FreshTokOffset tokOffset Q1 -> FreshTokOffset tokOffset Q2 -> IsPotentiallyFinalized Q1 ->
    forall {B : ActorId}, LMem B Q1.dom ->
    ((forall R, IsSnapReceptionist Q1 R -> DependsOn Q1 B R ->
      LMem R (alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom) <->
     LMem B (alg1 (snapUnion Q1 Q2)).dom)
  -- Repaired Step 5: every actor in `Q1.dom` is finalized iff every receptionist is detected.
  step5 : forall {tokOffset : Nat} {Q1 Q2 : SnapshotMap}, DisjointDom Q1 Q2 ->
    FreshTokOffset tokOffset Q1 -> FreshTokOffset tokOffset Q2 -> IsPotentiallyFinalized Q1 ->
    ((forall B, LMem B Q1.dom -> LMem B (alg1 (snapUnion Q1 Q2)).dom) <->
     (forall R, IsSnapReceptionist Q1 R -> LMem R (alg1 (snapUnion (snapSummary tokOffset Q1) Q2)).dom))

/-- Certified inhabitant of `PlyukhinAgha22PaperBundle` assembling all `32` paper results. -/
theorem plyukhinagha22_paper_bundle : PlyukhinAgha22PaperBundle where
  lem4_1 := fun hreach B m hm => by
    cases m with
    | app ox _ =>
      cases ox with
      | none => exact lemma4_1_msg_unreleased_or_null hreach B _ hm
      | some _ => exact lemma4_1_msg_unreleased_or_null hreach B _ hm
    | info _ _ => exact lemma4_1_msg_unreleased_or_null hreach B _ hm
    | release _ _ => exact lemma4_1_msg_unreleased_or_null hreach B _ hm
  lem4_2 := @lemma4_2_stored_unreleased
  lem4_3 := @lemma4_3_msg_count_diff
  lem5_2 := @lemma5_2_chain_lemma
  thm5_3 := @theorem5_3_simple_garbage
  lem6_2 := @lemma6_2_consistentModCompaction
  lem6_3 := @lemma6_3_closed_characterization
  thm6_7 := @theorem6_7_consistent_finalized
  thm6_8 := @theorem6_8_finalized_invariant
  lem6_9 := @lemma6_9_no_msgs_along_chain
  lem6_10 := @lemma6_10_chain_to_snapChain
  cor6_11 := @corollary6_11_safety
  thm6_12 := @theorem6_12_liveness
  thm6_14 := @theorem6_14_finalized_implies_stronglyFinalized
  lem7_1 := @lemma7_1_union_finalized
  lem7_3 := @lemma7_3_sub_finalized_chain
  lem7_4 := @lemma7_4_sub_finalized_dependsOn
  lem7_6 := @lemma7_6_actorFinalizedIn_iff
  thm7_7 := @theorem7_7_alg1
  lem7_9 := @lemma7_9_alg2_execution
  lem8_2 := @lemma8_2_potFin_nonRecept_dependsOn_closed
  lem8_3 := @lemma8_3_potFin_nonRecept_blocked
  lem8_4 := @lemma8_4_potFin_union_closed
  lem8_5 := @lemma8_5_potFin_staged_extension
  thm8_6 := @theorem8_6_cooperative_finalization_safety
  cor8_7 := @corollary8_7_cooperative_liveness_and_closure
  lem8_9 := @lemma8_9_summary_potFin
  lem8_10 := @lemma8_10_summary_dependsOn_preservation
  lem8_11 := @lemma8_11_summary_finalized_to_union
  cor8_12 := @corollary8_12_union_finalized_to_summary
  lem8_13 := @lemma8_13_summary_alg1_receptionists
  thm8_14 := @theorem8_14_complete_cooperative_detection
  step5 := @step5_every_receptionist_iff

/-- Concrete cyclic garbage snapshot witness with mutual active references (`0 <-> 1`). -/
def witnessCycleQ : SnapshotMap :=
  let x := Refob.mk 1 0 1; let y := Refob.mk 2 1 0
  snapOfAssoc [(0, [Fact.created y, Fact.active x, Fact.sent x 0, Fact.received y 0]),
    (1, [Fact.created x, Fact.active y, Fact.sent y 0, Fact.received x 0])]

/-- Executable cycle verification: `witnessCycleQ` is finalized, strongly finalized, and detected
    by both `alg1` and `alg2`. -/
theorem witness_cycle_verified :
    Finalized witnessCycleQ /\ StronglyFinalized witnessCycleQ /\
    alg1Dom witnessCycleQ = [0, 1] /\ alg2Dom witnessCycleQ = [0, 1] := by
  have hf : Finalized witnessCycleQ := (finalizedB_eq_true_iff witnessCycleQ).1 (by decide)
  have hsf : StronglyFinalized witnessCycleQ := (stronglyFinalizedB_eq_true_iff witnessCycleQ).1 (by decide)
  exact And.intro hf (And.intro hsf (And.intro rfl rfl))

/-- Concrete witness separating Algorithm 1 from Algorithm 2 via stale `CreatedUsing` on a
    non-finalized parent `y` (released without active `x`). -/
def witnessAlg2GapQ : SnapshotMap :=
  let y := Refob.mk 1 0 1; let x := Refob.mk 2 0 1
  snapOfAssoc [(0, [Fact.createdUsing y x]), (1, [Fact.created y, Fact.released y, Fact.received x 0])]

/-- Separation theorem: `witnessAlg2GapQ` is `Finalized` with `alg1Dom = [0, 1]`, yet not
    `StronglyFinalized`, with `alg2Dom = [0]` strictly smaller than `alg1Dom`. -/
theorem witness_alg2_strictly_smaller_alg1 :
    Finalized witnessAlg2GapQ /\ Not (StronglyFinalized witnessAlg2GapQ) /\
    alg1Dom witnessAlg2GapQ = [0, 1] /\ alg2Dom witnessAlg2GapQ = [0] := by
  have hf : Finalized witnessAlg2GapQ := (finalizedB_eq_true_iff witnessAlg2GapQ).1 (by decide)
  have hns : Not (StronglyFinalized witnessAlg2GapQ) := fun hs => by
    have htb : stronglyFinalizedB witnessAlg2GapQ = true := (stronglyFinalizedB_eq_true_iff witnessAlg2GapQ).2 hs
    revert htb; decide
  exact And.intro hf (And.intro hns (And.intro rfl rfl))

/-- Concrete `[PlyukhinAgha22-P2-2]` compaction witness: compacting a released refob changes raw
    knowledge lists (`Phi1 != Phi2`) while preserving `CompactionStar` and `AgreeModCompaction`. -/
theorem witness_p22_compaction_agree :
    let y := Refob.mk 1 0 1; let phi1 : KnowledgeSet := [Fact.created y, Fact.released y]
    let phi2 : KnowledgeSet := stripCompacted y phi1
    phi1 != phi2 /\ CompactionStar phi1 phi2 /\ AgreeModCompaction phi1 phi2 := by
  let y := Refob.mk 1 0 1; let phi1 : KnowledgeSet := [Fact.created y, Fact.released y]
  let phi2 : KnowledgeSet := stripCompacted y phi1
  have hcs : CompactionStar phi1 phi2 := CompactionStar.tail (CompactionStar.refl phi1)
    (CompactionStep.compact y phi1 (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)))
  exact And.intro rfl (And.intro hcs (compactionStar_agreeModCompaction hcs))

/-- Concrete `[PlyukhinAgha22-P2-3]` freshness witness: token collision (`tokOffset = 1`) violates
    `FreshTokOffset` on a refob at `fakeRefob 1 0 1`, whereas `maxRefTok + 1` satisfies it. -/
def witnessCollisionQ : SnapshotMap :=
  let r := fakeRefob 1 0 1
  snapOfAssoc [(0, [Fact.active r, Fact.sent r 0]), (1, [Fact.created r, Fact.received r 0])]

/-- Verification of `[PlyukhinAgha22-P2-3]`: colliding `tokOffset = 1` violates freshness while
    `maxRefTok witnessCollisionQ + 1` guarantees `FreshTokOffset`. -/
theorem witness_p23_freshness_control :
    Not (FreshTokOffset 1 witnessCollisionQ) /\
    FreshTokOffset (maxRefTok witnessCollisionQ + 1) witnessCollisionQ := by
  refine And.intro (fun h => ?_) (freshTokOffset_succ_maxRefTok witnessCollisionQ)
  have hr : LMem (fakeRefob 1 0 1) (snapAllRefs witnessCollisionQ) := by decide
  exact absurd (h (fakeRefob 1 0 1) hr) (Nat.not_lt_of_ge (fakeRefob_ge_offset 1 0 1))

/-- Concrete `[PlyukhinAgha22-P2-4]` non-receptionist cross-boundary snapshot pair. -/
def witnessBoundaryQ1 : SnapshotMap :=
  let x := Refob.mk 1 1 2; snapOfAssoc [(0, []), (1, [Fact.active x, Fact.sent x 0])]

/-- Partner partition for `[PlyukhinAgha22-P2-4]` closing cross-boundary refob `x : 1 -> 2`. -/
def witnessBoundaryQ2 : SnapshotMap :=
  let x := Refob.mk 1 1 2; snapOfAssoc [(2, [Fact.created x, Fact.received x 0])]

/-- Verification of `[PlyukhinAgha22-P2-4]`: non-receptionist boundary sender `1` is retained
    in `(snapSummary tok witnessBoundaryQ1).dom` and detected by `alg1` in both unions. -/
theorem witness_p24_boundary_sender :
    Not (IsSnapReceptionist witnessBoundaryQ1 1) /\ LMem 1 (snapSummary 10 witnessBoundaryQ1).dom /\
    alg1Dom (snapUnion (snapSummary 10 witnessBoundaryQ1) witnessBoundaryQ2) = [1, 2] /\
    alg1Dom (snapUnion witnessBoundaryQ1 witnessBoundaryQ2) = [0, 1, 2] := by
  have hnr : Not (IsSnapReceptionist witnessBoundaryQ1 1) := fun hr => by
    have hb : isSnapReceptionistB witnessBoundaryQ1 1 = true :=
      (isSnapReceptionistB_eq_true_iff witnessBoundaryQ1 1).2 hr
    revert hb; decide
  exact And.intro hnr (And.intro (by decide) (And.intro rfl rfl))

/-- Concrete `[PlyukhinAgha22-P2-5]` multi-receptionist snapshot `Q1` (`0` finalized, `1` blocked on
    external `99`, and `3` depending on `1`). -/
def witnessTwoReceptsQ1 : SnapshotMap :=
  let r0 := Refob.mk 1 2 0; let r1 := Refob.mk 2 99 1; let d13 := Refob.mk 3 1 3
  snapOfAssoc [(0, [Fact.created r0, Fact.received r0 0]),
    (1, [Fact.created r1, Fact.active d13, Fact.sent d13 0]), (3, [Fact.created d13, Fact.received d13 0])]

/-- Partner snapshot `Q2` closing receptionist `0` of `witnessTwoReceptsQ1` while leaving `1` open. -/
def witnessTwoReceptsQ2 : SnapshotMap :=
  let r0 := Refob.mk 1 2 0; snapOfAssoc [(2, [Fact.active r0, Fact.sent r0 0])]

/-- Verification of `[PlyukhinAgha22-P2-5]`: receptionist `0` is finalized in the summary union,
    yet receptionist `1` and dependent actor `3` are not, proving why Step 5 requires every
    receptionist rather than merely one. -/
theorem witness_p25_multi_receptionist_control :
    IsSnapReceptionist witnessTwoReceptsQ1 0 /\ IsSnapReceptionist witnessTwoReceptsQ1 1 /\
    LMem 0 (alg1 (snapUnion (snapSummary 20 witnessTwoReceptsQ1) witnessTwoReceptsQ2)).dom /\
    Not (LMem 1 (alg1 (snapUnion (snapSummary 20 witnessTwoReceptsQ1) witnessTwoReceptsQ2)).dom) /\
    Not (LMem 3 (alg1 (snapUnion witnessTwoReceptsQ1 witnessTwoReceptsQ2)).dom) := by
  have hr0 := (isSnapReceptionistB_eq_true_iff witnessTwoReceptsQ1 0).1 (by decide)
  have hr1 := (isSnapReceptionistB_eq_true_iff witnessTwoReceptsQ1 1).1 (by decide)
  exact And.intro hr0 (And.intro hr1 (And.intro (by decide) (And.intro (by decide) (by decide))))

/-- Master certification theorem uniting the `32`-theorem paper bundle, executable cyclic garbage
    witness, `Algo 2` vs `Algo 1` separation witness, and `[PlyukhinAgha22-P2-2..5]` repair controls
    (with `[PlyukhinAgha22-P2-1]` proven across all `14` DRL rules inside `thm6_8`). -/
theorem plyukhinagha22_master_atlas :
    PlyukhinAgha22PaperBundle /\
    (Finalized witnessCycleQ /\ StronglyFinalized witnessCycleQ /\
      alg1Dom witnessCycleQ = [0, 1] /\ alg2Dom witnessCycleQ = [0, 1]) /\
    (Finalized witnessAlg2GapQ /\ Not (StronglyFinalized witnessAlg2GapQ) /\
      alg1Dom witnessAlg2GapQ = [0, 1] /\ alg2Dom witnessAlg2GapQ = [0]) /\
    (Not (FreshTokOffset 1 witnessCollisionQ) /\
      FreshTokOffset (maxRefTok witnessCollisionQ + 1) witnessCollisionQ) /\
    (Not (IsSnapReceptionist witnessBoundaryQ1 1) /\ LMem 1 (snapSummary 10 witnessBoundaryQ1).dom) /\
    (IsSnapReceptionist witnessTwoReceptsQ1 0 /\ IsSnapReceptionist witnessTwoReceptsQ1 1 /\
      LMem 0 (alg1 (snapUnion (snapSummary 20 witnessTwoReceptsQ1) witnessTwoReceptsQ2)).dom /\
      Not (LMem 1 (alg1 (snapUnion (snapSummary 20 witnessTwoReceptsQ1) witnessTwoReceptsQ2)).dom) /\
      Not (LMem 3 (alg1 (snapUnion witnessTwoReceptsQ1 witnessTwoReceptsQ2)).dom)) :=
  And.intro plyukhinagha22_paper_bundle (And.intro witness_cycle_verified
    (And.intro witness_alg2_strictly_smaller_alg1 (And.intro witness_p23_freshness_control
      (And.intro (And.intro witness_p24_boundary_sender.1 witness_p24_boundary_sender.2.1)
        witness_p25_multi_receptionist_control))))

end CompletePaperAtlasAndWitnesses

end PNP.PlyukhinAgha22