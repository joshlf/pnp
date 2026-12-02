/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NarrowSpaciousPebblingCore
import PNP.PebblingSubstitutionTimeSpace

/-!
# Nordström / Ben-Sasson–Nordström Clause-Space-to-Black–White-Pebbling Projection Engine

This module formalizes the general Resolution clause-space-to-black–white-pebbling projection
engine (`clauseSpace_to_bwPebble`) for arbitrary fan-in-`2` pebbling DAGs `G : PebDAG`,
connecting blackboard Resolution refutations directly to `BWPebTrace G` (`bwPebCost G`):

1. **Horn-Theory Subconfiguration Semantics (`HornSat`, `pebSubcfg_sound`):**
   Every pebble subconfiguration `sub : PebSubcfg G` denotes a Horn constraint over
   `z : Fin G.numVerts → Bool`:
   `(∀ w ∈ sub.white, z w = true) → match sub.head with | some v => z v = true | none => False`.
   We prove that every valid `SubcfgEvent` (`introVert`, `introSink`, `merge`, `erase`) preserves
   semantic entailment from `G`'s vertex/sink axioms, and prove **Forward-Chaining Horn
   Completeness** (`horn_forward_chain_subcfg`): for any live table `live` whose vertices lie in
   `U`, any Horn implication `(h, W)` semantically entailed by `live` (with `W ⊆ U`, `h ∈ U ∪ {⊥}`,
   and `h ∉ W`) is derivable by a sequence of valid `merge` events from `live` whose intermediate
   tables NEVER leave `U` (peak pebble count `≤ U.card`)!
2. **Semantic Support-Bounded Refutation Projection (`HornSupportRefutation` → `SubcfgDeriv G` →
   `BWPebTrace G`):**
   Given ANY sequence of Horn-closed sets `H_0 = univ, ..., H_T = ∅` supported on vertex sets `U_t`
   (`|U_t| ≤ s`) advancing via vertex axioms, sink axioms, or support-bounded weakening
   (`H_t ⊆ H_{t+1}`), forward chaining compiles the entire sequence into a valid `SubcfgDeriv G`
   of peak `≤ s + 3`, which `subcfgDeriv_to_bwPebTrace` (`NarrowSpaciousPebblingCore`) projects to
   a complete `BWPebTrace G` of peak `≤ s + 3` (`bwPebCost G ≤ s + 3`)!
3. **General `XORRefutation` & `pebXorCNF` Projection (`xorRefutation_to_bwPebTrace`,
   `pebXorCNF_clauseSpace_to_bwPebble`):**
   Instantiating the engine on any `XORRefutation G` (obtained from `resConfig_to_xorRefutation` in
   `PebblingSubstitutionTimeSpace`) yields the **universal Ben-Sasson–Nordström projection
   theorem for every `PebDAG G`**:
   - For every `π : ResConfigProof (pebXorCNF G)`: `bwPebCost G ≤ π.clauseSpace + 3`.
   - For every `π : ResSpaceProof (pebXorCNF G)`: `bwPebCost G ≤ resClauseSpace π + 3`.
4. **`pebOR2CNF` Semantic Lifting & Support-Bounded Projection (`SatOR2`,
   `resConfig_pebOR2_step_sound`, `pebOR2CNF_clauseSpace_to_bwPebble_of_support`):**
   We define the `OR₂` semantic projection `SatOR2 M`, prove step soundness for every
   `ResConfigStep` on `pebOR2CNF G` (`resConfig_pebOR2_step_sound`), and show that any
   blackboard refutation of `pebOR2CNF G` equipped with a support-size witness `s` compiles
   through `HornSupportRefutation` to `bwPebCost G ≤ s + 3`.

## References

- Eli Ben-Sasson and Jakob Nordström (2008), *Short Proofs May Be Spacious: An Optimal Separation
  of Space and Length in Resolution*, FOCS 2008, 709–718 (J. ACM 58(6), 2011).
- Jakob Nordström (2009), *Narrow Proofs May Be Spacious: Separating Space and Width in
  Resolution*, SIAM J. Comput. 39(1):59–121 (`doi:10.1137/060668250`; STOC 2006).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NordstromClauseSpaceProjectionEngine

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.NarrowSpaciousPebblingCore

/-! ## Section 1: Horn-Rule Semantics & Forward-Chaining Completeness for `SubcfgLive` -/

/-- Semantic Horn constraint denoted by a single pebble subconfiguration `sub : PebSubcfg G`:
if every white pebble `w ∈ sub.white` is true under `z`, then `sub.head` must hold (`z v = true`
for `some v`, or `False` for `none`). -/
def subcfgHolds {G : PebDAG} (sub : PebSubcfg G) (z : Fin G.numVerts → Bool) : Prop :=
  (∀ w ∈ sub.white, z w = true) →
    match sub.head with
    | some v => z v = true
    | none => False

/-- Semantic model set of a live subconfiguration table `live : SubcfgLive G`. -/
def liveModels {G : PebDAG} (live : SubcfgLive G) : Set (Fin G.numVerts → Bool) :=
  { z | ∀ p ∈ live, subcfgHolds p.2 z }

/-- Pointwise conjunction (`z₁ && z₂`) of two Boolean vertex assignments. -/
def boolAnd {n : Nat} (z₁ z₂ : Fin n → Bool) : Fin n → Bool :=
  fun v => z₁ v && z₂ v

/-- A set of vertex assignments `H` is Horn-closed if it is closed under pointwise conjunction. -/
def IsHornClosed {n : Nat} (H : Set (Fin n → Bool)) : Prop :=
  ∀ z₁ z₂, z₁ ∈ H → z₂ ∈ H → boolAnd z₁ z₂ ∈ H

/-- Projection (`U`-cylinder) of a set of assignments `H` onto vertex subset `U`: `z ∈ projSet H U`
iff some `y ∈ H` agrees with `z` on `U`. -/
def projSet {n : Nat} (H : Set (Fin n → Bool)) (U : Finset (Fin n)) : Set (Fin n → Bool) :=
  { z | ∃ y ∈ H, ∀ v ∈ U, z v = y v }

/-- `H` is contained in its own projection `projSet H U`. -/
theorem subset_projSet {n : Nat} (H : Set (Fin n → Bool)) (U : Finset (Fin n)) :
    H ⊆ projSet H U := fun z hz => ⟨z, hz, fun _ _ => rfl⟩

/-- If `H` is Horn-closed, then `projSet H U` is also Horn-closed. -/
theorem isHornClosed_projSet {n : Nat} {H : Set (Fin n → Bool)} (hH : IsHornClosed H)
    (U : Finset (Fin n)) : IsHornClosed (projSet H U) := by
  intro z₁ z₂ ⟨y₁, hy₁, ha₁⟩ ⟨y₂, hy₂, ha₂⟩
  refine ⟨boolAnd y₁ y₂, hH y₁ y₂ hy₁ hy₂, fun v hv => ?_⟩
  simp [boolAnd, ha₁ v hv, ha₂ v hv]

/-- `Set.univ` is Horn-closed. -/
theorem isHornClosed_univ (n : Nat) : IsHornClosed (Set.univ : Set (Fin n → Bool)) :=
  fun _ _ _ _ => Set.mem_univ _

/-- `pebVertAx G v` is Horn-closed: if `z₁` and `z₂` both satisfy `pebVertAx G v`, so does
`boolAnd z₁ z₂`. -/
theorem isHornClosed_pebVertAx (G : PebDAG) (v : Fin G.numVerts) :
    IsHornClosed { z | pebVertAx G v z } := by
  intro z₁ z₂ h₁ h₂
  simp only [Set.mem_ofPred_eq, pebVertAx] at h₁ h₂ ⊢
  cases hpar : G.parents v with
  | none =>
    rw [hpar] at h₁ h₂
    simp [boolAnd, h₁, h₂]
  | some uw =>
    rw [hpar] at h₁ h₂
    rcases uw with ⟨u, w⟩
    intro huv
    simp only [boolAnd, Bool.and_eq_true] at huv ⊢
    exact ⟨h₁ (by simp [huv.1.1, huv.2.1]), h₂ (by simp [huv.1.2, huv.2.2])⟩

/-- `{ z | z G.sink = false }` is Horn-closed. -/
theorem isHornClosed_sinkFalse (G : PebDAG) :
    IsHornClosed { z : Fin G.numVerts → Bool | z G.sink = false } := by
  intro z₁ z₂ h₁ _
  simp only [Set.mem_ofPred_eq] at h₁ ⊢
  simp [boolAnd, h₁]

/-- Intersection of two Horn-closed sets is Horn-closed. -/
theorem isHornClosed_inter {n : Nat} {A B : Set (Fin n → Bool)}
    (hA : IsHornClosed A) (hB : IsHornClosed B) : IsHornClosed (A ∩ B) :=
  fun z₁ z₂ h₁ h₂ => ⟨hA z₁ z₂ h₁.1 h₂.1, hB z₁ z₂ h₁.2 h₂.2⟩

/-- `liveModels live` is always Horn-closed. -/
theorem isHornClosed_liveModels {G : PebDAG} (live : SubcfgLive G) :
    IsHornClosed (liveModels live) := by
  intro z₁ z₂ h₁ h₂ p hp hw
  have hw1 : ∀ w ∈ p.2.white, z₁ w = true := fun w hwm => (Bool.and_eq_true .. |>.mp (hw w hwm)).1
  have hw2 : ∀ w ∈ p.2.white, z₂ w = true := fun w hwm => (Bool.and_eq_true .. |>.mp (hw w hwm)).2
  have hr1 := h₁ p hp hw1
  have hr2 := h₂ p hp hw2
  cases hh : p.2.head with
  | none => rw [hh] at hr1; exact hr1
  | some v => rw [hh] at hr1 hr2; simp [boolAnd, hr1, hr2]

/-- Soundness of `pebVertAx G v` for `⟨some v, dagParentSet G v⟩`. -/
theorem subcfgHolds_vertAx {G : PebDAG} (v : Fin G.numVerts) (z : Fin G.numVerts → Bool) :
    subcfgHolds ⟨some v, dagParentSet G v⟩ z ↔ pebVertAx G v z := by
  unfold subcfgHolds dagParentSet pebVertAx
  cases hpar : G.parents v with
  | none => simp
  | some uw =>
    rcases uw with ⟨u, w⟩
    constructor
    · intro h huv
      simp only [Bool.and_eq_true] at huv
      apply h
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huv.1
      · exact huv.2
    · intro h hw
      apply h
      have hu := hw u (Finset.mem_insert_self u {w})
      have hw' := hw w (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      simp [hu, hw']

/-- Soundness of `{ z | z G.sink = false }` for `⟨none, {G.sink}⟩`. -/
theorem subcfgHolds_sink {G : PebDAG} (z : Fin G.numVerts → Bool) :
    subcfgHolds ⟨none, {G.sink}⟩ z ↔ z G.sink = false := by
  unfold subcfgHolds
  constructor
  · intro h
    cases hz : z G.sink with
    | false => rfl
    | true =>
      exfalso
      apply h
      intro w hw
      simp only [Finset.mem_singleton] at hw
      subst hw; exact hz
  · intro h hw
    have hs := hw G.sink (Finset.mem_singleton_self G.sink)
    rw [h] at hs; cases hs

/-- Soundness of a `merge` step: merging `o` and `i` (`i.head = some u`) yields a subconfiguration
entailed by `o` and `i`. -/
theorem subcfgHolds_merge {G : PebDAG} {o i : PebSubcfg G} {u : Fin G.numVerts}
    (hih : i.head = some u) {z : Fin G.numVerts → Bool}
    (ho : subcfgHolds o z) (hi : subcfgHolds i z) :
    subcfgHolds ⟨o.head, (o.white.erase u) ∪ i.white⟩ z := by
  intro hw
  have hi_true : z u = true := by
    have h1 := hi (fun w hwm => hw w (Finset.mem_union_right _ hwm))
    rwa [hih] at h1
  apply ho
  intro w hwm
  by_cases hwu : w = u
  · subst hwu; exact hi_true
  · exact hw w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu, hwm⟩))

/-- Every live entry's vertices lie in `U` iff `livePebbles live ⊆ U`. -/
private theorem livePebbles_subset_iff {G : PebDAG} (live : SubcfgLive G)
    (U : Finset (Fin G.numVerts)) :
    livePebbles live ⊆ U ↔
      ∀ p ∈ live, (∀ v, p.2.head = some v → v ∈ U) ∧ p.2.white ⊆ U := by
  constructor
  · intro h p hp
    refine ⟨fun v hv => h (Finset.mem_union_left _ ((mem_liveBlack_iff live v).mpr ⟨p, hp, hv⟩)),
      fun w hw => h (Finset.mem_union_right _ ((mem_liveWhite_iff live w).mpr ⟨p, hp, hw⟩))⟩
  · intro h x hx
    rcases Finset.mem_union.mp hx with hxB | hxW
    · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff live x).mp hxB
      exact (h p hp).1 x hph
    · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff live x).mp hxW
      exact (h p hp).2 hpw

/-- Execution state for building a `SubcfgDeriv G` with monotonic fresh IDs (`nextId`) and
duplicate-free live IDs (`hnodup`). -/
private structure DerivBuilder (G : PebDAG) where
  live : SubcfgLive G
  events : List (SubcfgEvent G)
  nextId : Nat
  hrun : runSubcfgEvents [] events = live
  hvalid : subcfgEventsValid [] ∅ events
  hused : ∀ e ∈ events, e.targetId < nextId
  hnodup : (live.map Prod.fst).Nodup
  hpeak : Nat
  hpeak_le : subcfgEventsPeak [] events ≤ hpeak

private theorem liveLookup_none_of_ge {G : PebDAG} {live : SubcfgLive G} {N : Nat}
    (h : ∀ p ∈ live, p.1 < N) {k : Nat} (hk : N ≤ k) : liveLookup live k = none := by
  unfold liveLookup
  cases hf : live.find? (fun p => p.1 == k) with
  | none => rfl
  | some p =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [beq_iff_eq] at hpred
    have hlt := h p hmem
    omega

private theorem runSubcfgEvents_append {G : PebDAG} (live : SubcfgLive G)
    (es₁ es₂ : List (SubcfgEvent G)) :
    runSubcfgEvents live (es₁ ++ es₂) = runSubcfgEvents (runSubcfgEvents live es₁) es₂ := by
  induction es₁ generalizing live with
  | nil => rfl
  | cons e es ih => exact ih (applySubcfgEvent live e)

private theorem subcfgEventsPeak_append {G : PebDAG} (live : SubcfgLive G)
    (es₁ es₂ : List (SubcfgEvent G)) :
    subcfgEventsPeak live (es₁ ++ es₂) =
      max (subcfgEventsPeak live es₁) (subcfgEventsPeak (runSubcfgEvents live es₁) es₂) := by
  induction es₁ generalizing live with
  | nil =>
    simp only [List.nil_append, subcfgEventsPeak, runSubcfgEvents]
    cases es₂ with
    | nil => simp [subcfgEventsPeak]
    | cons e es =>
      simp only [subcfgEventsPeak]
      exact (max_eq_right (le_max_left _ _)).symm
  | cons e es ih =>
    simp only [List.cons_append, subcfgEventsPeak, runSubcfgEvents]
    rw [ih (applySubcfgEvent live e), max_assoc]

/-- Collect all non-erase target IDs added to `used` along `es`. -/
private def usedAfter {G : PebDAG} (used : Finset Nat) : List (SubcfgEvent G) → Finset Nat
  | [] => used
  | e :: es => usedAfter (match e with | .erase _ => used | _ => insert e.targetId used) es

private theorem subcfgEventsValid_append {G : PebDAG} (live : SubcfgLive G) (used : Finset Nat)
    (es₁ es₂ : List (SubcfgEvent G)) :
    subcfgEventsValid live used (es₁ ++ es₂) ↔
      subcfgEventsValid live used es₁ ∧
      subcfgEventsValid (runSubcfgEvents live es₁) (usedAfter used es₁) es₂ := by
  induction es₁ generalizing live used with
  | nil => simp [subcfgEventsValid, runSubcfgEvents, usedAfter]
  | cons e es ih =>
    simp only [List.cons_append, subcfgEventsValid, runSubcfgEvents, usedAfter]
    rw [ih]
    tauto

private theorem mem_usedAfter_lt {G : PebDAG} (es : List (SubcfgEvent G)) (used : Finset Nat)
    (N : Nat) (hu : ∀ x ∈ used, x < N) (he : ∀ e ∈ es, e.targetId < N) :
    ∀ x ∈ usedAfter used es, x < N := by
  induction es generalizing used with
  | nil => exact hu
  | cons e es ih =>
    apply ih
    · cases e with
      | erase _ => exact hu
      | _ =>
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxm
        · exact he _ (List.mem_cons_self ..)
        · exact hu x hxm
    · exact fun e' he' => he e' (List.mem_cons_of_mem _ he')

private theorem live_ids_lt {G : PebDAG} (es : List (SubcfgEvent G)) (live : SubcfgLive G)
    (N : Nat) (hl : ∀ p ∈ live, p.1 < N) (he : ∀ e ∈ es, e.targetId < N) :
    ∀ p ∈ runSubcfgEvents live es, p.1 < N := by
  induction es generalizing live with
  | nil => exact hl
  | cons e es ih =>
    apply ih
    · intro p hp
      cases e with
      | introVert id v =>
        simp only [applySubcfgEvent, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact he _ (List.mem_cons_self ..)
        · exact hl p hp'
      | introSink id =>
        simp only [applySubcfgEvent, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact he _ (List.mem_cons_self ..)
        · exact hl p hp'
      | merge id oid iid u =>
        dsimp only [applySubcfgEvent] at hp
        split at hp
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact he _ (List.mem_cons_self ..)
          · exact hl p hp'
        · exact hl p hp
      | erase id => exact hl p (List.mem_of_mem_filter hp)
    · exact fun e' he' => he e' (List.mem_cons_of_mem _ he')

private theorem DerivBuilder.live_lt {G : PebDAG} (b : DerivBuilder G) :
    ∀ p ∈ b.live, p.1 < b.nextId := by
  rw [← b.hrun]
  exact live_ids_lt b.events [] b.nextId (fun _ h => by cases h) b.hused

private theorem DerivBuilder.used_lt {G : PebDAG} (b : DerivBuilder G) :
    ∀ x ∈ usedAfter ∅ b.events, x < b.nextId :=
  mem_usedAfter_lt b.events ∅ b.nextId (fun _ h => by cases h) b.hused

private theorem DerivBuilder.not_mem_used {G : PebDAG} (b : DerivBuilder G) :
    b.nextId ∉ usedAfter ∅ b.events := fun hm =>
  Nat.lt_irrefl b.nextId (b.used_lt b.nextId hm)

private theorem DerivBuilder.not_mem_live_ids {G : PebDAG} (b : DerivBuilder G) :
    b.nextId ∉ b.live.map Prod.fst := by
  intro hm
  obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
  have hlt := b.live_lt p hp
  omega

private theorem mem_of_liveLookup_eq_some {G : PebDAG} {live : SubcfgLive G}
    {id : Nat} {sub : PebSubcfg G} (hlk : liveLookup live id = some sub) :
    (id, sub) ∈ live := by
  unfold liveLookup at hlk
  cases hf : live.find? (fun p => p.1 == id) with
  | none => simp [hf] at hlk
  | some q =>
    rw [hf] at hlk
    simp only [Option.map_some, Option.some.injEq] at hlk
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    simp only [beq_iff_eq] at h2
    rcases q with ⟨qid, qs⟩
    dsimp only at h2 hlk
    subst h2; subst hlk
    exact h1

private theorem DerivBuilder.lookup_of_mem {G : PebDAG} (b : DerivBuilder G)
    {p : Nat × PebSubcfg G} (hp : p ∈ b.live) : liveLookup b.live p.1 = some p.2 := by
  have aux : ∀ (l : SubcfgLive G), (l.map Prod.fst).Nodup → ∀ q ∈ l, liveLookup l q.1 = some q.2 := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
      intro hnd q hq
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hq with rfl | hqs
      · simp [liveLookup, List.find?_cons]
      · have hne : x.1 ≠ q.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hqs)
        have hrec := ih hnd.2 q hqs
        simpa [liveLookup, List.find?_cons, beq_false_of_ne hne] using hrec
  exact aux b.live b.hnodup p hp

private def DerivBuilder.init (G : PebDAG) (M : Nat) : DerivBuilder G where
  live := []
  events := []
  nextId := 0
  hrun := rfl
  hvalid := trivial
  hused := fun _ h => by cases h
  hnodup := List.nodup_nil
  hpeak := M
  hpeak_le := by simp [subcfgEventsPeak, livePebbles, liveBlack, liveWhite]

private def DerivBuilder.pushIntroVert {G : PebDAG} (b : DerivBuilder G) (v : Fin G.numVerts)
    (hcard : (livePebbles ((b.nextId, ⟨some v, dagParentSet G v⟩) :: b.live)).card ≤ b.hpeak) :
    DerivBuilder G where
  live := (b.nextId, ⟨some v, dagParentSet G v⟩) :: b.live
  events := b.events ++ [.introVert b.nextId v]
  nextId := b.nextId + 1
  hrun := by rw [runSubcfgEvents_append, b.hrun]; rfl
  hvalid := by
    rw [subcfgEventsValid_append, b.hrun]
    exact ⟨b.hvalid, b.not_mem_used, trivial⟩
  hused := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact Nat.lt_succ_of_lt (b.hused e h1)
    · simp only [List.mem_singleton] at h2; subst h2; exact Nat.lt_succ_self _
  hnodup := List.nodup_cons.mpr ⟨b.not_mem_live_ids, b.hnodup⟩
  hpeak := b.hpeak
  hpeak_le := by
    rw [subcfgEventsPeak_append, b.hrun]
    apply max_le b.hpeak_le
    simp only [subcfgEventsPeak, applySubcfgEvent]
    have hcur : (livePebbles b.live).card ≤ b.hpeak := by
      have hsub : livePebbles b.live ⊆
          livePebbles ((b.nextId, ⟨some v, dagParentSet G v⟩) :: b.live) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hB | hW
        · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff b.live x).mp hB
          exact Finset.mem_union_left _
            ((mem_liveBlack_iff _ x).mpr ⟨p, List.mem_cons_of_mem _ hp, hph⟩)
        · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff b.live x).mp hW
          exact Finset.mem_union_right _
            ((mem_liveWhite_iff _ x).mpr ⟨p, List.mem_cons_of_mem _ hp, hpw⟩)
      exact le_trans (Finset.card_le_card hsub) hcard
    exact max_le hcur hcard

private def DerivBuilder.pushIntroSink {G : PebDAG} (b : DerivBuilder G)
    (hcard : (livePebbles ((b.nextId, ⟨none, {G.sink}⟩) :: b.live)).card ≤ b.hpeak) :
    DerivBuilder G where
  live := (b.nextId, ⟨none, {G.sink}⟩) :: b.live
  events := b.events ++ [.introSink b.nextId]
  nextId := b.nextId + 1
  hrun := by rw [runSubcfgEvents_append, b.hrun]; rfl
  hvalid := by
    rw [subcfgEventsValid_append, b.hrun]
    exact ⟨b.hvalid, b.not_mem_used, trivial⟩
  hused := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact Nat.lt_succ_of_lt (b.hused e h1)
    · simp only [List.mem_singleton] at h2; subst h2; exact Nat.lt_succ_self _
  hnodup := List.nodup_cons.mpr ⟨b.not_mem_live_ids, b.hnodup⟩
  hpeak := b.hpeak
  hpeak_le := by
    rw [subcfgEventsPeak_append, b.hrun]
    apply max_le b.hpeak_le
    simp only [subcfgEventsPeak, applySubcfgEvent]
    have hcur : (livePebbles b.live).card ≤ b.hpeak := by
      have hsub : livePebbles b.live ⊆ livePebbles ((b.nextId, ⟨none, {G.sink}⟩) :: b.live) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hB | hW
        · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff b.live x).mp hB
          exact Finset.mem_union_left _
            ((mem_liveBlack_iff _ x).mpr ⟨p, List.mem_cons_of_mem _ hp, hph⟩)
        · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff b.live x).mp hW
          exact Finset.mem_union_right _
            ((mem_liveWhite_iff _ x).mpr ⟨p, List.mem_cons_of_mem _ hp, hpw⟩)
      exact le_trans (Finset.card_le_card hsub) hcard
    exact max_le hcur hcard

private def DerivBuilder.pushMerge {G : PebDAG} (b : DerivBuilder G)
    (oid iid : Nat) (u : Fin G.numVerts) {o i : PebSubcfg G}
    (ho : liveLookup b.live oid = some o) (hi : liveLookup b.live iid = some i)
    (hih : i.head = some u) (huo : u ∈ o.white)
    (hcur : (livePebbles b.live).card ≤ b.hpeak) :
    DerivBuilder G where
  live := (b.nextId, ⟨o.head, (o.white.erase u) ∪ i.white⟩) :: b.live
  events := b.events ++ [.merge b.nextId oid iid u]
  nextId := b.nextId + 1
  hrun := by
    rw [runSubcfgEvents_append, b.hrun]
    simp [runSubcfgEvents, applySubcfgEvent, ho, hi]
  hvalid := by
    rw [subcfgEventsValid_append, b.hrun]
    exact ⟨b.hvalid, ⟨b.not_mem_used, o, i, ho, hi, hih, huo⟩, trivial⟩
  hused := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact Nat.lt_succ_of_lt (b.hused e h1)
    · simp only [List.mem_singleton] at h2; subst h2; exact Nat.lt_succ_self _
  hnodup := List.nodup_cons.mpr ⟨b.not_mem_live_ids, b.hnodup⟩
  hpeak := b.hpeak
  hpeak_le := by
    rw [subcfgEventsPeak_append, b.hrun]
    apply max_le b.hpeak_le
    simp only [subcfgEventsPeak, applySubcfgEvent, ho, hi]
    have hsub : livePebbles ((b.nextId, ⟨o.head, (o.white.erase u) ∪ i.white⟩) :: b.live) ⊆
        livePebbles b.live := by
      have ho_mem : (oid, o) ∈ b.live := by
        unfold liveLookup at ho
        cases hf : b.live.find? (fun p => p.1 == oid) with
        | none => simp [hf] at ho
        | some p =>
          rw [hf] at ho; simp only [Option.map_some, Option.some.injEq] at ho
          have h1 := List.mem_of_find?_eq_some hf
          have h2 := List.find?_some hf; simp only [beq_iff_eq] at h2
          rcases p with ⟨pid, ps⟩; simp only at h2 ho; subst h2; subst ho; exact h1
      have hi_mem : (iid, i) ∈ b.live := by
        unfold liveLookup at hi
        cases hf : b.live.find? (fun p => p.1 == iid) with
        | none => simp [hf] at hi
        | some p =>
          rw [hf] at hi; simp only [Option.map_some, Option.some.injEq] at hi
          have h1 := List.mem_of_find?_eq_some hf
          have h2 := List.find?_some hf; simp only [beq_iff_eq] at h2
          rcases p with ⟨pid, ps⟩; simp only at h2 hi; subst h2; subst hi; exact h1
      intro x hx
      rcases Finset.mem_union.mp hx with hB | hW
      · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff _ x).mp hB
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Finset.mem_union_left _ ((mem_liveBlack_iff b.live x).mpr ⟨(oid, o), ho_mem, hph⟩)
        · exact Finset.mem_union_left _ ((mem_liveBlack_iff b.live x).mpr ⟨p, hp', hph⟩)
      · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff _ x).mp hW
        rcases List.mem_cons.mp hp with rfl | hp'
        · rcases Finset.mem_union.mp hpw with h1 | h2
          · exact Finset.mem_union_right _
              ((mem_liveWhite_iff b.live x).mpr ⟨(oid, o), ho_mem, Finset.mem_of_mem_erase h1⟩)
          · exact Finset.mem_union_right _
              ((mem_liveWhite_iff b.live x).mpr ⟨(iid, i), hi_mem, h2⟩)
        · exact Finset.mem_union_right _ ((mem_liveWhite_iff b.live x).mpr ⟨p, hp', hpw⟩)
    exact max_le hcur (le_trans (Finset.card_le_card hsub) hcur)

private def DerivBuilder.pushErase {G : PebDAG} (b : DerivBuilder G) (id : Nat)
    (hid : id < b.nextId) (hcur : (livePebbles b.live).card ≤ b.hpeak) :
    DerivBuilder G where
  live := liveErase b.live id
  events := b.events ++ [.erase id]
  nextId := b.nextId
  hrun := by rw [runSubcfgEvents_append, b.hrun]; rfl
  hvalid := by
    rw [subcfgEventsValid_append, b.hrun]
    exact ⟨b.hvalid, trivial, trivial⟩
  hused := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact b.hused e h1
    · simp only [List.mem_singleton] at h2; subst h2; exact hid
  hnodup := by
    have haux : ∀ (l : SubcfgLive G), (l.map Prod.fst).Nodup →
        ((liveErase l id).map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [liveErase, List.filter_cons]
        split_ifs
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => hnd.1 ?_, ih hnd.2⟩
          obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
          exact List.mem_map.mpr ⟨q, List.mem_of_mem_filter hq, heq⟩
        · exact ih hnd.2
    exact haux b.live b.hnodup
  hpeak := b.hpeak
  hpeak_le := by
    rw [subcfgEventsPeak_append, b.hrun]
    apply max_le b.hpeak_le
    simp only [subcfgEventsPeak, applySubcfgEvent]
    have hsub : livePebbles (liveErase b.live id) ⊆ livePebbles b.live := by
      intro x hx
      rcases Finset.mem_union.mp hx with hB | hW
      · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff _ x).mp hB
        exact Finset.mem_union_left _
          ((mem_liveBlack_iff b.live x).mpr ⟨p, List.mem_of_mem_filter hp, hph⟩)
      · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff _ x).mp hW
        exact Finset.mem_union_right _
          ((mem_liveWhite_iff b.live x).mpr ⟨p, List.mem_of_mem_filter hp, hpw⟩)
    exact max_le hcur (le_trans (Finset.card_le_card hsub) hcur)

/-- Helper: `liveLookup` on `b.pushMerge` preserves all old lookups (since `b.nextId` is fresh)
and maps `b.nextId` to the merged subconfiguration. -/
private theorem liveLookup_pushMerge_new {G : PebDAG} (b : DerivBuilder G)
    (oid iid : Nat) (u : Fin G.numVerts) {o i : PebSubcfg G}
    (ho : liveLookup b.live oid = some o) (hi : liveLookup b.live iid = some i)
    (hih : i.head = some u) (huo : u ∈ o.white) (hcur : (livePebbles b.live).card ≤ b.hpeak) :
    liveLookup (b.pushMerge oid iid u ho hi hih huo hcur).live b.nextId =
      some ⟨o.head, (o.white.erase u) ∪ i.white⟩ := by
  simp [DerivBuilder.pushMerge, liveLookup]

private theorem liveLookup_pushMerge_old {G : PebDAG} (b : DerivBuilder G)
    (oid iid : Nat) (u : Fin G.numVerts) {o i : PebSubcfg G}
    (ho : liveLookup b.live oid = some o) (hi : liveLookup b.live iid = some i)
    (hih : i.head = some u) (huo : u ∈ o.white) (hcur : (livePebbles b.live).card ≤ b.hpeak)
    {k : Nat} (hk : k < b.nextId) :
    liveLookup (b.pushMerge oid iid u ho hi hih huo hcur).live k = liveLookup b.live k := by
  have hne : (b.nextId == k) = false := beq_false_of_ne (by omega)
  simp [DerivBuilder.pushMerge, liveLookup, List.find?_cons, hne]

/-- Merging `sub = ⟨h, B⟩` (at `curId`) iteratively against a list of vertices `xs` whose derivations
`known : Fin G.numVerts → Option (Nat × Finset (Fin G.numVerts))` have `W_u ⊆ W` (for every
`u ∈ xs` with `known u = some (uid, W_u)`). Never adds any pebbles outside `livePebbles b.live`. -/
private theorem merge_body_list {G : PebDAG}
    (W : Finset (Fin G.numVerts))
    (known : Fin G.numVerts → Option (Nat × Finset (Fin G.numVerts)))
    (xs : List (Fin G.numVerts)) :
    ∀ (b : DerivBuilder G) (curId : Nat) (h : Option (Fin G.numVerts)) (B : Finset (Fin G.numVerts)),
      (livePebbles b.live).card ≤ b.hpeak →
      (∀ u idu Wu, known u = some (idu, Wu) →
        idu < b.nextId ∧ liveLookup b.live idu = some ⟨some u, Wu⟩ ∧ Wu ⊆ W) →
      curId < b.nextId →
      liveLookup b.live curId = some ⟨h, B⟩ →
      ∃ (b' : DerivBuilder G) (outId : Nat) (B' : Finset (Fin G.numVerts)),
        b'.hpeak = b.hpeak ∧
        b.nextId ≤ b'.nextId ∧
        livePebbles b'.live = livePebbles b.live ∧
        liveModels b.live ⊆ liveModels b'.live ∧
        (∀ p ∈ b.live, p ∈ b'.live) ∧
        (∀ k < b.nextId, liveLookup b'.live k = liveLookup b.live k) ∧
        outId < b'.nextId ∧
        liveLookup b'.live outId = some ⟨h, B'⟩ ∧
        B' ⊆ (B \ xs.toFinset) ∪ W ∪ (xs.toFinset.filter (fun u => known u = none)) := by
  induction xs with
  | nil =>
    intro b curId h B _ _ hcid hlook
    refine ⟨b, curId, B, rfl, le_rfl, rfl, Set.Subset.rfl, fun _ hp => hp, fun _ _ => rfl,
      hcid, hlook, ?_⟩
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa using hx))
  | cons u us ih =>
    intro b curId h B hcur hknown hcid hlook
    by_cases huB : u ∈ B
    · cases hku : known u with
      | none =>
        obtain ⟨b', outId, B', hp, hnid, hpeb, hmod, hsubL, hpres, hout, hlook', hB'⟩ :=
          ih b curId h B hcur hknown hcid hlook
        refine ⟨b', outId, B', hp, hnid, hpeb, hmod, hsubL, hpres, hout, hlook', ?_⟩
        intro x hx
        have hx' := hB' hx
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, List.toFinset_cons,
          Finset.mem_insert] at hx' ⊢
        rcases hx' with (⟨hxB, hnus⟩ | hxW) | ⟨hxus, hkn⟩
        · by_cases hxu : x = u
          · subst hxu; exact Or.inr ⟨Or.inl rfl, hku⟩
          · exact Or.inl (Or.inl ⟨hxB, by push Not; exact ⟨hxu, hnus⟩⟩)
        · exact Or.inl (Or.inr hxW)
        · exact Or.inr ⟨Or.inr hxus, hkn⟩
      | some idWu =>
        rcases idWu with ⟨idu, Wu⟩
        obtain ⟨hidu_lt, hidu_look, hWuW⟩ := hknown u idu Wu hku
        let b1 := b.pushMerge curId idu u hlook hidu_look rfl huB hcur
        have ho_mem : (curId, ⟨h, B⟩) ∈ b.live := mem_of_liveLookup_eq_some hlook
        have hi_mem : (idu, ⟨some u, Wu⟩) ∈ b.live := mem_of_liveLookup_eq_some hidu_look
        have hb1_peb : livePebbles b1.live = livePebbles b.live := by
          apply Finset.Subset.antisymm
          · intro x hx
            rcases Finset.mem_union.mp hx with hB | hW
            · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff _ x).mp hB
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact Finset.mem_union_left _
                  ((mem_liveBlack_iff b.live x).mpr ⟨(curId, ⟨h, B⟩), ho_mem, hph⟩)
              · exact Finset.mem_union_left _ ((mem_liveBlack_iff b.live x).mpr ⟨p, hp', hph⟩)
            · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff _ x).mp hW
              rcases List.mem_cons.mp hp with rfl | hp'
              · rcases Finset.mem_union.mp hpw with h1 | h2
                · exact Finset.mem_union_right _
                    ((mem_liveWhite_iff b.live x).mpr ⟨(curId, ⟨h, B⟩), ho_mem,
                      Finset.mem_of_mem_erase h1⟩)
                · exact Finset.mem_union_right _
                    ((mem_liveWhite_iff b.live x).mpr ⟨(idu, ⟨some u, Wu⟩), hi_mem, h2⟩)
              · exact Finset.mem_union_right _ ((mem_liveWhite_iff b.live x).mpr ⟨p, hp', hpw⟩)
          · intro x hx
            rcases Finset.mem_union.mp hx with hB | hW
            · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff b.live x).mp hB
              exact Finset.mem_union_left _
                ((mem_liveBlack_iff _ x).mpr ⟨p, List.mem_cons_of_mem _ hp, hph⟩)
            · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff b.live x).mp hW
              exact Finset.mem_union_right _
                ((mem_liveWhite_iff _ x).mpr ⟨p, List.mem_cons_of_mem _ hp, hpw⟩)
        have hb1_mod : liveModels b.live ⊆ liveModels b1.live := by
          intro z hz p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact subcfgHolds_merge rfl (hz _ ho_mem) (hz _ hi_mem)
          · exact hz p hp'
        have hknown1 : ∀ v idv Wv, known v = some (idv, Wv) →
            idv < b1.nextId ∧ liveLookup b1.live idv = some ⟨some v, Wv⟩ ∧ Wv ⊆ W := by
          intro v idv Wv hkv
          obtain ⟨hlt, hlk, hsubW⟩ := hknown v idv Wv hkv
          refine ⟨Nat.lt_succ_of_lt hlt, ?_, hsubW⟩
          rw [liveLookup_pushMerge_old b curId idu u hlook hidu_look rfl huB hcur hlt, hlk]
        have hcur1 : (livePebbles b1.live).card ≤ b1.hpeak := by
          rw [hb1_peb]; exact hcur
        have hlook1 : liveLookup b1.live b.nextId = some ⟨h, (B.erase u) ∪ Wu⟩ :=
          liveLookup_pushMerge_new b curId idu u hlook hidu_look rfl huB hcur
        obtain ⟨b', outId, B', hp, hnid, hpeb, hmod, hsubL, hpres, hout, hlook', hB'⟩ :=
          ih b1 b.nextId h ((B.erase u) ∪ Wu) hcur1 hknown1 (Nat.lt_succ_self b.nextId) hlook1
        refine ⟨b', outId, B', hp, le_trans (Nat.le_succ _) hnid, hpeb.trans hb1_peb,
          hb1_mod.trans hmod, fun p hp' => hsubL p (List.mem_cons_of_mem _ hp'), ?_, hout, hlook', ?_⟩
        · intro k hk
          rw [hpres k (Nat.lt_succ_of_lt hk),
            liveLookup_pushMerge_old b curId idu u hlook hidu_look rfl huB hcur hk]
        · intro x hx
          have hx' := hB' hx
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
            List.toFinset_cons, Finset.mem_insert] at hx' ⊢
          rcases hx' with (⟨⟨hxu, hxB⟩ | hxWu, hnus⟩ | hxW) | ⟨hxus, hkn⟩
          · exact Or.inl (Or.inl ⟨hxB, fun h => h.elim hxu hnus⟩)
          · exact Or.inl (Or.inr (hWuW hxWu))
          · exact Or.inl (Or.inr hxW)
          · exact Or.inr ⟨Or.inr hxus, hkn⟩
    · obtain ⟨b', outId, B', hp, hnid, hpeb, hmod, hsubL, hpres, hout, hlook', hB'⟩ :=
        ih b curId h B hcur hknown hcid hlook
      refine ⟨b', outId, B', hp, hnid, hpeb, hmod, hsubL, hpres, hout, hlook', ?_⟩
      intro x hx
      have hx' := hB' hx
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, List.toFinset_cons,
        Finset.mem_insert] at hx' ⊢
      rcases hx' with (⟨hxB, hnus⟩ | hxW) | ⟨hxus, hkn⟩
      · have hxu : x ≠ u := fun heq => huB (heq ▸ hxB)
        exact Or.inl (Or.inl ⟨hxB, fun h => h.elim hxu hnus⟩)
      · exact Or.inl (Or.inr hxW)
      · exact Or.inr ⟨Or.inr hxus, hkn⟩

/-- **Forward-Chaining Completeness for `SubcfgLive` (`horn_forward_chain_subcfg`):**
Given a `DerivBuilder` `b` (with `(livePebbles b.live).card ≤ b.hpeak`), a white-assumption set `W`,
and a target head `h : Option (Fin G.numVerts)` such that `liveModels b.live` semantically entails
`subcfgHolds ⟨h, W⟩` (and if `h = some v`, then `v ∉ W`), there exists a sequence of `merge`-only
steps extending `b` to `b'` with:
- the exact same pebble set (`livePebbles b'.live = livePebbles b.live`, so peak is UNCHANGED!),
- the exact same model set (`liveModels b'.live = liveModels b.live`),
- a live entry `(outId, ⟨h', W'⟩)` where `W' ⊆ W` and either `h' = none` (a contradiction `W' → ⊥`,
  which ALSO entails `W → h`!) or `h' = h`! -/
private theorem horn_forward_chain_subcfg {G : PebDAG} (b0 : DerivBuilder G)
    (W : Finset (Fin G.numVerts)) (target : Option (Fin G.numVerts))
    (hcur0 : (livePebbles b0.live).card ≤ b0.hpeak)
    (hnonTriv : ∀ v, target = some v → v ∉ W)
    (hentails : ∀ z ∈ liveModels b0.live, subcfgHolds ⟨target, W⟩ z) :
    ∃ (b' : DerivBuilder G) (outId : Nat) (h' : Option (Fin G.numVerts))
      (W' : Finset (Fin G.numVerts)),
      b'.hpeak = b0.hpeak ∧
      b0.nextId ≤ b'.nextId ∧
      livePebbles b'.live = livePebbles b0.live ∧
      liveModels b'.live = liveModels b0.live ∧
      (∀ p ∈ b0.live, p ∈ b'.live) ∧
      (∀ k < b0.nextId, liveLookup b'.live k = liveLookup b0.live k) ∧
      outId < b'.nextId ∧
      liveLookup b'.live outId = some ⟨h', W'⟩ ∧
      W' ⊆ W ∧
      (h' = none ∨ h' = target) := by
  classical
  -- Induction on fuel `k = G.numVerts - |K|` where `K = W ∪ { u | known u ≠ none }`!
  have hloop : ∀ (fuel : Nat) (b : DerivBuilder G)
      (known : Fin G.numVerts → Option (Nat × Finset (Fin G.numVerts)))
      (K : Finset (Fin G.numVerts)),
      G.numVerts - K.card ≤ fuel →
      b.hpeak = b0.hpeak →
      b0.nextId ≤ b.nextId →
      livePebbles b.live = livePebbles b0.live →
      liveModels b.live = liveModels b0.live →
      (∀ p ∈ b0.live, p ∈ b.live) →
      (∀ k < b0.nextId, liveLookup b.live k = liveLookup b0.live k) →
      W ⊆ K →
      (∀ u ∈ K, u ∈ W ∨ ∃ idu Wu, known u = some (idu, Wu)) →
      (∀ u idu Wu, known u = some (idu, Wu) →
        idu < b.nextId ∧ liveLookup b.live idu = some ⟨some u, Wu⟩ ∧ Wu ⊆ W ∧ u ∈ K) →
      ∃ (b' : DerivBuilder G) (outId : Nat) (h' : Option (Fin G.numVerts))
        (W' : Finset (Fin G.numVerts)),
        b'.hpeak = b0.hpeak ∧
        b0.nextId ≤ b'.nextId ∧
        livePebbles b'.live = livePebbles b0.live ∧
        liveModels b'.live = liveModels b0.live ∧
        (∀ p ∈ b0.live, p ∈ b'.live) ∧
        (∀ k < b0.nextId, liveLookup b'.live k = liveLookup b0.live k) ∧
        outId < b'.nextId ∧
        liveLookup b'.live outId = some ⟨h', W'⟩ ∧
        W' ⊆ W ∧
        (h' = none ∨ h' = target) := by
    intro fuel
    induction fuel with
    | zero =>
      intro b known K hfuel hpk hnid hpeb hmod hsubL hpres hWK hKcov hknown
      -- Since `G.numVerts - K.card = 0`, `K = Finset.univ`!
      have hKuniv : K = Finset.univ := Finset.eq_univ_of_card K (by
        have hle := Finset.card_le_univ K
        simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
        omega)
      cases htar : target with
      | some v =>
        have hvK : v ∈ K := hKuniv ▸ Finset.mem_univ v
        rcases hKcov v hvK with hvW | ⟨idv, Wv, hkv⟩
        · exact absurd hvW (hnonTriv v htar)
        · obtain ⟨hlt, hlk, hWvW, _⟩ := hknown v idv Wv hkv
          exact ⟨b, idv, some v, Wv, hpk, hnid, hpeb, hmod, hsubL, hpres, hlt, hlk, hWvW,
            Or.inr rfl⟩
      | none =>
        let zAll : Fin G.numVerts → Bool := fun _ => true
        have hnotM : zAll ∉ liveModels b0.live := by
          intro hm
          have h := hentails zAll hm
          rw [htar] at h
          exact h (fun _ _ => rfl)
        rw [← hmod] at hnotM
        simp only [liveModels, Set.mem_ofPred_eq, not_forall] at hnotM
        obtain ⟨p, hp, hfail⟩ := hnotM
        have hph : p.2.head = none := by
          cases hh : p.2.head with
          | none => rfl
          | some v => exfalso; apply hfail; intro _; simp [hh, zAll]
        have hcur : (livePebbles b.live).card ≤ b.hpeak := by
          rw [hpeb, hpk]; exact hcur0
        have hp_lt : p.1 < b.nextId := b.live_lt p hp
        have hp_lk : liveLookup b.live p.1 = some ⟨none, p.2.white⟩ := by
          have := b.lookup_of_mem hp
          cases hp2 : p.2 with
          | mk hd wh =>
            rw [hp2] at hph
            dsimp only at hph
            subst hph
            simpa [hp2] using this
        obtain ⟨b1, outId, B', hp1, hnid1, hpeb1, hmod1, hsubL1, hpres1, hout1, hlk1, hB'⟩ :=
          merge_body_list W known p.2.white.toList b p.1 none p.2.white hcur
            (fun u idu Wu hku => by
              obtain ⟨a1, a2, a3, _⟩ := hknown u idu Wu hku; exact ⟨a1, a2, a3⟩)
            hp_lt hp_lk
        have hB'_sub : B' ⊆ W := by
          intro x hx
          have hx' := hB' hx
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
            List.mem_toFinset, Finset.mem_toList] at hx'
          rcases hx' with (⟨hxB, hnB⟩ | hxW) | ⟨_, hkn⟩
          · exact absurd hxB hnB
          · exact hxW
          · have hxK : x ∈ K := hKuniv ▸ Finset.mem_univ x
            rcases hKcov x hxK with hxW | ⟨idx, Wx, hkx⟩
            · exact hxW
            · rw [hkn] at hkx; cases hkx
        have hmod1_eq : liveModels b1.live = liveModels b0.live := by
          apply Set.Subset.antisymm
          · intro z hz q hq; exact hz q (hsubL1 q (hsubL q hq))
          · exact hmod ▸ hmod1
        refine ⟨b1, outId, none, B', hp1.trans hpk, le_trans hnid hnid1, hpeb1.trans hpeb,
          hmod1_eq, fun q hq => hsubL1 q (hsubL q hq),
          fun k hk => (hpres1 k (lt_of_lt_of_le hk hnid)).trans (hpres k hk),
          hout1, hlk1, hB'_sub, Or.inl rfl⟩
    | succ fuel ih =>
      intro b known K hfuel hpk hnid hpeb hmod hsubL hpres hWK hKcov hknown
      -- Test indicator `zK v := decide (v ∈ K)`.
      let zK : Fin G.numVerts → Bool := fun v => decide (v ∈ K)
      by_cases hmodK : zK ∈ liveModels b.live
      · -- `zK` satisfies ALL rules of `b.live`, so `zK ∈ liveModels b0.live`, hence `subcfgHolds ⟨target, W⟩ zK`!
        have hz0 : zK ∈ liveModels b0.live := hmod ▸ hmodK
        have hsat := hentails zK hz0 (fun w hw => by simp [zK, hWK hw])
        cases htar : target with
        | none => rw [htar] at hsat; exact False.elim hsat
        | some v =>
          rw [htar] at hsat
          have hvK : v ∈ K := of_decide_eq_true hsat
          rcases hKcov v hvK with hvW | ⟨idv, Wv, hkv⟩
          · exact absurd hvW (hnonTriv v htar)
          · obtain ⟨hlt, hlk, hWvW, _⟩ := hknown v idv Wv hkv
            exact ⟨b, idv, some v, Wv, hpk, hnid, hpeb, hmod, hsubL, hpres, hlt, hlk, hWvW,
              Or.inr rfl⟩
      · -- Some rule `p ∈ b.live` fails on `zK` (`p.2.white ⊆ K`, head `none` or `some v` with `v ∉ K`).
        simp only [liveModels, Set.mem_ofPred_eq, not_forall] at hmodK
        obtain ⟨p, hp, hfail⟩ := hmodK
        have hwhiteK : p.2.white ⊆ K := by
          intro w hw
          by_contra hnotK
          apply hfail
          intro hall
          have hwT := hall w hw
          simp [zK, hnotK] at hwT
        have hcur : (livePebbles b.live).card ≤ b.hpeak := by rw [hpeb, hpk]; exact hcur0
        have hp_lt : p.1 < b.nextId := b.live_lt p hp
        have hp_lk : liveLookup b.live p.1 = some p.2 := b.lookup_of_mem hp
        obtain ⟨b1, outId, B', hp1, hnid1, hpeb1, hmod1, hsubL1, hpres1, hout1, hlk1, hB'⟩ :=
          merge_body_list W known p.2.white.toList b p.1 p.2.head p.2.white hcur
            (fun u idu Wu hku => by
              obtain ⟨a1, a2, a3, _⟩ := hknown u idu Wu hku; exact ⟨a1, a2, a3⟩)
            hp_lt hp_lk
        have hB'_sub : B' ⊆ W := by
          intro x hx
          have hx' := hB' hx
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
            List.mem_toFinset, Finset.mem_toList] at hx'
          rcases hx' with (⟨hxB, hnB⟩ | hxW) | ⟨hxB, hkn⟩
          · exact absurd hxB hnB
          · exact hxW
          · rcases hKcov x (hwhiteK hxB) with hxW | ⟨idx, Wx, hkx⟩
            · exact hxW
            · rw [hkn] at hkx; cases hkx
        have hmod1_eq : liveModels b1.live = liveModels b0.live := by
          apply Set.Subset.antisymm
          · intro z hz q hq; exact hz q (hsubL1 q (hsubL q hq))
          · exact hmod ▸ hmod1
        cases hhd : p.2.head with
        | none =>
          rw [hhd] at hlk1
          exact ⟨b1, outId, none, B', hp1.trans hpk, le_trans hnid hnid1, hpeb1.trans hpeb,
            hmod1_eq, fun q hq => hsubL1 q (hsubL q hq),
            fun k hk => (hpres1 k (lt_of_lt_of_le hk hnid)).trans (hpres k hk),
            hout1, hlk1, hB'_sub, Or.inl rfl⟩
        | some v =>
          have hvnotK : v ∉ K := by
            intro hvK
            apply hfail
            intro _
            simp [hhd, zK, hvK]
          rw [hhd] at hlk1
          let K1 := insert v K
          let known1 : Fin G.numVerts → Option (Nat × Finset (Fin G.numVerts)) :=
            fun u => if u = v then some (outId, B') else known u
          have hcard1 : K1.card = K.card + 1 := Finset.card_insert_of_notMem hvnotK
          have hfuel1 : G.numVerts - K1.card ≤ fuel := by
            have hle : K1.card ≤ G.numVerts := by simpa using Finset.card_le_univ K1
            omega
          refine ih b1 known1 K1 hfuel1 (hp1.trans hpk) (le_trans hnid hnid1)
            (hpeb1.trans hpeb) hmod1_eq (fun q hq => hsubL1 q (hsubL q hq))
            (fun k hk => (hpres1 k (lt_of_lt_of_le hk hnid)).trans (hpres k hk))
            (hWK.trans (Finset.subset_insert v K)) ?_ ?_
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl | huK
            · exact Or.inr ⟨outId, B', by simp [known1]⟩
            · rcases hKcov u huK with huW | ⟨idu, Wu, hku⟩
              · exact Or.inl huW
              · have huv : u ≠ v := fun heq => hvnotK (heq ▸ huK)
                exact Or.inr ⟨idu, Wu, by simp [known1, huv, hku]⟩
          · intro u idu Wu hku
            dsimp only [known1] at hku
            split_ifs at hku with huv
            · subst huv
              injection hku with hpair
              have hid_eq : outId = idu := congrArg Prod.fst hpair
              have hB_eq : B' = Wu := congrArg Prod.snd hpair
              subst hid_eq; subst hB_eq
              exact ⟨hout1, hlk1, hB'_sub, Finset.mem_insert_self u K⟩
            · obtain ⟨hlt, hlk, hWuW, huK⟩ := hknown u idu Wu hku
              exact ⟨lt_of_lt_of_le hlt hnid1, (hpres1 idu hlt).trans hlk, hWuW,
                Finset.mem_insert_of_mem huK⟩
  exact hloop G.numVerts b0 (fun _ => none) W (Nat.sub_le _ _) rfl le_rfl rfl rfl
    (fun _ h => h) (fun _ _ => rfl) Finset.Subset.rfl (fun u hu => Or.inl hu)
    (fun _ _ _ h => by cases h)

/-! ## Section 2: Compiling `HornSupportRefutation` into `SubcfgDeriv G` & `BWPebTrace G` -/

/-- A support-bounded Horn refutation sequence over `G`: a sequence of Horn-closed assignment sets
`sets t` (`0 ≤ t ≤ len`), each depending ONLY on `supports t` (`|supports t| ≤ maxSpace`), starting
from `Set.univ`, ending at `∅`, and advancing at each step by either:
- weakening (`sets t ⊆ sets (t + 1)`),
- intersecting with `pebVertAx G v`, or
- intersecting with `{ z | z G.sink = false }`. -/
structure HornSupportRefutation (G : PebDAG) where
  len : Nat
  maxSpace : Nat
  sets : Nat → Set (Fin G.numVerts → Bool)
  supports : Nat → Finset (Fin G.numVerts)
  start_univ : sets 0 = Set.univ
  end_empty : sets len = ∅
  horn_closed : ∀ t, t ≤ len → IsHornClosed (sets t)
  support_card_le : ∀ t, t ≤ len → (supports t).card ≤ maxSpace
  local_sets : ∀ t, t ≤ len → ∀ z z' : Fin G.numVerts → Bool,
    (∀ v ∈ supports t, z' v = z v) → z ∈ sets t → z' ∈ sets t
  step_valid : ∀ t, t < len →
    (sets t ⊆ sets (t + 1)) ∨
    (∃ v : Fin G.numVerts, sets t ∩ { z | pebVertAx G v z } ⊆ sets (t + 1)) ∨
    (sets t ∩ { z | z G.sink = false } ⊆ sets (t + 1))

/-- Derive a finite list of target Horn rules `rules : List (PebSubcfg G)` from `b` via repeated
`horn_forward_chain_subcfg` calls, keeping `livePebbles` unchanged and recording the new IDs
`keepIds` whose entries are all supported inside `U'`. -/
private theorem derive_rule_list {G : PebDAG}
    (U' : Finset (Fin G.numVerts)) (rules : List (PebSubcfg G)) :
    ∀ (b : DerivBuilder G),
      (livePebbles b.live).card ≤ b.hpeak →
      (∀ r ∈ rules, (∀ v, r.head = some v → v ∈ U' ∧ v ∉ r.white) ∧
        r.white ⊆ U' ∧ ∀ z ∈ liveModels b.live, subcfgHolds r z) →
      ∃ (b' : DerivBuilder G) (keepIds : Finset Nat),
        b'.hpeak = b.hpeak ∧
        b.nextId ≤ b'.nextId ∧
        livePebbles b'.live = livePebbles b.live ∧
        liveModels b'.live = liveModels b.live ∧
        (∀ p ∈ b.live, p ∈ b'.live) ∧
        (∀ k < b.nextId, liveLookup b'.live k = liveLookup b.live k) ∧
        (∀ p ∈ b'.live, p.1 ∈ keepIds →
          (∀ v, p.2.head = some v → v ∈ U') ∧ p.2.white ⊆ U') ∧
        (∀ r ∈ rules, ∀ z, (∀ p ∈ b'.live, p.1 ∈ keepIds → subcfgHolds p.2 z) →
          subcfgHolds r z) := by
  induction rules with
  | nil =>
    intro b _ _
    exact ⟨b, ∅, rfl, le_rfl, rfl, rfl, fun _ h => h, fun _ _ => rfl,
      fun _ _ h => absurd h (Finset.notMem_empty _), fun _ h => by cases h⟩
  | cons r rs ih =>
    intro b hcur hrules
    have hr := hrules r (List.mem_cons_self ..)
    obtain ⟨b1, outId, h', W', hp1, hnid1, hpeb1, hmod1, hsubL1, hpres1, hout1, hlk1, hW', hhd'⟩ :=
      horn_forward_chain_subcfg b r.white r.head hcur (fun v hv => (hr.1 v hv).2) hr.2.2
    have hcur1 : (livePebbles b1.live).card ≤ b1.hpeak := by rw [hpeb1, hp1]; exact hcur
    have hrs1 : ∀ r' ∈ rs, (∀ v, r'.head = some v → v ∈ U' ∧ v ∉ r'.white) ∧
        r'.white ⊆ U' ∧ ∀ z ∈ liveModels b1.live, subcfgHolds r' z := by
      intro r' hr'
      have h0 := hrules r' (List.mem_cons_of_mem _ hr')
      exact ⟨h0.1, h0.2.1, fun z hz => h0.2.2 z (hmod1 ▸ hz)⟩
    obtain ⟨b2, keep2, hp2, hnid2, hpeb2, hmod2, hsubL2, hpres2, hkeepU2, hcov2⟩ :=
      ih b1 hcur1 hrs1
    have hout_mem1 : (outId, ⟨h', W'⟩) ∈ b1.live := mem_of_liveLookup_eq_some hlk1
    have hout_mem2 : (outId, ⟨h', W'⟩) ∈ b2.live := hsubL2 _ hout_mem1
    have hlk2 : liveLookup b2.live outId = some ⟨h', W'⟩ := (hpres2 outId hout1).trans hlk1
    refine ⟨b2, insert outId keep2, hp2.trans hp1, le_trans hnid1 hnid2, hpeb2.trans hpeb1,
      hmod2.trans hmod1, fun q hq => hsubL2 q (hsubL1 q hq),
      fun k hk => (hpres2 k (lt_of_lt_of_le hk hnid1)).trans (hpres1 k hk), ?_, ?_⟩
    · intro p hp hmem
      rcases Finset.mem_insert.mp hmem with heq | hmem2
      · have hplk := b2.lookup_of_mem hp
        rw [heq, hlk2] at hplk
        injection hplk with hp2eq
        rw [← hp2eq]
        refine ⟨fun v hv => ?_, hW'.trans hr.2.1⟩
        rcases hhd' with hnone | hsame
        · rw [hnone] at hv; cases hv
        · exact (hr.1 v (hsame.symm.trans hv)).1
      · exact hkeepU2 p hp hmem2
    · intro r' hr' z hsat
      rcases List.mem_cons.mp hr' with rfl | hrs'
      · have hhold : subcfgHolds ⟨h', W'⟩ z :=
          hsat (outId, ⟨h', W'⟩) hout_mem2 (Finset.mem_insert_self _ _)
        intro hWtrue
        have hW'true : ∀ w ∈ W', z w = true := fun w hw => hWtrue w (hW' hw)
        have hres := hhold hW'true
        rcases hhd' with hnone | hsame
        · rw [hnone] at hres; exact False.elim hres
        · rw [hsame] at hres; exact hres
      · exact hcov2 r' hrs' z (fun p hp hm => hsat p hp (Finset.mem_insert_of_mem hm))

/-- Erase every entry whose ID belongs to `ids` from `b`, preserving `hpeak` and `nextId`. -/
private theorem erase_id_list {G : PebDAG} (ids : List Nat) :
    ∀ (b : DerivBuilder G),
      (livePebbles b.live).card ≤ b.hpeak →
      (∀ id ∈ ids, id < b.nextId) →
      ∃ b' : DerivBuilder G,
        b'.hpeak = b.hpeak ∧
        b'.nextId = b.nextId ∧
        (∀ p, p ∈ b'.live ↔ p ∈ b.live ∧ p.1 ∉ ids) := by
  induction ids with
  | nil =>
    intro b _ _
    exact ⟨b, rfl, rfl, fun p => by simp⟩
  | cons id rest ih =>
    intro b hcur hids
    have hid : id < b.nextId := hids id (List.mem_cons_self ..)
    let b1 := b.pushErase id hid hcur
    have hsub1 : livePebbles b1.live ⊆ livePebbles b.live := by
      intro x hx
      rcases Finset.mem_union.mp hx with hB | hW
      · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff _ x).mp hB
        exact Finset.mem_union_left _
          ((mem_liveBlack_iff b.live x).mpr ⟨p, List.mem_of_mem_filter hp, hph⟩)
      · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff _ x).mp hW
        exact Finset.mem_union_right _
          ((mem_liveWhite_iff b.live x).mpr ⟨p, List.mem_of_mem_filter hp, hpw⟩)
    have hcur1 : (livePebbles b1.live).card ≤ b1.hpeak :=
      le_trans (Finset.card_le_card hsub1) hcur
    obtain ⟨b2, hp2, hnid2, hmem2⟩ :=
      ih b1 hcur1 (fun x hx => hids x (List.mem_cons_of_mem _ hx))
    refine ⟨b2, hp2, hnid2, fun p => ?_⟩
    rw [hmem2]
    simp only [b1, DerivBuilder.pushErase, liveErase, List.mem_filter, bne_iff_ne, ne_eq,
      List.mem_cons, not_or]
    tauto

/-- Pointwise conjunction of a non-empty list of Boolean assignments. -/
private def boolAndList {n : Nat} : List (Fin n → Bool) → Fin n → Bool
  | [] => fun _ => true
  | [z] => z
  | z :: zs => boolAnd z (boolAndList zs)

private theorem boolAndList_mem {n : Nat} {H : Set (Fin n → Bool)} (hH : IsHornClosed H) :
    ∀ (l : List (Fin n → Bool)), l ≠ [] → (∀ z ∈ l, z ∈ H) → boolAndList l ∈ H
  | [], hne, _ => absurd rfl hne
  | [z], _, hall => hall z (List.mem_cons_self ..)
  | z :: z' :: zs, _, hall =>
      hH z (boolAndList (z' :: zs)) (hall z (List.mem_cons_self ..))
        (boolAndList_mem hH (z' :: zs) (List.cons_ne_nil _ _)
          (fun y hy => hall y (List.mem_cons_of_mem _ hy)))

private theorem boolAndList_eq_true_iff {n : Nat} (v : Fin n) :
    ∀ (l : List (Fin n → Bool)), l ≠ [] →
      (boolAndList l v = true ↔ ∀ z ∈ l, z v = true)
  | [], hne => absurd rfl hne
  | [z], _ => by simp [boolAndList]
  | z :: z' :: zs, _ => by
      simp only [boolAndList, boolAnd, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      rw [boolAndList_eq_true_iff v (z' :: zs) (List.cons_ne_nil _ _)]
      simp only [List.mem_cons, forall_eq_or_imp]

-- Finite enumeration of all non-trivial Horn rules over support `U'` that hold on `H'`.
private noncomputable def hornRulesOfSet {G : PebDAG}
    (U' : Finset (Fin G.numVerts)) (H' : Set (Fin G.numVerts → Bool)) : List (PebSubcfg G) := by
  classical
  exact (U'.powerset.toList.flatMap fun W =>
    (none :: U'.toList.map some).map fun hd => (⟨hd, W⟩ : PebSubcfg G)).filter fun r =>
      decide ((∀ v, r.head = some v → v ∉ r.white) ∧ ∀ z ∈ H', subcfgHolds r z)

private theorem hornRulesOfSet_valid {G : PebDAG}
    (U' : Finset (Fin G.numVerts)) (H' : Set (Fin G.numVerts → Bool))
    {r : PebSubcfg G} (hr : r ∈ hornRulesOfSet U' H') :
    (∀ v, r.head = some v → v ∈ U' ∧ v ∉ r.white) ∧
    r.white ⊆ U' ∧
    (∀ z ∈ H', subcfgHolds r z) := by
  classical
  unfold hornRulesOfSet at hr
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_powerset, List.mem_map, List.mem_cons] at hr
  obtain ⟨⟨W, hWU, hd, hhd, hr_eq⟩, hnt, hhold⟩ := hr
  subst hr_eq
  refine ⟨fun v hv => ⟨?_, hnt v hv⟩, hWU, hhold⟩
  rcases hhd with rfl | ⟨u, hu, heq⟩
  · cases hv
  · subst heq; injection hv with huv; subst huv; exact hu

private theorem mem_hornRulesOfSet {G : PebDAG}
    (U' : Finset (Fin G.numVerts)) (H' : Set (Fin G.numVerts → Bool))
    (r : PebSubcfg G)
    (hhead : ∀ v, r.head = some v → v ∈ U' ∧ v ∉ r.white)
    (hwhite : r.white ⊆ U')
    (hhold : ∀ z ∈ H', subcfgHolds r z) :
    r ∈ hornRulesOfSet U' H' := by
  classical
  unfold hornRulesOfSet
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_powerset, List.mem_map, List.mem_cons]
  refine ⟨⟨r.white, hwhite, r.head, ?_, by cases r; rfl⟩, fun v hv => (hhead v hv).2, hhold⟩
  cases hh : r.head with
  | none => left; rfl
  | some v => right; exact ⟨v, (hhead v hh).1, rfl⟩

/-- **Exact Horn Characterization over Finite Support (`hornRulesOfSet_exact`):**
if `H'` is Horn-closed and depends only on `U'`, then any assignment `z` satisfying all rules in
`hornRulesOfSet U' H'` lies in `H'`. -/
private theorem hornRulesOfSet_exact {G : PebDAG}
    (U' : Finset (Fin G.numVerts)) (H' : Set (Fin G.numVerts → Bool))
    (hHorn : IsHornClosed H')
    (hLoc : ∀ z z' : Fin G.numVerts → Bool, (∀ v ∈ U', z' v = z v) → z ∈ H' → z' ∈ H')
    (z : Fin G.numVerts → Bool)
    (hsat : ∀ r ∈ hornRulesOfSet U' H', subcfgHolds r z) :
    z ∈ H' := by
  classical
  let W : Finset (Fin G.numVerts) := U'.filter (fun u => z u = true)
  have hWU : W ⊆ U' := Finset.filter_subset _ _
  have hWtrue : ∀ w ∈ W, z w = true := fun w hw => (Finset.mem_filter.mp hw).2
  let S : Finset (Fin G.numVerts → Bool) :=
    Finset.univ.filter (fun y => y ∈ H' ∧ ∀ w ∈ W, y w = true)
  by_cases hSne : S.Nonempty
  · have hne : S.toList ≠ [] := by
      intro hempty
      obtain ⟨y, hy⟩ := hSne
      have : y ∈ S.toList := Finset.mem_toList.mpr hy
      rw [hempty] at this; cases this
    let yMin := boolAndList S.toList
    have hyMin_H : yMin ∈ H' :=
      boolAndList_mem hHorn S.toList hne fun y hy =>
        (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2.1
    refine hLoc yMin z (fun v hvU => ?_) hyMin_H
    cases hzv : z v with
    | true =>
      have hvW : v ∈ W := Finset.mem_filter.mpr ⟨hvU, hzv⟩
      have hyT : yMin v = true :=
        (boolAndList_eq_true_iff v S.toList hne).mpr fun y hy =>
          (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2.2 v hvW
      exact hyT.symm
    | false =>
      have hvnotW : v ∉ W := fun hm => by
        have := hWtrue v hm; rw [hzv] at this; cases this
      cases hyv : yMin v with
      | false => rfl
      | true =>
        exfalso
        have hall : ∀ y ∈ H', subcfgHolds ⟨some v, W⟩ y := by
          intro y hyH hyW
          have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyH, hyW⟩
          exact (boolAndList_eq_true_iff v S.toList hne).mp hyv y (Finset.mem_toList.mpr hyS)
        have hr_mem : (⟨some v, W⟩ : PebSubcfg G) ∈ hornRulesOfSet U' H' :=
          mem_hornRulesOfSet U' H' ⟨some v, W⟩
            (fun u hu => by injection hu with heq; subst heq; exact ⟨hvU, hvnotW⟩)
            hWU hall
        have hzvT := hsat ⟨some v, W⟩ hr_mem hWtrue
        dsimp only at hzvT
        rw [hzv] at hzvT; cases hzvT
  · exfalso
    have hall : ∀ y ∈ H', subcfgHolds ⟨none, W⟩ y := by
      intro y hyH hyW
      exact hSne ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyH, hyW⟩⟩
    have hr_mem : (⟨none, W⟩ : PebSubcfg G) ∈ hornRulesOfSet U' H' :=
      mem_hornRulesOfSet U' H' ⟨none, W⟩ (fun _ h => by cases h) hWU hall
    exact hsat ⟨none, W⟩ hr_mem hWtrue

private theorem card_dagParentSet_le_two (G : PebDAG) (v : Fin G.numVerts) :
    (dagParentSet G v).card ≤ 2 := by
  unfold dagParentSet
  cases G.parents v with
  | none => simp
  | some uw =>
    exact le_trans (Finset.card_insert_le _ _) (by simp)

private theorem livePebbles_cons_le_add {G : PebDAG} (live : SubcfgLive G)
    (id : Nat) (sub : PebSubcfg G) :
    livePebbles ((id, sub) :: live) ⊆
      livePebbles live ∪ (match sub.head with | some v => insert v sub.white | none => sub.white) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hB | hW
  · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff _ x).mp hB
    rcases List.mem_cons.mp hp with rfl | hp'
    · apply Finset.mem_union_right
      dsimp only at hph
      rw [hph]; exact Finset.mem_insert_self x _
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((mem_liveBlack_iff live x).mpr ⟨p, hp', hph⟩))
  · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff _ x).mp hW
    rcases List.mem_cons.mp hp with rfl | hp'
    · apply Finset.mem_union_right
      dsimp only at hpw
      cases sub.head with
      | none => exact hpw
      | some v => exact Finset.mem_insert_of_mem hpw
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((mem_liveWhite_iff live x).mpr ⟨p, hp', hpw⟩))

/-- **Compilation of `HornSupportRefutation G` into `SubcfgDeriv G`:**
every support-bounded Horn refutation of `G` with max support size `s` compiles to a valid
subconfiguration derivation `D : SubcfgDeriv G` of peak pebble count `≤ s + 3`. -/
theorem hornSupportRefutation_to_subcfgDeriv {G : PebDAG} (ref : HornSupportRefutation G) :
    ∃ D : SubcfgDeriv G, D.peak ≤ ref.maxSpace + 3 := by
  classical
  have hbuild : ∀ t, t ≤ ref.len →
      ∃ b : DerivBuilder G,
        b.hpeak = ref.maxSpace + 3 ∧
        livePebbles b.live ⊆ ref.supports t ∧
        liveModels b.live ⊆ ref.sets t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨DerivBuilder.init G (ref.maxSpace + 3), rfl, ?_, ?_⟩
      · simp [DerivBuilder.init, livePebbles, liveBlack, liveWhite]
      · rw [ref.start_univ]; exact Set.subset_univ _
    | succ t ih =>
      intro htle
      have htlt : t < ref.len := Nat.lt_of_succ_le htle
      obtain ⟨b, hpk, hpeb, hmod⟩ := ih (Nat.le_of_lt htlt)
      have hcard_b : (livePebbles b.live).card ≤ ref.maxSpace :=
        le_trans (Finset.card_le_card hpeb) (ref.support_card_le t (Nat.le_of_lt htlt))
      -- Step 1: perform the axiom introduction (if any) to get `bMid` with `liveModels bMid.live ⊆ ref.sets (t + 1)`.
      have hmid : ∃ bMid : DerivBuilder G,
          bMid.hpeak = ref.maxSpace + 3 ∧
          (livePebbles bMid.live).card ≤ bMid.hpeak ∧
          liveModels bMid.live ⊆ ref.sets (t + 1) := by
        rcases ref.step_valid t htlt with hweak | ⟨v, hvert⟩ | hsink
        · exact ⟨b, hpk, by omega, hmod.trans hweak⟩
        · have hcard_new :
              (livePebbles ((b.nextId, ⟨some v, dagParentSet G v⟩) :: b.live)).card ≤ b.hpeak := by
            have hsub := livePebbles_cons_le_add b.live b.nextId ⟨some v, dagParentSet G v⟩
            have h1 := Finset.card_le_card hsub
            dsimp only at h1
            have h2 := Finset.card_union_le (livePebbles b.live) (insert v (dagParentSet G v))
            have h3 := Finset.card_insert_le v (dagParentSet G v)
            have h4 := card_dagParentSet_le_two G v
            omega
          let bMid := b.pushIntroVert v hcard_new
          refine ⟨bMid, hpk, hcard_new, fun z hz => hvert ⟨hmod (fun p hp => hz p (List.mem_cons_of_mem _ hp)), ?_⟩⟩
          exact (subcfgHolds_vertAx v z).mp (hz _ (List.mem_cons_self ..))
        · have hcard_new :
              (livePebbles ((b.nextId, ⟨none, {G.sink}⟩) :: b.live)).card ≤ b.hpeak := by
            have hsub := livePebbles_cons_le_add b.live b.nextId ⟨none, {G.sink}⟩
            have h1 := Finset.card_le_card hsub
            dsimp only at h1
            have h2 := Finset.card_union_le (livePebbles b.live) ({G.sink} : Finset (Fin G.numVerts))
            simp only [Finset.card_singleton] at h2
            omega
          let bMid := b.pushIntroSink hcard_new
          refine ⟨bMid, hpk, hcard_new, fun z hz => hsink ⟨hmod (fun p hp => hz p (List.mem_cons_of_mem _ hp)), ?_⟩⟩
          exact (subcfgHolds_sink z).mp (hz _ (List.mem_cons_self ..))
      obtain ⟨bMid, hpkMid, hcurMid, hmodMid⟩ := hmid
      -- Step 2: derive all non-trivial Horn rules of `ref.sets (t + 1)` over `ref.supports (t + 1)`.
      let U' := ref.supports (t + 1)
      let H' := ref.sets (t + 1)
      let rules := hornRulesOfSet U' H'
      have hrules : ∀ r ∈ rules,
          (∀ v, r.head = some v → v ∈ U' ∧ v ∉ r.white) ∧
          r.white ⊆ U' ∧
          ∀ z ∈ liveModels bMid.live, subcfgHolds r z := by
        intro r hr
        obtain ⟨h1, h2, h3⟩ := hornRulesOfSet_valid U' H' hr
        exact ⟨h1, h2, fun z hz => h3 z (hmodMid hz)⟩
      obtain ⟨b1, keepIds, hp1, _, hpeb1, _, _, _, hkeepU1, hcov1⟩ :=
        derive_rule_list U' rules bMid hcurMid hrules
      have hcur1 : (livePebbles b1.live).card ≤ b1.hpeak := by rw [hpeb1, hp1]; exact hcurMid
      -- Step 3: erase all IDs not in `keepIds`.
      let dropIds : List Nat := (b1.live.map Prod.fst).filter (fun id => decide (id ∉ keepIds))
      have hdrop_lt : ∀ id ∈ dropIds, id < b1.nextId := by
        intro id hid
        simp only [dropIds, List.mem_filter, List.mem_map, decide_eq_true_eq] at hid
        obtain ⟨⟨p, hp, rfl⟩, _⟩ := hid
        exact b1.live_lt p hp
      obtain ⟨b2, hp2, _, hmem2⟩ := erase_id_list dropIds b1 hcur1 hdrop_lt
      have hkeep_iff : ∀ p, p ∈ b2.live ↔ p ∈ b1.live ∧ p.1 ∈ keepIds := by
        intro p
        rw [hmem2]
        constructor
        · rintro ⟨hp1, hnd⟩
          refine ⟨hp1, ?_⟩
          by_contra hnotK
          apply hnd
          simp only [dropIds, List.mem_filter, List.mem_map, decide_eq_true_eq]
          exact ⟨⟨p, hp1, rfl⟩, hnotK⟩
        · rintro ⟨hp1, hK⟩
          refine ⟨hp1, ?_⟩
          intro hd
          simp only [dropIds, List.mem_filter, decide_eq_true_eq] at hd
          exact hd.2 hK
      refine ⟨b2, hp2.trans (hp1.trans hpkMid), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hB | hW
        · obtain ⟨p, hp, hph⟩ := (mem_liveBlack_iff _ x).mp hB
          obtain ⟨hp1, hK⟩ := (hkeep_iff p).mp hp
          exact (hkeepU1 p hp1 hK).1 x hph
        · obtain ⟨p, hp, hpw⟩ := (mem_liveWhite_iff _ x).mp hW
          obtain ⟨hp1, hK⟩ := (hkeep_iff p).mp hp
          exact (hkeepU1 p hp1 hK).2 hpw
      · intro z hz
        apply hornRulesOfSet_exact U' H' (ref.horn_closed (t + 1) htle) (ref.local_sets (t + 1) htle)
        intro r hr
        exact hcov1 r hr z (fun p hp1 hK => hz p ((hkeep_iff p).mpr ⟨hp1, hK⟩))
  obtain ⟨bEnd, hpkEnd, hpebEnd, hmodEnd⟩ := hbuild ref.len le_rfl
  have hcurEnd : (livePebbles bEnd.live).card ≤ bEnd.hpeak := by
    have h1 := le_trans (Finset.card_le_card hpebEnd) (ref.support_card_le ref.len le_rfl)
    omega
  have hent : ∀ z ∈ liveModels bEnd.live, subcfgHolds (⟨none, ∅⟩ : PebSubcfg G) z := by
    intro z hz
    have hmem : z ∈ ref.sets ref.len := hmodEnd hz
    rw [ref.end_empty] at hmem
    cases hmem
  obtain ⟨bFin, finalId, h', W', hpFin, _, _, _, _, _, _, hlkFin, hW'sub, hhd'⟩ :=
    horn_forward_chain_subcfg bEnd ∅ none hcurEnd (fun _ h => by cases h) hent
  have hW'empty : W' = ∅ := Finset.subset_empty.mp hW'sub
  have hh'none : h' = none := by rcases hhd' with h | h <;> exact h
  subst hW'empty; subst hh'none
  refine ⟨{
    events := bFin.events
    finalId := finalId
    hvalid := bFin.hvalid
    hfinal := by rw [bFin.hrun]; exact hlkFin
  }, ?_⟩
  unfold SubcfgDeriv.peak
  exact le_trans bFin.hpeak_le (by omega)

/-- **Projection from `HornSupportRefutation G` to `BWPebTrace G`:**
every support-bounded Horn refutation of `G` with support bound `s` projects to a complete
Black–White pebbling trace of `G` with peak pebble count `≤ s + 3`. -/
theorem hornSupportRefutation_to_bwPebTrace {G : PebDAG} (ref : HornSupportRefutation G) :
    ∃ tr : BWPebTrace G, tr.peak ≤ ref.maxSpace + 3 := by
  obtain ⟨D, hD⟩ := hornSupportRefutation_to_subcfgDeriv ref
  obtain ⟨tr, htr⟩ := subcfgDeriv_to_bwPebTrace D
  exact ⟨tr, le_trans htr hD⟩

/-- **`bwPebCost G` Lower Bound from `HornSupportRefutation G`:**
for any `ref : HornSupportRefutation G`, `bwPebCost G ≤ ref.maxSpace + 3`. -/
theorem bwPebCost_le_hornSupportRefutation {G : PebDAG} (ref : HornSupportRefutation G) :
    bwPebCost G ≤ ref.maxSpace + 3 := by
  obtain ⟨D, hD⟩ := hornSupportRefutation_to_subcfgDeriv ref
  exact le_trans (bwPebCost_le_subcfgDeriv_peak D) hD

/-! ## Section 3: Universal `XORRefutation` & `pebXorCNF` Clause-Space-to-BW-Pebbling Engine -/

private theorem projSet_subset_of_local {n : Nat} {H S : Set (Fin n → Bool)}
    {U : Finset (Fin n)} (hHS : H ⊆ S)
    (hLoc : ∀ z z' : Fin n → Bool, (∀ v ∈ U, z' v = z v) → z ∈ S → z' ∈ S) :
    projSet H U ⊆ S := by
  intro z ⟨y, hyH, hagree⟩
  exact hLoc y z hagree (hHS hyH)

/-- **Horn-Closure Projection of `XORRefutation G` (`xorRefutation_to_hornSupportRefutation`):**
every `XORRefutation G` refines to a `HornSupportRefutation G` with the exact same `len`,
`maxSpace`, and `supports` by tracking the Horn-closed inner approximation `H_t ⊆ ref.sets t`
projected onto `ref.supports t` at each step. -/
theorem xorRefutation_to_hornSupportRefutation {G : PebDAG} (ref : XORRefutation G) :
    ∃ href : HornSupportRefutation G, href.len = ref.len ∧ href.maxSpace = ref.maxSpace := by
  classical
  let nextH : Nat → Set (Fin G.numVerts → Bool) → Set (Fin G.numVerts → Bool) := fun t cur =>
    if ref.sets t ⊆ ref.sets (t + 1) then
      projSet cur (ref.supports (t + 1))
    else if h : ∃ v : Fin G.numVerts,
        ref.sets t ∩ { z | pebVertAx G v z } ⊆ ref.sets (t + 1) ∧ ref.sets (t + 1) ⊆ ref.sets t then
      projSet (cur ∩ { z | pebVertAx G (Classical.choose h) z }) (ref.supports (t + 1))
    else
      projSet (cur ∩ { z | z G.sink = false }) (ref.supports (t + 1))
  let H : Nat → Set (Fin G.numVerts → Bool) := Nat.rec Set.univ (fun t cur => nextH t cur)
  have hH_zero : H 0 = Set.univ := rfl
  have hH_succ : ∀ t, H (t + 1) = nextH t (H t) := fun _ => rfl
  have hH_inv : ∀ t, t ≤ ref.len → IsHornClosed (H t) ∧ H t ⊆ ref.sets t := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨isHornClosed_univ _, by rw [hH_zero, ref.start_univ]⟩
    | succ t ih =>
      intro htle
      have htlt : t < ref.len := Nat.lt_of_succ_le htle
      obtain ⟨hHorn, hSub⟩ := ih (Nat.le_of_lt htlt)
      rw [hH_succ]
      dsimp only [nextH]
      split_ifs with hweak hvert
      · exact ⟨isHornClosed_projSet hHorn _,
          projSet_subset_of_local (hSub.trans hweak) (ref.local_sets (t + 1) htle)⟩
      · have hv := (Classical.choose_spec hvert).1
        refine ⟨isHornClosed_projSet (isHornClosed_inter hHorn (isHornClosed_pebVertAx G _)) _, ?_⟩
        refine projSet_subset_of_local ?_ (ref.local_sets (t + 1) htle)
        exact fun z hz => hv ⟨hSub hz.1, hz.2⟩
      · have hsink : ref.sets t ∩ { z | z G.sink = false } ⊆ ref.sets (t + 1) := by
          rcases ref.step_valid t htlt with h1 | h2 | h3
          · exact absurd h1 hweak
          · exact absurd h2 hvert
          · exact h3.1
        refine ⟨isHornClosed_projSet (isHornClosed_inter hHorn (isHornClosed_sinkFalse G)) _, ?_⟩
        refine projSet_subset_of_local ?_ (ref.local_sets (t + 1) htle)
        exact fun z hz => hsink ⟨hSub hz.1, hz.2⟩
  refine ⟨{
    len := ref.len
    maxSpace := ref.maxSpace
    sets := H
    supports := ref.supports
    start_univ := hH_zero
    end_empty := by
      have hsub := (hH_inv ref.len le_rfl).2
      rw [ref.end_empty] at hsub
      exact Set.subset_empty_iff.mp hsub
    horn_closed := fun t ht => (hH_inv t ht).1
    support_card_le := ref.support_card_le
    local_sets := fun t _ z z' hagree hz => by
      cases t with
      | zero => exact Set.mem_univ _
      | succ k =>
        rw [hH_succ] at hz ⊢
        dsimp only [nextH] at hz ⊢
        split_ifs at hz ⊢
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
    step_valid := fun t _ => by
      rw [hH_succ]
      dsimp only [nextH]
      split_ifs with hweak hvert
      · left; exact subset_projSet _ _
      · right; left; exact ⟨Classical.choose hvert, subset_projSet _ _⟩
      · right; right; exact subset_projSet _ _
  }, rfl, rfl⟩

/-- **Projection from `XORRefutation G` to `BWPebTrace G`:**
every `XORRefutation G` of support space `s` projects to a valid Black–White pebbling trace of `G`
with peak pebble count `≤ s + 3`. -/
theorem xorRefutation_to_bwPebTrace {G : PebDAG} (ref : XORRefutation G) :
    ∃ tr : BWPebTrace G, tr.peak ≤ ref.maxSpace + 3 := by
  obtain ⟨href, _, hmax⟩ := xorRefutation_to_hornSupportRefutation ref
  rw [← hmax]
  exact hornSupportRefutation_to_bwPebTrace href

/-- **Universal Ben-Sasson–Nordström Clause-Space-to-Black–White-Pebbling Theorem (`ResConfigProof`):**
for EVERY fan-in-`2` DAG `G : PebDAG` and EVERY blackboard resolution refutation
`π : ResConfigProof (pebXorCNF G)`, there exists a valid Black–White pebbling trace of `G` with
peak pebble count `≤ π.clauseSpace + 3`, and hence `bwPebCost G ≤ π.clauseSpace + 3`. -/
theorem pebXorCNF_clauseSpace_to_bwPebble {G : PebDAG} (π : ResConfigProof (pebXorCNF G)) :
    (∃ tr : BWPebTrace G, tr.peak ≤ π.clauseSpace + 3) ∧
    bwPebCost G ≤ π.clauseSpace + 3 := by
  obtain ⟨ref, _, hmax⟩ := resConfig_to_xorRefutation π
  obtain ⟨href, _, hmaxH⟩ := xorRefutation_to_hornSupportRefutation ref
  rw [hmax] at hmaxH
  rw [← hmaxH]
  exact ⟨hornSupportRefutation_to_bwPebTrace href, bwPebCost_le_hornSupportRefutation href⟩

/-- **Universal Clause-Space-to-Black–White-Pebbling Theorem (`ResSpaceProof`):**
for EVERY fan-in-`2` DAG `G : PebDAG` and EVERY blackboard `ResSpaceProof (pebXorCNF G)` `π`,
`bwPebCost G ≤ resClauseSpace π + 3`. -/
theorem pebXorCNF_resSpace_clauseSpace_to_bwPebble {G : PebDAG}
    (π : ResSpaceProof (pebXorCNF G)) :
    (∃ tr : BWPebTrace G, tr.peak ≤ resClauseSpace π + 3) ∧
    bwPebCost G ≤ resClauseSpace π + 3 := by
  have hpres := resSpace_to_resConfig_preserves π
  obtain ⟨⟨tr, htr⟩, hcost⟩ := pebXorCNF_clauseSpace_to_bwPebble (resSpace_to_resConfig π)
  exact ⟨⟨tr, le_trans htr (Nat.add_le_add_right hpres.2.1 3)⟩,
    le_trans hcost (Nat.add_le_add_right hpres.2.1 3)⟩

/-! ## Section 4: `pebOR2CNF` Semantic Projection (`SatOR2`) & Step Soundness -/

/-- Semantic `OR₂` projection of a clause list `M` over `2 * G.numVerts` variables: vertex
assignments `z : Fin G.numVerts → Bool` realizable by some `α` satisfying all clauses in `M`
with `or2Val α v = z v` for every vertex `v`. -/
def SatOR2 {G : PebDAG} (M : List (Clause (2 * G.numVerts))) :
    Set (Fin G.numVerts → Bool) :=
  { z | ∃ α : Assignment (2 * G.numVerts),
      (∀ v, or2Val α v = z v) ∧ ∀ c ∈ M, Clause.eval c α = true }

/-- The empty blackboard imposes no semantic constraint under `SatOR2`. -/
theorem satOR2_nil (G : PebDAG) : SatOR2 (G := G) [] = Set.univ := by
  ext z
  simp only [SatOR2, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨fun u => if u.val % 2 = 0 then z ⟨u.val / 2, by omega⟩ else false, fun v => ?_,
    fun _ h => by cases h⟩
  unfold or2Val
  have h1 : (2 * v.val) % 2 = 0 := by omega
  have h2 : (2 * v.val + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * v.val) / 2 = v.val := by omega
  simp [xorVarX, xorVarY, h1, h2, hdiv]

/-- Any blackboard containing the empty clause `[]` has empty `SatOR2` projection. -/
theorem satOR2_empty_of_mem_nil {G : PebDAG} {M : List (Clause (2 * G.numVerts))}
    (hmem : ([] : Clause (2 * G.numVerts)) ∈ M) : SatOR2 (G := G) M = ∅ := by
  ext z
  simp only [SatOR2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro α _ hall
  have hfalse := hall [] hmem
  simp [Clause.eval] at hfalse

/-- **Step Soundness for `SatOR2` on `pebOR2CNF G`:**
every valid `ResConfigStep` on `pebOR2CNF G` advances `SatOR2` by weakening (resolve/erase),
vertex-axiom intersection (`pebVertAx G v`), or sink-axiom intersection (`z G.sink = false`). -/
theorem resConfig_pebOR2_step_sound {G : PebDAG}
    {cfg : List (Clause (2 * G.numVerts))} {s : ResConfigStep (2 * G.numVerts)}
    (hval : s.isValid (pebOR2CNF G) cfg = true) :
    (SatOR2 (G := G) cfg ⊆ SatOR2 (G := G) (s.next cfg)) ∨
    (∃ v : Fin G.numVerts,
      SatOR2 (G := G) cfg ∩ { z | pebVertAx G v z } ⊆ SatOR2 (G := G) (s.next cfg)) ∨
    (SatOR2 (G := G) cfg ∩ { z | z G.sink = false } ⊆ SatOR2 (G := G) (s.next cfg)) := by
  cases s with
  | download c =>
    simp only [ResConfigStep.isValid, decide_eq_true_eq] at hval
    simp only [ResConfigStep.next]
    simp only [pebOR2CNF, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hval
    rcases hval with ⟨v, hv⟩ | hsink
    · right; left; refine ⟨v, ?_⟩
      rintro z ⟨⟨α, hαz, hαM⟩, hvz⟩
      refine ⟨α, hαz, fun cl hcl => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hcl
      rcases hcl with hcl | rfl
      · exact hαM cl hcl
      · dsimp only [pebOR2VertexClauses] at hv
        dsimp only [pebVertAx] at hvz
        cases hp : G.parents v with
        | none =>
          rw [hp] at hv hvz
          simp only [List.mem_singleton] at hv
          subst hv
          exact (pebOR2TrueClause_eval_iff α v).mpr (by rw [hαz v]; exact hvz)
        | some uw =>
          rw [hp] at hv hvz
          exact (pebOR2InternalClauses_eval_iff α uw.1 uw.2 v).mpr
            (fun h => by rw [hαz v]; exact hvz (by rw [← hαz uw.1, ← hαz uw.2]; exact h)) cl hv
    · right; right
      rintro z ⟨⟨α, hαz, hαM⟩, hsz⟩
      refine ⟨α, hαz, fun cl hcl => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hcl
      rcases hcl with hcl | rfl
      · exact hαM cl hcl
      · exact (pebOR2SinkClauses_eval_iff α).mpr (by rw [hαz G.sink]; exact hsz) cl hsink
  | resolve v iL iR =>
    left
    intro z ⟨α, hαz, hαM⟩
    refine ⟨α, hαz, fun cl hcl => ?_⟩
    simp only [ResConfigStep.next, List.mem_append, List.mem_singleton] at hcl
    rcases hcl with hcl | rfl
    · exact hαM cl hcl
    · dsimp only [ResConfigStep.isValid] at hval
      cases hiL : cfg[iL]? with
      | none => rw [hiL] at hval; cases hval
      | some cL =>
        cases hiR : cfg[iR]? with
        | none => rw [hiL, hiR] at hval; cases hval
        | some cR =>
          have hcL : cfg.getD iL [] = cL := by
            rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) hiL
          have hcR : cfg.getD iR [] = cR := by
            rw [List.getD_eq_getElem?_getD]; exact congrArg (·.getD []) hiR
          rw [hcL, hcR]
          exact exactResolvent_eval_true
            (hαM cL (List.mem_of_getElem? hiL))
            (hαM cR (List.mem_of_getElem? hiR))
  | erase keep =>
    left
    simp only [ResConfigStep.isValid, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hval
    intro z ⟨α, hαz, hαM⟩
    refine ⟨α, hαz, fun cl hcl => ?_⟩
    simp only [ResConfigStep.next, List.mem_map] at hcl
    obtain ⟨idx, hidx, rfl⟩ := hcl
    have hlt := hval.2 idx hidx
    have hget : cfg.getD idx [] = cfg[idx]'hlt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    rw [hget]
    exact hαM _ (List.getElem_mem hlt)

/-- A support-size witness for a blackboard refutation `π : ResConfigProof (pebOR2CNF G)`: a family
of vertex supports `supports t` (`|supports t| ≤ maxSupport`) on which `SatOR2` of the time-`t`
blackboard depends. -/
structure OR2SupportWitness {G : PebDAG} (π : ResConfigProof (pebOR2CNF G)) (maxSupport : Nat) where
  supports : Nat → Finset (Fin G.numVerts)
  support_card_le : ∀ t, t ≤ π.length → (supports t).card ≤ maxSupport
  local_sets : ∀ t, t ≤ π.length → ∀ z z' : Fin G.numVerts → Bool,
    (∀ v ∈ supports t, z' v = z v) →
    z ∈ SatOR2 (G := G) (resConfigRun [] (π.steps.take t)) →
    z' ∈ SatOR2 (G := G) (resConfigRun [] (π.steps.take t))

private theorem resConfigValid_take_step' {n : Nat} (cnf : CNF n) (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (t : Nat) (ht : t < ss.length)
    (hval : resConfigValid cnf cfg ss = true) :
    (ss[t]'ht).isValid cnf (resConfigRun cfg (ss.take t)) = true ∧
    resConfigRun cfg (ss.take (t + 1)) = (ss[t]'ht).next (resConfigRun cfg (ss.take t)) := by
  induction ss generalizing cfg t with
  | nil => cases ht
  | cons s ss ih =>
    simp only [resConfigValid, Bool.and_eq_true] at hval
    cases t with
    | zero => exact ⟨hval.1, rfl⟩
    | succ k =>
      simp only [List.length_cons] at ht
      exact ih (s.next cfg) k (Nat.lt_of_succ_lt_succ ht) hval.2

/-- **Support-Bounded `pebOR2CNF` Projection to Black–White Pebbling:**
any blackboard refutation `π : ResConfigProof (pebOR2CNF G)` equipped with an
`OR2SupportWitness π s` compiles through `HornSupportRefutation G` to a complete Black–White
pebbling trace of peak `≤ s + 3`, giving `bwPebCost G ≤ s + 3`. -/
theorem pebOR2CNF_clauseSpace_to_bwPebble_of_support {G : PebDAG}
    {π : ResConfigProof (pebOR2CNF G)} {s : Nat} (W : OR2SupportWitness π s) :
    (∃ tr : BWPebTrace G, tr.peak ≤ s + 3) ∧ bwPebCost G ≤ s + 3 := by
  classical
  let cfgAt : Nat → List (Clause (2 * G.numVerts)) := fun t => resConfigRun [] (π.steps.take t)
  let sets : Nat → Set (Fin G.numVerts → Bool) := fun t => SatOR2 (G := G) (cfgAt t)
  let nextH : Nat → Set (Fin G.numVerts → Bool) → Set (Fin G.numVerts → Bool) := fun t cur =>
    if sets t ⊆ sets (t + 1) then
      projSet cur (W.supports (t + 1))
    else if h : ∃ v : Fin G.numVerts, sets t ∩ { z | pebVertAx G v z } ⊆ sets (t + 1) then
      projSet (cur ∩ { z | pebVertAx G (Classical.choose h) z }) (W.supports (t + 1))
    else
      projSet (cur ∩ { z | z G.sink = false }) (W.supports (t + 1))
  let H : Nat → Set (Fin G.numVerts → Bool) := Nat.rec Set.univ (fun t cur => nextH t cur)
  have hH_zero : H 0 = Set.univ := rfl
  have hH_succ : ∀ t, H (t + 1) = nextH t (H t) := fun _ => rfl
  have hstep : ∀ t, t < π.length →
      (sets t ⊆ sets (t + 1)) ∨
      (∃ v : Fin G.numVerts, sets t ∩ { z | pebVertAx G v z } ⊆ sets (t + 1)) ∨
      (sets t ∩ { z | z G.sink = false } ⊆ sets (t + 1)) := by
    intro t ht
    obtain ⟨hval, hnext⟩ := resConfigValid_take_step' (pebOR2CNF G) [] π.steps t ht π.valid
    have hstep' := resConfig_pebOR2_step_sound (G := G) hval
    have hcfg : cfgAt (t + 1) = (π.steps[t]'ht).next (cfgAt t) := hnext
    simpa only [sets, hcfg] using hstep'
  have hH_inv : ∀ t, t ≤ π.length → IsHornClosed (H t) ∧ H t ⊆ sets t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨isHornClosed_univ _, ?_⟩
      rw [hH_zero]
      simp only [sets, cfgAt, List.take_zero, resConfigRun]
      rw [satOR2_nil]
    | succ t ih =>
      intro htle
      have htlt : t < π.length := Nat.lt_of_succ_le htle
      obtain ⟨hHorn, hSub⟩ := ih (Nat.le_of_lt htlt)
      rw [hH_succ]
      dsimp only [nextH]
      split_ifs with hweak hvert
      · exact ⟨isHornClosed_projSet hHorn _,
          projSet_subset_of_local (hSub.trans hweak) (W.local_sets (t + 1) htle)⟩
      · have hv := Classical.choose_spec hvert
        refine ⟨isHornClosed_projSet (isHornClosed_inter hHorn (isHornClosed_pebVertAx G _)) _, ?_⟩
        exact projSet_subset_of_local (fun z hz => hv ⟨hSub hz.1, hz.2⟩) (W.local_sets (t + 1) htle)
      · have hsink : sets t ∩ { z | z G.sink = false } ⊆ sets (t + 1) := by
          rcases hstep t htlt with h1 | h2 | h3
          · exact absurd h1 hweak
          · exact absurd h2 hvert
          · exact h3
        refine ⟨isHornClosed_projSet (isHornClosed_inter hHorn (isHornClosed_sinkFalse G)) _, ?_⟩
        exact projSet_subset_of_local (fun z hz => hsink ⟨hSub hz.1, hz.2⟩)
          (W.local_sets (t + 1) htle)
  let href : HornSupportRefutation G := {
    len := π.length
    maxSpace := s
    sets := H
    supports := W.supports
    start_univ := hH_zero
    end_empty := by
      have hsub := (hH_inv π.length le_rfl).2
      have hemp : sets π.length = ∅ := by
        simp only [sets, cfgAt, ResConfigProof.length, List.take_length]
        exact satOR2_empty_of_mem_nil π.derives_nil
      rw [hemp] at hsub
      exact Set.subset_empty_iff.mp hsub
    horn_closed := fun t ht => (hH_inv t ht).1
    support_card_le := W.support_card_le
    local_sets := fun t _ z z' hagree hz => by
      cases t with
      | zero => exact Set.mem_univ _
      | succ k =>
        rw [hH_succ] at hz ⊢
        dsimp only [nextH] at hz ⊢
        split_ifs at hz ⊢
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
        · obtain ⟨y, hy, ha⟩ := hz
          exact ⟨y, hy, fun v hv => (hagree v hv).trans (ha v hv)⟩
    step_valid := fun t _ => by
      rw [hH_succ]
      dsimp only [nextH]
      split_ifs with hweak hvert
      · left; exact subset_projSet _ _
      · right; left; exact ⟨Classical.choose hvert, subset_projSet _ _⟩
      · right; right; exact subset_projSet _ _
  }
  exact ⟨hornSupportRefutation_to_bwPebTrace href, bwPebCost_le_hornSupportRefutation href⟩

end PNP.NordstromClauseSpaceProjectionEngine


