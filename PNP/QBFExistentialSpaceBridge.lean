/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache-2.0 OR MIT license as described in the file LICENSE.
-/

import PNP.QBFBlackboardSpaceCore
import PNP.QBFTreeStrahlerSpaceCore
import PNP.QBFProofComplexityCore
import PNP.LongDistanceQResCore
import PNP.QBFSemanticHardFamilies
import PNP.QBFStrategyLowerBounds
import PNP.QBFStrategyAndSeparations
import PNP.QBFKBKFLqLowerBound
import PNP.QBFKBKFAndIRCalcBounds
import PNP.ResolutionBlackboardSpaceCore
import PNP.PebblingSubstitutionTimeSpace
import PNP.BonacinaTotalSpaceLowerBounds
import PNP.TotalSymbolSpaceLowerBoundsAndAtlas
import PNP.ABSRWBoundaryExpansion

/-!
# Existential QBF Proof-Space Bridge & Propositional Space Liftings

This module builds the generic subsumption and tautology-collapsing simulation between
propositional blackboard resolution proofs (`ResConfigProof`) and embeds propositional CNFs
via `embedExistentialCNF` across all five QBF blackboard calculi (`Q-Res`, `QU-Res`, `∀Exp+Res`,
`LD-Q-Res`, and `Tree-Q-Res`), then lifts propositional space lower bounds to purely existential
QBFs (`pebXorCNF`, `phpCNF`, and `expanderTseitin3CNF`).

## Main Results
- `propSubstSim`, `propSubstSim_varSpace`: generic subsumption and tautology-collapsing
  simulation under negation-preserving literal maps.
- `resConfig_to_qResSpace_existential`, `qResSpace_to_resConfig_existential`,
  `quResSpace_to_resConfig_existential`, `forallExpSpace_to_resConfig_existential`,
  `ldQResSpace_to_resConfig_existential`, and `ldQRes_to_resConfig_proj`: exact blackboard space
  equivalences and downward projections.
- `qbf_pebXor_tree_clauseSpace_lb`, `qbf_php_totalSpace_lb`, `qbf_tseitin_space_lb`: tree-like
  Horton–Strahler, quadratic `phpCNF` total-space, and linear/quadratic expander Tseitin space
  lower bounds on `embedExistentialCNF`.
-/

namespace PNP.QBFExistentialSpaceBridge

open PNP
open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.QBFBlackboardSpaceCore
open PNP.QBFTreeStrahlerSpaceCore
open PNP.QBFSemanticHardFamilies
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.QBFKBKFLqLowerBound
open PNP.QBFKBKFAndIRCalcBounds
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.BonacinaTotalSpaceLowerBounds
open PNP.TotalSymbolSpaceLowerBoundsAndAtlas
open PNP.ABSRWGenerator
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-! ## Section 1: Generic Subsumption Simulation (`SlotRep`) & Existential Embeddings -/

private theorem sum_image_card_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (w : β → Nat) (s : Finset α) :
    ∑ b ∈ s.image f, w b ≤ ∑ a ∈ s, w (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      by_cases hmem : f a ∈ s.image f
      · rw [Finset.insert_eq_of_mem hmem]
        exact Nat.le_trans ih (Nat.le_add_left _ _)
      · rw [Finset.sum_insert hmem]
        exact Nat.add_le_add_left ih _

private theorem sum_le_sum_of_subset_nat {α : Type} [DecidableEq α]
    (w : α → Nat) {s t : Finset α} (hst : s ⊆ t) :
    ∑ a ∈ s, w a ≤ ∑ a ∈ t, w a := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert a s ha ih =>
      have hat : a ∈ t := hst (Finset.mem_insert_self a s)
      have hsub : s ⊆ t.erase a := fun x hx =>
        Finset.mem_erase.mpr ⟨fun hxa => ha (hxa ▸ hx), hst (Finset.mem_insert_of_mem hx)⟩
      rw [Finset.sum_insert ha, ← Finset.add_sum_erase t w hat]
      exact Nat.add_le_add_left (ih hsub) _

private theorem sum_card_fin_le_finset {α : Type} [DecidableEq α]
    {k : Nat} (g : Fin k → Finset α) (S : Finset (Finset α))
    (hmem : ∀ i : Fin k, g i ∈ S)
    (hinj : ∀ i j : Fin k, g i = g j → i = j) :
    ∑ i : Fin k, (g i).card ≤ ∑ s ∈ S, s.card := by
  have heq : ∑ i : Fin k, (g i).card =
      ∑ s ∈ (Finset.univ : Finset (Fin k)).image g, s.card := by
    rw [Finset.sum_image (fun i _ j _ hij => hinj i j hij)]
  rw [heq]
  exact sum_le_sum_of_subset_nat Finset.card fun s hs => by
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact hmem i

private def litNeg {m : Nat} (l : Lit m) : Lit m :=
  { var := l.var, sign := !l.sign }

private def isPropNonTaut {m : Nat} (c : Clause m) : Bool :=
  !c.any (fun l => decide (litNeg l ∈ c))

private theorem isPropNonTaut_eq_true_iff {m : Nat} {c : Clause m} :
    isPropNonTaut c = true ↔ ∀ l ∈ c, litNeg l ∉ c := by
  simp [isPropNonTaut]

private theorem isPropNonTaut_eq_false_iff {m : Nat} {c : Clause m} :
    isPropNonTaut c = false ↔ ∃ l ∈ c, litNeg l ∈ c := by
  simp [isPropNonTaut]

private theorem isPropNonTaut_false_of_pair {m : Nat} {c : Clause m} {w : Fin m}
    (ht : { var := w, sign := true } ∈ c) (hf : { var := w, sign := false } ∈ c) :
    isPropNonTaut c = false :=
  isPropNonTaut_eq_false_iff.mpr ⟨{ var := w, sign := true }, ht, by simpa [litNeg] using hf⟩

private theorem lit_neg_neg {m : Nat} (l : Lit m) : litNeg (litNeg l) = l := by
  cases l; simp [litNeg]

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

private theorem mem_list_dedup_iff {α : Type} [DecidableEq α] {xs : List α} {x : α} :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons y ys ih =>
      dsimp only [dedupList]
      split_ifs with h
      · exact ⟨fun hx => List.mem_cons_of_mem _ (ih.mp hx), fun hx => by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ih.mpr h
          · exact ih.mpr hmem⟩
      · simp only [List.mem_cons, ih]

private theorem nodup_dedupList {α : Type} [DecidableEq α] (xs : List α) :
    (dedupList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
      dsimp only [dedupList]
      split_ifs with h
      · exact ih
      · exact List.nodup_cons.mpr ⟨fun hy => h (mem_list_dedup_iff.mp hy), ih⟩

private def findTautPair? {m : Nat} (c : Clause m) : Option (Fin m) :=
  (c.find? (fun l => decide (litNeg l ∈ c))).map Lit.var

private theorem findTautPair?_eq_some {m : Nat} {c : Clause m} {w : Fin m}
    (h : findTautPair? c = some w) :
    { var := w, sign := true } ∈ c ∧ { var := w, sign := false } ∈ c := by
  dsimp only [findTautPair?] at h
  rcases hq : c.find? (fun l => decide (litNeg l ∈ c)) with _ | l
  · rw [hq] at h; cases h
  · rw [hq] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hl : l ∈ c := List.mem_of_find?_eq_some hq
    have hln : litNeg l ∈ c := of_decide_eq_true (List.find?_some (p := fun x => decide (litNeg x ∈ c)) hq)
    rcases l with ⟨lv, ls⟩
    dsimp only at h
    subst h
    cases ls
    · exact ⟨by simpa [litNeg] using hln, hl⟩
    · exact ⟨hl, by simpa [litNeg] using hln⟩

private theorem findTautPair?_eq_none {m : Nat} {c : Clause m}
    (h : findTautPair? c = none) : isPropNonTaut c = true := by
  dsimp only [findTautPair?] at h
  cases hq : c.find? (fun l => decide (litNeg l ∈ c)) with
  | some l => rw [hq] at h; cases h
  | none =>
      exact isPropNonTaut_eq_true_iff.mpr fun l hl => by
        have hbad := (List.find?_eq_none.mp hq) l hl
        simpa using hbad

private theorem mem_clauseSet {n : Nat} {c : Clause n} {l : Lit n} :
    l ∈ clauseSet c ↔ l ∈ c := List.mem_toFinset

private theorem idxOf_getElem_of_nodup :
    ∀ (l : List Nat), l.Nodup → ∀ (i : Nat) (hi : i < l.length), l.idxOf (l[i]'hi) = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: xs, hnd, 0, _ => by simp [List.idxOf_cons_self]
  | a :: xs, hnd, i + 1, hi => by
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hnd' := List.nodup_cons.mp hnd
      have hne : (a == xs[i]'hi') = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; apply hnd'.1; rw [heq]; exact List.getElem_mem hi'
      simp only [List.getElem_cons_succ, List.idxOf_cons, hne, Bool.false_eq_true, ↓reduceIte]
      rw [idxOf_getElem_of_nodup xs hnd'.2 i hi']

/-- Slot invariant tracking either a tautological witness literal in a projected clause or a
target blackboard slot subsuming the projected clause. -/
inductive SlotRep (M : Nat) : Type where
  | taut (w : Fin M)
  | slot (idx : Nat)
  deriving DecidableEq

private def findSameClauseSetIdx {N : Nat} (cfg : List (Clause N)) (c : Clause N) : Option Nat :=
  (List.finRange cfg.length).findSome? fun i =>
    if clauseSet cfg[i.val] = clauseSet c then some i.val else none

private theorem findSameClauseSetIdx_some {N : Nat} {cfg : List (Clause N)} {c : Clause N}
    {j : Nat} (h : findSameClauseSetIdx cfg c = some j) :
    ∃ hj : j < cfg.length, clauseSet (cfg[j]'hj) = clauseSet c := by
  dsimp only [findSameClauseSetIdx] at h
  rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, i, _, _, hif, _⟩
  split_ifs at hif with heq
  · cases hif; exact ⟨i.isLt, heq⟩

private theorem findSameClauseSetIdx_none {N : Nat} {cfg : List (Clause N)} {c : Clause N}
    (h : findSameClauseSetIdx cfg c = none) :
    ∀ i (hi : i < cfg.length), clauseSet (cfg[i]'hi) ≠ clauseSet c := by
  intro i hi heq
  dsimp only [findSameClauseSetIdx] at h
  rw [List.findSome?_eq_none_iff] at h
  have hmem := h ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
  simp only [heq, ↓reduceIte] at hmem
  cases hmem

private structure PropSimState (N M : Nat) where
  cfg₁ : List (Clause N)
  cfg₂ : List (Clause M)
  reps : List (SlotRep M)
  steps₂ : List (ResConfigStep M)

private def findSlotOfClauseSet {M : Nat} (cfg₂ : List (Clause M)) (c : Clause M) : Option Nat :=
  (List.finRange cfg₂.length).findSome? fun i =>
    if clauseSet cfg₂[i.val] = clauseSet c then some i.val else none

private theorem findSlotOfClauseSet_some {M : Nat} {cfg₂ : List (Clause M)} {c : Clause M}
    {k : Nat} (h : findSlotOfClauseSet cfg₂ c = some k) :
    ∃ hk : k < cfg₂.length, clauseSet (cfg₂[k]'hk) = clauseSet c := by
  dsimp only [findSlotOfClauseSet] at h
  rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, i, _, _, hif, _⟩
  split_ifs at hif with heq
  · cases hif; exact ⟨i.isLt, heq⟩

private def appendClauseOrReuse {N M : Nat} (st : PropSimState N M) (c₁ : Clause N)
    (step : ResConfigStep M) (c₂ : Clause M) : PropSimState N M :=
  match findSlotOfClauseSet st.cfg₂ c₂ with
  | some k =>
      { cfg₁ := st.cfg₁ ++ [c₁]
        cfg₂ := st.cfg₂
        reps := st.reps ++ [.slot k]
        steps₂ := st.steps₂ }
  | none =>
      { cfg₁ := st.cfg₁ ++ [c₁]
        cfg₂ := st.cfg₂ ++ [c₂]
        reps := st.reps ++ [.slot st.cfg₂.length]
        steps₂ := st.steps₂ ++ [step] }

private def propSimStep {N M : Nat} (cnf₂ : CNF M) (φ : Lit N → Lit M)
    (st : PropSimState N M) (s : ResConfigStep N) : PropSimState N M :=
  match s with
  | .download A =>
      match findSameClauseSetIdx st.cfg₁ A with
      | some j =>
          { st with
            cfg₁ := st.cfg₁ ++ [A]
            reps := st.reps ++ [st.reps.getD j (.slot 0)] }
      | none =>
          match findTautPair? (A.map φ) with
          | some w =>
              { st with
                cfg₁ := st.cfg₁ ++ [A]
                reps := st.reps ++ [.taut w] }
          | none =>
              match cnf₂.find? (fun B => B.all (fun l => decide (l ∈ A.map φ))) with
              | some B => appendClauseOrReuse st A (.download B) B
              | none => st
  | .resolve v iL iR =>
      let cL := st.cfg₁.getD iL []
      let cR := st.cfg₁.getD iR []
      let cOut := exactResolvent cL cR v
      match findSameClauseSetIdx st.cfg₁ cOut with
      | some j =>
          { st with
            cfg₁ := st.cfg₁ ++ [cOut]
            reps := st.reps ++ [st.reps.getD j (.slot 0)] }
      | none =>
          match st.reps[iL]?, st.reps[iR]? with
          | some (.taut w), _ =>
              if w = (φ { var := v, sign := true }).var then
                { st with
                  cfg₁ := st.cfg₁ ++ [cOut]
                  reps := st.reps ++ [st.reps.getD iR (.slot 0)] }
              else
                { st with
                  cfg₁ := st.cfg₁ ++ [cOut]
                  reps := st.reps ++ [.taut w] }
          | _, some (.taut w) =>
              if w = (φ { var := v, sign := false }).var then
                { st with
                  cfg₁ := st.cfg₁ ++ [cOut]
                  reps := st.reps ++ [st.reps.getD iL (.slot 0)] }
              else
                { st with
                  cfg₁ := st.cfg₁ ++ [cOut]
                  reps := st.reps ++ [.taut w] }
          | some (.slot kL), some (.slot kR) =>
              let pPos := φ { var := v, sign := true }
              let pNeg := φ { var := v, sign := false }
              let rL := st.cfg₂.getD kL []
              let rR := st.cfg₂.getD kR []
              if !(decide (pPos ∈ rL)) then
                { st with
                  cfg₁ := st.cfg₁ ++ [cOut]
                  reps := st.reps ++ [.slot kL] }
              else if !(decide (pNeg ∈ rR)) then
                { st with
                  cfg₁ := st.cfg₁ ++ [cOut]
                  reps := st.reps ++ [.slot kR] }
              else
                let v' := pPos.var
                let out₂ :=
                  if pPos.sign then exactResolvent rL rR v'
                  else exactResolvent rR rL v'
                let step₂ :=
                  if pPos.sign then ResConfigStep.resolve v' kL kR
                  else ResConfigStep.resolve v' kR kL
                match findTautPair? out₂ with
                | some w =>
                    { st with
                      cfg₁ := st.cfg₁ ++ [cOut]
                      reps := st.reps ++ [.taut w] }
                | none => appendClauseOrReuse st cOut step₂ out₂
          | _, _ => st
  | .erase keep =>
      let cfg₁' := keep.map (fun i => st.cfg₁.getD i [])
      let repsRaw := keep.map (fun i => st.reps.getD i (.slot 0))
      let used := dedupList (repsRaw.filterMap fun
        | .slot k => some k
        | .taut _ => none)
      let remapRep : SlotRep M → SlotRep M
        | .taut w => .taut w
        | .slot k => .slot (used.idxOf k)
      let cfg₂' := used.map (fun k => st.cfg₂.getD k [])
      { cfg₁ := cfg₁'
        cfg₂ := cfg₂'
        reps := repsRaw.map remapRep
        steps₂ := st.steps₂ ++ [.erase used] }

private def propSimPlan {N M : Nat} (cnf₂ : CNF M) (φ : Lit N → Lit M)
    (ss : List (ResConfigStep N)) : PropSimState N M :=
  ss.foldl (propSimStep cnf₂ φ) ⟨[], [], [], []⟩

private structure PropSimInv {N M : Nat} (cnf₂ : CNF M) (φ : Lit N → Lit M)
    (st : PropSimState N M) : Prop where
  val₂ : resConfigValid cnf₂ [] st.steps₂ = true
  run₂ : st.cfg₂ = resConfigRun [] st.steps₂
  hlen : st.reps.length = st.cfg₁.length
  hslots : ∀ i (hi : i < st.cfg₁.length),
    match st.reps[i]'(hlen ▸ hi) with
    | .taut w => { var := w, sign := true } ∈ (st.cfg₁[i]'hi).map φ ∧
        { var := w, sign := false } ∈ (st.cfg₁[i]'hi).map φ
    | .slot k => ∃ hk : k < st.cfg₂.length, ∀ l ∈ st.cfg₂[k]'hk, l ∈ (st.cfg₁[i]'hi).map φ
  hunif : ∀ i j (hi : i < st.cfg₁.length) (hj : j < st.cfg₁.length),
    clauseSet (st.cfg₁[i]'hi) = clauseSet (st.cfg₁[j]'hj) →
    st.reps[i]'(hlen ▸ hi) = st.reps[j]'(hlen ▸ hj)
  hsurj : ∀ k, k < st.cfg₂.length →
    ∃ i, ∃ hi : i < st.cfg₁.length, st.reps[i]'(hlen ▸ hi) = .slot k

private theorem propSimInv_metrics {N M : Nat} {cnf₂ : CNF M} {φ : Lit N → Lit M}
    {st : PropSimState N M} (h : PropSimInv cnf₂ φ st) :
    cfgResClauseSpace st.cfg₂ ≤ cfgResClauseSpace st.cfg₁ ∧
    cfgResTotalSpace st.cfg₂ ≤ cfgResTotalSpace st.cfg₁ := by
  let wIdx : Fin st.cfg₂.length → Nat := fun k => st.reps.idxOf (.slot k.val)
  have hwIdx_lt : ∀ k : Fin st.cfg₂.length, wIdx k < st.cfg₁.length := by
    intro k
    rcases h.hsurj k.val k.isLt with ⟨i, hi, his⟩
    have hmem : SlotRep.slot k.val ∈ st.reps := his ▸ List.getElem_mem (h.hlen ▸ hi)
    exact h.hlen ▸ List.idxOf_lt_length_of_mem hmem
  have hwIdx_rep : ∀ k : Fin st.cfg₂.length,
      st.reps[wIdx k]'(h.hlen ▸ hwIdx_lt k) = .slot k.val := by
    intro k
    rcases h.hsurj k.val k.isLt with ⟨i, hi, his⟩
    have hmem : SlotRep.slot k.val ∈ st.reps := his ▸ List.getElem_mem (h.hlen ▸ hi)
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
  let g : Fin st.cfg₂.length → Finset (Lit N) := fun k => clauseSet (st.cfg₁[wIdx k]'(hwIdx_lt k))
  have hg_mem : ∀ k : Fin st.cfg₂.length, g k ∈ (st.cfg₁.map clauseSet).toFinset := by
    intro k
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem (hwIdx_lt k), rfl⟩)
  have hg_inj : ∀ k₁ k₂ : Fin st.cfg₂.length, g k₁ = g k₂ → k₁ = k₂ := by
    intro k₁ k₂ heq
    have hrep := h.hunif (wIdx k₁) (wIdx k₂) (hwIdx_lt k₁) (hwIdx_lt k₂) heq
    rw [hwIdx_rep k₁, hwIdx_rep k₂] at hrep
    exact Fin.ext (SlotRep.slot.inj hrep)
  have hcs₁ : cfgResClauseSpace st.cfg₂ ≤ st.cfg₂.length := cfgResClauseSpace_le_length st.cfg₂
  have hcs₂ : st.cfg₂.length ≤ cfgResClauseSpace st.cfg₁ := by
    have hinj_card : ((Finset.univ : Finset (Fin st.cfg₂.length)).image g).card =
        st.cfg₂.length := by
      rw [Finset.card_image_of_injective _ (fun a b hab => hg_inj a b hab), Finset.card_fin]
    rw [← hinj_card]
    exact Finset.card_le_card fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩; exact hg_mem k
  have htot : cfgResTotalSpace st.cfg₂ ≤ cfgResTotalSpace st.cfg₁ := by
    dsimp only [cfgResTotalSpace]
    have hcov : (st.cfg₂.map clauseSet).toFinset =
        (Finset.univ : Finset (Fin st.cfg₂.length)).image
          (fun k => clauseSet (st.cfg₂[k.val]'k.isLt)) := by
      ext s
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩
        rcases List.getElem_of_mem hc with ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨st.cfg₂[k.val], List.getElem_mem k.isLt, rfl⟩
    rw [hcov]
    refine Nat.le_trans (sum_image_card_le _ Finset.card _) ?_
    have hcard_le : ∀ k : Fin st.cfg₂.length,
        (clauseSet (st.cfg₂[k.val]'k.isLt)).card ≤ (g k).card := by
      intro k
      have hslot := h.hslots (wIdx k) (hwIdx_lt k)
      have hrep := hwIdx_rep k
      simp only [hrep] at hslot
      rcases hslot with ⟨_, hsub⟩
      have hsub_img : clauseSet (st.cfg₂[k.val]'k.isLt) ⊆ (g k).image φ := by
        intro l hl
        rw [mem_clauseSet] at hl
        rcases List.mem_map.mp (hsub l hl) with ⟨l₀, hl₀, rfl⟩
        exact Finset.mem_image.mpr ⟨l₀, (mem_clauseSet).mpr hl₀, rfl⟩
      exact Nat.le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
    exact Nat.le_trans (Finset.sum_le_sum (fun k _ => hcard_le k))
      (sum_card_fin_le_finset g _ hg_mem hg_inj)
  exact ⟨Nat.le_trans hcs₁ hcs₂, htot⟩

private theorem propSimInv_varSpace {N M : Nat} {cnf₂ : CNF M} {φ : Lit N → Lit M}
    {st : PropSimState N M} (h : PropSimInv cnf₂ φ st)
    (vmap : Fin N → Fin M) (hvmap : ∀ l : Lit N, (φ l).var = vmap l.var) :
    cfgResVarSpace st.cfg₂ ≤ cfgResVarSpace st.cfg₁ := by
  dsimp only [cfgResVarSpace]
  have hsub : cfgVarSet st.cfg₂ ⊆ (cfgVarSet st.cfg₁).image vmap := by
    intro v hv
    rw [mem_cfgVarSet_iff] at hv
    rcases hv with ⟨c, hc, l, hl, rfl⟩
    rcases List.getElem_of_mem hc with ⟨k, hk, rfl⟩
    rcases h.hsurj k hk with ⟨i, hi, his⟩
    have hsl := h.hslots i hi
    simp only [his] at hsl
    rcases hsl with ⟨_, hmap⟩
    rcases List.mem_map.mp (hmap l hl) with ⟨l₀, hl₀, hl₀eq⟩
    refine Finset.mem_image.mpr ⟨l₀.var, ?_, ?_⟩
    · exact mem_cfgVarSet_iff.mpr ⟨st.cfg₁[i]'hi, List.getElem_mem hi, l₀, hl₀, rfl⟩
    · rw [← hl₀eq, hvmap]
  exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le

private theorem propSimInv_reuse {N M : Nat} {cnf₂ : CNF M} {φ : Lit N → Lit M}
    {st : PropSimState N M} (h : PropSimInv cnf₂ φ st) {cNew : Clause N}
    {j : Nat} (hj : j < st.cfg₁.length) (hcs : clauseSet (st.cfg₁[j]'hj) = clauseSet cNew) :
    PropSimInv cnf₂ φ
      { st with cfg₁ := st.cfg₁ ++ [cNew], reps := st.reps ++ [st.reps.getD j (.slot 0)] } := by
  let cfg₁' := st.cfg₁ ++ [cNew]
  let reps' := st.reps ++ [st.reps.getD j (.slot 0)]
  change PropSimInv cnf₂ φ ⟨cfg₁', st.cfg₂, reps', st.steps₂⟩
  have hlen' : reps'.length = cfg₁'.length := by simp [cfg₁', reps', h.hlen]
  refine ⟨h.val₂, h.run₂, hlen', ?_, ?_, ?_⟩
  · intro i hi
    by_cases hilt : i < st.cfg₁.length
    · have hget₁ : cfg₁'[i]'hi = st.cfg₁[i]'hilt := List.getElem_append_left hilt
      have hget₂ : reps'[i]'(hlen' ▸ hi) =
          st.reps[i]'(h.hlen ▸ hilt) := List.getElem_append_left (h.hlen ▸ hilt)
      simp only [hget₁, hget₂]
      exact h.hslots i hilt
    · have hi_eq : i = st.cfg₁.length := by
        simp [cfg₁'] at hi; omega
      subst hi_eq
      have hget₁ : cfg₁'[st.cfg₁.length]'hi = cNew := by simp [cfg₁']
      have hget₂ : reps'[st.cfg₁.length]'(hlen' ▸ hi) = st.reps[j]'(h.hlen ▸ hj) := by
        simp [reps', h.hlen]; rw [List.getElem?_eq_getElem (h.hlen ▸ hj)]; rfl
      simp only [hget₁, hget₂]
      have hsub_map : ∀ l, l ∈ (st.cfg₁[j]'hj).map φ → l ∈ cNew.map φ := by
        intro l hl
        rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
        exact List.mem_map_of_mem ((mem_clauseSet).mp (hcs ▸ (mem_clauseSet).mpr hl₀))
      have hsl := h.hslots j hj
      cases hrep : st.reps[j]'(h.hlen ▸ hj) with
      | taut w => rw [hrep] at hsl; exact ⟨hsub_map _ hsl.1, hsub_map _ hsl.2⟩
      | slot k => rw [hrep] at hsl; exact ⟨hsl.1, fun l hl => hsub_map l (hsl.2 l hl)⟩
  · intro i₁ i₂ hi₁ hi₂ heq
    have hget : ∀ idx (hidx : idx < cfg₁'.length),
        reps'[idx]'(hlen' ▸ hidx) =
        if hlt : idx < st.cfg₁.length then st.reps[idx]'(h.hlen ▸ hlt)
        else st.reps[j]'(h.hlen ▸ hj) := by
      intro idx hidx
      split_ifs with hlt
      · exact List.getElem_append_left (h.hlen ▸ hlt)
      · have hieq : idx = st.cfg₁.length := by
          simp [cfg₁'] at hidx; omega
        subst hieq
        simp [reps', h.hlen]; rw [List.getElem?_eq_getElem (h.hlen ▸ hj)]; rfl
    rw [hget i₁ hi₁, hget i₂ hi₂]
    by_cases h1 : i₁ < st.cfg₁.length <;> by_cases h2 : i₂ < st.cfg₁.length
    · simp only [h1, h2, ↓reduceDIte]
      have hc1 : cfg₁'[i₁]'hi₁ = st.cfg₁[i₁]'h1 := List.getElem_append_left h1
      have hc2 : cfg₁'[i₂]'hi₂ = st.cfg₁[i₂]'h2 := List.getElem_append_left h2
      rw [hc1, hc2] at heq
      exact h.hunif i₁ i₂ h1 h2 heq
    · have hieq : i₂ = st.cfg₁.length := by simp [cfg₁'] at hi₂; omega
      simp only [h1, h2, ↓reduceDIte]
      have hc1 : cfg₁'[i₁]'hi₁ = st.cfg₁[i₁]'h1 := List.getElem_append_left h1
      have hc2 : cfg₁'[i₂]'hi₂ = cNew := by subst hieq; simp [cfg₁']
      rw [hc1, hc2] at heq
      exact h.hunif i₁ j h1 hj (heq.trans hcs.symm)
    · have hieq : i₁ = st.cfg₁.length := by simp [cfg₁'] at hi₁; omega
      simp only [h1, h2, ↓reduceDIte]
      have hc1 : cfg₁'[i₁]'hi₁ = cNew := by subst hieq; simp [cfg₁']
      have hc2 : cfg₁'[i₂]'hi₂ = st.cfg₁[i₂]'h2 := List.getElem_append_left h2
      rw [hc1, hc2] at heq
      exact h.hunif j i₂ hj h2 (hcs.trans heq)
    · simp [h1, h2]
  · intro k hk
    rcases h.hsurj k hk with ⟨i, hi, his⟩
    exact ⟨i, Nat.lt_trans hi (by simp [cfg₁']), by
      have : reps'[i]'(hlen' ▸ Nat.lt_trans hi (by simp [cfg₁'])) =
          st.reps[i]'(h.hlen ▸ hi) := List.getElem_append_left (h.hlen ▸ hi)
      rwa [this]⟩

private theorem propSimInv_freshRep {N M : Nat} {cnf₂ : CNF M} {φ : Lit N → Lit M}
    {st : PropSimState N M} (h : PropSimInv cnf₂ φ st) {cNew : Clause N}
    (hfresh : ∀ i (hi : i < st.cfg₁.length), clauseSet (st.cfg₁[i]'hi) ≠ clauseSet cNew)
    {repNew : SlotRep M}
    (hrepOk : match repNew with
      | .taut w => { var := w, sign := true } ∈ cNew.map φ ∧
          { var := w, sign := false } ∈ cNew.map φ
      | .slot k => ∃ hk : k < st.cfg₂.length, ∀ l ∈ st.cfg₂[k]'hk, l ∈ cNew.map φ) :
    PropSimInv cnf₂ φ { st with cfg₁ := st.cfg₁ ++ [cNew], reps := st.reps ++ [repNew] } := by
  let cfg₁' := st.cfg₁ ++ [cNew]
  let reps' := st.reps ++ [repNew]
  change PropSimInv cnf₂ φ ⟨cfg₁', st.cfg₂, reps', st.steps₂⟩
  have hlen' : reps'.length = cfg₁'.length := by simp [cfg₁', reps', h.hlen]
  refine ⟨h.val₂, h.run₂, hlen', ?_, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i < st.cfg₁.length
    · have h1 : cfg₁'[i]'hi = st.cfg₁[i]'hlt := List.getElem_append_left hlt
      have h2 : reps'[i]'(hlen' ▸ hi) = st.reps[i]'(h.hlen ▸ hlt) :=
        List.getElem_append_left (h.hlen ▸ hlt)
      simp only [h1, h2]; exact h.hslots i hlt
    · have hieq : i = st.cfg₁.length := by simp [cfg₁'] at hi; omega
      subst hieq
      have h1 : cfg₁'[st.cfg₁.length]'hi = cNew := by simp [cfg₁']
      have h2 : reps'[st.cfg₁.length]'(hlen' ▸ hi) = repNew := by simp [reps', h.hlen]
      simp only [h1, h2]; exact hrepOk
  · intro i₁ i₂ hi₁ hi₂ heq
    by_cases h1 : i₁ < st.cfg₁.length <;> by_cases h2 : i₂ < st.cfg₁.length
    · have hc1 : cfg₁'[i₁]'hi₁ = st.cfg₁[i₁]'h1 := List.getElem_append_left h1
      have hc2 : cfg₁'[i₂]'hi₂ = st.cfg₁[i₂]'h2 := List.getElem_append_left h2
      rw [hc1, hc2] at heq
      have hr1 : reps'[i₁]'(hlen' ▸ hi₁) = st.reps[i₁]'(h.hlen ▸ h1) :=
        List.getElem_append_left (h.hlen ▸ h1)
      have hr2 : reps'[i₂]'(hlen' ▸ hi₂) = st.reps[i₂]'(h.hlen ▸ h2) :=
        List.getElem_append_left (h.hlen ▸ h2)
      rw [hr1, hr2]; exact h.hunif i₁ i₂ h1 h2 heq
    · have hieq : i₂ = st.cfg₁.length := by simp [cfg₁'] at hi₂; omega
      have hc1 : cfg₁'[i₁]'hi₁ = st.cfg₁[i₁]'h1 := List.getElem_append_left h1
      have hc2 : cfg₁'[i₂]'hi₂ = cNew := by subst hieq; simp [cfg₁']
      rw [hc1, hc2] at heq
      exact False.elim (hfresh i₁ h1 heq)
    · have hieq : i₁ = st.cfg₁.length := by simp [cfg₁'] at hi₁; omega
      have hc1 : cfg₁'[i₁]'hi₁ = cNew := by subst hieq; simp [cfg₁']
      have hc2 : cfg₁'[i₂]'hi₂ = st.cfg₁[i₂]'h2 := List.getElem_append_left h2
      rw [hc1, hc2] at heq
      exact False.elim (hfresh i₂ h2 heq.symm)
    · have he1 : i₁ = st.cfg₁.length := by simp [cfg₁'] at hi₁; omega
      have he2 : i₂ = st.cfg₁.length := by simp [cfg₁'] at hi₂; omega
      subst he1; subst he2; rfl
  · intro k hk
    rcases h.hsurj k hk with ⟨i, hi, his⟩
    exact ⟨i, Nat.lt_trans hi (by simp [cfg₁']), by
      have : reps'[i]'(hlen' ▸ Nat.lt_trans hi (by simp [cfg₁'])) =
          st.reps[i]'(h.hlen ▸ hi) := List.getElem_append_left (h.hlen ▸ hi)
      rwa [this]⟩

private theorem propSimInv_freshSub {N M : Nat} {cnf₂ : CNF M} {φ : Lit N → Lit M}
    {st : PropSimState N M} (h : PropSimInv cnf₂ φ st) {cNew : Clause N}
    (hfresh : ∀ i (hi : i < st.cfg₁.length), clauseSet (st.cfg₁[i]'hi) ≠ clauseSet cNew)
    {idx : Nat} (hidx : idx < st.cfg₁.length)
    (hsub : ∀ l ∈ (st.cfg₁[idx]'hidx).map φ, l ∈ cNew.map φ) :
    PropSimInv cnf₂ φ
      { st with cfg₁ := st.cfg₁ ++ [cNew], reps := st.reps ++ [st.reps.getD idx (.slot 0)] } := by
  have hrep : st.reps.getD idx (.slot 0) = st.reps[idx]'(h.hlen ▸ hidx) := by
    simp [List.getD_eq_getElem?_getD, h.hlen ▸ hidx]
  rw [hrep]
  refine propSimInv_freshRep h hfresh (repNew := st.reps[idx]'(h.hlen ▸ hidx)) ?_
  have hsl := h.hslots idx hidx
  cases hr : st.reps[idx]'(h.hlen ▸ hidx) with
  | taut w => rw [hr] at hsl; exact ⟨hsub _ hsl.1, hsub _ hsl.2⟩
  | slot k => rw [hr] at hsl; exact ⟨hsl.1, fun l hl => hsub l (hsl.2 l hl)⟩

private theorem propSimInv_appendClauseOrReuse {N M : Nat} {cnf₂ : CNF M} {φ : Lit N → Lit M}
    {st : PropSimState N M} (h : PropSimInv cnf₂ φ st) {cNew : Clause N}
    (hfresh : ∀ i (hi : i < st.cfg₁.length), clauseSet (st.cfg₁[i]'hi) ≠ clauseSet cNew)
    {step : ResConfigStep M} {c₂ : Clause M}
    (hvalStep : step.isValid cnf₂ st.cfg₂ = true)
    (hnext : step.next st.cfg₂ = st.cfg₂ ++ [c₂])
    (hsub : ∀ l ∈ c₂, l ∈ cNew.map φ) :
    PropSimInv cnf₂ φ (appendClauseOrReuse st cNew step c₂) := by
  dsimp only [appendClauseOrReuse]
  rcases hf : findSlotOfClauseSet st.cfg₂ c₂ with _ | k
  · let cfg₁' := st.cfg₁ ++ [cNew]
    let cfg₂' := st.cfg₂ ++ [c₂]
    let reps' := st.reps ++ [.slot st.cfg₂.length]
    change PropSimInv cnf₂ φ ⟨cfg₁', cfg₂', reps', st.steps₂ ++ [step]⟩
    have hlen' : reps'.length = cfg₁'.length := by simp [cfg₁', reps', h.hlen]
    have hval' : resConfigValid cnf₂ [] (st.steps₂ ++ [step]) = true := by
      rw [resConfigValid_append, h.val₂, Bool.true_and, ← h.run₂]
      simp [resConfigValid, hvalStep]
    have hrun' : cfg₂' = resConfigRun [] (st.steps₂ ++ [step]) := by
      rw [resConfigRun_append, ← h.run₂]
      simpa [cfg₂', resConfigRun] using hnext.symm
    refine ⟨hval', hrun', hlen', ?_, ?_, ?_⟩
    · intro i hi
      by_cases hlt : i < st.cfg₁.length
      · have h1 : cfg₁'[i]'hi = st.cfg₁[i]'hlt := List.getElem_append_left hlt
        have h2 : reps'[i]'(hlen' ▸ hi) =
            st.reps[i]'(h.hlen ▸ hlt) := List.getElem_append_left (h.hlen ▸ hlt)
        simp only [h1, h2]
        have hsl := h.hslots i hlt
        cases hrep : st.reps[i]'(h.hlen ▸ hlt) with
        | taut w => rw [hrep] at hsl; exact hsl
        | slot m =>
            rw [hrep] at hsl
            refine ⟨Nat.lt_trans hsl.1 (by simp [cfg₂']), fun l hl => ?_⟩
            have hget : cfg₂'[m]'(Nat.lt_trans hsl.1 (by simp [cfg₂'])) =
                st.cfg₂[m]'hsl.1 := List.getElem_append_left hsl.1
            exact hsl.2 l (hget ▸ hl)
      · have hieq : i = st.cfg₁.length := by simp [cfg₁'] at hi; omega
        subst hieq
        have h1 : cfg₁'[st.cfg₁.length]'hi = cNew := by simp [cfg₁']
        have h2 : reps'[st.cfg₁.length]'(hlen' ▸ hi) = .slot st.cfg₂.length := by
          simp [reps', h.hlen]
        simp only [h1, h2]
        refine ⟨by simp [cfg₂'], fun l hl => ?_⟩
        have hget : cfg₂'[st.cfg₂.length]'(by simp [cfg₂']) = c₂ := by simp [cfg₂']
        exact hsub l (hget ▸ hl)
    · intro i₁ i₂ hi₁ hi₂ heq
      by_cases h1 : i₁ < st.cfg₁.length <;> by_cases h2 : i₂ < st.cfg₁.length
      · have hc1 : cfg₁'[i₁]'hi₁ = st.cfg₁[i₁]'h1 := List.getElem_append_left h1
        have hc2 : cfg₁'[i₂]'hi₂ = st.cfg₁[i₂]'h2 := List.getElem_append_left h2
        rw [hc1, hc2] at heq
        have hr1 : reps'[i₁]'(hlen' ▸ hi₁) =
            st.reps[i₁]'(h.hlen ▸ h1) := List.getElem_append_left (h.hlen ▸ h1)
        have hr2 : reps'[i₂]'(hlen' ▸ hi₂) =
            st.reps[i₂]'(h.hlen ▸ h2) := List.getElem_append_left (h.hlen ▸ h2)
        rw [hr1, hr2]; exact h.hunif i₁ i₂ h1 h2 heq
      · have hieq : i₂ = st.cfg₁.length := by simp [cfg₁'] at hi₂; omega
        have hc1 : cfg₁'[i₁]'hi₁ = st.cfg₁[i₁]'h1 := List.getElem_append_left h1
        have hc2 : cfg₁'[i₂]'hi₂ = cNew := by subst hieq; simp [cfg₁']
        rw [hc1, hc2] at heq; exact False.elim (hfresh i₁ h1 heq)
      · have hieq : i₁ = st.cfg₁.length := by simp [cfg₁'] at hi₁; omega
        have hc1 : cfg₁'[i₁]'hi₁ = cNew := by subst hieq; simp [cfg₁']
        have hc2 : cfg₁'[i₂]'hi₂ = st.cfg₁[i₂]'h2 := List.getElem_append_left h2
        rw [hc1, hc2] at heq; exact False.elim (hfresh i₂ h2 heq.symm)
      · have he1 : i₁ = st.cfg₁.length := by simp [cfg₁'] at hi₁; omega
        have he2 : i₂ = st.cfg₁.length := by simp [cfg₁'] at hi₂; omega
        subst he1; subst he2; rfl
    · intro k hk
      by_cases hklt : k < st.cfg₂.length
      · rcases h.hsurj k hklt with ⟨i, hi, his⟩
        exact ⟨i, Nat.lt_trans hi (by simp [cfg₁']), by
          have : reps'[i]'(hlen' ▸ Nat.lt_trans hi (by simp [cfg₁'])) =
              st.reps[i]'(h.hlen ▸ hi) := List.getElem_append_left (h.hlen ▸ hi)
          rwa [this]⟩
      · have hkeq : k = st.cfg₂.length := by simp [cfg₂'] at hk; omega
        subst hkeq
        refine ⟨st.cfg₁.length, by simp [cfg₁'], ?_⟩
        simp [reps', h.hlen]
  · rcases findSlotOfClauseSet_some hf with ⟨hk, hcs⟩
    refine propSimInv_freshRep h hfresh (repNew := .slot k) ⟨hk, fun l hl => ?_⟩
    exact hsub l ((mem_clauseSet).mp (hcs.symm ▸ (mem_clauseSet).mpr hl))

private theorem propSimInv_erase {N M : Nat} {cnf₁ : CNF N} {cnf₂ : CNF M}
    {φ : Lit N → Lit M} {st : PropSimState N M} (h : PropSimInv cnf₂ φ st)
    {keep : List Nat} (hs : (ResConfigStep.erase keep).isValid cnf₁ st.cfg₁ = true) :
    PropSimInv cnf₂ φ (propSimStep cnf₂ φ st (.erase keep)) := by
  have hnd_keep : keep.Nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1
  have hlt_keep : ∀ i ∈ keep, i < st.cfg₁.length := fun i hi =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 i hi)
  let cfg₁' := keep.map (fun i => st.cfg₁.getD i [])
  let repsRaw := keep.map (fun i => st.reps.getD i (.slot 0))
  let used := dedupList (repsRaw.filterMap fun
    | .slot k => some k
    | .taut _ => none)
  let remapRep : SlotRep M → SlotRep M
    | .taut w => .taut w
    | .slot k => .slot (used.idxOf k)
  let cfg₂' := used.map (fun k => st.cfg₂.getD k [])
  have hused_nd : used.Nodup := nodup_dedupList _
  have hused_mem : ∀ k ∈ used, k < st.cfg₂.length := by
    intro k hk
    rw [mem_list_dedup_iff, List.mem_filterMap] at hk
    rcases hk with ⟨r, hr, hrf⟩
    rcases List.mem_map.mp hr with ⟨i, hi, rfl⟩
    have hilt := hlt_keep i hi
    have hreq : st.reps.getD i (.slot 0) = st.reps[i]'(h.hlen ▸ hilt) := by
      simp [List.getD_eq_getElem?_getD, h.hlen ▸ hilt]
    rw [hreq] at hrf
    have hsl := h.hslots i hilt
    cases hr' : st.reps[i]'(h.hlen ▸ hilt) with
    | taut w => rw [hr'] at hrf; cases hrf
    | slot k₀ =>
        rw [hr'] at hrf; cases hrf
        rw [hr'] at hsl; exact hsl.1
  have hstep_val : (ResConfigStep.erase used).isValid cnf₂ st.cfg₂ = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true hused_nd,
      List.all_eq_true.mpr fun k hk => decide_eq_true (hused_mem k hk)⟩
  have hval' : resConfigValid cnf₂ [] (st.steps₂ ++ [.erase used]) = true := by
    rw [resConfigValid_append, h.val₂, Bool.true_and, ← h.run₂]
    simp [resConfigValid, hstep_val]
  have hrun' : cfg₂' = resConfigRun [] (st.steps₂ ++ [.erase used]) := by
    rw [resConfigRun_append, ← h.run₂]; rfl
  let reps' := repsRaw.map remapRep
  have hlen' : reps'.length = cfg₁'.length := by
    simp [reps', repsRaw, cfg₁']
  show PropSimInv cnf₂ φ ⟨cfg₁', cfg₂', reps', st.steps₂ ++ [.erase used]⟩
  refine ⟨hval', hrun', hlen', ?_, ?_, ?_⟩
  · intro idx hidx
    have hidx_k : idx < keep.length := by simpa [cfg₁'] using hidx
    have hi_mem : keep[idx]'hidx_k ∈ keep := List.getElem_mem hidx_k
    have hilt : keep[idx]'hidx_k < st.cfg₁.length := hlt_keep _ hi_mem
    have hc1 : cfg₁'[idx]'hidx = st.cfg₁[keep[idx]'hidx_k]'hilt := by
      simp [cfg₁', List.getD_eq_getElem?_getD, hilt]
    have hrep_raw : repsRaw[idx]'(by simpa [repsRaw, cfg₁'] using hidx) =
        st.reps[keep[idx]'hidx_k]'(h.hlen ▸ hilt) := by
      simp [repsRaw, List.getD_eq_getElem?_getD, h.hlen ▸ hilt]
    have hrep_map : reps'[idx]'(hlen' ▸ hidx) =
        remapRep (st.reps[keep[idx]'hidx_k]'(h.hlen ▸ hilt)) := by
      dsimp only [reps']; rw [List.getElem_map, hrep_raw]
    simp only [hc1, hrep_map]
    have hsl := h.hslots (keep[idx]'hidx_k) hilt
    cases hr : st.reps[keep[idx]'hidx_k]'(h.hlen ▸ hilt) with
    | taut w => rw [hr] at hsl; exact hsl
    | slot k =>
        rw [hr] at hsl
        dsimp only [remapRep]
        have hk_used : k ∈ used := by
          rw [mem_list_dedup_iff, List.mem_filterMap]
          refine ⟨.slot k, List.mem_map.mpr ⟨keep[idx]'hidx_k, hi_mem, ?_⟩, rfl⟩
          simp [List.getD_eq_getElem?_getD, h.hlen ▸ hilt, hr]
        have hidx_lt : used.idxOf k < cfg₂'.length := by
          simpa [cfg₂'] using List.idxOf_lt_length_of_mem hk_used
        refine ⟨hidx_lt, fun l hl => ?_⟩
        have hget₂ : cfg₂'[used.idxOf k]'hidx_lt = st.cfg₂[k]'hsl.1 := by
          simp only [cfg₂', List.getElem_map, List.getElem_idxOf (List.idxOf_lt_length_of_mem hk_used)]
          simp [List.getD_eq_getElem?_getD, hsl.1]
        exact hsl.2 l (hget₂ ▸ hl)
  · intro i₁ i₂ hi₁ hi₂ heq
    have h1k : i₁ < keep.length := by simpa [cfg₁'] using hi₁
    have h2k : i₂ < keep.length := by simpa [cfg₁'] using hi₂
    have h1lt := hlt_keep _ (List.getElem_mem h1k)
    have h2lt := hlt_keep _ (List.getElem_mem h2k)
    have hc1 : cfg₁'[i₁]'hi₁ = st.cfg₁[keep[i₁]'h1k]'h1lt := by
      simp [cfg₁', List.getD_eq_getElem?_getD, h1lt]
    have hc2 : cfg₁'[i₂]'hi₂ = st.cfg₁[keep[i₂]'h2k]'h2lt := by
      simp [cfg₁', List.getD_eq_getElem?_getD, h2lt]
    rw [hc1, hc2] at heq
    have hu := h.hunif _ _ h1lt h2lt heq
    have hr1 : reps'[i₁]'(hlen' ▸ hi₁) =
        remapRep (st.reps[keep[i₁]'h1k]'(h.hlen ▸ h1lt)) := by
      simp [reps', repsRaw, List.getD_eq_getElem?_getD, h.hlen ▸ h1lt]
    have hr2 : reps'[i₂]'(hlen' ▸ hi₂) =
        remapRep (st.reps[keep[i₂]'h2k]'(h.hlen ▸ h2lt)) := by
      simp [reps', repsRaw, List.getD_eq_getElem?_getD, h.hlen ▸ h2lt]
    rw [hr1, hr2, hu]
  · intro m hm
    have hm_u : m < used.length := by simpa [cfg₂'] using hm
    have hk_mem : used[m]'hm_u ∈ used := List.getElem_mem hm_u
    rw [mem_list_dedup_iff, List.mem_filterMap] at hk_mem
    rcases hk_mem with ⟨r, hr, hrf⟩
    rcases List.mem_map.mp hr with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hi with ⟨idx, hidx_k, rfl⟩
    have hilt := hlt_keep _ hi
    have hr_idx : st.reps.getD (keep[idx]'hidx_k) (.slot 0) =
        st.reps[keep[idx]'hidx_k]'(h.hlen ▸ hilt) := by
      simp [List.getD_eq_getElem?_getD, h.hlen ▸ hilt]
    rw [hr_idx] at hrf
    cases hst_r : st.reps[keep[idx]'hidx_k]'(h.hlen ▸ hilt) with
    | taut w => rw [hst_r] at hrf; cases hrf
    | slot k₀ =>
        rw [hst_r] at hrf; cases hrf
        refine ⟨idx, by simpa [cfg₁'] using hidx_k, ?_⟩
        have hmap_eq : reps'[idx]'(hlen' ▸ (by simpa [cfg₁'] using hidx_k)) =
            remapRep (st.reps[keep[idx]'hidx_k]'(h.hlen ▸ hilt)) := by
          simp [reps', repsRaw, List.getD_eq_getElem?_getD, h.hlen ▸ hilt]
        rw [hmap_eq, hst_r]
        dsimp only [remapRep]
        rw [idxOf_getElem_of_nodup used hused_nd m hm_u]

private theorem propSimInv_step {N M : Nat} {cnf₁ : CNF N} {cnf₂ : CNF M}
    {φ : Lit N → Lit M}
    (hneg : ∀ l : Lit N, φ (litNeg l) = litNeg (φ l))
    (hax : ∀ A ∈ cnf₁,
      (∃ w : Fin M, { var := w, sign := true } ∈ A.map φ ∧
        { var := w, sign := false } ∈ A.map φ) ∨
      ∃ B ∈ cnf₂, ∀ l ∈ B, l ∈ A.map φ)
    {st : PropSimState N M} (h : PropSimInv cnf₂ φ st)
    {s : ResConfigStep N} (hs : s.isValid cnf₁ st.cfg₁ = true) :
    PropSimInv cnf₂ φ (propSimStep cnf₂ φ st s) := by
  cases s with
  | download A =>
      have hA : A ∈ cnf₁ := of_decide_eq_true hs
      dsimp only [propSimStep]
      rcases hfs : findSameClauseSetIdx st.cfg₁ A with _ | j
      · have hfresh := findSameClauseSetIdx_none hfs
        rcases htp : findTautPair? (A.map φ) with _ | w
        · have hnt : isPropNonTaut (A.map φ) = true := findTautPair?_eq_none htp
          rcases hax A hA with ⟨w, hwt, hwf⟩ | ⟨B, hB, hBsub⟩
          · exact False.elim (Bool.false_ne_true
              ((isPropNonTaut_false_of_pair hwt hwf).symm.trans hnt))
          · have hfind : ∃ B', cnf₂.find? (fun B => B.all (fun l => decide (l ∈ A.map φ))) =
                some B' := by
              by_contra hnone
              have hne : cnf₂.find? (fun B => B.all (fun l => decide (l ∈ A.map φ))) = none := by
                cases hq : cnf₂.find? (fun B => B.all (fun l => decide (l ∈ A.map φ)))
                · rfl
                · exact False.elim (hnone ⟨_, hq⟩)
              have hbad := (List.find?_eq_none.mp hne) B hB
              have hgood : (B.all (fun l => decide (l ∈ A.map φ))) = true :=
                List.all_eq_true.mpr fun l hl => decide_eq_true (hBsub l hl)
              rw [hgood] at hbad; exact absurd rfl hbad
            rcases hfind with ⟨B', hB'eq⟩
            rw [hB'eq]
            have hB'mem : B' ∈ cnf₂ := List.mem_of_find?_eq_some hB'eq
            have hB'sub : ∀ l ∈ B', l ∈ A.map φ := fun l hl =>
              of_decide_eq_true (List.all_eq_true.mp
                (List.find?_some (p := fun (B : Clause M) => B.all (fun l => decide (l ∈ A.map φ))) hB'eq) l hl)
            exact propSimInv_appendClauseOrReuse h hfresh (step := .download B') (c₂ := B')
              (decide_eq_true hB'mem) rfl hB'sub
        · exact propSimInv_freshRep h hfresh (repNew := .taut w) (findTautPair?_eq_some htp)
      · rcases findSameClauseSetIdx_some hfs with ⟨hj, hcs⟩
        exact propSimInv_reuse h hj hcs
  | resolve v iL iR =>
      dsimp only [ResConfigStep.isValid] at hs
      rcases hL_opt : st.cfg₁[iL]? with _ | cL
      · rw [hL_opt] at hs; cases hs
      · rcases hR_opt : st.cfg₁[iR]? with _ | cR
        · rw [hL_opt, hR_opt] at hs; cases hs
        · rw [hL_opt, hR_opt] at hs
          have hL_lt : iL < st.cfg₁.length := (List.getElem?_eq_some_iff.mp hL_opt).1
          have hR_lt : iR < st.cfg₁.length := (List.getElem?_eq_some_iff.mp hR_opt).1
          have hcL_eq : st.cfg₁.getD iL [] = cL := by
            simp [List.getD_eq_getElem?_getD, hL_opt]
          have hcR_eq : st.cfg₁.getD iR [] = cR := by
            simp [List.getD_eq_getElem?_getD, hR_opt]
          have hcL_idx : st.cfg₁[iL]'hL_lt = cL := (List.getElem?_eq_some_iff.mp hL_opt).2
          have hcR_idx : st.cfg₁[iR]'hR_lt = cR := (List.getElem?_eq_some_iff.mp hR_opt).2
          let cOut := exactResolvent (st.cfg₁.getD iL []) (st.cfg₁.getD iR []) v
          have hcOut_L : ∀ l ∈ cL, l ≠ { var := v, sign := true } → l ∈ cOut := fun l hl hne => by
            dsimp only [cOut]; rw [hcL_eq, hcR_eq, mem_exactResolvent]; exact Or.inl ⟨hl, hne⟩
          have hcOut_R : ∀ l ∈ cR, l ≠ { var := v, sign := false } → l ∈ cOut := fun l hl hne => by
            dsimp only [cOut]; rw [hcL_eq, hcR_eq, mem_exactResolvent]; exact Or.inr ⟨hl, hne⟩
          dsimp only [propSimStep]
          rcases hfs : findSameClauseSetIdx st.cfg₁ cOut with _ | j
          · have hfresh := findSameClauseSetIdx_none hfs
            have hneg_v : φ { var := v, sign := false } = litNeg (φ { var := v, sign := true }) := by
              have : ({ var := v, sign := false } : Lit N) =
                  litNeg ({ var := v, sign := true } : Lit N) := by simp [litNeg]
              rw [this, hneg]
            have hpos_v : φ { var := v, sign := true } = litNeg (φ { var := v, sign := false }) := by
              rw [hneg_v, lit_neg_neg]
            have hrepL_opt : st.reps[iL]? = some (st.reps[iL]'(h.hlen ▸ hL_lt)) :=
              List.getElem?_eq_some_iff.mpr ⟨h.hlen ▸ hL_lt, rfl⟩
            have hrepR_opt : st.reps[iR]? = some (st.reps[iR]'(h.hlen ▸ hR_lt)) :=
              List.getElem?_eq_some_iff.mpr ⟨h.hlen ▸ hR_lt, rfl⟩
            rw [hrepL_opt, hrepR_opt]
            have hslL := h.hslots iL hL_lt
            have hslR := h.hslots iR hR_lt
            have hsub_of_pair : ∀ (p : Lit M) (hpeq : φ { var := v, sign := true } = p),
                ({ var := p.var, sign := true } ∈ cL.map φ ∧
                  { var := p.var, sign := false } ∈ cL.map φ) →
                ∀ l ∈ cR.map φ, l ∈ cOut.map φ := by
              intro p hpeq hp l hl
              rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
              by_cases hl0 : l₀ = { var := v, sign := false }
              · subst hl0
                ·
                  rw [hneg_v, hpeq]
                  cases hps : p.sign with
                  | true =>
                      rcases List.mem_map.mp hp.2 with ⟨x, hx, hxp⟩
                      have hx_ne : x ≠ { var := v, sign := true } := by
                        intro heqx; subst heqx; rw [hpeq] at hxp
                        have := congrArg Lit.sign hxp; simp [hps] at this
                      have htarget : ({ var := p.var, sign := false } : Lit M) = litNeg p := by
                        cases p; simp [litNeg] at *; cases hps; rfl
                      rw [← htarget, ← hxp]
                      exact List.mem_map_of_mem (hcOut_L x (hcL_idx ▸ hx) hx_ne)
                  | false =>
                      rcases List.mem_map.mp hp.1 with ⟨x, hx, hxp⟩
                      have hx_ne : x ≠ { var := v, sign := true } := by
                        intro heqx; subst heqx; rw [hpeq] at hxp
                        have := congrArg Lit.sign hxp; simp [hps] at this
                      have htarget : ({ var := p.var, sign := true } : Lit M) = litNeg p := by
                        cases p; simp [litNeg] at *; cases hps; rfl
                      rw [← htarget, ← hxp]
                      exact List.mem_map_of_mem (hcOut_L x (hcL_idx ▸ hx) hx_ne)
              · exact List.mem_map_of_mem (hcOut_R l₀ hl₀ hl0)
            cases hrL : st.reps[iL]'(h.hlen ▸ hL_lt) with
            | taut wL =>
                rw [hrL] at hslL
                dsimp only
                split_ifs with hw
                · subst hw
                  refine propSimInv_freshSub h hfresh hR_lt ?_
                  intro l hl
                  rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                  by_cases hl0 : l₀ = { var := v, sign := false }
                  · subst hl0
                    have hp : { var := (φ { var := v, sign := true }).var, sign := true } ∈ cL.map φ ∧
                        { var := (φ { var := v, sign := true }).var, sign := false } ∈ cL.map φ :=
                      by simpa [hcL_idx] using hslL
                    exact hsub_of_pair (φ { var := v, sign := true }) rfl hp _
                      (List.mem_map_of_mem (hcR_idx ▸ hl₀))
                  · exact List.mem_map_of_mem (hcOut_R l₀ (hcR_idx ▸ hl₀) hl0)
                · refine propSimInv_freshRep h hfresh (repNew := .taut wL) ?_
                  have hkeep : ∀ l ∈ cL.map φ, l.var ≠ (φ { var := v, sign := true }).var →
                      l ∈ cOut.map φ := by
                    intro l hl hne
                    rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                    have hne₀ : l₀ ≠ { var := v, sign := true } := fun h => hne (by rw [h])
                    exact List.mem_map_of_mem (hcOut_L l₀ (hcL_idx ▸ hl₀) hne₀)
                  rw [hcL_idx] at hslL
                  exact ⟨hkeep _ hslL.1 hw, hkeep _ hslL.2 hw⟩
            | slot kL =>
                cases hrR : st.reps[iR]'(h.hlen ▸ hR_lt) with
                | taut wR =>
                    rw [hrR] at hslR
                    dsimp only
                    split_ifs with hw
                    · refine propSimInv_freshSub h hfresh hL_lt ?_
                      intro l hl
                      rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                      by_cases hl0 : l₀ = { var := v, sign := true }
                      · subst hl0
                        rw [hpos_v]
                        cases hsp : (φ { var := v, sign := false }).sign with
                        | true =>
                            have hslR' : { var := (φ { var := v, sign := false }).var, sign := true } ∈
                                cR.map φ ∧ { var := (φ { var := v, sign := false }).var, sign := false } ∈
                                cR.map φ := by simpa [hcR_idx, hw] using hslR
                            rcases List.mem_map.mp hslR'.2 with ⟨x, hx, hxp⟩
                            have hx_ne : x ≠ { var := v, sign := false } := by
                              intro heqx; subst heqx
                              have := congrArg Lit.sign hxp; simp [hsp] at this
                            let qf := φ { var := v, sign := false }
                            have htarget : ({ var := qf.var, sign := false } : Lit M) = litNeg qf := by
                              rcases hq : φ { var := v, sign := false } with ⟨qv, qs⟩
                              dsimp only [qf]; rw [hq] at hsp ⊢; simp only at hsp; subst hsp; rfl
                            rw [← htarget, ← hxp]
                            exact List.mem_map_of_mem (hcOut_R x hx hx_ne)
                        | false =>
                            have hslR' : { var := (φ { var := v, sign := false }).var, sign := true } ∈
                                cR.map φ ∧ { var := (φ { var := v, sign := false }).var, sign := false } ∈
                                cR.map φ := by simpa [hcR_idx, hw] using hslR
                            rcases List.mem_map.mp hslR'.1 with ⟨x, hx, hxp⟩
                            have hx_ne : x ≠ { var := v, sign := false } := by
                              intro heqx; subst heqx
                              have := congrArg Lit.sign hxp; simp [hsp] at this
                            let qf := φ { var := v, sign := false }
                            have htarget : ({ var := qf.var, sign := true } : Lit M) = litNeg qf := by
                              rcases hq : φ { var := v, sign := false } with ⟨qv, qs⟩
                              dsimp only [qf]; rw [hq] at hsp ⊢; simp only at hsp; subst hsp; rfl
                            rw [← htarget, ← hxp]
                            exact List.mem_map_of_mem (hcOut_R x hx hx_ne)
                      · exact List.mem_map_of_mem (hcOut_L l₀ (hcL_idx ▸ hl₀) hl0)
                    · refine propSimInv_freshRep h hfresh (repNew := .taut wR) ?_
                      have hkeep : ∀ l ∈ cR.map φ, l.var ≠ (φ { var := v, sign := false }).var →
                          l ∈ cOut.map φ := by
                        intro l hl hne
                        rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                        have hne₀ : l₀ ≠ { var := v, sign := false } := fun h => hne (by rw [h])
                        exact List.mem_map_of_mem (hcOut_R l₀ (hcR_idx ▸ hl₀) hne₀)
                      rw [hcR_idx] at hslR
                      exact ⟨hkeep _ hslR.1 hw, hkeep _ hslR.2 hw⟩
                | slot kR =>
                    rw [hrL] at hslL; rw [hrR] at hslR
                    rcases hslL with ⟨hkL, hsubL⟩
                    rcases hslR with ⟨hkR, hsubR⟩
                    have hrL_eq : st.cfg₂.getD kL [] = st.cfg₂[kL]'hkL := by
                      simp [List.getD_eq_getElem?_getD, hkL]
                    have hrR_eq : st.cfg₂.getD kR [] = st.cfg₂[kR]'hkR := by
                      simp [List.getD_eq_getElem?_getD, hkR]
                    let pPos := φ { var := v, sign := true }
                    let pNeg := φ { var := v, sign := false }
                    let v' := pPos.var
                    have hsub_resolvent : ∀ (out₂ : Clause M),
                        (∀ l ∈ out₂, (l ∈ st.cfg₂[kL]'hkL ∧ l ≠ pPos) ∨
                          (l ∈ st.cfg₂[kR]'hkR ∧ l ≠ pNeg)) →
                        ∀ l ∈ out₂, l ∈ cOut.map φ := by
                      intro out₂ hout l hl
                      rcases hout l hl with ⟨hlL, hne⟩ | ⟨hlR, hne⟩
                      · rcases List.mem_map.mp (hsubL l hlL) with ⟨l₀, hl₀, rfl⟩
                        exact List.mem_map_of_mem (hcOut_L l₀ (hcL_idx ▸ hl₀) fun he => hne (by rw [he]))
                      · rcases List.mem_map.mp (hsubR l hlR) with ⟨l₀, hl₀, rfl⟩
                        exact List.mem_map_of_mem (hcOut_R l₀ (hcR_idx ▸ hl₀) fun he => hne (by rw [he]))
                    have hpPos_mk : ∀ (s : Bool), (φ { var := v, sign := true }).sign = s →
                        pPos = { var := v', sign := s } := by
                      intro s hsg
                      rcases hpp : φ { var := v, sign := true } with ⟨pv, ps⟩
                      dsimp only [pPos, v']; rw [hpp] at hsg ⊢; simp only at hsg; subst hsg; rfl
                    dsimp only
                    split_ifs with hpL hpR hps
                    · refine propSimInv_freshRep h hfresh (repNew := .slot kL) ⟨hkL, fun l hl => ?_⟩
                      have hne : l ≠ φ { var := v, sign := true } := by
                        intro heq; subst heq
                        simp only [Bool.not_eq_true', decide_eq_false_iff_not, hrL_eq] at hpL
                        exact hpL hl
                      rcases List.mem_map.mp (hsubL l hl) with ⟨l₀, hl₀, rfl⟩
                      have hl0 : l₀ ≠ { var := v, sign := true } := fun he => hne (by rw [he])
                      exact List.mem_map_of_mem (hcOut_L l₀ (hcL_idx ▸ hl₀) hl0)
                    · refine propSimInv_freshRep h hfresh (repNew := .slot kR) ⟨hkR, fun l hl => ?_⟩
                      have hne : l ≠ φ { var := v, sign := false } := by
                        intro heq; subst heq
                        simp only [Bool.not_eq_true', decide_eq_false_iff_not, hrR_eq] at hpR
                        exact hpR hl
                      rcases List.mem_map.mp (hsubR l hl) with ⟨l₀, hl₀, rfl⟩
                      have hl0 : l₀ ≠ { var := v, sign := false } := fun he => hne (by rw [he])
                      exact List.mem_map_of_mem (hcOut_R l₀ (hcR_idx ▸ hl₀) hl0)
                    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not,
                          hrL_eq, hrR_eq] at hpL hpR
                      have hpPos_eq := hpPos_mk true hps
                      have hpNeg_eq : pNeg = { var := v', sign := false } := by
                        dsimp only [pNeg]; rw [hneg_v]; change litNeg pPos = _; rw [hpPos_eq]; rfl
                      have hval_res : (ResConfigStep.resolve v' kL kR).isValid cnf₂ st.cfg₂ = true := by
                        simp only [ResConfigStep.isValid, List.getElem?_eq_some_iff.mpr ⟨hkL, rfl⟩,
                          List.getElem?_eq_some_iff.mpr ⟨hkR, rfl⟩, Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨hpPos_eq ▸ hpL, hpNeg_eq ▸ hpR⟩
                      have hnext_res : (ResConfigStep.resolve v' kL kR).next st.cfg₂ =
                          st.cfg₂ ++ [exactResolvent (st.cfg₂[kL]'hkL) (st.cfg₂[kR]'hkR) v'] := by
                        dsimp only [ResConfigStep.next]; rw [hrL_eq, hrR_eq]
                      have hsub_out : ∀ l ∈ exactResolvent (st.cfg₂[kL]'hkL) (st.cfg₂[kR]'hkR) v',
                          l ∈ cOut.map φ := hsub_resolvent _ fun l hl => by
                        rw [mem_exactResolvent, ← hpPos_eq, ← hpNeg_eq] at hl; exact hl
                      rw [hrL_eq, hrR_eq]
                      rcases htp : findTautPair? (exactResolvent (st.cfg₂[kL]'hkL) (st.cfg₂[kR]'hkR) v') with _ | w
                      · exact propSimInv_appendClauseOrReuse h hfresh hval_res hnext_res hsub_out
                      · have hpr := findTautPair?_eq_some htp
                        exact propSimInv_freshRep h hfresh (repNew := .taut w)
                          ⟨hsub_out _ hpr.1, hsub_out _ hpr.2⟩
                    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not,
                          hrL_eq, hrR_eq] at hpL hpR
                      have hpPos_eq := hpPos_mk false (Bool.eq_false_iff.mpr hps)
                      have hpNeg_eq : pNeg = { var := v', sign := true } := by
                        dsimp only [pNeg]; rw [hneg_v]; change litNeg pPos = _; rw [hpPos_eq]; rfl
                      have hval_res : (ResConfigStep.resolve v' kR kL).isValid cnf₂ st.cfg₂ = true := by
                        simp only [ResConfigStep.isValid, List.getElem?_eq_some_iff.mpr ⟨hkR, rfl⟩,
                          List.getElem?_eq_some_iff.mpr ⟨hkL, rfl⟩, Bool.and_eq_true, decide_eq_true_eq]
                        exact ⟨hpNeg_eq ▸ hpR, hpPos_eq ▸ hpL⟩
                      have hnext_res : (ResConfigStep.resolve v' kR kL).next st.cfg₂ =
                          st.cfg₂ ++ [exactResolvent (st.cfg₂[kR]'hkR) (st.cfg₂[kL]'hkL) v'] := by
                        dsimp only [ResConfigStep.next]; rw [hrL_eq, hrR_eq]
                      have hsub_out : ∀ l ∈ exactResolvent (st.cfg₂[kR]'hkR) (st.cfg₂[kL]'hkL) v',
                          l ∈ cOut.map φ := hsub_resolvent _ fun l hl => by
                        rw [mem_exactResolvent, ← hpNeg_eq, ← hpPos_eq] at hl; exact hl.symm
                      rw [hrL_eq, hrR_eq]
                      rcases htp : findTautPair? (exactResolvent (st.cfg₂[kR]'hkR) (st.cfg₂[kL]'hkL) v') with _ | w
                      · exact propSimInv_appendClauseOrReuse h hfresh hval_res hnext_res hsub_out
                      · have hpr := findTautPair?_eq_some htp
                        exact propSimInv_freshRep h hfresh (repNew := .taut w)
                            ⟨hsub_out _ hpr.1, hsub_out _ hpr.2⟩
          · rcases findSameClauseSetIdx_some hfs with ⟨hj, hcs⟩
            exact propSimInv_reuse h hj hcs
  | erase keep => exact propSimInv_erase h hs

private theorem mem_le_foldl_max_gen {α : Type} (f : α → Nat) (xs : List α) :
    ∀ acc, (∀ x ∈ xs, f x ≤ xs.foldl (fun mx y => max mx (f y)) acc) ∧
      acc ≤ xs.foldl (fun mx y => max mx (f y)) acc := by
  intro acc
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
      dsimp only [List.foldl_cons]
      have h1 := ih (max acc (f y))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) h1.2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) h1.2
      · exact h1.1 x hmem

private theorem resConfigTrace_self {N : Nat} (cfg : List (Clause N)) (ss : List (ResConfigStep N)) :
    cfg ∈ resConfigTrace cfg ss := by
  cases ss <;> simp [resConfigTrace]

private theorem cfgResClauseSpace_le_of_trace_le {N : Nat} {cfg : List (Clause N)}
    {ss : List (ResConfigStep N)} {m : List (Clause N)} {B : Nat}
    (hm : m ∈ resConfigTrace cfg ss) (hB : resConfigTraceClauseSpace cfg ss ≤ B) :
    cfgResClauseSpace m ≤ B :=
  Nat.le_trans ((mem_le_foldl_max_gen cfgResClauseSpace (resConfigTrace cfg ss) 0).1 m hm) hB

private theorem cfgResTotalSpace_le_of_trace_le {N : Nat} {cfg : List (Clause N)}
    {ss : List (ResConfigStep N)} {m : List (Clause N)} {B : Nat}
    (hm : m ∈ resConfigTrace cfg ss) (hB : resConfigTraceTotalSpace cfg ss ≤ B) :
    cfgResTotalSpace m ≤ B :=
  Nat.le_trans ((mem_le_foldl_max_gen cfgResTotalSpace (resConfigTrace cfg ss) 0).1 m hm) hB

private theorem cfgResVarSpace_le_of_trace_le {N : Nat} {cfg : List (Clause N)}
    {ss : List (ResConfigStep N)} {m : List (Clause N)} {B : Nat}
    (hm : m ∈ resConfigTrace cfg ss) (hB : resConfigTraceVarSpace cfg ss ≤ B) :
    cfgResVarSpace m ≤ B :=
  Nat.le_trans ((mem_le_foldl_max_gen cfgResVarSpace (resConfigTrace cfg ss) 0).1 m hm) hB

private theorem cfgVar_le_of_trace_q (ss : List QResSpaceStep) (m : List QClause)
    (hm : m ∈ qResSpaceTrace [] ss) :
    qCfgVarSpace m ≤ qResSpaceTraceVarSpace [] ss :=
  (mem_le_foldl_max_gen qCfgVarSpace (qResSpaceTrace [] ss) 0).1 m hm

private theorem mem_resConfigTrace_append {N : Nat} (cfg : List (Clause N))
    (s₁ s₂ : List (ResConfigStep N)) (m : List (Clause N)) :
    m ∈ resConfigTrace cfg (s₁ ++ s₂) ↔
      m ∈ resConfigTrace cfg s₁ ∨ m ∈ resConfigTrace (resConfigRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil =>
      simp only [List.nil_append, resConfigTrace, resConfigRun, List.mem_singleton]
      constructor
      · intro hm; exact Or.inr hm
      · rintro (rfl | hm)
        · exact resConfigTrace_self _ _
        · exact hm
  | cons s ss ih =>
      simp only [List.cons_append, resConfigTrace, List.mem_cons, resConfigRun, ih]
      tauto

private theorem propSimStep_cases_steps₂ {N M : Nat} (cnf₂ : CNF M) (φ : Lit N → Lit M)
    (st : PropSimState N M) (s : ResConfigStep N) :
    ((propSimStep cnf₂ φ st s).steps₂ = st.steps₂ ∧ (propSimStep cnf₂ φ st s).cfg₂ = st.cfg₂) ∨
    (∃ step, (propSimStep cnf₂ φ st s).steps₂ = st.steps₂ ++ [step] ∧
      (propSimStep cnf₂ φ st s).cfg₂ = step.next st.cfg₂) := by
  have happ : ∀ c₁ (step : ResConfigStep M) c₂, step.next st.cfg₂ = st.cfg₂ ++ [c₂] →
      ((appendClauseOrReuse st c₁ step c₂).steps₂ = st.steps₂ ∧
        (appendClauseOrReuse st c₁ step c₂).cfg₂ = st.cfg₂) ∨
      (∃ stp, (appendClauseOrReuse st c₁ step c₂).steps₂ = st.steps₂ ++ [stp] ∧
        (appendClauseOrReuse st c₁ step c₂).cfg₂ = stp.next st.cfg₂) := by
    intro c₁ step c₂ hnxt; dsimp only [appendClauseOrReuse]
    split
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨step, rfl, hnxt.symm⟩
  cases s with
  | download A =>
      dsimp only [propSimStep]
      repeat (first | exact Or.inl ⟨rfl, rfl⟩ | exact happ _ _ _ rfl | split)
  | resolve v iL iR =>
      dsimp only [propSimStep]
      repeat (first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact happ _ _ _ (by dsimp only [ResConfigStep.next]; split_ifs <;> rfl)
        | split
        | split_ifs)
  | erase keep =>
      exact Or.inr ⟨.erase _, rfl, rfl⟩

private theorem propSimPlan_step_len_le {N M : Nat} (cnf₂ : CNF M) (φ : Lit N → Lit M)
    (st : PropSimState N M) (s : ResConfigStep N) :
    (propSimStep cnf₂ φ st s).steps₂.length ≤ st.steps₂.length + 1 := by
  rcases propSimStep_cases_steps₂ cnf₂ φ st s with ⟨h, _⟩ | ⟨stp, h, _⟩
  · rw [h]; exact Nat.le_succ _
  · rw [h]; simp

private theorem propSimPlan_step_trace {N M : Nat} (cnf₂ : CNF M) (φ : Lit N → Lit M)
    (st : PropSimState N M) (s : ResConfigStep N)
    (hrun : st.cfg₂ = resConfigRun [] st.steps₂) :
    ∀ m ∈ resConfigTrace [] (propSimStep cnf₂ φ st s).steps₂,
      m ∈ resConfigTrace [] st.steps₂ ∨ m = (propSimStep cnf₂ φ st s).cfg₂ := by
  intro m hm
  rcases propSimStep_cases_steps₂ cnf₂ φ st s with ⟨hst, _⟩ | ⟨step, hst, hcfg⟩
  · rw [hst] at hm; exact Or.inl hm
  · rw [hst, mem_resConfigTrace_append] at hm
    rcases hm with hm1 | hm2
    · exact Or.inl hm1
    · rw [← hrun] at hm2
      simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm2
      rcases hm2 with rfl | rfl
      · exact Or.inl (hrun ▸ resConfigRun_mem_trace [] st.steps₂)
      · exact Or.inr hcfg.symm

private theorem propSimStep_cfg1 {N M : Nat} {cnf₁ : CNF N} {cnf₂ : CNF M}
    (φ : Lit N → Lit M)
    (hax : ∀ A ∈ cnf₁,
      (∃ w : Fin M, { var := w, sign := true } ∈ A.map φ ∧
        { var := w, sign := false } ∈ A.map φ) ∨
      ∃ B ∈ cnf₂, ∀ l ∈ B, l ∈ A.map φ)
    (cfg₁ : List (Clause N)) (st : PropSimState N M) (s : ResConfigStep N)
    (hst : st.cfg₁ = cfg₁) (hlen : st.reps.length = st.cfg₁.length)
    (hs_val : s.isValid cnf₁ cfg₁ = true) :
    (propSimStep cnf₂ φ st s).cfg₁ = s.next cfg₁ := by
  have hs_val' : s.isValid cnf₁ st.cfg₁ = true := hst ▸ hs_val
  cases s with
  | download A =>
      dsimp only [propSimStep, ResConfigStep.next]
      split
      · simp [hst]
      · split
        · simp [hst]
        · split
          · simp [appendClauseOrReuse, hst]; split <;> rfl
          · exfalso
            rename_i htp _ hfind
            have hA : A ∈ cnf₁ := of_decide_eq_true hs_val
            have hnt := findTautPair?_eq_none htp
            rcases hax A hA with ⟨w, ht, hf⟩ | ⟨B₀, hB₀, hsub⟩
            · exact Bool.false_ne_true ((isPropNonTaut_false_of_pair ht hf).symm.trans hnt)
            · have hbad := (List.find?_eq_none.mp hfind) B₀ hB₀
              rw [List.all_eq_true.mpr (fun l hl => decide_eq_true (hsub l hl))] at hbad
              exact absurd rfl hbad
  | resolve v iL iR =>
      dsimp only [ResConfigStep.isValid] at hs_val'
      rcases hL : st.cfg₁[iL]? with _ | cL
      · rw [hL] at hs_val'; cases hs_val'
      · rcases hR : st.cfg₁[iR]? with _ | cR
        · rw [hL, hR] at hs_val'; cases hs_val'
        · have hL_lt := (List.getElem?_eq_some_iff.mp hL).1
          have hR_lt := (List.getElem?_eq_some_iff.mp hR).1
          have hrL : st.reps[iL]? = some (st.reps[iL]'(hlen ▸ hL_lt)) :=
            List.getElem?_eq_some_iff.mpr ⟨hlen ▸ hL_lt, rfl⟩
          have hrR : st.reps[iR]? = some (st.reps[iR]'(hlen ▸ hR_lt)) :=
            List.getElem?_eq_some_iff.mpr ⟨hlen ▸ hR_lt, rfl⟩
          dsimp only [propSimStep, ResConfigStep.next]
          split
          · simp [hst]
          · rw [hrL, hrR]
            cases st.reps[iL]'(hlen ▸ hL_lt) with
            | taut w => dsimp only; split_ifs <;> simp [hst]
            | slot kL =>
                cases st.reps[iR]'(hlen ▸ hR_lt) with
                | taut w => dsimp only; split_ifs <;> simp [hst]
                | slot kR =>
                    dsimp only
                    split_ifs
                    · simp [hst]
                    · simp [hst]
                    · split
                      · simp [hst]
                      · dsimp only [appendClauseOrReuse]; cases findSlotOfClauseSet st.cfg₂ _ <;> simp [hst]
                    · split
                      · simp [hst]
                      · dsimp only [appendClauseOrReuse]; cases findSlotOfClauseSet st.cfg₂ _ <;> simp [hst]
  | erase keep =>
      simp [propSimStep, ResConfigStep.next, hst]

private theorem propSimPlan_spec {N M : Nat} {cnf₁ : CNF N} {cnf₂ : CNF M}
    (φ : Lit N → Lit M)
    (hneg : ∀ l : Lit N, φ (litNeg l) = litNeg (φ l))
    (hax : ∀ A ∈ cnf₁,
      (∃ w : Fin M, { var := w, sign := true } ∈ A.map φ ∧
        { var := w, sign := false } ∈ A.map φ) ∨
      ∃ B ∈ cnf₂, ∀ l ∈ B, l ∈ A.map φ)
    (Bc Bt : Nat)
    (cfg₁ : List (Clause N)) (st : PropSimState N M) (ss : List (ResConfigStep N))
    (hst : st.cfg₁ = cfg₁) (hinv : PropSimInv cnf₂ φ st)
    (hval : resConfigValid cnf₁ cfg₁ ss = true)
    (hBc₀ : resConfigTraceClauseSpace [] st.steps₂ ≤ Bc)
    (hBt₀ : resConfigTraceTotalSpace [] st.steps₂ ≤ Bt)
    (hBc₁ : resConfigTraceClauseSpace cfg₁ ss ≤ Bc)
    (hBt₁ : resConfigTraceTotalSpace cfg₁ ss ≤ Bt) :
    let st' := ss.foldl (propSimStep cnf₂ φ) st
    st'.cfg₁ = resConfigRun cfg₁ ss ∧
    PropSimInv cnf₂ φ st' ∧
    st'.steps₂.length ≤ st.steps₂.length + ss.length ∧
    resConfigTraceClauseSpace [] st'.steps₂ ≤ Bc ∧
    resConfigTraceTotalSpace [] st'.steps₂ ≤ Bt := by
  induction ss generalizing cfg₁ st with
  | nil =>
      exact ⟨hst, hinv, Nat.le_add_right _ _, hBc₀, hBt₀⟩
  | cons s ss ih =>
      simp only [resConfigValid, Bool.and_eq_true] at hval
      have hs_val : s.isValid cnf₁ cfg₁ = true := hval.1
      have hss_val : resConfigValid cnf₁ (s.next cfg₁) ss = true := hval.2
      have hinv1 := propSimInv_step hneg hax hinv (hst ▸ hs_val)
      have hcfg1 := propSimStep_cfg1 φ hax cfg₁ st s hst hinv.hlen hs_val
      have hm1 := propSimInv_metrics hinv1
      have hmem_s : s.next cfg₁ ∈ resConfigTrace cfg₁ (s :: ss) := by
        simp only [resConfigTrace, List.mem_cons]
        exact Or.inr (resConfigTrace_self (s.next cfg₁) ss)
      have hBc_next : cfgResClauseSpace (s.next cfg₁) ≤ Bc :=
        Nat.le_trans (cfgResClauseSpace_le_of_trace_le hmem_s hBc₁) (Nat.le_refl _)
      have hBt_next : cfgResTotalSpace (s.next cfg₁) ≤ Bt :=
        Nat.le_trans (cfgResTotalSpace_le_of_trace_le hmem_s hBt₁) (Nat.le_refl _)
      have hBc1' : resConfigTraceClauseSpace [] (propSimStep cnf₂ φ st s).steps₂ ≤ Bc := by
        refine resConfigTraceClauseSpace_le _ _ _ fun m hm => ?_
        rcases propSimPlan_step_trace cnf₂ φ st s hinv.run₂ m hm with hm0 | rfl
        · exact cfgResClauseSpace_le_of_trace_le hm0 hBc₀
        · exact Nat.le_trans hm1.1 (hcfg1 ▸ hBc_next)
      have hBt1' : resConfigTraceTotalSpace [] (propSimStep cnf₂ φ st s).steps₂ ≤ Bt := by
        refine resConfigTraceTotalSpace_le _ _ _ fun m hm => ?_
        rcases propSimPlan_step_trace cnf₂ φ st s hinv.run₂ m hm with hm0 | rfl
        · exact cfgResTotalSpace_le_of_trace_le hm0 hBt₀
        · exact Nat.le_trans hm1.2 (hcfg1 ▸ hBt_next)
      have hBc_ss : resConfigTraceClauseSpace (s.next cfg₁) ss ≤ Bc :=
        resConfigTraceClauseSpace_le _ _ _ fun m hm =>
          cfgResClauseSpace_le_of_trace_le (by simp [resConfigTrace, hm]) hBc₁
      have hBt_ss : resConfigTraceTotalSpace (s.next cfg₁) ss ≤ Bt :=
        resConfigTraceTotalSpace_le _ _ _ fun m hm =>
          cfgResTotalSpace_le_of_trace_le (by simp [resConfigTrace, hm]) hBt₁
      rcases ih (s.next cfg₁) (propSimStep cnf₂ φ st s) hcfg1 hinv1 hss_val hBc1' hBt1' hBc_ss hBt_ss with
        ⟨hr, hi, hl, hbc, hbt⟩
      refine ⟨hr, hi, ?_, hbc, hbt⟩
      have hlen1 := propSimPlan_step_len_le cnf₂ φ st s
      dsimp only [List.foldl_cons, List.length_cons]
      omega

private theorem propSimPlan_varSpace_spec {N M : Nat} {cnf₁ : CNF N} {cnf₂ : CNF M}
    (φ : Lit N → Lit M)
    (hneg : ∀ l : Lit N, φ (litNeg l) = litNeg (φ l))
    (hax : ∀ A ∈ cnf₁,
      (∃ w : Fin M, { var := w, sign := true } ∈ A.map φ ∧
        { var := w, sign := false } ∈ A.map φ) ∨
      ∃ B ∈ cnf₂, ∀ l ∈ B, l ∈ A.map φ)
    (vmap : Fin N → Fin M) (hvmap : ∀ l : Lit N, (φ l).var = vmap l.var)
    (Bv : Nat) (cfg₁ : List (Clause N)) (st : PropSimState N M) (ss : List (ResConfigStep N))
    (hst : st.cfg₁ = cfg₁) (hinv : PropSimInv cnf₂ φ st)
    (hval : resConfigValid cnf₁ cfg₁ ss = true)
    (hBv₀ : resConfigTraceVarSpace [] st.steps₂ ≤ Bv)
    (hBv₁ : resConfigTraceVarSpace cfg₁ ss ≤ Bv) :
    resConfigTraceVarSpace [] (ss.foldl (propSimStep cnf₂ φ) st).steps₂ ≤ Bv := by
  induction ss generalizing cfg₁ st with
  | nil => exact hBv₀
  | cons s ss ih =>
      simp only [resConfigValid, Bool.and_eq_true] at hval
      have hs_val : s.isValid cnf₁ cfg₁ = true := hval.1
      have hss_val : resConfigValid cnf₁ (s.next cfg₁) ss = true := hval.2
      have hinv1 := propSimInv_step hneg hax hinv (hst ▸ hs_val)
      have hcfg1 := propSimStep_cfg1 φ hax cfg₁ st s hst hinv.hlen hs_val
      have hmem_s : s.next cfg₁ ∈ resConfigTrace cfg₁ (s :: ss) := by
        simp only [resConfigTrace, List.mem_cons]
        exact Or.inr (resConfigTrace_self (s.next cfg₁) ss)
      have hBv_next : cfgResVarSpace (s.next cfg₁) ≤ Bv :=
        cfgResVarSpace_le_of_trace_le hmem_s hBv₁
      have hBv1' : resConfigTraceVarSpace [] (propSimStep cnf₂ φ st s).steps₂ ≤ Bv := by
        refine resConfigTraceVarSpace_le _ _ _ fun m hm => ?_
        rcases propSimPlan_step_trace cnf₂ φ st s hinv.run₂ m hm with hm0 | rfl
        · exact cfgResVarSpace_le_of_trace_le hm0 hBv₀
        · exact Nat.le_trans (propSimInv_varSpace hinv1 vmap hvmap) (hcfg1 ▸ hBv_next)
      have hBv_ss : resConfigTraceVarSpace (s.next cfg₁) ss ≤ Bv :=
        resConfigTraceVarSpace_le _ _ _ fun m hm =>
          cfgResVarSpace_le_of_trace_le (by simp [resConfigTrace, hm]) hBv₁
      exact ih (s.next cfg₁) (propSimStep cnf₂ φ st s) hcfg1 hinv1 hss_val hBv1' hBv_ss

/-- Generic subsumption and tautology-collapsing simulation between propositional
blackboard resolution refutations under an arbitrary literal map `φ : Lit N → Lit M`
preserving negation and mapping each axiom either to a tautology or a superset of an
axiom of `cnf₂`. Preserves `clauseSpace`, `totalSpace`, and `length`. -/
theorem propSubstSim {N M : Nat} {cnf₁ : CNF N} {cnf₂ : CNF M}
    (φ : Lit N → Lit M)
    (hneg : ∀ l : Lit N, φ (litNeg l) = litNeg (φ l))
    (hax : ∀ A ∈ cnf₁,
      (∃ w : Fin M, { var := w, sign := true } ∈ A.map φ ∧
        { var := w, sign := false } ∈ A.map φ) ∨
      ∃ B ∈ cnf₂, ∀ l ∈ B, l ∈ A.map φ)
    (π : ResConfigProof cnf₁) :
    ∃ (π2 : ResConfigProof cnf₂),
      π2.clauseSpace ≤ π.clauseSpace ∧
      π2.totalSpace ≤ π.totalSpace ∧
      π2.length ≤ π.length := by
  let init : PropSimState N M := ⟨[], [], [], []⟩
  have hinv0 : PropSimInv cnf₂ φ init :=
    ⟨rfl, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  have hBc0 : resConfigTraceClauseSpace [] init.steps₂ ≤ π.clauseSpace := by
    simp [init, resConfigTraceClauseSpace, resConfigTrace, cfgResClauseSpace]
  have hBt0 : resConfigTraceTotalSpace [] init.steps₂ ≤ π.totalSpace := by
    simp [init, resConfigTraceTotalSpace, resConfigTrace, cfgResTotalSpace]
  have hspec := propSimPlan_spec φ hneg hax π.clauseSpace π.totalSpace [] init π.steps
    rfl hinv0 π.valid hBc0 hBt0 (Nat.le_refl _) (Nat.le_refl _)
  rcases hspec with ⟨hrun1, hinv', hlen, hcs, htot⟩
  have hrunF : (propSimPlan cnf₂ φ π.steps).cfg₁ = resConfigRun [] π.steps := hrun1
  have hinvF : PropSimInv cnf₂ φ (propSimPlan cnf₂ φ π.steps) := hinv'
  have hlenF : (propSimPlan cnf₂ φ π.steps).steps₂.length ≤ π.steps.length := by
    simpa [propSimPlan, init] using hlen
  have hnil : [] ∈ (propSimPlan cnf₂ φ π.steps).cfg₂ := by
    have hm1 : [] ∈ (propSimPlan cnf₂ φ π.steps).cfg₁ := hrunF ▸ π.derives_nil
    rcases List.getElem_of_mem hm1 with ⟨i, hi, heq⟩
    cases hr : (propSimPlan cnf₂ φ π.steps).reps[i]'(hinvF.hlen ▸ hi) with
    | taut w =>
        have hbad := hinvF.hslots i hi; rw [hr, heq] at hbad; simp at hbad
    | slot k =>
        have hok := hinvF.hslots i hi; rw [hr, heq] at hok
        rcases hok with ⟨hk, hsub⟩
        have hnil2 : (propSimPlan cnf₂ φ π.steps).cfg₂[k]'hk = [] := by
          cases hq : (propSimPlan cnf₂ φ π.steps).cfg₂[k]'hk with
          | nil => rfl
          | cons l ls =>
              have hmem := hsub l (by simp [hq])
              simp only [List.map_nil, List.not_mem_nil] at hmem
        exact hnil2 ▸ List.getElem_mem hk
  refine ⟨⟨(propSimPlan cnf₂ φ π.steps).steps₂, hinvF.val₂, hinvF.run₂ ▸ hnil⟩,
    hcs, htot, hlenF⟩

/-- Variable-space strengthening of `propSubstSim` whenever `φ` factors through a variable
map `vmap : Fin N → Fin M`. -/
theorem propSubstSim_varSpace {N M : Nat} {cnf₁ : CNF N} {cnf₂ : CNF M}
    (φ : Lit N → Lit M)
    (hneg : ∀ l : Lit N, φ (litNeg l) = litNeg (φ l))
    (hax : ∀ A ∈ cnf₁,
      (∃ w : Fin M, { var := w, sign := true } ∈ A.map φ ∧
        { var := w, sign := false } ∈ A.map φ) ∨
      ∃ B ∈ cnf₂, ∀ l ∈ B, l ∈ A.map φ)
    (vmap : Fin N → Fin M) (hvmap : ∀ l : Lit N, (φ l).var = vmap l.var)
    (π : ResConfigProof cnf₁) :
    ∃ (π2 : ResConfigProof cnf₂),
      π2.clauseSpace ≤ π.clauseSpace ∧
      π2.totalSpace ≤ π.totalSpace ∧
      π2.varSpace ≤ π.varSpace ∧
      π2.length ≤ π.length := by
  let init : PropSimState N M := ⟨[], [], [], []⟩
  have hinv0 : PropSimInv cnf₂ φ init :=
    ⟨rfl, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  have hBc0 : resConfigTraceClauseSpace [] init.steps₂ ≤ π.clauseSpace := by
    simp [init, resConfigTraceClauseSpace, resConfigTrace, cfgResClauseSpace]
  have hBt0 : resConfigTraceTotalSpace [] init.steps₂ ≤ π.totalSpace := by
    simp [init, resConfigTraceTotalSpace, resConfigTrace, cfgResTotalSpace]
  have hBv0 : resConfigTraceVarSpace [] init.steps₂ ≤ π.varSpace := by
    simp [init, resConfigTraceVarSpace, resConfigTrace, cfgResVarSpace, cfgVarSet]
  have hspec := propSimPlan_spec φ hneg hax π.clauseSpace π.totalSpace [] init π.steps
    rfl hinv0 π.valid hBc0 hBt0 (Nat.le_refl _) (Nat.le_refl _)
  have hvs := propSimPlan_varSpace_spec φ hneg hax vmap hvmap π.varSpace [] init π.steps
    rfl hinv0 π.valid hBv0 (Nat.le_refl _)
  rcases hspec with ⟨hrun1, hinv', hlen, hcs, htot⟩
  have hrunF : (propSimPlan cnf₂ φ π.steps).cfg₁ = resConfigRun [] π.steps := hrun1
  have hinvF : PropSimInv cnf₂ φ (propSimPlan cnf₂ φ π.steps) := hinv'
  have hlenF : (propSimPlan cnf₂ φ π.steps).steps₂.length ≤ π.steps.length := by
    simpa [propSimPlan, init] using hlen
  have hnil : [] ∈ (propSimPlan cnf₂ φ π.steps).cfg₂ := by
    have hm1 : [] ∈ (propSimPlan cnf₂ φ π.steps).cfg₁ := hrunF ▸ π.derives_nil
    rcases List.getElem_of_mem hm1 with ⟨i, hi, heq⟩
    cases hr : (propSimPlan cnf₂ φ π.steps).reps[i]'(hinvF.hlen ▸ hi) with
    | taut w =>
        have hbad := hinvF.hslots i hi; rw [hr, heq] at hbad; simp at hbad
    | slot k =>
        have hok := hinvF.hslots i hi; rw [hr, heq] at hok
        rcases hok with ⟨hk, hsub⟩
        have hnil2 : (propSimPlan cnf₂ φ π.steps).cfg₂[k]'hk = [] := by
          cases hq : (propSimPlan cnf₂ φ π.steps).cfg₂[k]'hk with
          | nil => rfl
          | cons l ls =>
              have hmem := hsub l (by simp [hq])
              simp only [List.map_nil, List.not_mem_nil] at hmem
        exact hnil2 ▸ List.getElem_mem hk
  refine ⟨⟨(propSimPlan cnf₂ φ π.steps).steps₂, hinvF.val₂, hinvF.run₂ ▸ hnil⟩,
    hcs, htot, hvs, hlenF⟩

private theorem propSimStep_nonTaut_id {m : Nat} {cnf₂ : CNF m}
    (hcnf₂ : ∀ B ∈ cnf₂, isPropNonTaut B = true)
    (st : PropSimState m m) (hnt : ∀ c ∈ st.cfg₂, isPropNonTaut c = true)
    (s : ResConfigStep m) :
    ∀ c ∈ (propSimStep cnf₂ id st s).cfg₂, isPropNonTaut c = true := by
  have happ : ∀ (c₁ : Clause m) (step : ResConfigStep m) (c₂ : Clause m),
      isPropNonTaut c₂ = true →
      ∀ c ∈ (appendClauseOrReuse st c₁ step c₂).cfg₂, isPropNonTaut c = true := by
    intro c₁ step c₂ hc₂ c hc
    dsimp only [appendClauseOrReuse] at hc
    split at hc
    · exact hnt c hc
    · simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hnt c hc
      · exact hc₂
  cases s with
  | download A =>
      dsimp only [propSimStep]
      split
      · exact hnt
      · split
        · exact hnt
        · split
          · rename_i hfind
            exact happ A (.download _) _ (hcnf₂ _ (List.mem_of_find?_eq_some hfind))
          · exact hnt
  | resolve v iL iR =>
      dsimp only [propSimStep]
      repeat (first
        | exact hnt
        | (rename_i htp; exact happ _ _ _ (findTautPair?_eq_none htp))
        | split
        | split_ifs)
  | erase keep =>
      intro c hc
      dsimp only [propSimStep] at hc
      rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
      by_cases hk : k < st.cfg₂.length
      · have : st.cfg₂.getD k [] = st.cfg₂[k]'hk := by
          simp [List.getD_eq_getElem?_getD, hk]
        exact this ▸ hnt _ (List.getElem_mem hk)
      · have : st.cfg₂.getD k [] = [] := by
          simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp hk]
        rw [this]
        simp [isPropNonTaut]

private theorem isNonTaut_clauseToQClause {m : Nat} (c : Clause m) :
    isNonTaut (clauseToQClause c) = isPropNonTaut c := by
  have hl : ∀ l₁ l₂ : Lit m, litToQLit l₁ = litToQLit l₂ → l₁ = l₂ := by
    intro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
    simp only [litToQLit, QLit.mk.injEq] at h
    exact congrArg₂ Lit.mk (Fin.ext h.1) h.2
  dsimp only [isNonTaut, isTautology, isPropNonTaut]
  congr 1
  simp only [clauseToQClause, List.any_map]
  congr 1
  funext l
  change decide (({ var := (litToQLit l).var, sign := !(litToQLit l).sign } : QLit) ∈
      clauseToQClause c) = decide (litNeg l ∈ c)
  have hneg : ({ var := (litToQLit l).var, sign := !(litToQLit l).sign } : QLit) =
      litToQLit (litNeg l) := rfl
  rw [hneg, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  simp only [clauseToQClause, List.mem_map]
  exact ⟨fun ⟨x, hx, hxq⟩ => (hl x (litNeg l) hxq) ▸ hx, fun h => ⟨litNeg l, h, rfl⟩⟩

private theorem clauseToQClause_exactResolvent {m : Nat} (cL cR : Clause m) (v : Fin m) :
    clauseToQClause (exactResolvent cL cR v) =
      exactQResolvent (clauseToQClause cL) (clauseToQClause cR) v.val := by
  have hl_inj : Function.Injective (litToQLit (n := m)) := by
    intro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
    simp only [litToQLit, QLit.mk.injEq] at h
    exact congrArg₂ Lit.mk (Fin.ext h.1) h.2
  have hmemBool : ∀ (y : Lit m) (ys : List (Lit m)), memBool y ys = true ↔ y ∈ ys := by
    intro y ys; simp [memBool, List.any_eq_true]
  have hdedup : ∀ xs : List (Lit m),
      clauseToQClause (dedupLits xs) = dedupQLits (clauseToQClause xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
        dsimp only [clauseToQClause] at ih ⊢
        rw [dedupLits, List.map_cons, dedupQLits]
        have hmem_iff : litToQLit y ∈ dedupQLits (List.map litToQLit ys) ↔ y ∈ ys := by
          rw [mem_dedupQLits]; simp [List.mem_map, hl_inj.eq_iff]
        by_cases hy : y ∈ ys
        · have h1 : memBool y ys = true := (hmemBool y ys).mpr hy
          have h2 : decide (litToQLit y ∈ dedupQLits (List.map litToQLit ys)) = true :=
            decide_eq_true (hmem_iff.mpr hy)
          rw [h1, h2]; simp only [↓reduceIte]; exact ih
        · have h1 : memBool y ys = false := Bool.eq_false_iff.mpr fun h => hy ((hmemBool y ys).mp h)
          have h2 : decide (litToQLit y ∈ dedupQLits (List.map litToQLit ys)) = false :=
            decide_eq_false fun h => hy (hmem_iff.mp h)
          rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
  have hmap_flt : ∀ (xs : List (Lit m)) (p : Lit m → Bool) (q : QLit → Bool),
      (∀ a : Lit m, p a = q (litToQLit a)) →
      (xs.filter p).map litToQLit = (xs.map litToQLit).filter q := by
    intro xs p q hpq
    induction xs with
    | nil => rfl
    | cons a as iha =>
        simp only [List.filter_cons, List.map_cons, hpq a]
        cases q (litToQLit a) <;> simp [iha]
  dsimp only [exactResolvent, exactQResolvent]
  rw [hdedup]
  congr 1
  dsimp only [clauseToQClause]
  rw [List.map_append]
  congr 1
  · exact hmap_flt cL _ _ fun a => by
      simp only [ne_eq, decide_eq_decide]
      exact ⟨fun h heq => h (hl_inj heq), fun h heq => h (congrArg litToQLit heq)⟩
  · exact hmap_flt cR _ _ fun a => by
      simp only [ne_eq, decide_eq_decide]
      exact ⟨fun h heq => h (hl_inj heq), fun h heq => h (congrArg litToQLit heq)⟩

private def resStepToQResStep {m : Nat} : ResConfigStep m → QResSpaceStep
  | .download c => .download (clauseToQClause c)
  | .resolve v iL iR => .resolve v.val iL iR
  | .erase keep => .erase keep

private theorem qResSpace_of_cleanRes {m : Nat} {cnf : CNF m} (π : ResConfigProof cnf)
    (hcnf : ∀ B ∈ cnf, isPropNonTaut B = true)
    (htrace_nt : ∀ cfg ∈ resConfigTrace [] π.steps, ∀ c ∈ cfg, isPropNonTaut c = true) :
    ∃ πq : QResSpaceProof (embedExistentialCNF cnf),
      πq.clauseSpace ≤ π.clauseSpace ∧
      πq.totalSpace ≤ π.totalSpace ∧
      πq.varSpace ≤ π.varSpace ∧
      πq.length = π.length := by
  have hsteps_sim : ∀ (cfg : List (Clause m)) (ss : List (ResConfigStep m)),
      resConfigValid cnf cfg ss = true →
      (∀ cfg' ∈ resConfigTrace cfg ss, ∀ c ∈ cfg', isPropNonTaut c = true) →
      qResSpaceValid false (embedExistentialCNF cnf) (cfg.map clauseToQClause)
        (ss.map resStepToQResStep) = true ∧
      qResSpaceRun (cfg.map clauseToQClause) (ss.map resStepToQResStep) =
        (resConfigRun cfg ss).map clauseToQClause ∧
      qResSpaceTrace (cfg.map clauseToQClause) (ss.map resStepToQResStep) =
        (resConfigTrace cfg ss).map (List.map clauseToQClause) := by
    intro cfg ss hval hnt
    induction ss generalizing cfg with
    | nil => simp [qResSpaceValid, qResSpaceRun, qResSpaceTrace, resConfigRun, resConfigTrace]
    | cons s ss ih =>
        simp only [resConfigValid, Bool.and_eq_true] at hval
        have hs_val : s.isValid cnf cfg = true := hval.1
        have hss_val : resConfigValid cnf (s.next cfg) ss = true := hval.2
        have hnt_next : ∀ cfg' ∈ resConfigTrace (s.next cfg) ss, ∀ c ∈ cfg', isPropNonTaut c = true :=
          fun cfg' hcfg' => hnt cfg' (by simp [resConfigTrace, hcfg'])
        have hnt_s : ∀ c ∈ s.next cfg, isPropNonTaut c = true :=
          hnt (s.next cfg) (by simp only [resConfigTrace, List.mem_cons]; exact Or.inr (resConfigTrace_self _ _))
        have hqs_val : (resStepToQResStep s).isValid false (embedExistentialCNF cnf)
            (cfg.map clauseToQClause) = true := by
          cases s with
          | download c =>
              have hc : c ∈ cnf := of_decide_eq_true hs_val
              simp only [resStepToQResStep, QResSpaceStep.isValid, embedExistentialCNF, Bool.and_eq_true]
              exact ⟨decide_eq_true (List.mem_map_of_mem hc), (isNonTaut_clauseToQClause c).trans (hcnf c hc)⟩
          | resolve v iL iR =>
              dsimp only [ResConfigStep.isValid] at hs_val
              rcases hL : cfg[iL]? with _ | cL
              · rw [hL] at hs_val; cases hs_val
              · rcases hR : cfg[iR]? with _ | cR
                · rw [hL, hR] at hs_val; cases hs_val
                · rw [hL, hR, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs_val
                  let qcfg := cfg.map clauseToQClause
                  have hqL : qcfg[iL]? = some (clauseToQClause cL) := by
                    simp [qcfg, List.getElem?_map, hL]
                  have hqR : qcfg[iR]? = some (clauseToQClause cR) := by
                    simp [qcfg, List.getElem?_map, hR]
                  have hcL_eq : cfg.getD iL [] = cL := by simp [List.getD_eq_getElem?_getD, hL]
                  have hcR_eq : cfg.getD iR [] = cR := by simp [List.getD_eq_getElem?_getD, hR]
                  have hnt_out : isNonTaut
                      (exactQResolvent (clauseToQClause cL) (clauseToQClause cR) v.val) = true := by
                    rw [← clauseToQClause_exactResolvent, isNonTaut_clauseToQClause, ← hcL_eq, ← hcR_eq]
                    exact hnt_s _ (by simp [ResConfigStep.next])
                  have hqnt : quantOf (embedExistentialPrefix m) v.val = some .exist := by
                    rw [quantOf_embedExistentialPrefix]; simp [v.isLt]
                  simp only [resStepToQResStep, QResSpaceStep.isValid, embedExistentialCNF,
                    hqnt, beq_self_eq_true, List.getElem?_map, hL, hR, Option.map_some,
                    Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨⟨⟨rfl, List.mem_map_of_mem hs_val.1⟩, List.mem_map_of_mem hs_val.2⟩, hnt_out⟩
          | erase keep =>
              simp only [ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs_val
              simp only [resStepToQResStep, QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true, List.length_map]
              exact hs_val
        have hqnext : (resStepToQResStep s).next (cfg.map clauseToQClause) =
            (s.next cfg).map clauseToQClause := by
          cases s with
          | download c => simp [resStepToQResStep, QResSpaceStep.next, ResConfigStep.next]
          | resolve v iL iR =>
              simp only [resStepToQResStep, QResSpaceStep.next, ResConfigStep.next, List.map_append,
                List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_map]
              congr 1; congr 1
              have hnil_cl : ([] : QClause) = clauseToQClause ([] : Clause m) := rfl
              cases cfg[iL]? <;> cases cfg[iR]? <;>
                simp [Option.getD, clauseToQClause_exactResolvent, hnil_cl]
          | erase keep =>
              simp only [resStepToQResStep, QResSpaceStep.next, ResConfigStep.next, List.map_map]
              congr 1; funext i
              simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map]
              cases cfg[i]? <;> rfl
        rcases ih (s.next cfg) hss_val hnt_next with ⟨hval_tl, hrun_tl, htr_tl⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map_cons, qResSpaceValid, Bool.and_eq_true]
          exact ⟨hs_val ▸ hqs_val, hqnext ▸ hval_tl⟩
        · simp only [List.map_cons, qResSpaceRun, hqnext]
          exact hrun_tl
        · simp only [List.map_cons, qResSpaceTrace, hqnext, htr_tl, resConfigTrace]
  rcases hsteps_sim [] π.steps π.valid htrace_nt with ⟨hqval, hqrun, hqtr⟩
  have hnil : [] ∈ qResSpaceRun [] (π.steps.map resStepToQResStep) := by
    have hrun0 : qResSpaceRun [] (π.steps.map resStepToQResStep) =
        (resConfigRun [] π.steps).map clauseToQClause := by simpa using hqrun
    rw [hrun0]
    exact List.mem_map.mpr ⟨[], π.derives_nil, rfl⟩
  let πq : QResSpaceProof (embedExistentialCNF cnf) :=
    ⟨π.steps.map resStepToQResStep, by simpa using hqval, hnil⟩
  have htr0 : qResSpaceTrace [] πq.steps = (resConfigTrace [] π.steps).map (List.map clauseToQClause) := hqtr
  have hinj_ql : Function.Injective (litToQLit (n := m)) := by
    intro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
    simp only [litToQLit, QLit.mk.injEq] at h
    exact congrArg₂ Lit.mk (Fin.ext h.1) h.2
  have hcs_eq : ∀ cfg : List (Clause m),
      qCfgClauseSpace (cfg.map clauseToQClause) ≤ cfgResClauseSpace cfg := by
    intro cfg
    dsimp only [qCfgClauseSpace, cfgResClauseSpace]
    let f : Finset (Lit m) → Finset QLit := Finset.image litToQLit
    have hsub : ((cfg.map clauseToQClause).map qClauseSet).toFinset ⊆
        ((cfg.map clauseSet).toFinset).image f := by
      intro s hs
      rw [List.mem_toFinset, List.mem_map] at hs
      rcases hs with ⟨qc, hqc, rfl⟩
      rcases List.mem_map.mp hqc with ⟨c, hc, rfl⟩
      refine Finset.mem_image.mpr ⟨clauseSet c, List.mem_toFinset.mpr (List.mem_map_of_mem hc), ?_⟩
      ext ql; simp [f, mem_clauseSet, mem_qClauseSet, clauseToQClause]
    exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have htot_eq : ∀ cfg : List (Clause m),
      qCfgTotalSpace (cfg.map clauseToQClause) ≤ cfgResTotalSpace cfg := by
    intro cfg
    dsimp only [qCfgTotalSpace, cfgResTotalSpace]
    let f : Finset (Lit m) → Finset QLit := Finset.image litToQLit
    have heq : ((cfg.map clauseToQClause).map qClauseSet).toFinset =
        ((cfg.map clauseSet).toFinset).image f := by
      ext s
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨qc, ⟨c, hc, rfl⟩, rfl⟩
        refine ⟨clauseSet c, ⟨c, hc, rfl⟩, ?_⟩
        ext ql; simp [f, mem_clauseSet, mem_qClauseSet, clauseToQClause]
      · rintro ⟨s₀, ⟨c, hc, rfl⟩, rfl⟩
        refine ⟨clauseToQClause c, ⟨c, hc, rfl⟩, ?_⟩
        ext ql; simp [f, mem_clauseSet, mem_qClauseSet, clauseToQClause]
    rw [heq]
    refine Nat.le_trans (sum_image_card_le f Finset.card _) ?_
    exact Finset.sum_le_sum fun s _ => Finset.card_image_le
  have hvs_eq : ∀ cfg : List (Clause m),
      qCfgVarSpace (cfg.map clauseToQClause) ≤ cfgResVarSpace cfg := by
    intro cfg
    dsimp only [qCfgVarSpace, cfgResVarSpace]
    have hsub : qCfgVarSet (cfg.map clauseToQClause) ⊆ (cfgVarSet cfg).image Fin.val := by
      intro v hv
      rw [mem_qCfgVarSet_iff] at hv
      rcases hv with ⟨qc, hqc, l, hl, rfl⟩
      rcases List.mem_map.mp hqc with ⟨c, hc, rfl⟩
      rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
      exact Finset.mem_image.mpr ⟨l₀.var, mem_cfgVarSet_iff.mpr ⟨c, hc, l₀, hl₀, rfl⟩, rfl⟩
    exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
  refine ⟨πq, ?_, ?_, ?_, ?_⟩
  · refine qResSpaceTraceClauseSpace_le _ _ _ fun cfg' hcfg' => ?_
    rw [htr0, List.mem_map] at hcfg'
    rcases hcfg' with ⟨cfg, hcfg, rfl⟩
    exact Nat.le_trans (hcs_eq cfg) (cfgResClauseSpace_le_resConfig_clauseSpace π hcfg)
  · refine qResSpaceTraceTotalSpace_le _ _ _ fun cfg' hcfg' => ?_
    rw [htr0, List.mem_map] at hcfg'
    rcases hcfg' with ⟨cfg, hcfg, rfl⟩
    exact Nat.le_trans (htot_eq cfg) (cfgResTotalSpace_le_resConfig_totalSpace π hcfg)
  · refine qResSpaceTraceVarSpace_le _ _ _ fun cfg' hcfg' => ?_
    rw [htr0, List.mem_map] at hcfg'
    rcases hcfg' with ⟨cfg, hcfg, rfl⟩
    exact Nat.le_trans (hvs_eq cfg) (cfgResVarSpace_le_resConfig_varSpace π hcfg)
  · simp [πq, QResSpaceProof.length, ResConfigProof.length]

/-- Every propositional blackboard resolution refutation `π : ResConfigProof cnf` embeds
into `QResSpaceProof (embedExistentialCNF cnf)` preserving `clauseSpace`, `totalSpace`,
`varSpace`, and `length`. -/
theorem resConfig_to_qResSpace_existential {m : Nat} {cnf : CNF m} (π : ResConfigProof cnf) :
    ∃ πq : QResSpaceProof (embedExistentialCNF cnf),
      πq.clauseSpace ≤ π.clauseSpace ∧
      πq.totalSpace ≤ π.totalSpace ∧
      πq.varSpace ≤ π.varSpace ∧
      πq.length ≤ π.length := by
  let cnfNT : CNF m := cnf.filter isPropNonTaut
  let init : PropSimState m m := ⟨[], [], [], []⟩
  have hinv0 : PropSimInv cnfNT id init :=
    ⟨rfl, rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
      fun _ _ hi => False.elim (Nat.not_lt_zero _ hi),
      fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  have hax : ∀ A ∈ cnf,
      (∃ w : Fin m, { var := w, sign := true } ∈ A.map id ∧
        { var := w, sign := false } ∈ A.map id) ∨
      ∃ B ∈ cnfNT, ∀ l ∈ B, l ∈ A.map id := by
    intro A hA
    by_cases hnt : isPropNonTaut A = true
    · exact Or.inr ⟨A, List.mem_filter.mpr ⟨hA, hnt⟩, fun l hl => by simpa using hl⟩
    · have hf : isPropNonTaut A = false := Bool.eq_false_iff.mpr hnt
      rcases isPropNonTaut_eq_false_iff.mp hf with ⟨l, hl, hln⟩
      left
      rcases l with ⟨lv, ls⟩
      cases ls
      · exact ⟨lv, by simpa [litNeg] using hln, by simpa using hl⟩
      · exact ⟨lv, by simpa using hl, by simpa [litNeg] using hln⟩
  have hBc0 : resConfigTraceClauseSpace [] init.steps₂ ≤ π.clauseSpace := by
    simp [init, resConfigTraceClauseSpace, resConfigTrace, cfgResClauseSpace]
  have hBt0 : resConfigTraceTotalSpace [] init.steps₂ ≤ π.totalSpace := by
    simp [init, resConfigTraceTotalSpace, resConfigTrace, cfgResTotalSpace]
  have hBv0 : resConfigTraceVarSpace [] init.steps₂ ≤ π.varSpace := by
    simp [init, resConfigTraceVarSpace, resConfigTrace, cfgResVarSpace, cfgVarSet]
  have hspec := propSimPlan_spec (cnf₂ := cnfNT) id (fun _ => rfl) hax
    π.clauseSpace π.totalSpace [] init π.steps rfl hinv0 π.valid hBc0 hBt0
    (Nat.le_refl _) (Nat.le_refl _)
  have hvs := propSimPlan_varSpace_spec (cnf₂ := cnfNT) id (fun _ => rfl) hax id (fun _ => rfl)
    π.varSpace [] init π.steps rfl hinv0 π.valid hBv0 (Nat.le_refl _)
  rcases hspec with ⟨hrun1, hinv', hlen, hcs, htot⟩
  have hnil : [] ∈ (propSimPlan cnfNT id π.steps).cfg₂ := by
    have hm1 : [] ∈ (propSimPlan cnfNT id π.steps).cfg₁ := hrun1 ▸ π.derives_nil
    rcases List.getElem_of_mem hm1 with ⟨i, hi, heq⟩
    have hsl := hinv'.hslots i hi
    have hinvF : PropSimInv cnfNT id (propSimPlan cnfNT id π.steps) := hinv'
    cases hr : (propSimPlan cnfNT id π.steps).reps[i]'(hinvF.hlen ▸ hi) with
    | taut w =>
        have hbad := hinvF.hslots i hi; rw [hr, heq] at hbad; simp at hbad
    | slot k =>
        have hok := hinvF.hslots i hi; rw [hr, heq] at hok
        rcases hok with ⟨hk, hsub⟩
        have hk0 : (propSimPlan cnfNT id π.steps).cfg₂[k]'hk = [] := by
          cases hq : (propSimPlan cnfNT id π.steps).cfg₂[k]'hk with
          | nil => rfl
          | cons l ls => have := hsub l (by simp [hq]); simp at this
        exact hk0 ▸ List.getElem_mem hk
  let πc : ResConfigProof cnfNT := ⟨(propSimPlan cnfNT id π.steps).steps₂, hinv'.val₂, hinv'.run₂ ▸ hnil⟩
  have hcnfNT_nt : ∀ B ∈ cnfNT, isPropNonTaut B = true := fun B hB => (List.mem_filter.mp hB).2
  have htrace_nt : ∀ cfg ∈ resConfigTrace [] πc.steps, ∀ c ∈ cfg, isPropNonTaut c = true := by
    have hfold_nt : ∀ (ss : List (ResConfigStep m)) (st : PropSimState m m),
        (∀ c ∈ st.cfg₂, isPropNonTaut c = true) →
        st.cfg₂ = resConfigRun [] st.steps₂ →
        ∀ cfg ∈ resConfigTrace [] (ss.foldl (propSimStep cnfNT id) st).steps₂,
          (∀ m' ∈ resConfigTrace [] st.steps₂, ∀ c ∈ m', isPropNonTaut c = true) →
          ∀ c ∈ cfg, isPropNonTaut c = true := by
      intro ss
      induction ss with
      | nil => intro st _ _ cfg hcfg h0; exact h0 cfg hcfg
      | cons s ss ih =>
          intro st hst hrun cfg hcfg h0
          have hst1 := propSimStep_nonTaut_id hcnfNT_nt st hst s
          have hrun1 : (propSimStep cnfNT id st s).cfg₂ =
              resConfigRun [] (propSimStep cnfNT id st s).steps₂ := by
            rcases propSimStep_cases_steps₂ cnfNT id st s with ⟨hst2, hcfg2⟩ | ⟨stp, hst2, hcfg2⟩
            · rw [hst2, hcfg2, hrun]
            · rw [hst2, resConfigRun_append, ← hrun, hcfg2]; rfl
          refine ih (propSimStep cnfNT id st s) hst1 hrun1 cfg hcfg fun m' hm' => ?_
          rcases propSimPlan_step_trace cnfNT id st s hrun m' hm' with hm0 | rfl
          · exact h0 m' hm0
          · exact hst1
    exact fun cfg hcfg => hfold_nt π.steps init (fun _ hc => by simp [init] at hc) rfl cfg hcfg
      (fun m' hm' => by simp only [init, resConfigTrace, List.mem_singleton] at hm'; subst hm'; intro _ h'; cases h')
  rcases qResSpace_of_cleanRes πc hcnfNT_nt htrace_nt with ⟨πq, hqcs, hqtot, hqvs, hqlen⟩
  have hsub_mat : ∀ c ∈ (embedExistentialCNF cnfNT).matrix, c ∈ (embedExistentialCNF cnf).matrix := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨B, hB, rfl⟩
    exact List.mem_map_of_mem (List.mem_filter.mp hB).1
  have hval_lift : ∀ cfg ss, qResSpaceValid false (embedExistentialCNF cnfNT) cfg ss = true →
      qResSpaceValid false (embedExistentialCNF cnf) cfg ss = true := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro h; exact h
    | cons s ss ih =>
        intro h
        simp only [qResSpaceValid, Bool.and_eq_true] at h ⊢
        refine ⟨?_, ih _ h.2⟩
        cases s with
        | download c =>
            simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
            exact ⟨hsub_mat c h.1.1, h.1.2⟩
        | univRed u idx => exact h.1
        | resolve piv iL iR => exact h.1
        | erase keep => exact h.1
  let πq' : QResSpaceProof (embedExistentialCNF cnf) :=
    ⟨πq.steps, hval_lift _ _ πq.valid, πq.derives_nil⟩
  refine ⟨πq', Nat.le_trans hqcs hcs, Nat.le_trans hqtot htot, Nat.le_trans hqvs hvs, ?_⟩
  have hlen_le : πq'.length ≤ πc.length := Nat.le_of_eq hqlen
  exact Nat.le_trans hlen_le (by simpa [πc, ResConfigProof.length, propSimPlan, init] using hlen)

private theorem zero_unsat_mem_nil {cnf : CNF 0} (hu : cnf.Unsatisfiable) : [] ∈ cnf := by
  by_contra hnin
  have hsat : ∃ a : Fin 0 → Bool, CNF.eval cnf a = true := by
    refine ⟨fun i => i.elim0, ?_⟩
    rw [CNF.eval, List.all_eq_true]
    intro c hc
    exfalso
    cases c with
    | nil => exact hnin hc
    | cons l _ => exact l.var.elim0
  rcases hsat with ⟨a, ha⟩
  have hfa := hu a
  rw [ha] at hfa
  cases hfa

private theorem zero_unsat_resConfig {cnf : CNF 0} (hu : cnf.Unsatisfiable) :
    ∃ π : ResConfigProof cnf,
      π.clauseSpace = 1 ∧ π.totalSpace = 0 ∧ π.varSpace = 0 ∧ π.length = 1 := by
  have hnil := zero_unsat_mem_nil hu
  let π : ResConfigProof cnf :=
    ⟨[.download []], by simp [resConfigValid, ResConfigStep.isValid, hnil],
      by simp [resConfigRun, ResConfigStep.next]⟩
  have hcs : π.clauseSpace = 1 := by
    simp [ResConfigProof.clauseSpace, π, resConfigTraceClauseSpace, resConfigTrace,
      resConfigTraceClauseSpace, ResConfigStep.next, cfgResClauseSpace]
  have htot : π.totalSpace = 0 := by
    simp [ResConfigProof.totalSpace, π, resConfigTraceTotalSpace, resConfigTrace,
      ResConfigStep.next, cfgResTotalSpace, clauseSet]
  have hvs : π.varSpace = 0 := by
    simp [ResConfigProof.varSpace, π, resConfigTraceVarSpace, resConfigTrace,
      ResConfigStep.next, cfgResVarSpace, cfgVarSet]
  exact ⟨π, hcs, htot, hvs, rfl⟩

private def qlitToFinLit (m₀ : Nat) (l : QLit) : Lit (m₀ + 1) :=
  if h : l.var < m₀ + 1 then { var := ⟨l.var, h⟩, sign := l.sign }
  else { var := ⟨0, Nat.succ_pos m₀⟩, sign := l.sign }

private def qclauseToFinClause (m₀ : Nat) (c : QClause) : Clause (m₀ + 1) :=
  c.map (qlitToFinLit m₀)

private theorem qclauseToFinClause_roundtrip (m₀ : Nat) (c : Clause (m₀ + 1)) :
    qclauseToFinClause m₀ (clauseToQClause c) = c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [qclauseToFinClause, clauseToQClause]
      rw [List.map_cons, List.map_cons]
      have hl : qlitToFinLit m₀ (litToQLit l) = l := by
        cases l with
        | mk v s => simp [qlitToFinLit, litToQLit, v.isLt]
      exact congrArg₂ List.cons hl ih

private theorem qclauseToFinClause_exactResolvent (m₀ : Nat) (cL cR : QClause) (piv : Nat)
    (hpiv : piv < m₀ + 1)
    (hL : ∀ l ∈ cL, l.var < m₀ + 1) (hR : ∀ l ∈ cR, l.var < m₀ + 1) :
    qclauseToFinClause m₀ (exactQResolvent cL cR piv) =
      exactResolvent (qclauseToFinClause m₀ cL) (qclauseToFinClause m₀ cR) ⟨piv, hpiv⟩ := by
  have hmemBool : ∀ (x : Lit (m₀ + 1)) (xs : List (Lit (m₀ + 1))),
      memBool x xs = true ↔ x ∈ xs := by
    intro x xs
    induction xs with
    | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
    | cons a as iha =>
        dsimp only [memBool, List.any_cons]
        rw [Bool.or_eq_true, decide_eq_true_eq]
        change x = a ∨ memBool x as = true ↔ x ∈ a :: as
        rw [iha, List.mem_cons]
  have hdedup : ∀ (xs : QClause), (∀ l ∈ xs, l.var < m₀ + 1) →
      qclauseToFinClause m₀ (dedupQLits xs) = dedupLits (qclauseToFinClause m₀ xs) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
        have hy_lt : y.var < m₀ + 1 := hxs y List.mem_cons_self
        have hys_lt : ∀ l ∈ ys, l.var < m₀ + 1 := fun l hl => hxs l (List.mem_cons_of_mem _ hl)
        dsimp only [qclauseToFinClause, List.map_cons, dedupQLits, dedupLits]
        have hmem_iff : qlitToFinLit m₀ y ∈ dedupLits (qclauseToFinClause m₀ ys) ↔ y ∈ ys := by
          rw [mem_dedupLits]
          constructor
          · intro hm
            rcases List.mem_map.mp hm with ⟨z, hz, hz_eq⟩
            have hz_lt := hys_lt z hz
            simp only [qlitToFinLit, hy_lt, hz_lt, ↓reduceDIte] at hz_eq
            cases y; cases z
            simp only [Lit.mk.injEq, Fin.ext_iff] at hz_eq
            rcases hz_eq with ⟨hv, hs⟩; subst hv; subst hs; exact hz
          · intro hy; exact List.mem_map_of_mem hy
        have hmem_ys : qlitToFinLit m₀ y ∈ qclauseToFinClause m₀ ys ↔ y ∈ ys := by
          simpa [mem_dedupLits] using hmem_iff
        dsimp only [qclauseToFinClause] at ih ⊢
        rw [List.map_cons]
        dsimp only [dedupQLits, dedupLits]
        by_cases hy : y ∈ ys
        · have h1 : decide (y ∈ dedupQLits ys) = true := decide_eq_true (mem_dedupQLits.mpr hy)
          have h2 : memBool (qlitToFinLit m₀ y) (List.map (qlitToFinLit m₀) ys) = true :=
            (hmemBool _ _).mpr (hmem_ys.mpr hy)
          rw [h1, h2]; simp only [↓reduceIte]; exact ih hys_lt
        · have h1 : decide (y ∈ dedupQLits ys) = false := decide_eq_false (fun h => hy (mem_dedupQLits.mp h))
          have h2 : memBool (qlitToFinLit m₀ y) (List.map (qlitToFinLit m₀) ys) = false :=
            Bool.eq_false_iff.mpr fun h => hy (hmem_ys.mp ((hmemBool _ _).mp h))
          rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih hys_lt]
  have hout_lt : ∀ l ∈ cL.filter (fun l => decide (l ≠ { var := piv, sign := true })) ++
      cR.filter (fun l => decide (l ≠ { var := piv, sign := false })), l.var < m₀ + 1 := by
    intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact hL l (List.mem_filter.mp h1).1
    · exact hR l (List.mem_filter.mp h2).1
  have hflt : ∀ (xs : QClause) (hxs : ∀ l ∈ xs, l.var < m₀ + 1) (p : QLit → Bool)
      (q : Lit (m₀ + 1) → Bool), (∀ a : QLit, a.var < m₀ + 1 → p a = q (qlitToFinLit m₀ a)) →
      qclauseToFinClause m₀ (xs.filter p) = (qclauseToFinClause m₀ xs).filter q := by
    intro xs hxs p q hpq
    induction xs with
    | nil => rfl
    | cons a as iha =>
        have ha_lt := hxs a List.mem_cons_self
        have has_lt : ∀ l ∈ as, l.var < m₀ + 1 := fun l hl => hxs l (List.mem_cons_of_mem _ hl)
        dsimp only [qclauseToFinClause] at iha ⊢
        simp only [List.filter_cons, List.map_cons, hpq a ha_lt]
        cases q (qlitToFinLit m₀ a) <;> simp [iha has_lt]
  dsimp only [exactQResolvent, exactResolvent]
  rw [hdedup _ hout_lt]
  congr 1
  dsimp only [qclauseToFinClause]
  rw [List.map_append]
  congr 1
  · refine hflt cL hL _ _ fun a ha => ?_
    simp only [decide_eq_decide, qlitToFinLit, ha, ↓reduceDIte]
    cases a; simp only [ne_eq, QLit.mk.injEq, Lit.mk.injEq, Fin.ext_iff]
  · refine hflt cR hR _ _ fun a ha => ?_
    simp only [decide_eq_decide, qlitToFinLit, ha, ↓reduceDIte]
    cases a; simp only [ne_eq, QLit.mk.injEq, Lit.mk.injEq, Fin.ext_iff]

private theorem qResSpaceStep_of_existential {m₀ : Nat} {cnf : CNF (m₀ + 1)}
    (allow : Bool) (cfg : List QClause) (ss : List QResSpaceStep)
    (hcfg : ∀ c ∈ cfg, ∀ l ∈ c, l.var < m₀ + 1)
    (hval : qResSpaceValid allow (embedExistentialCNF cnf) cfg ss = true) :
    ∃ ss' : List (ResConfigStep (m₀ + 1)),
      resConfigValid cnf (cfg.map (qclauseToFinClause m₀)) ss' = true ∧
      resConfigRun (cfg.map (qclauseToFinClause m₀)) ss' =
        (qResSpaceRun cfg ss).map (qclauseToFinClause m₀) ∧
      resConfigTrace (cfg.map (qclauseToFinClause m₀)) ss' =
        (qResSpaceTrace cfg ss).map (List.map (qclauseToFinClause m₀)) ∧
      ss'.length ≤ ss.length := by
  induction ss generalizing cfg with
  | nil =>
      exact ⟨[], rfl, rfl, rfl, Nat.le_refl _⟩
  | cons s ss ih =>
      simp only [qResSpaceValid, Bool.and_eq_true] at hval
      have hs_val := hval.1
      have hss_val := hval.2
      have hcfg_next : ∀ c ∈ s.next cfg, ∀ l ∈ c, l.var < m₀ + 1 := by
        cases s with
        | download c =>
            simp only [QResSpaceStep.isValid, embedExistentialCNF, Bool.and_eq_true,
              decide_eq_true_eq, List.mem_map] at hs_val
            rcases hs_val.1 with ⟨c₀, _, rfl⟩
            intro d hd l hl
            simp only [QResSpaceStep.next, List.mem_append, List.mem_singleton] at hd
            rcases hd with hd | rfl
            · exact hcfg d hd l hl
            · rcases List.mem_map.mp hl with ⟨l₀, _, rfl⟩; exact l₀.var.isLt
        | univRed u idx =>
            dsimp only [QResSpaceStep.isValid] at hs_val
            cases hq : cfg[idx]? with
            | none => rw [hq] at hs_val; cases hs_val
            | some c₀ =>
                rw [hq] at hs_val
                exfalso
                have hu : quantOf (embedExistentialPrefix (m₀ + 1)) u = some .univ :=
                  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs_val).1).1
                exact quantOf_embedExistentialPrefix_ne_univ (m₀ + 1) u hu
        | resolve piv iL iR =>
            dsimp only [QResSpaceStep.isValid] at hs_val
            cases hL : cfg[iL]? with
            | none => rw [hL] at hs_val; cases hs_val
            | some cL =>
                cases hR : cfg[iR]? with
                | none => rw [hL, hR] at hs_val; cases hs_val
                | some cR =>
                    intro d hd l hl
                    simp only [QResSpaceStep.next, List.mem_append, List.mem_singleton] at hd
                    rcases hd with hd | rfl
                    · exact hcfg d hd l hl
                    · have hcL_eq : cfg.getD iL [] = cL := by simp [List.getD_eq_getElem?_getD, hL]
                      have hcR_eq : cfg.getD iR [] = cR := by simp [List.getD_eq_getElem?_getD, hR]
                      rw [hcL_eq, hcR_eq, mem_exactQResolvent] at hl
                      have hcL_mem : cL ∈ cfg := List.mem_of_getElem? hL
                      have hcR_mem : cR ∈ cfg := List.mem_of_getElem? hR
                      rcases hl with ⟨h1, _⟩ | ⟨h2, _⟩
                      · exact hcfg cL hcL_mem l h1
                      · exact hcfg cR hcR_mem l h2
        | erase keep =>
            intro d hd l hl
            dsimp only [QResSpaceStep.next] at hd
            rcases List.mem_map.mp hd with ⟨i, _, rfl⟩
            by_cases hi : i < cfg.length
            · have : cfg.getD i [] = cfg[i]'hi := by simp [List.getD_eq_getElem?_getD, hi]
              exact hcfg _ (this ▸ List.getElem_mem hi) l hl
            · have : cfg.getD i [] = [] := by simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp hi]
              rw [this] at hl; cases hl
      rcases ih (s.next cfg) hcfg_next hss_val with ⟨ss', hval', hrun', htr', hlen'⟩
      cases s with
      | download c =>
          simp only [QResSpaceStep.isValid, embedExistentialCNF, Bool.and_eq_true,
            decide_eq_true_eq, List.mem_map] at hs_val
          rcases hs_val.1 with ⟨c₀, hc₀, rfl⟩
          have hnx : (ResConfigStep.download c₀).next (cfg.map (qclauseToFinClause m₀)) =
              ((QResSpaceStep.download (clauseToQClause c₀)).next cfg).map (qclauseToFinClause m₀) := by
            simp [ResConfigStep.next, QResSpaceStep.next, qclauseToFinClause_roundtrip]
          refine ⟨ResConfigStep.download c₀ :: ss', ?_, ?_, ?_, Nat.succ_le_succ hlen'⟩
          · simp only [resConfigValid, Bool.and_eq_true]; exact ⟨decide_eq_true hc₀, hnx ▸ hval'⟩
          · simp only [resConfigRun, hnx]; exact hrun'
          · simp only [resConfigTrace, qResSpaceTrace, hnx, htr']; rfl
      | univRed u idx =>
          exfalso
          dsimp only [QResSpaceStep.isValid] at hs_val
          cases hq : cfg[idx]? with
          | none => rw [hq] at hs_val; cases hs_val
          | some c₀ =>
              rw [hq] at hs_val
              exact quantOf_embedExistentialPrefix_ne_univ (m₀ + 1) u
                (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs_val).1).1)
      | resolve piv iL iR =>
          dsimp only [QResSpaceStep.isValid] at hs_val
          cases hL : cfg[iL]? with
          | none => rw [hL] at hs_val; cases hs_val
          | some cL =>
              cases hR : cfg[iR]? with
              | none => rw [hL, hR] at hs_val; cases hs_val
              | some cR =>
                  rw [hL, hR] at hs_val
                  have hpiv_lt : piv < m₀ + 1 := by
                    have h1 := ((Bool.and_eq_true_iff.mp
                      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs_val).1).1).1)
                    by_cases hal : allow = true
                    · simp only [hal, ↓reduceIte, decide_eq_true_eq, embedExistentialCNF,
                        embedExistentialPrefix, prefixVars, List.map_map, List.mem_map,
                        List.mem_range] at h1
                      rcases h1 with ⟨k, hk, rfl⟩; exact hk
                    · have h1' : quantOf (embedExistentialPrefix (m₀ + 1)) piv = some .exist := by
                        simpa [Bool.eq_false_iff.mpr hal, embedExistentialCNF] using h1
                      by_contra hge
                      have hnin : piv ∉ prefixVars (embedExistentialPrefix (m₀ + 1)) := by
                        simp only [embedExistentialPrefix, prefixVars, List.map_map, List.mem_map,
                          List.mem_range]
                        rintro ⟨k, hk, rfl⟩; exact hge hk
                      rw [quantOf_eq_none_iff_not_mem.mpr hnin] at h1'; cases h1'
                  have hcL_mem : cL ∈ cfg := List.mem_of_getElem? hL
                  have hcR_mem : cR ∈ cfg := List.mem_of_getElem? hR
                  have hnext_eq : (ResConfigStep.resolve ⟨piv, hpiv_lt⟩ iL iR).next
                      (cfg.map (qclauseToFinClause m₀)) =
                      ((QResSpaceStep.resolve piv iL iR).next cfg).map (qclauseToFinClause m₀) := by
                    simp only [ResConfigStep.next, QResSpaceStep.next, List.map_append, List.map_cons,
                      List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_map, hL, hR]
                    congr 1; congr 1
                    exact (qclauseToFinClause_exactResolvent m₀ cL cR piv hpiv_lt
                      (hcfg cL hcL_mem) (hcfg cR hcR_mem)).symm
                  have hs_res_val : (ResConfigStep.resolve ⟨piv, hpiv_lt⟩ iL iR).isValid cnf
                      (cfg.map (qclauseToFinClause m₀)) = true := by
                    have hlitL : { var := piv, sign := true } ∈ cL :=
                      of_decide_eq_true (Bool.and_eq_true_iff.mp
                        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs_val).1).1).2
                    have hlitR : { var := piv, sign := false } ∈ cR :=
                      of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs_val).1).2
                    simp only [ResConfigStep.isValid, List.getElem?_map, hL, hR, Option.map_some,
                      Bool.and_eq_true, decide_eq_true_eq]
                    exact ⟨by simpa [qclauseToFinClause, qlitToFinLit, hpiv_lt] using
                        List.mem_map_of_mem (f := qlitToFinLit m₀) hlitL,
                      by simpa [qclauseToFinClause, qlitToFinLit, hpiv_lt] using
                        List.mem_map_of_mem (f := qlitToFinLit m₀) hlitR⟩
                  refine ⟨ResConfigStep.resolve ⟨piv, hpiv_lt⟩ iL iR :: ss', ?_, ?_, ?_,
                    Nat.succ_le_succ hlen'⟩
                  · simp only [resConfigValid, Bool.and_eq_true]; exact ⟨hs_res_val, hnext_eq ▸ hval'⟩
                  · simp only [resConfigRun, hnext_eq]; exact hrun'
                  · simp only [resConfigTrace, qResSpaceTrace, hnext_eq, htr']; rfl
      | erase keep =>
          have hs_er_val : (ResConfigStep.erase keep).isValid cnf
              (cfg.map (qclauseToFinClause m₀)) = true := by
            simpa [ResConfigStep.isValid, QResSpaceStep.isValid] using hs_val
          have hnext_eq : (ResConfigStep.erase keep).next (cfg.map (qclauseToFinClause m₀)) =
              ((QResSpaceStep.erase keep).next cfg).map (qclauseToFinClause m₀) := by
            simp only [ResConfigStep.next, QResSpaceStep.next, List.map_map,
              List.getD_eq_getElem?_getD, List.getElem?_map]
            congr 1; funext i; simp only [Function.comp_apply]
            cases hci : cfg[i]? <;> simp [Option.map_none, Option.map_some, Option.getD_none,
              Option.getD_some, qclauseToFinClause]
          refine ⟨ResConfigStep.erase keep :: ss', ?_, ?_, ?_, Nat.succ_le_succ hlen'⟩
          · simp only [resConfigValid, Bool.and_eq_true]; exact ⟨hs_er_val, hnext_eq ▸ hval'⟩
          · simp only [resConfigRun, hnext_eq]; exact hrun'
          · simp only [resConfigTrace, qResSpaceTrace, hnext_eq, htr']; rfl

/-- Project any `QUResSpaceProof (embedExistentialCNF cnf)` down to `ResConfigProof cnf`
preserving `clauseSpace`, `totalSpace`, `varSpace`, and `length`. -/
theorem quResSpace_to_resConfig_existential {m : Nat} {cnf : CNF m}
    (π : QUResSpaceProof (embedExistentialCNF cnf)) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.varSpace ≤ π.varSpace ∧
      πr.length ≤ π.length := by
  cases m with
  | zero =>
      have hu : cnf.Unsatisfiable := (evalPCNF_embedExistentialCNF cnf).mp (quResSpace_sound π)
      rcases zero_unsat_resConfig hu with ⟨πr, hcs, htot, hvs, hlen⟩
      have h1 : 1 ≤ π.clauseSpace := π.one_le_clauseSpace
      have hlen_pos : 1 ≤ π.length := by
        cases hs : π.steps with
        | nil => have hd := π.derives_nil; simp [hs, qResSpaceRun] at hd
        | cons _ _ => simp [QUResSpaceProof.length, hs]
      exact ⟨πr, Nat.le_trans (Nat.le_of_eq hcs) h1, Nat.le_trans (Nat.le_of_eq htot) (Nat.zero_le _),
        Nat.le_trans (Nat.le_of_eq hvs) (Nat.zero_le _), Nat.le_trans (Nat.le_of_eq hlen) hlen_pos⟩
  | succ m₀ =>
      rcases qResSpaceStep_of_existential true [] π.steps (fun _ h => by cases h) π.valid with
        ⟨ss', hval', hrun', htr', hlen'⟩
      have hnil : [] ∈ resConfigRun [] ss' := by
        have h0 : ([] : Clause (m₀ + 1)) = qclauseToFinClause m₀ [] := rfl
        have hrun0 : resConfigRun [] ss' = (qResSpaceRun [] π.steps).map (qclauseToFinClause m₀) := hrun'
        rw [h0, hrun0]; exact List.mem_map_of_mem (f := qclauseToFinClause m₀) π.derives_nil
      let πr : ResConfigProof cnf := ⟨ss', hval', hnil⟩
      have hcs_le : ∀ cfg : List QClause,
          cfgResClauseSpace (cfg.map (qclauseToFinClause m₀)) ≤ qCfgClauseSpace cfg := by
        intro cfg
        dsimp only [cfgResClauseSpace, qCfgClauseSpace]
        let f : Finset QLit → Finset (Lit (m₀ + 1)) := Finset.image (qlitToFinLit m₀)
        have hsub : ((cfg.map (qclauseToFinClause m₀)).map clauseSet).toFinset ⊆
            ((cfg.map qClauseSet).toFinset).image f := by
          intro s hs
          rw [List.mem_toFinset, List.mem_map] at hs
          rcases hs with ⟨c, hc, rfl⟩
          rcases List.mem_map.mp hc with ⟨qc, hqc, rfl⟩
          refine Finset.mem_image.mpr ⟨qClauseSet qc, List.mem_toFinset.mpr (List.mem_map_of_mem hqc), ?_⟩
          ext l; simp [f, mem_qClauseSet, mem_clauseSet, qclauseToFinClause]
        exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have htot_le : ∀ cfg : List QClause,
          cfgResTotalSpace (cfg.map (qclauseToFinClause m₀)) ≤ qCfgTotalSpace cfg := by
        intro cfg
        dsimp only [cfgResTotalSpace, qCfgTotalSpace]
        let f : Finset QLit → Finset (Lit (m₀ + 1)) := Finset.image (qlitToFinLit m₀)
        have heq : ((cfg.map (qclauseToFinClause m₀)).map clauseSet).toFinset =
            ((cfg.map qClauseSet).toFinset).image f := by
          ext s; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
          constructor
          · rintro ⟨c, ⟨qc, hqc, rfl⟩, rfl⟩
            refine ⟨qClauseSet qc, ⟨qc, hqc, rfl⟩, ?_⟩
            ext l; simp [f, mem_qClauseSet, mem_clauseSet, qclauseToFinClause]
          · rintro ⟨s₀, ⟨qc, hqc, rfl⟩, rfl⟩
            refine ⟨qclauseToFinClause m₀ qc, ⟨qc, hqc, rfl⟩, ?_⟩
            ext l; simp [f, mem_qClauseSet, mem_clauseSet, qclauseToFinClause]
        rw [heq]
        exact Nat.le_trans (sum_image_card_le f Finset.card _)
          (Finset.sum_le_sum fun s _ => Finset.card_image_le)
      have hvs_le : ∀ cfg : List QClause,
          cfgResVarSpace (cfg.map (qclauseToFinClause m₀)) ≤ qCfgVarSpace cfg := by
        intro cfg
        dsimp only [cfgResVarSpace, qCfgVarSpace]
        let vmap : Nat → Fin (m₀ + 1) := fun v =>
          if h : v < m₀ + 1 then ⟨v, h⟩ else ⟨0, Nat.succ_pos m₀⟩
        have hsub : cfgVarSet (cfg.map (qclauseToFinClause m₀)) ⊆ (qCfgVarSet cfg).image vmap := by
          intro v hv
          rw [mem_cfgVarSet_iff] at hv
          rcases hv with ⟨c, hc, l, hl, rfl⟩
          rcases List.mem_map.mp hc with ⟨qc, hqc, rfl⟩
          rcases List.mem_map.mp hl with ⟨ql, hql, rfl⟩
          refine Finset.mem_image.mpr ⟨ql.var, mem_qCfgVarSet_iff.mpr ⟨qc, hqc, ql, hql, rfl⟩, ?_⟩
          dsimp only [qlitToFinLit, vmap]
          split_ifs <;> rfl
        exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le
      refine ⟨πr, ?_, ?_, ?_, hlen'⟩
      · refine resConfigTraceClauseSpace_le _ _ _ fun cfg' hcfg' => ?_
        have htr0 : resConfigTrace [] πr.steps = (qResSpaceTrace [] π.steps).map (List.map (qclauseToFinClause m₀)) :=
          by simpa [πr] using htr'
        rw [htr0, List.mem_map] at hcfg'
        rcases hcfg' with ⟨cfg, hcfg, rfl⟩
        exact Nat.le_trans (hcs_le cfg) (qCfgClauseSpace_le_quResSpace_clauseSpace π hcfg)
      · refine resConfigTraceTotalSpace_le _ _ _ fun cfg' hcfg' => ?_
        have htr0 : resConfigTrace [] πr.steps = (qResSpaceTrace [] π.steps).map (List.map (qclauseToFinClause m₀)) :=
          by simpa [πr] using htr'
        rw [htr0, List.mem_map] at hcfg'
        rcases hcfg' with ⟨cfg, hcfg, rfl⟩
        exact Nat.le_trans (htot_le cfg) (qCfgTotalSpace_le_quResSpace_totalSpace π hcfg)
      · refine resConfigTraceVarSpace_le _ _ _ fun cfg' hcfg' => ?_
        have htr0 : resConfigTrace [] πr.steps = (qResSpaceTrace [] π.steps).map (List.map (qclauseToFinClause m₀)) :=
          by simpa [πr] using htr'
        rw [htr0, List.mem_map] at hcfg'
        rcases hcfg' with ⟨cfg, hcfg, rfl⟩
        exact Nat.le_trans (hvs_le cfg) (by
          dsimp only [QUResSpaceProof.varSpace]
          exact cfgVar_le_of_trace_q π.steps cfg hcfg)

/-- Project any `QResSpaceProof (embedExistentialCNF cnf)` down to `ResConfigProof cnf`
preserving `clauseSpace`, `totalSpace`, `varSpace`, and `length`. -/
theorem qResSpace_to_resConfig_existential {m : Nat} {cnf : CNF m}
    (π : QResSpaceProof (embedExistentialCNF cnf)) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.varSpace ≤ π.varSpace ∧
      πr.length ≤ π.length :=
  quResSpace_to_resConfig_existential π.toQUResSpace

private theorem expandExistLits_map_eq {m₀ : Nat} {annVars : List AnnVar}
    {c : Clause (m₀ + 1)} {uMap : List (Nat × Bool)} {ec : Clause annVars.length}
    (φ : Lit annVars.length → Lit (m₀ + 1))
    (hφ : ∀ (l : Lit annVars.length) (hlt : (annVars[l.var.val]'l.var.isLt).var < m₀ + 1),
      φ l = { var := ⟨(annVars[l.var.val]'l.var.isLt).var, hlt⟩, sign := l.sign })
    (hexp : expandExistLits (embedExistentialPrefix (m₀ + 1)) annVars (clauseToQClause c) uMap =
      some ec) :
    ec.map φ = c := by
  induction c generalizing ec with
  | nil =>
      simp only [clauseToQClause, List.map_nil, expandExistLits, Option.some.injEq] at hexp
      subst hexp; rfl
  | cons hd tl ih =>
      dsimp only [clauseToQClause, List.map_cons] at hexp
      unfold expandExistLits at hexp
      change (if (quantOf (embedExistentialPrefix (m₀ + 1)) (litToQLit hd).var ==
          some .exist) = true then
        match indexOfAnnVar? annVars
            (annotOf (embedExistentialPrefix (m₀ + 1)) (litToQLit hd).var uMap),
          expandExistLits (embedExistentialPrefix (m₀ + 1)) annVars (clauseToQClause tl) uMap with
        | some idx, some rest => some ({ var := idx, sign := (litToQLit hd).sign } :: rest)
        | _, _ => none
      else expandExistLits (embedExistentialPrefix (m₀ + 1)) annVars (clauseToQClause tl) uMap) =
        some ec at hexp
      have hq : (quantOf (embedExistentialPrefix (m₀ + 1)) hd.var.val == some .exist) = true := by
        rw [quantOf_embedExistentialPrefix]; simp [hd.var.isLt]
      simp only [litToQLit, hq, ↓reduceIte] at hexp
      rcases hidx : indexOfAnnVar? annVars
          (annotOf (embedExistentialPrefix (m₀ + 1)) hd.var.val uMap) with _ | idx
      · rw [hidx] at hexp; cases hexp
      · rcases hrest : expandExistLits (embedExistentialPrefix (m₀ + 1)) annVars
            (clauseToQClause tl) uMap with _ | rest
        · rw [hidx, hrest] at hexp; cases hexp
        · rw [hidx, hrest] at hexp
          simp only [Option.some.injEq] at hexp
          subst hexp
          have hav := indexOfAnnVar?_getElem hidx
          have hvar : (annVars[idx.val]'idx.isLt).var = hd.var.val := congrArg AnnVar.var hav
          have hhead : φ { var := idx, sign := hd.sign } = hd := by
            rw [hφ { var := idx, sign := hd.sign } (hvar ▸ hd.var.isLt)]
            cases hd; congr 1; exact Fin.ext hvar
          simp only [List.map_cons, hhead, ih hrest]

/-- Project any `ForallExpSpaceProof (embedExistentialCNF cnf)` down to `ResConfigProof cnf`
preserving `clauseSpace`, `totalSpace`, `varSpace`, and `length`. -/
theorem forallExpSpace_to_resConfig_existential {m : Nat} {cnf : CNF m}
    (π : ForallExpSpaceProof (embedExistentialCNF cnf)) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.varSpace ≤ π.varSpace ∧
      πr.length ≤ π.length := by
  cases m with
  | zero =>
      have hu : cnf.Unsatisfiable := (evalPCNF_embedExistentialCNF cnf).mp (forallExpSpace_sound π)
      rcases zero_unsat_resConfig hu with ⟨πr, hcs, htot, hvs, hlen⟩
      have hlen_pos : 1 ≤ π.length := by
        cases hs : π.configProof.steps with
        | nil => have hd := π.configProof.derives_nil; simp [hs, resConfigRun] at hd
        | cons _ _ => simp [ForallExpSpaceProof.length, ResConfigProof.length, hs]
      exact ⟨πr, Nat.le_trans (Nat.le_of_eq hcs) (one_le_resConfig_clauseSpace π.configProof),
        Nat.le_trans (Nat.le_of_eq htot) (Nat.zero_le _),
        Nat.le_trans (Nat.le_of_eq hvs) (Nat.zero_le _), Nat.le_trans (Nat.le_of_eq hlen) hlen_pos⟩
  | succ m₀ =>
      let vmap : Fin π.annVars.length → Fin (m₀ + 1) := fun v =>
        if h : (π.annVars[v.val]'v.isLt).var < m₀ + 1 then ⟨(π.annVars[v.val]'v.isLt).var, h⟩
        else ⟨0, Nat.succ_pos m₀⟩
      let φ : Lit π.annVars.length → Lit (m₀ + 1) := fun l => { var := vmap l.var, sign := l.sign }
      have hneg : ∀ l, φ (litNeg l) = litNeg (φ l) := fun l => rfl
      have hax : ∀ A ∈ expandedCNF (embedExistentialCNF cnf) π.annVars π.instantiations,
          (∃ w : Fin (m₀ + 1), { var := w, sign := true } ∈ A.map φ ∧
            { var := w, sign := false } ∈ A.map φ) ∨
          ∃ B ∈ cnf, ∀ l ∈ B, l ∈ A.map φ := by
        intro A hA
        rw [expandedCNF, List.mem_filterMap] at hA
        rcases hA with ⟨⟨qc, uMap⟩, _, hax'⟩
        dsimp only [expandAxiom, embedExistentialCNF] at hax'
        split_ifs at hax' with hok
        · have hcm : qc ∈ cnf.map clauseToQClause :=
            of_decide_eq_true (Bool.and_eq_true_iff.mp hok).1
          rcases List.mem_map.mp hcm with ⟨B, hB, rfl⟩
          right
          refine ⟨B, hB, ?_⟩
          have heq : A.map φ = B := expandExistLits_map_eq φ (fun l hl => by
            simp only [φ, vmap, hl, ↓reduceDIte]) hax'
          rw [heq]; exact fun _ hl => hl
      exact propSubstSim_varSpace φ hneg hax vmap (fun _ => rfl) π.configProof

private def CleanLD (m : Nat) (c : LDClause) : Prop :=
  ∀ l ∈ c, l.var < m → l.pol ≠ .star ∧ ∀ l' ∈ c, l'.var = l.var → l'.pol = l.pol

private theorem mergeLitInto_clean {m : Nat} (hd : LDLit)
    (hhd : hd.var < m → hd.pol ≠ .star) :
    ∀ (acc : LDClause), CleanLD m acc →
      (∀ l ∈ acc, l.var < m → l.var = hd.var → l.pol = hd.pol) →
      CleanLD m (mergeLitInto acc hd) ∧
      (∀ l : LDLit, l.var < m → (l ∈ mergeLitInto acc hd ↔ l ∈ acc ∨ l = hd)) := by
  intro acc hacc hcross
  induction acc with
  | nil =>
      refine ⟨fun l hl hlt => ?_, fun l _ => by simp [mergeLitInto]⟩
      dsimp only [mergeLitInto] at hl; simp only [List.mem_singleton] at hl; subst hl
      refine ⟨hhd hlt, fun l' hl' _ => ?_⟩
      dsimp only [mergeLitInto] at hl'; simp only [List.mem_singleton] at hl'; subst hl'; rfl
  | cons a as iha =>
      have has_clean : CleanLD m as := fun l hl hlt =>
        ⟨(hacc l (List.mem_cons_of_mem _ hl) hlt).1, fun l' hl' heq =>
          (hacc l (List.mem_cons_of_mem _ hl) hlt).2 l' (List.mem_cons_of_mem _ hl') heq⟩
      have has_cross : ∀ l ∈ as, l.var < m → l.var = hd.var → l.pol = hd.pol :=
        fun l hl => hcross l (List.mem_cons_of_mem _ hl)
      rcases iha has_clean has_cross with ⟨ih_cl, ih_mem⟩
      dsimp only [mergeLitInto]
      by_cases ha : a.var = hd.var
      · have hbeq : (a.var == hd.var) = true := beq_iff_eq.mpr ha
        simp only [hbeq, ↓reduceIte]
        by_cases halt : a.var < m
        · have hpol_eq : a.pol = hd.pol := hcross a List.mem_cons_self halt ha
          have hne : a.pol ≠ .star := (hacc a List.mem_cons_self halt).1
          have hmerge_id : (⟨a.var, mergeLDPol a.pol hd.pol⟩ : LDLit) = a := by
            rcases a with ⟨av, ap⟩; dsimp only at hne hpol_eq ⊢
            rw [← hpol_eq]; cases ap <;> simp [mergeLDPol] at hne ⊢
          rw [hmerge_id]
          refine ⟨hacc, fun l hlt => ?_⟩
          constructor
          · intro hl; exact Or.inl hl
          · rintro (hl | heq_l)
            · exact hl
            · have : hd = a := by
                rcases hd with ⟨hv, hp⟩; rcases a with ⟨av, ap⟩
                simp only [LDLit.mk.injEq]; exact ⟨ha.symm, hpol_eq.symm⟩
              rw [heq_l, this]; exact List.mem_cons_self
        · refine ⟨fun l hl hlt => ?_, fun l hlt => ?_⟩
          · rcases List.mem_cons.mp hl with rfl | hl_as
            · exact False.elim (halt hlt)
            · rcases has_clean l hl_as hlt with ⟨h1, h2⟩
              refine ⟨h1, fun l' hl' heq => ?_⟩
              rcases List.mem_cons.mp hl' with rfl | hl'_as
              · exact False.elim (halt (heq ▸ hlt))
              · exact h2 l' hl'_as heq
          · have hne_a : l ≠ a := fun h => halt ((congrArg LDLit.var h) ▸ hlt)
            have hne_m : l ≠ ⟨a.var, mergeLDPol a.pol hd.pol⟩ := fun h =>
              halt ((congrArg LDLit.var h) ▸ hlt)
            have hne_hd : l ≠ hd := fun h => halt (ha ▸ (congrArg LDLit.var h) ▸ hlt)
            simp [List.mem_cons, hne_a, hne_m, hne_hd]
      · have hbeq : (a.var == hd.var) = false := beq_false_of_ne ha
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun l hl hlt => ?_, fun l hlt => ?_⟩
        · rcases List.mem_cons.mp hl with hl_a | hl_m
          · rw [hl_a] at hlt ⊢
            have ha_cl := hacc a List.mem_cons_self hlt
            refine ⟨ha_cl.1, fun l' hl' heq => ?_⟩
            rcases List.mem_cons.mp hl' with hl'_a | hl'_m
            · rw [hl'_a]
            · rcases (ih_mem l' (heq ▸ hlt)).mp hl'_m with hl'_as | hl'_hd
              · exact ha_cl.2 l' (List.mem_cons_of_mem _ hl'_as) heq
              · exact False.elim (ha (heq.symm.trans (congrArg LDLit.var hl'_hd)))
          · rcases ih_cl l hl_m hlt with ⟨h1, h2⟩
            refine ⟨h1, fun l' hl' heq => ?_⟩
            rcases List.mem_cons.mp hl' with hl'_a | hl'_m
            · rw [hl'_a] at heq ⊢
              rcases (ih_mem l hlt).mp hl_m with hl_as | hl_hd
              · exact ((hacc a List.mem_cons_self (heq ▸ hlt)).2 l
                  (List.mem_cons_of_mem _ hl_as) heq.symm).symm
              · exact False.elim (ha (heq.trans (congrArg LDLit.var hl_hd)))
            · exact h2 l' hl'_m heq
        · simp only [List.mem_cons, ih_mem l hlt]; tauto

private theorem foldl_mergeLitInto_clean {m : Nat} :
    ∀ (xs acc : LDClause), CleanLD m acc → CleanLD m xs →
      (∀ a ∈ acc, ∀ x ∈ xs, a.var < m → a.var = x.var → a.pol = x.pol) →
      CleanLD m (xs.foldl mergeLitInto acc) ∧
      (∀ l : LDLit, l.var < m → (l ∈ xs.foldl mergeLitInto acc ↔ l ∈ acc ∨ l ∈ xs)) := by
  intro xs
  induction xs with
  | nil =>
      intro acc hacc _ _
      exact ⟨hacc, fun _ _ => ⟨fun h => Or.inl h, fun h => h.elim id (fun h => False.elim (by cases h))⟩⟩
  | cons hd tl ih =>
      intro acc hacc hxs hcross
      have hhd_lt : hd.var < m → hd.pol ≠ .star := fun h => (hxs hd List.mem_cons_self h).1
      have hcross_hd : ∀ l ∈ acc, l.var < m → l.var = hd.var → l.pol = hd.pol :=
        fun l hl hlt heq => hcross l hl hd List.mem_cons_self hlt heq
      rcases mergeLitInto_clean hd hhd_lt acc hacc hcross_hd with ⟨hm_cl, hm_mem⟩
      have htl_cl : CleanLD m tl := fun l hl hlt =>
        ⟨(hxs l (List.mem_cons_of_mem _ hl) hlt).1, fun l' hl' heq =>
          (hxs l (List.mem_cons_of_mem _ hl) hlt).2 l' (List.mem_cons_of_mem _ hl') heq⟩
      have hcross_next : ∀ a ∈ mergeLitInto acc hd, ∀ x ∈ tl, a.var < m → a.var = x.var → a.pol = x.pol := by
        intro a ha x hx halt heq
        rcases (hm_mem a halt).mp ha with ha_acc | ha_hd
        · exact hcross a ha_acc x (List.mem_cons_of_mem _ hx) halt heq
        · rw [ha_hd] at halt heq ⊢
          exact ((hxs hd List.mem_cons_self halt).2 x (List.mem_cons_of_mem _ hx) heq.symm).symm
      rcases ih (mergeLitInto acc hd) hm_cl htl_cl hcross_next with ⟨ih_cl, ih_mem⟩
      refine ⟨ih_cl, fun l hlt => ?_⟩
      rw [List.foldl_cons, ih_mem l hlt, hm_mem l hlt]
      simp only [List.mem_cons]; tauto

private def ldLitToProp? (m : Nat) (l : LDLit) : Option (Lit m) :=
  if h : l.var < m then
    match l.pol with
    | .pos => some { var := ⟨l.var, h⟩, sign := true }
    | .neg => some { var := ⟨l.var, h⟩, sign := false }
    | .star => none
  else none

private def ldClauseToProp (m : Nat) (c : LDClause) : Clause m :=
  c.filterMap (ldLitToProp? m)

private theorem mem_ldClauseToProp_iff {m : Nat} {c : LDClause} {l : Lit m} :
    l ∈ ldClauseToProp m c ↔
      (l.sign = true ∧ { var := l.var.val, pol := .pos } ∈ c) ∨
      (l.sign = false ∧ { var := l.var.val, pol := .neg } ∈ c) := by
  dsimp only [ldClauseToProp]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, p⟩, hmem, hopt⟩
    dsimp only [ldLitToProp?] at hopt
    split_ifs at hopt with hv
    · cases p with
      | pos =>
          simp only [Option.some.injEq] at hopt
          subst hopt; exact Or.inl ⟨rfl, hmem⟩
      | neg =>
          simp only [Option.some.injEq] at hopt
          subst hopt; exact Or.inr ⟨rfl, hmem⟩
      | star => cases hopt
  · rintro (⟨hs, hm⟩ | ⟨hs, hm⟩)
    · refine ⟨{ var := l.var.val, pol := .pos }, hm, ?_⟩
      simp only [ldLitToProp?, l.var.isLt, ↓reduceDIte]
      cases l; simp at hs; subst hs; rfl
    · refine ⟨{ var := l.var.val, pol := .neg }, hm, ?_⟩
      simp only [ldLitToProp?, l.var.isLt, ↓reduceDIte]
      cases l; simp at hs; subst hs; rfl

private theorem card_ldClauseToProp_le {m : Nat} (c : LDClause) :
    (clauseSet (ldClauseToProp m c)).card ≤ (ldClauseSet c).card := by
  let f : Lit m → LDLit := fun l => { var := l.var.val, pol := if l.sign then .pos else .neg }
  have hinj : Function.Injective f := by
    intro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h
    simp only [f, LDLit.mk.injEq] at h
    have hs : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp_all
    exact congrArg₂ Lit.mk (Fin.ext h.1) hs
  have hsub : (clauseSet (ldClauseToProp m c)).image f ⊆ ldClauseSet c := by
    intro ld hld
    rcases Finset.mem_image.mp hld with ⟨l, hl, rfl⟩
    rw [mem_clauseSet, mem_ldClauseToProp_iff] at hl
    rw [mem_ldClauseSet]
    rcases hl with ⟨hs, hm⟩ | ⟨hs, hm⟩
    · simpa [f, hs] using hm
    · simpa [f, hs] using hm
  rw [← Finset.card_image_of_injective (clauseSet (ldClauseToProp m c)) hinj]
  exact Finset.card_le_card hsub

private def findSameLDSetIdx (cfg : List LDClause) (c : LDClause) : Option Nat :=
  (List.finRange cfg.length).findSome? fun i =>
    if ldClauseSet cfg[i.val] = ldClauseSet c then some i.val else none

private theorem findSameLDSetIdx_some {cfg : List LDClause} {c : LDClause} {j : Nat}
    (h : findSameLDSetIdx cfg c = some j) :
    ∃ hj : j < cfg.length, ldClauseSet (cfg[j]'hj) = ldClauseSet c := by
  dsimp only [findSameLDSetIdx] at h
  rw [List.findSome?_eq_some_iff] at h
  rcases h with ⟨_, i, _, _, hif, _⟩
  split_ifs at hif with heq
  · cases hif; exact ⟨i.isLt, heq⟩

private theorem findSameLDSetIdx_none {cfg : List LDClause} {c : LDClause}
    (h : findSameLDSetIdx cfg c = none) :
    ∀ i (hi : i < cfg.length), ldClauseSet (cfg[i]'hi) ≠ ldClauseSet c := by
  intro i hi heq
  dsimp only [findSameLDSetIdx] at h
  rw [List.findSome?_eq_none_iff] at h
  have hmem := h ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
  simp only [heq, ↓reduceIte] at hmem
  cases hmem

private structure LDSimState (M : Nat) where
  cfgL : List LDClause
  cfgR : List (Clause M)
  reps : List Nat
  stepsR : List (ResConfigStep M)

private def ldAppendOrReuse {M : Nat} (st : LDSimState M) (cL : LDClause)
    (step : ResConfigStep M) (cR : Clause M) : LDSimState M :=
  match findSlotOfClauseSet st.cfgR cR with
  | some k => { cfgL := st.cfgL ++ [cL], cfgR := st.cfgR, reps := st.reps ++ [k], stepsR := st.stepsR }
  | none =>
      { cfgL := st.cfgL ++ [cL]
        cfgR := st.cfgR ++ [cR]
        reps := st.reps ++ [st.cfgR.length]
        stepsR := st.stepsR ++ [step] }

private def ldSimStep {M : Nat} (cnf : CNF M) (st : LDSimState M) (s : LDQResSpaceStep) :
    LDSimState M :=
  match s with
  | .download qc =>
      let cL := normLDClause (ldClauseFromQClause qc)
      match findSameLDSetIdx st.cfgL cL with
      | some j => { st with cfgL := st.cfgL ++ [cL], reps := st.reps ++ [st.reps.getD j 0] }
      | none =>
          match cnf.find? (fun B => B.all (fun l => decide (l ∈ ldClauseToProp M cL))) with
          | some B => ldAppendOrReuse st cL (.download B) B
          | none => st
  | .univRed u idx =>
      let cL := (st.cfgL.getD idx []).filter (fun l => l.var != u)
      match findSameLDSetIdx st.cfgL cL with
      | some j => { st with cfgL := st.cfgL ++ [cL], reps := st.reps ++ [st.reps.getD j 0] }
      | none => { st with cfgL := st.cfgL ++ [cL], reps := st.reps ++ [st.reps.getD idx 0] }
  | .ldResolve piv iL iR =>
      let cL := st.cfgL.getD iL []
      let cR := st.cfgL.getD iR []
      let cOut := ldMergeClauses cL cR piv
      match findSameLDSetIdx st.cfgL cOut with
      | some j => { st with cfgL := st.cfgL ++ [cOut], reps := st.reps ++ [st.reps.getD j 0] }
      | none =>
          let kL := st.reps.getD iL 0
          let kR := st.reps.getD iR 0
          if h : piv < M then
            let rL := st.cfgR.getD kL []
            let rR := st.cfgR.getD kR []
            if !(decide ({ var := ⟨piv, h⟩, sign := true } ∈ rL)) then
              { st with cfgL := st.cfgL ++ [cOut], reps := st.reps ++ [kL] }
            else if !(decide ({ var := ⟨piv, h⟩, sign := false } ∈ rR)) then
              { st with cfgL := st.cfgL ++ [cOut], reps := st.reps ++ [kR] }
            else
              let out₂ := exactResolvent rL rR ⟨piv, h⟩
              ldAppendOrReuse st cOut (.resolve ⟨piv, h⟩ kL kR) out₂
          else st
  | .erase keep =>
      let cfgL' := keep.map (fun i => st.cfgL.getD i [])
      let repsRaw := keep.map (fun i => st.reps.getD i 0)
      let used := dedupList repsRaw
      let cfgR' := used.map (fun k => st.cfgR.getD k [])
      { cfgL := cfgL', cfgR := cfgR', reps := repsRaw.map used.idxOf, stepsR := st.stepsR ++ [.erase used] }

private def ldSimPlan {M : Nat} (cnf : CNF M) (ss : List LDQResSpaceStep) : LDSimState M :=
  ss.foldl (ldSimStep cnf) ⟨[], [], [], []⟩

private structure LDSimInv {M : Nat} (cnf : CNF M) (st : LDSimState M) : Prop where
  valR : resConfigValid cnf [] st.stepsR = true
  runR : st.cfgR = resConfigRun [] st.stepsR
  hlen : st.reps.length = st.cfgL.length
  hclean : ∀ c ∈ st.cfgL, CleanLD M c
  hsub : ∀ i (hi : i < st.cfgL.length),
    ∃ hk : st.reps[i]'(hlen ▸ hi) < st.cfgR.length,
      ∀ l ∈ st.cfgR[st.reps[i]'(hlen ▸ hi)]'hk, l ∈ ldClauseToProp M (st.cfgL[i]'hi)
  hunif : ∀ i j (hi : i < st.cfgL.length) (hj : j < st.cfgL.length),
    ldClauseSet (st.cfgL[i]'hi) = ldClauseSet (st.cfgL[j]'hj) →
    st.reps[i]'(hlen ▸ hi) = st.reps[j]'(hlen ▸ hj)
  hsurj : ∀ k (_hk : k < st.cfgR.length),
    ∃ i, ∃ hi : i < st.cfgL.length, st.reps[i]'(hlen ▸ hi) = k

private theorem ldSimInv_metrics {M : Nat} {cnf : CNF M} {st : LDSimState M}
    (h : LDSimInv cnf st) :
    cfgResClauseSpace st.cfgR ≤ ldCfgClauseSpace st.cfgL ∧
    cfgResTotalSpace st.cfgR ≤ ldCfgTotalSpace st.cfgL := by
  let wIdx : Fin st.cfgR.length → Nat := fun k => st.reps.idxOf k.val
  have hwIdx_lt : ∀ k : Fin st.cfgR.length, wIdx k < st.cfgL.length := fun k => by
    rcases h.hsurj k.val k.isLt with ⟨i, hi, his⟩
    exact h.hlen ▸ List.idxOf_lt_length_of_mem (his ▸ List.getElem_mem (h.hlen ▸ hi))
  have hwIdx_rep : ∀ k : Fin st.cfgR.length, st.reps[wIdx k]'(h.hlen ▸ hwIdx_lt k) = k.val := fun k => by
    rcases h.hsurj k.val k.isLt with ⟨i, hi, his⟩
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (his ▸ List.getElem_mem (h.hlen ▸ hi)))
  let g : Fin st.cfgR.length → Finset LDLit := fun k => ldClauseSet (st.cfgL[wIdx k]'(hwIdx_lt k))
  have hg_mem : ∀ k : Fin st.cfgR.length, g k ∈ (st.cfgL.map ldClauseSet).toFinset := fun k =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem (hwIdx_lt k), rfl⟩)
  have hg_inj : ∀ k₁ k₂ : Fin st.cfgR.length, g k₁ = g k₂ → k₁ = k₂ := fun k₁ k₂ heq => by
    have hrep := h.hunif (wIdx k₁) (wIdx k₂) (hwIdx_lt k₁) (hwIdx_lt k₂) heq
    rw [hwIdx_rep k₁, hwIdx_rep k₂] at hrep
    exact Fin.ext hrep
  have hcs₁ : cfgResClauseSpace st.cfgR ≤ st.cfgR.length := cfgResClauseSpace_le_length st.cfgR
  have hcs₂ : st.cfgR.length ≤ ldCfgClauseSpace st.cfgL := by
    have hinj_card : ((Finset.univ : Finset (Fin st.cfgR.length)).image g).card = st.cfgR.length := by
      rw [Finset.card_image_of_injective _ (fun a b hab => hg_inj a b hab), Finset.card_fin]
    rw [← hinj_card]
    exact Finset.card_le_card fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩; exact hg_mem k
  have htot : cfgResTotalSpace st.cfgR ≤ ldCfgTotalSpace st.cfgL := by
    dsimp only [cfgResTotalSpace, ldCfgTotalSpace]
    have hcov : (st.cfgR.map clauseSet).toFinset =
        (Finset.univ : Finset (Fin st.cfgR.length)).image
          (fun k => clauseSet (st.cfgR[k.val]'k.isLt)) := by
      ext s; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩; rcases List.getElem_of_mem hc with ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨st.cfgR[k.val], List.getElem_mem k.isLt, rfl⟩
    rw [hcov]
    refine Nat.le_trans (sum_image_card_le _ Finset.card _) ?_
    have hcard_le : ∀ k : Fin st.cfgR.length,
        (clauseSet (st.cfgR[k.val]'k.isLt)).card ≤ (g k).card := by
      intro k
      have hsub := h.hsub (wIdx k) (hwIdx_lt k)
      simp only [hwIdx_rep k] at hsub
      have h1 : clauseSet (st.cfgR[k.val]'k.isLt) ⊆ clauseSet (ldClauseToProp M (st.cfgL[wIdx k]'(hwIdx_lt k))) :=
        fun l hl => (mem_clauseSet).mpr (hsub.2 l ((mem_clauseSet).mp hl))
      exact Nat.le_trans (Finset.card_le_card h1) (card_ldClauseToProp_le _)
    exact Nat.le_trans (Finset.sum_le_sum (fun k _ => hcard_le k))
      (sum_card_fin_le_finset g _ hg_mem hg_inj)
  exact ⟨Nat.le_trans hcs₁ hcs₂, htot⟩

private theorem ldSimInv_reuse {M : Nat} {cnf : CNF M} {st : LDSimState M} (h : LDSimInv cnf st)
    {cNew : LDClause} (hcNew : CleanLD M cNew)
    {j : Nat} (hj : j < st.cfgL.length) (hcs : ldClauseSet (st.cfgL[j]'hj) = ldClauseSet cNew) :
    LDSimInv cnf { st with cfgL := st.cfgL ++ [cNew], reps := st.reps ++ [st.reps.getD j 0] } := by
  let cfgL' := st.cfgL ++ [cNew]
  let reps' := st.reps ++ [st.reps.getD j 0]
  change LDSimInv cnf ⟨cfgL', st.cfgR, reps', st.stepsR⟩
  have hlen' : reps'.length = cfgL'.length := by simp [cfgL', reps', h.hlen]
  refine ⟨h.valR, h.runR, hlen', ?_, ?_, ?_, ?_⟩
  · intro c hc; rcases List.mem_append.mp hc with hc | hc
    · exact h.hclean c hc
    · simp only [List.mem_singleton] at hc; subst hc; exact hcNew
  · intro i hi
    by_cases hlt : i < st.cfgL.length
    · have hc1 : cfgL'[i]'hi = st.cfgL[i]'hlt := List.getElem_append_left hlt
      have hr1 : reps'[i]'(hlen' ▸ hi) = st.reps[i]'(h.hlen ▸ hlt) :=
        List.getElem_append_left (h.hlen ▸ hlt)
      simp only [hc1, hr1]; exact h.hsub i hlt
    · have hieq : i = st.cfgL.length := by simp [cfgL'] at hi; omega
      subst hieq
      have hc1 : cfgL'[st.cfgL.length]'hi = cNew := by simp [cfgL']
      have hr1 : reps'[st.cfgL.length]'(hlen' ▸ hi) = st.reps[j]'(h.hlen ▸ hj) := by
        simp [reps', h.hlen]; rw [List.getElem?_eq_getElem (h.hlen ▸ hj)]; rfl
      simp only [hc1, hr1]
      rcases h.hsub j hj with ⟨hk, hsub_j⟩
      refine ⟨hk, fun l hl => ?_⟩
      have hm := (mem_ldClauseToProp_iff).mp (hsub_j l hl)
      refine (mem_ldClauseToProp_iff).mpr ?_
      rcases hm with ⟨hs, hm⟩ | ⟨hs, hm⟩
      · exact Or.inl ⟨hs, (mem_ldClauseSet).mp (hcs ▸ (mem_ldClauseSet).mpr hm)⟩
      · exact Or.inr ⟨hs, (mem_ldClauseSet).mp (hcs ▸ (mem_ldClauseSet).mpr hm)⟩
  · intro i₁ i₂ hi₁ hi₂ heq
    have hget : ∀ idx (hidx : idx < cfgL'.length),
        reps'[idx]'(hlen' ▸ hidx) =
        if hlt : idx < st.cfgL.length then st.reps[idx]'(h.hlen ▸ hlt)
        else st.reps[j]'(h.hlen ▸ hj) := by
      intro idx hidx; split_ifs with hlt
      · exact List.getElem_append_left (h.hlen ▸ hlt)
      · have hieq : idx = st.cfgL.length := by simp [cfgL'] at hidx; omega
        subst hieq
        simp [reps', h.hlen]; rw [List.getElem?_eq_getElem (h.hlen ▸ hj)]; rfl
    rw [hget i₁ hi₁, hget i₂ hi₂]
    by_cases h1 : i₁ < st.cfgL.length <;> by_cases h2 : i₂ < st.cfgL.length
    · simp only [h1, h2, ↓reduceDIte]
      have c1 : cfgL'[i₁]'hi₁ = st.cfgL[i₁]'h1 := List.getElem_append_left h1
      have c2 : cfgL'[i₂]'hi₂ = st.cfgL[i₂]'h2 := List.getElem_append_left h2
      rw [c1, c2] at heq; exact h.hunif i₁ i₂ h1 h2 heq
    · have hieq : i₂ = st.cfgL.length := by simp [cfgL'] at hi₂; omega
      simp only [h1, h2, ↓reduceDIte]
      have c1 : cfgL'[i₁]'hi₁ = st.cfgL[i₁]'h1 := List.getElem_append_left h1
      have c2 : cfgL'[i₂]'hi₂ = cNew := by subst hieq; simp [cfgL']
      rw [c1, c2] at heq; exact h.hunif i₁ j h1 hj (heq.trans hcs.symm)
    · have hieq : i₁ = st.cfgL.length := by simp [cfgL'] at hi₁; omega
      simp only [h1, h2, ↓reduceDIte]
      have c1 : cfgL'[i₁]'hi₁ = cNew := by subst hieq; simp [cfgL']
      have c2 : cfgL'[i₂]'hi₂ = st.cfgL[i₂]'h2 := List.getElem_append_left h2
      rw [c1, c2] at heq; exact h.hunif j i₂ hj h2 (hcs.trans heq)
    · simp [h1, h2]
  · intro k hk
    rcases h.hsurj k hk with ⟨i, hi, his⟩
    exact ⟨i, Nat.lt_trans hi (by simp [cfgL']), by
      have : reps'[i]'(hlen' ▸ Nat.lt_trans hi (by simp [cfgL'])) =
          st.reps[i]'(h.hlen ▸ hi) := List.getElem_append_left (h.hlen ▸ hi)
      rwa [this]⟩

private theorem ldSimInv_fresh {M : Nat} {cnf : CNF M} {st : LDSimState M} (h : LDSimInv cnf st)
    {cNew : LDClause} (hcNew : CleanLD M cNew)
    (hfresh : ∀ i (hi : i < st.cfgL.length), ldClauseSet (st.cfgL[i]'hi) ≠ ldClauseSet cNew)
    {kNew : Nat} (hkNew : kNew < st.cfgR.length)
    (hsubNew : ∀ l ∈ st.cfgR[kNew]'hkNew, l ∈ ldClauseToProp M cNew) :
    LDSimInv cnf { st with cfgL := st.cfgL ++ [cNew], reps := st.reps ++ [kNew] } := by
  let cfgL' := st.cfgL ++ [cNew]
  let reps' := st.reps ++ [kNew]
  change LDSimInv cnf ⟨cfgL', st.cfgR, reps', st.stepsR⟩
  have hlen' : reps'.length = cfgL'.length := by simp [cfgL', reps', h.hlen]
  refine ⟨h.valR, h.runR, hlen', ?_, ?_, ?_, ?_⟩
  · intro c hc; rcases List.mem_append.mp hc with hc | hc
    · exact h.hclean c hc
    · simp only [List.mem_singleton] at hc; subst hc; exact hcNew
  · intro i hi
    by_cases hlt : i < st.cfgL.length
    · have hc1 : cfgL'[i]'hi = st.cfgL[i]'hlt := List.getElem_append_left hlt
      have hr1 : reps'[i]'(hlen' ▸ hi) = st.reps[i]'(h.hlen ▸ hlt) :=
        List.getElem_append_left (h.hlen ▸ hlt)
      simp only [hc1, hr1]; exact h.hsub i hlt
    · have hieq : i = st.cfgL.length := by simp [cfgL'] at hi; omega
      subst hieq
      have hc1 : cfgL'[st.cfgL.length]'hi = cNew := by simp [cfgL']
      have hr1 : reps'[st.cfgL.length]'(hlen' ▸ hi) = kNew := by simp [reps', h.hlen]
      simp only [hc1, hr1]; exact ⟨hkNew, hsubNew⟩
  · intro i₁ i₂ hi₁ hi₂ heq
    by_cases h1 : i₁ < st.cfgL.length <;> by_cases h2 : i₂ < st.cfgL.length
    · have c1 : cfgL'[i₁]'hi₁ = st.cfgL[i₁]'h1 := List.getElem_append_left h1
      have c2 : cfgL'[i₂]'hi₂ = st.cfgL[i₂]'h2 := List.getElem_append_left h2
      rw [c1, c2] at heq
      have r1 : reps'[i₁]'(hlen' ▸ hi₁) = st.reps[i₁]'(h.hlen ▸ h1) :=
        List.getElem_append_left (h.hlen ▸ h1)
      have r2 : reps'[i₂]'(hlen' ▸ hi₂) = st.reps[i₂]'(h.hlen ▸ h2) :=
        List.getElem_append_left (h.hlen ▸ h2)
      rw [r1, r2]; exact h.hunif i₁ i₂ h1 h2 heq
    · have hieq : i₂ = st.cfgL.length := by simp [cfgL'] at hi₂; omega
      have c1 : cfgL'[i₁]'hi₁ = st.cfgL[i₁]'h1 := List.getElem_append_left h1
      have c2 : cfgL'[i₂]'hi₂ = cNew := by subst hieq; simp [cfgL']
      rw [c1, c2] at heq; exact False.elim (hfresh i₁ h1 heq)
    · have hieq : i₁ = st.cfgL.length := by simp [cfgL'] at hi₁; omega
      have c1 : cfgL'[i₁]'hi₁ = cNew := by subst hieq; simp [cfgL']
      have c2 : cfgL'[i₂]'hi₂ = st.cfgL[i₂]'h2 := List.getElem_append_left h2
      rw [c1, c2] at heq; exact False.elim (hfresh i₂ h2 heq.symm)
    · have he1 : i₁ = st.cfgL.length := by simp [cfgL'] at hi₁; omega
      have he2 : i₂ = st.cfgL.length := by simp [cfgL'] at hi₂; omega
      subst he1; subst he2; rfl
  · intro k hk
    rcases h.hsurj k hk with ⟨i, hi, his⟩
    exact ⟨i, Nat.lt_trans hi (by simp [cfgL']), by
      have : reps'[i]'(hlen' ▸ Nat.lt_trans hi (by simp [cfgL'])) =
          st.reps[i]'(h.hlen ▸ hi) := List.getElem_append_left (h.hlen ▸ hi)
      rwa [this]⟩

private theorem ldSimInv_appendOrReuse {M : Nat} {cnf : CNF M} {st : LDSimState M}
    (h : LDSimInv cnf st) {cNew : LDClause} (hcNew : CleanLD M cNew)
    (hfresh : ∀ i (hi : i < st.cfgL.length), ldClauseSet (st.cfgL[i]'hi) ≠ ldClauseSet cNew)
    {step : ResConfigStep M} {cR : Clause M}
    (hvalStep : step.isValid cnf st.cfgR = true)
    (hnext : step.next st.cfgR = st.cfgR ++ [cR])
    (hsub : ∀ l ∈ cR, l ∈ ldClauseToProp M cNew) :
    LDSimInv cnf (ldAppendOrReuse st cNew step cR) := by
  dsimp only [ldAppendOrReuse]
  rcases hf : findSlotOfClauseSet st.cfgR cR with _ | k
  · let cfgL' := st.cfgL ++ [cNew]
    let cfgR' := st.cfgR ++ [cR]
    let reps' := st.reps ++ [st.cfgR.length]
    change LDSimInv cnf ⟨cfgL', cfgR', reps', st.stepsR ++ [step]⟩
    have hlen' : reps'.length = cfgL'.length := by simp [cfgL', reps', h.hlen]
    have hval' : resConfigValid cnf [] (st.stepsR ++ [step]) = true := by
      rw [resConfigValid_append, h.valR, Bool.true_and, ← h.runR]
      simp [resConfigValid, hvalStep]
    have hrun' : cfgR' = resConfigRun [] (st.stepsR ++ [step]) := by
      rw [resConfigRun_append, ← h.runR]; simpa [cfgR', resConfigRun] using hnext.symm
    refine ⟨hval', hrun', hlen', ?_, ?_, ?_, ?_⟩
    · intro c hc; rcases List.mem_append.mp hc with hc | hc
      · exact h.hclean c hc
      · simp only [List.mem_singleton] at hc; subst hc; exact hcNew
    · intro i hi
      by_cases hlt : i < st.cfgL.length
      · have c1 : cfgL'[i]'hi = st.cfgL[i]'hlt := List.getElem_append_left hlt
        have r1 : reps'[i]'(hlen' ▸ hi) = st.reps[i]'(h.hlen ▸ hlt) :=
          List.getElem_append_left (h.hlen ▸ hlt)
        simp only [c1, r1]
        rcases h.hsub i hlt with ⟨hk, hsub_i⟩
        refine ⟨Nat.lt_trans hk (by simp [cfgR']), fun l hl => ?_⟩
        have hg : cfgR'[(st.reps[i]'(h.hlen ▸ hlt))]'(Nat.lt_trans hk (by simp [cfgR'])) =
            st.cfgR[st.reps[i]'(h.hlen ▸ hlt)]'hk := List.getElem_append_left hk
        exact hsub_i l (hg ▸ hl)
      · have hieq : i = st.cfgL.length := by simp [cfgL'] at hi; omega
        subst hieq
        have c1 : cfgL'[st.cfgL.length]'hi = cNew := by simp [cfgL']
        have r1 : reps'[st.cfgL.length]'(hlen' ▸ hi) = st.cfgR.length := by simp [reps', h.hlen]
        simp only [c1, r1]
        refine ⟨by simp [cfgR'], fun l hl => ?_⟩
        have hg : cfgR'[st.cfgR.length]'(by simp [cfgR']) = cR := by simp [cfgR']
        exact hsub l (hg ▸ hl)
    · intro i₁ i₂ hi₁ hi₂ heq
      by_cases h1 : i₁ < st.cfgL.length <;> by_cases h2 : i₂ < st.cfgL.length
      · have c1 : cfgL'[i₁]'hi₁ = st.cfgL[i₁]'h1 := List.getElem_append_left h1
        have c2 : cfgL'[i₂]'hi₂ = st.cfgL[i₂]'h2 := List.getElem_append_left h2
        rw [c1, c2] at heq
        have r1 : reps'[i₁]'(hlen' ▸ hi₁) = st.reps[i₁]'(h.hlen ▸ h1) :=
          List.getElem_append_left (h.hlen ▸ h1)
        have r2 : reps'[i₂]'(hlen' ▸ hi₂) = st.reps[i₂]'(h.hlen ▸ h2) :=
          List.getElem_append_left (h.hlen ▸ h2)
        rw [r1, r2]; exact h.hunif i₁ i₂ h1 h2 heq
      · have hieq : i₂ = st.cfgL.length := by simp [cfgL'] at hi₂; omega
        have c1 : cfgL'[i₁]'hi₁ = st.cfgL[i₁]'h1 := List.getElem_append_left h1
        have c2 : cfgL'[i₂]'hi₂ = cNew := by subst hieq; simp [cfgL']
        rw [c1, c2] at heq; exact False.elim (hfresh i₁ h1 heq)
      · have hieq : i₁ = st.cfgL.length := by simp [cfgL'] at hi₁; omega
        have c1 : cfgL'[i₁]'hi₁ = cNew := by subst hieq; simp [cfgL']
        have c2 : cfgL'[i₂]'hi₂ = st.cfgL[i₂]'h2 := List.getElem_append_left h2
        rw [c1, c2] at heq; exact False.elim (hfresh i₂ h2 heq.symm)
      · have he1 : i₁ = st.cfgL.length := by simp [cfgL'] at hi₁; omega
        have he2 : i₂ = st.cfgL.length := by simp [cfgL'] at hi₂; omega
        subst he1; subst he2; rfl
    · intro k hk
      by_cases hklt : k < st.cfgR.length
      · rcases h.hsurj k hklt with ⟨i, hi, his⟩
        exact ⟨i, Nat.lt_trans hi (by simp [cfgL']), by
          have : reps'[i]'(hlen' ▸ Nat.lt_trans hi (by simp [cfgL'])) =
              st.reps[i]'(h.hlen ▸ hi) := List.getElem_append_left (h.hlen ▸ hi)
          rwa [this]⟩
      · have hkeq : k = st.cfgR.length := by simp [cfgR'] at hk; omega
        subst hkeq
        refine ⟨st.cfgL.length, by simp [cfgL'], ?_⟩
        simp [reps', h.hlen]
  · rcases findSlotOfClauseSet_some hf with ⟨hk, hcs⟩
    exact ldSimInv_fresh h hcNew hfresh hk fun l hl =>
      hsub l ((mem_clauseSet).mp (hcs.symm ▸ (mem_clauseSet).mpr hl))

private theorem clean_ldClauseFromQClause {M : Nat} {qc : QClause} (hnt : isNonTaut qc = true) :
    CleanLD M (ldClauseFromQClause qc) := by
  have hnott : ∀ l ∈ qc, ({ var := l.var, sign := !l.sign } : QLit) ∉ qc := by
    intro l hl hneg
    have ht : isTautology qc = true := by
      dsimp only [isTautology]; exact List.any_eq_true.mpr ⟨l, hl, decide_eq_true hneg⟩
    dsimp only [isNonTaut] at hnt; rw [ht] at hnt; cases hnt
  intro ld hld _
  rcases List.mem_map.mp hld with ⟨l, hl, rfl⟩
  have h1 : (ldLitFromQLit l).pol ≠ .star := by cases hs : l.sign <;> simp [ldLitFromQLit, hs]
  refine ⟨h1, fun ld' hld' heq => ?_⟩
  rcases List.mem_map.mp hld' with ⟨l', hl', rfl⟩
  dsimp only [ldLitFromQLit] at heq ⊢
  cases hs : l.sign <;> cases hs' : l'.sign
  · rfl
  · exfalso; apply hnott l hl
    have heq' : l' = { var := l.var, sign := !l.sign } := by
      rcases l with ⟨lv, ls⟩; rcases l' with ⟨lv', ls'⟩
      simp only [QLit.mk.injEq]; simp only at hs hs' heq; exact ⟨heq, by simp [hs, hs']⟩
    exact heq' ▸ hl'
  · exfalso; apply hnott l hl
    have heq' : l' = { var := l.var, sign := !l.sign } := by
      rcases l with ⟨lv, ls⟩; rcases l' with ⟨lv', ls'⟩
      simp only [QLit.mk.injEq]; simp only at hs hs' heq; exact ⟨heq, by simp [hs, hs']⟩
    exact heq' ▸ hl'
  · rfl

private theorem ldClauseFromQClause_mem_iff {qc : QClause} {l : QLit} :
    ldLitFromQLit l ∈ ldClauseFromQClause qc ↔ l ∈ qc := by
  dsimp only [ldClauseFromQClause]
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨l', hl', heq⟩
    have : l' = l := by
      rcases l with ⟨lv, ls⟩; rcases l' with ⟨lv', ls'⟩
      simp only [ldLitFromQLit, LDLit.mk.injEq] at heq
      rcases heq with ⟨hv, hp⟩
      have hs : ls' = ls := by cases ls' <;> cases ls <;> simp_all
      subst hv; subst hs; rfl
    exact this ▸ hl'
  · exact List.mem_map_of_mem

/-- General Long-Distance Q-Resolution projection onto `ResConfigProof cnf` whenever variables
`0..M-1` coincide with the existential variables and every matrix clause contains a propositional
clause in `cnf`. -/
theorem ldQRes_to_resConfig_proj {M : Nat} {Φ : PCNF} {cnf : CNF M}
    (hex : ∀ v, isExistVar Φ.qprefix v = true ↔ v < M)
    (huniv : ∀ v, isUnivVar Φ.qprefix v = true → M ≤ v)
    (hmat : ∀ qc ∈ Φ.matrix, isNonTaut qc = true →
      ∃ B ∈ cnf, ∀ l ∈ B, { var := l.var.val, sign := l.sign } ∈ qc)
    (π : LDQResSpaceProof Φ) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.length ≤ π.length := by
  let init : LDSimState M := ⟨[], [], [], []⟩
  have hinv0 : LDSimInv cnf init :=
    LDSimInv.mk rfl rfl rfl
      (fun _ hc => False.elim (List.not_mem_nil hc))
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))
      (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
  have hstep : ∀ (cfgL : List LDClause) (st : LDSimState M) (s : LDQResSpaceStep),
      st.cfgL = cfgL → LDSimInv cnf st → s.isValid Φ cfgL = true →
      (ldSimStep cnf st s).cfgL = s.next cfgL ∧
      LDSimInv cnf (ldSimStep cnf st s) ∧
      (ldSimStep cnf st s).stepsR.length ≤ st.stepsR.length + 1 ∧
      (∀ m ∈ resConfigTrace [] (ldSimStep cnf st s).stepsR,
        m ∈ resConfigTrace [] st.stepsR ∨ m = (ldSimStep cnf st s).cfgR) := by
    intro cfgL st s hst hinv hs
    cases s with
    | download qc =>
        simp only [LDQResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases hs with ⟨hqc, hnt⟩
        let cL := normLDClause (ldClauseFromQClause qc)
        have hraw := clean_ldClauseFromQClause (M := M) hnt
        have hnorm := foldl_mergeLitInto_clean (ldClauseFromQClause qc) []
          (fun _ h => by cases h) hraw (fun _ h => by cases h)
        have hcL_cl : CleanLD M cL := hnorm.1
        have hB : ∃ B ∈ cnf, ∀ l ∈ B, l ∈ ldClauseToProp M cL := by
          rcases hmat qc hqc hnt with ⟨B, hBm, hBsub⟩
          refine ⟨B, hBm, fun l hl => ?_⟩
          have hld_norm := (hnorm.2 _ l.var.isLt).mpr (Or.inr (ldClauseFromQClause_mem_iff.mpr (hBsub l hl)))
          apply mem_ldClauseToProp_iff.mpr
          rcases l with ⟨lv, ls⟩
          dsimp only [cL, normLDClause]
          cases ls
          · exact Or.inr ⟨rfl, by simpa [ldLitFromQLit] using hld_norm⟩
          · exact Or.inl ⟨rfl, by simpa [ldLitFromQLit] using hld_norm⟩
        dsimp only [ldSimStep, LDQResSpaceStep.next]
        rcases hfs : findSameLDSetIdx st.cfgL cL with _ | j
        · have hfresh := findSameLDSetIdx_none hfs
          rcases hB with ⟨B₀, hB₀, hB₀sub⟩
          have hfind : ∃ B', cnf.find? (fun B => B.all (fun l => decide (l ∈ ldClauseToProp M cL))) =
              some B' := by
            by_contra hnone
            have hne : cnf.find? (fun B => B.all (fun l => decide (l ∈ ldClauseToProp M cL))) = none := by
              cases hq : cnf.find? (fun B => B.all (fun l => decide (l ∈ ldClauseToProp M cL)))
              · rfl
              · exact False.elim (hnone ⟨_, hq⟩)
            have hbad := (List.find?_eq_none.mp hne) B₀ hB₀
            rw [List.all_eq_true.mpr (fun l hl => decide_eq_true (hB₀sub l hl))] at hbad
            exact absurd rfl hbad
          rcases hfind with ⟨B', hB'eq⟩
          rw [hB'eq]
          have hB'mem : B' ∈ cnf := List.mem_of_find?_eq_some hB'eq
          have hB'sub : ∀ l ∈ B', l ∈ ldClauseToProp M cL := fun l hl =>
            of_decide_eq_true (List.all_eq_true.mp
              (List.find?_some (p := fun (B : Clause M) =>
                B.all (fun l => decide (l ∈ ldClauseToProp M cL))) hB'eq) l hl)
          have hval_B' : (ResConfigStep.download B').isValid cnf st.cfgR = true := decide_eq_true hB'mem
          have hinv' := ldSimInv_appendOrReuse hinv hcL_cl hfresh (step := .download B') (cR := B')
            hval_B' rfl hB'sub
          refine ⟨by simp [ldAppendOrReuse, hst]; cases findSlotOfClauseSet st.cfgR B' <;> rfl,
            hinv', ?_, ?_⟩
          · simp only [ldAppendOrReuse]; cases findSlotOfClauseSet st.cfgR B' <;> simp
          · intro m hm; dsimp only [ldAppendOrReuse] at hm ⊢
            cases hf2 : findSlotOfClauseSet st.cfgR B'
            · simp only [hf2] at hm ⊢
              rw [mem_resConfigTrace_append] at hm
              rcases hm with hm1 | hm2
              · exact Or.inl hm1
              · rw [← hinv.runR] at hm2
                simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm2
                rcases hm2 with rfl | rfl
                · exact Or.inl (hinv.runR ▸ resConfigRun_mem_trace [] st.stepsR)
                · exact Or.inr rfl
            · simp only [hf2] at hm; exact Or.inl hm
        · rcases findSameLDSetIdx_some hfs with ⟨hj, hcs⟩
          exact ⟨by simp [hst], ldSimInv_reuse hinv hcL_cl hj hcs, Nat.le_add_right _ _,
            fun m hm => Or.inl hm⟩
    | univRed u idx =>
        have hs' : (LDQResSpaceStep.univRed u idx).isValid Φ st.cfgL = true := hst ▸ hs
        dsimp only [LDQResSpaceStep.isValid] at hs'
        rcases hq : st.cfgL[idx]? with _ | c₀
        · rw [hq] at hs'; cases hs'
        · rw [hq] at hs'
          have hidx_lt : idx < st.cfgL.length := (List.getElem?_eq_some_iff.mp hq).1
          have hc₀_eq : st.cfgL.getD idx [] = c₀ := by simp [List.getD_eq_getElem?_getD, hq]
          let cL := (st.cfgL.getD idx []).filter (fun l => l.var != u)
          have hclean_c₀ := hinv.hclean c₀ (List.mem_of_getElem? hq)
          have hcL_cl : CleanLD M cL := by
            intro l hl hlt
            dsimp only [cL] at hl; rw [hc₀_eq] at hl
            have hl₀ := (List.mem_filter.mp hl).1
            refine ⟨(hclean_c₀ l hl₀ hlt).1, fun l' hl' heq => ?_⟩
            dsimp only [cL] at hl'; rw [hc₀_eq] at hl'
            exact (hclean_c₀ l hl₀ hlt).2 l' (List.mem_filter.mp hl').1 heq
          dsimp only [ldSimStep, LDQResSpaceStep.next]
          rcases hfs : findSameLDSetIdx st.cfgL cL with _ | j
          · have hfresh := findSameLDSetIdx_none hfs
            rcases hinv.hsub idx hidx_lt with ⟨hk, hsub_idx⟩
            have hrep_idx : st.reps.getD idx 0 = st.reps[idx]'(hinv.hlen ▸ hidx_lt) := by
              simp [List.getD_eq_getElem?_getD, hinv.hlen ▸ hidx_lt]
            have hc₀_idx : st.cfgL[idx]'hidx_lt = c₀ := by
              rw [← hc₀_eq]; simp [List.getD_eq_getElem?_getD, hidx_lt]
            have hsub' : ∀ l ∈ st.cfgR[st.reps[idx]'(hinv.hlen ▸ hidx_lt)]'hk,
                l ∈ ldClauseToProp M cL := by
              intro l hl
              have hm := mem_ldClauseToProp_iff.mp (hsub_idx l hl)
              have hu_le : M ≤ u := huniv u (Bool.and_eq_true_iff.mp hs').1
              have hu_ne : l.var.val ≠ u := by have := l.var.isLt; omega
              apply mem_ldClauseToProp_iff.mpr
              rcases hm with ⟨hs1, hmem⟩ | ⟨hs1, hmem⟩
              · dsimp only [cL]; rw [hc₀_eq]
                exact Or.inl ⟨hs1, List.mem_filter.mpr ⟨hc₀_idx ▸ hmem, by simpa using hu_ne⟩⟩
              · dsimp only [cL]; rw [hc₀_eq]
                exact Or.inr ⟨hs1, List.mem_filter.mpr ⟨hc₀_idx ▸ hmem, by simpa using hu_ne⟩⟩
            rw [hrep_idx]
            exact ⟨by simp [hst], ldSimInv_fresh hinv hcL_cl hfresh hk hsub',
              Nat.le_add_right _ _, fun m hm => Or.inl hm⟩
          · rcases findSameLDSetIdx_some hfs with ⟨hj, hcs⟩
            exact ⟨by simp [hst], ldSimInv_reuse hinv hcL_cl hj hcs, Nat.le_add_right _ _,
              fun m hm => Or.inl hm⟩
    | ldResolve piv iL iR =>
        have hs' : (LDQResSpaceStep.ldResolve piv iL iR).isValid Φ st.cfgL = true := hst ▸ hs
        dsimp only [LDQResSpaceStep.isValid] at hs'
        rcases hL : st.cfgL[iL]? with _ | cL
        · rw [hL] at hs'; cases hs'
        · rcases hR : st.cfgL[iR]? with _ | cR
          · rw [hL, hR] at hs'; cases hs'
          · rw [hL, hR] at hs'
            have hL_lt : iL < st.cfgL.length := (List.getElem?_eq_some_iff.mp hL).1
            have hR_lt : iR < st.cfgL.length := (List.getElem?_eq_some_iff.mp hR).1
            have hcL_eq : st.cfgL.getD iL [] = cL := by simp [List.getD_eq_getElem?_getD, hL]
            have hcR_eq : st.cfgL.getD iR [] = cR := by simp [List.getD_eq_getElem?_getD, hR]
            have hcL_idx : st.cfgL[iL]'hL_lt = cL := (List.getElem?_eq_some_iff.mp hL).2
            have hcR_idx : st.cfgL[iR]'hR_lt = cR := (List.getElem?_eq_some_iff.mp hR).2
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs'
            have hpiv_ex : isExistVar Φ.qprefix piv = true := hs'.1.1.1.1.1
            have hpiv_lt : piv < M := (hex piv).mp hpiv_ex
            have hcompat : ldResolveCompat Φ.qprefix piv cL cR = true := hs'.2
            have hL_piv : ∀ l ∈ cL, l.var = piv → l.pol = .pos := fun l hl heq => by
              have := hs'.1.1.2 l hl
              simp only [heq, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
              exact this
            have hR_piv : ∀ l ∈ cR, l.var = piv → l.pol = .neg := fun l hl heq => by
              have := hs'.1.2 l hl
              simp only [heq, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
              exact this
            let raw := cL.filter (fun l => l.var != piv) ++ cR.filter (fun l => l.var != piv)
            have hraw_cl : CleanLD M raw := by
              have hclL := hinv.hclean cL (List.mem_of_getElem? hL)
              have hclR := hinv.hclean cR (List.mem_of_getElem? hR)
              have hc_pair : ∀ a ∈ cL, ∀ b ∈ cR, a.var < M → a.var ≠ piv → a.var = b.var →
                  a.pol = b.pol := by
                intro a ha b hb halt hne heq
                have hc1 := ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcompat).1).1)
                rw [List.all_eq_true] at hc1
                have hc2 := (List.all_eq_true.mp (hc1 a ha) b hb)
                have h1 : (a.var != b.var) = false := by simp [heq]
                have h2 : (a.var == piv) = false := beq_false_of_ne hne
                have hex_a : isExistVar Φ.qprefix a.var = true := (hex a.var).mpr halt
                rw [h1, h2, hex_a] at hc2
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc2
                exact hc2.2
              intro l hl hlt
              rcases List.mem_append.mp hl with hl1 | hl2
              · have hlL := List.mem_filter.mp hl1
                refine ⟨(hclL l hlL.1 hlt).1, fun l' hl' heq => ?_⟩
                rcases List.mem_append.mp hl' with hl1' | hl2'
                · exact (hclL l hlL.1 hlt).2 l' (List.mem_filter.mp hl1').1 heq
                · have hlR' := List.mem_filter.mp hl2'
                  exact (hc_pair l hlL.1 l' hlR'.1 hlt (by simpa using hlL.2) heq.symm).symm
              · have hlR := List.mem_filter.mp hl2
                refine ⟨(hclR l hlR.1 hlt).1, fun l' hl' heq => ?_⟩
                rcases List.mem_append.mp hl' with hl1' | hl2'
                · have hlL' := List.mem_filter.mp hl1'
                  exact hc_pair l' hlL'.1 l hlR.1 (heq.symm ▸ hlt) (by simpa using hlL'.2) heq
                · exact (hclR l hlR.1 hlt).2 l' (List.mem_filter.mp hl2').1 heq
            have hnorm := foldl_mergeLitInto_clean raw [] (fun _ h => by cases h) hraw_cl
              (fun _ h => by cases h)
            let cOut := ldMergeClauses (st.cfgL.getD iL []) (st.cfgL.getD iR []) piv
            have hcOut_eq : cOut = normLDClause raw := by
              simp [cOut, ldMergeClauses, raw, hL, hR]
            have hcOut_cl : CleanLD M cOut := hcOut_eq ▸ hnorm.1
            have hcOut_mem : ∀ l : LDLit, l.var < M → (l ∈ cOut ↔ l ∈ raw) := fun l hlt => by
              rw [hcOut_eq]; exact (hnorm.2 l hlt).trans (by simp)
            dsimp only [ldSimStep, LDQResSpaceStep.next]
            rcases hfs : findSameLDSetIdx st.cfgL cOut with _ | j
            · have hfresh := findSameLDSetIdx_none hfs
              simp only [hpiv_lt, ↓reduceDIte]
              have hrepL : st.reps.getD iL 0 = st.reps[iL]'(hinv.hlen ▸ hL_lt) := by
                simp [List.getD_eq_getElem?_getD, hinv.hlen ▸ hL_lt]
              have hrepR : st.reps.getD iR 0 = st.reps[iR]'(hinv.hlen ▸ hR_lt) := by
                simp [List.getD_eq_getElem?_getD, hinv.hlen ▸ hR_lt]
              rcases hinv.hsub iL hL_lt with ⟨hkL, hsubL⟩
              rcases hinv.hsub iR hR_lt with ⟨hkR, hsubR⟩
              have hrL_eq : st.cfgR.getD (st.reps.getD iL 0) [] = st.cfgR[st.reps[iL]'(hinv.hlen ▸ hL_lt)]'hkL := by
                rw [hrepL]; simp [List.getD_eq_getElem?_getD, hkL]
              have hrR_eq : st.cfgR.getD (st.reps.getD iR 0) [] = st.cfgR[st.reps[iR]'(hinv.hlen ▸ hR_lt)]'hkR := by
                rw [hrepR]; simp [List.getD_eq_getElem?_getD, hkR]
              have hL_in_cOut : ∀ l ∈ st.cfgR[st.reps[iL]'(hinv.hlen ▸ hL_lt)]'hkL,
                  l ≠ { var := ⟨piv, hpiv_lt⟩, sign := true } → l ∈ ldClauseToProp M cOut := by
                intro l hl hne
                have hm := mem_ldClauseToProp_iff.mp (hsubL l hl)
                have hv_ne : l.var.val ≠ piv := by
                  intro hv
                  rcases hm with ⟨hs1, hmem⟩ | ⟨hs1, hmem⟩
                  · apply hne; cases l; simp at hs1; subst hs1; congr 1; exact Fin.ext hv
                  · have hp := hL_piv { var := l.var.val, pol := .neg } (hcL_idx ▸ hmem) hv
                    cases hp
                apply mem_ldClauseToProp_iff.mpr
                rcases hm with ⟨hs1, hmem⟩ | ⟨hs1, hmem⟩
                · refine Or.inl ⟨hs1, (hcOut_mem _ l.var.isLt).mpr (List.mem_append.mpr (Or.inl ?_))⟩
                  exact List.mem_filter.mpr ⟨hcL_idx ▸ hmem, by simpa using hv_ne⟩
                · refine Or.inr ⟨hs1, (hcOut_mem _ l.var.isLt).mpr (List.mem_append.mpr (Or.inl ?_))⟩
                  exact List.mem_filter.mpr ⟨hcL_idx ▸ hmem, by simpa using hv_ne⟩
              have hR_in_cOut : ∀ l ∈ st.cfgR[st.reps[iR]'(hinv.hlen ▸ hR_lt)]'hkR,
                  l ≠ { var := ⟨piv, hpiv_lt⟩, sign := false } → l ∈ ldClauseToProp M cOut := by
                intro l hl hne
                have hm := mem_ldClauseToProp_iff.mp (hsubR l hl)
                have hv_ne : l.var.val ≠ piv := by
                  intro hv
                  rcases hm with ⟨hs1, hmem⟩ | ⟨hs1, hmem⟩
                  · have hp := hR_piv { var := l.var.val, pol := .pos } (hcR_idx ▸ hmem) hv; cases hp
                  · apply hne; cases l; simp at hs1; subst hs1; congr 1; exact Fin.ext hv
                apply mem_ldClauseToProp_iff.mpr
                rcases hm with ⟨hs1, hmem⟩ | ⟨hs1, hmem⟩
                · refine Or.inl ⟨hs1, (hcOut_mem _ l.var.isLt).mpr (List.mem_append.mpr (Or.inr ?_))⟩
                  exact List.mem_filter.mpr ⟨hcR_idx ▸ hmem, by simpa using hv_ne⟩
                · refine Or.inr ⟨hs1, (hcOut_mem _ l.var.isLt).mpr (List.mem_append.mpr (Or.inr ?_))⟩
                  exact List.mem_filter.mpr ⟨hcR_idx ▸ hmem, by simpa using hv_ne⟩
              split_ifs with hpL hpR
              · simp only [Bool.not_eq_true', decide_eq_false_iff_not, hrL_eq] at hpL
                rw [hrepL]
                exact ⟨by simp [hst], ldSimInv_fresh hinv hcOut_cl hfresh hkL
                  (fun l hl => hL_in_cOut l hl (fun heq => hpL (heq ▸ hl))),
                  Nat.le_add_right _ _, fun m hm => Or.inl hm⟩
              · simp only [Bool.not_eq_true', decide_eq_false_iff_not, hrR_eq] at hpR
                rw [hrepR]
                exact ⟨by simp [hst], ldSimInv_fresh hinv hcOut_cl hfresh hkR
                  (fun l hl => hR_in_cOut l hl (fun heq => hpR (heq ▸ hl))),
                  Nat.le_add_right _ _, fun m hm => Or.inl hm⟩
              · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, hrL_eq, hrR_eq] at hpL hpR
                have hval_res : (ResConfigStep.resolve ⟨piv, hpiv_lt⟩ (st.reps.getD iL 0)
                    (st.reps.getD iR 0)).isValid cnf st.cfgR = true := by
                  simp only [ResConfigStep.isValid, hrepL, hrepR, List.getElem?_eq_some_iff.mpr ⟨hkL, rfl⟩,
                    List.getElem?_eq_some_iff.mpr ⟨hkR, rfl⟩, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hpL, hpR⟩
                have hnext_res : (ResConfigStep.resolve ⟨piv, hpiv_lt⟩ (st.reps.getD iL 0)
                    (st.reps.getD iR 0)).next st.cfgR =
                    st.cfgR ++ [exactResolvent (st.cfgR.getD (st.reps.getD iL 0) [])
                      (st.cfgR.getD (st.reps.getD iR 0) []) ⟨piv, hpiv_lt⟩] := rfl
                have hsub_res : ∀ l ∈ exactResolvent (st.cfgR.getD (st.reps.getD iL 0) [])
                    (st.cfgR.getD (st.reps.getD iR 0) []) ⟨piv, hpiv_lt⟩,
                    l ∈ ldClauseToProp M cOut := by
                  intro l hl; rw [hrL_eq, hrR_eq, mem_exactResolvent] at hl
                  rcases hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
                  · exact hL_in_cOut l h1 hne
                  · exact hR_in_cOut l h2 hne
                have hinv' := ldSimInv_appendOrReuse hinv hcOut_cl hfresh hval_res hnext_res hsub_res
                refine ⟨by simp [ldAppendOrReuse, hst]; cases findSlotOfClauseSet st.cfgR _ <;> rfl,
                  hinv', ?_, ?_⟩
                · simp only [ldAppendOrReuse]; cases findSlotOfClauseSet st.cfgR _ <;> simp
                · intro m hm; dsimp only [ldAppendOrReuse] at hm ⊢
                  cases hf2 : findSlotOfClauseSet st.cfgR _
                  · simp only [hf2] at hm ⊢
                    rw [mem_resConfigTrace_append] at hm
                    rcases hm with hm1 | hm2
                    · exact Or.inl hm1
                    · rw [← hinv.runR] at hm2
                      simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm2
                      rcases hm2 with rfl | rfl
                      · exact Or.inl (hinv.runR ▸ resConfigRun_mem_trace [] st.stepsR)
                      · exact Or.inr rfl
                  · simp only [hf2] at hm; exact Or.inl hm
            · rcases findSameLDSetIdx_some hfs with ⟨hj, hcs⟩
              exact ⟨by simp [hst], ldSimInv_reuse hinv hcOut_cl hj hcs, Nat.le_add_right _ _,
                fun m hm => Or.inl hm⟩
    | erase keep =>
        have hs' : (LDQResSpaceStep.erase keep).isValid Φ st.cfgL = true := hst ▸ hs
        simp only [LDQResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs'
        have hlt_keep : ∀ i ∈ keep, i < st.cfgL.length := hs'.2
        dsimp only [ldSimStep, LDQResSpaceStep.next]
        let cfgL' := keep.map (fun i => st.cfgL.getD i [])
        let repsRaw := keep.map (fun i => st.reps.getD i 0)
        let used := dedupList repsRaw
        let cfgR' := used.map (fun k => st.cfgR.getD k [])
        have hused_nd : used.Nodup := nodup_dedupList _
        have hused_lt : ∀ k ∈ used, k < st.cfgR.length := by
          intro k hk
          rw [mem_list_dedup_iff, List.mem_map] at hk
          rcases hk with ⟨i, hi, rfl⟩
          have hilt := hlt_keep i hi
          have hrep : st.reps.getD i 0 = st.reps[i]'(hinv.hlen ▸ hilt) := by
            simp [List.getD_eq_getElem?_getD, hinv.hlen ▸ hilt]
          rw [hrep]; exact (hinv.hsub i hilt).1
        have hval_er : (ResConfigStep.erase used).isValid cnf st.cfgR = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true hused_nd,
            List.all_eq_true.mpr fun k hk => decide_eq_true (hused_lt k hk)⟩
        have hval' : resConfigValid cnf [] (st.stepsR ++ [.erase used]) = true := by
          rw [resConfigValid_append, hinv.valR, Bool.true_and, ← hinv.runR]
          simp [resConfigValid, hval_er]
        have hrun' : cfgR' = resConfigRun [] (st.stepsR ++ [.erase used]) := by
          rw [resConfigRun_append, ← hinv.runR]; rfl
        let reps' := repsRaw.map used.idxOf
        have hlen' : reps'.length = cfgL'.length := by simp [reps', repsRaw, cfgL']
        let st' : LDSimState M := ⟨cfgL', cfgR', reps', st.stepsR ++ [.erase used]⟩
        have hinv' : LDSimInv cnf st' := by
          refine ⟨hval', hrun', hlen', ?_, ?_, ?_, ?_⟩
          · intro c hc
            rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
            have hilt := hlt_keep i hi
            have : st.cfgL.getD i [] = st.cfgL[i]'hilt := by simp [List.getD_eq_getElem?_getD, hilt]
            exact this ▸ hinv.hclean _ (List.getElem_mem hilt)
          · intro idx hidx
            have hidx_k : idx < keep.length := by simpa [st', cfgL'] using hidx
            have hilt := hlt_keep _ (List.getElem_mem hidx_k)
            have hc1 : st'.cfgL[idx]'hidx = st.cfgL[keep[idx]'hidx_k]'hilt := by
              simp [st', cfgL', List.getD_eq_getElem?_getD, hilt]
            have hr_eq : repsRaw[idx]'(by simpa [repsRaw] using hidx_k) =
                st.reps[keep[idx]'hidx_k]'(hinv.hlen ▸ hilt) := by
              simp [repsRaw, List.getD_eq_getElem?_getD, hinv.hlen ▸ hilt]
            have hrep_map : st'.reps[idx]'(hlen' ▸ hidx) =
                used.idxOf (st.reps[keep[idx]'hidx_k]'(hinv.hlen ▸ hilt)) := by
              dsimp only [st', reps']; rw [List.getElem_map, hr_eq]
            have hk_used : st.reps[keep[idx]'hidx_k]'(hinv.hlen ▸ hilt) ∈ used := by
              rw [mem_list_dedup_iff, List.mem_map]
              exact ⟨keep[idx]'hidx_k, List.getElem_mem hidx_k, by
                simp [List.getD_eq_getElem?_getD, hinv.hlen ▸ hilt]⟩
            have hk'_lt : used.idxOf (st.reps[keep[idx]'hidx_k]'(hinv.hlen ▸ hilt)) < st'.cfgR.length := by
              simpa [st', cfgR'] using List.idxOf_lt_length_of_mem hk_used
            rcases hinv.hsub (keep[idx]'hidx_k) hilt with ⟨hk_old, hsub_old⟩
            simp only [hc1, hrep_map]
            refine ⟨hk'_lt, fun l hl => ?_⟩
            have hgetR : st'.cfgR[used.idxOf (st.reps[keep[idx]'hidx_k]'(hinv.hlen ▸ hilt))]'hk'_lt =
                st.cfgR[st.reps[keep[idx]'hidx_k]'(hinv.hlen ▸ hilt)]'hk_old := by
              simp only [st', cfgR', List.getElem_map,
                List.getElem_idxOf (List.idxOf_lt_length_of_mem hk_used)]
              simp [List.getD_eq_getElem?_getD, hk_old]
            exact hsub_old l (hgetR ▸ hl)
          · intro i₁ i₂ hi₁ hi₂ heq
            have h1k : i₁ < keep.length := by simpa [st', cfgL'] using hi₁
            have h2k : i₂ < keep.length := by simpa [st', cfgL'] using hi₂
            have h1lt := hlt_keep _ (List.getElem_mem h1k)
            have h2lt := hlt_keep _ (List.getElem_mem h2k)
            have c1 : st'.cfgL[i₁]'hi₁ = st.cfgL[keep[i₁]'h1k]'h1lt := by
              simp [st', cfgL', List.getD_eq_getElem?_getD, h1lt]
            have c2 : st'.cfgL[i₂]'hi₂ = st.cfgL[keep[i₂]'h2k]'h2lt := by
              simp [st', cfgL', List.getD_eq_getElem?_getD, h2lt]
            rw [c1, c2] at heq
            have hu := hinv.hunif _ _ h1lt h2lt heq
            have r1 : st'.reps[i₁]'(hlen' ▸ hi₁) =
                used.idxOf (st.reps[keep[i₁]'h1k]'(hinv.hlen ▸ h1lt)) := by
              simp [st', reps', repsRaw, List.getD_eq_getElem?_getD, hinv.hlen ▸ h1lt]
            have r2 : st'.reps[i₂]'(hlen' ▸ hi₂) =
                used.idxOf (st.reps[keep[i₂]'h2k]'(hinv.hlen ▸ h2lt)) := by
              simp [st', reps', repsRaw, List.getD_eq_getElem?_getD, hinv.hlen ▸ h2lt]
            rw [r1, r2, hu]
          · intro m hm
            have hm_u : m < used.length := by simpa [st', cfgR'] using hm
            have hk_mem : used[m]'hm_u ∈ used := List.getElem_mem hm_u
            rw [mem_list_dedup_iff, List.mem_map] at hk_mem
            rcases hk_mem with ⟨i, hi, heq_rep⟩
            rcases List.getElem_of_mem hi with ⟨idx, hidx_k, rfl⟩
            have hilt := hlt_keep _ hi
            have hidx_L : idx < st'.cfgL.length := by simpa [st', cfgL'] using hidx_k
            refine ⟨idx, hidx_L, ?_⟩
            have hmap_eq : reps'[idx]'(hlen' ▸ hidx_L) =
                used.idxOf (st.reps.getD (keep[idx]'hidx_k) 0) := by
              simp [reps', repsRaw]
            exact hmap_eq.trans (by rw [heq_rep, idxOf_getElem_of_nodup used hused_nd m hm_u])
        refine ⟨by simp [hst], hinv', by simp, fun m hm => ?_⟩
        rw [mem_resConfigTrace_append] at hm
        rcases hm with hm1 | hm2
        · exact Or.inl hm1
        · rw [← hinv.runR] at hm2
          simp only [resConfigTrace, List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with rfl | rfl
          · exact Or.inl (hinv.runR ▸ resConfigRun_mem_trace [] st.stepsR)
          · exact Or.inr rfl
  have hfold : ∀ (Bc Bt : Nat) (cfgL : List LDClause) (st : LDSimState M) (ss : List LDQResSpaceStep),
      st.cfgL = cfgL → LDSimInv cnf st → ldResSpaceValid Φ cfgL ss = true →
      resConfigTraceClauseSpace [] st.stepsR ≤ Bc →
      resConfigTraceTotalSpace [] st.stepsR ≤ Bt →
      ldResSpaceTraceClauseSpace cfgL ss ≤ Bc →
      ldResSpaceTraceTotalSpace cfgL ss ≤ Bt →
      let st' := ss.foldl (ldSimStep cnf) st
      st'.cfgL = ldResSpaceRun cfgL ss ∧ LDSimInv cnf st' ∧
      st'.stepsR.length ≤ st.stepsR.length + ss.length ∧
      resConfigTraceClauseSpace [] st'.stepsR ≤ Bc ∧
      resConfigTraceTotalSpace [] st'.stepsR ≤ Bt := by
    intro Bc Bt cfgL st ss hst hinv hval hBc0 hBt0 hBc1 hBt1
    induction ss generalizing cfgL st with
    | nil => exact ⟨hst, hinv, Nat.le_add_right _ _, hBc0, hBt0⟩
    | cons s ss ih =>
        simp only [ldResSpaceValid, Bool.and_eq_true] at hval
        rcases hstep cfgL st s hst hinv hval.1 with ⟨hcfg1, hinv1, hlen1, htr1⟩
        have hm1 := ldSimInv_metrics hinv1
        have hmem_s : s.next cfgL ∈ ldResSpaceTrace cfgL (s :: ss) := by
          simp only [ldResSpaceTrace, List.mem_cons]
          exact Or.inr (by cases ss <;> simp [ldResSpaceTrace])
        have hBc_next : ldCfgClauseSpace (s.next cfgL) ≤ Bc :=
          Nat.le_trans ((mem_le_foldl_max_gen ldCfgClauseSpace (ldResSpaceTrace cfgL (s :: ss)) 0).1
            _ hmem_s) hBc1
        have hBt_next : ldCfgTotalSpace (s.next cfgL) ≤ Bt :=
          Nat.le_trans ((mem_le_foldl_max_gen ldCfgTotalSpace (ldResSpaceTrace cfgL (s :: ss)) 0).1
            _ hmem_s) hBt1
        have hBc1' : resConfigTraceClauseSpace [] (ldSimStep cnf st s).stepsR ≤ Bc := by
          refine resConfigTraceClauseSpace_le _ _ _ fun m hm => ?_
          rcases htr1 m hm with hm0 | rfl
          · exact cfgResClauseSpace_le_of_trace_le hm0 hBc0
          · exact Nat.le_trans hm1.1 (hcfg1 ▸ hBc_next)
        have hBt1' : resConfigTraceTotalSpace [] (ldSimStep cnf st s).stepsR ≤ Bt := by
          refine resConfigTraceTotalSpace_le _ _ _ fun m hm => ?_
          rcases htr1 m hm with hm0 | rfl
          · exact cfgResTotalSpace_le_of_trace_le hm0 hBt0
          · exact Nat.le_trans hm1.2 (hcfg1 ▸ hBt_next)
        have hBc_ss : ldResSpaceTraceClauseSpace (s.next cfgL) ss ≤ Bc :=
          ldResSpaceTraceClauseSpace_le _ _ _ fun m hm =>
            Nat.le_trans ((mem_le_foldl_max_gen ldCfgClauseSpace (ldResSpaceTrace cfgL (s :: ss)) 0).1
              m (by simp [ldResSpaceTrace, hm])) hBc1
        have hBt_ss : ldResSpaceTraceTotalSpace (s.next cfgL) ss ≤ Bt :=
          ldResSpaceTraceTotalSpace_le _ _ _ fun m hm =>
            Nat.le_trans ((mem_le_foldl_max_gen ldCfgTotalSpace (ldResSpaceTrace cfgL (s :: ss)) 0).1
              m (by simp [ldResSpaceTrace, hm])) hBt1
        rcases ih (s.next cfgL) (ldSimStep cnf st s) hcfg1 hinv1 hval.2 hBc1' hBt1' hBc_ss hBt_ss with
          ⟨hr, hi, hl, hbc, hbt⟩
        refine ⟨hr, hi, ?_, hbc, hbt⟩
        dsimp only [List.foldl_cons, List.length_cons] at *
        exact Nat.le_trans hl (by omega)
  have hBc0 : resConfigTraceClauseSpace [] init.stepsR ≤ π.clauseSpace := by
    simp [init, resConfigTraceClauseSpace, resConfigTrace, cfgResClauseSpace]
  have hBt0 : resConfigTraceTotalSpace [] init.stepsR ≤ π.totalSpace := by
    simp [init, resConfigTraceTotalSpace, resConfigTrace, cfgResTotalSpace]
  rcases hfold π.clauseSpace π.totalSpace [] init π.steps rfl hinv0 π.valid hBc0 hBt0
      (Nat.le_refl _) (Nat.le_refl _) with ⟨hrun1, hinv', hlen, hcs, htot⟩
  have hrunF : (ldSimPlan cnf π.steps).cfgL = ldResSpaceRun [] π.steps := hrun1
  have hinvF : LDSimInv cnf (ldSimPlan cnf π.steps) := hinv'
  have hlenF : (ldSimPlan cnf π.steps).stepsR.length ≤ π.steps.length := by
    simpa [ldSimPlan, init] using hlen
  have hnil : [] ∈ (ldSimPlan cnf π.steps).cfgR := by
    have hm1 : [] ∈ (ldSimPlan cnf π.steps).cfgL := hrunF ▸ π.derives_nil
    rcases List.getElem_of_mem hm1 with ⟨i, hi, heq⟩
    rcases hinvF.hsub i hi with ⟨hk, hsub⟩
    have hnil2 :
        (ldSimPlan cnf π.steps).cfgR[(ldSimPlan cnf π.steps).reps[i]'(hinvF.hlen ▸ hi)]'hk = [] := by
      cases hq :
          (ldSimPlan cnf π.steps).cfgR[(ldSimPlan cnf π.steps).reps[i]'(hinvF.hlen ▸ hi)]'hk with
      | nil => rfl
      | cons l ls =>
          have hmem := hsub l (by simp [hq])
          rw [heq, mem_ldClauseToProp_iff] at hmem
          rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    exact hnil2 ▸ List.getElem_mem hk
  exact ⟨⟨(ldSimPlan cnf π.steps).stepsR, hinvF.valR, hinvF.runR ▸ hnil⟩, hcs, htot, hlenF⟩

/-- Project any `LDQResSpaceProof (embedExistentialCNF cnf)` down to `ResConfigProof cnf`
preserving `clauseSpace`, `totalSpace`, and `length`. -/
theorem ldQResSpace_to_resConfig_existential {m : Nat} {cnf : CNF m}
    (π : LDQResSpaceProof (embedExistentialCNF cnf)) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.length ≤ π.length := by
  refine ldQRes_to_resConfig_proj ?_ ?_ ?_ π
  · intro v
    simp only [embedExistentialCNF, isExistVar, beq_iff_eq]
    constructor
    · intro hq
      by_contra hge
      have hnin : v ∉ prefixVars (embedExistentialPrefix m) := by
        simp only [embedExistentialPrefix, prefixVars, List.map_map, List.mem_map, List.mem_range]
        rintro ⟨k, hk, rfl⟩; exact hge hk
      rw [quantOf_eq_none_iff_not_mem.mpr hnin] at hq; cases hq
    · intro hv; simp [quantOf_embedExistentialPrefix, hv]
  · intro v hu
    exfalso
    exact quantOf_embedExistentialPrefix_ne_univ m v (beq_iff_eq.mp hu)
  · intro qc hqc _
    rcases List.mem_map.mp hqc with ⟨B, hB, rfl⟩
    exact ⟨B, hB, fun l hl => List.mem_map_of_mem hl⟩

/-- Tree-like `Tree-Q-Res` Horton–Strahler space lower bound on `embedExistentialCNF` of tree
pebbling formulas (`h / 2 ≤ π.strahlerSpace + 1` and `h / 2 ≤ πbb.slotSpace + 1`). -/
theorem qbf_pebXor_tree_clauseSpace_lb (h : Nat) (hh : 1 ≤ h) :
    (∀ π : TreeQResProof (embedExistentialCNF (pebXorCNF (treePebDAG h hh))),
      h / 2 ≤ π.strahlerSpace + 1) ∧
    (∀ π : TreeQResBBProof (embedExistentialCNF (pebXorCNF (treePebDAG h hh))),
      h / 2 ≤ π.slotSpace + 1) := by
  refine ⟨fun π => ?_, fun πbb => ?_⟩
  · rcases qResSpace_to_resConfig_existential π.toQResSpace with ⟨πr, hcs, _, _, _⟩
    exact Nat.le_trans (pebXorCNF_tree_clauseSpace_lb h hh πr)
      (Nat.le_trans hcs (treeQRes_to_qResSpace_spec π).1)
  · rcases treeQResBB_to_treeQRes πbb with ⟨π, hst⟩
    rcases qResSpace_to_resConfig_existential π.toQResSpace with ⟨πr, hcs, _, _, _⟩
    have hle := Nat.le_trans (pebXorCNF_tree_clauseSpace_lb h hh πr)
      (Nat.le_trans hcs (treeQRes_to_qResSpace_spec π).1)
    omega

/-- Quadratic `n ^ 2 / 4` total-space lower bound on `embedExistentialCNF (phpCNF n)` across
`Q-Res`, `QU-Res`, `∀Exp+Res`, and `LD-Q-Res`. -/
theorem qbf_php_totalSpace_lb (n : Nat) :
    (∀ π : QResSpaceProof (embedExistentialCNF (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∀ π : QUResSpaceProof (embedExistentialCNF (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∀ π : ForallExpSpaceProof (embedExistentialCNF (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∀ π : LDQResSpaceProof (embedExistentialCNF (phpCNF n)), n ^ 2 / 4 ≤ π.totalSpace) := by
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_, fun π => ?_⟩
  · rcases qResSpace_to_resConfig_existential π with ⟨πr, _, htot, _, _⟩
    exact Nat.le_trans (php_totalSpace_sharp_lb n πr) htot
  · rcases quResSpace_to_resConfig_existential π with ⟨πr, _, htot, _, _⟩
    exact Nat.le_trans (php_totalSpace_sharp_lb n πr) htot
  · rcases forallExpSpace_to_resConfig_existential π with ⟨πr, _, htot, _, _⟩
    exact Nat.le_trans (php_totalSpace_sharp_lb n πr) htot
  · rcases ldQResSpace_to_resConfig_existential π with ⟨πr, _, htot, _⟩
    exact Nat.le_trans (php_totalSpace_sharp_lb n πr) htot

/-- Bounded-width expander Tseitin space lower bounds (`m / 4832 - 3 ≤ clauseSpace` and
`(m / 4832 - 3) ^ 2 / 8 ≤ totalSpace`) lifted to `embedExistentialCNF` across `Q-Res`,
`QU-Res`, `∀Exp+Res`, and `LD-Q-Res`. -/
theorem qbf_tseitin_space_lb (m : Nat) (hm : 1208 ≤ m) :
    ∃ b : Fin (2 * m) → Bool,
      let Φ := embedExistentialCNF
        (expanderTseitin3CNF (explicitExpanderMat m)
          (explicitExpanderMat_exactRowWeight m (Nat.le_trans (Nat.le_add_right 8 1200) hm)) b)
      evalPCNF Φ = false ∧
      (∀ π : QResSpaceProof Φ,
        m / 4832 - 3 ≤ π.clauseSpace ∧ (m / 4832 - 3) ^ 2 / 8 ≤ π.totalSpace) ∧
      (∀ π : QUResSpaceProof Φ,
        m / 4832 - 3 ≤ π.clauseSpace ∧ (m / 4832 - 3) ^ 2 / 8 ≤ π.totalSpace) ∧
      (∀ π : ForallExpSpaceProof Φ,
        m / 4832 - 3 ≤ π.clauseSpace ∧ (m / 4832 - 3) ^ 2 / 8 ≤ π.totalSpace) ∧
      (∀ π : LDQResSpaceProof Φ,
        m / 4832 - 3 ≤ π.clauseSpace ∧ (m / 4832 - 3) ^ 2 / 8 ≤ π.totalSpace) := by
  rcases linear_totalSpace_of_high_clause_width_or_sensitivity.2.2.2 m hm with ⟨b, hunsat, hres, _⟩
  refine ⟨b, (evalPCNF_embedExistentialCNF _).mpr hunsat, ?_, ?_, ?_, ?_⟩
  · intro π
    rcases qResSpace_to_resConfig_existential π with ⟨πr, hcs, htot, _, _⟩
    have hpr := resConfig_toResSpace_preserves πr
    have hlb := hres πr.toResSpace
    exact ⟨Nat.le_trans hlb.1 (hpr.2.1 ▸ hcs), Nat.le_trans hlb.2 (hpr.2.2 ▸ htot)⟩
  · intro π
    rcases quResSpace_to_resConfig_existential π with ⟨πr, hcs, htot, _, _⟩
    have hpr := resConfig_toResSpace_preserves πr
    have hlb := hres πr.toResSpace
    exact ⟨Nat.le_trans hlb.1 (hpr.2.1 ▸ hcs), Nat.le_trans hlb.2 (hpr.2.2 ▸ htot)⟩
  · intro π
    rcases forallExpSpace_to_resConfig_existential π with ⟨πr, hcs, htot, _, _⟩
    have hpr := resConfig_toResSpace_preserves πr
    have hlb := hres πr.toResSpace
    exact ⟨Nat.le_trans hlb.1 (hpr.2.1 ▸ hcs), Nat.le_trans hlb.2 (hpr.2.2 ▸ htot)⟩
  · intro π
    rcases ldQResSpace_to_resConfig_existential π with ⟨πr, hcs, htot, _⟩
    have hpr := resConfig_toResSpace_preserves πr
    have hlb := hres πr.toResSpace
    exact ⟨Nat.le_trans hlb.1 (hpr.2.1 ▸ hcs), Nat.le_trans hlb.2 (hpr.2.2 ▸ htot)⟩

end PNP.QBFExistentialSpaceBridge

