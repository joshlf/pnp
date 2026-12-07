/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import PNP.KrajicekResKWPHPLowerBoundCore

/-!
# Krajíček `Res(k)` Switching on `WPHP(2n, n)` & Exponential Lower Bound Core

This module completes the core switching-lemma and decision-tree-to-DAG-Resolution bridge
for Krajíček's exponential lower bound against constant-width `Res(k)` refutations of
`wphpSurplusCNF (2 * n) n`:

## External Prior-Art Attribution

- External open-source formalizations such as `cslib-community/cslib-frontier` and
  `open-goat/pequalnp-proofs` formalize propositional PHP variants and small linear/semantic
  PHP bounds in Lean 4 / Mathlib.
- All hole-injective `injClean` switching trees, Fubini-conditioned avoidance bounds,
  injectivity-clause-assisted DAG Resolution width reductions, and the resulting `2^{⌊√n⌋}`
  fixed-`k` `Res(k)` lower bound `krajicek_resK_wphp_lower_bound_core` are built on
  `PNP.KrajicekResKWPHPLowerBoundCore`, `PNP.ResKSwitchingCore`, and `PNP.AC0FregePHPLowerBound`.

## Main Components

1. **Section 1 (`injClean` Switching Trees & Fubini Avoidance Bounds):**
   - `HoleInjective`, `injCleanApply`, `greedyHoleBlocks`, `blockWitness`, and `InjSwitchNode`
     construct deterministic hole-splitting decision trees of height `O(√n · polylog n)`
     whose failure predicate is bounded on `holeSpace n G` via `holeSubSpace_fubini` and
     `holeSubSpace_blocks_avoid_count`.
2. **Section 2 (Injective Decision Tree Height to Restricted DAG Resolution Width):**
   - `wphp_injDt_height_to_dagRes_width` converts any `ResKProof k (wphpSurplusCNF (2 * n) n)`
     whose `holeRes`-restricted lines are simulated on `HoleInjective` assignments by trees of
     height `≤ h` into a `DAGResProof` of width `≤ max (2 * krD n) (3 * h)`.
3. **Section 3 (Krajíček Fixed-`k` `Res(k)` Exponential Lower Bound Core):**
   - `krajicek_resK_wphp_lower_bound_core` shows that for every fixed `k : Nat`, there exists
     `N₀ ≥ 2 ^ 20` such that for all `n ≥ N₀`, every `ResKProof k (wphpSurplusCNF (2 * n) n)` has
     `2 ^ (natRoot 2 n) < π.symbolSize`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekResKWPHPSwitchCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ResKSwitchingCore hiding countTrue sumMap
open PNP.WeakPigeonholeComposition
open PNP.BussPudlakLiarGame
open PNP.AC0FregePHPLowerBound
open PNP.KrajicekResKWPHPExpanderCore
open PNP.KrajicekResKWPHPLowerBound

/-! ## Section 1: `injClean` Switching Trees & Fubini Avoidance Bounds -/

/-- Hole-injectivity predicate on total `2 * n * n` assignments: no hole `j` accepts two
distinct pigeons `p₁ < p₂`. -/
def HoleInjective (n : Nat) (a : Assignment (2 * n * n)) : Prop :=
  ∀ (p₁ p₂ : Fin (2 * n)) (j : Fin n), p₁.val < p₂.val →
    (!(a (wphpVar (2 * n) n p₁ j) && a (wphpVar (2 * n) n p₂ j))) = true

private theorem mem_holeOpts_some_iff {n : Nat} (G : SparseWPHPGraph n)
    (j : Fin n) (p : Fin (2 * n)) :
    some p ∈ holeOpts n G j ↔ p ∈ holeNbrs G j := by
  dsimp only [holeOpts]
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q, hq, hqe⟩ | hrep)
    · injection hqe with hp; exact hp ▸ hq
    · have h := (List.mem_replicate.mp hrep).2; cases h
  · intro hp; exact Or.inl ⟨p, hp, rfl⟩

private theorem patchAssign_holeRes_inj_prop {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (a : Assignment (2 * n * n)) (ha : HoleInjective n a) :
    HoleInjective n (patchAssign (holeRes n hn0 G u) a) :=
  fun p₁ p₂ j hlt => patchAssign_holeRes_inj hn0 G u a ha p₁ p₂ j hlt

private theorem cleanDNF_eval_local {N : Nat} (F : ResKDNF N) (a : Assignment N) :
    (cleanDNF F).eval a = F.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [ResKDNF.eval_eq_true_iff, ResKDNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t', ht', hev'⟩
    dsimp only [cleanDNF] at ht'
    obtain ⟨t, htF, hteq⟩ := List.mem_map.mp ht'
    have htF' := (List.mem_filter.mp htF).1
    refine ⟨t, htF', ?_⟩
    rw [ResKTerm.eval_eq_true_iff] at hev' ⊢
    intro l hl
    exact hev' l (hteq ▸ mem_dedupLits.mpr hl)
  · rintro ⟨t, htF, hev⟩
    by_cases hnt : isNonTautClause t = true
    · refine ⟨dedupLits t, List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨htF, hnt⟩, rfl⟩, ?_⟩
      rw [ResKTerm.eval_eq_true_iff] at hev ⊢
      intro l hl
      exact hev l (mem_dedupLits.mp hl)
    · exfalso
      dsimp only [isNonTautClause] at hnt
      have hnot : ∃ l ∈ t, memBool (negLit l) t = true := by
        by_contra hnone
        have hall : t.all (fun l => !(memBool (negLit l) t)) = true :=
          List.all_eq_true.mpr fun l hl => by
            cases hm : memBool (negLit l) t with
            | false => rfl
            | true => exact False.elim (hnone ⟨l, hl, hm⟩)
        exact hnt hall
      obtain ⟨l, hl, hm⟩ := hnot
      have hneg : negLit l ∈ t := kr_memBool_iff.mp hm
      rw [ResKTerm.eval_eq_true_iff] at hev
      have hl1 := hev l hl
      have hl2 := hev (negLit l) hneg
      rcases l with ⟨v, (_ | _)⟩
      · simp only [Lit.eval, negLit] at hl1 hl2
        cases hav : a v <;> rw [hav] at hl1 hl2 <;> simp at hl1 hl2
      · simp only [Lit.eval, negLit] at hl1 hl2
        cases hav : a v <;> rw [hav] at hl1 hl2 <;> simp at hl1 hl2

private theorem nodup_dedupLits_sw {α : Type} [DecidableEq α] :
    ∀ xs : List α, (dedupLits xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [dedupLits]
      by_cases hx : memBool x xs = true
      · simp only [hx, ↓reduceIte]; exact nodup_dedupLits_sw xs
      · have hxf : memBool x xs = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        exact ⟨fun hm => (kr_memBool_false_iff.mp hxf) (mem_dedupLits.mp hm), nodup_dedupLits_sw xs⟩

private theorem length_dedupLits_le_sw {α : Type} [DecidableEq α] :
    ∀ xs : List α, (dedupLits xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [dedupLits]
      by_cases hx : memBool x xs = true
      · simp only [hx, ↓reduceIte, List.length_cons]
        exact Nat.le_trans (length_dedupLits_le_sw xs) (Nat.le_succ _)
      · have hxf : memBool x xs = false := Bool.eq_false_iff.mpr hx
        simp only [hxf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ (length_dedupLits_le_sw xs)

private def holeChoiceRes (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) : PartialRes (2 * n * n) :=
  fun v =>
    let p := decodeWphpPigeon hn0 v
    let j := decodeWphpHole hn0 v
    if !G.adj p j then some false
    else match choices.find? (fun q => decide (q.1 = j)) with
      | some (_, some p₀) => some (decide (p = p₀))
      | some (_, none) => some false
      | none => none

private def hasPosHoleClash (n : Nat) (hn0 : 0 < n) (t : ResKTerm (2 * n * n)) : Bool :=
  t.any fun l₁ =>
    l₁.sign && t.any fun l₂ =>
      l₂.sign && decide (decodeWphpHole hn0 l₁.var = decodeWphpHole hn0 l₂.var) &&
        decide (l₁.var ≠ l₂.var)

private def injCleanApply (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (F : ResKDNF (2 * n * n)) :
    ResKDNF (2 * n * n) :=
  (cleanDNF (applyResDNF (holeChoiceRes n hn0 G choices) F)).filter
    (fun t => !(hasPosHoleClash n hn0 t))

private theorem hasPosHoleClash_eval_false {n : Nat} (hn0 : 0 < n) {t : ResKTerm (2 * n * n)}
    (hcl : hasPosHoleClash n hn0 t = true) {a : Assignment (2 * n * n)}
    (ha : HoleInjective n a) : t.eval a = false := by
  dsimp only [hasPosHoleClash] at hcl
  obtain ⟨l₁, hl₁, hs₁⟩ := List.any_eq_true.mp hcl
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hs₁
  obtain ⟨hl₁s, l₂, hl₂, ⟨⟨hl₂s, hj⟩, hneq⟩⟩ := hs₁
  by_contra hnt
  have ht : t.eval a = true := Bool.eq_true_of_not_eq_false hnt
  rw [ResKTerm.eval_eq_true_iff] at ht
  have he1 := ht l₁ hl₁
  have he2 := ht l₂ hl₂
  rcases l₁ with ⟨v₁, s₁⟩; rcases l₂ with ⟨v₂, s₂⟩
  dsimp only at hl₁s hl₂s hj hneq
  subst hl₁s; subst hl₂s
  dsimp only [Lit.eval] at he1 he2
  simp only [beq_true] at he1 he2
  let p₁ := decodeWphpPigeon hn0 v₁
  let p₂ := decodeWphpPigeon hn0 v₂
  let j := decodeWphpHole hn0 v₁
  have hv₁ : v₁ = wphpVar (2 * n) n p₁ j := (wphpVar_decode hn0 v₁).symm
  have hv₂ : v₂ = wphpVar (2 * n) n p₂ j := by
    have h := (wphpVar_decode hn0 v₂).symm
    rwa [← hj] at h
  have hpne : p₁ ≠ p₂ := fun hp => hneq (hv₁.trans (hp ▸ hv₂.symm))
  rcases Nat.lt_or_gt_of_ne (fun he => hpne (Fin.ext he)) with hlt | hlt
  · have hinj := ha p₁ p₂ j hlt
    rw [← hv₁, ← hv₂, he1, he2] at hinj
    cases hinj
  · have hinj := ha p₂ p₁ j hlt
    rw [← hv₁, ← hv₂, he1, he2] at hinj
    cases hinj

private def AgreeChoices {n : Nat} (_hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (a : Assignment (2 * n * n)) : Prop :=
  (∀ (p : Fin (2 * n)) (j : Fin n), G.adj p j = false → a (wphpVar (2 * n) n p j) = false) ∧
  ∀ q ∈ choices, match q.2 with
    | some p₀ => a (wphpVar (2 * n) n p₀ q.1) = true ∧
        ∀ p' : Fin (2 * n), p' ≠ p₀ → a (wphpVar (2 * n) n p' q.1) = false
    | none => ∀ p : Fin (2 * n), a (wphpVar (2 * n) n p q.1) = false

private theorem patchAssign_holeChoiceRes_eq {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) {a : Assignment (2 * n * n)}
    (hag : AgreeChoices hn0 G choices a) :
    patchAssign (holeChoiceRes n hn0 G choices) a = a := by
  funext v
  let p := decodeWphpPigeon hn0 v
  let j := decodeWphpHole hn0 v
  have hv : v = wphpVar (2 * n) n p j := (wphpVar_decode hn0 v).symm
  dsimp only [patchAssign, holeChoiceRes]
  change (if !G.adj p j then some false
    else match choices.find? (fun q => decide (q.1 = j)) with
      | some (_, some p₀) => some (decide (p = p₀))
      | some (_, none) => some false
      | none => none).getD (a v) = a v
  by_cases hadj : G.adj p j = false
  · simp only [hadj, Bool.not_false, ↓reduceIte, Option.getD_some]
    exact (hv ▸ hag.1 p j hadj).symm
  · have hadjt : G.adj p j = true := Bool.eq_true_of_not_eq_false hadj
    simp only [hadjt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hf : choices.find? (fun q => decide (q.1 = j)) with
    | none => rfl
    | some q =>
        have hq_mem : q ∈ choices := List.mem_of_find?_eq_some hf
        have hqj : q.1 = j :=
          of_decide_eq_true (List.find?_some (p := fun q : Fin n × Option (Fin (2 * n)) => decide (q.1 = j)) hf)
        have hqp := hag.2 q hq_mem
        rcases q with ⟨qf, (none | p₀)⟩
        · dsimp only at hqj hqp; rw [hqj] at hqp
          exact (hv ▸ hqp p).symm
        · dsimp only at hqj hqp; rw [hqj] at hqp
          by_cases hp : p = p₀
          · simp only [hp, decide_true, Option.getD_some]
            exact (hv ▸ (hp ▸ hqp.1)).symm
          · simp only [hp, decide_false, Option.getD_some]
            exact (hv ▸ hqp.2 p hp).symm

private theorem injCleanApply_eval {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (F : ResKDNF (2 * n * n))
    {a : Assignment (2 * n * n)} (ha : HoleInjective n a) (hag : AgreeChoices hn0 G choices a) :
    (injCleanApply n hn0 G choices F).eval a = F.eval a := by
  dsimp only [injCleanApply]
  have hf_eq :
      ResKDNF.eval ((cleanDNF (applyResDNF (holeChoiceRes n hn0 G choices) F)).filter
        (fun t => !(hasPosHoleClash n hn0 t))) a =
      ResKDNF.eval (cleanDNF (applyResDNF (holeChoiceRes n hn0 G choices) F)) a := by
    apply Bool.eq_iff_iff.mpr
    rw [ResKDNF.eval_eq_true_iff, ResKDNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, hev⟩; exact ⟨t, (List.mem_filter.mp ht).1, hev⟩
    · rintro ⟨t, ht, hev⟩
      by_cases hcl : hasPosHoleClash n hn0 t = true
      · rw [hasPosHoleClash_eval_false hn0 hcl ha] at hev; cases hev
      · have hclf : hasPosHoleClash n hn0 t = false := Bool.eq_false_iff.mpr hcl
        exact ⟨t, List.mem_filter.mpr ⟨ht, by simp [hclf]⟩, hev⟩
  rw [hf_eq, cleanDNF_eval_local, applyResDNF_eval, patchAssign_holeChoiceRes_eq hn0 G choices hag]

private theorem mem_injCleanApply_props {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (F : ResKDNF (2 * n * n)) {k : Nat}
    (hk : ∀ t ∈ F, t.length ≤ k) :
    ∀ t ∈ injCleanApply n hn0 G choices F,
      t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ k ∧ hasPosHoleClash n hn0 t = false ∧
      ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true ∧
        choices.find? (fun q => decide (q.1 = decodeWphpHole hn0 l.var)) = none := by
  intro t ht
  dsimp only [injCleanApply, cleanDNF] at ht
  obtain ⟨htc, hcl⟩ := List.mem_filter.mp ht
  have hclf : hasPosHoleClash n hn0 t = false := by simpa using hcl
  obtain ⟨t₁, ht₁f, ht₁eq⟩ := List.mem_map.mp htc
  obtain ⟨ht₁m, hnt₁⟩ := List.mem_filter.mp ht₁f
  dsimp only [applyResDNF] at ht₁m
  obtain ⟨t₀, ht₀F, ht₀r⟩ := List.mem_filterMap.mp ht₁m
  dsimp only [applyResTerm] at ht₀r
  by_cases hkill : t₀.any (litKilledBy (holeChoiceRes n hn0 G choices)) = true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hkill h)] at ht₀r; cases ht₀r
  · have hkf : t₀.any (litKilledBy (holeChoiceRes n hn0 G choices)) = false :=
      Bool.eq_false_iff.mpr hkill
    rw [hkf] at ht₀r; simp only [Bool.false_eq_true, ↓reduceIte] at ht₀r
    injection ht₀r with ht₁def
    subst ht₁eq
    have hnodup : (dedupLits t₁).Nodup := nodup_dedupLits_sw t₁
    have hnt_d : isNonTautClause (dedupLits t₁) = true := by
      dsimp only [isNonTautClause] at hnt₁ ⊢
      rw [List.all_eq_true] at hnt₁ ⊢
      intro l hl
      have hnt := hnt₁ l (mem_dedupLits.mp hl)
      cases hm : memBool (negLit l) (dedupLits t₁) with
      | false => rfl
      | true =>
          have hmem : negLit l ∈ t₁ := mem_dedupLits.mp (kr_memBool_iff.mp hm)
          rw [kr_memBool_iff.mpr hmem] at hnt
          cases hnt
    have hlen : (dedupLits t₁).length ≤ k := by
      have h1 : (dedupLits t₁).length ≤ t₁.length := length_dedupLits_le_sw t₁
      have h2 : t₁.length ≤ t₀.length := by
        rw [← ht₁def]; exact List.length_filter_le _ _
      exact Nat.le_trans h1 (Nat.le_trans h2 (hk t₀ ht₀F))
    refine ⟨hnodup, hnt_d, hlen, hclf, fun l hl => ?_⟩
    have hl₁ : l ∈ t₁ := mem_dedupLits.mp hl
    rw [← ht₁def] at hl₁
    obtain ⟨hl₀, hnsat⟩ := List.mem_filter.mp hl₁
    have hnk : litKilledBy (holeChoiceRes n hn0 G choices) l = false :=
      Bool.eq_false_iff.mpr fun h => hkill (List.any_eq_true.mpr ⟨l, hl₀, h⟩)
    have hns : litSatBy (holeChoiceRes n hn0 G choices) l = false := by simpa using hnsat
    have hnone : holeChoiceRes n hn0 G choices l.var = none := by
      cases hc : holeChoiceRes n hn0 G choices l.var with
      | none => rfl
      | some b =>
          cases heq : b == l.sign with
          | true =>
              have hs : litSatBy (holeChoiceRes n hn0 G choices) l = true := by
                dsimp only [litSatBy]; rw [hc]; exact heq
              rw [hs] at hns; cases hns
          | false =>
              have hk' : litKilledBy (holeChoiceRes n hn0 G choices) l = true := by
                dsimp only [litKilledBy]; rw [hc]
                rcases l with ⟨lv, ls⟩
                cases b <;> cases ls <;> simp at heq ⊢
              rw [hk'] at hnk; cases hnk
    dsimp only [holeChoiceRes] at hnone
    by_cases hadj : G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = false
    · simp only [hadj, Bool.not_false, ↓reduceIte] at hnone; cases hnone
    · have hadjt : G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true :=
        Bool.eq_true_of_not_eq_false hadj
      simp only [hadjt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnone
      refine ⟨hadjt, ?_⟩
      cases hf : choices.find? (fun q => decide (q.1 = decodeWphpHole hn0 l.var)) with
      | none => rfl
      | some q =>
          rw [hf] at hnone
          rcases q with ⟨qf, (none | p₀)⟩ <;> simp at hnone

private theorem mem_injCleanApply_shrink {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    {choices : List (Fin n × Option (Fin (2 * n)))} {F : ResKDNF (2 * n * n)}
    {k : Nat} (hk : ∀ t ∈ F, t.length ≤ k + 1)
    (hdrop : ∀ t₀ ∈ F, ∃ l ∈ t₀,
      choices.find? (fun q => decide (q.1 = decodeWphpHole hn0 l.var)) ≠ none) :
    ∀ t ∈ injCleanApply n hn0 G choices F, t.length ≤ k := by
  intro t ht
  dsimp only [injCleanApply, cleanDNF] at ht
  obtain ⟨htc, _⟩ := List.mem_filter.mp ht
  obtain ⟨t₁, ht₁f, ht₁eq⟩ := List.mem_map.mp htc
  obtain ⟨ht₁m, _⟩ := List.mem_filter.mp ht₁f
  dsimp only [applyResDNF] at ht₁m
  obtain ⟨t₀, ht₀F, ht₀r⟩ := List.mem_filterMap.mp ht₁m
  dsimp only [applyResTerm] at ht₀r
  by_cases hkill : t₀.any (litKilledBy (holeChoiceRes n hn0 G choices)) = true
  · rw [ite_eq_left_iff.mpr (fun h => absurd hkill h)] at ht₀r; cases ht₀r
  · have hkf : t₀.any (litKilledBy (holeChoiceRes n hn0 G choices)) = false :=
      Bool.eq_false_iff.mpr hkill
    rw [hkf] at ht₀r; simp only [Bool.false_eq_true, ↓reduceIte] at ht₀r
    injection ht₀r with ht₁def
    subst ht₁eq
    obtain ⟨l₀, hl₀t, hl₀ch⟩ := hdrop t₀ ht₀F
    have hsat₀ : litSatBy (holeChoiceRes n hn0 G choices) l₀ = true := by
      have hnk : litKilledBy (holeChoiceRes n hn0 G choices) l₀ = false :=
        Bool.eq_false_iff.mpr fun h => hkill (List.any_eq_true.mpr ⟨l₀, hl₀t, h⟩)
      have hsome : holeChoiceRes n hn0 G choices l₀.var ≠ none := by
        dsimp only [holeChoiceRes]
        by_cases hadj : G.adj (decodeWphpPigeon hn0 l₀.var) (decodeWphpHole hn0 l₀.var) = false
        · simp [hadj]
        · have hadjt : G.adj (decodeWphpPigeon hn0 l₀.var) (decodeWphpHole hn0 l₀.var) = true :=
            Bool.eq_true_of_not_eq_false hadj
          simp only [hadjt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hf : choices.find? (fun q => decide (q.1 = decodeWphpHole hn0 l₀.var)) with
          | none => exact absurd hf hl₀ch
          | some q =>
              rcases q with ⟨qf, (none | p₀)⟩ <;> simp
      cases hc : holeChoiceRes n hn0 G choices l₀.var with
      | none => exact absurd hc hsome
      | some b =>
          dsimp only [litSatBy, litKilledBy] at hnk ⊢
          rw [hc] at hnk ⊢
          dsimp only at hnk ⊢
          cases hb : b == l₀.sign with
          | true => rfl
          | false =>
              rcases l₀ with ⟨l₀v, l₀s⟩
              cases b <;> cases l₀s <;> simp at hb hnk
    have hlen_lt_of : ∀ (xs : List (Lit (2 * n * n))) (p : Lit (2 * n * n) → Bool),
        (∃ x ∈ xs, p x = false) → (xs.filter p).length < xs.length := by
      intro xs p ⟨x₀, hx₀, hpf⟩
      induction xs with
      | nil => cases hx₀
      | cons y ys ih =>
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hx₀ with rfl | hys
          · simp only [hpf, Bool.false_eq_true, ↓reduceIte]
            exact Nat.lt_succ_of_le (List.length_filter_le _ _)
          · have hlt := ih hys
            cases py : p y with
            | false => simp only [py, Bool.false_eq_true, ↓reduceIte]; omega
            | true => simp only [py, ↓reduceIte, List.length_cons]; omega
    have hlen_lt : t₁.length < t₀.length := by
      rw [← ht₁def]
      exact hlen_lt_of t₀ (fun l => !(litSatBy (holeChoiceRes n hn0 G choices) l))
        ⟨l₀, hl₀t, by simp [hsat₀]⟩
    have h1 : (dedupLits t₁).length ≤ t₁.length := length_dedupLits_le_sw t₁
    have ht₀len := hk t₀ ht₀F
    omega

private def termHoles (n : Nat) (hn0 : 0 < n) (t : ResKTerm (2 * n * n)) : List (Fin n) :=
  dedupLits (t.map (fun l => decodeWphpHole hn0 l.var))

private theorem termHoles_nodup {n : Nat} (hn0 : 0 < n) (t : ResKTerm (2 * n * n)) :
    (termHoles n hn0 t).Nodup :=
  nodup_dedupLits_sw _

private theorem mem_termHoles_iff {n : Nat} (hn0 : 0 < n) {t : ResKTerm (2 * n * n)} {j : Fin n} :
    j ∈ termHoles n hn0 t ↔ ∃ l ∈ t, decodeWphpHole hn0 l.var = j := by
  dsimp only [termHoles]
  rw [mem_dedupLits, List.mem_map]

private theorem termHoles_length_le {n : Nat} (hn0 : 0 < n) (t : ResKTerm (2 * n * n)) :
    (termHoles n hn0 t).length ≤ t.length :=
  Nat.le_trans (length_dedupLits_le_sw _) (by simp)

private theorem one_le_termHoles_of_ne_nil {n : Nat} (hn0 : 0 < n) {t : ResKTerm (2 * n * n)}
    (ht : t ≠ []) : 1 ≤ (termHoles n hn0 t).length := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil t ht
  exact List.length_pos_of_ne_nil
    (List.ne_nil_of_mem ((mem_termHoles_iff hn0).mpr ⟨l, hl, rfl⟩))

private def greedyHoleBlocksAux (n : Nat) (hn0 : 0 < n) :
    ResKDNF (2 * n * n) → List (Fin n) → List (ResKTerm (2 * n * n))
  | [], _ => []
  | t :: ts, used =>
      let hs := termHoles n hn0 t
      if hs.any (fun j => memBool j used) then greedyHoleBlocksAux n hn0 ts used
      else t :: greedyHoleBlocksAux n hn0 ts (hs ++ used)

private def greedyHoleBlocks (n : Nat) (hn0 : 0 < n) (F : ResKDNF (2 * n * n)) :
    List (ResKTerm (2 * n * n)) :=
  greedyHoleBlocksAux n hn0 F []

private theorem greedyHoleBlocksAux_props {n : Nat} (hn0 : 0 < n) :
    ∀ (F : ResKDNF (2 * n * n)) (used : List (Fin n)),
      used.Nodup →
      let bs := greedyHoleBlocksAux n hn0 F used
      (∀ b ∈ bs, b ∈ F) ∧
      ((bs.flatMap (termHoles n hn0)) ++ used).Nodup ∧
      ∀ t ∈ F, t = [] ∨ ∃ l ∈ t,
        decodeWphpHole hn0 l.var ∈ bs.flatMap (termHoles n hn0) ++ used
  | [], used, hused =>
      ⟨(fun _ h => by cases h), (by simpa [greedyHoleBlocksAux] using hused), (fun _ h => by cases h)⟩
  | t :: ts, used, hused => by
      dsimp only [greedyHoleBlocksAux]
      let hs := termHoles n hn0 t
      by_cases hany : hs.any (fun j => memBool j used) = true
      · rw [ite_eq_left_iff.mpr (fun h => absurd hany h)]
        have ih := greedyHoleBlocksAux_props hn0 ts used hused
        refine ⟨fun b hb => List.mem_cons_of_mem _ (ih.1 b hb), ih.2.1, fun t' ht' => ?_⟩
        rcases List.mem_cons.mp ht' with rfl | ht's
        · obtain ⟨j, hj_hs, hj_u⟩ := List.any_eq_true.mp hany
          obtain ⟨l, hl, hlj⟩ := (mem_termHoles_iff hn0).mp hj_hs
          exact Or.inr ⟨l, hl, List.mem_append_right _ (hlj ▸ kr_memBool_iff.mp hj_u)⟩
        · exact ih.2.2 t' ht's
      · have hanyf : hs.any (fun j => memBool j used) = false := Bool.eq_false_iff.mpr hany
        rw [ite_eq_right_iff.mpr (fun h => absurd h hany)]
        have hdisj : ∀ x ∈ hs, ∀ y ∈ used, x ≠ y := fun x hx y hy heq => by
          subst heq
          have ht' : hs.any (fun j => memBool j used) = true :=
            List.any_eq_true.mpr ⟨x, hx, kr_memBool_iff.mpr hy⟩
          rw [ht'] at hanyf; cases hanyf
        have hu'_nd : (hs ++ used).Nodup :=
          List.nodup_append.mpr ⟨termHoles_nodup hn0 t, hused, hdisj⟩
        have ih := greedyHoleBlocksAux_props hn0 ts (hs ++ used) hu'_nd
        refine ⟨fun b hb => ?_, ?_, fun t' ht' => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hbs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih.1 b hbs)
        · rw [List.flatMap_cons]
          have hnod_flat :
              ((greedyHoleBlocksAux n hn0 ts (hs ++ used)).flatMap (termHoles n hn0) ++
                (hs ++ used)).Nodup := ih.2.1
          have hnod_split := List.nodup_append.mp hnod_flat
          refine List.nodup_append.mpr ⟨?_, hused, fun x hx y hy heq' => ?_⟩
          · refine List.nodup_append.mpr ⟨termHoles_nodup hn0 t, hnod_split.1, fun x hx y hy heq' => ?_⟩
            exact hnod_split.2.2 y hy x (List.mem_append_left _ hx) heq'.symm
          · rcases List.mem_append.mp hx with hxh | hxf
            · exact hdisj x hxh y hy heq'
            · exact hnod_split.2.2 x hxf y (List.mem_append_right _ hy) heq'
        · rcases List.mem_cons.mp ht' with rfl | ht's
          · cases t' with
            | nil => exact Or.inl rfl
            | cons l₀ _ =>
                refine Or.inr ⟨l₀, List.mem_cons_self, List.mem_append_left _ ?_⟩
                rw [List.flatMap_cons]
                refine List.mem_append_left _ ((mem_termHoles_iff hn0).mpr ?_)
                exact ⟨l₀, List.mem_cons_self, rfl⟩
          · rcases ih.2.2 t' ht's with hnil | ⟨l, hl, hmem⟩
            · exact Or.inl hnil
            · refine Or.inr ⟨l, hl, ?_⟩
              rw [List.flatMap_cons]
              rcases List.mem_append.mp hmem with h1 | h2
              · exact List.mem_append_left _ (List.mem_append_right _ h1)
              · rcases List.mem_append.mp h2 with h2a | h2b
                · exact List.mem_append_left _ (List.mem_append_left _ h2a)
                · exact List.mem_append_right _ h2b

private theorem greedyHoleBlocks_props {n : Nat} (hn0 : 0 < n) (F : ResKDNF (2 * n * n)) :
    let bs := greedyHoleBlocks n hn0 F
    (∀ b ∈ bs, b ∈ F) ∧
    (bs.flatMap (termHoles n hn0)).Nodup ∧
    ∀ t ∈ F, t ≠ [] → ∃ l ∈ t, decodeWphpHole hn0 l.var ∈ bs.flatMap (termHoles n hn0) := by
  have h := greedyHoleBlocksAux_props hn0 F [] List.nodup_nil
  simp only [List.append_nil] at h
  exact ⟨h.1, h.2.1, fun t ht hne => by
    rcases h.2.2 t ht with rfl | hw
    · exact absurd rfl hne
    · exact hw⟩

private def blockWitness (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (b : ResKTerm (2 * n * n)) : List (Fin n × Fin (2 * n)) :=
  (termHoles n hn0 b).map fun j =>
    match b.find? (fun l => l.sign && decide (decodeWphpHole hn0 l.var = j)) with
    | some l => (j, decodeWphpPigeon hn0 l.var)
    | none =>
        match (holeNbrs G j).find? (fun p => !(memBool ⟨wphpVar (2 * n) n p j, false⟩ b)) with
        | some p => (j, p)
        | none => (j, ⟨0, by omega⟩)

private theorem blockWitness_props {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    {b : ResKTerm (2 * n * n)} {k' : Nat} (hk' : k' < 2 * krD n)
    (_hb_nd : b.Nodup) (_hb_nt : isNonTautClause b = true) (hb_len : b.length ≤ k')
    (_hb_cl : hasPosHoleClash n hn0 b = false) (hb_ne : b ≠ [])
    (hb_adj : ∀ l ∈ b, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true) :
    1 ≤ (blockWitness n hn0 G b).length ∧
    (blockWitness n hn0 G b).length ≤ k' ∧
    (blockWitness n hn0 G b).map Prod.fst = termHoles n hn0 b ∧
    ∀ pj ∈ blockWitness n hn0 G b, some pj.2 ∈ holeOpts n G pj.1 := by
  have hlen_eq : (blockWitness n hn0 G b).length = (termHoles n hn0 b).length := List.length_map _
  have hpos : 1 ≤ (blockWitness n hn0 G b).length := by
    rw [hlen_eq]; exact one_le_termHoles_of_ne_nil hn0 hb_ne
  have hle : (blockWitness n hn0 G b).length ≤ k' := by
    rw [hlen_eq]; exact Nat.le_trans (termHoles_length_le hn0 b) hb_len
  have hfst : (blockWitness n hn0 G b).map Prod.fst = termHoles n hn0 b := by
    dsimp only [blockWitness]
    rw [List.map_map]
    have hfst_id : (fun j : Fin n =>
        (match b.find? (fun l : Lit (2 * n * n) => l.sign && decide (decodeWphpHole hn0 l.var = j)) with
        | some l => (j, decodeWphpPigeon hn0 l.var)
        | none =>
            match (holeNbrs G j).find? (fun p : Fin (2 * n) =>
                !(memBool (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)) b)) with
            | some p => (j, p)
            | none => (j, ⟨0, by omega⟩)).1) = id := by
      funext j
      cases b.find? (fun l : Lit (2 * n * n) => l.sign && decide (decodeWphpHole hn0 l.var = j)) with
      | some _ => rfl
      | none =>
          cases (holeNbrs G j).find? (fun p : Fin (2 * n) =>
              !(memBool (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)) b)) <;> rfl
    change (termHoles n hn0 b).map _ = termHoles n hn0 b
    rw [show (Prod.fst ∘ _) = id from hfst_id, List.map_id]
  refine ⟨hpos, hle, hfst, fun pj hpj => ?_⟩
  dsimp only [blockWitness] at hpj
  obtain ⟨j, _, hpjeq⟩ := List.mem_map.mp hpj
  cases hf1 : b.find? (fun l => l.sign && decide (decodeWphpHole hn0 l.var = j)) with
  | some l =>
      rw [hf1] at hpjeq
      dsimp only at hpjeq; rw [← hpjeq]
      have hl_mem : l ∈ b := List.mem_of_find?_eq_some hf1
      have hlj : decodeWphpHole hn0 l.var = j := by
        have hs := List.find?_some hf1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        exact hs.2
      exact (mem_holeOpts_some_iff G j _).mpr
        ((mem_holeNbrs_iff G j _).mpr (hlj ▸ hb_adj l hl_mem))
  | none =>
      rw [hf1] at hpjeq
      dsimp only at hpjeq
      cases hf2 : (holeNbrs G j).find? (fun p => !(memBool ⟨wphpVar (2 * n) n p j, false⟩ b)) with
      | some p =>
          rw [hf2] at hpjeq; rw [← hpjeq]
          exact (mem_holeOpts_some_iff G j p).mpr (List.mem_of_find?_eq_some hf2)
      | none =>
          exfalso
          have hsub : ∀ p ∈ holeNbrs G j,
              ⟨wphpVar (2 * n) n p j, false⟩ ∈ b := fun p hp => by
            have hneg := List.find?_eq_none.mp hf2 p hp
            cases hm : memBool ⟨wphpVar (2 * n) n p j, false⟩ b with
            | true => exact kr_memBool_iff.mp hm
            | false => simp [hm] at hneg
          have hmap_nd : ((holeNbrs G j).map (fun p => (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)))).Nodup := by
            refine List.Nodup.map (fun p₁ p₂ he => ?_) (holeNbrs_nodup G j)
            injection he with hv
            exact (wphpVar_inj hv).1
          have hmap_len : ((holeNbrs G j).map
              (fun p => (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)))).length ≤ b.length :=
            hmap_nd.length_le_of_subset fun l hl => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl; exact hsub p hp
          rw [List.length_map] at hmap_len
          have hdeg : 2 * krD n ≤ (holeNbrs G j).length := G.holeDeg_ge j
          omega

private theorem blockWitness_sat {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    {b : ResKTerm (2 * n * n)} {k' : Nat} (_hk' : k' < 2 * krD n)
    (_hb_nd : b.Nodup) (hb_nt : isNonTautClause b = true) (hb_len : b.length ≤ k')
    (hb_cl : hasPosHoleClash n hn0 b = false)
    {a : Assignment (2 * n * n)}
    (hsat : ∀ pj ∈ blockWitness n hn0 G b,
      a (wphpVar (2 * n) n pj.2 pj.1) = true ∧
      ∀ p' : Fin (2 * n), p' ≠ pj.2 → a (wphpVar (2 * n) n p' pj.1) = false) :
    b.eval a = true := by
  rw [ResKTerm.eval_eq_true_iff]
  intro l hl
  let j := decodeWphpHole hn0 l.var
  let p₀ := decodeWphpPigeon hn0 l.var
  have hj_mem : j ∈ termHoles n hn0 b := (mem_termHoles_iff hn0).mpr ⟨l, hl, rfl⟩
  have hvar : l.var = wphpVar (2 * n) n p₀ j := (wphpVar_decode hn0 l.var).symm
  cases hf1 : b.find? (fun m => m.sign && decide (decodeWphpHole hn0 m.var = j)) with
  | some m =>
      have hpj_mem : (j, decodeWphpPigeon hn0 m.var) ∈ blockWitness n hn0 G b := by
        dsimp only [blockWitness]
        refine List.mem_map.mpr ⟨j, hj_mem, ?_⟩
        rw [hf1]
      obtain ⟨htrue, hfalse⟩ := hsat _ hpj_mem
      have hm_mem : m ∈ b := List.mem_of_find?_eq_some hf1
      have hm_prop := List.find?_some hf1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm_prop
      have hm_sign : m.sign = true := hm_prop.1
      have hm_hole : decodeWphpHole hn0 m.var = j := hm_prop.2
      rcases l with ⟨lv, ls⟩
      dsimp only [Lit.eval]
      cases ls
      · have hp_ne : p₀ ≠ decodeWphpPigeon hn0 m.var := by
          intro hpeq
          have hm_eq : m = negLit ⟨lv, false⟩ := by
            rcases m with ⟨mv, ms⟩
            dsimp only [negLit] at hm_sign ⊢
            dsimp only at hpeq hm_hole
            have hmv : mv = lv := by
              calc mv = wphpVar (2 * n) n (decodeWphpPigeon hn0 mv) j := by
                      rw [← hm_hole]; exact (wphpVar_decode hn0 mv).symm
                _ = wphpVar (2 * n) n p₀ j := by rw [← hpeq]
                _ = lv := wphpVar_decode hn0 lv
            subst hmv; subst hm_sign; rfl
          dsimp only [isNonTautClause] at hb_nt
          have hnt_l := (List.all_eq_true.mp hb_nt) ⟨lv, false⟩ hl
          rw [← hm_eq] at hnt_l
          simp [kr_memBool_iff.mpr hm_mem] at hnt_l
        have ha_f := hfalse p₀ hp_ne
        dsimp only [p₀, j] at hvar ha_f
        rw [hvar, ha_f]; rfl
      · have hveq : m.var = lv := by
          by_contra hne
          have hcl_t : hasPosHoleClash n hn0 b = true := by
            dsimp only [hasPosHoleClash]
            refine List.any_eq_true.mpr ⟨m, hm_mem, ?_⟩
            simp only [hm_sign, Bool.true_and, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨lv, true⟩, hl, ⟨⟨rfl, hm_hole⟩, hne⟩⟩
          rw [hcl_t] at hb_cl; cases hb_cl
        have hpeq : decodeWphpPigeon hn0 m.var = p₀ := by rw [hveq]
        dsimp only [p₀, j] at hvar hpeq
        rw [hvar, ← hpeq, htrue]; rfl
  | none =>
      cases hf2 : (holeNbrs G j).find? (fun p => !(memBool ⟨wphpVar (2 * n) n p j, false⟩ b)) with
      | some p =>
          have hpj_mem : (j, p) ∈ blockWitness n hn0 G b := by
            dsimp only [blockWitness]
            refine List.mem_map.mpr ⟨j, hj_mem, ?_⟩
            rw [hf1, hf2]
          obtain ⟨_, hfalse⟩ := hsat _ hpj_mem
          have hnin : ⟨wphpVar (2 * n) n p j, false⟩ ∉ b := by
            have hs := List.find?_some hf2
            simp only [Bool.not_eq_true'] at hs
            exact kr_memBool_false_iff.mp hs
          rcases l with ⟨lv, ls⟩
          cases ls
          · have hp_ne : p₀ ≠ p := fun hpeq => hnin (by
              have hveq : wphpVar (2 * n) n p j = lv := by
                have h1 : p₀ = p := hpeq
                rw [← h1]; exact wphpVar_decode hn0 lv
              have hle : (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)) = ⟨lv, false⟩ := by
                rw [hveq]
              exact hle ▸ hl)
            have ha_f := hfalse p₀ hp_ne
            dsimp only [Lit.eval, p₀, j] at hvar ha_f ⊢
            rw [hvar, ha_f]; rfl
          · exfalso
            have hnone := List.find?_eq_none.mp hf1 ⟨lv, true⟩ hl
            have hjj : decodeWphpHole hn0 lv = j := rfl
            simp [hjj] at hnone
      | none =>
          exfalso
          have hsub : ∀ p ∈ holeNbrs G j, ⟨wphpVar (2 * n) n p j, false⟩ ∈ b := fun p hp => by
            have hneg := List.find?_eq_none.mp hf2 p hp
            cases hm : memBool ⟨wphpVar (2 * n) n p j, false⟩ b with
            | true => exact kr_memBool_iff.mp hm
            | false => simp [hm] at hneg
          have hmap_nd : ((holeNbrs G j).map (fun p => (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)))).Nodup :=
            List.Nodup.map (fun p₁ p₂ he => by injection he with hv; exact (wphpVar_inj hv).1) (holeNbrs_nodup G j)
          have hmap_len : ((holeNbrs G j).map
              (fun p => (⟨wphpVar (2 * n) n p j, false⟩ : Lit (2 * n * n)))).length ≤ b.length :=
            hmap_nd.length_le_of_subset fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hsub p hp
          rw [List.length_map] at hmap_len
          have hdeg : 2 * krD n ≤ (holeNbrs G j).length := G.holeDeg_ge j
          omega

private def uCompatChoice {n : Nat} (u : List (Option (Fin (2 * n)))) (j : Fin n)
    (o : Option (Fin (2 * n))) : Bool :=
  (u[j.val]? == some none) || (u[j.val]? == some o)

private def choicesFixed {n : Nat} (choices : List (Fin n × Option (Fin (2 * n)))) :
    Nat → Option (Option (Fin (2 * n))) :=
  fun e => (choices.find? (fun q => decide (q.1.val = e))).map Prod.snd

private theorem choicesFixed_cons {n : Nat} (j : Fin n) (o : Option (Fin (2 * n)))
    (choices : List (Fin n × Option (Fin (2 * n)))) :
    choicesFixed ((j, o) :: choices) = holeSetFixed (choicesFixed choices) j.val o := by
  funext e
  dsimp only [choicesFixed, holeSetFixed]
  by_cases he : e = j.val
  · subst he
    simp [List.find?_cons]
  · have hne : decide (j.val = e) = false := decide_eq_false (fun h => he h.symm)
    rw [List.find?_cons, hne]
    simp [he]

private inductive InjSwitchNode (n : Nat) where
  | leaf (val : Bool)
  | caught (blocks : List (List (Fin n × Fin (2 * n))))
  | splitHole (j : Fin n) (nbrs : List (Fin (2 * n) × InjSwitchNode n))
      (noneChild : InjSwitchNode n)

mutual
  private def InjSwitchNode.toDT {n : Nat} : InjSwitchNode n → ResKDT (2 * n * n)
    | .leaf b => .leaf b
    | .caught _ => .leaf true
    | .splitHole j nbrs noneChild => InjSwitchNode.toDTList j noneChild.toDT nbrs

  private def InjSwitchNode.toDTList {n : Nat} (j : Fin n) (base : ResKDT (2 * n * n)) :
      List (Fin (2 * n) × InjSwitchNode n) → ResKDT (2 * n * n)
    | [] => base
    | (p, c) :: rest =>
        .branch (wphpVar (2 * n) n p j) (InjSwitchNode.toDTList j base rest) c.toDT
end

private theorem InjSwitchNode.toDTList_eq_foldr {n : Nat} (j : Fin n) (base : ResKDT (2 * n * n)) :
    ∀ nbrs : List (Fin (2 * n) × InjSwitchNode n),
      InjSwitchNode.toDTList j base nbrs =
        nbrs.foldr (fun pc rest => .branch (wphpVar (2 * n) n pc.1 j) rest pc.2.toDT) base
  | [] => rfl
  | _ :: rest => by
      dsimp only [InjSwitchNode.toDTList, List.foldr]
      rw [InjSwitchNode.toDTList_eq_foldr j base rest]

private theorem InjSwitchNode.toDT_leaf {n : Nat} (b : Bool) :
    (InjSwitchNode.leaf b : InjSwitchNode n).toDT = .leaf b := rfl

private theorem InjSwitchNode.toDT_caught {n : Nat} (bs : List (List (Fin n × Fin (2 * n)))) :
    (InjSwitchNode.caught bs : InjSwitchNode n).toDT = .leaf true := rfl

private theorem InjSwitchNode.toDT_splitHole {n : Nat} (j : Fin n)
    (nbrs : List (Fin (2 * n) × InjSwitchNode n)) (noneChild : InjSwitchNode n) :
    (InjSwitchNode.splitHole j nbrs noneChild).toDT =
      nbrs.foldr (fun pc rest => .branch (wphpVar (2 * n) n pc.1 j) rest pc.2.toDT)
        noneChild.toDT := by
  dsimp only [InjSwitchNode.toDT]
  exact InjSwitchNode.toDTList_eq_foldr j noneChild.toDT nbrs

mutual
  private def InjSwitchNode.failPred {n : Nat} (u : List (Option (Fin (2 * n)))) :
      InjSwitchNode n → Bool
    | .leaf _ => false
    | .caught blocks => !(blocks.any fun b => b.all fun pj => u[pj.1.val]? == some (some pj.2))
    | .splitHole j nbrs noneChild =>
        InjSwitchNode.failPredList u j nbrs || (uCompatChoice u j none && noneChild.failPred u)

  private def InjSwitchNode.failPredList {n : Nat} (u : List (Option (Fin (2 * n)))) (j : Fin n) :
      List (Fin (2 * n) × InjSwitchNode n) → Bool
    | [] => false
    | (p, c) :: rest =>
        (uCompatChoice u j (some p) && c.failPred u) || InjSwitchNode.failPredList u j rest
end

private theorem InjSwitchNode.failPredList_eq_any {n : Nat}
    (u : List (Option (Fin (2 * n)))) (j : Fin n) :
    ∀ nbrs : List (Fin (2 * n) × InjSwitchNode n),
      InjSwitchNode.failPredList u j nbrs =
        nbrs.any (fun pc => uCompatChoice u j (some pc.1) && pc.2.failPred u)
  | [] => rfl
  | _ :: rest => by
      dsimp only [InjSwitchNode.failPredList, List.any_cons]
      rw [InjSwitchNode.failPredList_eq_any u j rest]

private theorem InjSwitchNode.failPred_leaf {n : Nat} (u : List (Option (Fin (2 * n)))) (b : Bool) :
    (InjSwitchNode.leaf b : InjSwitchNode n).failPred u = false := rfl

private theorem InjSwitchNode.failPred_caught {n : Nat} (u : List (Option (Fin (2 * n))))
    (bs : List (List (Fin n × Fin (2 * n)))) :
    (InjSwitchNode.caught bs : InjSwitchNode n).failPred u =
      !(bs.any fun b => b.all fun pj => u[pj.1.val]? == some (some pj.2)) := rfl

private theorem InjSwitchNode.failPred_splitHole {n : Nat} (u : List (Option (Fin (2 * n))))
    (j : Fin n) (nbrs : List (Fin (2 * n) × InjSwitchNode n)) (noneChild : InjSwitchNode n) :
    (InjSwitchNode.splitHole j nbrs noneChild).failPred u =
      (nbrs.any (fun pc => uCompatChoice u j (some pc.1) && pc.2.failPred u) ||
        (uCompatChoice u j none && noneChild.failPred u)) := by
  dsimp only [InjSwitchNode.failPred]
  rw [InjSwitchNode.failPredList_eq_any]

private def krB (n k' : Nat) : Nat :=
  1 + k' * (ceilLog2 n + 11) * (krQ0 n) ^ k'

private def krEDepth (n k' s₀ d : Nat) : Nat :=
  (s₀ + 8) * (krB n k') ^ d

private def krRDepth (n k' s₀ d : Nat) : Nat :=
  (krQ0 n) ^ k' * krEDepth n k' s₀ d

private def krHeightBound (n k' s₀ : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, d => k' * krRDepth n k' s₀ d * (18 * krD n) + krHeightBound n k' s₀ r (d + 1)

private def buildHoleBranch {n : Nat} (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → InjSwitchNode n) :
    List (Fin n) → List (Fin n × Option (Fin (2 * n))) → InjSwitchNode n
  | [], choices => cont choices
  | j :: js, choices =>
      .splitHole j
        ((holeNbrs G j).map (fun p => (p, buildHoleBranch G cont js ((j, some p) :: choices))))
        (buildHoleBranch G cont js ((j, none) :: choices))

private def buildInjNode (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (k' s₀ : Nat) : Nat → Nat → ResKDNF (2 * n * n) →
    List (Fin n × Option (Fin (2 * n))) → InjSwitchNode n
  | 0, _, F, _ =>
      if F.any List.isEmpty then .leaf true else .leaf false
  | r + 1, d, F, choices =>
      if F.isEmpty then .leaf false
      else if F.any List.isEmpty then .leaf true
      else
        let blocks := greedyHoleBlocks n hn0 F
        let R_bound := krRDepth n k' s₀ d
        if R_bound ≤ blocks.length then
          .caught ((blocks.take R_bound).map (blockWitness n hn0 G))
        else
          let J := dedupLits (blocks.flatMap (termHoles n hn0))
          buildHoleBranch G
            (fun choices' =>
              buildInjNode n hn0 G k' s₀ r (d + 1)
                (injCleanApply n hn0 G choices' F) choices')
            J choices

private theorem foldr_height_le {n : Nat} (j : Fin n) (H_child : Nat) :
    ∀ (nbrs : List (Fin (2 * n) × InjSwitchNode n)) (base : ResKDT (2 * n * n)),
      base.height ≤ H_child →
      (∀ pc ∈ nbrs, pc.2.toDT.height ≤ H_child) →
      (nbrs.foldr (fun pc rest => .branch (wphpVar (2 * n) n pc.1 j) rest pc.2.toDT) base).height ≤
        H_child + nbrs.length
  | [], base, hbase, _ => by simpa using hbase
  | pc :: rest, base, hbase, hnbr => by
      dsimp only [List.foldr, ResKDT.height, List.length_cons]
      have hrest := foldr_height_le j H_child rest base hbase
        (fun x hx => hnbr x (List.mem_cons_of_mem _ hx))
      have hpc := hnbr pc List.mem_cons_self
      omega

private theorem buildHoleBranch_height_le {n : Nat} (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → InjSwitchNode n) (H_child : Nat)
    (hcont : ∀ ch, (cont ch).toDT.height ≤ H_child) :
    ∀ (J : List (Fin n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      (buildHoleBranch G cont J choices).toDT.height ≤ H_child + J.length * (18 * krD n)
  | [], choices => by dsimp only [buildHoleBranch]; simpa using hcont choices
  | j :: js, choices => by
      dsimp only [buildHoleBranch, List.length_cons]
      rw [InjSwitchNode.toDT_splitHole]
      have hbase := buildHoleBranch_height_le G cont H_child hcont js ((j, none) :: choices)
      have hnbr : ∀ pc ∈ (holeNbrs G j).map (fun p =>
            (p, buildHoleBranch G cont js ((j, some p) :: choices))),
          pc.2.toDT.height ≤ H_child + js.length * (18 * krD n) := by
        intro pc hpc
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hpc
        exact buildHoleBranch_height_le G cont H_child hcont js ((j, some p) :: choices)
      have hfold := foldr_height_le j (H_child + js.length * (18 * krD n)) _ _ hbase hnbr
      rw [List.length_map] at hfold
      have hdeg : (holeNbrs G j).length ≤ 18 * krD n := G.holeDeg_le j
      have hmul : (js.length + 1) * (18 * krD n) = js.length * (18 * krD n) + 18 * krD n := by ring
      omega

private theorem buildInjNode_height_le (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (k' s₀ : Nat) (hk' : 1 ≤ k') :
    ∀ (r d : Nat) (F : ResKDNF (2 * n * n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      (∀ t ∈ F, t.length ≤ k') →
      (buildInjNode n hn0 G k' s₀ r d F choices).toDT.height ≤ krHeightBound n k' s₀ r d
  | 0, d, F, choices, _ => by
      dsimp only [buildInjNode, krHeightBound]
      by_cases hnil : F.any List.isEmpty = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hnil h]; rfl
      · rw [ite_eq_right_iff.mpr fun h => absurd h hnil]; rfl
  | r + 1, d, F, choices, hF => by
      dsimp only [buildInjNode, krHeightBound]
      by_cases hE : F.isEmpty = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hE h]; exact Nat.zero_le _
      · rw [ite_eq_right_iff.mpr fun h => absurd h hE]
        by_cases hnil : F.any List.isEmpty = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hnil h]; exact Nat.zero_le _
        · rw [ite_eq_right_iff.mpr fun h => absurd h hnil]
          let blocks := greedyHoleBlocks n hn0 F
          let R_bound := krRDepth n k' s₀ d
          by_cases hcap : krRDepth n k' s₀ d ≤ (greedyHoleBlocks n hn0 F).length
          · rw [ite_eq_left_iff.mpr fun h => absurd hcap h]; exact Nat.zero_le _
          · rw [ite_eq_right_iff.mpr fun h => absurd h hcap]
            let J := dedupLits (blocks.flatMap (termHoles n hn0))
            have hJlen : J.length ≤ k' * R_bound := by
              have hblen : blocks.length ≤ R_bound := Nat.le_of_not_ge hcap
              have hflat_gen : ∀ bs : List (ResKTerm (2 * n * n)),
                  (∀ b ∈ bs, (termHoles n hn0 b).length ≤ k') →
                  (bs.flatMap (termHoles n hn0)).length ≤ bs.length * k' := by
                intro bs hfb
                induction bs with
                | nil => simp
                | cons b bs' ih =>
                    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
                      Nat.one_mul, Nat.add_comm]
                    exact Nat.add_le_add (ih fun x hx => hfb x (List.mem_cons_of_mem _ hx))
                      (hfb b List.mem_cons_self)
              have hflat := hflat_gen blocks fun b hb =>
                Nat.le_trans (termHoles_length_le hn0 b)
                  (hF b ((greedyHoleBlocks_props hn0 F).1 b hb))
              exact Nat.le_trans (length_dedupLits_le_sw _)
                (Nat.le_trans hflat (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k' hblen))
            have hcont : ∀ ch,
                (buildInjNode n hn0 G k' s₀ r (d + 1)
                  (injCleanApply n hn0 G ch F) ch).toDT.height ≤
                  krHeightBound n k' s₀ r (d + 1) := fun ch =>
              buildInjNode_height_le n hn0 G k' s₀ hk' r (d + 1) _ ch fun t ht =>
                (mem_injCleanApply_props hn0 G ch F hF t ht).2.2.1
            have hbh := buildHoleBranch_height_le G _ (krHeightBound n k' s₀ r (d + 1)) hcont J choices
            have hmul : J.length * (18 * krD n) ≤ k' * krRDepth n k' s₀ d * (18 * krD n) :=
              Nat.mul_le_mul_right _ (by dsimp only [R_bound] at hJlen; exact hJlen)
            exact (Nat.le_trans hbh
              (Nat.add_le_add_left (by dsimp only [J] at hmul; exact hmul) _)).trans_eq
              (Nat.add_comm _ _)

private theorem injNode_eval_of_foldr {n : Nat} (j : Fin n) (a : Assignment (2 * n * n))
    (ha : HoleInjective n a) (base : ResKDT (2 * n * n)) :
    ∀ (nbrs : List (Fin (2 * n) × InjSwitchNode n)),
      (nbrs.map Prod.fst).Nodup →
      ((∃ p ∈ nbrs.map Prod.fst, a (wphpVar (2 * n) n p j) = true) →
        ∀ pc ∈ nbrs, a (wphpVar (2 * n) n pc.1 j) = true →
          (nbrs.foldr (fun qc rest => .branch (wphpVar (2 * n) n qc.1 j) rest qc.2.toDT) base).eval a =
            pc.2.toDT.eval a) ∧
      ((∀ p ∈ nbrs.map Prod.fst, a (wphpVar (2 * n) n p j) = false) →
        (nbrs.foldr (fun qc rest => .branch (wphpVar (2 * n) n qc.1 j) rest qc.2.toDT) base).eval a =
          base.eval a)
  | [], _ =>
      ⟨(fun ⟨_, hp, _⟩ => by cases hp), (fun _ => rfl)⟩
  | pc :: rest, hnd => by
      have hnd' : pc.1 ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := List.nodup_cons.mp hnd
      have ih := injNode_eval_of_foldr j a ha base rest hnd'.2
      constructor
      · rintro _ qc hqc hqca
        dsimp only [List.foldr, ResKDT.eval]
        by_cases hpc1 : a (wphpVar (2 * n) n pc.1 j) = true
        · simp only [hpc1, ↓reduceIte]
          rcases List.mem_cons.mp hqc with rfl | hqrest
          · rfl
          · exfalso
            have hne : pc.1 ≠ qc.1 := fun h => hnd'.1 (h ▸ List.mem_map.mpr ⟨qc, hqrest, rfl⟩)
            rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
            · have hin := ha pc.1 qc.1 j hlt
              rw [hpc1, hqca] at hin; cases hin
            · have hin := ha qc.1 pc.1 j hlt
              rw [hqca, hpc1] at hin; cases hin
        · have hpcf : a (wphpVar (2 * n) n pc.1 j) = false := Bool.eq_false_iff.mpr hpc1
          simp only [hpcf, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hqc with rfl | hqrest
          · exact absurd hqca hpc1
          · exact ih.1 ⟨qc.1, List.mem_map.mpr ⟨qc, hqrest, rfl⟩, hqca⟩ qc hqrest hqca
      · intro hall
        dsimp only [List.foldr, ResKDT.eval]
        have hpc1 := hall pc.1 List.mem_cons_self
        simp only [hpc1, Bool.false_eq_true, ↓reduceIte]
        exact ih.2 fun p hp => hall p (List.mem_cons_of_mem _ hp)

private def uMatchesAssign (n : Nat) (_hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (a : Assignment (2 * n * n)) : Prop :=
  (∀ (p : Fin (2 * n)) (j : Fin n), G.adj p j = false → a (wphpVar (2 * n) n p j) = false) ∧
  ∀ (j : Fin n) (p₀ : Fin (2 * n)), u[j.val]? = some (some p₀) →
    a (wphpVar (2 * n) n p₀ j) = true ∧
    ∀ p' : Fin (2 * n), p' ≠ p₀ → a (wphpVar (2 * n) n p' j) = false

private theorem uMatchesAssign_patchAssign {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    {u : List (Option (Fin (2 * n)))} (hu_mem : u ∈ holeSpace n G)
    (a₀ : Assignment (2 * n * n)) :
    uMatchesAssign n hn0 G u (patchAssign (holeRes n hn0 G u) a₀) := by
  have huspec := (mem_prodLists_simple (Lss := (List.finRange n).map (holeOpts n G))).mp hu_mem
  refine ⟨fun p j hadj => ?_, fun j p₀ hu => ?_⟩
  · dsimp only [patchAssign]; rw [holeRes_of_nadj hn0 G u p j hadj]; rfl
  · let L := (List.finRange n).map (holeOpts n G)
    have hj_L : L[j.val]? = some (holeOpts n G j) := by dsimp only [L]; simp
    have hopt := huspec.2 j.val (some p₀) (holeOpts n G j) hu hj_L
    have hadj₀ : G.adj p₀ j = true :=
      (mem_holeNbrs_iff G j p₀).mp ((mem_holeOpts_some_iff G j p₀).mp hopt)
    constructor
    · dsimp only [patchAssign]
      rw [holeRes_of_adj hn0 G u p₀ j hadj₀, hu]
      simp
    · intro p' hp'
      by_cases hadj' : G.adj p' j = false
      · dsimp only [patchAssign]; rw [holeRes_of_nadj hn0 G u p' j hadj']; rfl
      · have hadjt' : G.adj p' j = true := Bool.eq_true_of_not_eq_false hadj'
        dsimp only [patchAssign]
        rw [holeRes_of_adj hn0 G u p' j hadjt', hu]
        simp [hp']

private theorem buildHoleBranch_eval {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → InjSwitchNode n) :
    ∀ (J : List (Fin n)) (choices : List (Fin n × Option (Fin (2 * n))))
      (u : List (Option (Fin (2 * n)))) (a : Assignment (2 * n * n)),
      u ∈ holeSpace n G → (buildHoleBranch G cont J choices).failPred u = false →
      HoleInjective n a → AgreeChoices hn0 G choices a → uMatchesAssign n hn0 G u a →
      ∃ ch', AgreeChoices hn0 G ch' a ∧ (cont ch').failPred u = false ∧
        (∀ q ∈ choices, q ∈ ch') ∧ (∀ j₀ ∈ J, ∃ o₀, (j₀, o₀) ∈ ch') ∧
        (buildHoleBranch G cont J choices).toDT.eval a = (cont ch').toDT.eval a
  | [], choices, _, _, _, hfail, _, hag, _ =>
      ⟨choices, hag, hfail, (fun _ h => h), (fun _ h => by cases h), rfl⟩
  | j :: js, choices, u, a, hum, hfail, ha_inj, hag, huma => by
      have huspec := (mem_prodLists_simple (Lss := (List.finRange n).map (holeOpts n G))).mp hum
      have hulen : u.length = n := by simpa [List.length_map, List.length_finRange] using huspec.1
      dsimp only [buildHoleBranch] at hfail ⊢
      let nbrNodes := (holeNbrs G j).map (fun p => (p, buildHoleBranch G cont js ((j, some p) :: choices)))
      let noneNode := buildHoleBranch G cont js ((j, none) :: choices)
      have hnd : (nbrNodes.map Prod.fst).Nodup := by
        have hmap : nbrNodes.map Prod.fst = holeNbrs G j := by
          dsimp only [nbrNodes]
          rw [List.map_map]
          have hid : (fun p : Fin (2 * n) =>
              (p, buildHoleBranch G cont js ((j, some p) :: choices)).1) = id := rfl
          rw [show (Prod.fst ∘ fun p =>
              (p, buildHoleBranch G cont js ((j, some p) :: choices))) = id from hid, List.map_id]
        rw [hmap]; exact holeNbrs_nodup G j
      have heval := injNode_eval_of_foldr j a ha_inj noneNode.toDT nbrNodes hnd
      by_cases hex : ∃ p ∈ holeNbrs G j, a (wphpVar (2 * n) n p j) = true
      · obtain ⟨p, hp_mem, hpa⟩ := hex
        have hag' : AgreeChoices hn0 G ((j, some p) :: choices) a := by
          refine ⟨hag.1, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hqc
          · refine ⟨hpa, fun p' hp' => ?_⟩
            rcases Nat.lt_or_gt_of_ne (fun h => hp' (Fin.ext h)) with hlt | hlt
            · have hin := ha_inj p' p j hlt
              rw [hpa, Bool.and_true] at hin
              simpa only [Bool.not_eq_true'] using hin
            · have hin := ha_inj p p' j hlt
              rw [hpa, Bool.true_and] at hin
              simpa only [Bool.not_eq_true'] using hin
          · exact hag.2 q hqc
        have hcomp : uCompatChoice u j (some p) = true := by
          have hj_lt : j.val < u.length := hulen.symm ▸ j.isLt
          have hget : u[j.val]? = some u[j.val] := List.getElem?_eq_some_iff.mpr ⟨hj_lt, rfl⟩
          cases huval : u[j.val] with
          | none =>
              have hgu : u[j.val]? = some none := by rw [hget, huval]
              dsimp only [uCompatChoice]; rw [hgu]; simp
          | some p₀ =>
              have hgu : u[j.val]? = some (some p₀) := by rw [hget, huval]
              have hmatch := (huma.2 j p₀ hgu).1
              have hpeq : p = p₀ := by
                by_contra hne
                have hf := (huma.2 j p₀ hgu).2 p hne
                rw [hpa] at hf; cases hf
              subst hpeq
              dsimp only [uCompatChoice]; rw [hgu]; simp
        have hnode_fail : (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u = false := by
          by_contra hnt
          have htrue : (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u = true :=
            Bool.eq_true_of_not_eq_false hnt
          have hf_t : (nbrNodes.any (fun pc => uCompatChoice u j (some pc.1) && pc.2.failPred u) ||
              (uCompatChoice u j none && noneNode.failPred u)) = true := by
            rw [Bool.or_eq_true]
            refine Or.inl (List.any_eq_true.mpr ?_)
            refine ⟨(p, buildHoleBranch G cont js ((j, some p) :: choices)),
              List.mem_map.mpr ⟨p, hp_mem, rfl⟩, ?_⟩
            simp [hcomp, htrue]
          rw [InjSwitchNode.failPred_splitHole] at hfail
          rw [hf_t] at hfail; cases hfail
        obtain ⟨ch', hag'', hfail'', hsub_ch, hJ_ch, heq''⟩ :=
          buildHoleBranch_eval hn0 G cont js ((j, some p) :: choices) u a hum hnode_fail
            ha_inj hag' huma
        refine ⟨ch', hag'', hfail'', fun q hq => hsub_ch q (List.mem_cons_of_mem _ hq), fun j₀ hj₀ => ?_, ?_⟩
        · rcases List.mem_cons.mp hj₀ with rfl | hj₀s
          · exact ⟨some p, hsub_ch _ List.mem_cons_self⟩
          · exact hJ_ch j₀ hj₀s
        · rw [InjSwitchNode.toDT_splitHole]
          have hpc_in : (p, buildHoleBranch G cont js ((j, some p) :: choices)) ∈ nbrNodes :=
            List.mem_map.mpr ⟨p, hp_mem, rfl⟩
          have hmem_fst : p ∈ nbrNodes.map Prod.fst := List.mem_map.mpr ⟨_, hpc_in, rfl⟩
          rw [heval.1 ⟨p, hmem_fst, hpa⟩ _ hpc_in hpa]
          exact heq''
      · have hall_f : ∀ p ∈ holeNbrs G j, a (wphpVar (2 * n) n p j) = false := fun p hp =>
          Bool.eq_false_iff.mpr fun ht => hex ⟨p, hp, ht⟩
        have hag' : AgreeChoices hn0 G ((j, none) :: choices) a := by
          refine ⟨hag.1, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hqc
          · intro p
            by_cases hadj : G.adj p j = true
            · exact hall_f p ((mem_holeNbrs_iff G j p).mpr hadj)
            · exact hag.1 p j (Bool.eq_false_of_not_eq_true hadj)
          · exact hag.2 q hqc
        have hcomp : uCompatChoice u j none = true := by
          have hj_lt : j.val < u.length := hulen.symm ▸ j.isLt
          have hget : u[j.val]? = some u[j.val] := List.getElem?_eq_some_iff.mpr ⟨hj_lt, rfl⟩
          cases huval : u[j.val] with
          | none =>
              have hgu : u[j.val]? = some none := by rw [hget, huval]
              dsimp only [uCompatChoice]; rw [hgu]; simp
          | some p₀ =>
              exfalso
              have hgu : u[j.val]? = some (some p₀) := by rw [hget, huval]
              let L := (List.finRange n).map (holeOpts n G)
              have hj_L : L[j.val]? = some (holeOpts n G j) := by dsimp only [L]; simp
              have hopt := huspec.2 j.val (some p₀) (holeOpts n G j) hgu hj_L
              have hp_nbr : p₀ ∈ holeNbrs G j := (mem_holeOpts_some_iff G j p₀).mp hopt
              have ht := (huma.2 j p₀ hgu).1
              rw [hall_f p₀ hp_nbr] at ht; cases ht
        have hnone_fail : noneNode.failPred u = false := by
          by_contra hnt
          have htrue : noneNode.failPred u = true := Bool.eq_true_of_not_eq_false hnt
          have hf_t : (nbrNodes.any (fun pc => uCompatChoice u j (some pc.1) && pc.2.failPred u) ||
              (uCompatChoice u j none && noneNode.failPred u)) = true := by
            rw [Bool.or_eq_true]
            exact Or.inr (by simp [hcomp, htrue])
          rw [InjSwitchNode.failPred_splitHole] at hfail
          rw [hf_t] at hfail; cases hfail
        obtain ⟨ch', hag'', hfail'', hsub_ch, hJ_ch, heq''⟩ :=
          buildHoleBranch_eval hn0 G cont js ((j, none) :: choices) u a hum hnone_fail
            ha_inj hag' huma
        refine ⟨ch', hag'', hfail'', fun q hq => hsub_ch q (List.mem_cons_of_mem _ hq), fun j₀ hj₀ => ?_, ?_⟩
        · rcases List.mem_cons.mp hj₀ with rfl | hj₀s
          · exact ⟨none, hsub_ch _ List.mem_cons_self⟩
          · exact hJ_ch j₀ hj₀s
        · rw [InjSwitchNode.toDT_splitHole]
          have hmap_all : ∀ p ∈ nbrNodes.map Prod.fst, a (wphpVar (2 * n) n p j) = false := fun p hp => by
            have hp' : p ∈ holeNbrs G j := by
              obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hp
              obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hpc
              rw [← hqeq]; exact hq
            exact hall_f p hp'
          rw [heval.2 hmap_all]
          exact heq''

private theorem buildInjNode_eval {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (k' s₀ : Nat) (hk' : 1 ≤ k') (hk_lt : k' < 2 * krD n) :
    ∀ (r d : Nat) (F : ResKDNF (2 * n * n)) (choices : List (Fin n × Option (Fin (2 * n))))
      (u : List (Option (Fin (2 * n)))) (a : Assignment (2 * n * n)),
      r ≤ k' →
      (∀ t ∈ F, t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ r ∧
        hasPosHoleClash n hn0 t = false ∧
        ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true) →
      u ∈ holeSpace n G →
      (buildInjNode n hn0 G k' s₀ r d F choices).failPred u = false →
      HoleInjective n a →
      AgreeChoices hn0 G choices a →
      uMatchesAssign n hn0 G u a →
      (buildInjNode n hn0 G k' s₀ r d F choices).toDT.eval a = F.eval a
  | 0, d, F, choices, u, a, _, hF, _, _, _, _, _ => by
      dsimp only [buildInjNode]
      by_cases hnil : F.any List.isEmpty = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hnil h]
        rw [InjSwitchNode.toDT_leaf]; dsimp only [ResKDT.eval]
        obtain ⟨t, htF, hte⟩ := List.any_eq_true.mp hnil
        have hte' : t = [] := List.isEmpty_iff.mp hte
        exact ((ResKDNF.eval_eq_true_iff F a).mpr ⟨t, htF, by subst hte'; rfl⟩).symm
      · rw [ite_eq_right_iff.mpr fun h => absurd h hnil]
        rw [InjSwitchNode.toDT_leaf]; dsimp only [ResKDT.eval]
        symm
        apply Bool.eq_false_iff.mpr
        intro ht
        obtain ⟨t, htF, _⟩ := (ResKDNF.eval_eq_true_iff F a).mp ht
        have hlen := (hF t htF).2.2.1
        have hte : t.isEmpty = true := List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero (by omega))
        exact hnil (List.any_eq_true.mpr ⟨t, htF, hte⟩)
  | r + 1, d, F, choices, u, a, hr_le, hF, hum, hfail, ha_inj, hag, huma => by
      dsimp only [buildInjNode] at hfail ⊢
      by_cases hE : F.isEmpty = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hE h]
        rw [InjSwitchNode.toDT_leaf]; dsimp only [ResKDT.eval]
        obtain rfl := List.isEmpty_iff.mp hE
        rfl
      · rw [ite_eq_right_iff.mpr fun h => absurd h hE] at hfail ⊢
        by_cases hnil : F.any List.isEmpty = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hnil h]
          rw [InjSwitchNode.toDT_leaf]; dsimp only [ResKDT.eval]
          obtain ⟨t, htF, hte⟩ := List.any_eq_true.mp hnil
          have hte' : t = [] := List.isEmpty_iff.mp hte
          exact ((ResKDNF.eval_eq_true_iff F a).mpr ⟨t, htF, by subst hte'; rfl⟩).symm
        · rw [ite_eq_right_iff.mpr fun h => absurd h hnil] at hfail ⊢
          let blocks := greedyHoleBlocks n hn0 F
          let R_bound := krRDepth n k' s₀ d
          by_cases hcap : krRDepth n k' s₀ d ≤ (greedyHoleBlocks n hn0 F).length
          · rw [ite_eq_left_iff.mpr fun h => absurd hcap h] at hfail ⊢
            rw [InjSwitchNode.failPred_caught] at hfail
            rw [InjSwitchNode.toDT_caught]; dsimp only [ResKDT.eval]
            have hany : ((blocks.take R_bound).map (blockWitness n hn0 G)).any
                (fun bw => bw.all fun pj => u[pj.1.val]? == some (some pj.2)) = true := by
              by_contra hnt
              have hf : ((blocks.take R_bound).map (blockWitness n hn0 G)).any
                  (fun bw => bw.all fun pj => u[pj.1.val]? == some (some pj.2)) = false :=
                Bool.eq_false_iff.mpr hnt
              change (!(List.any ((blocks.take R_bound).map (blockWitness n hn0 G))
                (fun bw => bw.all fun pj => u[pj.1.val]? == some (some pj.2)))) = false at hfail
              rw [hf] at hfail; cases hfail
            obtain ⟨bw, hbw_mem, hbw_all⟩ := List.any_eq_true.mp hany
            obtain ⟨b, hb_take, rfl⟩ := List.mem_map.mp hbw_mem
            have hb_F : b ∈ F := (greedyHoleBlocks_props hn0 F).1 b (List.mem_of_mem_take hb_take)
            have hbp := hF b hb_F
            have hsat : ∀ pj ∈ blockWitness n hn0 G b,
                a (wphpVar (2 * n) n pj.2 pj.1) = true ∧
                ∀ p' : Fin (2 * n), p' ≠ pj.2 → a (wphpVar (2 * n) n p' pj.1) = false := by
              intro pj hpj
              have hbeq := (List.all_eq_true.mp hbw_all) pj hpj
              have hu_eq : u[pj.1.val]? = some (some pj.2) := beq_iff_eq.mp hbeq
              exact huma.2 pj.1 pj.2 hu_eq
            have hble : b.length ≤ k' := Nat.le_trans hbp.2.2.1 hr_le
            symm
            exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨b, hb_F,
              blockWitness_sat hn0 G hk_lt hbp.1 hbp.2.1 hble hbp.2.2.2.1 hsat⟩
          · rw [ite_eq_right_iff.mpr fun h => absurd h hcap] at hfail ⊢
            let J := dedupLits (blocks.flatMap (termHoles n hn0))
            obtain ⟨ch', hag', hfail', _, hJ_ch, heq_dt⟩ := buildHoleBranch_eval hn0 G
              (fun choices' => buildInjNode n hn0 G k' s₀ r (d + 1)
                (injCleanApply n hn0 G choices' F) choices')
              J choices u a hum hfail ha_inj hag huma
            rw [heq_dt]
            have hdrop : ∀ t₀ ∈ F, ∃ l ∈ t₀,
                ch'.find? (fun q => decide (q.1 = decodeWphpHole hn0 l.var)) ≠ none := by
              intro t₀ ht₀F
              have ht₀ne : t₀ ≠ [] := fun hnil0 =>
                hnil (List.any_eq_true.mpr ⟨t₀, ht₀F, List.isEmpty_iff.mpr hnil0⟩)
              obtain ⟨l, hl, hlj⟩ := (greedyHoleBlocks_props hn0 F).2.2 t₀ ht₀F ht₀ne
              obtain ⟨o₀, ho₀⟩ := hJ_ch (decodeWphpHole hn0 l.var) (mem_dedupLits.mpr hlj)
              refine ⟨l, hl, fun hnone => ?_⟩
              have hf := List.find?_eq_none.mp hnone (decodeWphpHole hn0 l.var, o₀) ho₀
              simp at hf
            have hF'_len := mem_injCleanApply_shrink hn0 G (fun t ht => (hF t ht).2.2.1) hdrop
            have hF'_ok : ∀ t ∈ injCleanApply n hn0 G ch' F,
                t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ r ∧
                hasPosHoleClash n hn0 t = false ∧
                ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true := by
              intro t ht
              have hp := mem_injCleanApply_props hn0 G ch' F (fun t₀ ht₀ => (hF t₀ ht₀).2.2.1) t ht
              exact ⟨hp.1, hp.2.1, hF'_len t ht, hp.2.2.2.1, fun l hl => (hp.2.2.2.2 l hl).1⟩
            have hih := buildInjNode_eval hn0 G k' s₀ hk' hk_lt r (d + 1)
              (injCleanApply n hn0 G ch' F) ch' u a (by omega)
              hF'_ok hum hfail' ha_inj hag' huma
            exact hih.trans (injCleanApply_eval hn0 G ch' F ha_inj hag')

private theorem krCountTrue_congr {α : Type} {P Q : α → Bool} :
    ∀ xs : List α, (∀ x ∈ xs, P x = Q x) → krCountTrue P xs = krCountTrue Q xs
  | [], _ => rfl
  | x :: xs, h => by
      dsimp only [krCountTrue]
      rw [h x List.mem_cons_self,
        krCountTrue_congr xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem holeSubSpace_indep_swap {α : Type} :
    ∀ (Ls : List (List α)) (fixed : Nat → Option α) (e₀ : Nat), e₀ < Ls.length →
      ∀ (P : List α → Bool) (x y : α),
        (∀ u v, u ∈ holeSubSpace Ls (holeSetFixed fixed e₀ x) →
          v ∈ holeSubSpace Ls (holeSetFixed fixed e₀ y) →
          (∀ i, i ≠ e₀ → u[i]? = v[i]?) → P u = P v) →
        krCountTrue P (holeSubSpace Ls (holeSetFixed fixed e₀ x)) =
          krCountTrue P (holeSubSpace Ls (holeSetFixed fixed e₀ y))
  | [], _, _, he₀, _, _, _, _ => by simp at he₀
  | L :: Ls, fixed, 0, _, P, x, y, hP => by
      have hx0 : holeSetFixed fixed 0 x 0 = some x := by dsimp only [holeSetFixed]; simp
      have hy0 : holeSetFixed fixed 0 y 0 = some y := by dsimp only [holeSetFixed]; simp
      have hsh : ∀ z, holeSubSpace Ls (fun idx => holeSetFixed fixed 0 z (idx + 1)) =
          holeSubSpace Ls (fun idx => fixed (idx + 1)) := fun z =>
        holeSubSpace_congr Ls _ _ fun idx _ => by dsimp only [holeSetFixed]; simp
      dsimp only [holeSubSpace]
      rw [hx0, hy0, hsh x, hsh y, krCountTrue_map, krCountTrue_map]
      refine krCountTrue_congr _ fun ys hys => ?_
      have hu : x :: ys ∈ holeSubSpace (L :: Ls) (holeSetFixed fixed 0 x) := by
        dsimp only [holeSubSpace]; rw [hx0, hsh x]; exact List.mem_map.mpr ⟨ys, hys, rfl⟩
      have hv : y :: ys ∈ holeSubSpace (L :: Ls) (holeSetFixed fixed 0 y) := by
        dsimp only [holeSubSpace]; rw [hy0, hsh y]; exact List.mem_map.mpr ⟨ys, hys, rfl⟩
      refine hP (x :: ys) (y :: ys) hu hv fun i hi => ?_
      cases i with
      | zero => exact absurd rfl hi
      | succ i' => rfl
  | L :: Ls, fixed, e' + 1, he₀, P, x, y, hP => by
      have he' : e' < Ls.length := Nat.lt_of_succ_lt_succ he₀
      have h0eq : ∀ z, holeSetFixed fixed (e' + 1) z 0 = fixed 0 := fun z => by
        dsimp only [holeSetFixed]
        exact ite_eq_right_iff.mpr fun h => absurd h (Nat.succ_ne_zero e').symm
      have hsh : ∀ z, holeSubSpace Ls (fun idx => holeSetFixed fixed (e' + 1) z (idx + 1)) =
          holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' z) := fun z =>
        holeSubSpace_congr Ls _ _ fun idx _ => by
          dsimp only [holeSetFixed]
          by_cases h : idx = e'
          · subst h; simp
          · have h1 : idx + 1 ≠ e' + 1 := by omega
            simp [h, h1]
      dsimp only [holeSubSpace]
      rw [h0eq x, h0eq y, hsh x, hsh y]
      cases hf0 : fixed 0 with
      | some a₀ =>
          rw [krCountTrue_map, krCountTrue_map]
          refine holeSubSpace_indep_swap Ls (fun idx => fixed (idx + 1)) e' he'
            (fun ys => P (a₀ :: ys)) x y fun u' v' hu' hv' huv' => ?_
          have hu : a₀ :: u' ∈ holeSubSpace (L :: Ls) (holeSetFixed fixed (e' + 1) x) := by
            dsimp only [holeSubSpace]; rw [h0eq x, hf0, hsh x]; exact List.mem_map.mpr ⟨u', hu', rfl⟩
          have hv : a₀ :: v' ∈ holeSubSpace (L :: Ls) (holeSetFixed fixed (e' + 1) y) := by
            dsimp only [holeSubSpace]; rw [h0eq y, hf0, hsh y]; exact List.mem_map.mpr ⟨v', hv', rfl⟩
          refine hP (a₀ :: u') (a₀ :: v') hu hv fun i hi => ?_
          cases i with
          | zero => rfl
          | succ i' => exact huv' i' (fun h => hi (congrArg Nat.succ h))
      | none =>
          rw [krCountTrue_flatMap, krCountTrue_flatMap]
          have hsum_congr : ∀ xs : List α, (∀ a₀ ∈ L, a₀ ∈ L) →
              (∀ a₀ ∈ xs, krCountTrue P (List.map (fun ys => a₀ :: ys)
                  (holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' x))) =
                krCountTrue P (List.map (fun ys => a₀ :: ys)
                  (holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' y)))) →
              krSumMap (fun a₀ => krCountTrue P (List.map (fun ys => a₀ :: ys)
                  (holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' x)))) xs =
                krSumMap (fun a₀ => krCountTrue P (List.map (fun ys => a₀ :: ys)
                  (holeSubSpace Ls (holeSetFixed (fun idx => fixed (idx + 1)) e' y)))) xs := by
            intro xs _ hc
            induction xs with
            | nil => rfl
            | cons z zs ihz =>
                dsimp only [krSumMap]
                rw [hc z List.mem_cons_self, ihz fun w hw => hc w (List.mem_cons_of_mem _ hw)]
          refine hsum_congr L (fun _ h => h) fun a₀ ha₀ => ?_
          rw [krCountTrue_map, krCountTrue_map]
          refine holeSubSpace_indep_swap Ls (fun idx => fixed (idx + 1)) e' he'
            (fun ys => P (a₀ :: ys)) x y fun u' v' hu' hv' huv' => ?_
          have hu : a₀ :: u' ∈ holeSubSpace (L :: Ls) (holeSetFixed fixed (e' + 1) x) := by
            dsimp only [holeSubSpace]; rw [h0eq x, hf0, hsh x]
            exact List.mem_flatMap.mpr ⟨a₀, ha₀, List.mem_map.mpr ⟨u', hu', rfl⟩⟩
          have hv : a₀ :: v' ∈ holeSubSpace (L :: Ls) (holeSetFixed fixed (e' + 1) y) := by
            dsimp only [holeSubSpace]; rw [h0eq y, hf0, hsh y]
            exact List.mem_flatMap.mpr ⟨a₀, ha₀, List.mem_map.mpr ⟨v', hv', rfl⟩⟩
          refine hP (a₀ :: u') (a₀ :: v') hu hv fun i hi => ?_
          cases i with
          | zero => rfl
          | succ i' => exact huv' i' (fun h => hi (congrArg Nat.succ h))

private theorem eighteen_krD_add_one_le {n : Nat} (hn : 2 ^ 20 ≤ n) :
    18 * krD n + 1 ≤ 2 ^ (ceilLog2 n + 11) := by
  have hR1 : 1 ≤ ceilLog2 n := by
    have h := ceilLog2_mono (2 ^ 20) n hn; rw [ceilLog2_two_pow] at h; omega
  have hc_pow : ceilLog2 n ≤ 2 ^ ceilLog2 n := Nat.lt_two_pow_self.le
  have hpow : 2 ^ (ceilLog2 n + 11) = 2048 * 2 ^ ceilLog2 n := by
    rw [Nat.pow_add]; ring
  have hkr : krD n = 64 * ceilLog2 n := rfl
  rw [hkr, hpow]
  omega

private theorem mem_injCleanApply_sub {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (choices : List (Fin n × Option (Fin (2 * n)))) (F : ResKDNF (2 * n * n)) :
    ∀ t ∈ injCleanApply n hn0 G choices F, ∃ t₀ ∈ F, ∀ l ∈ t, l ∈ t₀ := by
  intro t ht
  dsimp only [injCleanApply, cleanDNF] at ht
  obtain ⟨htc, _⟩ := List.mem_filter.mp ht
  obtain ⟨t₁, ht₁f, rfl⟩ := List.mem_map.mp htc
  obtain ⟨ht₁m, _⟩ := List.mem_filter.mp ht₁f
  dsimp only [applyResDNF] at ht₁m
  obtain ⟨t₀, ht₀F, ht₀r⟩ := List.mem_filterMap.mp ht₁m
  dsimp only [applyResTerm] at ht₀r
  by_cases hkill : t₀.any (litKilledBy (holeChoiceRes n hn0 G choices)) = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hkill h] at ht₀r; cases ht₀r
  · have hkf : t₀.any (litKilledBy (holeChoiceRes n hn0 G choices)) = false :=
      Bool.eq_false_iff.mpr hkill
    rw [hkf] at ht₀r; simp only [Bool.false_eq_true, ↓reduceIte] at ht₀r
    injection ht₀r with ht₁def
    refine ⟨t₀, ht₀F, fun l hl => ?_⟩
    have hl₁ := mem_dedupLits.mp hl
    rw [← ht₁def] at hl₁
    exact (List.mem_filter.mp hl₁).1

private theorem buildHoleBranch_failPred_indep_hole {n : Nat} (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → InjSwitchNode n) (e : Nat)
    (hcont : ∀ ch (u v : List (Option (Fin (2 * n)))),
      (∀ i, i ≠ e → u[i]? = v[i]?) → (cont ch).failPred u = (cont ch).failPred v) :
    ∀ (J : List (Fin n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      (∀ j ∈ J, j.val ≠ e) →
      ∀ (u v : List (Option (Fin (2 * n)))),
        (∀ i, i ≠ e → u[i]? = v[i]?) →
        (buildHoleBranch G cont J choices).failPred u =
          (buildHoleBranch G cont J choices).failPred v
  | [], choices, _, u, v, huv => hcont choices u v huv
  | j :: js, choices, hJ, u, v, huv => by
      dsimp only [buildHoleBranch]
      rw [InjSwitchNode.failPred_splitHole, InjSwitchNode.failPred_splitHole]
      have hjne : j.val ≠ e := hJ j List.mem_cons_self
      have hjs : ∀ j' ∈ js, j'.val ≠ e := fun j' hj' => hJ j' (List.mem_cons_of_mem _ hj')
      have hucomp : ∀ o, uCompatChoice u j o = uCompatChoice v j o := fun o => by
        dsimp only [uCompatChoice]; rw [huv j.val hjne]
      have hnone := buildHoleBranch_failPred_indep_hole G cont e hcont js ((j, none) :: choices) hjs u v huv
      rw [hucomp none, hnone]
      congr 1
      rw [List.any_map, List.any_map]
      have hcongr : ∀ xs : List (Fin (2 * n)),
          xs.any (fun p => uCompatChoice u j (some p) &&
            (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u) =
          xs.any (fun p => uCompatChoice v j (some p) &&
            (buildHoleBranch G cont js ((j, some p) :: choices)).failPred v) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons p ps ih =>
            dsimp only [List.any_cons]
            rw [hucomp (some p),
              buildHoleBranch_failPred_indep_hole G cont e hcont js ((j, some p) :: choices) hjs u v huv,
              ih]
      exact hcongr (holeNbrs G j)

private theorem buildInjNode_failPred_indep (n : Nat) (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (k' s₀ e : Nat) :
    ∀ (r d : Nat) (F : ResKDNF (2 * n * n)) (choices : List (Fin n × Option (Fin (2 * n))))
      (u v : List (Option (Fin (2 * n)))),
      (∀ t ∈ F, ∀ l ∈ t, (decodeWphpHole hn0 l.var).val ≠ e) →
      (∀ i, i ≠ e → u[i]? = v[i]?) →
      (buildInjNode n hn0 G k' s₀ r d F choices).failPred u =
        (buildInjNode n hn0 G k' s₀ r d F choices).failPred v
  | 0, d, F, choices, u, v, _, _ => by
      dsimp only [buildInjNode]
      by_cases hnil : F.any List.isEmpty = true <;> simp [hnil, InjSwitchNode.failPred_leaf]
  | r + 1, d, F, choices, u, v, hFe, huv => by
      dsimp only [buildInjNode]
      by_cases hE : F.isEmpty = true
      · simp [hE, InjSwitchNode.failPred_leaf]
      · simp only [hE, Bool.false_eq_true, ↓reduceIte]
        by_cases hnil : F.any List.isEmpty = true
        · simp [hnil, InjSwitchNode.failPred_leaf]
        · simp only [hnil, Bool.false_eq_true, ↓reduceIte]
          let blocks := greedyHoleBlocks n hn0 F
          let R_bound := krRDepth n k' s₀ d
          by_cases hcap : krRDepth n k' s₀ d ≤ (greedyHoleBlocks n hn0 F).length
          · rw [ite_eq_left_iff.mpr fun h => absurd hcap h,
              InjSwitchNode.failPred_caught, InjSwitchNode.failPred_caught]
            have hbw : ∀ bw ∈ (blocks.take R_bound).map (blockWitness n hn0 G),
                bw.all (fun pj => u[pj.1.val]? == some (some pj.2)) =
                bw.all (fun pj => v[pj.1.val]? == some (some pj.2)) := by
              intro bw hbw
              obtain ⟨b, hb_take, rfl⟩ := List.mem_map.mp hbw
              have hbF : b ∈ F := (greedyHoleBlocks_props hn0 F).1 b (List.mem_of_mem_take hb_take)
              have hall : ∀ pj ∈ blockWitness n hn0 G b, pj.1.val ≠ e := by
                intro pj hpj
                dsimp only [blockWitness] at hpj
                obtain ⟨j, hj, hpjeq⟩ := List.mem_map.mp hpj
                obtain ⟨l, hl, hlj⟩ := (mem_termHoles_iff hn0).mp hj
                have hpj1 : pj.1 = j := by
                  rw [← hpjeq]
                  cases b.find? _ <;> simp only [Prod.fst]
                  cases (holeNbrs G j).find? _ <;> rfl
                rw [hpj1, ← hlj]
                exact hFe b hbF l hl
              have hbw_all : ∀ pjs : List (Fin n × Fin (2 * n)), (∀ pj ∈ pjs, pj.1.val ≠ e) →
                  pjs.all (fun pj => u[pj.1.val]? == some (some pj.2)) =
                    pjs.all (fun pj => v[pj.1.val]? == some (some pj.2)) := by
                intro pjs hpjs
                induction pjs with
                | nil => rfl
                | cons pj pjs' ih =>
                    simp only [List.all_cons, huv pj.1.val (hpjs pj List.mem_cons_self),
                      ih fun q hq => hpjs q (List.mem_cons_of_mem _ hq)]
              exact hbw_all _ hall
            have hany : ∀ bws : List (List (Fin n × Fin (2 * n))),
                (∀ bw ∈ bws, bw.all (fun pj => u[pj.1.val]? == some (some pj.2)) =
                  bw.all (fun pj => v[pj.1.val]? == some (some pj.2))) →
                bws.any (fun bw => bw.all fun pj => u[pj.1.val]? == some (some pj.2)) =
                bws.any (fun bw => bw.all fun pj => v[pj.1.val]? == some (some pj.2)) := by
              intro bws hbws
              induction bws with
              | nil => rfl
              | cons bw bws' ih =>
                  simp only [List.any_cons, hbws bw List.mem_cons_self,
                    ih fun x hx => hbws x (List.mem_cons_of_mem _ hx)]
            rw [hany _ hbw]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hcap]
            let J := dedupLits (blocks.flatMap (termHoles n hn0))
            refine buildHoleBranch_failPred_indep_hole G _ e
              (fun ch u' v' hu'v' => buildInjNode_failPred_indep n hn0 G k' s₀ e r (d + 1)
                (injCleanApply n hn0 G ch F) ch u' v' (fun t ht l hl => by
                  obtain ⟨t₀, ht₀F, ht₀sub⟩ := mem_injCleanApply_sub hn0 G ch F t ht
                  exact hFe t₀ ht₀F l (ht₀sub l hl)) hu'v')
              J choices (fun j hj => by
                obtain ⟨b, hb, hbj⟩ := List.mem_flatMap.mp (mem_dedupLits.mp hj)
                obtain ⟨l, hl, hlj⟩ := (mem_termHoles_iff hn0).mp hbj
                have hbF := (greedyHoleBlocks_props hn0 F).1 b hb
                exact hlj ▸ hFe b hbF l hl) u v huv

private theorem buildHoleBranch_failPred_indep_of {n : Nat} (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → InjSwitchNode n) (j₀ : Fin n)
    (hcont : ∀ ch (u v : List (Option (Fin (2 * n)))),
      (∃ o, (j₀, o) ∈ ch) → (∀ i, i ≠ j₀.val → u[i]? = v[i]?) →
      (cont ch).failPred u = (cont ch).failPred v) :
    ∀ (J : List (Fin n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      j₀ ∉ J → (∃ o, (j₀, o) ∈ choices) →
      ∀ (u v : List (Option (Fin (2 * n)))),
        (∀ i, i ≠ j₀.val → u[i]? = v[i]?) →
        (buildHoleBranch G cont J choices).failPred u =
          (buildHoleBranch G cont J choices).failPred v
  | [], choices, _, hmem, u, v, huv => hcont choices u v hmem huv
  | j :: js, choices, hJ, ⟨o₀, ho₀⟩, u, v, huv => by
      dsimp only [buildHoleBranch]
      rw [InjSwitchNode.failPred_splitHole, InjSwitchNode.failPred_splitHole]
      have hjne : j.val ≠ j₀.val := fun h => hJ ((Fin.ext h) ▸ List.mem_cons_self)
      have hjs_nin : j₀ ∉ js := fun h => hJ (List.mem_cons_of_mem _ h)
      have hucomp : ∀ o, uCompatChoice u j o = uCompatChoice v j o := fun o => by
        dsimp only [uCompatChoice]; rw [huv j.val hjne]
      have hnone : (buildHoleBranch G cont js ((j, none) :: choices)).failPred u =
          (buildHoleBranch G cont js ((j, none) :: choices)).failPred v :=
        buildHoleBranch_failPred_indep_of G cont j₀ hcont js ((j, none) :: choices) hjs_nin
          ⟨o₀, List.mem_cons_of_mem _ ho₀⟩ u v huv
      rw [hucomp none, hnone]
      congr 1
      rw [List.any_map, List.any_map]
      have hcongr : ∀ xs : List (Fin (2 * n)),
          xs.any (fun p => uCompatChoice u j (some p) &&
            (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u) =
          xs.any (fun p => uCompatChoice v j (some p) &&
            (buildHoleBranch G cont js ((j, some p) :: choices)).failPred v) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons p ps ih =>
            dsimp only [List.any_cons]
            rw [hucomp (some p),
              buildHoleBranch_failPred_indep_of G cont j₀ hcont js ((j, some p) :: choices) hjs_nin
                ⟨o₀, List.mem_cons_of_mem _ ho₀⟩ u v huv,
              ih]
      exact hcongr (holeNbrs G j)

private theorem buildHoleBranch_fail_count {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    (cont : List (Fin n × Option (Fin (2 * n))) → InjSwitchNode n) (E_child : Nat)
    (hcont_indep : ∀ ch (j₀ : Fin n) u v,
      (∃ o, (j₀, o) ∈ ch) → (∀ i, i ≠ j₀.val → u[i]? = v[i]?) →
      (cont ch).failPred u = (cont ch).failPred v)
    (hcont_bound : ∀ ch,
      (∀ q ∈ ch, ∀ p, q.2 = some p → p ∈ holeNbrs G q.1) →
      krCountTrue (fun u => (cont ch).failPred u)
          (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed ch)) * 2 ^ E_child ≤
        (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed ch)).length) :
    ∀ (J : List (Fin n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      J.Nodup →
      (∀ j ∈ J, choicesFixed choices j.val = none) →
      (∀ q ∈ choices, ∀ p, q.2 = some p → p ∈ holeNbrs G q.1) →
      krCountTrue (fun u => (buildHoleBranch G cont J choices).failPred u)
          (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)) *
          2 ^ E_child ≤
        2 ^ ((ceilLog2 n + 11) * J.length) *
          (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)).length
  | [], choices, _, _, hch_ok => by
      simp only [buildHoleBranch, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]
      exact hcont_bound choices hch_ok
  | j :: js, choices, hJnd, hfree, hch_ok => by
      let Ls := (List.finRange n).map (holeOpts n G)
      have hLs_len : Ls.length = n := by dsimp only [Ls]; rw [List.length_map, List.length_finRange]
      have hj_lt : j.val < Ls.length := hLs_len.symm ▸ j.isLt
      have hj_free : choicesFixed choices j.val = none := hfree j List.mem_cons_self
      have hjs_nd : js.Nodup := (List.nodup_cons.mp hJnd).2
      have hj_nin : j ∉ js := (List.nodup_cons.mp hJnd).1
      have hLlen : (Ls[j.val]'hj_lt).length = krQ0 n := by
        dsimp only [Ls]; simp only [List.getElem_map, List.getElem_finRange]
        exact holeOpts_length hn G j
      have hfub := holeSubSpace_fubini Ls (choicesFixed choices) j.val hj_lt hj_free
        (fun u => (buildHoleBranch G cont (j :: js) choices).failPred u)
      let Qsub := (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)).length
      have hlen_fix : (holeSubSpace Ls (choicesFixed choices)).length = krQ0 n * Qsub := by
        have hl := holeSubSpace_length_setFixed Ls (choicesFixed choices) hj_lt hj_free none
        rwa [hLlen] at hl
      have hlen_x : ∀ x : Option (Fin (2 * n)),
          (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val x)).length = Qsub := fun x => by
        have hl := holeSubSpace_length_setFixed Ls (choicesFixed choices) hj_lt hj_free x
        have hQ0_pos : 0 < krQ0 n := by
          dsimp only [krQ0, krD]
          have hR : 1 ≤ ceilLog2 n := by
            have h := ceilLog2_mono (2 ^ 20) n hn; rw [ceilLog2_two_pow] at h; omega
          exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega)
        rw [hLlen, hlen_fix] at hl
        exact (Nat.mul_left_cancel hQ0_pos hl).symm
      have h18_pow : (holeNbrs G j).length + 1 ≤ 2 ^ (ceilLog2 n + 11) :=
        Nat.le_trans (Nat.add_le_add_right (G.holeDeg_le j) 1) (eighteen_krD_add_one_le hn)
      have hstep : ∀ x ∈ Ls[j.val]'hj_lt,
          krCountTrue (fun u => (buildHoleBranch G cont (j :: js) choices).failPred u)
            (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val x)) * 2 ^ E_child ≤
          2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * Qsub := by
        intro x hxL
        have hfree_js : ∀ (o : Option (Fin (2 * n))) (j' : Fin n), j' ∈ js →
            choicesFixed ((j, o) :: choices) j'.val = none := by
          intro o j' hj'
          rw [choicesFixed_cons]
          dsimp only [holeSetFixed]
          have hne : j'.val ≠ j.val := fun h => hj_nin ((Fin.ext h) ▸ hj')
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          exact hfree j' (List.mem_cons_of_mem _ hj')
        cases hx : x with
        | some p =>
            have hp_nbr : p ∈ holeNbrs G j := by
              dsimp only [Ls] at hxL
              simp only [List.getElem_map, List.getElem_finRange] at hxL
              rw [hx] at hxL
              exact (mem_holeOpts_some_iff G j p).mp hxL
            have hsub_eq : krCountTrue (fun u => (buildHoleBranch G cont (j :: js) choices).failPred u)
                (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val (some p))) =
                krCountTrue (fun u => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u)
                  (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val (some p))) := by
              refine krCountTrue_congr _ fun u hu => ?_
              have hu_get := (mem_holeSubSpace_props Ls _ u hu).2 j.val (some p) hj_lt
                (by dsimp only [holeSetFixed]; simp)
              dsimp only [buildHoleBranch]
              rw [InjSwitchNode.failPred_splitHole]
              have hc_none : uCompatChoice u j none = false := by
                dsimp only [uCompatChoice]; rw [hu_get]; rfl
              rw [hc_none, Bool.false_and, Bool.or_false]
              have hnd_g := holeNbrs_nodup G j
              have hany_eq : ∀ ps : List (Fin (2 * n)), ps.Nodup →
                  ps.any (fun p' => uCompatChoice u j (some p') &&
                    (buildHoleBranch G cont js ((j, some p') :: choices)).failPred u) =
                  (if memBool p ps then
                    (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u else false) := by
                intro ps hpsnd
                induction ps with
                | nil => rfl
                | cons q qs ihqs =>
                    have hndq := List.nodup_cons.mp hpsnd
                    dsimp only [List.any_cons]
                    rw [ihqs hndq.2]
                    by_cases hqp : q = p
                    · subst hqp
                      have hcq : uCompatChoice u j (some q) = true := by
                        dsimp only [uCompatChoice]; rw [hu_get]; simp
                      have hmem : memBool q (q :: qs) = true := kr_memBool_iff.mpr List.mem_cons_self
                      have hnin : q ∉ qs := hndq.1
                      have hm_f : memBool q qs = false := kr_memBool_false_iff.mpr hnin
                      simp [hcq, hmem, hm_f]
                    · have hcq : uCompatChoice u j (some q) = false := by
                        dsimp only [uCompatChoice]; rw [hu_get]; simp [Ne.symm hqp]
                      have hmem : memBool p (q :: qs) = memBool p qs := by
                        apply Bool.eq_iff_iff.mpr
                        rw [kr_memBool_iff, kr_memBool_iff, List.mem_cons]
                        exact ⟨fun h => h.elim (fun he => absurd he.symm hqp) id, fun h => Or.inr h⟩
                      rw [hmem]
                      simp [hcq]
              rw [List.any_map]
              have hmap_any : (holeNbrs G j).any (fun p' => uCompatChoice u j (some p') &&
                    (buildHoleBranch G cont js ((j, some p') :: choices)).failPred u) =
                  (if memBool p (holeNbrs G j) then
                    (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u else false) :=
                hany_eq (holeNbrs G j) hnd_g
              dsimp only [Function.comp_def] at hmap_any ⊢
              rw [hmap_any, kr_memBool_iff.mpr hp_nbr]
              rfl
            rw [hsub_eq, ← choicesFixed_cons j (some p) choices]
            have hch' : ∀ q ∈ (j, some p) :: choices, ∀ p', q.2 = some p' → p' ∈ holeNbrs G q.1 := by
              intro q hq p' hp'
              rcases List.mem_cons.mp hq with rfl | hqc
              · injection hp' with hp'eq; exact hp'eq ▸ hp_nbr
              · exact hch_ok q hqc p' hp'
            have hih := buildHoleBranch_fail_count hn G cont E_child hcont_indep hcont_bound js
              ((j, some p) :: choices) hjs_nd (hfree_js (some p)) hch'
            have hlen_x' := hlen_x (some p)
            rw [← choicesFixed_cons j (some p) choices] at hlen_x'
            rw [hlen_x'] at hih
            have hpow1 : 2 ^ ((ceilLog2 n + 11) * js.length) ≤
                2 ^ ((ceilLog2 n + 11) * (js.length + 1)) :=
              Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_left _ (Nat.le_succ _))
            exact Nat.le_trans hih (Nat.mul_le_mul_right Qsub hpow1)
        | none =>
            have hle_sum : krCountTrue (fun u => (buildHoleBranch G cont (j :: js) choices).failPred u)
                (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)) ≤
                krSumMap (fun p => krCountTrue
                  (fun u => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u)
                  (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)))
                  (holeNbrs G j) +
                krCountTrue (fun u => (buildHoleBranch G cont js ((j, none) :: choices)).failPred u)
                  (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)) := by
              let sub := holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)
              change krCountTrue _ sub ≤ krSumMap (fun p => krCountTrue _ sub) (holeNbrs G j) +
                krCountTrue _ sub
              clear * -
              induction sub with
              | nil => simp [krCountTrue, krSumMap]
              | cons u us ih =>
                  have hsplit_u : (if (buildHoleBranch G cont (j :: js) choices).failPred u then 1 else 0) ≤
                      krSumMap (fun p => if (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u
                        then 1 else 0) (holeNbrs G j) +
                      (if (buildHoleBranch G cont js ((j, none) :: choices)).failPred u then 1 else 0) := by
                    cases hcur : (buildHoleBranch G cont (j :: js) choices).failPred u with
                    | false => simp
                    | true =>
                        simp only [↓reduceIte]
                        dsimp only [buildHoleBranch] at hcur
                        rw [InjSwitchNode.failPred_splitHole] at hcur
                        cases hb_none : (buildHoleBranch G cont js ((j, none) :: choices)).failPred u with
                        | true => simp
                        | false =>
                            rw [hb_none, Bool.and_false, Bool.or_false, List.any_map] at hcur
                            have hany_le : ∀ ps : List (Fin (2 * n)),
                                ps.any (fun p => uCompatChoice u j (some p) &&
                                  (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u) = true →
                                1 ≤ krSumMap (fun p =>
                                  if (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u
                                  then 1 else 0) ps := by
                              intro ps hps
                              induction ps with
                              | nil => simp at hps
                              | cons p ps' ihp =>
                                  rw [List.any_cons, Bool.or_eq_true] at hps
                                  dsimp only [krSumMap]
                                  rcases hps with hp | hps'
                                  · rw [(Bool.and_eq_true _ _).mp hp |>.2]; simp
                                  · have := ihp hps'; omega
                            exact hany_le (holeNbrs G j) hcur
                  have hsum_push : krSumMap (fun p =>
                        (if (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u then 1 else 0) +
                        krCountTrue (fun v => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred v) us)
                        (holeNbrs G j) =
                      krSumMap (fun p => if (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u
                        then 1 else 0) (holeNbrs G j) +
                      krSumMap (fun p => krCountTrue
                        (fun v => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred v) us)
                        (holeNbrs G j) := by
                    induction holeNbrs G j with
                    | nil => simp [krSumMap]
                    | cons p ps' ihp => dsimp only [krSumMap]; rw [ihp]; omega
                  dsimp only [krCountTrue] at hsum_push ⊢
                  rw [hsum_push]
                  omega
            have hterm_p : ∀ p ∈ holeNbrs G j,
                krCountTrue (fun u => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u)
                  (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)) * 2 ^ E_child ≤
                2 ^ ((ceilLog2 n + 11) * js.length) * Qsub := by
              intro p hp_nbr
              have hswap := holeSubSpace_indep_swap Ls (choicesFixed choices) j.val hj_lt
                (fun u => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u)
                none (some p) fun u v _ _ huv =>
                  buildHoleBranch_failPred_indep_of G cont j
                    (fun ch u' v' hmem hu'v' => hcont_indep ch j u' v' hmem hu'v')
                    js ((j, some p) :: choices) hj_nin ⟨some p, List.mem_cons_self⟩ u v huv
              rw [hswap, ← choicesFixed_cons j (some p) choices]
              have hch' : ∀ q ∈ (j, some p) :: choices, ∀ p', q.2 = some p' → p' ∈ holeNbrs G q.1 := by
                intro q hq p' hp'
                rcases List.mem_cons.mp hq with rfl | hqc
                · injection hp' with hp'eq; exact hp'eq ▸ hp_nbr
                · exact hch_ok q hqc p' hp'
              have hih := buildHoleBranch_fail_count hn G cont E_child hcont_indep hcont_bound js
                ((j, some p) :: choices) hjs_nd (hfree_js (some p)) hch'
              have hlen_p := hlen_x (some p)
              dsimp only [Ls] at hlen_p
              rw [← choicesFixed_cons j (some p) choices] at hlen_p
              rw [hlen_p] at hih
              exact hih
            have hterm_none :
                krCountTrue (fun u => (buildHoleBranch G cont js ((j, none) :: choices)).failPred u)
                  (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)) * 2 ^ E_child ≤
                2 ^ ((ceilLog2 n + 11) * js.length) * Qsub := by
              have hch' : ∀ q ∈ (j, none) :: choices, ∀ p', q.2 = some p' → p' ∈ holeNbrs G q.1 := by
                intro q hq p' hp'
                rcases List.mem_cons.mp hq with rfl | hqc
                · cases hp'
                · exact hch_ok q hqc p' hp'
              have hih := buildHoleBranch_fail_count hn G cont E_child hcont_indep hcont_bound js
                ((j, none) :: choices) hjs_nd (hfree_js none) hch'
              rw [choicesFixed_cons j none choices] at hih
              exact hih
            have hsum_bd : krSumMap (fun p => krCountTrue
                (fun u => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u)
                (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)) * 2 ^ E_child)
                (holeNbrs G j) ≤
                (holeNbrs G j).length * (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) := by
              calc krSumMap (fun p => _ * 2 ^ E_child) (holeNbrs G j)
                  ≤ krSumMap (fun _ => 2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) (holeNbrs G j) :=
                    krSumMap_le_sumMap _ hterm_p
                _ = (holeNbrs G j).length * (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) :=
                    krSumMap_const _ _
            have hpush_mul : krSumMap (fun p => krCountTrue
                  (fun u => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u)
                  (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)))
                  (holeNbrs G j) * 2 ^ E_child =
                krSumMap (fun p => krCountTrue
                  (fun u => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u)
                  (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)) * 2 ^ E_child)
                  (holeNbrs G j) := by
              clear * -
              induction holeNbrs G j with
              | nil => simp [krSumMap]
              | cons p ps ih => dsimp only [krSumMap]; rw [Nat.add_mul, ih]
            have hadd_sum := Nat.add_le_add hsum_bd hterm_none
            calc krCountTrue (fun u => (buildHoleBranch G cont (j :: js) choices).failPred u)
                  (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)) * 2 ^ E_child
                ≤ (krSumMap (fun p => krCountTrue
                    (fun u => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u)
                    (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)))
                    (holeNbrs G j) +
                  krCountTrue (fun u => (buildHoleBranch G cont js ((j, none) :: choices)).failPred u)
                    (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none))) *
                    2 ^ E_child := Nat.mul_le_mul_right _ hle_sum
              _ = krSumMap (fun p => krCountTrue
                    (fun u => (buildHoleBranch G cont js ((j, some p) :: choices)).failPred u)
                    (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)) * 2 ^ E_child)
                    (holeNbrs G j) +
                  krCountTrue (fun u => (buildHoleBranch G cont js ((j, none) :: choices)).failPred u)
                    (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val none)) *
                    2 ^ E_child := by rw [Nat.add_mul, hpush_mul]
              _ ≤ (holeNbrs G j).length * (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) +
                  2 ^ ((ceilLog2 n + 11) * js.length) * Qsub := hadd_sum
              _ = ((holeNbrs G j).length + 1) * (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) := by ring
              _ ≤ 2 ^ (ceilLog2 n + 11) * (2 ^ ((ceilLog2 n + 11) * js.length) * Qsub) :=
                  Nat.mul_le_mul_right _ h18_pow
              _ = 2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * Qsub := by
                  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; ring
      have hsum_total := krSumMap_le_sumMap (Ls[j.val]'hj_lt) hstep
      have hmul_fub : krSumMap (fun x => krCountTrue
            (fun u => (buildHoleBranch G cont (j :: js) choices).failPred u)
            (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val x))) (Ls[j.val]'hj_lt) *
          2 ^ E_child =
          krSumMap (fun x => krCountTrue
            (fun u => (buildHoleBranch G cont (j :: js) choices).failPred u)
            (holeSubSpace Ls (holeSetFixed (choicesFixed choices) j.val x)) * 2 ^ E_child)
            (Ls[j.val]'hj_lt) := by
        clear * -
        induction Ls[j.val]'hj_lt with
        | nil => simp [krSumMap]
        | cons x xs ih => dsimp only [krSumMap]; rw [Nat.add_mul, ih]
      change krCountTrue (fun u => (buildHoleBranch G cont (j :: js) choices).failPred u)
          (holeSubSpace Ls (choicesFixed choices)) * 2 ^ E_child ≤
        2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * (holeSubSpace Ls (choicesFixed choices)).length
      rw [hfub, hmul_fub]
      calc krSumMap _ (Ls[j.val]'hj_lt)
          ≤ krSumMap (fun _ => 2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * Qsub) (Ls[j.val]'hj_lt) :=
            hsum_total
        _ = (Ls[j.val]'hj_lt).length * (2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * Qsub) :=
            krSumMap_const _ _
        _ = 2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * (krQ0 n * Qsub) := by rw [hLlen]; ring
        _ = 2 ^ ((ceilLog2 n + 11) * (js.length + 1)) * (holeSubSpace Ls (choicesFixed choices)).length := by
            rw [hlen_fix]

private theorem buildInjNode_fail_count {n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    (k' s₀ : Nat) (hk' : 1 ≤ k') (hk_lt : k' < 2 * krD n) :
    ∀ (r d : Nat) (F : ResKDNF (2 * n * n)) (choices : List (Fin n × Option (Fin (2 * n)))),
      (∀ t ∈ F, t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ k' ∧
        hasPosHoleClash n (by omega) t = false ∧
        ∀ l ∈ t, G.adj (decodeWphpPigeon (by omega) l.var) (decodeWphpHole (by omega) l.var) = true ∧
          choicesFixed choices (decodeWphpHole (by omega) l.var).val = none) →
      (∀ q ∈ choices, ∀ p, q.2 = some p → p ∈ holeNbrs G q.1) →
      krCountTrue (fun u => (buildInjNode n (by omega) G k' s₀ r d F choices).failPred u)
          (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)) *
          2 ^ krEDepth n k' s₀ d ≤
        (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)).length
  | 0, d, F, choices, _, _ => by
      dsimp only [buildInjNode]
      by_cases hnil : F.any List.isEmpty = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hnil h]
        have hzero : krCountTrue (fun u =>
            (InjSwitchNode.leaf true : InjSwitchNode n).failPred u)
            (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)) = 0 :=
          krCountTrue_eq_zero_of_all_false _ fun _ _ => InjSwitchNode.failPred_leaf _ true
        rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
      · rw [ite_eq_right_iff.mpr fun h => absurd h hnil]
        have hzero : krCountTrue (fun u =>
            (InjSwitchNode.leaf false : InjSwitchNode n).failPred u)
            (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)) = 0 :=
          krCountTrue_eq_zero_of_all_false _ fun _ _ => InjSwitchNode.failPred_leaf _ false
        rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
  | r + 1, d, F, choices, hF, hch_ok => by
      have hn0 : 0 < n := by omega
      dsimp only [buildInjNode]
      by_cases hE : F.isEmpty = true
      · rw [ite_eq_left_iff.mpr fun h => absurd hE h]
        have hzero : krCountTrue (fun u =>
            (InjSwitchNode.leaf false : InjSwitchNode n).failPred u)
            (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)) = 0 :=
          krCountTrue_eq_zero_of_all_false _ fun _ _ => InjSwitchNode.failPred_leaf _ false
        rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
      · rw [ite_eq_right_iff.mpr fun h => absurd h hE]
        by_cases hnil : F.any List.isEmpty = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hnil h]
          have hzero : krCountTrue (fun u =>
              (InjSwitchNode.leaf true : InjSwitchNode n).failPred u)
              (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)) = 0 :=
            krCountTrue_eq_zero_of_all_false _ fun _ _ => InjSwitchNode.failPred_leaf _ true
          rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
        · rw [ite_eq_right_iff.mpr fun h => absurd h hnil]
          let blocks := greedyHoleBlocks n hn0 F
          let R_bound := krRDepth n k' s₀ d
          by_cases hcap : krRDepth n k' s₀ d ≤ (greedyHoleBlocks n hn0 F).length
          · rw [ite_eq_left_iff.mpr fun h => absurd hcap h]
            let taken := (blocks.take R_bound).map (blockWitness n hn0 G)
            have hpred_eq : (fun u => (InjSwitchNode.caught taken).failPred u) =
                (fun u => !(taken.any fun bw => bw.all fun pj => u[pj.1.val]? == some (some pj.2))) := by
              funext u; exact InjSwitchNode.failPred_caught u taken
            change krCountTrue (fun u => (InjSwitchNode.caught taken).failPred u) _ * _ ≤ _
            rw [hpred_eq]
            have hblocks_take_ok : ∀ b ∈ blocks.take R_bound, b ∈ F ∧ b ≠ [] := fun b hb => by
              have hb_F : b ∈ F := (greedyHoleBlocks_props hn0 F).1 b (List.mem_of_mem_take hb)
              exact ⟨hb_F, fun hnil_b => hnil (List.any_eq_true.mpr ⟨b, hb_F, List.isEmpty_iff.mpr hnil_b⟩)⟩
            have hflat_map_fn : ∀ ts : List (ResKTerm (2 * n * n)), (∀ b ∈ ts, b ∈ F ∧ b ≠ []) →
                (ts.map (blockWitness n hn0 G)).flatMap (fun bw => bw.map (fun pj => pj.1.val)) =
                  (ts.flatMap (termHoles n hn0)).map Fin.val := by
              intro ts hts
              induction ts with
              | nil => rfl
              | cons b bs ih =>
                  obtain ⟨hbF, hbne⟩ := hts b List.mem_cons_self
                  have hbp := hF b hbF
                  have hbw := blockWitness_props hn0 G hk_lt hbp.1 hbp.2.1 hbp.2.2.1 hbp.2.2.2.1 hbne
                    (fun l hl => (hbp.2.2.2.2 l hl).1)
                  have h1 : (blockWitness n hn0 G b).map (fun pj => pj.1.val) =
                      (termHoles n hn0 b).map Fin.val := by
                    have hc : (fun pj : Fin n × Fin (2 * n) => pj.1.val) = Fin.val ∘ Prod.fst := rfl
                    rw [hc, ← List.map_map, hbw.2.2.1]
                  rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, h1,
                    ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))]
            have htake_sub_nd : ((blocks.take R_bound).flatMap (termHoles n hn0)).Nodup := by
              have happ : blocks.take R_bound ++ blocks.drop R_bound = greedyHoleBlocks n hn0 F :=
                List.take_append_drop R_bound blocks
              have hnd_all := (greedyHoleBlocks_props hn0 F).2.1
              rw [← happ, List.flatMap_append] at hnd_all
              exact (List.nodup_append.mp hnd_all).1
            have htaken_nd : (taken.flatMap (fun b => b.map (fun pj => pj.1.val))).Nodup := by
              dsimp only [taken]
              rw [hflat_map_fn _ hblocks_take_ok]
              exact htake_sub_nd.map (fun a b hab => Fin.ext hab)
            have hbw_props : ∀ bw ∈ taken, 1 ≤ bw.length ∧ bw.length ≤ k' ∧
                ∀ pj ∈ bw, choicesFixed choices pj.1.val = none ∧ some pj.2 ∈ holeOpts n G pj.1 := by
              intro bw hbw
              obtain ⟨b, hb_take, rfl⟩ := List.mem_map.mp hbw
              obtain ⟨hbF, hbne⟩ := hblocks_take_ok b hb_take
              have hbp := hF b hbF
              have hbw_p := blockWitness_props hn0 G hk_lt hbp.1 hbp.2.1 hbp.2.2.1 hbp.2.2.2.1 hbne
                (fun l hl => (hbp.2.2.2.2 l hl).1)
              refine ⟨hbw_p.1, hbw_p.2.1, fun pj hpj => ⟨?_, hbw_p.2.2.2 pj hpj⟩⟩
              have hj_map : pj.1 ∈ (blockWitness n hn0 G b).map Prod.fst := List.mem_map.mpr ⟨pj, hpj, rfl⟩
              rw [hbw_p.2.2.1] at hj_map
              obtain ⟨l, hl, hlj⟩ := (mem_termHoles_iff hn0).mp hj_map
              exact hlj ▸ (hbp.2.2.2.2 l hl).2
            have hav := holeSubSpace_blocks_avoid_count hn G taken (choicesFixed choices) htaken_nd hbw_props
            have htaken_len : taken.length = (krQ0 n) ^ k' * krEDepth n k' s₀ d := by
              dsimp only [taken, R_bound, blocks]
              rw [List.length_map, List.length_take_of_le hcap]
              rfl
            have hQ0_ge2 : 2 ≤ krQ0 n := by
              dsimp only [krQ0, krD]
              have hR20 : 20 ≤ ceilLog2 n := by
                have h := ceilLog2_mono (2 ^ 20) n hn; rwa [ceilLog2_two_pow] at h
              exact Nat.le_trans (by decide : 2 ≤ 8192 * 20 ^ 2 * (64 * 20))
                (Nat.mul_le_mul (Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left hR20 2))
                  (Nat.mul_le_mul_left 64 hR20))
            let A := (krQ0 n) ^ k'
            let E := krEDepth n k' s₀ d
            have hA_ge2 : 2 ≤ A := Nat.le_trans hQ0_ge2 (Nat.le_self_pow (by omega) _)
            have hA_pos : 0 < A := by omega
            have hApow_pos : 0 < A ^ (A * E) := Nat.pow_pos hA_pos
            have htwo_pred := kr_pred_pow_mul_two_le A hA_ge2
            have hpow_E : 2 ^ E * (A - 1) ^ (A * E) ≤ A ^ (A * E) := by
              have h := Nat.pow_le_pow_left htwo_pred E
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
              exact h
            have hav' : krCountTrue (fun u => !(taken.any fun bw =>
                bw.all fun pj => u[pj.1.val]? == some (some pj.2)))
                (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)) *
                A ^ (A * E) ≤
                (A - 1) ^ (A * E) *
                  (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)).length := by
              rw [← htaken_len]; exact hav
            have hmul := Nat.mul_le_mul_right (2 ^ E) hav'
            have hfin : (krCountTrue (fun u => !(taken.any fun bw =>
                bw.all fun pj => u[pj.1.val]? == some (some pj.2)))
                (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)) *
                2 ^ E) * A ^ (A * E) ≤
                (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)).length *
                  A ^ (A * E) := by
              calc (krCountTrue _ _ * 2 ^ E) * A ^ (A * E)
                  = (krCountTrue _ _ * A ^ (A * E)) * 2 ^ E := by ring
                _ ≤ ((A - 1) ^ (A * E) * (holeSubSpace _ _).length) * 2 ^ E := hmul
                _ = (2 ^ E * (A - 1) ^ (A * E)) * (holeSubSpace _ _).length := by ring
                _ ≤ A ^ (A * E) * (holeSubSpace _ _).length := Nat.mul_le_mul_right _ hpow_E
                _ = (holeSubSpace _ _).length * A ^ (A * E) := by ring
            exact Nat.le_of_mul_le_mul_right hfin hApow_pos
          · rw [ite_eq_right_iff.mpr fun h => absurd h hcap]
            let J := dedupLits (blocks.flatMap (termHoles n hn0))
            have hJnd : J.Nodup := nodup_dedupLits_sw _
            have hJfree : ∀ j ∈ J, choicesFixed choices j.val = none := fun j hj => by
              obtain ⟨b, hb, hbj⟩ := List.mem_flatMap.mp (mem_dedupLits.mp hj)
              obtain ⟨l, hl, hlj⟩ := (mem_termHoles_iff hn0).mp hbj
              exact hlj ▸ (hF b ((greedyHoleBlocks_props hn0 F).1 b hb)).2.2.2.2 l hl |>.2
            have hJlen : J.length ≤ k' * krRDepth n k' s₀ d := by
              have hblen : blocks.length ≤ krRDepth n k' s₀ d := Nat.le_of_not_ge hcap
              have hflat_gen : ∀ bs : List (ResKTerm (2 * n * n)),
                  (∀ b ∈ bs, (termHoles n hn0 b).length ≤ k') →
                  (bs.flatMap (termHoles n hn0)).length ≤ bs.length * k' := by
                intro bs hfb
                induction bs with
                | nil => simp
                | cons b bs' ih =>
                    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
                      Nat.one_mul, Nat.add_comm]
                    exact Nat.add_le_add (ih fun x hx => hfb x (List.mem_cons_of_mem _ hx))
                      (hfb b List.mem_cons_self)
              have hflat := hflat_gen blocks fun b hb =>
                Nat.le_trans (termHoles_length_le hn0 b)
                  ((hF b ((greedyHoleBlocks_props hn0 F).1 b hb)).2.2.1)
              exact Nat.le_trans (length_dedupLits_le_sw _)
                (Nat.le_trans hflat (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k' hblen))
            have hcont_indep : ∀ ch (j₀ : Fin n) u v,
                (∃ o, (j₀, o) ∈ ch) → (∀ i, i ≠ j₀.val → u[i]? = v[i]?) →
                (buildInjNode n hn0 G k' s₀ r (d + 1)
                  (injCleanApply n hn0 G ch F) ch).failPred u =
                (buildInjNode n hn0 G k' s₀ r (d + 1)
                  (injCleanApply n hn0 G ch F) ch).failPred v := by
              intro ch j₀ u v ⟨o₀, ho₀⟩ huv
              refine buildInjNode_failPred_indep n hn0 G k' s₀ j₀.val r (d + 1)
                (injCleanApply n hn0 G ch F) ch u v (fun t ht l hl he => ?_) huv
              have hnone := (mem_injCleanApply_props hn0 G ch F
                (fun t₀ ht₀ => (hF t₀ ht₀).2.2.1) t ht).2.2.2.2 l hl |>.2
              have hjeq : decodeWphpHole hn0 l.var = j₀ := Fin.ext he
              rw [hjeq] at hnone
              have hf := List.find?_eq_none.mp hnone (j₀, o₀) ho₀
              simp at hf
            have hcont_bound : ∀ ch,
                (∀ q ∈ ch, ∀ p, q.2 = some p → p ∈ holeNbrs G q.1) →
                krCountTrue (fun u => (buildInjNode n hn0 G k' s₀ r (d + 1)
                  (injCleanApply n hn0 G ch F) ch).failPred u)
                    (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed ch)) *
                    2 ^ krEDepth n k' s₀ (d + 1) ≤
                  (holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed ch)).length := by
              intro ch hch'
              refine buildInjNode_fail_count hn G k' s₀ hk' hk_lt r (d + 1)
                (injCleanApply n hn0 G ch F) ch (fun t ht => ?_) hch'
              have hp := mem_injCleanApply_props hn0 G ch F
                (fun t₀ ht₀ => (hF t₀ ht₀).2.2.1) t ht
              refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun l hl => ⟨(hp.2.2.2.2 l hl).1, ?_⟩⟩
              dsimp only [choicesFixed]
              have hfn := (hp.2.2.2.2 l hl).2
              have hfn' : ch.find? (fun q => decide (q.1.val = (decodeWphpHole hn0 l.var).val)) = none := by
                cases hf : ch.find? (fun q => decide (q.1.val = (decodeWphpHole hn0 l.var).val)) with
                | none => rfl
                | some q =>
                    have hq_mem := List.mem_of_find?_eq_some hf
                    have hqv := of_decide_eq_true
                      (List.find?_some (p := fun q : Fin n × Option (Fin (2 * n)) =>
                        decide (q.1.val = (decodeWphpHole hn0 l.var).val)) hf)
                    have hq1 : q.1 = decodeWphpHole hn0 l.var := Fin.ext hqv
                    have hab := List.find?_eq_none.mp hfn q hq_mem
                    simp [hq1] at hab
              rw [hfn']; rfl
            have hbh := buildHoleBranch_fail_count hn G
              (fun ch => buildInjNode n hn0 G k' s₀ r (d + 1)
                (injCleanApply n hn0 G ch F) ch)
              (krEDepth n k' s₀ (d + 1)) hcont_indep hcont_bound J choices hJnd hJfree hch_ok
            have hE_eq : krEDepth n k' s₀ (d + 1) =
                krEDepth n k' s₀ d + k' * (ceilLog2 n + 11) * krRDepth n k' s₀ d := by
              dsimp only [krEDepth, krRDepth, krB]
              rw [Nat.pow_succ]; ring
            have hJmul : (ceilLog2 n + 11) * J.length ≤ k' * (ceilLog2 n + 11) * krRDepth n k' s₀ d := by
              calc (ceilLog2 n + 11) * J.length
                  ≤ (ceilLog2 n + 11) * (k' * krRDepth n k' s₀ d) := Nat.mul_le_mul_left _ hJlen
                _ = k' * (ceilLog2 n + 11) * krRDepth n k' s₀ d := by ring
            have h2pos : 0 < 2 ^ ((ceilLog2 n + 11) * J.length) := Nat.pow_pos Nat.zero_lt_two
            have hsplit_pow : 2 ^ ((ceilLog2 n + 11) * J.length) *
                2 ^ (krEDepth n k' s₀ d +
                  (k' * (ceilLog2 n + 11) * krRDepth n k' s₀ d - (ceilLog2 n + 11) * J.length)) =
                2 ^ krEDepth n k' s₀ (d + 1) := by
              rw [← Nat.pow_add, hE_eq]
              congr 1; omega
            rw [← hsplit_pow, ← Nat.mul_assoc] at hbh
            have hE_le : krEDepth n k' s₀ d ≤
                krEDepth n k' s₀ d +
                  (k' * (ceilLog2 n + 11) * krRDepth n k' s₀ d - (ceilLog2 n + 11) * J.length) :=
              Nat.le_add_right _ _
            have hpow_le : 2 ^ krEDepth n k' s₀ d ≤
                2 ^ (krEDepth n k' s₀ d +
                  (k' * (ceilLog2 n + 11) * krRDepth n k' s₀ d - (ceilLog2 n + 11) * J.length)) :=
              Nat.pow_le_pow_right Nat.zero_lt_two hE_le
            let P_fn := fun u => (buildHoleBranch G
              (fun ch => buildInjNode n hn0 G k' s₀ r (d + 1)
                (injCleanApply n hn0 G ch F) ch)
              J choices).failPred u
            let dom := holeSubSpace ((List.finRange n).map (holeOpts n G)) (choicesFixed choices)
            have hcanc : krCountTrue P_fn dom * 2 ^ krEDepth n k' s₀ d ≤
                krCountTrue P_fn dom * 2 ^ (krEDepth n k' s₀ d +
                  (k' * (ceilLog2 n + 11) * krRDepth n k' s₀ d -
                    (ceilLog2 n + 11) * J.length)) :=
              Nat.mul_le_mul_left _ hpow_le
            have hmul_c : 2 ^ ((ceilLog2 n + 11) * J.length) *
                (krCountTrue P_fn dom * 2 ^ krEDepth n k' s₀ d) ≤
                2 ^ ((ceilLog2 n + 11) * J.length) * dom.length := by
              calc 2 ^ ((ceilLog2 n + 11) * J.length) * (krCountTrue P_fn dom * 2 ^ krEDepth n k' s₀ d)
                  ≤ 2 ^ ((ceilLog2 n + 11) * J.length) *
                      (krCountTrue P_fn dom * 2 ^ (krEDepth n k' s₀ d +
                        (k' * (ceilLog2 n + 11) * krRDepth n k' s₀ d -
                          (ceilLog2 n + 11) * J.length))) :=
                    Nat.mul_le_mul_left _ hcanc
                _ = (krCountTrue P_fn dom * 2 ^ ((ceilLog2 n + 11) * J.length)) *
                      2 ^ (krEDepth n k' s₀ d +
                        (k' * (ceilLog2 n + 11) * krRDepth n k' s₀ d -
                          (ceilLog2 n + 11) * J.length)) := by ring
                _ ≤ 2 ^ ((ceilLog2 n + 11) * J.length) * dom.length := hbh
            exact Nat.le_of_mul_le_mul_left hmul_c h2pos

/-! ## Section 2: Injective Decision Tree Height to Restricted DAG Resolution Width -/

private def hasNegHolePair (n : Nat) (hn0 : 0 < n) (C : Clause (2 * n * n)) : Bool :=
  C.any fun l₁ =>
    (!l₁.sign) && C.any fun l₂ =>
      (!l₂.sign) && decide (decodeWphpHole hn0 l₁.var = decodeWphpHole hn0 l₂.var) &&
        decide (l₁.var ≠ l₂.var)

private theorem falsifyingAssign_holeInjective_of {n : Nat} (hn0 : 0 < n)
    {C : Clause (2 * n * n)} (hneg : hasNegHolePair n hn0 C = false) :
    HoleInjective n (falsifyingAssign C) := by
  intro p₁ p₂ j hlt
  cases hb1 : falsifyingAssign C (wphpVar (2 * n) n p₁ j) with
  | false => simp [hb1]
  | true =>
      cases hb2 : falsifyingAssign C (wphpVar (2 * n) n p₂ j) with
      | false => simp [hb2]
      | true =>
          exfalso
          have hm1 : (⟨wphpVar (2 * n) n p₁ j, false⟩ : Lit (2 * n * n)) ∈ C :=
            kr_memBool_iff.mp hb1
          have hm2 : (⟨wphpVar (2 * n) n p₂ j, false⟩ : Lit (2 * n * n)) ∈ C :=
            kr_memBool_iff.mp hb2
          have hne : wphpVar (2 * n) n p₁ j ≠ wphpVar (2 * n) n p₂ j := fun heq =>
            Nat.ne_of_lt hlt (congrArg Fin.val (wphpVar_inj heq).1)
          have htrue : hasNegHolePair n hn0 C = true := by
            dsimp only [hasNegHolePair]
            refine List.any_eq_true.mpr ⟨⟨wphpVar (2 * n) n p₁ j, false⟩, hm1, ?_⟩
            simp only [Bool.not_false, Bool.true_and, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨⟨wphpVar (2 * n) n p₂ j, false⟩, hm2, ⟨⟨rfl, by simp [hn0]⟩, hne⟩⟩
          rw [htrue] at hneg; cases hneg

private theorem pruneDT_eval_patch {N : Nat} :
    ∀ (T : ResKDT N) (path : PartialRes N) (a : Assignment N),
      (pruneDT T path).eval a = T.eval (patchAssign path a)
  | .leaf _, _, _ => rfl
  | .branch v lo hi, path, a => by
      dsimp only [pruneDT]
      cases hp : path v with
      | some b =>
          cases b
          · simp only [ResKDT.eval, patchAssign, hp, Option.getD_some, Bool.false_eq_true,
              ↓reduceIte]
            exact pruneDT_eval_patch lo path a
          · simp only [ResKDT.eval, patchAssign, hp, Option.getD_some, ↓reduceIte]
            exact pruneDT_eval_patch hi path a
      | none =>
          dsimp only [ResKDT.eval]
          have hpa : patchAssign path a v = a v := by dsimp only [patchAssign]; rw [hp]; rfl
          rw [hpa]
          cases ha : a v with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hset : patchAssign (setRes path v false) a = patchAssign path a := by
                funext w
                dsimp only [patchAssign, setRes]
                by_cases hw : w = v
                · subst hw; simp [hp, ha]
                · rw [ite_eq_right_iff.mpr fun h => absurd h hw]
              rw [pruneDT_eval_patch lo (setRes path v false) a, hset]
          | true =>
              simp only [↓reduceIte]
              have hset : patchAssign (setRes path v true) a = patchAssign path a := by
                funext w
                dsimp only [patchAssign, setRes]
                by_cases hw : w = v
                · subst hw; simp [hp, ha]
                · rw [ite_eq_right_iff.mpr fun h => absurd h hw]
              rw [pruneDT_eval_patch hi (setRes path v true) a, hset]

private def dtVarsOpen {N : Nat} (ρ : PartialRes N) : ResKDT N → Prop
  | .leaf _ => True
  | .branch v lo hi => ρ v = none ∧ dtVarsOpen ρ lo ∧ dtVarsOpen ρ hi

private theorem pruneDT_varsOpen {N : Nat} (ρ₀ : PartialRes N) :
    ∀ (T : ResKDT N) (path : PartialRes N),
      (∀ v b, ρ₀ v = some b → path v = some b) →
      dtVarsOpen ρ₀ (pruneDT T path)
  | .leaf _, _, _ => trivial
  | .branch v lo hi, path, hsub => by
      dsimp only [pruneDT]
      cases hp : path v with
      | some b =>
          cases b <;> exact pruneDT_varsOpen ρ₀ _ path hsub
      | none =>
          refine ⟨?_, pruneDT_varsOpen ρ₀ lo (setRes path v false) ?_,
            pruneDT_varsOpen ρ₀ hi (setRes path v true) ?_⟩
          · cases hρ : ρ₀ v with
            | none => rfl
            | some b => have h := hsub v b hρ; rw [hp] at h; cases h
          · intro w b hρ
            have hw : w ≠ v := fun heq => by
              subst heq; have h := hsub w b hρ; rw [hp] at h; cases h
            dsimp only [setRes]; rw [ite_eq_right_iff.mpr fun h => absurd h hw]; exact hsub w b hρ
          · intro w b hρ
            have hw : w ≠ v := fun heq => by
              subst heq; have h := hsub w b hρ; rw [hp] at h; cases h
            dsimp only [setRes]; rw [ite_eq_right_iff.mpr fun h => absurd h hw]; exact hsub w b hρ

private theorem applyResCNF_wphp_props {n : Nat} (hn : 2 ^ 20 ≤ n)
    (G : SparseWPHPGraph n) {u : List (Option (Fin (2 * n)))} (hulen : u.length = n) :
    ∀ c' ∈ applyResCNF (holeRes n (by omega) G u) (wphpSurplusCNF (2 * n) n),
      c'.length ≤ 2 * krD n ∧ isNonTautClause c' = true ∧
      ∀ l ∈ c', holeRes n (by omega) G u l.var = none := by
  have hn0 : 0 < n := by omega
  let ρ := holeRes n hn0 G u
  have hDpos : 2 ≤ 2 * krD n := by
    have hR20 : 20 ≤ ceilLog2 n := by
      have h := ceilLog2_mono (2 ^ 20) n hn; rwa [ceilLog2_two_pow] at h
    dsimp only [krD]; omega
  intro c' hc'
  obtain ⟨c₀, hc₀, hrc⟩ := List.mem_filterMap.mp hc'
  dsimp only [applyResClause] at hrc
  by_cases hsat : c₀.any (litSatBy ρ) = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hsat h] at hrc; cases hrc
  · have hsf : c₀.any (litSatBy ρ) = false := Bool.eq_false_iff.mpr hsat
    rw [hsf] at hrc; simp only [Bool.false_eq_true, ↓reduceIte] at hrc
    injection hrc with hceq
    have hopen : ∀ l ∈ c', ρ l.var = none := by
      intro l hl
      rw [← hceq] at hl
      obtain ⟨hl₀, hnk⟩ := List.mem_filter.mp hl
      have hns : litSatBy ρ l = false := Bool.eq_false_iff.mpr fun ht =>
        hsat (List.any_eq_true.mpr ⟨l, hl₀, ht⟩)
      have hnk' : litKilledBy ρ l = false := by simpa using hnk
      cases hρ : ρ l.var with
      | none => rfl
      | some b =>
          rcases l with ⟨lv, ls⟩
          dsimp only [litSatBy, litKilledBy] at hns hnk'
          rw [hρ] at hns hnk'
          cases b <;> cases ls <;> simp at hns hnk'
    have hnt_of : (∀ l ∈ c', l.sign = true) ∨ (∀ l ∈ c', l.sign = false) →
        isNonTautClause c' = true := by
      intro hs
      dsimp only [isNonTautClause]
      rw [List.all_eq_true]
      intro l hl
      rcases hs with hpos | hneg
      · cases hm : memBool (negLit l) c' with
        | false => rfl
        | true =>
            have h1 := hpos l hl
            have h2 := hpos (negLit l) (kr_memBool_iff.mp hm)
            rcases l with ⟨lv, ls⟩; simp [negLit] at h1 h2; rw [h1] at h2; cases h2
      · cases hm : memBool (negLit l) c' with
        | false => rfl
        | true =>
            have h1 := hneg l hl
            have h2 := hneg (negLit l) (kr_memBool_iff.mp hm)
            rcases l with ⟨lv, ls⟩; simp [negLit] at h1 h2; rw [h1] at h2; cases h2
    dsimp only [wphpSurplusCNF, weakPhpCNF] at hc₀
    rcases List.mem_append.mp hc₀ with htot | hinj
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp htot
      have hall_pos : ∀ l ∈ c', l.sign = true := fun l hl => by
        rw [← hceq] at hl
        have hl₀ := (List.mem_filter.mp hl).1
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl₀
        rfl
      refine ⟨?_, hnt_of (Or.inl hall_pos), hopen⟩
      have hc'nd : c'.Nodup := by
        rw [← hceq]
        refine List.Nodup.filter _ (List.Nodup.map (fun j₁ j₂ he => ?_) (List.nodup_finRange n))
        injection he with hv
        exact (wphpVar_inj hv).2
      have hsub : c' ⊆ ((List.finRange n).filter (fun j => G.adj p j)).map
          (fun j => (⟨wphpVar (2 * n) n p j, true⟩ : Lit (2 * n * n))) := by
        intro l hl
        have hl_adj : G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true :=
          ((holeRes_none_iff_open hn0 G hulen).mp (hopen l hl)).1
        rw [← hceq] at hl
        obtain ⟨q, _, hql⟩ := List.mem_map.mp (List.mem_filter.mp hl).1
        have hql' : (⟨wphpVar (2 * n) n p q, true⟩ : Lit (2 * n * n)) = l := hql
        rw [← hql'] at hl_adj ⊢
        simp only [decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar] at hl_adj
        exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange q, hl_adj⟩, rfl⟩
      have hlen := hc'nd.length_le_of_subset hsub
      rw [List.length_map] at hlen
      exact Nat.le_trans hlen (G.pigeonDeg_le p)
    · obtain ⟨p₁, _, hp₁⟩ := List.mem_flatMap.mp hinj
      obtain ⟨p₂, hp₂, hp₂f⟩ := List.mem_flatMap.mp hp₁
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp₂f
      have hall_neg : ∀ l ∈ c', l.sign = false := fun l hl => by
        rw [← hceq] at hl
        have hl₀ := (List.mem_filter.mp hl).1
        rcases List.mem_cons.mp hl₀ with rfl | h2
        · rfl
        · obtain rfl := List.mem_singleton.mp h2; rfl
      have hlen : c'.length ≤ 2 := by
        rw [← hceq]
        exact Nat.le_trans (List.length_filter_le _ _) (by
          dsimp only [wphpInjectivityClause, weakPhpInjectivityClause]; exact Nat.le_refl 2)
      exact ⟨Nat.le_trans hlen hDpos, hnt_of (Or.inr hall_neg), hopen⟩

private theorem injClause_mem_applyResCNF {n : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) {l₁ l₂ : Lit (2 * n * n)}
    (hs1 : l₁.sign = false) (hs2 : l₂.sign = false)
    (hh : decodeWphpHole hn0 l₁.var = decodeWphpHole hn0 l₂.var)
    (hne : l₁.var ≠ l₂.var)
    (ho1 : holeRes n hn0 G u l₁.var = none)
    (ho2 : holeRes n hn0 G u l₂.var = none) :
    ∃ ax ∈ applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n),
      ax.length = 2 ∧ l₁ ∈ ax ∧ l₂ ∈ ax ∧ ∀ x ∈ ax, x = l₁ ∨ x = l₂ := by
  let ρ := holeRes n hn0 G u
  let p₁ := decodeWphpPigeon hn0 l₁.var
  let p₂ := decodeWphpPigeon hn0 l₂.var
  let j := decodeWphpHole hn0 l₁.var
  have hl1_eq : l₁ = ⟨wphpVar (2 * n) n p₁ j, false⟩ := by
    rcases l₁ with ⟨v₁, s₁⟩; dsimp only at hs1; subst hs1
    exact congrArg (fun v => Lit.mk v false) (wphpVar_decode hn0 v₁).symm
  have hl2_eq : l₂ = ⟨wphpVar (2 * n) n p₂ j, false⟩ := by
    rcases l₂ with ⟨v₂, s₂⟩; dsimp only at hs2; subst hs2
    have hv2 := (wphpVar_decode hn0 v₂).symm
    dsimp only [p₂, j] at hv2 ⊢
    rw [← hh] at hv2
    exact congrArg (fun v => Lit.mk v false) hv2
  have hpne : p₁ ≠ p₂ := fun hp => hne (by
    have h := wphpVar_decode hn0 l₁.var
    have h' := wphpVar_decode hn0 l₂.var
    change wphpVar (2 * n) n p₁ j = l₁.var at h
    change wphpVar (2 * n) n p₂ (decodeWphpHole hn0 l₂.var) = l₂.var at h'
    rw [← hh, ← hp] at h'
    exact h.symm.trans h')
  have happly_pair : ∀ (a b : Lit (2 * n * n)), ρ a.var = none → ρ b.var = none →
      applyResClause ρ [a, b] = some [a, b] := by
    intro a b ha hb
    have hns : ([a, b] : Clause (2 * n * n)).any (litSatBy ρ) = false := by
      simp [litSatBy, ha, hb]
    have hnk : ([a, b] : Clause (2 * n * n)).filter (fun x => !(litKilledBy ρ x)) = [a, b] := by
      simp [litKilledBy, ha, hb]
    simp only [applyResClause, hns, Bool.false_eq_true, ↓reduceIte, hnk]
  rcases Nat.lt_or_gt_of_ne (fun h => hpne (Fin.ext h)) with hlt | hlt
  · refine ⟨[l₁, l₂], List.mem_filterMap.mpr ⟨wphpInjectivityClause (2 * n) n p₁ p₂ j,
        wphpInjectivityClause_mem hlt j, ?_⟩, rfl, List.mem_cons_self,
        List.mem_cons_of_mem _ List.mem_cons_self, fun x hx => ?_⟩
    · have hweq : (wphpInjectivityClause (2 * n) n p₁ p₂ j) = [l₁, l₂] := by
        dsimp only [wphpInjectivityClause, weakPhpInjectivityClause]
        rw [hl1_eq, hl2_eq]; rfl
      rw [hweq]
      exact happly_pair l₁ l₂ ho1 ho2
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_singleton.mp hx')
  · refine ⟨[l₂, l₁], List.mem_filterMap.mpr ⟨wphpInjectivityClause (2 * n) n p₂ p₁ j,
        wphpInjectivityClause_mem hlt j, ?_⟩, rfl, List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_self, fun x hx => ?_⟩
    · have hweq : (wphpInjectivityClause (2 * n) n p₂ p₁ j) = [l₂, l₁] := by
        dsimp only [wphpInjectivityClause, weakPhpInjectivityClause]
        rw [hl1_eq, hl2_eq]; rfl
      rw [hweq]
      exact happly_pair l₂ l₁ ho2 ho1
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr rfl
      · exact Or.inl (List.mem_singleton.mp hx')

private structure SwWidthDAGTrace {N : Nat} (cnf : CNF N) (w : Nat) where
  steps : List (DAGResStep N)
  valid : dagStepsValid cnf [] steps = true
  width_le : dagStepsWidth steps ≤ w

private theorem sw_dagStepsValid_append {N : Nat} (cnf : CNF N) :
    ∀ (prev : List (Clause N)) (s₁ s₂ : List (DAGResStep N)),
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂)
  | _, [], _ => by simp [dagStepsValid]
  | prev, s :: ss, s₂ => by
      simp only [List.cons_append, List.map_cons, dagStepsValid, Bool.and_assoc]
      rw [sw_dagStepsValid_append cnf (prev ++ [s.clause]) ss s₂, List.append_assoc]
      rfl

private def SwWidthDerives {N : Nat} (cnf : CNF N) (w : Nat)
    (tr : SwWidthDAGTrace cnf w) (C : Clause N) : Prop :=
  ∃ (tr' : SwWidthDAGTrace cnf w) (idx : Nat),
    (∃ ext, tr'.steps = tr.steps ++ ext) ∧
    GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C

private def SwWidthDerivesAll {N : Nat} (cnf : CNF N) (w : Nat)
    (tr : SwWidthDAGTrace cnf w) (cs : List (Clause N)) : Prop :=
  ∃ (tr' : SwWidthDAGTrace cnf w),
    (∃ ext, tr'.steps = tr.steps ++ ext) ∧
    ∀ C ∈ cs, ∃ idx : Nat, GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C

private theorem sw_trace_mono {N : Nat} {cnf : CNF N} {w : Nat}
    {tr tr' : SwWidthDAGTrace cnf w} (hext : ∃ ext, tr'.steps = tr.steps ++ ext)
    {idx : Nat} {C : Clause N}
    (hget : GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C) :
    GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C := by
  obtain ⟨ext, heq⟩ := hext
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
  rw [heq, List.map_append, List.getElem?_append_left hlt]
  exact hget

private theorem sw_ext_trans {α : Type} {a b c : List α}
    (h1 : ∃ e1, b = a ++ e1) (h2 : ∃ e2, c = b ++ e2) : ∃ e, c = a ++ e := by
  obtain ⟨e1, rfl⟩ := h1
  obtain ⟨e2, rfl⟩ := h2
  exact ⟨e1 ++ e2, List.append_assoc a e1 e2⟩

private theorem sw_widthDerives_push {N : Nat} {cnf : CNF N} {w : Nat}
    (tr : SwWidthDAGTrace cnf w) (s : DAGResStep N)
    (hv : s.isValid cnf (tr.steps.map DAGResStep.clause) = true)
    (hw : clauseWidth s.clause ≤ w) :
    SwWidthDerives cnf w tr s.clause := by
  let tr' : SwWidthDAGTrace cnf w :=
    { steps := tr.steps ++ [s]
      valid := by
        rw [sw_dagStepsValid_append, List.nil_append, Bool.and_eq_true]
        exact ⟨tr.valid, by dsimp only [dagStepsValid]; rw [hv]; rfl⟩
      width_le := by
        refine dagStepsWidth_le_of_all fun st hst => ?_
        rcases List.mem_append.mp hst with h1 | h2
        · exact Nat.le_trans (clauseWidth_le_dagStepsWidth h1) tr.width_le
        · obtain rfl := List.mem_singleton.mp h2; exact hw }
  refine ⟨tr', tr.steps.length, ⟨[s], rfl⟩, ?_⟩
  rw [List.map_append, List.map_singleton,
    List.getElem?_append_right (by rw [List.length_map]),
    List.length_map, Nat.sub_self, List.getElem?_cons_zero]

private theorem sw_widthDerives_weaken {N : Nat} {cnf : CNF N} {w : Nat}
    (tr : SwWidthDAGTrace cnf w) {idx : Nat} {C₀ C : Clause N}
    (hget : GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₀)
    (hsub : ∀ l ∈ C₀, l ∈ C) (hw : clauseWidth C ≤ w) :
    SwWidthDerives cnf w tr C := by
  refine sw_widthDerives_push tr (.weaken idx C) ?_ hw
  dsimp only [DAGResStep.isValid]
  rw [hget]
  exact List.all_eq_true.mpr fun l hl => decide_eq_true (hsub l hl)

private theorem sw_widthDerives_resolve_gen {N : Nat} {cnf : CNF N} {w : Nat}
    (tr : SwWidthDAGTrace cnf w) (v : Fin N) {iL iR : Nat} {cL cR C : Clause N}
    (hL : GetElem?.getElem? (tr.steps.map DAGResStep.clause) iL = some cL)
    (hR : GetElem?.getElem? (tr.steps.map DAGResStep.clause) iR = some cR)
    (hpos : ⟨v, true⟩ ∈ cL) (hneg : ⟨v, false⟩ ∈ cR)
    (hcL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ C)
    (hcR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ C)
    (hw : clauseWidth C ≤ w) :
    SwWidthDerives cnf w tr C := by
  refine sw_widthDerives_push tr (.resolve v iL iR C) ?_ hw
  dsimp only [DAGResStep.isValid]
  rw [hL, hR]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨hpos, hneg⟩, hcL⟩, hcR⟩

private theorem sw_isNonTautClause_iff {N : Nat} (C : Clause N) :
    isNonTautClause C = true ↔ ∀ l ∈ C, negLit l ∉ C := by
  dsimp only [isNonTautClause]
  rw [List.all_eq_true]
  exact ⟨(fun h l hl hneg => by have h1 := h l hl; rw [kr_memBool_iff.mpr hneg] at h1; cases h1),
    (fun h l hl => by rw [kr_memBool_false_iff.mpr (h l hl)]; rfl)⟩

private theorem sw_falsifyingAssign_eval_false {N : Nat} {C : Clause N}
    (hnt : isNonTautClause C = true) : C.eval (falsifyingAssign C) = false := by
  apply Bool.eq_false_iff.mpr; intro ht
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff C _).mp ht
  have hno := (sw_isNonTautClause_iff C).mp hnt l hl
  rcases l with ⟨u, (_ | _)⟩
  · dsimp only [Lit.eval, falsifyingAssign] at hle
    have hm : memBool ⟨u, false⟩ C = true := kr_memBool_iff.mpr hl
    rw [hm] at hle; cases hle
  · dsimp only [Lit.eval, falsifyingAssign] at hle
    exact hno (kr_memBool_iff.mp (by simpa [negLit] using hle))

private theorem sw_nonTaut_append {N : Nat} {D : Clause N} {v : Fin N} (b : Bool)
    (hnt : isNonTautClause D = true) (hnin : (⟨v, !b⟩ : Lit N) ∉ D) :
    isNonTautClause (D ++ [⟨v, b⟩]) = true := by
  refine (sw_isNonTautClause_iff _).mpr fun l hl hneg => ?_
  rcases List.mem_append.mp hl with h1 | h2 <;>
    rcases List.mem_append.mp hneg with hn1 | hn2
  · exact (sw_isNonTautClause_iff D).mp hnt l h1 hn1
  · have heq := List.mem_singleton.mp hn2
    have hl_eq : l = ⟨v, !b⟩ := by
      rcases l with ⟨u, s⟩
      cases b <;> cases s <;> simp [negLit] at heq <;> subst heq <;> rfl
    exact hnin (hl_eq ▸ h1)
  · obtain rfl := List.mem_singleton.mp h2; exact hnin hn1
  · obtain rfl := List.mem_singleton.mp h2
    have hn2' := List.mem_singleton.mp hn2
    cases b <;> simp [negLit] at hn2'

private theorem sw_clause_eval_false_of_append_false {N : Nat} {D : Clause N} {s : Lit N}
    {a : Assignment N} (ha : Clause.eval (D ++ [s]) a = false) :
    Clause.eval D a = false ∧ s.eval a = false := by
  refine ⟨Bool.eq_false_iff.mpr fun ht => ?_, Bool.eq_false_iff.mpr fun ht => ?_⟩
  · obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff D a).mp ht
    have ht' := (Clause.eval_eq_true_iff (D ++ [s]) a).mpr ⟨l, List.mem_append_left _ hl, hle⟩
    rw [ht'] at ha; cases ha
  · have ht' := (Clause.eval_eq_true_iff (D ++ [s]) a).mpr
      ⟨s, List.mem_append_right _ List.mem_cons_self, ht⟩
    rw [ht'] at ha; cases ha

private theorem sw_pruneDT_zeroBranch_props {N : Nat} (ρ₀ : PartialRes N) :
    ∀ (T : ResKDT N) (path : PartialRes N) (acc : Clause N),
      isNonTautClause acc = true →
      (∀ l ∈ acc, path l.var = some (!l.sign) ∧ ρ₀ l.var = none) →
      (∀ v b, ρ₀ v = some b → path v = some b) →
      ∀ C ∈ zeroBranchClausesAux (pruneDT T path) acc,
        (∀ l ∈ acc, l ∈ C) ∧
        C.length ≤ acc.length + (pruneDT T path).height ∧
        isNonTautClause C = true ∧
        (∀ l ∈ C, ρ₀ l.var = none) ∧
        (∀ a : Assignment N, Clause.eval C a = false → (pruneDT T path).eval a = false)
  | .leaf false, path, acc, hnt, hpath, _, C, hC => by
      dsimp only [pruneDT, zeroBranchClausesAux] at hC
      obtain rfl := List.mem_singleton.mp hC
      exact ⟨fun _ h => h, by simp [pruneDT, ResKDT.height], hnt,
        fun l hl => (hpath l hl).2, fun _ _ => rfl⟩
  | .leaf true, _, _, _, _, _, _, hC => by
      dsimp only [pruneDT, zeroBranchClausesAux] at hC
      cases hC
  | .branch v lo hi, path, acc, hnt, hpath, hsub, C, hC => by
      cases hp : path v with
      | some b =>
          cases b <;> simp only [pruneDT, hp] at hC ⊢
          · exact sw_pruneDT_zeroBranch_props ρ₀ lo path acc hnt hpath hsub C hC
          · exact sw_pruneDT_zeroBranch_props ρ₀ hi path acc hnt hpath hsub C hC
      | none =>
          simp only [pruneDT, hp, zeroBranchClausesAux] at hC ⊢
          have hρv : ρ₀ v = none := by
            cases hρ : ρ₀ v with
            | none => rfl
            | some b => have h := hsub v b hρ; rw [hp] at h; cases h
          have hnin : ∀ s : Bool, (⟨v, s⟩ : Lit N) ∉ acc := fun s hm => by
            have := (hpath ⟨v, s⟩ hm).1; rw [hp] at this; cases this
          have hfin_aux : ∀ (S : ResKDT N) (s : Bool)
              (_hnt_s : isNonTautClause (acc ++ [(⟨v, s⟩ : Lit N)]) = true)
              (ihS : (∀ l ∈ acc ++ [(⟨v, s⟩ : Lit N)], (setRes path v (!s)) l.var = some (!l.sign) ∧ ρ₀ l.var = none) →
                (∀ w b, ρ₀ w = some b → (setRes path v (!s)) w = some b) →
                (∀ l ∈ acc ++ [(⟨v, s⟩ : Lit N)], l ∈ C) ∧
                C.length ≤ (acc ++ [(⟨v, s⟩ : Lit N)]).length + (pruneDT S (setRes path v (!s))).height ∧
                isNonTautClause C = true ∧ (∀ l ∈ C, ρ₀ l.var = none) ∧
                ∀ a : Assignment N, Clause.eval C a = false → (pruneDT S (setRes path v (!s))).eval a = false),
              (∀ l ∈ acc, l ∈ C) ∧
              C.length ≤ acc.length + 1 + (pruneDT S (setRes path v (!s))).height ∧
              isNonTautClause C = true ∧ (∀ l ∈ C, ρ₀ l.var = none) ∧
              ∀ a : Assignment N, Clause.eval C a = false →
                a v = !s ∧ (pruneDT S (setRes path v (!s))).eval a = false := by
            intro S s _ ihS
            have hp_s : ∀ l ∈ acc ++ [⟨v, s⟩],
                (setRes path v (!s)) l.var = some (!l.sign) ∧ ρ₀ l.var = none := by
              intro l hl
              rcases List.mem_append.mp hl with hl1 | hl2
              · have hne : l.var ≠ v := fun heq => by
                  have h := (hpath l hl1).1; rw [heq, hp] at h; cases h
                dsimp only [setRes]; rw [ite_eq_right_iff.mpr fun h => absurd h hne]
                exact hpath l hl1
              · obtain rfl := List.mem_singleton.mp hl2
                exact ⟨by dsimp only [setRes]; simp, hρv⟩
            have hsub_s : ∀ w b, ρ₀ w = some b → (setRes path v (!s)) w = some b := fun w b hw => by
              have hwv : w ≠ v := fun heq => by subst heq; rw [hρv] at hw; cases hw
              dsimp only [setRes]; rw [ite_eq_right_iff.mpr fun h => absurd h hwv]; exact hsub w b hw
            obtain ⟨hs, hlen, hntC, hoC, hev⟩ := ihS hp_s hsub_s
            refine ⟨fun l hl => hs l (List.mem_append_left _ hl), ?_, hntC, hoC, fun a ha => ?_⟩
            · rw [List.length_append, List.length_singleton] at hlen; exact hlen
            · have hv_mem : (⟨v, s⟩ : Lit N) ∈ C :=
                hs ⟨v, s⟩ (List.mem_append_right _ List.mem_cons_self)
              have hav : a v = !s := by
                cases hb : a v <;> cases s <;> first
                  | rfl
                  | (have ht := (Clause.eval_eq_true_iff C a).mpr
                      ⟨_, hv_mem, by simp [Lit.eval, hb]⟩; rw [ht] at ha; cases ha)
              exact ⟨hav, hev a ha⟩
          rcases List.mem_append.mp hC with hlo | hhi
          · have hnt_lo := sw_nonTaut_append true hnt (hnin false)
            obtain ⟨hs, hlen, hntC, hoC, hev⟩ := hfin_aux lo true hnt_lo
              fun hp_lo hsub_lo =>
                sw_pruneDT_zeroBranch_props ρ₀ lo (setRes path v false) (acc ++ [⟨v, true⟩])
                  hnt_lo hp_lo hsub_lo C hlo
            refine ⟨hs, ?_, hntC, hoC, fun a ha => ?_⟩
            · dsimp only [ResKDT.height]; simp only [Bool.not_true] at hlen; omega
            · obtain ⟨hav, heva⟩ := hev a ha
              dsimp only [ResKDT.eval]; rw [show a v = false from hav]; exact heva
          · have hnt_hi := sw_nonTaut_append false hnt (hnin true)
            obtain ⟨hs, hlen, hntC, hoC, hev⟩ := hfin_aux hi false hnt_hi
              fun hp_hi hsub_hi =>
                sw_pruneDT_zeroBranch_props ρ₀ hi (setRes path v true) (acc ++ [⟨v, false⟩])
                  hnt_hi hp_hi hsub_hi C hhi
            refine ⟨hs, ?_, hntC, hoC, fun a ha => ?_⟩
            · dsimp only [ResKDT.height]; simp only [Bool.not_false] at hlen; omega
            · obtain ⟨hav, heva⟩ := hev a ha
              dsimp only [ResKDT.eval]; rw [show a v = true from hav]; exact heva

private theorem sw_widthDerives_of_negHolePair {n W : Nat} (hn0 : 0 < n) (G : SparseWPHPGraph n)
    (u : List (Option (Fin (2 * n)))) (hW2 : 2 ≤ W) (D : Clause (2 * n * n))
    (tr : SwWidthDAGTrace (applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n)) W)
    (hneg : hasNegHolePair n hn0 D = true) (hopen : ∀ l ∈ D, holeRes n hn0 G u l.var = none)
    (hwD : D.length ≤ W) :
    SwWidthDerives (applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n)) W tr D := by
  dsimp only [hasNegHolePair] at hneg
  obtain ⟨l₁, hl₁, hs₁⟩ := List.any_eq_true.mp hneg
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hs₁
  obtain ⟨hl1s, l₂, hl₂, ⟨⟨hl2s, hh⟩, hne⟩⟩ := hs₁
  have hs1 : l₁.sign = false := by cases hl : l₁.sign <;> simp [hl] at hl1s ⊢
  have hs2 : l₂.sign = false := by cases hl : l₂.sign <;> simp [hl] at hl2s ⊢
  obtain ⟨ax, hax_mem, hax_len, h1in, h2in, hax_sub⟩ :=
    injClause_mem_applyResCNF hn0 G u hs1 hs2 hh hne (hopen l₁ hl₁) (hopen l₂ hl₂)
  obtain ⟨tr₁, idx_ax, e₁, hg_ax⟩ := sw_widthDerives_push tr (.axiomClause ax)
    (decide_eq_true hax_mem) (Nat.le_trans (length_dedupLits_le_sw ax) (by omega))
  obtain ⟨tr₂, idx_D, e₂, hg_D⟩ := sw_widthDerives_weaken tr₁ hg_ax
    (fun x hx => by rcases hax_sub x hx with rfl | rfl <;> assumption)
    (Nat.le_trans (length_dedupLits_le_sw D) hwD)
  exact ⟨tr₂, idx_D, sw_ext_trans e₁ e₂, hg_D⟩

private theorem hasNegHolePair_append_pos {n : Nat} (hn0 : 0 < n)
    {D : Clause (2 * n * n)} (hno : hasNegHolePair n hn0 D = false) (v : Fin (2 * n * n)) :
    hasNegHolePair n hn0 (D ++ [⟨v, true⟩]) = false := by
  apply Bool.eq_false_iff.mpr; intro ht
  dsimp only [hasNegHolePair] at ht
  obtain ⟨l₁, hl₁, hs₁⟩ := List.any_eq_true.mp ht
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hs₁
  obtain ⟨hl1s, l₂, hl₂, ⟨⟨hl2s, hh⟩, hne⟩⟩ := hs₁
  have hlD : ∀ l ∈ D ++ [⟨v, true⟩], (!l.sign) = true → l ∈ D := fun l hl hls => by
    rcases List.mem_append.mp hl with h | h
    · exact h
    · obtain rfl := List.mem_singleton.mp h; simp at hls
  have htrue : hasNegHolePair n hn0 D = true := List.any_eq_true.mpr ⟨l₁, hlD l₁ hl₁ hl1s, by
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨hl1s, l₂, hlD l₂ hl₂ hl2s, ⟨⟨hl2s, hh⟩, hne⟩⟩⟩
  rw [htrue] at hno; cases hno

private theorem widthDerives_along_second_dt_inj {n W : Nat} (hn0 : 0 < n)
    (G : SparseWPHPGraph n) (u : List (Option (Fin (2 * n)))) (hW2 : 2 ≤ W)
    {T₂ : ResKDT (2 * n * n)} :
    ∀ (S₂ : ResKDT (2 * n * n)) (acc₂ D : Clause (2 * n * n))
      (tr : SwWidthDAGTrace (applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n)) W),
      (∀ C₂ ∈ T₂.zeroBranchClauses,
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₂) →
      (∀ C₂ ∈ zeroBranchClausesAux S₂ acc₂, C₂ ∈ T₂.zeroBranchClauses) →
      (∀ l ∈ acc₂, l ∈ D) →
      isNonTautClause D = true →
      (∀ l ∈ D, holeRes n hn0 G u l.var = none) →
      hasNegHolePair n hn0 D = false →
      dtVarsOpen (holeRes n hn0 G u) S₂ →
      D.length + S₂.height ≤ W →
      (∀ a : Assignment (2 * n * n), HoleInjective n a → Clause.eval D a = false → S₂.eval a = false) →
      SwWidthDerives (applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n)) W tr D
  | .leaf false, acc₂, D, tr, hT₂, hsubZ, haccD, _, _, _, _, hlen, _ => by
      have hmem : acc₂ ∈ T₂.zeroBranchClauses := hsubZ acc₂ List.mem_cons_self
      obtain ⟨idx, hidx⟩ := hT₂ acc₂ hmem
      exact sw_widthDerives_weaken tr hidx haccD
        (Nat.le_trans (length_dedupLits_le_sw D) (by dsimp only [ResKDT.height] at hlen; omega))
  | .leaf true, _, D, _, _, _, _, hnt, _, hnoNeg, _, _, hsem => by
      exfalso
      have hev := hsem (falsifyingAssign D) (falsifyingAssign_holeInjective_of hn0 hnoNeg)
        (sw_falsifyingAssign_eval_false hnt)
      cases hev
  | .branch v lo hi, acc₂, D, tr, hT₂, hsubZ, haccD, hnt, hopenD, hnoNeg, hS₂o, hlen, hsem => by
      dsimp only [ResKDT.height] at hlen
      dsimp only [zeroBranchClausesAux] at hsubZ
      obtain ⟨hopen_v, hlo_o, hhi_o⟩ := hS₂o
      by_cases hpos : (⟨v, true⟩ : Lit (2 * n * n)) ∈ D
      · refine widthDerives_along_second_dt_inj hn0 G u hW2 lo (acc₂ ++ [⟨v, true⟩]) D tr hT₂
          (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_left _ hC₂))
          (fun l hl => by
            rcases List.mem_append.mp hl with h1 | h2
            · exact haccD l h1
            · obtain rfl := List.mem_singleton.mp h2; exact hpos)
          hnt hopenD hnoNeg hlo_o (by omega) (fun a ha_inj ha => ?_)
        have hav : a v = false := by
          cases hb : a v with
          | false => rfl
          | true =>
              have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, true⟩, hpos, by simp [Lit.eval, hb]⟩
              rw [ht] at ha; cases ha
        have hs := hsem a ha_inj ha
        dsimp only [ResKDT.eval] at hs
        rwa [hav] at hs
      · by_cases hneg : (⟨v, false⟩ : Lit (2 * n * n)) ∈ D
        · refine widthDerives_along_second_dt_inj hn0 G u hW2 hi (acc₂ ++ [⟨v, false⟩]) D tr hT₂
            (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_right _ hC₂))
            (fun l hl => by
              rcases List.mem_append.mp hl with h1 | h2
              · exact haccD l h1
              · obtain rfl := List.mem_singleton.mp h2; exact hneg)
            hnt hopenD hnoNeg hhi_o (by omega) (fun a ha_inj ha => ?_)
          have hav : a v = true := by
            cases hb : a v with
            | true => rfl
            | false =>
                have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, false⟩, hneg, by simp [Lit.eval, hb]⟩
                rw [ht] at ha; cases ha
          have hs := hsem a ha_inj ha
          dsimp only [ResKDT.eval] at hs
          rwa [hav] at hs
        · have hopen_L : ∀ l ∈ D ++ [⟨v, true⟩], holeRes n hn0 G u l.var = none := fun l hl => by
            rcases List.mem_append.mp hl with h1 | h2
            · exact hopenD l h1
            · obtain rfl := List.mem_singleton.mp h2; exact hopen_v
          obtain ⟨tr₁, iL, e₁, hgL⟩ :=
            widthDerives_along_second_dt_inj hn0 G u hW2 lo (acc₂ ++ [⟨v, true⟩]) (D ++ [⟨v, true⟩])
              tr hT₂ (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_left _ hC₂))
              (fun l hl => by
                rcases List.mem_append.mp hl with h1 | h2
                · exact List.mem_append_left _ (haccD l h1)
                · exact List.mem_append_right _ h2)
              (sw_nonTaut_append true hnt hneg) hopen_L (hasNegHolePair_append_pos hn0 hnoNeg v)
              hlo_o (by rw [List.length_append, List.length_singleton]; omega)
              (fun a ha_inj ha => by
                obtain ⟨hD, hlit⟩ := sw_clause_eval_false_of_append_false ha
                have hav : a v = false := by
                  cases hb : a v with
                  | false => rfl
                  | true => simp [Lit.eval, hb] at hlit
                have hs := hsem a ha_inj hD
                dsimp only [ResKDT.eval] at hs
                rwa [hav] at hs)
          have hopen_R : ∀ l ∈ D ++ [⟨v, false⟩], holeRes n hn0 G u l.var = none := fun l hl => by
            rcases List.mem_append.mp hl with h1 | h2
            · exact hopenD l h1
            · obtain rfl := List.mem_singleton.mp h2; exact hopen_v
          have hderR : SwWidthDerives (applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n))
              W tr₁ (D ++ [⟨v, false⟩]) := by
            by_cases hnegP : hasNegHolePair n hn0 (D ++ [⟨v, false⟩]) = true
            · exact sw_widthDerives_of_negHolePair hn0 G u hW2 (D ++ [⟨v, false⟩]) tr₁ hnegP
                hopen_R (by rw [List.length_append, List.length_singleton]; omega)
            · exact widthDerives_along_second_dt_inj hn0 G u hW2 hi (acc₂ ++ [⟨v, false⟩])
                (D ++ [⟨v, false⟩]) tr₁
                (fun C₂ hC₂ => by obtain ⟨idx, hidx⟩ := hT₂ C₂ hC₂; exact ⟨idx, sw_trace_mono e₁ hidx⟩)
                (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_right _ hC₂))
                (fun l hl => by
                  rcases List.mem_append.mp hl with h1 | h2
                  · exact List.mem_append_left _ (haccD l h1)
                  · exact List.mem_append_right _ h2)
                (sw_nonTaut_append false hnt hpos) hopen_R (Bool.eq_false_iff.mpr hnegP)
                hhi_o (by rw [List.length_append, List.length_singleton]; omega)
                (fun a ha_inj ha => by
                  obtain ⟨hD, hlit⟩ := sw_clause_eval_false_of_append_false ha
                  have hav : a v = true := by
                    cases hb : a v with
                    | true => rfl
                    | false => simp [Lit.eval, hb] at hlit
                  have hs := hsem a ha_inj hD
                  dsimp only [ResKDT.eval] at hs
                  rwa [hav] at hs)
          obtain ⟨tr₂, iR, e₂, hgR⟩ := hderR
          have hgL' := sw_trace_mono e₂ hgL
          obtain ⟨tr₃, idx, e₃, hg₃⟩ := sw_widthDerives_resolve_gen tr₂ v hgL' hgR
            (List.mem_append_right _ List.mem_cons_self)
            (List.mem_append_right _ List.mem_cons_self)
            (fun lt hlt => by
              rcases List.mem_append.mp hlt with h1 | h2
              · exact Or.inr h1
              · exact Or.inl (List.mem_singleton.mp h2))
            (fun lt hlt => by
              rcases List.mem_append.mp hlt with h1 | h2
              · exact Or.inr h1
              · exact Or.inl (List.mem_singleton.mp h2))
            (Nat.le_trans (length_dedupLits_le_sw D) (by omega))
          exact ⟨tr₃, idx, sw_ext_trans e₁ (sw_ext_trans e₂ e₃), hg₃⟩

private theorem widthDerives_along_first_dt_inj {n W : Nat} (hn0 : 0 < n)
    (G : SparseWPHPGraph n) (u : List (Option (Fin (2 * n)))) (hW2 : 2 ≤ W)
    {T₁ T₂ : ResKDT (2 * n * n)} :
    ∀ (S₁ : ResKDT (2 * n * n)) (acc₁ D : Clause (2 * n * n))
      (tr : SwWidthDAGTrace (applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n)) W),
      (∀ C₁ ∈ T₁.zeroBranchClauses,
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₁) →
      (∀ C₂ ∈ T₂.zeroBranchClauses,
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₂) →
      (∀ C₁ ∈ zeroBranchClausesAux S₁ acc₁, C₁ ∈ T₁.zeroBranchClauses) →
      (∀ l ∈ acc₁, l ∈ D) →
      isNonTautClause D = true →
      (∀ l ∈ D, holeRes n hn0 G u l.var = none) →
      hasNegHolePair n hn0 D = false →
      dtVarsOpen (holeRes n hn0 G u) S₁ →
      dtVarsOpen (holeRes n hn0 G u) T₂ →
      D.length + S₁.height + T₂.height ≤ W →
      (∀ a : Assignment (2 * n * n), HoleInjective n a → Clause.eval D a = false →
        S₁.eval a = true → T₂.eval a = false) →
      SwWidthDerives (applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n)) W tr D
  | .leaf false, acc₁, D, tr, hT₁, _, hsubZ, haccD, _, _, _, _, _, hlen, _ => by
      have hmem : acc₁ ∈ T₁.zeroBranchClauses := hsubZ acc₁ List.mem_cons_self
      obtain ⟨idx, hidx⟩ := hT₁ acc₁ hmem
      exact sw_widthDerives_weaken tr hidx haccD
        (Nat.le_trans (length_dedupLits_le_sw D) (by dsimp only [ResKDT.height] at hlen; omega))
  | .leaf true, _, D, tr, _, hT₂, _, _, hnt, hopenD, hnoNeg, _, hT₂o, hlen, hsem => by
      dsimp only [ResKDT.height] at hlen
      exact widthDerives_along_second_dt_inj hn0 G u hW2 T₂ [] D tr hT₂ (fun _ h => h)
        (fun _ h => by cases h) hnt hopenD hnoNeg hT₂o (by omega)
        (fun a ha_inj ha => hsem a ha_inj ha rfl)
  | .branch v lo hi, acc₁, D, tr, hT₁, hT₂, hsubZ, haccD, hnt, hopenD, hnoNeg, hS₁o, hT₂o, hlen, hsem => by
      dsimp only [ResKDT.height] at hlen
      dsimp only [zeroBranchClausesAux] at hsubZ
      obtain ⟨hopen_v, hlo_o, hhi_o⟩ := hS₁o
      by_cases hpos : (⟨v, true⟩ : Lit (2 * n * n)) ∈ D
      · refine widthDerives_along_first_dt_inj hn0 G u hW2 lo (acc₁ ++ [⟨v, true⟩]) D tr hT₁ hT₂
          (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_left _ hC₁))
          (fun l hl => by
            rcases List.mem_append.mp hl with h1 | h2
            · exact haccD l h1
            · obtain rfl := List.mem_singleton.mp h2; exact hpos)
          hnt hopenD hnoNeg hlo_o hT₂o (by omega) (fun a ha_inj ha hlo => ?_)
        have hav : a v = false := by
          cases hb : a v with
          | false => rfl
          | true =>
              have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, true⟩, hpos, by simp [Lit.eval, hb]⟩
              rw [ht] at ha; cases ha
        refine hsem a ha_inj ha ?_
        dsimp only [ResKDT.eval]; rw [hav]; exact hlo
      · by_cases hneg : (⟨v, false⟩ : Lit (2 * n * n)) ∈ D
        · refine widthDerives_along_first_dt_inj hn0 G u hW2 hi (acc₁ ++ [⟨v, false⟩]) D tr hT₁ hT₂
            (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_right _ hC₁))
            (fun l hl => by
              rcases List.mem_append.mp hl with h1 | h2
              · exact haccD l h1
              · obtain rfl := List.mem_singleton.mp h2; exact hneg)
            hnt hopenD hnoNeg hhi_o hT₂o (by omega) (fun a ha_inj ha hhi => ?_)
          have hav : a v = true := by
            cases hb : a v with
            | true => rfl
            | false =>
                have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, false⟩, hneg, by simp [Lit.eval, hb]⟩
                rw [ht] at ha; cases ha
          refine hsem a ha_inj ha ?_
          dsimp only [ResKDT.eval]; rw [hav]; exact hhi
        · have hopen_L : ∀ l ∈ D ++ [⟨v, true⟩], holeRes n hn0 G u l.var = none := fun l hl => by
            rcases List.mem_append.mp hl with h1 | h2
            · exact hopenD l h1
            · obtain rfl := List.mem_singleton.mp h2; exact hopen_v
          obtain ⟨tr₁, iL, e₁, hgL⟩ :=
            widthDerives_along_first_dt_inj hn0 G u hW2 lo (acc₁ ++ [⟨v, true⟩]) (D ++ [⟨v, true⟩])
              tr hT₁ hT₂ (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_left _ hC₁))
              (fun l hl => by
                rcases List.mem_append.mp hl with h1 | h2
                · exact List.mem_append_left _ (haccD l h1)
                · exact List.mem_append_right _ h2)
              (sw_nonTaut_append true hnt hneg) hopen_L (hasNegHolePair_append_pos hn0 hnoNeg v)
              hlo_o hT₂o (by rw [List.length_append, List.length_singleton]; omega)
              (fun a ha_inj ha hlo => by
                obtain ⟨hD, hlit⟩ := sw_clause_eval_false_of_append_false ha
                have hav : a v = false := by
                  cases hb : a v with
                  | false => rfl
                  | true => simp [Lit.eval, hb] at hlit
                refine hsem a ha_inj hD ?_
                dsimp only [ResKDT.eval]; rw [hav]; exact hlo)
          have hopen_R : ∀ l ∈ D ++ [⟨v, false⟩], holeRes n hn0 G u l.var = none := fun l hl => by
            rcases List.mem_append.mp hl with h1 | h2
            · exact hopenD l h1
            · obtain rfl := List.mem_singleton.mp h2; exact hopen_v
          have hderR : SwWidthDerives (applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n))
              W tr₁ (D ++ [⟨v, false⟩]) := by
            by_cases hnegP : hasNegHolePair n hn0 (D ++ [⟨v, false⟩]) = true
            · exact sw_widthDerives_of_negHolePair hn0 G u hW2 (D ++ [⟨v, false⟩]) tr₁ hnegP
                hopen_R (by rw [List.length_append, List.length_singleton]; omega)
            · exact widthDerives_along_first_dt_inj hn0 G u hW2 hi (acc₁ ++ [⟨v, false⟩])
                (D ++ [⟨v, false⟩]) tr₁
                (fun C₁ hC₁ => by obtain ⟨idx, hidx⟩ := hT₁ C₁ hC₁; exact ⟨idx, sw_trace_mono e₁ hidx⟩)
                (fun C₂ hC₂ => by obtain ⟨idx, hidx⟩ := hT₂ C₂ hC₂; exact ⟨idx, sw_trace_mono e₁ hidx⟩)
                (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_right _ hC₁))
                (fun l hl => by
                  rcases List.mem_append.mp hl with h1 | h2
                  · exact List.mem_append_left _ (haccD l h1)
                  · exact List.mem_append_right _ h2)
                (sw_nonTaut_append false hnt hpos) hopen_R (Bool.eq_false_iff.mpr hnegP)
                hhi_o hT₂o (by rw [List.length_append, List.length_singleton]; omega)
                (fun a ha_inj ha hhi => by
                  obtain ⟨hD, hlit⟩ := sw_clause_eval_false_of_append_false ha
                  have hav : a v = true := by
                    cases hb : a v with
                    | true => rfl
                    | false => simp [Lit.eval, hb] at hlit
                  refine hsem a ha_inj hD ?_
                  dsimp only [ResKDT.eval]; rw [hav]; exact hhi)
          obtain ⟨tr₂, iR, e₂, hgR⟩ := hderR
          have hgL' := sw_trace_mono e₂ hgL
          obtain ⟨tr₃, idx, e₃, hg₃⟩ := sw_widthDerives_resolve_gen tr₂ v hgL' hgR
            (List.mem_append_right _ List.mem_cons_self)
            (List.mem_append_right _ List.mem_cons_self)
            (fun lt hlt => by
              rcases List.mem_append.mp hlt with h1 | h2
              · exact Or.inr h1
              · exact Or.inl (List.mem_singleton.mp h2))
            (fun lt hlt => by
              rcases List.mem_append.mp hlt with h1 | h2
              · exact Or.inr h1
              · exact Or.inl (List.mem_singleton.mp h2))
            (Nat.le_trans (length_dedupLits_le_sw D) (by omega))
          exact ⟨tr₃, idx, sw_ext_trans e₁ (sw_ext_trans e₂ e₃), hg₃⟩

private theorem sw_widthDerivesAll_from_list {N W : Nat} {cnf : CNF N}
    (cs : List (Clause N)) (tr : SwWidthDAGTrace cnf W)
    (hstep : ∀ C ∈ cs, ∀ tr0 : SwWidthDAGTrace cnf W,
      (∃ ext0, tr0.steps = tr.steps ++ ext0) → SwWidthDerives cnf W tr0 C) :
    SwWidthDerivesAll cnf W tr cs := by
  induction cs generalizing tr with
  | nil => exact ⟨tr, ⟨[], (List.append_nil _).symm⟩, fun _ h => by cases h⟩
  | cons C cs ih =>
      obtain ⟨tr₁, idx₁, e₁, hg₁⟩ := hstep C List.mem_cons_self tr ⟨[], (List.append_nil _).symm⟩
      obtain ⟨tr₂, e₂, hall⟩ := ih tr₁ fun C' hC' tr0 he0 =>
        hstep C' (List.mem_cons_of_mem C hC') tr0 (sw_ext_trans e₁ he0)
      refine ⟨tr₂, sw_ext_trans e₁ e₂, fun D hD => ?_⟩
      rcases List.mem_cons.mp hD with rfl | hrest
      · exact ⟨idx₁, sw_trace_mono e₂ hg₁⟩
      · exact hall D hrest

private def clauseToLinearDT {N : Nat} : Clause N → ResKDT N
  | [] => .leaf false
  | ⟨v, true⟩ :: ls => .branch v (clauseToLinearDT ls) (.leaf true)
  | ⟨v, false⟩ :: ls => .branch v (.leaf true) (clauseToLinearDT ls)

private theorem clauseToLinearDT_height_le {N : Nat} :
    ∀ c : Clause N, (clauseToLinearDT c).height ≤ c.length
  | [] => Nat.le_refl 0
  | ⟨_, true⟩ :: ls => by
      dsimp only [clauseToLinearDT, ResKDT.height, List.length_cons]
      have ih := clauseToLinearDT_height_le ls
      omega
  | ⟨_, false⟩ :: ls => by
      dsimp only [clauseToLinearDT, ResKDT.height, List.length_cons]
      have ih := clauseToLinearDT_height_le ls
      omega

private theorem clauseToLinearDT_eval {N : Nat} :
    ∀ (c : Clause N) (a : Assignment N), (clauseToLinearDT c).eval a = Clause.eval c a
  | [], _ => rfl
  | ⟨v, true⟩ :: ls, a => by
      dsimp only [clauseToLinearDT, ResKDT.eval, Clause.eval, List.any_cons, Lit.eval]
      cases hav : a v with
      | false => exact clauseToLinearDT_eval ls a
      | true => rfl
  | ⟨v, false⟩ :: ls, a => by
      dsimp only [clauseToLinearDT, ResKDT.eval, Clause.eval, List.any_cons, Lit.eval]
      cases hav : a v with
      | true => exact clauseToLinearDT_eval ls a
      | false => rfl

private theorem clauseToLinearDT_varsOpen {N : Nat} (ρ : PartialRes N) :
    ∀ c : Clause N, (∀ l ∈ c, ρ l.var = none) → dtVarsOpen ρ (clauseToLinearDT c)
  | [], _ => trivial
  | ⟨v, true⟩ :: ls, h =>
      ⟨h ⟨v, true⟩ List.mem_cons_self,
        clauseToLinearDT_varsOpen ρ ls fun l hl => h l (List.mem_cons_of_mem _ hl), trivial⟩
  | ⟨v, false⟩ :: ls, h =>
      ⟨h ⟨v, false⟩ List.mem_cons_self, trivial,
        clauseToLinearDT_varsOpen ρ ls fun l hl => h l (List.mem_cons_of_mem _ hl)⟩

private theorem clauseToLinearDT_zeroBranchAux {N : Nat} :
    ∀ (c acc : Clause N), zeroBranchClausesAux (clauseToLinearDT c) acc = [acc ++ c]
  | [], acc => by dsimp only [clauseToLinearDT, zeroBranchClausesAux]; rw [List.append_nil]
  | ⟨v, true⟩ :: ls, acc => by
      simp only [clauseToLinearDT, zeroBranchClausesAux, List.append_nil]
      have h := clauseToLinearDT_zeroBranchAux ls (acc ++ [⟨v, true⟩])
      simpa [List.append_assoc] using h
  | ⟨v, false⟩ :: ls, acc => by
      simp only [clauseToLinearDT, zeroBranchClausesAux, List.nil_append]
      have h := clauseToLinearDT_zeroBranchAux ls (acc ++ [⟨v, false⟩])
      simpa [List.append_assoc] using h

private theorem applyResDNF_clauseToDNF_eval_of_none {N : Nat} (ρ : PartialRes N) (c : Clause N)
    (hnone : applyResClause ρ c = none) (a : Assignment N) :
    (applyResDNF ρ (clauseToDNF c)).eval a = true := by
  dsimp only [applyResClause] at hnone
  by_cases hsat : c.any (litSatBy ρ) = true
  · obtain ⟨l, hl, hls⟩ := List.any_eq_true.mp hsat
    have hρ : ρ l.var = some l.sign := by
      dsimp only [litSatBy] at hls
      cases hv : ρ l.var with
      | none => rw [hv] at hls; cases hls
      | some b => rw [hv] at hls; simp only [beq_iff_eq] at hls; subst hls; rfl
    have hnk : litKilledBy ρ l = false := by
      dsimp only [litKilledBy]; rw [hρ]
      rcases l with ⟨lv, ls⟩; cases ls <;> rfl
    have hnil_mem : ([] : ResKTerm N) ∈ applyResDNF ρ (clauseToDNF c) := by
      refine List.mem_filterMap.mpr ⟨[l], List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
      dsimp only [applyResTerm]
      have h1 : ([l] : ResKTerm N).any (litKilledBy ρ) = false := by simp [hnk]
      have h2 : ([l] : ResKTerm N).filter (fun x => !(litSatBy ρ x)) = [] := by simp [hls]
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
    exact (ResKDNF.eval_eq_true_iff _ _).mpr ⟨[], hnil_mem, rfl⟩
  · have hf : c.any (litSatBy ρ) = false := Bool.eq_false_iff.mpr hsat
    simp [hf] at hnone

private theorem sw_resKStep_two_premise_sound {N k : Nat} {cnf : CNF N}
    {prev : List (ResKDNF N)} {s : ResKStep N}
    (hv : s.isValid k cnf prev = true) :
    (∃ c ∈ cnf, s = .axiomClause c) ∨
    (∃ (i₁ : Nat) (G₁ F : ResKDNF N), prev[i₁]? = some G₁ ∧ s.dnf = F ∧
      ∀ b : Assignment N, G₁.eval b = true → F.eval b = true) ∨
    (∃ (i₁ i₂ : Nat) (G₁ G₂ F : ResKDNF N),
      prev[i₁]? = some G₁ ∧ prev[i₂]? = some G₂ ∧ s.dnf = F ∧
      ∀ b : Assignment N, G₁.eval b = true → G₂.eval b = true → F.eval b = true) := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      exact Or.inl ⟨c, of_decide_eq_true hv.2, rfl⟩
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          obtain ⟨_, hsub⟩ := (Bool.and_eq_true _ _).mp hv
          refine Or.inr (Or.inl ⟨idx, G, F, hget, rfl, fun b hb => ?_⟩)
          obtain ⟨t, ht, hte⟩ := (ResKDNF.eval_eq_true_iff G b).mp hb
          obtain ⟨s₀, hs₀, hsub_st⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsub t ht)
          exact (ResKDNF.eval_eq_true_iff F b).mpr
            ⟨s₀, hs₀, ResKTerm.eval_of_sub (termSubBool_eq_true_iff.mp hsub_st) hte⟩
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, htF⟩, htlits⟩, hG₁⟩, hG₂⟩ := hv
              refine Or.inr (Or.inr ⟨i₁, i₂, G₁, G₂, F, h1, h2, rfl, fun b hb₁ hb₂ => ?_⟩)
              obtain ⟨s₁, hs₁, he₁⟩ := (ResKDNF.eval_eq_true_iff G₁ b).mp hb₁
              obtain ⟨s₂, hs₂, he₂⟩ := (ResKDNF.eval_eq_true_iff G₂ b).mp hb₂
              rcases hG₁ s₁ hs₁ with rfl | hs₁F
              · rcases hG₂ s₂ hs₂ with rfl | hs₂F
                · refine (ResKDNF.eval_eq_true_iff F b).mpr ⟨t, htF, ?_⟩
                  refine (ResKTerm.eval_eq_true_iff t b).mpr fun l hl => ?_
                  rcases htlits l hl with hl₁ | hl₂
                  · exact (ResKTerm.eval_eq_true_iff s₁ b).mp he₁ l hl₁
                  · exact (ResKTerm.eval_eq_true_iff s₂ b).mp he₂ l hl₂
                · exact (ResKDNF.eval_eq_true_iff F b).mpr ⟨s₂, hs₂F, he₂⟩
              · exact (ResKDNF.eval_eq_true_iff F b).mpr ⟨s₁, hs₁F, he₁⟩
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨_, _⟩, hG₁⟩, hG₂⟩ := hv
              refine Or.inr (Or.inr ⟨i₁, i₂, G₁, G₂, F, h1, h2, rfl, fun b hb₁ hb₂ => ?_⟩)
              obtain ⟨s₁, hs₁, he₁⟩ := (ResKDNF.eval_eq_true_iff G₁ b).mp hb₁
              rcases hG₁ s₁ hs₁ with rfl | hs₁F
              · obtain ⟨s₂, hs₂, he₂⟩ := (ResKDNF.eval_eq_true_iff G₂ b).mp hb₂
                rcases hG₂ s₂ hs₂ with ⟨l, hlt, rfl⟩ | hs₂F
                · have hl1 := (ResKTerm.eval_eq_true_iff s₁ b).mp he₁ l hlt
                  have hl2 := (ResKTerm.eval_eq_true_iff [negLit l] b).mp he₂ (negLit l)
                    List.mem_cons_self
                  rcases l with ⟨lv, (_ | _)⟩ <;> simp [Lit.eval, negLit] at hl1 hl2 <;>
                    rw [hl1] at hl2 <;> cases hl2
                · exact (ResKDNF.eval_eq_true_iff F b).mpr ⟨s₂, hs₂F, he₂⟩
              · exact (ResKDNF.eval_eq_true_iff F b).mpr ⟨s₁, hs₁F, he₁⟩

/-- **Injectivity-Clause-Assisted Decision-Tree Height to DAG-Resolution Width (`WPHP(2n, n)`):**
Given `π : ResKProof k (wphpSurplusCNF (2 * n) n)` (`n ≥ 2 ^ 20`), `u ∈ holeSpace n G`, and
decision trees of height `≤ h` computing every line of `π` under `holeRes n hn0 G u` on all
`HoleInjective` assignments, `applyResCNF (holeRes n hn0 G u) (wphpSurplusCNF (2 * n) n)` admits a
`DAGResProof` of width at most `3 * max (2 * krD n) h`. -/
theorem wphp_injDt_height_to_dagRes_width {k n : Nat} (hn : 2 ^ 20 ≤ n) (G : SparseWPHPGraph n)
    {u : List (Option (Fin (2 * n)))} (hu_len : u.length = n)
    (π : ResKProof k (wphpSurplusCNF (2 * n) n)) (h : Nat)
    (hDT : ∀ s ∈ π.steps, ∃ T : ResKDT (2 * n * n),
      T.height ≤ h ∧
      ∀ a : Assignment (2 * n * n), HoleInjective n a →
        T.eval (patchAssign (holeRes n (by omega) G u) a) =
          (applyResDNF (holeRes n (by omega) G u) s.dnf).eval a) :
    ∃ δ : DAGResProof (applyResCNF (holeRes n (by omega) G u) (wphpSurplusCNF (2 * n) n)),
      δ.width ≤ 3 * max (2 * krD n) h := by
  have hn0 : 0 < n := by omega
  let ρ := holeRes n hn0 G u
  let cnf' := applyResCNF ρ (wphpSurplusCNF (2 * n) n)
  let H := max (2 * krD n) h
  let W := 3 * H
  have hD2 : 2 ≤ 2 * krD n := by
    have hR20 : 20 ≤ ceilLog2 n := by
      have h := ceilLog2_mono (2 ^ 20) n hn; rwa [ceilLog2_two_pow] at h
    dsimp only [krD]; omega
  have hH_ge_D : 2 * krD n ≤ H := Nat.le_max_left _ _
  have hH_ge_h : h ≤ H := Nat.le_max_right _ _
  have hW2 : 2 ≤ W := by omega
  let StepInv (tr' : SwWidthDAGTrace cnf' W) (F : ResKDNF (2 * n * n)) : Prop :=
    ∃ P : ResKDT (2 * n * n), P.height ≤ H ∧ dtVarsOpen ρ P ∧
      (∀ a, HoleInjective n a → P.eval a = (applyResDNF ρ F).eval a) ∧
      (∀ C ∈ P.zeroBranchClauses, C.length ≤ H ∧ isNonTautClause C = true ∧
        (∀ l ∈ C, ρ l.var = none) ∧ (∀ a, Clause.eval C a = false → P.eval a = false) ∧
        ∃ idx : Nat, GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C)
  have hstep_sim : ∀ (ss : List (ResKStep (2 * n * n))), (∀ s ∈ ss, s ∈ π.steps) →
      ∀ (prev : List (ResKDNF (2 * n * n))) (tr : SwWidthDAGTrace cnf' W),
        (∀ F ∈ prev, StepInv tr F) →
        resKStepsValid k (wphpSurplusCNF (2 * n) n) prev ss = true →
        ∃ tr' : SwWidthDAGTrace cnf' W, (∃ ext, tr'.steps = tr.steps ++ ext) ∧
          ∀ F ∈ prev ++ ss.map ResKStep.dnf, StepInv tr' F := by
    intro ss
    induction ss with
    | nil =>
        intro _ prev tr hprev _
        exact ⟨tr, ⟨[], (List.append_nil _).symm⟩, by simpa using hprev⟩
    | cons s ss ih =>
        intro hmem prev tr hprev hv
        obtain ⟨hv1, hv2⟩ := (Bool.and_eq_true _ _).mp hv
        have hs_mem : s ∈ π.steps := hmem s List.mem_cons_self
        have hss_mem : ∀ x ∈ ss, x ∈ π.steps := fun x hx => hmem x (List.mem_cons_of_mem _ hx)
        have hpush_prev : ∀ (tr' : SwWidthDAGTrace cnf' W), (∃ ext, tr'.steps = tr.steps ++ ext) →
            ∀ (P : ResKDT (2 * n * n)), P.height ≤ H → dtVarsOpen ρ P →
              (∀ a, HoleInjective n a → P.eval a = (applyResDNF ρ s.dnf).eval a) →
              (∀ C ∈ P.zeroBranchClauses, C.length ≤ H ∧ isNonTautClause C = true ∧
                (∀ l ∈ C, ρ l.var = none) ∧ (∀ a, Clause.eval C a = false → P.eval a = false) ∧
                ∃ idx : Nat, GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C) →
              ∃ tr'' : SwWidthDAGTrace cnf' W, (∃ ext, tr''.steps = tr.steps ++ ext) ∧
                ∀ F' ∈ prev ++ s.dnf :: ss.map ResKStep.dnf, StepInv tr'' F' := by
          intro tr' he' P hPh hPo hPev hPz
          have hP_prev : ∀ F' ∈ prev ++ [s.dnf], StepInv tr' F' := by
            intro F' hF'
            rcases List.mem_append.mp hF' with h1 | h2
            · obtain ⟨Q, hQh, hQo, hQev, hQz⟩ := hprev F' h1
              exact ⟨Q, hQh, hQo, hQev, fun C hC => by
                obtain ⟨hl, hnt, ho, hev, idx, hidx⟩ := hQz C hC
                exact ⟨hl, hnt, ho, hev, idx, sw_trace_mono he' hidx⟩⟩
            · obtain rfl := List.mem_singleton.mp h2; exact ⟨P, hPh, hPo, hPev, hPz⟩
          obtain ⟨tr₂, e₂, hall_ss⟩ := ih hss_mem (prev ++ [s.dnf]) tr' hP_prev hv2
          exact ⟨tr₂, sw_ext_trans he' e₂, by simpa [List.append_assoc] using hall_ss⟩
        have hnonax : ∀ (P₁ P₂ : ResKDT (2 * n * n)),
            P₁.height ≤ H → dtVarsOpen ρ P₁ →
            (∀ C₁ ∈ P₁.zeroBranchClauses,
              ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₁) →
            P₂.height ≤ H → dtVarsOpen ρ P₂ →
            (∀ C₂ ∈ P₂.zeroBranchClauses,
              ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₂) →
            (∀ a, HoleInjective n a → P₁.eval a = true → P₂.eval a = true →
              (applyResDNF ρ s.dnf).eval a = true) →
            ∃ tr' : SwWidthDAGTrace cnf' W, (∃ ext, tr'.steps = tr.steps ++ ext) ∧
              ∀ F' ∈ prev ++ s.dnf :: ss.map ResKStep.dnf, StepInv tr' F' := by
          intro P₁ P₂ hP₁_h hP₁_o hP₁_idx hP₂_h hP₂_o hP₂_idx hsem_step
          obtain ⟨T₀, hT₀_h, hT₀_ev⟩ := hDT s hs_mem
          let P := pruneDT T₀ ρ
          have hP_h : P.height ≤ H := Nat.le_trans (pruneDT_height_le T₀ ρ) (by omega)
          have hP_o : dtVarsOpen ρ P := pruneDT_varsOpen ρ T₀ ρ fun _ _ h => h
          have hP_ev : ∀ a, HoleInjective n a → P.eval a = (applyResDNF ρ s.dnf).eval a :=
            fun a ha => (pruneDT_eval_patch T₀ ρ a).trans (hT₀_ev a ha)
          have hP_z : ∀ C ∈ P.zeroBranchClauses, C.length ≤ H ∧ isNonTautClause C = true ∧
              (∀ l ∈ C, ρ l.var = none) ∧ (∀ a, Clause.eval C a = false → P.eval a = false) := by
            intro C hC
            obtain ⟨_, hlen, hnt, hopen, hev⟩ := sw_pruneDT_zeroBranch_props ρ T₀ ρ []
              rfl (fun _ hm => by cases hm) (fun _ _ h => h) C hC
            exact ⟨Nat.le_trans hlen (by simpa using hP_h), hnt, hopen, hev⟩
          obtain ⟨tr₁, e₁, hallP⟩ := sw_widthDerivesAll_from_list P.zeroBranchClauses tr
            fun C hC tr0 he0 => by
              obtain ⟨hlenC, hntC, hoC, hevC⟩ := hP_z C hC
              by_cases hnegP : hasNegHolePair n hn0 C = true
              · exact sw_widthDerives_of_negHolePair hn0 G u hW2 C tr0 hnegP hoC (by omega)
              · refine widthDerives_along_first_dt_inj hn0 G u hW2 (T₁ := P₁) (T₂ := P₂) P₁ [] C tr0
                  (fun C₁ hC₁ => by obtain ⟨idx, hidx⟩ := hP₁_idx C₁ hC₁; exact ⟨idx, sw_trace_mono he0 hidx⟩)
                  (fun C₂ hC₂ => by obtain ⟨idx, hidx⟩ := hP₂_idx C₂ hC₂; exact ⟨idx, sw_trace_mono he0 hidx⟩)
                  (fun _ hm => hm) (fun _ hm => by cases hm) hntC hoC (Bool.eq_false_iff.mpr hnegP)
                  hP₁_o hP₂_o (by omega) (fun a ha_inj ha hP₁t => ?_)
                cases hP₂b : P₂.eval a with
                | false => rfl
                | true =>
                    exfalso
                    have hPt : P.eval a = true := (hP_ev a ha_inj).trans (hsem_step a ha_inj hP₁t hP₂b)
                    have hPf : P.eval a = false := hevC a ha
                    rw [hPt] at hPf; cases hPf
          exact hpush_prev tr₁ e₁ P hP_h hP_o hP_ev fun C hC => by
            obtain ⟨hl, hnt, ho, hev⟩ := hP_z C hC
            exact ⟨hl, hnt, ho, hev, hallP C hC⟩
        rcases sw_resKStep_two_premise_sound hv1 with ⟨c, hc, hs_ax⟩ |
          ⟨i₁, G₁, F, hg₁, hsF, hsem₁⟩ | ⟨i₁, i₂, G₁, G₂, F, hg₁, hg₂, hsF, hsem₂⟩
        · cases hrc : applyResClause ρ c with
          | none =>
              refine hpush_prev tr ⟨[], (List.append_nil _).symm⟩ (.leaf true)
                (Nat.zero_le _) trivial (fun a _ => ?_) (fun _ hC => by cases hC)
              rw [hs_ax]; exact (applyResDNF_clauseToDNF_eval_of_none ρ c hrc a).symm
          | some c' =>
              have hc'_mem : c' ∈ cnf' := List.mem_filterMap.mpr ⟨c, hc, hrc⟩
              obtain ⟨hc'_len, hc'_nt, hc'_open⟩ := applyResCNF_wphp_props hn G hu_len c' hc'_mem
              obtain ⟨tr₁, idx_ax, e₁, hg_ax⟩ :=
                sw_widthDerives_push tr (.axiomClause c') (decide_eq_true hc'_mem)
                  (Nat.le_trans (length_dedupLits_le_sw c') (by omega))
              refine hpush_prev tr₁ e₁ (clauseToLinearDT c')
                (Nat.le_trans (clauseToLinearDT_height_le c') (by omega))
                (clauseToLinearDT_varsOpen ρ c' hc'_open) (fun a _ => ?_) (fun C hC => ?_)
              · rw [hs_ax, clauseToLinearDT_eval, applyResDNF_eval]
                dsimp only [ResKStep.dnf]; rw [clauseToDNF_eval]
                exact applyResClause_eval ρ c a |> fun h => by rw [hrc] at h; exact h
              · have hzb : (clauseToLinearDT c').zeroBranchClauses = [c'] :=
                  clauseToLinearDT_zeroBranchAux c' []
                rw [hzb, List.mem_singleton] at hC; rw [hC]
                exact ⟨by omega, hc'_nt, hc'_open,
                  fun a ha => (clauseToLinearDT_eval c' a).trans (hC ▸ ha), idx_ax, hg_ax⟩
        · obtain ⟨P₁, hP₁_h, hP₁_o, hP₁_ev, hP₁_z⟩ := hprev G₁ (List.mem_of_getElem? hg₁)
          exact hnonax P₁ (.leaf true) hP₁_h hP₁_o
            (fun C₁ hC₁ => by obtain ⟨_, _, _, _, idx, hidx⟩ := hP₁_z C₁ hC₁; exact ⟨idx, hidx⟩)
            (Nat.zero_le _) trivial (fun _ h => by cases h)
            fun a ha_inj hP₁t _ => by
              have hGt : G₁.eval (patchAssign ρ a) = true := by
                rw [← applyResDNF_eval, ← hP₁_ev a ha_inj]; exact hP₁t
              rw [applyResDNF_eval, hsF]; exact hsem₁ _ hGt
        · obtain ⟨P₁, hP₁_h, hP₁_o, hP₁_ev, hP₁_z⟩ := hprev G₁ (List.mem_of_getElem? hg₁)
          obtain ⟨P₂, hP₂_h, hP₂_o, hP₂_ev, hP₂_z⟩ := hprev G₂ (List.mem_of_getElem? hg₂)
          exact hnonax P₁ P₂ hP₁_h hP₁_o
            (fun C₁ hC₁ => by obtain ⟨_, _, _, _, idx, hidx⟩ := hP₁_z C₁ hC₁; exact ⟨idx, hidx⟩)
            hP₂_h hP₂_o
            (fun C₂ hC₂ => by obtain ⟨_, _, _, _, idx, hidx⟩ := hP₂_z C₂ hC₂; exact ⟨idx, hidx⟩)
            fun a ha_inj hP₁t hP₂t => by
              have hG₁t : G₁.eval (patchAssign ρ a) = true := by
                rw [← applyResDNF_eval, ← hP₁_ev a ha_inj]; exact hP₁t
              have hG₂t : G₂.eval (patchAssign ρ a) = true := by
                rw [← applyResDNF_eval, ← hP₂_ev a ha_inj]; exact hP₂t
              rw [applyResDNF_eval, hsF]; exact hsem₂ _ hG₁t hG₂t
  let tr0 : SwWidthDAGTrace cnf' W := ⟨[], rfl, Nat.zero_le W⟩
  obtain ⟨tr₁, _, hall⟩ := hstep_sim π.steps (fun _ hm => hm) [] tr0
    (fun _ hm => by cases hm) π.valid
  have hnil_mem : ([] : ResKDNF (2 * n * n)) ∈ [] ++ π.steps.map ResKStep.dnf := by
    rw [List.nil_append]
    exact List.mem_map.mpr ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, π.last_nil⟩
  obtain ⟨P_nil, hP_nil_h, hP_nil_o, hP_nil_ev, hP_nil_z⟩ := hall [] hnil_mem
  obtain ⟨tr₂, idx_nil, _, hg_nil⟩ :=
    widthDerives_along_first_dt_inj hn0 G u hW2 (T₁ := P_nil) (T₂ := .leaf true) P_nil [] [] tr₁
      (fun C₁ hC₁ => by obtain ⟨_, _, _, _, idx, hidx⟩ := hP_nil_z C₁ hC₁; exact ⟨idx, hidx⟩)
      (fun _ hm => by cases hm) (fun _ hm => hm) (fun _ hm => by cases hm)
      rfl (fun _ hm => by cases hm) rfl hP_nil_o trivial
      (by dsimp only [List.length_nil, ResKDT.height]; omega)
      (fun a ha_inj _ hPt => by
        rw [hP_nil_ev a ha_inj] at hPt
        cases hPt)
  have hfin_valid : dagStepsValid cnf' [] (tr₂.steps ++ [.weaken idx_nil []]) = true := by
    rw [sw_dagStepsValid_append, List.nil_append, Bool.and_eq_true]
    refine ⟨tr₂.valid, ?_⟩
    dsimp only [dagStepsValid, DAGResStep.isValid]
    rw [hg_nil]; rfl
  have hfin_ne : tr₂.steps ++ [DAGResStep.weaken idx_nil ([] : Clause (2 * n * n))] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  let δ : DAGResProof cnf' :=
    { steps := tr₂.steps ++ [.weaken idx_nil []]
      valid := hfin_valid
      nonempty := hfin_ne
      last_nil := by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl }
  refine ⟨δ, ?_⟩
  refine dagStepsWidth_le_of_all fun st hst => ?_
  rcases List.mem_append.mp hst with h1 | h2
  · exact Nat.le_trans (clauseWidth_le_dagStepsWidth h1) tr₂.width_le
  · obtain rfl := List.mem_singleton.mp h2; exact Nat.zero_le W

/-! ## Section 3: Krajíček's `2 ^ ⌊√n⌋` Lower Bound for Constant-Width `Res(k)` on `WPHP(2n, n)` -/

private theorem krHeightBound_le (n k' s₀ r₀ : Nat) :
    ∀ r d : Nat, d + r ≤ r₀ →
      krHeightBound n k' s₀ r d ≤
        r * (k' * (krQ0 n) ^ k' * (krB n k') ^ r₀ * (18 * krD n) * (s₀ + 8))
  | 0, _, _ => Nat.zero_le _
  | r + 1, d, hdr => by
      dsimp only [krHeightBound]
      have hih := krHeightBound_le n k' s₀ r₀ r (d + 1) (by omega)
      have hB1 : 1 ≤ krB n k' := by dsimp only [krB]; omega
      have hBd : (krB n k') ^ d ≤ (krB n k') ^ r₀ := Nat.pow_le_pow_right hB1 (by omega)
      have hstep : k' * krRDepth n k' s₀ d * (18 * krD n) ≤
          k' * (krQ0 n) ^ k' * (krB n k') ^ r₀ * (18 * krD n) * (s₀ + 8) := by
        dsimp only [krRDepth, krEDepth]
        calc k' * ((krQ0 n) ^ k' * ((s₀ + 8) * (krB n k') ^ d)) * (18 * krD n)
            = (krB n k') ^ d * (k' * (krQ0 n) ^ k' * (18 * krD n) * (s₀ + 8)) := by ring
          _ ≤ (krB n k') ^ r₀ * (k' * (krQ0 n) ^ k' * (18 * krD n) * (s₀ + 8)) :=
              Nat.mul_le_mul_right _ hBd
          _ = k' * (krQ0 n) ^ k' * (krB n k') ^ r₀ * (18 * krD n) * (s₀ + 8) := by ring
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.add_le_add hih hstep

/-- **Krajíček's Theorem (*FOCS* / *JACM*, `Res(k)` Lower Bound on `WPHP(2n, n)`):**
For every fixed `k : Nat`, there exists a threshold `N₀ ≥ 2 ^ 20` such that for all `n ≥ N₀`,
every `Res(k)` refutation `π : ResKProof k (wphpSurplusCNF (2 * n) n)` has symbol size
strictly greater than `2 ^ ⌊√n⌋` (`2 ^ (natRoot 2 n) < π.symbolSize`). -/
theorem krajicek_resK_wphp_lower_bound_core (k : Nat) :
    ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧
      ∀ (n : Nat), N₀ ≤ n → ∀ (π : ResKProof k (wphpSurplusCNF (2 * n) n)),
        2 ^ (natRoot 2 n) < π.symbolSize := by
  let k₁ := max k 1
  have hk1 : 1 ≤ k₁ := Nat.le_max_right k 1
  let C_k := 576 * (k₁ + 1) ^ 2 * 1152 * 524288 ^ k₁ * (1 + 2 * k₁ * 524288 ^ k₁) ^ k₁
  let E_k := 3 * k₁ ^ 2 + 4 * k₁ + 1
  obtain ⟨R₀, hR₀20, hpoly⟩ := kr_exists_poly_le_two_pow_forall C_k E_k
  let R₁ := max R₀ (max k₁ 20)
  refine ⟨2 ^ R₁, Nat.pow_le_pow_right Nat.zero_lt_two (by omega), fun n hn π₀ => ?_⟩
  let π := resK_embed_le (Nat.le_max_left k 1) π₀
  change 2 ^ (natRoot 2 n) < π.symbolSize
  by_contra hnot
  have hsz_le : π.symbolSize ≤ 2 ^ (natRoot 2 n) := Nat.le_of_not_lt hnot
  let s₀ := natRoot 2 n
  have hn20 : 2 ^ 20 ≤ n := Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)) hn
  have hn0 : 0 < n := by omega
  have hR_ge : R₁ ≤ ceilLog2 n := by
    have h := ceilLog2_mono (2 ^ R₁) n hn; rwa [ceilLog2_two_pow] at h
  have hk_lt : k₁ < 2 * krD n := by
    dsimp only [krD]; omega
  obtain ⟨G⟩ := exists_sparseWPHPGraph n hn20
  let P_extra : List (Option (Fin (2 * n))) → Bool := fun u =>
    π.steps.any fun s =>
      (buildInjNode n hn0 G k₁ s₀ k₁ 0 (injCleanApply n hn0 G [] s.dnf) []).failPred u
  have h_extra : 8 * krCountTrue P_extra (holeSpace n G) ≤ (krQ0 n) ^ n := by
    have hany : krCountTrue P_extra (holeSpace n G) ≤
        krSumMap (fun s => krCountTrue (fun u =>
          (buildInjNode n hn0 G k₁ s₀ k₁ 0 (injCleanApply n hn0 G [] s.dnf) []).failPred u)
          (holeSpace n G)) π.steps :=
      krCountTrue_any_le_sumMap _ π.steps (holeSpace n G)
    have hstep : ∀ s ∈ π.steps,
        krCountTrue (fun u =>
          (buildInjNode n hn0 G k₁ s₀ k₁ 0 (injCleanApply n hn0 G [] s.dnf) []).failPred u)
          (holeSpace n G) * 2 ^ (s₀ + 8) ≤ (holeSpace n G).length := by
      intro s hs
      have hkd : ∀ t₀ ∈ s.dnf, t₀.length ≤ k₁ :=
        isKDNF_eq_true_iff.mp (π.step_isKDNF hs)
      have hF : ∀ t ∈ injCleanApply n hn0 G [] s.dnf, t.Nodup ∧ isNonTautClause t = true ∧
          t.length ≤ k₁ ∧ hasPosHoleClash n hn0 t = false ∧
          ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true ∧
            choicesFixed ([] : List (Fin n × Option (Fin (2 * n)))) (decodeWphpHole hn0 l.var).val = none := by
        intro t ht
        have hp := mem_injCleanApply_props hn0 G [] s.dnf hkd t ht
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun l hl => ⟨(hp.2.2.2.2 l hl).1, rfl⟩⟩
      have hfc := buildInjNode_fail_count hn20 G k₁ s₀ hk1 hk_lt k₁ 0
        (injCleanApply n hn0 G [] s.dnf) [] hF (fun _ h => by cases h)
      have hnone : choicesFixed ([] : List (Fin n × Option (Fin (2 * n)))) = fun _ => none := rfl
      rw [hnone, holeSubSpace_none] at hfc
      have hE0 : krEDepth n k₁ s₀ 0 = s₀ + 8 := by dsimp only [krEDepth]; ring
      rw [hE0] at hfc
      exact hfc
    have hsum_bd : krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 8) ≤
        π.steps.length * (holeSpace n G).length := by
      have hpush : krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 8) ≤
          krSumMap (fun s => krCountTrue (fun u =>
            (buildInjNode n hn0 G k₁ s₀ k₁ 0 (injCleanApply n hn0 G [] s.dnf) []).failPred u)
            (holeSpace n G) * 2 ^ (s₀ + 8)) π.steps := by
        calc krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 8)
            ≤ krSumMap _ π.steps * 2 ^ (s₀ + 8) := Nat.mul_le_mul_right _ hany
          _ = 2 ^ (s₀ + 8) * krSumMap _ π.steps := Nat.mul_comm _ _
          _ = krSumMap (fun s => 2 ^ (s₀ + 8) * krCountTrue _ _) π.steps := kr_mul_sumMap _ _ _
          _ = krSumMap (fun s => krCountTrue _ _ * 2 ^ (s₀ + 8)) π.steps := by
              congr 1; funext s; ring
      calc krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 8)
          ≤ krSumMap (fun s => krCountTrue _ _ * 2 ^ (s₀ + 8)) π.steps := hpush
        _ ≤ krSumMap (fun _ => (holeSpace n G).length) π.steps := krSumMap_le_sumMap _ hstep
        _ = π.steps.length * (holeSpace n G).length := krSumMap_const _ _
    have hlen_le : π.steps.length ≤ 2 ^ s₀ := Nat.le_trans π.lineCount_lt_symbolSize.le hsz_le
    have h8len : 8 * π.steps.length ≤ 2 ^ (s₀ + 8) := by
      calc 8 * π.steps.length ≤ 8 * 2 ^ s₀ := Nat.mul_le_mul_left 8 hlen_le
        _ = 2 ^ 3 * 2 ^ s₀ := by ring
        _ = 2 ^ (s₀ + 3) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (s₀ + 8) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hmul : (8 * krCountTrue P_extra (holeSpace n G)) * 2 ^ (s₀ + 8) ≤
        (holeSpace n G).length * 2 ^ (s₀ + 8) := by
      calc (8 * krCountTrue P_extra (holeSpace n G)) * 2 ^ (s₀ + 8)
          = 8 * (krCountTrue P_extra (holeSpace n G) * 2 ^ (s₀ + 8)) := by ring
        _ ≤ 8 * (π.steps.length * (holeSpace n G).length) := Nat.mul_le_mul_left 8 hsum_bd
        _ = (8 * π.steps.length) * (holeSpace n G).length := by ring
        _ ≤ 2 ^ (s₀ + 8) * (holeSpace n G).length := Nat.mul_le_mul_right _ h8len
        _ = (holeSpace n G).length * 2 ^ (s₀ + 8) := by ring
    rw [← holeSpace_length hn20 G]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos Nat.zero_lt_two)
  obtain ⟨u, hu_mem, hGood, hu_ok⟩ := exists_good_hole_and_switch_aux hn20 G P_extra h_extra
  let h := krHeightBound n k₁ s₀ k₁ 0
  have hDT : ∀ s ∈ π.steps, ∃ T : ResKDT (2 * n * n),
      T.height ≤ h ∧
      ∀ a : Assignment (2 * n * n), HoleInjective n a →
        T.eval (patchAssign (holeRes n hn0 G u) a) =
          (applyResDNF (holeRes n hn0 G u) s.dnf).eval a := by
    intro s hs
    let F := injCleanApply n hn0 G [] s.dnf
    let T := (buildInjNode n hn0 G k₁ s₀ k₁ 0 F []).toDT
    have hkd : ∀ t₀ ∈ s.dnf, t₀.length ≤ k₁ := isKDNF_eq_true_iff.mp (π.step_isKDNF hs)
    have hF : ∀ t ∈ F, t.Nodup ∧ isNonTautClause t = true ∧ t.length ≤ k₁ ∧
        hasPosHoleClash n hn0 t = false ∧
        ∀ l ∈ t, G.adj (decodeWphpPigeon hn0 l.var) (decodeWphpHole hn0 l.var) = true := by
      intro t ht
      have hp := mem_injCleanApply_props hn0 G [] s.dnf hkd t ht
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun l hl => (hp.2.2.2.2 l hl).1⟩
    have hfail : (buildInjNode n hn0 G k₁ s₀ k₁ 0 F []).failPred u = false := by
      by_contra hnt
      have ht : (buildInjNode n hn0 G k₁ s₀ k₁ 0 F []).failPred u = true :=
        Bool.eq_true_of_not_eq_false hnt
      have hpt : P_extra u = true := List.any_eq_true.mpr ⟨s, hs, ht⟩
      rw [hpt] at hu_ok; cases hu_ok
    refine ⟨T, buildInjNode_height_le n hn0 G k₁ s₀ hk1 k₁ 0 F [] (fun t ht => (hF t ht).2.2.1),
      fun a ha_inj => ?_⟩
    let a' := patchAssign (holeRes n hn0 G u) a
    have ha'_inj : HoleInjective n a' := patchAssign_holeRes_inj_prop hn0 G u a ha_inj
    have huma' := uMatchesAssign_patchAssign hn0 G hu_mem a
    have hag' : AgreeChoices hn0 G [] a' := ⟨huma'.1, fun _ hm => by cases hm⟩
    have hev := buildInjNode_eval hn0 G k₁ s₀ hk1 hk_lt k₁ 0 F [] u a' (Nat.le_refl _)
      hF hu_mem hfail ha'_inj hag' huma'
    rw [hev, injCleanApply_eval hn0 G [] s.dnf ha'_inj hag', applyResDNF_eval]
  obtain ⟨δ, hδ⟩ := wphp_injDt_height_to_dagRes_width hn20 G hGood.1 π h hDT
  have hlb := wphp_goodHole_dagRes_width_lower_bound hn20 G hGood δ
  have hlt_width : n / 96 < 3 * max (2 * krD n) h := Nat.lt_of_lt_of_le hlb hδ
  have hR_20 : 20 ≤ ceilLog2 n := by omega
  let R := ceilLog2 n
  have hpoly_R := hpoly R (by omega)
  have h2pow_R : 2 ^ (R - 1) < n := kr_two_pow_ceilLog2_pred_lt n (by omega)
  have hs0_poly : 800 * C_k * R ^ E_k ≤ s₀ :=
    natRoot_ge_of_pow_le (by decide : 1 ≤ 2) (Nat.le_trans hpoly_R h2pow_R.le)
  have hs0_8 : 8 ≤ s₀ := by
    have h82 : 8 ^ 2 ≤ 2 ^ (R - 1) := by
      calc 8 ^ 2 = 2 ^ 6 := by decide
        _ ≤ 2 ^ (R - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact natRoot_ge_of_pow_le (by decide : 1 ≤ 2) (Nat.le_trans h82 h2pow_R.le)
  have hs0_sq : s₀ * s₀ ≤ n := by
    simpa [Nat.pow_two] using natRoot_pow_le 2 n (by decide : 1 ≤ 2)
  have hD_bd : 18 * krD n = 1152 * R := by dsimp only [krD, R]; ring
  have hQ0_bd : krQ0 n = 524288 * R ^ 3 := by dsimp only [krQ0, krD, R]; ring
  have hB_bd : krB n k₁ ≤ (1 + 2 * k₁ * 524288 ^ k₁) * R ^ (3 * k₁ + 1) := by
    have hR11 : R + 11 ≤ 2 * R := by omega
    have h1pow : 1 ≤ R ^ (3 * k₁ + 1) := Nat.one_le_pow _ _ (by omega)
    dsimp only [krB]
    rw [hQ0_bd, Nat.mul_pow, ← Nat.pow_mul]
    calc 1 + k₁ * (R + 11) * (524288 ^ k₁ * R ^ (3 * k₁))
        ≤ R ^ (3 * k₁ + 1) + k₁ * (2 * R) * (524288 ^ k₁ * R ^ (3 * k₁)) :=
          Nat.add_le_add h1pow (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k₁ hR11))
      _ = R ^ (3 * k₁ + 1) + 2 * k₁ * 524288 ^ k₁ * R ^ (3 * k₁ + 1) := by
          rw [Nat.pow_succ R (3 * k₁)]; ring
      _ = (1 + 2 * k₁ * 524288 ^ k₁) * R ^ (3 * k₁ + 1) := by ring
  have hBk_bd : (krB n k₁) ^ k₁ ≤ (1 + 2 * k₁ * 524288 ^ k₁) ^ k₁ * R ^ (3 * k₁ ^ 2 + k₁) := by
    have h := Nat.pow_le_pow_left hB_bd k₁
    rw [Nat.mul_pow, ← Nat.pow_mul] at h
    have hexp : (3 * k₁ + 1) * k₁ = 3 * k₁ ^ 2 + k₁ := by ring
    rwa [hexp] at h
  have hk_sq : k₁ * k₁ ≤ (k₁ + 1) ^ 2 := by nlinarith
  have hH_le : 288 * h ≤ C_k * R ^ E_k * (s₀ + 8) := by
    have hb := krHeightBound_le n k₁ s₀ k₁ k₁ 0 (by omega)
    have hmul := Nat.mul_le_mul_left 288 hb
    calc 288 * h
        ≤ 288 * (k₁ * (k₁ * (krQ0 n) ^ k₁ * (krB n k₁) ^ k₁ * (18 * krD n) * (s₀ + 8))) := hmul
      _ = 288 * (k₁ * k₁) * (18 * krD n) * (krQ0 n) ^ k₁ * (krB n k₁) ^ k₁ * (s₀ + 8) := by ring
      _ ≤ 576 * (k₁ + 1) ^ 2 * (1152 * R) * (524288 * R ^ 3) ^ k₁ *
            ((1 + 2 * k₁ * 524288 ^ k₁) ^ k₁ * R ^ (3 * k₁ ^ 2 + k₁)) * (s₀ + 8) := by
          rw [hD_bd, hQ0_bd]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk_sq |>.trans
              (by omega))))
            hBk_bd)
      _ = C_k * R ^ E_k * (s₀ + 8) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
          dsimp only [C_k, E_k]
          have hexp : R ^ (3 * k₁) * R ^ (3 * k₁ ^ 2 + k₁) * R = R ^ (3 * k₁ ^ 2 + 4 * k₁ + 1) := by
            rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega
          calc 576 * (k₁ + 1) ^ 2 * (1152 * R) * (524288 ^ k₁ * R ^ (3 * k₁)) *
                ((1 + 2 * k₁ * 524288 ^ k₁) ^ k₁ * R ^ (3 * k₁ ^ 2 + k₁)) * (s₀ + 8)
              = 576 * (k₁ + 1) ^ 2 * 1152 * 524288 ^ k₁ * (1 + 2 * k₁ * 524288 ^ k₁) ^ k₁ *
                  (R ^ (3 * k₁) * R ^ (3 * k₁ ^ 2 + k₁) * R) * (s₀ + 8) := by ring
            _ = C_k * R ^ E_k * (s₀ + 8) := by rw [hexp]
  have h2D_le : 288 * (2 * krD n) ≤ C_k * R ^ E_k := by
    have hprod1 : 1 ≤ (k₁ + 1) ^ 2 * 524288 ^ k₁ * (1 + 2 * k₁ * 524288 ^ k₁) ^ k₁ *
        R ^ (3 * k₁ ^ 2 + 4 * k₁) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by omega))
        (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega)))
        (Nat.one_le_pow _ _ (by omega))
    have hRE : R ^ E_k = R ^ (3 * k₁ ^ 2 + 4 * k₁) * R := by dsimp only [E_k]; rw [Nat.pow_succ]
    have hkr2 : 2 * krD n = 128 * R := by dsimp only [krD, R]; ring
    calc 288 * (2 * krD n) = 576 * 64 * R := by rw [hkr2]; ring
      _ ≤ 576 * 1152 * R := by omega
      _ ≤ 576 * 1152 * R * ((k₁ + 1) ^ 2 * 524288 ^ k₁ * (1 + 2 * k₁ * 524288 ^ k₁) ^ k₁ *
            R ^ (3 * k₁ ^ 2 + 4 * k₁)) := Nat.le_mul_of_pos_right _ hprod1
      _ = C_k * R ^ E_k := by rw [hRE]; dsimp only [C_k]; ring
  have hmax_bd : 3 * max (2 * krD n) h ≤ n / 96 := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 96)).mpr ?_
    have h288 : 3 * max (2 * krD n) h * 96 = max (288 * (2 * krD n)) (288 * h) := by
      rcases Nat.le_total (2 * krD n) h with hm | hm <;>
        simp [Nat.max_eq_right, Nat.max_eq_left, hm, Nat.mul_le_mul_left] <;> ring
    rw [h288]
    refine max_le ?_ ?_
    · calc 288 * (2 * krD n) ≤ C_k * R ^ E_k := h2D_le
        _ ≤ 800 * C_k * R ^ E_k :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left C_k (by decide : 0 < 800))
        _ ≤ s₀ := hs0_poly
        _ ≤ s₀ * s₀ := Nat.le_mul_of_pos_right s₀ (by omega)
        _ ≤ n := hs0_sq
    · calc 288 * h ≤ C_k * R ^ E_k * (s₀ + 8) := hH_le
        _ ≤ C_k * R ^ E_k * (2 * s₀) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * C_k * R ^ E_k * s₀ := by ring
        _ ≤ 800 * C_k * R ^ E_k * s₀ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C_k (by decide)))
        _ ≤ s₀ * s₀ := Nat.mul_le_mul_right s₀ hs0_poly
        _ ≤ n := hs0_sq
  omega

end PNP.KrajicekResKWPHPSwitchCore



