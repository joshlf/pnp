/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BCDRT89SemiUnboundedCircuitCore

/-!
# Borodin–Cook–Dymond–Ruzzo–Tompa (1989): Inductive Gate Counting, `SAC¹ → co-LOGCFL`, and
Balanced Proof-Tree Compilation `LOGCFL → SAC¹`

This module formalizes the core inductive-counting and balanced-tree-decomposition engine of
Allan Borodin, Stephen A. Cook, Patrick W. Dymond, Walter L. Ruzzo, and Martin Tompa,
*Two Applications of Inductive Counting for Complementation Problems*, *SIAM Journal on Computing*
18(3):559–578 (1989), `doi:10.1137/0218038` (conference version: *SCT '88*, pp. 116–125,
`doi:10.1109/sct.1988.5271`).

## Main Contents

1. **Exact Positive Complementation Given Count `N_ℓ` (`Section 1`):**
   For any layered semi-unbounded circuit `C` and input `x`, define `layerTrueCount C x ℓ`
   (`N_ℓ(x)`). Prove `exact_positive_complementation_single`, `exact_positive_complementation_or`,
   and `exact_positive_complementation_and`: given exact knowledge of `N_ℓ(x)`, negating any gate
   at layer `ℓ` or `ℓ + 1` reduces purely positively to testing `ATLEAST_{N_ℓ}` over true gates
   outside the excluded set.
2. **BCDRT89 Inductive Layer-by-Layer Gate-Counting System (`Section 2`, `SAC¹ → co-LOGCFL`):**
   Construct `compSystem C : InputSurfaceSystem n` on `O(D · W³)` items that inductively verifies
   `hasCount ℓ c` (`c = N_ℓ(x)`) layer by layer (`ℓ = 0, ..., D`) using only positive derivations
   and input-literal negations at layer `0`. Crucially, verifying `hasCount (ℓ + 1) c'` calls
   `hasCount ℓ cPrev` **only once**, making the proof-tree size **additive** in `ℓ`:
   `compTreeBound C = (D + 2) * (W + 2)² * (2^(D + 1) + 2) = poly(n)` whenever `D = O(log n)`!
   Prove both unbounded soundness (`compSystem_sound`) and bounded-tree completeness
   (`compSystem_complete`), yielding `sac1_complement_in_logcfl` (`SAC¹ ⊆ co-LOGCFL`).
3. **Centroid Node-Separator Lemmas & Balanced Proof-Tree Compilation (`Section 3`, `LOGCFL → SAC¹`):**
   Prove `derivTree_centroid_split` and `derivCtx_spine_split` (halving derivation-tree and
   1-hole-context sizes at a centroid node), and compile any `InputSurfaceSystem n` on `V` items
   with tree-size bound `2^L` into a layered `SACCircuit n` (`surfaceToSAC S L`) of **exact depth
   `10 * L = O(log B)`** and uniform width `1 + 2*V + 3*V² + V³`. Prove `surfaceToSAC_sound`,
   `surfaceToSAC_complete`, `logcfl_subset_sac1`, and the uniform circuit complementation theorem
   `evalSAC_complementSAC : ∀ x, evalSAC (complementSAC C) x = !(evalSAC C x)`.
-/

set_option autoImplicit false

namespace PNP.BCDRT89InductiveGateCountingCore

open PNP.BCDRT89SemiUnboundedCircuitCore

/-! ## Section 1: Exact Layer True-Gate Counts (`N_ℓ`) and Positive Complementation Lemmas -/

/-- Exact number `N_ℓ(x)` of gates at layer `ℓ` of `C` evaluating to `true` on input `x`. -/
def layerTrueCount {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) (ℓ : Fin (C.depth + 1)) : Nat :=
  ((Finset.univ : Finset (Fin (C.width ℓ))).filter fun g => evalLayer C x ℓ g = true).card

/-- Number of gates at layer `ℓ` evaluating to `true` that also satisfy a Boolean filter `P`. -/
def layerTrueCountFilter {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (P : Fin (C.width ℓ) → Bool) : Nat :=
  ((Finset.univ : Finset (Fin (C.width ℓ))).filter
    fun g => evalLayer C x ℓ g = true ∧ P g = true).card

/-- Filtered true-gate count never exceeds `layerTrueCount`. -/
theorem layerTrueCountFilter_le {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (P : Fin (C.width ℓ) → Bool) :
    layerTrueCountFilter C x ℓ P ≤ layerTrueCount C x ℓ := by
  unfold layerTrueCountFilter layerTrueCount
  apply Finset.card_le_card
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  exact hg.1

/-- Filtered true-gate count reaches `N_ℓ` iff every true gate at layer `ℓ` satisfies `P`. -/
theorem layerTrueCount_le_filter_iff {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (P : Fin (C.width ℓ) → Bool) :
    layerTrueCount C x ℓ ≤ layerTrueCountFilter C x ℓ P ↔
      ∀ h : Fin (C.width ℓ), evalLayer C x ℓ h = true → P h = true := by
  let S := (Finset.univ : Finset (Fin (C.width ℓ))).filter fun h => evalLayer C x ℓ h = true
  let T := (Finset.univ : Finset (Fin (C.width ℓ))).filter
    fun h => evalLayer C x ℓ h = true ∧ P h = true
  have hsub : T ⊆ S := by
    intro h hh
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact hh.1
  constructor
  · intro hle h htrue
    have heq : T = S := Finset.eq_of_subset_of_card_le hsub hle
    have hmemS : h ∈ S := by simp [S, htrue]
    rw [← heq] at hmemS
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hmemS
    exact hmemS.2
  · intro hall
    apply Finset.card_le_card
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact ⟨hh, hall h hh⟩

/-- **Exact Positive Complementation Given `N_ℓ` (Single Gate):** Knowing `N_ℓ`, gate `g` at layer
`ℓ` evaluates to `false` iff at least `N_ℓ` gates in `Layer_ℓ \ {g}` evaluate to `true`. -/
theorem exact_positive_complementation_single {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (g : Fin (C.width ℓ)) :
    evalLayer C x ℓ g = false ↔
      layerTrueCount C x ℓ ≤ layerTrueCountFilter C x ℓ (fun h => decide (h ≠ g)) := by
  rw [layerTrueCount_le_filter_iff]
  constructor
  · intro hgFalse h htrue
    simp only [decide_eq_true_eq]
    intro heq; subst heq; rw [hgFalse] at htrue; cases htrue
  · intro hall
    cases hval : evalLayer C x ℓ g with
    | false => rfl
    | true =>
        have := hall g hval
        simp at this

/-- **Exact Positive Complementation Given `N_ℓ` (`OR` Gate):** Knowing `N_ℓ`, an `OR` gate `g`
at layer `ℓ + 1` evaluates to `false` iff at least `N_ℓ` gates in `Layer_ℓ \ orInputs(g)` evaluate
to `true`. -/
theorem exact_positive_complementation_or {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin C.depth) (hk : C.kind ℓ = .orLayer) (g : Fin (C.width ℓ.succ)) :
    evalLayer C x ℓ.succ g = false ↔
      layerTrueCount C x ℓ.castSucc ≤
        layerTrueCountFilter C x ℓ.castSucc (fun h => !(C.orInputs ℓ g).contains h) := by
  rw [evalLayer_succ_or C x ℓ hk g, layerTrueCount_le_filter_iff]
  constructor
  · intro hfalse h htrue
    simp only [Bool.not_eq_true']
    cases hc : (C.orInputs ℓ g).contains h with
    | false => rfl
    | true =>
        have hmem : h ∈ C.orInputs ℓ g := List.contains_iff_mem.mp hc
        have hany : (C.orInputs ℓ g).any (evalLayer C x ℓ.castSucc) = true :=
          List.any_eq_true.mpr ⟨h, hmem, htrue⟩
        rw [hfalse] at hany; cases hany
  · intro hall
    cases hany : (C.orInputs ℓ g).any (evalLayer C x ℓ.castSucc) with
    | false => rfl
    | true =>
        obtain ⟨h, hmem, htrue⟩ := List.any_eq_true.mp hany
        have hnot := hall h htrue
        have hcont : (C.orInputs ℓ g).contains h = true := List.contains_iff_mem.mpr hmem
        rw [hcont] at hnot; cases hnot

/-- **Exact Positive Complementation Given `N_ℓ` (`AND` Gate):** Knowing `N_ℓ`, a fan-in-2 `AND`
gate `g = l ∧ r` at layer `ℓ + 1` evaluates to `false` iff either `Layer_ℓ \ {l}` or
`Layer_ℓ \ {r}` has at least `N_ℓ` true gates. -/
theorem exact_positive_complementation_and {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin C.depth) (hk : C.kind ℓ = .andLayer) (g : Fin (C.width ℓ.succ)) :
    evalLayer C x ℓ.succ g = false ↔
      layerTrueCount C x ℓ.castSucc ≤
        layerTrueCountFilter C x ℓ.castSucc (fun h => decide (h ≠ (C.andInputs ℓ g).1)) ∨
      layerTrueCount C x ℓ.castSucc ≤
        layerTrueCountFilter C x ℓ.castSucc (fun h => decide (h ≠ (C.andInputs ℓ g).2)) := by
  rw [evalLayer_succ_and C x ℓ hk g, Bool.and_eq_false_iff,
    ← exact_positive_complementation_single, ← exact_positive_complementation_single]

/-- Prefix true-gate count among gates `h < idx` at layer `ℓ` satisfying filter `P`. -/
def prefixTrueFilter {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (P : Fin (C.width ℓ) → Bool) (idx : Nat) : Nat :=
  ((Finset.univ : Finset (Fin (C.width ℓ))).filter
    fun h => h.1 < idx ∧ evalLayer C x ℓ h = true ∧ P h = true).card

/-- Prefix true-gate count among gates `h < idx` at layer `ℓ` (without extra filter). -/
def prefixTrueCount {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (idx : Nat) : Nat :=
  ((Finset.univ : Finset (Fin (C.width ℓ))).filter
    fun h => h.1 < idx ∧ evalLayer C x ℓ h = true).card

/-- Base case: `prefixTrueFilter` at `idx = 0` is `0`. -/
@[simp] theorem prefixTrueFilter_zero {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (P : Fin (C.width ℓ) → Bool) :
    prefixTrueFilter C x ℓ P 0 = 0 := by
  unfold prefixTrueFilter; simp

/-- Full-layer case: `prefixTrueFilter` at `idx = C.width ℓ` equals `layerTrueCountFilter`. -/
theorem prefixTrueFilter_full {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (P : Fin (C.width ℓ) → Bool) :
    prefixTrueFilter C x ℓ P (C.width ℓ) = layerTrueCountFilter C x ℓ P := by
  unfold prefixTrueFilter layerTrueCountFilter
  congr 1; ext h; simp

/-- Step recurrence for `prefixTrueFilter` when advancing from `i` to `i + 1`. -/
theorem prefixTrueFilter_succ {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (P : Fin (C.width ℓ) → Bool) (i : Nat) (hi : i < C.width ℓ) :
    prefixTrueFilter C x ℓ P (i + 1) =
      prefixTrueFilter C x ℓ P i +
        if evalLayer C x ℓ ⟨i, hi⟩ = true ∧ P ⟨i, hi⟩ = true then 1 else 0 := by
  unfold prefixTrueFilter
  let S := (Finset.univ : Finset (Fin (C.width ℓ))).filter
    fun h => h.1 < i ∧ evalLayer C x ℓ h = true ∧ P h = true
  let T := (Finset.univ : Finset (Fin (C.width ℓ))).filter
    fun h => h.1 < i + 1 ∧ evalLayer C x ℓ h = true ∧ P h = true
  change T.card = S.card + _
  by_cases hcond : evalLayer C x ℓ ⟨i, hi⟩ = true ∧ P ⟨i, hi⟩ = true
  · have hT : T = insert ⟨i, hi⟩ S := by
      ext h
      simp only [T, S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hh
        by_cases heq : h.1 = i
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr ⟨by omega, hh.2⟩
      · rintro (rfl | hh)
        · exact ⟨by dsimp only; omega, hcond⟩
        · exact ⟨by omega, hh.2⟩
    have hnotmem : (⟨i, hi⟩ : Fin (C.width ℓ)) ∉ S := by simp [S]
    rw [hT, Finset.card_insert_of_notMem hnotmem]
    simp [hcond]
  · have hT : T = S := by
      ext h
      simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hh
        by_cases heq : h.1 = i
        · have hfin : h = ⟨i, hi⟩ := Fin.ext heq
          subst hfin
          exact absurd hh.2 hcond
        · exact ⟨by omega, hh.2⟩
      · intro hh
        exact ⟨by omega, hh.2⟩
    rw [hT]
    simp [hcond]

/-- Base case: `prefixTrueCount` at `idx = 0` is `0`. -/
@[simp] theorem prefixTrueCount_zero {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) :
    prefixTrueCount C x ℓ 0 = 0 := by
  unfold prefixTrueCount; simp

/-- Full-layer case: `prefixTrueCount` at `idx = C.width ℓ` equals `layerTrueCount`. -/
theorem prefixTrueCount_full {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) :
    prefixTrueCount C x ℓ (C.width ℓ) = layerTrueCount C x ℓ := by
  unfold prefixTrueCount layerTrueCount
  congr 1; ext h; simp

/-- Step recurrence for `prefixTrueCount` when advancing from `i` to `i + 1`. -/
theorem prefixTrueCount_succ {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (i : Nat) (hi : i < C.width ℓ) :
    prefixTrueCount C x ℓ (i + 1) =
      prefixTrueCount C x ℓ i + if evalLayer C x ℓ ⟨i, hi⟩ = true then 1 else 0 := by
  have h1 : prefixTrueCount C x ℓ (i + 1) = prefixTrueFilter C x ℓ (fun _ => true) (i + 1) := by
    unfold prefixTrueCount prefixTrueFilter; simp
  have h2 : prefixTrueCount C x ℓ i = prefixTrueFilter C x ℓ (fun _ => true) i := by
    unfold prefixTrueCount prefixTrueFilter; simp
  rw [h1, h2, prefixTrueFilter_succ C x ℓ (fun _ => true) i hi]
  simp

/-- `prefixTrueFilter` is always bounded by `idx`. -/
theorem prefixTrueFilter_le_idx {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (P : Fin (C.width ℓ) → Bool) (idx : Nat) :
    prefixTrueFilter C x ℓ P idx ≤ min idx (C.width ℓ) := by
  unfold prefixTrueFilter
  refine le_min ?_ ?_
  · have hsub : ((Finset.univ : Finset (Fin (C.width ℓ))).filter
        fun h => h.1 < idx ∧ evalLayer C x ℓ h = true ∧ P h = true) ⊆
        ((Finset.univ : Finset (Fin (C.width ℓ))).filter fun h => h.1 < idx) := by
      intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; exact hh.1
    calc _ ≤ ((Finset.univ : Finset (Fin (C.width ℓ))).filter fun h => h.1 < idx).card :=
          Finset.card_le_card hsub
      _ ≤ idx := by
          have hinj : ∀ a ∈ ((Finset.univ : Finset (Fin (C.width ℓ))).filter fun h => h.1 < idx),
              a.1 ∈ Finset.range idx := by
            intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr ha
          have hcard := Finset.card_le_card_of_injOn (fun a : Fin (C.width ℓ) => a.1) hinj
            (fun a _ b _ hab => Fin.ext hab)
          simpa using hcard
  · calc _ ≤ (Finset.univ : Finset (Fin (C.width ℓ))).card := Finset.card_filter_le _ _
      _ = C.width ℓ := by simp

/-! ## Section 2: BCDRT89 Inductive Gate-Counting System (`SAC¹ → co-LOGCFL`) -/

/-- Tagged items of the BCDRT89 inductive-counting complementation derivation system for a
`SACCircuit` of depth `D` and max width `W`. -/
inductive CompItem (D W : Nat) where
  | pos (ℓ : Fin (D + 1)) (g : Fin W)
  | enumTrue (ℓ : Fin (D + 1)) (mode : Bool) (target : Fin W) (idx cnt : Fin (W + 1))
  | negAt (ℓ : Fin (D + 1)) (g : Fin W) (cPrev : Fin (W + 1))
  | scanCount (ℓ : Fin (D + 1)) (cPrev idx cnt : Fin (W + 1))
  | hasCount (ℓ : Fin (D + 1)) (c : Fin (W + 1))
  | compAccept
  deriving DecidableEq

/-- Exact number of items in `CompItem D W`, bounded by `O((D + 1) * (W + 1)³)`. -/
def compNumItems (D W : Nat) : Nat :=
  (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) +
    (D + 1) * (W + 1) * (W + 1) * (W + 1) + (D + 1) * (W + 1) + 1

/-- `compNumItems D W` is always strictly positive (`compAccept` lives at the final slot). -/
theorem compNumItems_pos (D W : Nat) : 0 < compNumItems D W := by
  unfold compNumItems; omega

/-- Upper bound `compNumItems D W ≤ 5 * (D + 1) * (W + 1)^3 + 1`. -/
theorem compNumItems_le (D W : Nat) :
    compNumItems D W ≤ 5 * (D + 1) * (W + 1) ^ 3 + 1 := by
  unfold compNumItems
  have h1 : W + 2 * W * (W + 1) * (W + 1) + W * (W + 1) + (W + 1) * (W + 1) * (W + 1) + (W + 1) ≤
      5 * (W + 1) ^ 3 := by nlinarith
  have h2 : (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) +
      (D + 1) * (W + 1) * (W + 1) * (W + 1) + (D + 1) * (W + 1) =
      (D + 1) * (W + 2 * W * (W + 1) * (W + 1) + W * (W + 1) +
        (W + 1) * (W + 1) * (W + 1) + (W + 1)) := by ring
  have h3 : (D + 1) * (W + 2 * W * (W + 1) * (W + 1) + W * (W + 1) +
      (W + 1) * (W + 1) * (W + 1) + (W + 1)) ≤ (D + 1) * (5 * (W + 1) ^ 3) :=
    Nat.mul_le_mul_left (D + 1) h1
  nlinarith

/-- Encodes a `CompItem D W` into a canonical index in `Fin (compNumItems D W)`. -/
def encCompItem {D W : Nat} (_hW : 0 < W) : CompItem D W → Fin (compNumItems D W)
  | .pos ℓ g =>
      ⟨ℓ.1 * W + g.1, by
        unfold compNumItems
        have h1 : ℓ.1 * W + g.1 < (D + 1) * W := by
          calc ℓ.1 * W + g.1 < ℓ.1 * W + W := Nat.add_lt_add_left g.2 _
            _ = (ℓ.1 + 1) * W := by ring
            _ ≤ (D + 1) * W := Nat.mul_le_mul_right W ℓ.2
        omega⟩
  | .enumTrue ℓ mode target idx cnt =>
      let b0 := (D + 1) * W
      let m := if mode then 1 else 0
      let off := (((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1) * (W + 1) + cnt.1
      ⟨b0 + off, by
        unfold compNumItems
        have hm : m < 2 := by dsimp [m]; split_ifs <;> omega
        have h1 : ℓ.1 * 2 + m < (D + 1) * 2 := by omega
        have h2 : (ℓ.1 * 2 + m) * W + target.1 < (D + 1) * 2 * W := by
          calc _ < (ℓ.1 * 2 + m) * W + W := Nat.add_lt_add_left target.2 _
            _ = (ℓ.1 * 2 + m + 1) * W := by ring
            _ ≤ ((D + 1) * 2) * W := Nat.mul_le_mul_right W h1
        have h3 : ((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1 < (D + 1) * 2 * W * (W + 1) := by
          calc _ < _ + (W + 1) := Nat.add_lt_add_left idx.2 _
            _ = (((ℓ.1 * 2 + m) * W + target.1) + 1) * (W + 1) := by ring
            _ ≤ ((D + 1) * 2 * W) * (W + 1) := Nat.mul_le_mul_right (W + 1) h2
        have h4 : off < (D + 1) * 2 * W * (W + 1) * (W + 1) := by
          calc off < _ + (W + 1) := Nat.add_lt_add_left cnt.2 _
            _ = ((((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1) + 1) * (W + 1) := by ring
            _ ≤ ((D + 1) * 2 * W * (W + 1)) * (W + 1) := Nat.mul_le_mul_right (W + 1) h3
        omega⟩
  | .negAt ℓ g cPrev =>
      let b1 := (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1)
      let off := (ℓ.1 * W + g.1) * (W + 1) + cPrev.1
      ⟨b1 + off, by
        unfold compNumItems
        have h1 : ℓ.1 * W + g.1 < (D + 1) * W := by
          calc ℓ.1 * W + g.1 < ℓ.1 * W + W := Nat.add_lt_add_left g.2 _
            _ = (ℓ.1 + 1) * W := by ring
            _ ≤ (D + 1) * W := Nat.mul_le_mul_right W ℓ.2
        have h2 : off < (D + 1) * W * (W + 1) := by
          calc off < _ + (W + 1) := Nat.add_lt_add_left cPrev.2 _
            _ = (ℓ.1 * W + g.1 + 1) * (W + 1) := by ring
            _ ≤ ((D + 1) * W) * (W + 1) := Nat.mul_le_mul_right (W + 1) h1
        omega⟩
  | .scanCount ℓ cPrev idx cnt =>
      let b2 := (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1)
      let off := ((ℓ.1 * (W + 1) + cPrev.1) * (W + 1) + idx.1) * (W + 1) + cnt.1
      ⟨b2 + off, by
        unfold compNumItems
        have h1 : ℓ.1 * (W + 1) + cPrev.1 < (D + 1) * (W + 1) := by
          calc _ < ℓ.1 * (W + 1) + (W + 1) := Nat.add_lt_add_left cPrev.2 _
            _ = (ℓ.1 + 1) * (W + 1) := by ring
            _ ≤ (D + 1) * (W + 1) := Nat.mul_le_mul_right (W + 1) ℓ.2
        have h2 : (ℓ.1 * (W + 1) + cPrev.1) * (W + 1) + idx.1 < (D + 1) * (W + 1) * (W + 1) := by
          calc _ < _ + (W + 1) := Nat.add_lt_add_left idx.2 _
            _ = (ℓ.1 * (W + 1) + cPrev.1 + 1) * (W + 1) := by ring
            _ ≤ ((D + 1) * (W + 1)) * (W + 1) := Nat.mul_le_mul_right (W + 1) h1
        have h3 : off < (D + 1) * (W + 1) * (W + 1) * (W + 1) := by
          calc off < _ + (W + 1) := Nat.add_lt_add_left cnt.2 _
            _ = (((ℓ.1 * (W + 1) + cPrev.1) * (W + 1) + idx.1) + 1) * (W + 1) := by ring
            _ ≤ ((D + 1) * (W + 1) * (W + 1)) * (W + 1) := Nat.mul_le_mul_right (W + 1) h2
        omega⟩
  | .hasCount ℓ c =>
      let b3 := (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) +
        (D + 1) * W * (W + 1) + (D + 1) * (W + 1) * (W + 1) * (W + 1)
      let off := ℓ.1 * (W + 1) + c.1
      ⟨b3 + off, by
        unfold compNumItems
        have h1 : off < (D + 1) * (W + 1) := by
          calc off < ℓ.1 * (W + 1) + (W + 1) := Nat.add_lt_add_left c.2 _
            _ = (ℓ.1 + 1) * (W + 1) := by ring
            _ ≤ (D + 1) * (W + 1) := Nat.mul_le_mul_right (W + 1) ℓ.2
        omega⟩
  | .compAccept =>
      ⟨compNumItems D W - 1, by have := compNumItems_pos D W; omega⟩

/-- Decodes an index in `Fin (compNumItems D W)` back to its `CompItem D W`. -/
def decCompItem {D W : Nat} (hW : 0 < W) (v : Fin (compNumItems D W)) : CompItem D W :=
  let s0 := (D + 1) * W
  let s1 := (D + 1) * 2 * W * (W + 1) * (W + 1)
  let s2 := (D + 1) * W * (W + 1)
  let s3 := (D + 1) * (W + 1) * (W + 1) * (W + 1)
  let s4 := (D + 1) * (W + 1)
  if h0 : v.1 < s0 then
    .pos ⟨v.1 / W, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h0)⟩
      ⟨v.1 % W, Nat.mod_lt v.1 hW⟩
  else if h1 : v.1 < s0 + s1 then
    let r := v.1 - s0
    have hr : r < s1 := by omega
    let cnt : Fin (W + 1) := ⟨r % (W + 1), Nat.mod_lt r (Nat.succ_pos W)⟩
    let q1 := r / (W + 1)
    have hq1 : q1 < (D + 1) * 2 * W * (W + 1) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    let idx : Fin (W + 1) := ⟨q1 % (W + 1), Nat.mod_lt q1 (Nat.succ_pos W)⟩
    let q2 := q1 / (W + 1)
    have hq2 : q2 < (D + 1) * 2 * W :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq1)
    let target : Fin W := ⟨q2 % W, Nat.mod_lt q2 hW⟩
    let q3 := q2 / W
    have hq3 : q3 < (D + 1) * 2 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq2)
    let mode : Bool := decide (q3 % 2 = 1)
    let ℓ : Fin (D + 1) := ⟨q3 / 2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq3)⟩
    .enumTrue ℓ mode target idx cnt
  else if h2 : v.1 < s0 + s1 + s2 then
    let r := v.1 - (s0 + s1)
    have hr : r < s2 := by omega
    let cPrev : Fin (W + 1) := ⟨r % (W + 1), Nat.mod_lt r (Nat.succ_pos W)⟩
    let q1 := r / (W + 1)
    have hq1 : q1 < (D + 1) * W :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    let g : Fin W := ⟨q1 % W, Nat.mod_lt q1 hW⟩
    let ℓ : Fin (D + 1) := ⟨q1 / W, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq1)⟩
    .negAt ℓ g cPrev
  else if h3 : v.1 < s0 + s1 + s2 + s3 then
    let r := v.1 - (s0 + s1 + s2)
    have hr : r < s3 := by omega
    let cnt : Fin (W + 1) := ⟨r % (W + 1), Nat.mod_lt r (Nat.succ_pos W)⟩
    let q1 := r / (W + 1)
    have hq1 : q1 < (D + 1) * (W + 1) * (W + 1) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
    let idx : Fin (W + 1) := ⟨q1 % (W + 1), Nat.mod_lt q1 (Nat.succ_pos W)⟩
    let q2 := q1 / (W + 1)
    have hq2 : q2 < (D + 1) * (W + 1) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq1)
    let cPrev : Fin (W + 1) := ⟨q2 % (W + 1), Nat.mod_lt q2 (Nat.succ_pos W)⟩
    let ℓ : Fin (D + 1) := ⟨q2 / (W + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hq2)⟩
    .scanCount ℓ cPrev idx cnt
  else if h4 : v.1 < s0 + s1 + s2 + s3 + s4 then
    let r := v.1 - (s0 + s1 + s2 + s3)
    have hr : r < s4 := by omega
    let c : Fin (W + 1) := ⟨r % (W + 1), Nat.mod_lt r (Nat.succ_pos W)⟩
    let ℓ : Fin (D + 1) := ⟨r / (W + 1), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)⟩
    .hasCount ℓ c
  else
    .compAccept

/-- Helper arithmetic for base-`B` digit packing. -/
private theorem div_mul_add_eq {a b B : Nat} (hb : b < B) : (a * B + b) / B = a := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  rw [Nat.mul_comm a B, Nat.mul_add_div hB, Nat.div_eq_of_lt hb, Nat.add_zero]

/-- Helper arithmetic for base-`B` remainder unpacking. -/
private theorem mod_mul_add_eq {a b B : Nat} (hb : b < B) : (a * B + b) % B = b := by
  rw [Nat.mul_comm a B, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Decoding an encoded `CompItem` recovers the original item identically. -/
@[simp] theorem decCompItem_encCompItem {D W : Nat} (hW : 0 < W) (it : CompItem D W) :
    decCompItem hW (encCompItem hW it) = it := by
  cases it with
  | pos ℓ g =>
      unfold decCompItem encCompItem
      have h0 : ℓ.1 * W + g.1 < (D + 1) * W := by
        calc ℓ.1 * W + g.1 < ℓ.1 * W + W := Nat.add_lt_add_left g.2 _
          _ = (ℓ.1 + 1) * W := by ring
          _ ≤ (D + 1) * W := Nat.mul_le_mul_right W ℓ.2
      simp only [h0, ↓reduceDIte]
      congr 1 <;> ext
      · exact div_mul_add_eq g.2
      · exact mod_mul_add_eq g.2
  | enumTrue ℓ mode target idx cnt =>
      unfold decCompItem encCompItem
      let m := if mode then 1 else 0
      have hm : m < 2 := by dsimp [m]; split_ifs <;> omega
      have h1 : ℓ.1 * 2 + m < (D + 1) * 2 := by omega
      have h2 : (ℓ.1 * 2 + m) * W + target.1 < (D + 1) * 2 * W := by
        calc _ < (ℓ.1 * 2 + m) * W + W := Nat.add_lt_add_left target.2 _
          _ = (ℓ.1 * 2 + m + 1) * W := by ring
          _ ≤ ((D + 1) * 2) * W := Nat.mul_le_mul_right W h1
      have h3 : ((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1 < (D + 1) * 2 * W * (W + 1) := by
        calc _ < _ + (W + 1) := Nat.add_lt_add_left idx.2 _
          _ = (((ℓ.1 * 2 + m) * W + target.1) + 1) * (W + 1) := by ring
          _ ≤ ((D + 1) * 2 * W) * (W + 1) := Nat.mul_le_mul_right (W + 1) h2
      have h4 : (((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1) * (W + 1) + cnt.1 <
          (D + 1) * 2 * W * (W + 1) * (W + 1) := by
        calc _ < _ + (W + 1) := Nat.add_lt_add_left cnt.2 _
          _ = ((((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1) + 1) * (W + 1) := by ring
          _ ≤ ((D + 1) * 2 * W * (W + 1)) * (W + 1) := Nat.mul_le_mul_right (W + 1) h3
      have hnot0 : ¬((D + 1) * W +
          ((((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1) * (W + 1) + cnt.1) < (D + 1) * W) := by
        omega
      have hlt1 : (D + 1) * W +
          ((((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1) * (W + 1) + cnt.1) <
          (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) := by omega
      simp only [m] at hnot0 hlt1 ⊢
      simp only [hnot0, hlt1, ↓reduceDIte, Nat.add_sub_cancel_left]
      have dq1 := div_mul_add_eq (a := ((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1) cnt.2
      have mc := mod_mul_add_eq (a := ((ℓ.1 * 2 + m) * W + target.1) * (W + 1) + idx.1) cnt.2
      have dq2 := div_mul_add_eq (a := (ℓ.1 * 2 + m) * W + target.1) idx.2
      have mi := mod_mul_add_eq (a := (ℓ.1 * 2 + m) * W + target.1) idx.2
      have dq3 := div_mul_add_eq (a := ℓ.1 * 2 + m) target.2
      have mt := mod_mul_add_eq (a := ℓ.1 * 2 + m) target.2
      have dℓ := div_mul_add_eq (a := ℓ.1) hm
      have mm := mod_mul_add_eq (a := ℓ.1) hm
      dsimp only [m] at dq1 mc dq2 mi dq3 mt dℓ mm
      congr 1
      · ext; dsimp only; rw [dq1, dq2, dq3, dℓ]
      · rw [dq1, dq2, dq3, mm]; cases mode <;> rfl
      · ext; dsimp only; rw [dq1, dq2, mt]
      · ext; dsimp only; rw [dq1, mi]
      · ext; exact mc
  | negAt ℓ g cPrev =>
      unfold decCompItem encCompItem
      have h1 : ℓ.1 * W + g.1 < (D + 1) * W := by
        calc ℓ.1 * W + g.1 < ℓ.1 * W + W := Nat.add_lt_add_left g.2 _
          _ = (ℓ.1 + 1) * W := by ring
          _ ≤ (D + 1) * W := Nat.mul_le_mul_right W ℓ.2
      have h2 : (ℓ.1 * W + g.1) * (W + 1) + cPrev.1 < (D + 1) * W * (W + 1) := by
        calc _ < _ + (W + 1) := Nat.add_lt_add_left cPrev.2 _
          _ = (ℓ.1 * W + g.1 + 1) * (W + 1) := by ring
          _ ≤ ((D + 1) * W) * (W + 1) := Nat.mul_le_mul_right (W + 1) h1
      have hn0 : ¬((D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) +
          ((ℓ.1 * W + g.1) * (W + 1) + cPrev.1) < (D + 1) * W) := by omega
      have hn1 : ¬((D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) +
          ((ℓ.1 * W + g.1) * (W + 1) + cPrev.1) <
          (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1)) := by omega
      have hl2 : (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) +
          ((ℓ.1 * W + g.1) * (W + 1) + cPrev.1) <
          (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) := by omega
      simp only [hn0, hn1, hl2, ↓reduceDIte, Nat.add_sub_cancel_left]
      have dq1 := div_mul_add_eq (a := ℓ.1 * W + g.1) cPrev.2
      have mc := mod_mul_add_eq (a := ℓ.1 * W + g.1) cPrev.2
      have dℓ := div_mul_add_eq (a := ℓ.1) g.2
      have mg := mod_mul_add_eq (a := ℓ.1) g.2
      congr 1
      · ext; dsimp only; rw [dq1, dℓ]
      · ext; dsimp only; rw [dq1, mg]
      · ext; exact mc
  | scanCount ℓ cPrev idx cnt =>
      unfold decCompItem encCompItem
      have h1 : ℓ.1 * (W + 1) + cPrev.1 < (D + 1) * (W + 1) := by
        calc _ < ℓ.1 * (W + 1) + (W + 1) := Nat.add_lt_add_left cPrev.2 _
          _ = (ℓ.1 + 1) * (W + 1) := by ring
          _ ≤ (D + 1) * (W + 1) := Nat.mul_le_mul_right (W + 1) ℓ.2
      have h2 : (ℓ.1 * (W + 1) + cPrev.1) * (W + 1) + idx.1 < (D + 1) * (W + 1) * (W + 1) := by
        calc _ < _ + (W + 1) := Nat.add_lt_add_left idx.2 _
          _ = (ℓ.1 * (W + 1) + cPrev.1 + 1) * (W + 1) := by ring
          _ ≤ ((D + 1) * (W + 1)) * (W + 1) := Nat.mul_le_mul_right (W + 1) h1
      have h3 : ((ℓ.1 * (W + 1) + cPrev.1) * (W + 1) + idx.1) * (W + 1) + cnt.1 <
          (D + 1) * (W + 1) * (W + 1) * (W + 1) := by
        calc _ < _ + (W + 1) := Nat.add_lt_add_left cnt.2 _
          _ = (((ℓ.1 * (W + 1) + cPrev.1) * (W + 1) + idx.1) + 1) * (W + 1) := by ring
          _ ≤ ((D + 1) * (W + 1) * (W + 1)) * (W + 1) := Nat.mul_le_mul_right (W + 1) h2
      let b2 := (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1)
      let off := ((ℓ.1 * (W + 1) + cPrev.1) * (W + 1) + idx.1) * (W + 1) + cnt.1
      have hn0 : ¬(b2 + off < (D + 1) * W) := by dsimp [b2]; omega
      have hn1 : ¬(b2 + off < (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1)) := by
        dsimp [b2]; omega
      have hn2 : ¬(b2 + off < b2) := by omega
      have hl3 : b2 + off < b2 + (D + 1) * (W + 1) * (W + 1) * (W + 1) := by omega
      simp only [b2, off] at hn0 hn1 hn2 hl3
      simp only [hn0, hn1, hn2, hl3, ↓reduceDIte, Nat.add_sub_cancel_left]
      have dq1 := div_mul_add_eq (a := (ℓ.1 * (W + 1) + cPrev.1) * (W + 1) + idx.1) cnt.2
      have mcnt := mod_mul_add_eq (a := (ℓ.1 * (W + 1) + cPrev.1) * (W + 1) + idx.1) cnt.2
      have dq2 := div_mul_add_eq (a := ℓ.1 * (W + 1) + cPrev.1) idx.2
      have midx := mod_mul_add_eq (a := ℓ.1 * (W + 1) + cPrev.1) idx.2
      have dℓ := div_mul_add_eq (a := ℓ.1) cPrev.2
      have mcp := mod_mul_add_eq (a := ℓ.1) cPrev.2
      congr 1
      · ext; dsimp only; rw [dq1, dq2, dℓ]
      · ext; dsimp only; rw [dq1, dq2, mcp]
      · ext; dsimp only; rw [dq1, midx]
      · ext; exact mcnt
  | hasCount ℓ c =>
      unfold decCompItem encCompItem
      have h1 : ℓ.1 * (W + 1) + c.1 < (D + 1) * (W + 1) := by
        calc _ < ℓ.1 * (W + 1) + (W + 1) := Nat.add_lt_add_left c.2 _
          _ = (ℓ.1 + 1) * (W + 1) := by ring
          _ ≤ (D + 1) * (W + 1) := Nat.mul_le_mul_right (W + 1) ℓ.2
      let b3 := (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) +
        (D + 1) * W * (W + 1) + (D + 1) * (W + 1) * (W + 1) * (W + 1)
      let off := ℓ.1 * (W + 1) + c.1
      have hn0 : ¬(b3 + off < (D + 1) * W) := by dsimp [b3]; omega
      have hn1 : ¬(b3 + off < (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1)) := by
        dsimp [b3]; omega
      have hn2 : ¬(b3 + off < (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) +
          (D + 1) * W * (W + 1)) := by dsimp [b3]; omega
      have hn3 : ¬(b3 + off < b3) := by omega
      have hl4 : b3 + off < b3 + (D + 1) * (W + 1) := by omega
      simp only [b3, off] at hn0 hn1 hn2 hn3 hl4
      simp only [hn0, hn1, hn2, hn3, hl4, ↓reduceDIte, Nat.add_sub_cancel_left]
      congr 1 <;> ext
      · exact div_mul_add_eq c.2
      · exact mod_mul_add_eq c.2
  | compAccept =>
      unfold decCompItem encCompItem compNumItems
      have hn0 : ¬((D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) +
          (D + 1) * (W + 1) * (W + 1) * (W + 1) + (D + 1) * (W + 1) + 1 - 1 < (D + 1) * W) := by
        omega
      have hn1 : ¬((D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) +
          (D + 1) * (W + 1) * (W + 1) * (W + 1) + (D + 1) * (W + 1) + 1 - 1 <
          (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1)) := by omega
      have hn2 : ¬((D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) +
          (D + 1) * (W + 1) * (W + 1) * (W + 1) + (D + 1) * (W + 1) + 1 - 1 <
          (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1)) := by omega
      have hn3 : ¬((D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) +
          (D + 1) * (W + 1) * (W + 1) * (W + 1) + (D + 1) * (W + 1) + 1 - 1 <
          (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) +
          (D + 1) * (W + 1) * (W + 1) * (W + 1)) := by omega
      have hn4 : ¬((D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) +
          (D + 1) * (W + 1) * (W + 1) * (W + 1) + (D + 1) * (W + 1) + 1 - 1 <
          (D + 1) * W + (D + 1) * 2 * W * (W + 1) * (W + 1) + (D + 1) * W * (W + 1) +
          (D + 1) * (W + 1) * (W + 1) * (W + 1) + (D + 1) * (W + 1)) := by omega
      simp only [hn0, hn1, hn2, hn3, hn4, ↓reduceDIte]

/-- Filter predicate used by `enumTrue`:
- `mode = false`: gate `h ≠ target` (avoiding a single gate at layer `ℓ`),
- `mode = true`: gate `h ∉ C.orInputs ℓ target` (avoiding all inputs of `OR` gate `target` at
  layer `ℓ + 1`). -/
def enumAllowed {n : Nat} (C : SACCircuit n) (ℓ : Fin (C.depth + 1)) (mode : Bool)
    (target : Fin C.maxWidth) (h : Fin (C.width ℓ)) : Bool :=
  if mode = false then
    decide (h.1 ≠ target.1)
  else
    if hℓ : ℓ.1 < C.depth then
      let ℓd : Fin C.depth := ⟨ℓ.1, hℓ⟩
      if ht : target.1 < C.width ℓd.succ then
        if hh : h.1 < C.width ℓd.castSucc then
          !(C.orInputs ℓd ⟨target.1, ht⟩).contains ⟨h.1, hh⟩
        else false
      else false
    else false

/-- Base literal rules for `compSystem C`. Only layer-`0` `pos` and `negAt` read input literals
(and their layer-`0` negations); `enumTrue`/`scanCount` initialization are `const true`. -/
def compBaseLit {n : Nat} (C : SACCircuit n) : CompItem C.depth C.maxWidth → SACBase n
  | .pos ℓ g =>
      if h : ℓ.1 = 0 ∧ g.1 < C.width 0 then C.base ⟨g.1, h.2⟩ else .const false
  | .enumTrue _ _ _ idx cnt =>
      if idx.1 = 0 ∧ cnt.1 = 0 then .const true else .const false
  | .negAt ℓ g _ =>
      if h : ℓ.1 = 0 ∧ g.1 < C.width 0 then negBase (C.base ⟨g.1, h.2⟩) else .const false
  | .scanCount _ _ idx cnt =>
      if idx.1 = 0 ∧ cnt.1 = 0 then .const true else .const false
  | .hasCount _ _ => .const false
  | .compAccept => .const false

/-- Unary derivation rules for `compSystem C` (100% independent of the input `x`). -/
def compUnary {n : Nat} (C : SACCircuit n) :
    CompItem C.depth C.maxWidth → CompItem C.depth C.maxWidth → Bool
  | .pos ℓv gv, .pos ℓu gu =>
      if h : ℓu.1 < C.depth ∧ ℓv.1 = ℓu.1 + 1 then
        let ℓ : Fin C.depth := ⟨ℓu.1, h.1⟩
        if C.kind ℓ = .orLayer then
          if hgv : gv.1 < C.width ℓ.succ then
            if hgu : gu.1 < C.width ℓ.castSucc then
              (C.orInputs ℓ ⟨gv.1, hgv⟩).contains ⟨gu.1, hgu⟩
            else false
          else false
        else false
      else false
  | .enumTrue ℓ m t idx cnt, .enumTrue ℓ' m' t' idx' cnt' =>
      decide (ℓ = ℓ' ∧ m = m' ∧ t = t' ∧ idx.1 = idx'.1 + 1 ∧ idx'.1 < C.width ℓ ∧ cnt = cnt')
  | .negAt ℓv gv cPrev, .enumTrue ℓu m t idx cnt =>
      if h : ℓu.1 < C.depth ∧ ℓv.1 = ℓu.1 + 1 then
        let ℓ : Fin C.depth := ⟨ℓu.1, h.1⟩
        if hgv : gv.1 < C.width ℓ.succ then
          match C.kind ℓ with
          | .orLayer =>
              decide (m = true ∧ t = gv ∧ idx.1 = C.width ℓu ∧ cnt = cPrev)
          | .andLayer =>
              let (l, r) := C.andInputs ℓ ⟨gv.1, hgv⟩
              decide (m = false ∧ (t.1 = l.1 ∨ t.1 = r.1) ∧ idx.1 = C.width ℓu ∧ cnt = cPrev)
        else false
      else false
  | .hasCount ℓ c, .scanCount ℓ' cPrev idx cnt =>
      decide (ℓ.1 = 0 ∧ ℓ' = ℓ ∧ cPrev.1 = 0 ∧ idx.1 = C.width ℓ ∧ cnt = c)
  | _, _ => false

/-- Binary derivation rules for `compSystem C` (100% independent of the input `x`). -/
def compBinary {n : Nat} (C : SACCircuit n) :
    CompItem C.depth C.maxWidth → CompItem C.depth C.maxWidth → CompItem C.depth C.maxWidth → Bool
  | .pos ℓv gv, .pos ℓ₁ g₁, .pos ℓ₂ g₂ =>
      if h : ℓ₁.1 < C.depth ∧ ℓv.1 = ℓ₁.1 + 1 ∧ ℓ₂ = ℓ₁ then
        let ℓ : Fin C.depth := ⟨ℓ₁.1, h.1⟩
        if C.kind ℓ = .andLayer then
          if hgv : gv.1 < C.width ℓ.succ then
            let (l, r) := C.andInputs ℓ ⟨gv.1, hgv⟩
            decide (g₁.1 = l.1 ∧ g₂.1 = r.1)
          else false
        else false
      else false
  | .enumTrue ℓ m t idx cnt, .enumTrue ℓ' m' t' idx' cnt', .pos ℓp gp =>
      if h : idx'.1 < C.width ℓ then
        decide (ℓ = ℓ' ∧ m = m' ∧ t = t' ∧ ℓp = ℓ ∧
          idx.1 = idx'.1 + 1 ∧ cnt.1 = cnt'.1 + 1 ∧ gp.1 = idx'.1 ∧
          enumAllowed C ℓ m t ⟨idx'.1, h⟩ = true)
      else false
  | .scanCount ℓ cPrev idx cnt, .scanCount ℓ' cPrev' idx' cnt', .pos ℓp gp =>
      decide (ℓ = ℓ' ∧ cPrev = cPrev' ∧ ℓp = ℓ ∧ idx'.1 < C.width ℓ ∧
        idx.1 = idx'.1 + 1 ∧ cnt.1 = cnt'.1 + 1 ∧ gp.1 = idx'.1)
  | .scanCount ℓ cPrev idx cnt, .scanCount ℓ' cPrev' idx' cnt', .negAt ℓn gn cPrevN =>
      decide (ℓ = ℓ' ∧ cPrev = cPrev' ∧ ℓn = ℓ ∧ cPrevN = cPrev ∧ idx'.1 < C.width ℓ ∧
        idx.1 = idx'.1 + 1 ∧ cnt = cnt' ∧ gn.1 = idx'.1)
  | .hasCount ℓ c, .hasCount ℓp cPrev, .scanCount ℓs cPrev' idx cnt =>
      decide (ℓ.1 = ℓp.1 + 1 ∧ ℓs = ℓ ∧ cPrev' = cPrev ∧ idx.1 = C.width ℓ ∧ cnt = c)
  | .compAccept, .hasCount ℓ c, .enumTrue ℓ' m t idx cnt =>
      decide (ℓ = Fin.last C.depth ∧ ℓ' = Fin.last C.depth ∧ m = false ∧
        t.1 = C.output.1 ∧ idx.1 = C.width (Fin.last C.depth) ∧ cnt = c)
  | _, _, _ => false

/-- The BCDRT89 inductive-counting complementation `InputSurfaceSystem n` for any layered
`SACCircuit n`. -/
def compSystem {n : Nat} (C : SACCircuit n) : InputSurfaceSystem n where
  numItems := compNumItems C.depth C.maxWidth
  items_pos := compNumItems_pos C.depth C.maxWidth
  baseLit := fun v => compBaseLit C (decCompItem C.maxWidth_pos v)
  unary := fun v u => compUnary C (decCompItem C.maxWidth_pos v) (decCompItem C.maxWidth_pos u)
  binary := fun v u₁ u₂ =>
    compBinary C (decCompItem C.maxWidth_pos v)
      (decCompItem C.maxWidth_pos u₁) (decCompItem C.maxWidth_pos u₂)
  target := encCompItem C.maxWidth_pos .compAccept

/-- Semantic soundness invariant satisfied by every derivable item in `compSystem C` at input `x`. -/
def CompSoundInv {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    CompItem C.depth C.maxWidth → Prop
  | .pos ℓ g => ∃ hg : g.1 < C.width ℓ, evalLayer C x ℓ ⟨g.1, hg⟩ = true
  | .enumTrue ℓ m t idx cnt =>
      idx.1 ≤ C.width ℓ ∧ cnt.1 ≤ prefixTrueFilter C x ℓ (enumAllowed C ℓ m t) idx.1
  | .negAt ℓ g cPrev =>
      ∃ hg : g.1 < C.width ℓ,
        (∀ (k : Nat) (hk : k < C.depth), ℓ.1 = k + 1 →
          cPrev.1 = layerTrueCount C x ⟨k, Nat.lt_succ_of_lt hk⟩) →
        evalLayer C x ℓ ⟨g.1, hg⟩ = false
  | .scanCount ℓ cPrev idx cnt =>
      idx.1 ≤ C.width ℓ ∧
        ((∀ (k : Nat) (hk : k < C.depth), ℓ.1 = k + 1 →
            cPrev.1 = layerTrueCount C x ⟨k, Nat.lt_succ_of_lt hk⟩) →
          cnt.1 = prefixTrueCount C x ℓ idx.1)
  | .hasCount ℓ c => c.1 = layerTrueCount C x ℓ
  | .compAccept => evalSAC C x = false

/-- **Unbounded Soundness of `compSystem`:** Every finite derivation tree (of arbitrary size) in
`(compSystem C).atInput x` satisfies `CompSoundInv`. -/
theorem compSystem_sound_inv {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    ∀ {v : Fin (compNumItems C.depth C.maxWidth)} (_t : DerivTree ((compSystem C).atInput x) v),
      CompSoundInv C x (decCompItem C.maxWidth_pos v) := by
  intro v t
  induction t with
  | leaf v hb =>
      change evalBase x (compBaseLit C (decCompItem C.maxWidth_pos v)) = true at hb
      cases hit : decCompItem C.maxWidth_pos v with
      | pos ℓ g =>
          rw [hit] at hb; dsimp only [compBaseLit] at hb
          split_ifs at hb with hc
          · have hℓ0 : ℓ = 0 := Fin.ext hc.1
            subst hℓ0
            exact ⟨hc.2, hb⟩
          · simp [evalBase] at hb
      | enumTrue ℓ m t idx cnt =>
          rw [hit] at hb; dsimp only [compBaseLit] at hb
          split_ifs at hb with hc
          · simp [CompSoundInv, hc.1, hc.2]
          · simp [evalBase] at hb
      | negAt ℓ g cPrev =>
          rw [hit] at hb; dsimp only [compBaseLit] at hb
          split_ifs at hb with hc
          · have hℓ0 : ℓ = 0 := Fin.ext hc.1
            subst hℓ0
            refine ⟨hc.2, fun _ => ?_⟩
            rw [evalBase_negBase] at hb
            simpa using hb
          · simp [evalBase] at hb
      | scanCount ℓ cPrev idx cnt =>
          rw [hit] at hb; dsimp only [compBaseLit] at hb
          split_ifs at hb with hc
          · simp [CompSoundInv, hc.1, hc.2]
          · simp [evalBase] at hb
      | hasCount ℓ c =>
          rw [hit] at hb; simp [compBaseLit, evalBase] at hb
      | compAccept =>
          rw [hit] at hb; simp [compBaseLit, evalBase] at hb
  | unary v u hu _ ih =>
      change compUnary C (decCompItem C.maxWidth_pos v) (decCompItem C.maxWidth_pos u) = true at hu
      cases hv : decCompItem C.maxWidth_pos v <;> cases hu' : decCompItem C.maxWidth_pos u
      all_goals rw [hv, hu'] at hu; try (simp [compUnary] at hu; done)
      · -- `pos` ← `pos` (`orLayer`)
        rw [hu'] at ih
        dsimp only [compUnary] at hu
        split_ifs at hu with hc hkind hgv hgu'
        · have hstep : ∀ (ℓ : Fin C.depth) (ℓv ℓu : Fin (C.depth + 1)) (gv gu : Fin C.maxWidth),
              ℓ.succ = ℓv → ℓ.castSucc = ℓu → C.kind ℓ = .orLayer →
              ∀ (hgv : gv.1 < C.width ℓ.succ) (hgu' : gu.1 < C.width ℓ.castSucc),
                (C.orInputs ℓ ⟨gv.1, hgv⟩).contains ⟨gu.1, hgu'⟩ = true →
                (∃ hgu : gu.1 < C.width ℓu, evalLayer C x ℓu ⟨gu.1, hgu⟩ = true) →
                ∃ hgv' : gv.1 < C.width ℓv, evalLayer C x ℓv ⟨gv.1, hgv'⟩ = true := by
            rintro ℓ _ _ gv gu rfl rfl hk hgv0 hgu0 hmem ⟨_, hvalU⟩
            refine ⟨hgv0, ?_⟩
            rw [evalLayer_succ_or C x ℓ hk, List.any_eq_true]
            exact ⟨⟨gu.1, hgu0⟩, by simpa [List.contains_iff_mem] using hmem, hvalU⟩
          exact hstep ⟨_, hc.1⟩ _ _ _ _ (Fin.ext hc.2.symm) (Fin.ext rfl) hkind hgv hgu' hu ih
      · -- `enumTrue` ← `enumTrue` (skip gate)
        rw [hu'] at ih
        simp only [compUnary, decide_eq_true_eq] at hu
        rcases hu with ⟨rfl, rfl, rfl, hidx, hlt, rfl⟩
        refine ⟨by omega, ?_⟩
        rw [hidx, prefixTrueFilter_succ C x _ _ _ hlt]
        have h1 := ih.2
        split_ifs <;> omega
      · -- `negAt` ← `enumTrue`
        rw [hu'] at ih
        dsimp only [compUnary] at hu
        split_ifs at hu with hc hgv
        · have hstep : ∀ (ℓ : Fin C.depth) (ℓv ℓu : Fin (C.depth + 1)) (gv : Fin C.maxWidth)
              (cPrev : Fin (C.maxWidth + 1)) (m : Bool) (t : Fin C.maxWidth)
              (idx cnt : Fin (C.maxWidth + 1)),
              ℓ.succ = ℓv → ℓ.castSucc = ℓu → ∀ (hgv : gv.1 < C.width ℓ.succ),
              (match C.kind ℓ with
                | .orLayer =>
                    decide (m = true ∧ t = gv ∧ idx.1 = C.width ℓ.castSucc ∧ cnt = cPrev)
                | .andLayer =>
                    decide (m = false ∧
                      (t.1 = (C.andInputs ℓ ⟨gv.1, hgv⟩).1.1 ∨
                        t.1 = (C.andInputs ℓ ⟨gv.1, hgv⟩).2.1) ∧
                      idx.1 = C.width ℓ.castSucc ∧ cnt = cPrev)) = true →
              (idx.1 ≤ C.width ℓu ∧
                cnt.1 ≤ prefixTrueFilter C x ℓu (enumAllowed C ℓu m t) idx.1) →
              ∃ hgv' : gv.1 < C.width ℓv,
                (∀ (k : Nat) (hk : k < C.depth), ℓv.1 = k + 1 →
                  cPrev.1 = layerTrueCount C x ⟨k, Nat.lt_succ_of_lt hk⟩) →
                evalLayer C x ℓv ⟨gv.1, hgv'⟩ = false := by
            rintro ℓ _ _ gv cPrev m t idx cnt rfl rfl hgv0 hu0 ⟨_, hcnt0⟩
            refine ⟨hgv0, fun hprev => ?_⟩
            have hcPrev : cPrev.1 = layerTrueCount C x ℓ.castSucc := hprev ℓ.1 ℓ.2 rfl
            cases hkind : C.kind ℓ with
            | orLayer =>
                rw [hkind] at hu0
                simp only [decide_eq_true_eq] at hu0
                rcases hu0 with ⟨rfl, rfl, hidx, rfl⟩
                rw [hidx, prefixTrueFilter_full, hcPrev] at hcnt0
                have hfiltEq : layerTrueCountFilter C x ℓ.castSucc
                    (enumAllowed C ℓ.castSucc true t) =
                    layerTrueCountFilter C x ℓ.castSucc
                      (fun h => !(C.orInputs ℓ ⟨t.1, hgv0⟩).contains h) := by
                  unfold layerTrueCountFilter; congr 1; ext h
                  simp [enumAllowed, ℓ.2, hgv0]
                rw [hfiltEq] at hcnt0
                exact (exact_positive_complementation_or C x ℓ hkind ⟨t.1, hgv0⟩).mpr hcnt0
            | andLayer =>
                rw [hkind] at hu0
                simp only [decide_eq_true_eq] at hu0
                rcases hu0 with ⟨rfl, hlr, hidx, rfl⟩
                rw [hidx, prefixTrueFilter_full, hcPrev] at hcnt0
                apply (exact_positive_complementation_and C x ℓ hkind ⟨gv.1, hgv0⟩).mpr
                rcases hlr with hl | hr
                · left
                  have hfiltEq : layerTrueCountFilter C x ℓ.castSucc
                      (enumAllowed C ℓ.castSucc false t) =
                      layerTrueCountFilter C x ℓ.castSucc
                        (fun h => decide (h ≠ (C.andInputs ℓ ⟨gv.1, hgv0⟩).1)) := by
                    unfold layerTrueCountFilter; congr 1; ext h
                    simp [enumAllowed, hl, Fin.ext_iff]
                  rwa [hfiltEq] at hcnt0
                · right
                  have hfiltEq : layerTrueCountFilter C x ℓ.castSucc
                      (enumAllowed C ℓ.castSucc false t) =
                      layerTrueCountFilter C x ℓ.castSucc
                        (fun h => decide (h ≠ (C.andInputs ℓ ⟨gv.1, hgv0⟩).2)) := by
                    unfold layerTrueCountFilter; congr 1; ext h
                    simp [enumAllowed, hr, Fin.ext_iff]
                  rwa [hfiltEq] at hcnt0
          exact hstep ⟨_, hc.1⟩ _ _ _ _ _ _ _ _ (Fin.ext hc.2.symm) (Fin.ext rfl) hgv hu ih
      · -- `hasCount 0` ← `scanCount 0`
        rw [hu'] at ih
        simp only [compUnary, decide_eq_true_eq] at hu
        rcases hu with ⟨h0, rfl, _, hidx, rfl⟩
        have hEq := ih.2 (fun k hk h => by omega)
        rw [hidx, prefixTrueCount_full] at hEq
        exact hEq
  | binary v u₁ u₂ hb _ _ ih₁ ih₂ =>
      change compBinary C (decCompItem C.maxWidth_pos v)
        (decCompItem C.maxWidth_pos u₁) (decCompItem C.maxWidth_pos u₂) = true at hb
      cases hv : decCompItem C.maxWidth_pos v <;>
        cases hu₁ : decCompItem C.maxWidth_pos u₁ <;>
        cases hu₂ : decCompItem C.maxWidth_pos u₂
      all_goals rw [hv, hu₁, hu₂] at hb; try (simp [compBinary] at hb; done)
      · -- `pos` ← `pos`, `pos` (`andLayer`)
        rw [hu₁] at ih₁; rw [hu₂] at ih₂
        dsimp only [compBinary] at hb
        split_ifs at hb with hc hkind hgv
        · simp only [decide_eq_true_eq] at hb
          have hstep : ∀ (ℓ : Fin C.depth) (ℓv ℓ₁ ℓ₂ : Fin (C.depth + 1)) (gv g₁ g₂ : Fin C.maxWidth),
              ℓ.succ = ℓv → ℓ.castSucc = ℓ₁ → ℓ.castSucc = ℓ₂ → C.kind ℓ = .andLayer →
              ∀ (hgv : gv.1 < C.width ℓ.succ),
                (g₁.1 = (C.andInputs ℓ ⟨gv.1, hgv⟩).1.1 ∧ g₂.1 = (C.andInputs ℓ ⟨gv.1, hgv⟩).2.1) →
                (∃ hg₁ : g₁.1 < C.width ℓ₁, evalLayer C x ℓ₁ ⟨g₁.1, hg₁⟩ = true) →
                (∃ hg₂ : g₂.1 < C.width ℓ₂, evalLayer C x ℓ₂ ⟨g₂.1, hg₂⟩ = true) →
                ∃ hgv' : gv.1 < C.width ℓv, evalLayer C x ℓv ⟨gv.1, hgv'⟩ = true := by
            rintro ℓ _ _ _ gv g₁ g₂ rfl rfl rfl hk hgv0 ⟨h1, h2⟩ ⟨hg₁, hv₁⟩ ⟨hg₂, hv₂⟩
            refine ⟨hgv0, ?_⟩
            rw [evalLayer_succ_and C x ℓ hk, Bool.and_eq_true]
            have hL : (C.andInputs ℓ ⟨gv.1, hgv0⟩).1 = ⟨g₁.1, hg₁⟩ := Fin.ext h1.symm
            have hR : (C.andInputs ℓ ⟨gv.1, hgv0⟩).2 = ⟨g₂.1, hg₂⟩ := Fin.ext h2.symm
            rw [hL, hR]; exact ⟨hv₁, hv₂⟩
          exact hstep ⟨_, hc.1⟩ _ _ _ _ _ _ (Fin.ext hc.2.1.symm) (Fin.ext rfl)
            (Fin.ext (congrArg Fin.val hc.2.2).symm) hkind hgv hb ih₁ ih₂
      · -- `enumTrue` ← `enumTrue`, `pos` (take gate)
        rw [hu₁] at ih₁; rw [hu₂] at ih₂
        dsimp only [compBinary] at hb
        split_ifs at hb with hlt
        · simp only [decide_eq_true_eq] at hb
          rcases hb with ⟨rfl, rfl, rfl, rfl, hidx, hcnt, hgp, hallow⟩
          obtain ⟨hgpW, hvalP⟩ := ih₂
          refine ⟨by omega, ?_⟩
          rw [hidx, prefixTrueFilter_succ C x _ _ _ hlt]
          have hfin : (⟨_, hgpW⟩ : Fin (C.width _)) = ⟨_, hlt⟩ := Fin.ext hgp
          rw [hfin] at hvalP
          have hboth : evalLayer C x _ ⟨_, hlt⟩ = true ∧
              enumAllowed C _ _ _ ⟨_, hlt⟩ = true := ⟨hvalP, hallow⟩
          simp only [hboth, and_self, ↓reduceIte]
          have h1 := ih₁.2
          omega
      · -- `scanCount` ← `scanCount`, `pos` (true gate)
        rw [hu₁] at ih₁; rw [hu₂] at ih₂
        simp only [compBinary, decide_eq_true_eq] at hb
        rcases hb with ⟨rfl, rfl, rfl, hlt, hidx, hcnt, hgp⟩
        obtain ⟨hgpW, hvalP⟩ := ih₂
        refine ⟨by omega, fun hprev => ?_⟩
        rw [hidx, prefixTrueCount_succ C x _ _ hlt]
        have hfin : (⟨_, hgpW⟩ : Fin (C.width _)) = ⟨_, hlt⟩ := Fin.ext hgp
        rw [hfin] at hvalP
        simp only [hvalP, ↓reduceIte]
        have h1 := ih₁.2 hprev
        omega
      · -- `scanCount` ← `scanCount`, `negAt` (false gate)
        rw [hu₁] at ih₁; rw [hu₂] at ih₂
        simp only [compBinary, decide_eq_true_eq] at hb
        rcases hb with ⟨rfl, rfl, rfl, rfl, hlt, hidx, rfl, hgn⟩
        obtain ⟨hgnW, hvalN⟩ := ih₂
        refine ⟨by omega, fun hprev => ?_⟩
        rw [hidx, prefixTrueCount_succ C x _ _ hlt]
        have hfalse := hvalN hprev
        have hfin : (⟨_, hgnW⟩ : Fin (C.width _)) = ⟨_, hlt⟩ := Fin.ext hgn
        rw [hfin] at hfalse
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih₁.2 hprev
      · -- `hasCount (k+1)` ← `hasCount k`, `scanCount (k+1)`
        rw [hu₁] at ih₁; rw [hu₂] at ih₂
        simp only [compBinary, decide_eq_true_eq] at hb
        rcases hb with ⟨hsucc, rfl, rfl, hidx, rfl⟩
        have hEq := ih₂.2 (fun k hk heq => by
          dsimp only [CompSoundInv] at ih₁
          rw [ih₁]; congr 1; ext; dsimp only; omega)
        rw [hidx, prefixTrueCount_full] at hEq
        exact hEq
      · -- `compAccept` ← `hasCount D`, `enumTrue D false output`
        rw [hu₁] at ih₁; rw [hu₂] at ih₂
        simp only [compBinary, decide_eq_true_eq] at hb
        rcases hb with ⟨rfl, rfl, rfl, hout, hidx, rfl⟩
        have hcnt := ih₂.2
        rw [hidx, prefixTrueFilter_full] at hcnt
        have hcD : _ = layerTrueCount C x (Fin.last C.depth) := ih₁
        rw [hcD] at hcnt
        have hcnt' : layerTrueCount C x (Fin.last C.depth) ≤
            layerTrueCountFilter C x (Fin.last C.depth) (fun h => decide (h ≠ C.output)) := by
          refine le_trans hcnt (le_of_eq ?_)
          unfold layerTrueCountFilter; congr 1; ext h
          simp [enumAllowed, hout, Fin.ext_iff]
        exact (exact_positive_complementation_single C x (Fin.last C.depth) C.output).mpr hcnt'

/-- **Soundness Corollary:** If `(compSystem C).target` has any derivation tree on input `x`, then
`evalSAC C x = false`. -/
theorem compSystem_sound {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (h : Derivable ((compSystem C).atInput x) (compSystem C).target) :
    evalSAC C x = false := by
  obtain ⟨t⟩ := h
  have hinv := compSystem_sound_inv C x t
  change CompSoundInv C x (decCompItem C.maxWidth_pos (encCompItem C.maxWidth_pos .compAccept)) at hinv
  rw [decCompItem_encCompItem] at hinv
  exact hinv

/-- Explicit polynomial-in-`W, 2^D` proof-tree size bound for `compSystem C`. -/
def compTreeBound {n : Nat} (C : SACCircuit n) : Nat :=
  (C.depth + 2) * (C.maxWidth + 2) ^ 2 * (2 ^ (C.depth + 1) + 2)

/-- Helper: positive gate derivations in `compSystem C` have tree size `≤ 2^(ℓ + 1) - 1`. -/
theorem compSystem_complete_pos {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ C.depth) (g : Fin (C.width ⟨k, Nat.lt_succ_of_le hk⟩)),
      evalLayer C x ⟨k, Nat.lt_succ_of_le hk⟩ g = true →
      let gW : Fin C.maxWidth := ⟨g.1, Nat.lt_of_lt_of_le g.2 (C.width_le_maxWidth _)⟩
      DerivableWithin ((compSystem C).atInput x) (2 ^ (k + 1) - 1)
        (encCompItem C.maxWidth_pos (.pos ⟨k, Nat.lt_succ_of_le hk⟩ gW)) := by
  intro k
  induction k with
  | zero =>
      intro _ g hval
      let gW : Fin C.maxWidth := ⟨g.1, Nat.lt_of_lt_of_le g.2 (C.width_le_maxWidth 0)⟩
      have hb : ((compSystem C).atInput x).base (encCompItem C.maxWidth_pos (.pos 0 gW)) = true := by
        simp only [InputSurfaceSystem.atInput, compSystem, decCompItem_encCompItem, compBaseLit]
        have hc : (0 : Fin (C.depth + 1)).1 = 0 ∧ gW.1 < C.width 0 := ⟨rfl, g.2⟩
        rw [dite_eq_left_of_eq_true (eq_true hc)]
        exact hval
      exact ⟨.leaf _ hb, by simp [DerivTree.size]⟩
  | succ k ih =>
      intro hk g hval
      let ℓ : Fin C.depth := ⟨k, hk⟩
      let gW : Fin C.maxWidth := ⟨g.1, Nat.lt_of_lt_of_le g.2 (C.width_le_maxWidth ℓ.succ)⟩
      change evalLayer C x ℓ.succ g = true at hval
      cases hkind : C.kind ℓ with
      | orLayer =>
          rw [evalLayer_succ_or C x ℓ hkind g, List.any_eq_true] at hval
          obtain ⟨u, huMem, huVal⟩ := hval
          obtain ⟨t, htSize⟩ := ih (Nat.le_of_lt hk) u huVal
          let uW : Fin C.maxWidth := ⟨u.1, Nat.lt_of_lt_of_le u.2 (C.width_le_maxWidth ℓ.castSucc)⟩
          have hunary : ((compSystem C).atInput x).unary
              (encCompItem C.maxWidth_pos (.pos ℓ.succ gW))
              (encCompItem C.maxWidth_pos (.pos ℓ.castSucc uW)) = true := by
            dsimp only [InputSurfaceSystem.atInput, compSystem]
            rw [decCompItem_encCompItem, decCompItem_encCompItem]
            dsimp only [compUnary]
            have hc : ℓ.castSucc.1 < C.depth ∧ ℓ.succ.1 = ℓ.castSucc.1 + 1 := ⟨hk, rfl⟩
            have hℓeq : (⟨ℓ.castSucc.1, hc.1⟩ : Fin C.depth) = ℓ := Fin.ext rfl
            have hg2 : g.1 < C.width ℓ.succ := g.2
            rw [dite_eq_left_of_eq_true (eq_true hc)]
            dsimp only [gW, uW]
            simp only [hℓeq, hkind, ↓reduceIte, hg2, u.2, ↓reduceDIte]
            simpa [List.contains_iff_mem] using huMem
          refine ⟨.unary _ _ hunary t, ?_⟩
          simp only [DerivTree.size]
          have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
          have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
          omega
      | andLayer =>
          rw [evalLayer_succ_and C x ℓ hkind g, Bool.and_eq_true] at hval
          let l := (C.andInputs ℓ g).1
          let r := (C.andInputs ℓ g).2
          obtain ⟨t₁, ht₁⟩ := ih (Nat.le_of_lt hk) l hval.1
          obtain ⟨t₂, ht₂⟩ := ih (Nat.le_of_lt hk) r hval.2
          let lW : Fin C.maxWidth := ⟨l.1, Nat.lt_of_lt_of_le l.2 (C.width_le_maxWidth ℓ.castSucc)⟩
          let rW : Fin C.maxWidth := ⟨r.1, Nat.lt_of_lt_of_le r.2 (C.width_le_maxWidth ℓ.castSucc)⟩
          have hbin : ((compSystem C).atInput x).binary
              (encCompItem C.maxWidth_pos (.pos ℓ.succ gW))
              (encCompItem C.maxWidth_pos (.pos ℓ.castSucc lW))
              (encCompItem C.maxWidth_pos (.pos ℓ.castSucc rW)) = true := by
            dsimp only [InputSurfaceSystem.atInput, compSystem]
            rw [decCompItem_encCompItem, decCompItem_encCompItem, decCompItem_encCompItem]
            dsimp only [compBinary]
            have hc : ℓ.castSucc.1 < C.depth ∧ ℓ.succ.1 = ℓ.castSucc.1 + 1 ∧
                ℓ.castSucc = ℓ.castSucc := ⟨hk, rfl, rfl⟩
            have hℓeq : (⟨ℓ.castSucc.1, hc.1⟩ : Fin C.depth) = ℓ := Fin.ext rfl
            have hg2 : g.1 < C.width ℓ.succ := g.2
            rw [dite_eq_left_of_eq_true (eq_true hc)]
            dsimp only [gW]
            simp only [hℓeq, hkind, ↓reduceIte, hg2, ↓reduceDIte]
            simp [l, r, lW, rW]
          refine ⟨.binary _ _ _ hbin t₁ t₂, ?_⟩
          simp only [DerivTree.size]
          have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
          have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
          omega

/-- Helper: `enumTrue` derivations certifying exact prefix counts have tree size
`≤ 1 + idx * 2^(ℓ + 1)`. -/
theorem compSystem_complete_enumTrue {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (m : Bool) (t : Fin C.maxWidth) :
    ∀ (idx : Nat) (hidx : idx ≤ C.width ℓ),
      let cnt := prefixTrueFilter C x ℓ (enumAllowed C ℓ m t) idx
      have hidxW : idx < C.maxWidth + 1 := Nat.lt_succ_of_le (Nat.le_trans hidx (C.width_le_maxWidth ℓ))
      have hcntW : cnt < C.maxWidth + 1 := by
        have hle := prefixTrueFilter_le_idx C x ℓ (enumAllowed C ℓ m t) idx
        have _ := C.width_le_maxWidth ℓ
        omega
      DerivableWithin ((compSystem C).atInput x) (1 + idx * 2 ^ (ℓ.1 + 1))
        (encCompItem C.maxWidth_pos (.enumTrue ℓ m t ⟨idx, hidxW⟩ ⟨cnt, hcntW⟩)) := by
  intro idx
  induction idx with
  | zero =>
      intro _
      have hb : ((compSystem C).atInput x).base
          (encCompItem C.maxWidth_pos (.enumTrue ℓ m t ⟨0, Nat.succ_pos _⟩
            ⟨prefixTrueFilter C x ℓ (enumAllowed C ℓ m t) 0, by simp⟩)) = true := by
        simp [InputSurfaceSystem.atInput, compSystem, compBaseLit, evalBase]
      exact ⟨.leaf _ hb, by simp [DerivTree.size]⟩
  | succ idx ih =>
      intro hidx
      have hlt : idx < C.width ℓ := by omega
      have hidxLe : idx ≤ C.width ℓ := by omega
      obtain ⟨tPrev, htPrev⟩ := ih hidxLe
      let cPrev := prefixTrueFilter C x ℓ (enumAllowed C ℓ m t) idx
      have hstep := prefixTrueFilter_succ C x ℓ (enumAllowed C ℓ m t) idx hlt
      by_cases hcond : evalLayer C x ℓ ⟨idx, hlt⟩ = true ∧
          enumAllowed C ℓ m t ⟨idx, hlt⟩ = true
      · obtain ⟨tPos, htPos⟩ := compSystem_complete_pos C x ℓ.1 (Nat.le_of_lt_succ ℓ.2)
          ⟨idx, hlt⟩ hcond.1
        let idxW : Fin C.maxWidth := ⟨idx, Nat.lt_of_lt_of_le hlt (C.width_le_maxWidth ℓ)⟩
        have hcEq : prefixTrueFilter C x ℓ (enumAllowed C ℓ m t) (idx + 1) = cPrev + 1 := by
          rw [hstep]; simp [hcond, cPrev]
        have hbin : ((compSystem C).atInput x).binary
            (encCompItem C.maxWidth_pos (.enumTrue ℓ m t ⟨idx + 1, by
                have := C.width_le_maxWidth ℓ; omega⟩
              ⟨prefixTrueFilter C x ℓ (enumAllowed C ℓ m t) (idx + 1), by
                have := prefixTrueFilter_le_idx C x ℓ (enumAllowed C ℓ m t) (idx + 1)
                have := C.width_le_maxWidth ℓ; omega⟩))
            (encCompItem C.maxWidth_pos (.enumTrue ℓ m t ⟨idx, by
                have := C.width_le_maxWidth ℓ; omega⟩
              ⟨cPrev, by
                have := prefixTrueFilter_le_idx C x ℓ (enumAllowed C ℓ m t) idx
                have := C.width_le_maxWidth ℓ; omega⟩))
            (encCompItem C.maxWidth_pos (.pos ℓ idxW)) = true := by
          simp only [InputSurfaceSystem.atInput, compSystem, decCompItem_encCompItem, compBinary]
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          simp [hcEq, hcond.2, idxW]
        refine ⟨.binary _ _ _ hbin tPrev tPos, ?_⟩
        simp only [DerivTree.size]
        have hpos : 1 ≤ 2 ^ (ℓ.1 + 1) := Nat.one_le_pow _ _ (by decide)
        have hmul : (idx + 1) * 2 ^ (ℓ.1 + 1) = idx * 2 ^ (ℓ.1 + 1) + 2 ^ (ℓ.1 + 1) := by ring
        omega
      · have hcEq : prefixTrueFilter C x ℓ (enumAllowed C ℓ m t) (idx + 1) = cPrev := by
          rw [hstep]; simp [hcond, cPrev]
        have hunary : ((compSystem C).atInput x).unary
            (encCompItem C.maxWidth_pos (.enumTrue ℓ m t ⟨idx + 1, by
                have := C.width_le_maxWidth ℓ; omega⟩
              ⟨prefixTrueFilter C x ℓ (enumAllowed C ℓ m t) (idx + 1), by
                have := prefixTrueFilter_le_idx C x ℓ (enumAllowed C ℓ m t) (idx + 1)
                have := C.width_le_maxWidth ℓ; omega⟩))
            (encCompItem C.maxWidth_pos (.enumTrue ℓ m t ⟨idx, by
                have := C.width_le_maxWidth ℓ; omega⟩
              ⟨cPrev, by
                have := prefixTrueFilter_le_idx C x ℓ (enumAllowed C ℓ m t) idx
                have := C.width_le_maxWidth ℓ; omega⟩)) = true := by
          dsimp only [InputSurfaceSystem.atInput, compSystem]
          rw [decCompItem_encCompItem, decCompItem_encCompItem]
          simp [compUnary, hlt, hcEq]
        refine ⟨.unary _ _ hunary tPrev, ?_⟩
        simp only [DerivTree.size]
        have hpos : 1 ≤ 2 ^ (ℓ.1 + 1) := Nat.one_le_pow _ _ (by decide)
        have hmul : (idx + 1) * 2 ^ (ℓ.1 + 1) = idx * 2 ^ (ℓ.1 + 1) + 2 ^ (ℓ.1 + 1) := by ring
        omega

/-- Helper: `negAt ℓ g cPrev` is derivable (with tree size `≤ 2 + C.maxWidth * 2^ℓ`) whenever
`evalLayer C x ℓ g = false` and `cPrev = N_{ℓ-1}` (for `ℓ > 0`). -/
theorem compSystem_complete_negAt {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (g : Fin (C.width ℓ)) (cPrev : Fin (C.maxWidth + 1))
    (hprev : ∀ (k : Nat) (hk : k < C.depth), ℓ.1 = k + 1 →
      cPrev.1 = layerTrueCount C x ⟨k, Nat.lt_succ_of_lt hk⟩)
    (hfalse : evalLayer C x ℓ g = false) :
    let gW : Fin C.maxWidth := ⟨g.1, Nat.lt_of_lt_of_le g.2 (C.width_le_maxWidth ℓ)⟩
    DerivableWithin ((compSystem C).atInput x) (2 + C.maxWidth * 2 ^ (ℓ.1 + 1))
      (encCompItem C.maxWidth_pos (.negAt ℓ gW cPrev)) := by
  let gW : Fin C.maxWidth := ⟨g.1, Nat.lt_of_lt_of_le g.2 (C.width_le_maxWidth ℓ)⟩
  rcases ℓ with ⟨ℓv, hℓv⟩
  cases ℓv with
  | zero =>
      have hb : ((compSystem C).atInput x).base
          (encCompItem C.maxWidth_pos (.negAt 0 gW cPrev)) = true := by
        dsimp only [InputSurfaceSystem.atInput, compSystem]
        rw [decCompItem_encCompItem]
        dsimp only [compBaseLit]
        have hc : (0 : Fin (C.depth + 1)).1 = 0 ∧ gW.1 < C.width 0 := ⟨rfl, g.2⟩
        rw [dite_eq_left_of_eq_true (eq_true hc), evalBase_negBase]
        have hf0 : evalBase x (C.base ⟨gW.1, hc.2⟩) = false := by
          have hBaseEq : ∀ (ℓ' : Fin (C.depth + 1)) (h' : ℓ' = 0) (g' : Fin (C.width ℓ')),
              evalLayer C x ℓ' g' = false →
              evalBase x (C.base ⟨g'.1, h' ▸ g'.2⟩) = false := by
            rintro _ rfl g' hf; exact hf
          exact hBaseEq ⟨0, hℓv⟩ (Fin.ext rfl) g hfalse
        rw [hf0]; rfl
      exact ⟨.leaf _ hb, by simp [DerivTree.size]; omega⟩
  | succ k =>
      have hk : k < C.depth := Nat.lt_of_succ_lt_succ hℓv
      let ℓd : Fin C.depth := ⟨k, hk⟩
      have hcEq : cPrev.1 = layerTrueCount C x ℓd.castSucc := hprev k hk rfl
      change evalLayer C x ℓd.succ g = false at hfalse
      cases hkind : C.kind ℓd with
      | orLayer =>
          have hle := (exact_positive_complementation_or C x ℓd hkind g).mp hfalse
          have hfiltEq : layerTrueCountFilter C x ℓd.castSucc (enumAllowed C ℓd.castSucc true gW) =
              layerTrueCountFilter C x ℓd.castSucc (fun h => !(C.orInputs ℓd g).contains h) := by
            unfold layerTrueCountFilter; congr 1; ext h
            simp [enumAllowed, ℓd, hk, gW, g.2]
          have hfull : prefixTrueFilter C x ℓd.castSucc (enumAllowed C ℓd.castSucc true gW)
              (C.width ℓd.castSucc) = cPrev.1 := by
            rw [prefixTrueFilter_full, hfiltEq]
            have hle2 := layerTrueCountFilter_le C x ℓd.castSucc
              (fun h => !(C.orInputs ℓd g).contains h)
            omega
          obtain ⟨tE, htE⟩ := compSystem_complete_enumTrue C x ℓd.castSucc true gW
            (C.width ℓd.castSucc) (le_refl _)
          have hfinC : (⟨prefixTrueFilter C x ℓd.castSucc (enumAllowed C ℓd.castSucc true gW)
              (C.width ℓd.castSucc), by
              have := prefixTrueFilter_le_idx C x ℓd.castSucc (enumAllowed C ℓd.castSucc true gW)
                (C.width ℓd.castSucc)
              have := C.width_le_maxWidth ℓd.castSucc; omega⟩ : Fin (C.maxWidth + 1)) = cPrev :=
            Fin.ext hfull
          have hunary : ((compSystem C).atInput x).unary
              (encCompItem C.maxWidth_pos (.negAt ℓd.succ gW cPrev))
              (encCompItem C.maxWidth_pos (.enumTrue ℓd.castSucc true gW
                ⟨C.width ℓd.castSucc, Nat.lt_succ_of_le (C.width_le_maxWidth _)⟩
                ⟨prefixTrueFilter C x ℓd.castSucc (enumAllowed C ℓd.castSucc true gW)
                  (C.width ℓd.castSucc), by
                  have := prefixTrueFilter_le_idx C x ℓd.castSucc (enumAllowed C ℓd.castSucc true gW)
                    (C.width ℓd.castSucc)
                  have := C.width_le_maxWidth ℓd.castSucc; omega⟩)) = true := by
            dsimp only [InputSurfaceSystem.atInput, compSystem]
            rw [decCompItem_encCompItem, decCompItem_encCompItem]
            dsimp only [compUnary]
            have hc : ℓd.castSucc.1 < C.depth ∧ ℓd.succ.1 = ℓd.castSucc.1 + 1 := ⟨hk, rfl⟩
            have hℓeq : (⟨ℓd.castSucc.1, hc.1⟩ : Fin C.depth) = ℓd := Fin.ext rfl
            have hgw : gW.1 < C.width ℓd.succ := g.2
            rw [dite_eq_left_of_eq_true (eq_true hc)]
            simp only [hℓeq, hgw, ↓reduceDIte, hkind, hfinC]
            simp
          refine ⟨.unary _ _ hunary tE, ?_⟩
          simp only [DerivTree.size]
          have hW : C.width ℓd.castSucc ≤ C.maxWidth := C.width_le_maxWidth _
          have hpow : 2 ^ (k + 1) ≤ 2 ^ (k + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hmul : C.width ℓd.castSucc * 2 ^ (k + 1) ≤ C.maxWidth * 2 ^ (k + 1 + 1) :=
            Nat.mul_le_mul hW hpow
          have htE' : tE.size ≤ 1 + C.width ℓd.castSucc * 2 ^ (k + 1) := htE
          omega
      | andLayer =>
          have hdisj := (exact_positive_complementation_and C x ℓd hkind g).mp hfalse
          -- Both disjuncts are uniform via a helper over the chosen child `u ∈ {l, r}`.
          have hFromChild : ∀ u : Fin (C.width ℓd.castSucc),
              (u.1 = (C.andInputs ℓd g).1.1 ∨ u.1 = (C.andInputs ℓd g).2.1) →
              layerTrueCount C x ℓd.castSucc ≤
                layerTrueCountFilter C x ℓd.castSucc (fun h => decide (h ≠ u)) →
              DerivableWithin ((compSystem C).atInput x) (2 + C.maxWidth * 2 ^ (k + 1 + 1))
                (encCompItem C.maxWidth_pos (.negAt ℓd.succ gW cPrev)) := by
            intro u huEq hle
            let uW : Fin C.maxWidth := ⟨u.1, Nat.lt_of_lt_of_le u.2 (C.width_le_maxWidth _)⟩
            have hfiltEq : layerTrueCountFilter C x ℓd.castSucc (enumAllowed C ℓd.castSucc false uW) =
                layerTrueCountFilter C x ℓd.castSucc (fun h => decide (h ≠ u)) := by
              unfold layerTrueCountFilter; congr 1; ext h
              simp [enumAllowed, uW, Fin.ext_iff]
            have hfull : prefixTrueFilter C x ℓd.castSucc (enumAllowed C ℓd.castSucc false uW)
                (C.width ℓd.castSucc) = cPrev.1 := by
              rw [prefixTrueFilter_full, hfiltEq]
              have hle2 := layerTrueCountFilter_le C x ℓd.castSucc (fun h => decide (h ≠ u))
              omega
            obtain ⟨tE, htE⟩ := compSystem_complete_enumTrue C x ℓd.castSucc false uW
              (C.width ℓd.castSucc) (le_refl _)
            have hfinC : (⟨prefixTrueFilter C x ℓd.castSucc (enumAllowed C ℓd.castSucc false uW)
                (C.width ℓd.castSucc), by
                have := prefixTrueFilter_le_idx C x ℓd.castSucc (enumAllowed C ℓd.castSucc false uW)
                  (C.width ℓd.castSucc)
                have := C.width_le_maxWidth ℓd.castSucc; omega⟩ : Fin (C.maxWidth + 1)) = cPrev :=
              Fin.ext hfull
            have hunary : ((compSystem C).atInput x).unary
                (encCompItem C.maxWidth_pos (.negAt ℓd.succ gW cPrev))
                (encCompItem C.maxWidth_pos (.enumTrue ℓd.castSucc false uW
                  ⟨C.width ℓd.castSucc, Nat.lt_succ_of_le (C.width_le_maxWidth _)⟩
                  ⟨prefixTrueFilter C x ℓd.castSucc (enumAllowed C ℓd.castSucc false uW)
                    (C.width ℓd.castSucc), by
                    have := prefixTrueFilter_le_idx C x ℓd.castSucc
                      (enumAllowed C ℓd.castSucc false uW) (C.width ℓd.castSucc)
                    have := C.width_le_maxWidth ℓd.castSucc; omega⟩)) = true := by
              dsimp only [InputSurfaceSystem.atInput, compSystem]
              rw [decCompItem_encCompItem, decCompItem_encCompItem]
              dsimp only [compUnary]
              have hc : ℓd.castSucc.1 < C.depth ∧ ℓd.succ.1 = ℓd.castSucc.1 + 1 := ⟨hk, rfl⟩
              have hℓeq : (⟨ℓd.castSucc.1, hc.1⟩ : Fin C.depth) = ℓd := Fin.ext rfl
              have hgw : gW.1 < C.width ℓd.succ := g.2
              have hgeq : (⟨gW.1, hgw⟩ : Fin (C.width ℓd.succ)) = g := Fin.ext rfl
              rw [dite_eq_left_of_eq_true (eq_true hc)]
              simp only [hℓeq, hgw, ↓reduceDIte, hkind, hfinC, uW, hgeq]
              simp [huEq]
            refine ⟨.unary _ _ hunary tE, ?_⟩
            simp only [DerivTree.size]
            have hW : C.width ℓd.castSucc ≤ C.maxWidth := C.width_le_maxWidth _
            have hpow : 2 ^ (k + 1) ≤ 2 ^ (k + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have hmul : C.width ℓd.castSucc * 2 ^ (k + 1) ≤ C.maxWidth * 2 ^ (k + 1 + 1) :=
              Nat.mul_le_mul hW hpow
            have htE' : tE.size ≤ 1 + C.width ℓd.castSucc * 2 ^ (k + 1) := htE
            omega
          rcases hdisj with hl | hr
          · exact hFromChild (C.andInputs ℓd g).1 (Or.inl rfl) hl
          · exact hFromChild (C.andInputs ℓd g).2 (Or.inr rfl) hr

/-- Helper: `scanCount ℓ cPrev idx cnt` is derivable (with tree size
`≤ 1 + idx * (3 + C.maxWidth * 2^(ℓ + 1))`) when `cPrev = N_{ℓ-1}` and `cnt = prefixTrueCount`. -/
theorem compSystem_complete_scanCount {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (ℓ : Fin (C.depth + 1)) (cPrev : Fin (C.maxWidth + 1))
    (hprev : ∀ (k : Nat) (hk : k < C.depth), ℓ.1 = k + 1 →
      cPrev.1 = layerTrueCount C x ⟨k, Nat.lt_succ_of_lt hk⟩) :
    ∀ (idx : Nat) (hidx : idx ≤ C.width ℓ),
      let cnt := prefixTrueCount C x ℓ idx
      have hidxW : idx < C.maxWidth + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans hidx (C.width_le_maxWidth ℓ))
      have hcntW : cnt < C.maxWidth + 1 := by
        have h1 : cnt = prefixTrueFilter C x ℓ (fun _ => true) idx := by
          unfold cnt prefixTrueCount prefixTrueFilter; simp
        have h2 := prefixTrueFilter_le_idx C x ℓ (fun _ => true) idx
        have _ := C.width_le_maxWidth ℓ
        omega
      DerivableWithin ((compSystem C).atInput x) (1 + idx * (3 + C.maxWidth * 2 ^ (ℓ.1 + 1)))
        (encCompItem C.maxWidth_pos (.scanCount ℓ cPrev ⟨idx, hidxW⟩ ⟨cnt, hcntW⟩)) := by
  intro idx
  induction idx with
  | zero =>
      intro _
      have hb : ((compSystem C).atInput x).base
          (encCompItem C.maxWidth_pos (.scanCount ℓ cPrev ⟨0, Nat.succ_pos _⟩
            ⟨prefixTrueCount C x ℓ 0, by simp⟩)) = true := by
        simp [InputSurfaceSystem.atInput, compSystem, compBaseLit, evalBase]
      exact ⟨.leaf _ hb, by simp [DerivTree.size]⟩
  | succ idx ih =>
      intro hidx
      have hlt : idx < C.width ℓ := by omega
      obtain ⟨tPrev, htPrev⟩ := ih (by omega)
      let cOld := prefixTrueCount C x ℓ idx
      have hstep := prefixTrueCount_succ C x ℓ idx hlt
      let gW : Fin C.maxWidth := ⟨idx, Nat.lt_of_lt_of_le hlt (C.width_le_maxWidth ℓ)⟩
      cases hval : evalLayer C x ℓ ⟨idx, hlt⟩ with
      | true =>
          obtain ⟨tPos, htPos⟩ := compSystem_complete_pos C x ℓ.1 (Nat.le_of_lt_succ ℓ.2)
            ⟨idx, hlt⟩ hval
          have hcEq : prefixTrueCount C x ℓ (idx + 1) = cOld + 1 := by
            rw [hstep, hval]; simp [cOld]
          have hbin : ((compSystem C).atInput x).binary
              (encCompItem C.maxWidth_pos (.scanCount ℓ cPrev ⟨idx + 1, by
                  have := C.width_le_maxWidth ℓ; omega⟩
                ⟨prefixTrueCount C x ℓ (idx + 1), by
                  have h1 : prefixTrueCount C x ℓ (idx + 1) =
                      prefixTrueFilter C x ℓ (fun _ => true) (idx + 1) := by
                    unfold prefixTrueCount prefixTrueFilter; simp
                  have := prefixTrueFilter_le_idx C x ℓ (fun _ => true) (idx + 1)
                  have := C.width_le_maxWidth ℓ; omega⟩))
              (encCompItem C.maxWidth_pos (.scanCount ℓ cPrev ⟨idx, by
                  have := C.width_le_maxWidth ℓ; omega⟩
                ⟨cOld, by
                  have h1 : cOld = prefixTrueFilter C x ℓ (fun _ => true) idx := by
                    unfold cOld prefixTrueCount prefixTrueFilter; simp
                  have := prefixTrueFilter_le_idx C x ℓ (fun _ => true) idx
                  have := C.width_le_maxWidth ℓ; omega⟩))
              (encCompItem C.maxWidth_pos (.pos ℓ gW)) = true := by
            simp [InputSurfaceSystem.atInput, compSystem, compBinary, hlt, hcEq, gW]
          refine ⟨.binary _ _ _ hbin tPrev tPos, ?_⟩
          simp only [DerivTree.size]
          have hWpos : 1 ≤ C.maxWidth := C.maxWidth_pos
          have hle1 : 2 ^ (ℓ.1 + 1) ≤ C.maxWidth * 2 ^ (ℓ.1 + 1) :=
            Nat.le_mul_of_pos_left _ hWpos
          have hmul : (idx + 1) * (3 + C.maxWidth * 2 ^ (ℓ.1 + 1)) =
              idx * (3 + C.maxWidth * 2 ^ (ℓ.1 + 1)) + (3 + C.maxWidth * 2 ^ (ℓ.1 + 1)) := by ring
          omega
      | false =>
          obtain ⟨tNeg, htNeg⟩ := compSystem_complete_negAt C x ℓ ⟨idx, hlt⟩ cPrev hprev hval
          have hcEq : prefixTrueCount C x ℓ (idx + 1) = cOld := by
            rw [hstep, hval]; simp [cOld]
          have hbin : ((compSystem C).atInput x).binary
              (encCompItem C.maxWidth_pos (.scanCount ℓ cPrev ⟨idx + 1, by
                  have := C.width_le_maxWidth ℓ; omega⟩
                ⟨prefixTrueCount C x ℓ (idx + 1), by
                  have h1 : prefixTrueCount C x ℓ (idx + 1) =
                      prefixTrueFilter C x ℓ (fun _ => true) (idx + 1) := by
                    unfold prefixTrueCount prefixTrueFilter; simp
                  have := prefixTrueFilter_le_idx C x ℓ (fun _ => true) (idx + 1)
                  have := C.width_le_maxWidth ℓ; omega⟩))
              (encCompItem C.maxWidth_pos (.scanCount ℓ cPrev ⟨idx, by
                  have := C.width_le_maxWidth ℓ; omega⟩
                ⟨cOld, by
                  have h1 : cOld = prefixTrueFilter C x ℓ (fun _ => true) idx := by
                    unfold cOld prefixTrueCount prefixTrueFilter; simp
                  have := prefixTrueFilter_le_idx C x ℓ (fun _ => true) idx
                  have := C.width_le_maxWidth ℓ; omega⟩))
              (encCompItem C.maxWidth_pos (.negAt ℓ gW cPrev)) = true := by
            simp [InputSurfaceSystem.atInput, compSystem, compBinary, hlt, Fin.ext_iff, hcEq, gW]
          refine ⟨.binary _ _ _ hbin tPrev tNeg, ?_⟩
          simp only [DerivTree.size]
          have hmul : (idx + 1) * (3 + C.maxWidth * 2 ^ (ℓ.1 + 1)) =
              idx * (3 + C.maxWidth * 2 ^ (ℓ.1 + 1)) + (3 + C.maxWidth * 2 ^ (ℓ.1 + 1)) := by ring
          omega

/-- **Inductive Layer-Counting Completeness:** `hasCount ℓ N_ℓ` is derivable with **additive**
tree size `≤ (ℓ + 1) * (W + 2)² * (2^(ℓ + 1) + 2)`. -/
theorem compSystem_complete_hasCount {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ C.depth),
      let ℓ : Fin (C.depth + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      let c := layerTrueCount C x ℓ
      have hcW : c < C.maxWidth + 1 := by
        have h1 : c = prefixTrueFilter C x ℓ (fun _ => true) (C.width ℓ) := by
          rw [prefixTrueFilter_full]; unfold c layerTrueCount layerTrueCountFilter; simp
        have h2 := prefixTrueFilter_le_idx C x ℓ (fun _ => true) (C.width ℓ)
        have hW := C.width_le_maxWidth ℓ; omega
      DerivableWithin ((compSystem C).atInput x)
        ((k + 1) * (C.maxWidth + 2) ^ 2 * (2 ^ (k + 1) + 2))
        (encCompItem C.maxWidth_pos (.hasCount ℓ ⟨c, hcW⟩)) := by
  intro k
  induction k with
  | zero =>
      intro hk
      let ℓ0 : Fin (C.depth + 1) := ⟨0, Nat.lt_succ_of_le hk⟩
      obtain ⟨tS, htS⟩ := compSystem_complete_scanCount C x ℓ0 ⟨0, Nat.succ_pos _⟩
        (fun _ _ h => by dsimp [ℓ0] at h; omega) (C.width ℓ0) (le_refl _)
      have hfull : prefixTrueCount C x ℓ0 (C.width ℓ0) = layerTrueCount C x ℓ0 :=
        prefixTrueCount_full C x ℓ0
      have hunary : ((compSystem C).atInput x).unary
          (encCompItem C.maxWidth_pos (.hasCount ℓ0 ⟨layerTrueCount C x ℓ0, by
            have h1 : layerTrueCount C x ℓ0 ≤ C.width ℓ0 := by
              unfold layerTrueCount
              calc _ ≤ (Finset.univ : Finset (Fin (C.width ℓ0))).card := Finset.card_filter_le _ _
                _ = C.width ℓ0 := by simp
            have := C.width_le_maxWidth ℓ0; omega⟩))
          (encCompItem C.maxWidth_pos (.scanCount ℓ0 ⟨0, Nat.succ_pos _⟩
            ⟨C.width ℓ0, Nat.lt_succ_of_le (C.width_le_maxWidth _)⟩
            ⟨prefixTrueCount C x ℓ0 (C.width ℓ0), by
              have h1 : prefixTrueCount C x ℓ0 (C.width ℓ0) = layerTrueCount C x ℓ0 := hfull
              have h2 : layerTrueCount C x ℓ0 ≤ C.width ℓ0 := by
                unfold layerTrueCount
                calc _ ≤ (Finset.univ : Finset (Fin (C.width ℓ0))).card := Finset.card_filter_le _ _
                  _ = C.width ℓ0 := by simp
              have := C.width_le_maxWidth ℓ0; omega⟩)) = true := by
        dsimp only [InputSurfaceSystem.atInput, compSystem]
        rw [decCompItem_encCompItem, decCompItem_encCompItem]
        simp [compUnary, ℓ0, Fin.ext_iff]
        exact hfull
      refine ⟨.unary _ _ hunary tS, ?_⟩
      simp only [DerivTree.size]
      have hW : C.width ℓ0 ≤ C.maxWidth := C.width_le_maxWidth _
      have htS' : tS.size ≤ 1 + C.width ℓ0 * (3 + C.maxWidth * 2) := by simpa [ℓ0] using htS
      have hmul : C.width ℓ0 * (3 + C.maxWidth * 2) ≤ C.maxWidth * (3 + C.maxWidth * 2) :=
        Nat.mul_le_mul_right _ hW
      have hpow0 : (0 + 1) * (C.maxWidth + 2) ^ 2 * (2 ^ (0 + 1) + 2) =
          4 * (C.maxWidth + 2) ^ 2 := by ring
      rw [hpow0]
      nlinarith
  | succ k ih =>
      intro hk
      let ℓp : Fin (C.depth + 1) := ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩
      let ℓ : Fin (C.depth + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      obtain ⟨tH, htH⟩ := ih (Nat.le_of_lt hk)
      have hcPrevW : layerTrueCount C x ℓp < C.maxWidth + 1 := by
        have h1 : layerTrueCount C x ℓp ≤ C.width ℓp := by
          unfold layerTrueCount
          calc _ ≤ (Finset.univ : Finset (Fin (C.width ℓp))).card := Finset.card_filter_le _ _
            _ = C.width ℓp := by simp
        have := C.width_le_maxWidth ℓp; omega
      let cPrev : Fin (C.maxWidth + 1) := ⟨layerTrueCount C x ℓp, hcPrevW⟩
      obtain ⟨tS, htS⟩ := compSystem_complete_scanCount C x ℓ cPrev
        (fun k' hk' heq => by
          have hkEq : (⟨k', Nat.lt_succ_of_lt hk'⟩ : Fin (C.depth + 1)) = ℓp :=
            Fin.ext (by dsimp [ℓ, ℓp] at heq ⊢; omega)
          rw [hkEq]) (C.width ℓ) (le_refl _)
      have hfull : prefixTrueCount C x ℓ (C.width ℓ) = layerTrueCount C x ℓ :=
        prefixTrueCount_full C x ℓ
      have hbin : ((compSystem C).atInput x).binary
          (encCompItem C.maxWidth_pos (.hasCount ℓ ⟨layerTrueCount C x ℓ, by
            have h1 : layerTrueCount C x ℓ ≤ C.width ℓ := by
              unfold layerTrueCount
              calc _ ≤ (Finset.univ : Finset (Fin (C.width ℓ))).card := Finset.card_filter_le _ _
                _ = C.width ℓ := by simp
            have := C.width_le_maxWidth ℓ; omega⟩))
          (encCompItem C.maxWidth_pos (.hasCount ℓp cPrev))
          (encCompItem C.maxWidth_pos (.scanCount ℓ cPrev
            ⟨C.width ℓ, Nat.lt_succ_of_le (C.width_le_maxWidth _)⟩
            ⟨prefixTrueCount C x ℓ (C.width ℓ), by
              have h1 : prefixTrueCount C x ℓ (C.width ℓ) = layerTrueCount C x ℓ := hfull
              have h2 : layerTrueCount C x ℓ ≤ C.width ℓ := by
                unfold layerTrueCount
                calc _ ≤ (Finset.univ : Finset (Fin (C.width ℓ))).card := Finset.card_filter_le _ _
                  _ = C.width ℓ := by simp
              have := C.width_le_maxWidth ℓ; omega⟩)) = true := by
        dsimp only [InputSurfaceSystem.atInput, compSystem]
        rw [decCompItem_encCompItem, decCompItem_encCompItem, decCompItem_encCompItem]
        simp [compBinary, ℓ, ℓp, hfull]
      refine ⟨.binary _ _ _ hbin tH tS, ?_⟩
      simp only [DerivTree.size]
      have hW : C.width ℓ ≤ C.maxWidth := C.width_le_maxWidth _
      have hpow : 2 ^ (k + 1) ≤ 2 ^ (k + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hstep1 : 1 + tH.size ≤ 1 + (k + 1) * (C.maxWidth + 2) ^ 2 * (2 ^ (k + 1 + 1) + 2) := by
        have := Nat.mul_le_mul_left ((k + 1) * (C.maxWidth + 2) ^ 2)
          (by omega : 2 ^ (k + 1) + 2 ≤ 2 ^ (k + 1 + 1) + 2)
        omega
      have htS' : tS.size ≤ 1 + C.width ℓ * (3 + C.maxWidth * 2 ^ (k + 1 + 1)) := htS
      have hstep2 : 1 + tS.size ≤ (C.maxWidth + 2) ^ 2 * (2 ^ (k + 1 + 1) + 2) := by
        have hle : C.width ℓ * (3 + C.maxWidth * 2 ^ (k + 1 + 1)) ≤
            C.maxWidth * (3 + C.maxWidth * 2 ^ (k + 1 + 1)) :=
          Nat.mul_le_mul_right _ hW
        have hpowPos : 2 ≤ 2 ^ (k + 1 + 1) := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ (k + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
      have hsum : (k + 1 + 1) * (C.maxWidth + 2) ^ 2 * (2 ^ (k + 1 + 1) + 2) =
          (k + 1) * (C.maxWidth + 2) ^ 2 * (2 ^ (k + 1 + 1) + 2) +
            (C.maxWidth + 2) ^ 2 * (2 ^ (k + 1 + 1) + 2) := by ring
      omega

/-- **Completeness of `compSystem`:** Whenever `evalSAC C x = false`, `(compSystem C).target`
admits a derivation tree of size `≤ compTreeBound C`. -/
theorem compSystem_complete {n : Nat} (C : SACCircuit n) (x : Fin n → Bool)
    (hfalse : evalSAC C x = false) :
    DerivableWithin ((compSystem C).atInput x) (compTreeBound C) (compSystem C).target := by
  let ℓD := Fin.last C.depth
  obtain ⟨tH, htH⟩ := compSystem_complete_hasCount C x C.depth (le_refl C.depth)
  let outW : Fin C.maxWidth :=
    ⟨C.output.1, Nat.lt_of_lt_of_le C.output.2 (C.width_le_maxWidth ℓD)⟩
  obtain ⟨tE, htE⟩ := compSystem_complete_enumTrue C x ℓD false outW (C.width ℓD) (le_refl _)
  have hle := (exact_positive_complementation_single C x ℓD C.output).mp hfalse
  have hfiltEq : layerTrueCountFilter C x ℓD (enumAllowed C ℓD false outW) =
      layerTrueCountFilter C x ℓD (fun h => decide (h ≠ C.output)) := by
    unfold layerTrueCountFilter; congr 1; ext h
    simp [enumAllowed, outW, Fin.ext_iff]
  have hfull : prefixTrueFilter C x ℓD (enumAllowed C ℓD false outW) (C.width ℓD) =
      layerTrueCount C x ℓD := by
    rw [prefixTrueFilter_full, hfiltEq]
    have hle2 := layerTrueCountFilter_le C x ℓD (fun h => decide (h ≠ C.output))
    omega
  have hcDW : layerTrueCount C x ℓD < C.maxWidth + 1 := by
    have h1 : layerTrueCount C x ℓD ≤ C.width ℓD := by
      unfold layerTrueCount
      calc _ ≤ (Finset.univ : Finset (Fin (C.width ℓD))).card := Finset.card_filter_le _ _
        _ = C.width ℓD := by simp
    have := C.width_le_maxWidth ℓD; omega
  have hbin : ((compSystem C).atInput x).binary
      (encCompItem C.maxWidth_pos .compAccept)
      (encCompItem C.maxWidth_pos (.hasCount ℓD ⟨layerTrueCount C x ℓD, hcDW⟩))
      (encCompItem C.maxWidth_pos (.enumTrue ℓD false outW
        ⟨C.width ℓD, Nat.lt_succ_of_le (C.width_le_maxWidth _)⟩
        ⟨prefixTrueFilter C x ℓD (enumAllowed C ℓD false outW) (C.width ℓD), by
          rw [hfull]; exact hcDW⟩)) = true := by
    simp [InputSurfaceSystem.atInput, compSystem, compBinary, ℓD, outW, Fin.ext_iff, hfull]
  refine ⟨.binary _ _ _ hbin tH tE, ?_⟩
  simp only [DerivTree.size, compTreeBound]
  have hW : C.width ℓD ≤ C.maxWidth := C.width_le_maxWidth _
  have hE : tE.size ≤ 1 + C.maxWidth * 2 ^ (C.depth + 1) :=
    Nat.le_trans htE (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW) 1)
  have hE2 : 1 + tE.size ≤ (C.maxWidth + 2) ^ 2 * (2 ^ (C.depth + 1) + 2) := by
    have hpowPos : 1 ≤ 2 ^ (C.depth + 1) := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hsplit : (C.depth + 2) * (C.maxWidth + 2) ^ 2 * (2 ^ (C.depth + 1) + 2) =
      (C.depth + 1) * (C.maxWidth + 2) ^ 2 * (2 ^ (C.depth + 1) + 2) +
        (C.maxWidth + 2) ^ 2 * (2 ^ (C.depth + 1) + 2) := by ring
  omega

/-- **Direction B (`SAC¹ ⊆ co-LOGCFL`):** The complement of every `SAC¹` language is recognized
by a polynomial-size `InputSurfaceSystem` with polynomial derivation-tree size. -/
theorem sac1_complement_in_logcfl {L : List Bool → Bool} (hL : InSAC1 L) : InCoLOGCFL L := by
  obtain ⟨c, d, hC⟩ := hL
  let c₀ := max c 1
  let K := 5 * (c₀ + 1) * (2 * c₀) ^ 3 + 1 +
    (c₀ + 2) * (3 * c₀) ^ 2 * (2 ^ (c₀ + 1) + 2)
  refine ⟨K, max (3 * d + 1) (2 * d + c₀ + 1), fun n => ?_⟩
  obtain ⟨C, hDepth, hSize, hDec⟩ := hC n
  refine ⟨compSystem C, compTreeBound C, ?_, ?_, fun x hx => ?_⟩
  · have hD1 : C.depth + 1 ≤ (c₀ + 1) * (n + 2) := by
      rw [Nat.pow_one] at hDepth
      have hDc : C.depth ≤ c₀ * (Nat.log 2 (n + 1) + 1) :=
        Nat.le_trans hDepth (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
      have hlog : Nat.log 2 (n + 1) + 1 ≤ n + 2 := by
        have := Nat.log_le_self 2 (n + 1); omega
      nlinarith
    have hW1 : C.maxWidth + 1 ≤ 2 * c₀ * (n + 2) ^ d := by
      have hWle : C.maxWidth ≤ c₀ * (n + 2) ^ d :=
        Nat.le_trans C.maxWidth_le_size
          (Nat.le_trans hSize (Nat.mul_le_mul_right _ (Nat.le_max_left c 1)))
      have hpos : 1 ≤ c₀ * (n + 2) ^ d :=
        Nat.mul_pos (by dsimp [c₀]; omega) (Nat.pow_pos (by omega))
      nlinarith
    have hW3 : (C.maxWidth + 1) ^ 3 ≤ (2 * c₀) ^ 3 * (n + 2) ^ (3 * d) := by
      calc (C.maxWidth + 1) ^ 3 ≤ (2 * c₀ * (n + 2) ^ d) ^ 3 := Nat.pow_le_pow_left hW1 3
        _ = (2 * c₀) ^ 3 * (n + 2) ^ (3 * d) := by ring
    change compNumItems C.depth C.maxWidth ≤ K * (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1)
    have hpowPos : 1 ≤ (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1) := Nat.pow_pos (by omega)
    calc compNumItems C.depth C.maxWidth
        ≤ 5 * (C.depth + 1) * (C.maxWidth + 1) ^ 3 + 1 := compNumItems_le _ _
      _ ≤ 5 * ((c₀ + 1) * (n + 2)) * ((2 * c₀) ^ 3 * (n + 2) ^ (3 * d)) + 1 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul_left 5 hD1) hW3
          omega
      _ = (5 * (c₀ + 1) * (2 * c₀) ^ 3) * (n + 2) ^ (3 * d + 1) + 1 := by ring
      _ ≤ (5 * (c₀ + 1) * (2 * c₀) ^ 3 + 1) * (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1) := by
          have h1 : (n + 2) ^ (3 * d + 1) ≤ (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
          have h2 : (5 * (c₀ + 1) * (2 * c₀) ^ 3) * (n + 2) ^ (3 * d + 1) ≤
              (5 * (c₀ + 1) * (2 * c₀) ^ 3) * (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1) :=
            Nat.mul_le_mul_left _ h1
          have h3 : (5 * (c₀ + 1) * (2 * c₀) ^ 3 + 1) *
              (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1) =
              (5 * (c₀ + 1) * (2 * c₀) ^ 3) * (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1) +
                (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1) := by ring
          omega
      _ ≤ K * (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1) :=
          Nat.mul_le_mul_right _ (by dsimp [K]; exact Nat.le_add_right _ _)
  · rw [Nat.pow_one] at hDepth
    have hDc : C.depth ≤ c₀ * (Nat.log 2 (n + 1) + 1) :=
      Nat.le_trans hDepth (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
    have hD2 : C.depth + 2 ≤ (c₀ + 2) * (n + 2) := by
      have hlog : Nat.log 2 (n + 1) + 1 ≤ n + 2 := by
        have := Nat.log_le_self 2 (n + 1); omega
      nlinarith
    have hW2 : C.maxWidth + 2 ≤ 3 * c₀ * (n + 2) ^ d := by
      have hWle : C.maxWidth ≤ c₀ * (n + 2) ^ d :=
        Nat.le_trans C.maxWidth_le_size
          (Nat.le_trans hSize (Nat.mul_le_mul_right _ (Nat.le_max_left c 1)))
      have hpos : 1 ≤ c₀ * (n + 2) ^ d :=
        Nat.mul_pos (by dsimp [c₀]; omega) (Nat.pow_pos (by omega))
      nlinarith
    have hWsq : (C.maxWidth + 2) ^ 2 ≤ (3 * c₀) ^ 2 * (n + 2) ^ (2 * d) := by
      calc (C.maxWidth + 2) ^ 2 ≤ (3 * c₀ * (n + 2) ^ d) ^ 2 := Nat.pow_le_pow_left hW2 2
        _ = (3 * c₀) ^ 2 * (n + 2) ^ (2 * d) := by ring
    have hPow2 : 2 ^ (C.depth + 1) + 2 ≤ (2 ^ (c₀ + 1) + 2) * (n + 2) ^ c₀ := by
      have h1 : 2 ^ (C.depth + 1) ≤ 2 ^ (c₀ + 1) * (n + 2) ^ c₀ :=
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (pow2_log_poly c₀ n)
      have hpos : 1 ≤ (n + 2) ^ c₀ := Nat.pow_pos (by omega)
      nlinarith
    unfold compTreeBound
    calc (C.depth + 2) * (C.maxWidth + 2) ^ 2 * (2 ^ (C.depth + 1) + 2)
        ≤ ((c₀ + 2) * (n + 2)) * ((3 * c₀) ^ 2 * (n + 2) ^ (2 * d)) *
            ((2 ^ (c₀ + 1) + 2) * (n + 2) ^ c₀) :=
          Nat.mul_le_mul (Nat.mul_le_mul hD2 hWsq) hPow2
      _ = ((c₀ + 2) * (3 * c₀) ^ 2 * (2 ^ (c₀ + 1) + 2)) * (n + 2) ^ (2 * d + c₀ + 1) := by ring
      _ ≤ K * (n + 2) ^ max (3 * d + 1) (2 * d + c₀ + 1) :=
          Nat.mul_le_mul (by dsimp [K]; exact Nat.le_add_left _ _)
            (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  · constructor
    · intro hneg
      have hfalse : evalSAC C (listToInput x hx) = false := by
        rw [hDec x hx]; simpa using hneg
      exact compSystem_complete C (listToInput x hx) hfalse
    · intro hder
      have hfalse := compSystem_sound C (listToInput x hx) hder
      rw [hDec x hx] at hfalse
      simp [hfalse]

/-! ## Section 3: Centroid Node-Separator Lemmas and Balanced Compilation (`LOGCFL → SAC¹`) -/

/-- **Tree Centroid Node-Separator Lemma:** Any derivation tree `t` with `M < t.size` (`1 ≤ M`)
contains a deepest node `w` with subtree size `> M` such that every child of `w` has size `≤ M`,
and the context `c : DerivCtx S v w` above `w` satisfies `c.size + M < t.size` (hence
`c.size ≤ M` whenever `t.size ≤ 2 * M`). -/
theorem derivTree_centroid_split {V : Nat} {S : SurfaceSystem V} (M : Nat) (hM : 1 ≤ M) :
    ∀ {v : Fin V} (t : DerivTree S v), M < t.size →
      ∃ (w : Fin V) (c : DerivCtx S v w),
        c.size + M < t.size ∧
        ((∃ (w₁ : Fin V), S.unary w w₁ = true ∧ ∃ t₁ : DerivTree S w₁, t₁.size ≤ M) ∨
         (∃ (w₁ w₂ : Fin V), S.binary w w₁ w₂ = true ∧
           (∃ t₁ : DerivTree S w₁, t₁.size ≤ M) ∧
           (∃ t₂ : DerivTree S w₂, t₂.size ≤ M))) := by
  intro v t
  induction t with
  | leaf v _ =>
      intro hgt; simp [DerivTree.size] at hgt; omega
  | unary v u hu t₁ ih =>
      intro hgt
      by_cases h1 : t₁.size ≤ M
      · exact ⟨v, .hole v, by simp [DerivCtx.size]; omega,
          Or.inl ⟨u, hu, t₁, h1⟩⟩
      · obtain ⟨w, c, hc, hstep⟩ := ih (by omega)
        exact ⟨w, .unaryC v u w hu c, by simp [DerivCtx.size, DerivTree.size]; omega, hstep⟩
  | binary v u₁ u₂ hb t₁ t₂ ih₁ ih₂ =>
      intro hgt
      by_cases h1 : t₁.size ≤ M
      · by_cases h2 : t₂.size ≤ M
        · exact ⟨v, .hole v, by simp [DerivCtx.size]; omega,
            Or.inr ⟨u₁, u₂, hb, ⟨t₁, h1⟩, ⟨t₂, h2⟩⟩⟩
        · obtain ⟨w, c, hc, hstep⟩ := ih₂ (by omega)
          exact ⟨w, .binaryR v u₁ u₂ w hb t₁ c,
            by simp [DerivCtx.size, DerivTree.size]; omega, hstep⟩
      · obtain ⟨w, c, hc, hstep⟩ := ih₁ (by omega)
        exact ⟨w, .binaryL v u₁ u₂ w hb c t₂,
          by simp [DerivCtx.size, DerivTree.size]; omega, hstep⟩

/-- **1-Hole Context Spine-Centroid Separator Lemma:** Any 1-hole derivation context `c : v ⇝ w`
with `M < c.size` splits at a spine node `u` into an upper context `cTop : v ⇝ u` with
`cTop.size + M < c.size` (hence `≤ M` when `c.size ≤ 2 * M`), a single rule step `(u, u')`
whose off-spine sibling (if binary) has tree size `< c.size`, and a lower context `cBot : u' ⇝ w`
with `cBot.size ≤ M`. -/
theorem derivCtx_spine_split {V : Nat} {S : SurfaceSystem V} (M : Nat) :
    ∀ {v w : Fin V} (c : DerivCtx S v w), M < c.size →
      ∃ (u u' : Fin V) (cTop : DerivCtx S v u) (cBot : DerivCtx S u' w),
        cTop.size + M < c.size ∧ cBot.size ≤ M ∧
        (S.unary u u' = true ∨
         (∃ u₂ : Fin V, S.binary u u' u₂ = true ∧ ∃ t₂ : DerivTree S u₂, t₂.size < c.size) ∨
         (∃ u₁ : Fin V, S.binary u u₁ u' = true ∧ ∃ t₁ : DerivTree S u₁, t₁.size < c.size)) := by
  intro v w c
  induction c with
  | hole _ =>
      intro hgt; simp [DerivCtx.size] at hgt
  | unaryC v u w hu c₁ ih =>
      intro hgt
      simp only [DerivCtx.size] at hgt
      by_cases h1 : c₁.size ≤ M
      · exact ⟨v, u, .hole v, c₁, by simp [DerivCtx.size]; omega, h1, Or.inl hu⟩
      · obtain ⟨u₀, u', cTop, cBot, htop, hbot, hstep⟩ := ih (by omega)
        refine ⟨u₀, u', .unaryC v u u₀ hu cTop, cBot,
          by simp [DerivCtx.size]; omega, hbot, ?_⟩
        rcases hstep with hu' | ⟨u₂, hb, t₂, ht₂⟩ | ⟨u₁, hb, t₁, ht₁⟩
        · exact Or.inl hu'
        · exact Or.inr (Or.inl ⟨u₂, hb, t₂, by simp [DerivCtx.size]; omega⟩)
        · exact Or.inr (Or.inr ⟨u₁, hb, t₁, by simp [DerivCtx.size]; omega⟩)
  | binaryL v u₁ u₂ w hb c₁ t₂ ih =>
      intro hgt
      simp only [DerivCtx.size] at hgt
      by_cases h1 : c₁.size ≤ M
      · exact ⟨v, u₁, .hole v, c₁, by simp [DerivCtx.size]; omega, h1,
          Or.inr (Or.inl ⟨u₂, hb, t₂, by simp [DerivCtx.size]⟩)⟩
      · obtain ⟨u₀, u', cTop, cBot, htop, hbot, hstep⟩ := ih (by omega)
        refine ⟨u₀, u', .binaryL v u₁ u₂ u₀ hb cTop t₂, cBot,
          by simp [DerivCtx.size]; omega, hbot, ?_⟩
        rcases hstep with hu' | ⟨z, hbz, tz, htz⟩ | ⟨z, hbz, tz, htz⟩
        · exact Or.inl hu'
        · exact Or.inr (Or.inl ⟨z, hbz, tz, by simp [DerivCtx.size]; omega⟩)
        · exact Or.inr (Or.inr ⟨z, hbz, tz, by simp [DerivCtx.size]; omega⟩)
  | binaryR v u₁ u₂ w hb t₁ c₂ ih =>
      intro hgt
      simp only [DerivCtx.size] at hgt
      by_cases h2 : c₂.size ≤ M
      · exact ⟨v, u₂, .hole v, c₂, by simp [DerivCtx.size]; omega, h2,
          Or.inr (Or.inr ⟨u₁, hb, t₁, by simp [DerivCtx.size]; omega⟩)⟩
      · obtain ⟨u₀, u', cTop, cBot, htop, hbot, hstep⟩ := ih (by omega)
        refine ⟨u₀, u', .binaryR v u₁ u₂ u₀ hb t₁ cTop, cBot,
          by simp [DerivCtx.size]; omega, hbot, ?_⟩
        rcases hstep with hu' | ⟨z, hbz, tz, htz⟩ | ⟨z, hbz, tz, htz⟩
        · exact Or.inl hu'
        · exact Or.inr (Or.inl ⟨z, hbz, tz, by simp [DerivCtx.size]; omega⟩)
        · exact Or.inr (Or.inr ⟨z, hbz, tz, by simp [DerivCtx.size]; omega⟩)

/-- Uniform gate-slot layout for `surfaceToSAC` on `V` items (`7` disjoint regions of total width
`1 + 2*V + 3*V² + V³`). -/
inductive BalSlot (V : Nat) where
  | trueWire
  | der (v : Fin V)
  | stepDer (w : Fin V)
  | hole (v w : Fin V)
  | stepHole (u u' : Fin V)
  | midHole (u w : Fin V)
  | scratch (a b c : Fin V)
  deriving DecidableEq

/-- Uniform width per layer of `surfaceToSAC` on `V` items. -/
def balWidth (V : Nat) : Nat :=
  1 + V + V + V * V + V * V + V * V + V * V * V

/-- `balWidth V` is always strictly positive. -/
theorem balWidth_pos (V : Nat) : 0 < balWidth V := by
  unfold balWidth; omega

/-- Encodes a `BalSlot V` into `Fin (balWidth V)`. -/
def encBalSlot {V : Nat} (hV : 0 < V) : BalSlot V → Fin (balWidth V)
  | .trueWire => ⟨0, balWidth_pos V⟩
  | .der v => ⟨1 + v.1, by unfold balWidth; omega⟩
  | .stepDer w => ⟨1 + V + w.1, by unfold balWidth; omega⟩
  | .hole v w => ⟨1 + V + V + (encPair v w).1, by
      unfold balWidth; have := (encPair v w).2; omega⟩
  | .stepHole u u' => ⟨1 + V + V + V * V + (encPair u u').1, by
      unfold balWidth; have := (encPair u u').2; omega⟩
  | .midHole u w => ⟨1 + V + V + V * V + V * V + (encPair u w).1, by
      unfold balWidth; have := (encPair u w).2; omega⟩
  | .scratch a b c => ⟨1 + V + V + V * V + V * V + V * V + (encTriple a b c).1, by
      unfold balWidth; have := (encTriple a b c).2; omega⟩

/-- Decodes an index in `Fin (balWidth V)` back to its `BalSlot V`. -/
def decBalSlot {V : Nat} (hV : 0 < V) (g : Fin (balWidth V)) : BalSlot V :=
  let b1 := 1
  let b2 := 1 + V
  let b3 := 1 + V + V
  let b4 := 1 + V + V + V * V
  let b5 := 1 + V + V + V * V + V * V
  let b6 := 1 + V + V + V * V + V * V + V * V
  if h0 : g.1 = 0 then .trueWire
  else if h1 : g.1 < b2 then .der ⟨g.1 - b1, by dsimp [b1, b2] at h1 ⊢; omega⟩
  else if h2 : g.1 < b3 then .stepDer ⟨g.1 - b2, by dsimp [b2, b3] at h1 h2 ⊢; omega⟩
  else if h3 : g.1 < b4 then
    let p : Fin (V * V) := ⟨g.1 - b3, by dsimp [b3, b4] at h2 h3 ⊢; omega⟩
    .hole (decPairFst hV p) (decPairSnd hV p)
  else if h4 : g.1 < b5 then
    let p : Fin (V * V) := ⟨g.1 - b4, by dsimp [b4, b5] at h3 h4 ⊢; omega⟩
    .stepHole (decPairFst hV p) (decPairSnd hV p)
  else if h5 : g.1 < b6 then
    let p : Fin (V * V) := ⟨g.1 - b5, by dsimp [b5, b6] at h4 h5 ⊢; omega⟩
    .midHole (decPairFst hV p) (decPairSnd hV p)
  else
    let r := g.1 - b6
    have hr : r < V * V * V := by have := g.2; unfold balWidth at this; dsimp [r, b6]; omega
    have hr' : r < V * (V * V) := by rw [Nat.mul_comm]; exact hr
    let uv : Fin (V * V) := ⟨r / V, Nat.div_lt_of_lt_mul hr'⟩
    let c : Fin V := ⟨r % V, Nat.mod_lt r hV⟩
    .scratch (decPairFst hV uv) (decPairSnd hV uv) c

/-- Decoding an encoded `BalSlot V` recovers the original slot identically. -/
@[simp] theorem decBalSlot_encBalSlot {V : Nat} (hV : 0 < V) (s : BalSlot V) :
    decBalSlot hV (encBalSlot hV s) = s := by
  cases s with
  | trueWire => simp [decBalSlot, encBalSlot]
  | der v =>
      unfold decBalSlot encBalSlot
      have hn0 : ¬(1 + v.1 = 0) := by omega
      have hl1 : 1 + v.1 < 1 + V := by omega
      simp only [hn0, hl1, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
  | stepDer w =>
      unfold decBalSlot encBalSlot
      have hn0 : ¬(1 + V + w.1 = 0) := by omega
      have hn1 : ¬(1 + V + w.1 < 1 + V) := by omega
      have hl2 : 1 + V + w.1 < 1 + V + V := by omega
      simp only [hn0, hn1, hl2, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
  | hole v w =>
      unfold decBalSlot encBalSlot
      have hp := (encPair v w).2
      have hn0 : ¬(1 + V + V + (encPair v w).1 = 0) := by omega
      have hn1 : ¬(1 + V + V + (encPair v w).1 < 1 + V) := by omega
      have hn2 : ¬(1 + V + V + (encPair v w).1 < 1 + V + V) := by omega
      have hl3 : 1 + V + V + (encPair v w).1 < 1 + V + V + V * V := by omega
      simp only [hn0, hn1, hn2, hl3, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hdec := decPair_encPair hV v w
      congr 1; exact hdec.1; exact hdec.2
  | stepHole u u' =>
      unfold decBalSlot encBalSlot
      have hp := (encPair u u').2
      have hn0 : ¬(1 + V + V + V * V + (encPair u u').1 = 0) := by omega
      have hn1 : ¬(1 + V + V + V * V + (encPair u u').1 < 1 + V) := by omega
      have hn2 : ¬(1 + V + V + V * V + (encPair u u').1 < 1 + V + V) := by omega
      have hn3 : ¬(1 + V + V + V * V + (encPair u u').1 < 1 + V + V + V * V) := by omega
      have hl4 : 1 + V + V + V * V + (encPair u u').1 < 1 + V + V + V * V + V * V := by omega
      simp only [hn0, hn1, hn2, hn3, hl4, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hdec := decPair_encPair hV u u'
      congr 1; exact hdec.1; exact hdec.2
  | midHole u w =>
      unfold decBalSlot encBalSlot
      have hp := (encPair u w).2
      have hn0 : ¬(1 + V + V + V * V + V * V + (encPair u w).1 = 0) := by omega
      have hn1 : ¬(1 + V + V + V * V + V * V + (encPair u w).1 < 1 + V) := by omega
      have hn2 : ¬(1 + V + V + V * V + V * V + (encPair u w).1 < 1 + V + V) := by omega
      have hn3 : ¬(1 + V + V + V * V + V * V + (encPair u w).1 < 1 + V + V + V * V) := by omega
      have hn4 : ¬(1 + V + V + V * V + V * V + (encPair u w).1 < 1 + V + V + V * V + V * V) := by
        omega
      have hl5 : 1 + V + V + V * V + V * V + (encPair u w).1 <
          1 + V + V + V * V + V * V + V * V := by omega
      simp only [hn0, hn1, hn2, hn3, hn4, hl5, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hdec := decPair_encPair hV u w
      congr 1; exact hdec.1; exact hdec.2
  | scratch a b c =>
      unfold decBalSlot encBalSlot
      have ht := (encTriple a b c).2
      let b6 := 1 + V + V + V * V + V * V + V * V
      have hn0 : ¬(b6 + (encTriple a b c).1 = 0) := by dsimp [b6]; omega
      have hn1 : ¬(b6 + (encTriple a b c).1 < 1 + V) := by dsimp [b6]; omega
      have hn2 : ¬(b6 + (encTriple a b c).1 < 1 + V + V) := by dsimp [b6]; omega
      have hn3 : ¬(b6 + (encTriple a b c).1 < 1 + V + V + V * V) := by dsimp [b6]; omega
      have hn4 : ¬(b6 + (encTriple a b c).1 < 1 + V + V + V * V + V * V) := by dsimp [b6]; omega
      have hn5 : ¬(b6 + (encTriple a b c).1 < b6) := by omega
      simp only [b6] at hn0 hn1 hn2 hn3 hn4 hn5
      simp only [hn0, hn1, hn2, hn3, hn4, hn5, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hdiv : (encTriple a b c).1 / V = (encPair a b).1 := by
        simp only [encTriple, encPair]
        exact div_mul_add_eq c.2
      have hmod : (encTriple a b c).1 % V = c.1 := by
        simp only [encTriple]
        exact mod_mul_add_eq c.2
      have hpair : (⟨(encTriple a b c).1 / V,
          Nat.div_lt_of_lt_mul (by calc (encTriple a b c).1 < V * V * V := ht
            _ = V * (V * V) := by ring)⟩ : Fin (V * V)) = encPair a b := Fin.ext hdiv
      have hdec := decPair_encPair hV a b
      congr 1
      · rw [hpair]; exact hdec.1
      · rw [hpair]; exact hdec.2
      · ext; exact hmod

/-- `AND`-layer wiring for phase `ph ∈ {0, 2, 4, 6, 8}` of `surfaceToSAC`. -/
def balAndInputs {n : Nat} (S : InputSurfaceSystem n) (ph : Nat)
    (g : Fin (balWidth S.numItems)) : Fin (balWidth S.numItems) × Fin (balWidth S.numItems) :=
  let hV := S.items_pos
  let enc := encBalSlot hV
  match ph, decBalSlot hV g with
  | 0, .scratch w₁ w₂ _ => (enc (.der w₁), enc (.der w₂))
  | 2, .scratch v w _ => (enc (.hole v w), enc (.stepDer w))
  | 6, .scratch u u' w => (enc (.stepHole u u'), enc (.hole u' w))
  | 8, .scratch v u w => (enc (.hole v u), enc (.midHole u w))
  | _, _ => (g, g)

/-- `OR`-layer wiring for phase `ph ∈ {1, 3, 5, 7, 9}` of `surfaceToSAC`. -/
def balOrInputs {n : Nat} (S : InputSurfaceSystem n) (ph : Nat)
    (g : Fin (balWidth S.numItems)) : List (Fin (balWidth S.numItems)) :=
  let V := S.numItems
  let hV := S.items_pos
  let enc := encBalSlot hV
  let z0 : Fin V := ⟨0, hV⟩
  match ph, decBalSlot hV g with
  | 1, .stepDer w =>
      let unaryPart := ((List.finRange V).filter fun u => S.unary w u).map fun u => enc (.der u)
      let binPart := ((List.finRange V).flatMap fun w₁ =>
        ((List.finRange V).filter fun w₂ => S.binary w w₁ w₂).map fun w₂ =>
          enc (.scratch w₁ w₂ z0))
      unaryPart ++ binPart
  | 3, .der v =>
      enc (.der v) :: (List.finRange V).map fun w => enc (.scratch v w z0)
  | 5, .stepHole u u' =>
      let uPart := if S.unary u u' then [enc .trueWire] else []
      let lPart := ((List.finRange V).filter fun u₂ => S.binary u u' u₂).map fun u₂ => enc (.der u₂)
      let rPart := ((List.finRange V).filter fun u₁ => S.binary u u₁ u').map fun u₁ => enc (.der u₁)
      uPart ++ lPart ++ rPart
  | 7, .midHole u w =>
      (List.finRange V).map fun u' => enc (.scratch u u' w)
  | 9, .hole v w =>
      enc (.hole v w) :: (List.finRange V).map fun u => enc (.scratch v u w)
  | _, _ => [g]

/-- **Balanced Proof-Tree Compilation (`LOGCFL → SAC¹`):** Compiles any `InputSurfaceSystem n`
and doubling depth `L` into a layered `SACCircuit n` of **exact depth `10 * L`** and uniform
width `balWidth S.numItems = 1 + 2*V + 3*V² + V³`. -/
def surfaceToSAC {n : Nat} (S : InputSurfaceSystem n) (L : Nat) : SACCircuit n where
  depth := 10 * L
  width := fun _ => balWidth S.numItems
  width_pos := fun _ => balWidth_pos S.numItems
  base := fun g =>
    match decBalSlot S.items_pos g with
    | .trueWire => .const true
    | .der v => S.baseLit v
    | .hole v w => .const (decide (v = w))
    | _ => .const false
  kind := fun ℓ => if ℓ.1 % 2 = 0 then .andLayer else .orLayer
  andInputs := fun ℓ g => balAndInputs S (ℓ.1 % 10) g
  orInputs := fun ℓ g => balOrInputs S (ℓ.1 % 10) g
  output := encBalSlot S.items_pos (.der S.target)

/-- Helper evaluating a layer `r ≤ 10 * L` of `surfaceToSAC S L` directly on `BalSlot`. -/
def evalBal {n : Nat} (S : InputSurfaceSystem n) (L : Nat) (x : Fin n → Bool)
    (r : Nat) (hr : r ≤ 10 * L) (s : BalSlot S.numItems) : Bool :=
  evalLayer (surfaceToSAC S L) x ⟨r, Nat.lt_succ_of_le hr⟩ (encBalSlot S.items_pos s)

/-- `AND`-layer step equation for `evalBal`. -/
theorem evalBal_and {n : Nat} (S : InputSurfaceSystem n) (L : Nat) (x : Fin n → Bool)
    (r : Nat) (hr : r < 10 * L) (he : r % 2 = 0) (s : BalSlot S.numItems) :
    evalBal S L x (r + 1) hr s =
      (evalLayer (surfaceToSAC S L) x ⟨r, Nat.lt_succ_of_lt hr⟩
          (balAndInputs S (r % 10) (encBalSlot S.items_pos s)).1 &&
        evalLayer (surfaceToSAC S L) x ⟨r, Nat.lt_succ_of_lt hr⟩
          (balAndInputs S (r % 10) (encBalSlot S.items_pos s)).2) := by
  unfold evalBal
  let ℓ : Fin (surfaceToSAC S L).depth := ⟨r, hr⟩
  have hkind : (surfaceToSAC S L).kind ℓ = .andLayer := by
    change (if r % 2 = 0 then SACLayerKind.andLayer else .orLayer) = .andLayer
    simp [he]
  exact evalLayer_succ_and (surfaceToSAC S L) x ℓ hkind (encBalSlot S.items_pos s)

/-- `OR`-layer step equation for `evalBal`. -/
theorem evalBal_or {n : Nat} (S : InputSurfaceSystem n) (L : Nat) (x : Fin n → Bool)
    (r : Nat) (hr : r < 10 * L) (ho : r % 2 = 1) (s : BalSlot S.numItems) :
    evalBal S L x (r + 1) hr s =
      (balOrInputs S (r % 10) (encBalSlot S.items_pos s)).any
        (fun u : Fin (balWidth S.numItems) =>
          evalLayer (surfaceToSAC S L) x ⟨r, Nat.lt_succ_of_lt hr⟩ u) := by
  unfold evalBal
  let ℓ : Fin (surfaceToSAC S L).depth := ⟨r, hr⟩
  have hkind : (surfaceToSAC S L).kind ℓ = .orLayer := by
    change (if r % 2 = 0 then SACLayerKind.andLayer else .orLayer) = .orLayer
    have : r % 2 ≠ 0 := by omega
    simp [this]
  exact evalLayer_succ_or (surfaceToSAC S L) x ℓ hkind (encBalSlot S.items_pos s)

/-- Carry-through lemma: at any `AND` phase `ph`, non-`scratch` slots preserve their value. -/
private theorem evalBal_and_carry {n : Nat} (S : InputSurfaceSystem n) (L : Nat) (x : Fin n → Bool)
    (r : Nat) (hr : r < 10 * L) (he : r % 2 = 0) (s : BalSlot S.numItems)
    (hns : ∀ a b c, s ≠ .scratch a b c) :
    evalBal S L x (r + 1) hr s = evalBal S L x r (Nat.le_of_lt hr) s := by
  rw [evalBal_and S L x r hr he s]
  have hpair : balAndInputs S (r % 10) (encBalSlot S.items_pos s) =
      (encBalSlot S.items_pos s, encBalSlot S.items_pos s) := by
    dsimp only [balAndInputs]
    rw [decBalSlot_encBalSlot]
    cases s with
    | scratch a b c => exact absurd rfl (hns a b c)
    | trueWire | der _ | stepDer _ | hole _ _ | stepHole _ _ | midHole _ _ =>
        split <;> first | rfl | contradiction
  rw [hpair]
  simp [evalBal]

/-- Carry-through lemma: at `OR` phase `ph`, slots whose `balOrInputs` is `[g]` preserve value. -/
private theorem evalBal_or_carry {n : Nat} (S : InputSurfaceSystem n) (L : Nat) (x : Fin n → Bool)
    (r : Nat) (hr : r < 10 * L) (ho : r % 2 = 1) (s : BalSlot S.numItems)
    (hpass : balOrInputs S (r % 10) (encBalSlot S.items_pos s) = [encBalSlot S.items_pos s]) :
    evalBal S L x (r + 1) hr s = evalBal S L x r (Nat.le_of_lt hr) s := by
  rw [evalBal_or S L x r hr ho s, hpass]
  simp [evalBal]

/-- Complete round-by-round soundness & completeness invariant for `surfaceToSAC S L`:
after `k` rounds (`10 * k` layers):
1. `trueWire` stays `true`,
2. `der v = true → Derivable (S.atInput x) v` and `hole v w = true → HoleDerivable (S.atInput x) v w`,
3. `(∃ t : DerivTree _ v, t.size ≤ 2^k) → der v = true`,
4. `(∃ c : DerivCtx _ v w, c.size < 2^k) → hole v w = true`. -/
theorem surfaceToSAC_round_invariant {n : Nat} (S : InputSurfaceSystem n) (L : Nat)
    (x : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ L),
      have hr : 10 * k ≤ 10 * L := by omega
      evalBal S L x (10 * k) hr .trueWire = true ∧
      (∀ v, evalBal S L x (10 * k) hr (.der v) = true → Derivable (S.atInput x) v) ∧
      (∀ v w, evalBal S L x (10 * k) hr (.hole v w) = true → HoleDerivable (S.atInput x) v w) ∧
      (∀ v, (∃ t : DerivTree (S.atInput x) v, t.size ≤ 2 ^ k) →
        evalBal S L x (10 * k) hr (.der v) = true) ∧
      (∀ v w, (∃ c : DerivCtx (S.atInput x) v w, c.size < 2 ^ k) →
        evalBal S L x (10 * k) hr (.hole v w) = true) := by
  intro k
  induction k with
  | zero =>
      intro hk
      have hT : evalBal S L x 0 (by omega) .trueWire = true := by
        simp [evalBal, evalLayer, evalLayerAux, surfaceToSAC, evalBase]
      refine ⟨hT, ?_, ?_, ?_, ?_⟩
      · intro v hv
        simp only [evalBal, evalLayer, evalLayerAux, surfaceToSAC, decBalSlot_encBalSlot] at hv
        exact ⟨.leaf v hv⟩
      · intro v w hvw
        simp only [evalBal, evalLayer, evalLayerAux, surfaceToSAC, decBalSlot_encBalSlot,
          evalBase, decide_eq_true_eq] at hvw
        subst hvw
        exact ⟨.hole v⟩
      · intro v ⟨t, ht⟩
        cases t with
        | leaf v hb =>
            simp only [evalBal, evalLayer, evalLayerAux, surfaceToSAC, decBalSlot_encBalSlot]
            exact hb
        | unary _ _ _ t₁ =>
            have := t₁.size_pos; simp [DerivTree.size] at ht; omega
        | binary _ _ _ _ t₁ t₂ =>
            have := t₁.size_pos; simp [DerivTree.size] at ht; omega
      · intro v w ⟨c, hc⟩
        cases c with
        | hole _ =>
            simp [evalBal, evalLayer, evalLayerAux, surfaceToSAC, evalBase]
        | unaryC _ _ _ _ _ => simp [DerivCtx.size] at hc
        | binaryL _ _ _ _ _ _ _ => simp [DerivCtx.size] at hc
        | binaryR _ _ _ _ _ _ _ => simp [DerivCtx.size] at hc
  | succ k ih =>
      intro hk
      have hkPrev : k ≤ L := by omega
      obtain ⟨hT0, hDerS0, hHoleS0, hDerC0, hHoleC0⟩ := ih hkPrev
      let b := 10 * k
      have hb0 : b < 10 * L := by dsimp [b]; omega
      have hb1 : b + 1 < 10 * L := by dsimp [b]; omega
      have hb2 : b + 2 < 10 * L := by dsimp [b]; omega
      have hb3 : b + 3 < 10 * L := by dsimp [b]; omega
      have hb4 : b + 4 < 10 * L := by dsimp [b]; omega
      have hb5 : b + 5 < 10 * L := by dsimp [b]; omega
      have hb6 : b + 6 < 10 * L := by dsimp [b]; omega
      have hb7 : b + 7 < 10 * L := by dsimp [b]; omega
      have hb8 : b + 8 < 10 * L := by dsimp [b]; omega
      have hb9 : b + 9 < 10 * L := by dsimp [b]; omega
      let z0 : Fin S.numItems := ⟨0, S.items_pos⟩
      -- Phase 0 (`AND`, `b → b + 1`): `scratch w₁ w₂ z0 = der w₁ && der w₂`; carry `true`, `der`, `hole`.
      have hScr1 : ∀ w₁ w₂,
          evalBal S L x (b + 1) hb0 (.scratch w₁ w₂ z0) =
            (evalBal S L x b (by omega) (.der w₁) && evalBal S L x b (by omega) (.der w₂)) := by
        intro w₁ w₂
        rw [evalBal_and S L x b hb0 (by dsimp [b]; omega)]
        have hm : b % 10 = 0 := by dsimp [b]; omega
        simp [balAndInputs, hm, evalBal]
      have hT1 : evalBal S L x (b + 1) hb0 .trueWire = true := by
        rw [evalBal_and_carry S L x b hb0 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hT0
      have hDer1 : ∀ v, evalBal S L x (b + 1) hb0 (.der v) = evalBal S L x b (by omega) (.der v) :=
        fun v => evalBal_and_carry S L x b hb0 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)
      have hHole1 : ∀ v w,
          evalBal S L x (b + 1) hb0 (.hole v w) = evalBal S L x b (by omega) (.hole v w) :=
        fun v w => evalBal_and_carry S L x b hb0 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)
      -- Phase 1 (`OR`, `b + 1 → b + 2`): `stepDer w`; carry `true`, `der`, `hole`.
      have hStepDer2 : ∀ w,
          evalBal S L x (b + 2) hb1 (.stepDer w) = true ↔
            (∃ u : Fin S.numItems, S.unary w u = true ∧
              evalBal S L x b (by omega) (.der u) = true) ∨
            (∃ w₁ w₂ : Fin S.numItems, S.binary w w₁ w₂ = true ∧
              evalBal S L x b (by omega) (.der w₁) = true ∧
              evalBal S L x b (by omega) (.der w₂) = true) := by
        intro w
        rw [evalBal_or S L x (b + 1) hb1 (by dsimp [b]; omega)]
        have hm : (b + 1) % 10 = 1 := by dsimp [b]; omega
        simp only [balOrInputs, hm, decBalSlot_encBalSlot, List.any_append, Bool.or_eq_true,
          List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
          List.mem_flatMap, List.mem_map]
        constructor
        · rintro (⟨u, hu, hval⟩ | ⟨_, ⟨w₁, w₂, hw₂, rfl⟩, hval⟩)
          · left
            change evalBal S L x (b + 1) hb0 (.der u) = true at hval
            rw [hDer1] at hval
            exact ⟨u, hu, hval⟩
          · right
            change evalBal S L x (b + 1) hb0 (.scratch w₁ w₂ z0) = true at hval
            rw [hScr1, Bool.and_eq_true] at hval
            exact ⟨w₁, w₂, hw₂, hval.1, hval.2⟩
        · rintro (⟨u, hu, hval⟩ | ⟨w₁, w₂, hbin, h1, h2⟩)
          · left
            refine ⟨u, hu, ?_⟩
            change evalBal S L x (b + 1) hb0 (.der u) = true
            rw [hDer1]; exact hval
          · right
            refine ⟨encBalSlot S.items_pos (.scratch w₁ w₂ z0),
              ⟨w₁, w₂, hbin, rfl⟩, ?_⟩
            change evalBal S L x (b + 1) hb0 (.scratch w₁ w₂ z0) = true
            rw [hScr1, h1, h2]; rfl
      have hT2 : evalBal S L x (b + 2) hb1 .trueWire = true := by
        rw [evalBal_or_carry S L x (b + 1) hb1 (by dsimp [b]; omega) _
          (by have hm : (b + 1) % 10 = 1 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hT1
      have hDer2 : ∀ v, evalBal S L x (b + 2) hb1 (.der v) = evalBal S L x b (by omega) (.der v) := by
        intro v
        rw [evalBal_or_carry S L x (b + 1) hb1 (by dsimp [b]; omega) _
          (by have hm : (b + 1) % 10 = 1 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hDer1 v
      have hHole2 : ∀ v w,
          evalBal S L x (b + 2) hb1 (.hole v w) = evalBal S L x b (by omega) (.hole v w) := by
        intro v w
        rw [evalBal_or_carry S L x (b + 1) hb1 (by dsimp [b]; omega) _
          (by have hm : (b + 1) % 10 = 1 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hHole1 v w
      -- Phase 2 (`AND`, `b + 2 → b + 3`): `scratch v w z0 = hole v w && stepDer w`; carry `true`, `der`, `hole`.
      have hScr3 : ∀ v w,
          evalBal S L x (b + 3) hb2 (.scratch v w z0) =
            (evalBal S L x b (by omega) (.hole v w) &&
              evalBal S L x (b + 2) hb1 (.stepDer w)) := by
        intro v w
        rw [evalBal_and S L x (b + 2) hb2 (by dsimp [b]; omega)]
        have hm : (b + 2) % 10 = 2 := by dsimp [b]; omega
        simp only [balAndInputs, hm, decBalSlot_encBalSlot]
        change (evalBal S L x (b + 2) hb1 (.hole v w) &&
          evalBal S L x (b + 2) hb1 (.stepDer w)) = _
        rw [hHole2]
      have hT3 : evalBal S L x (b + 3) hb2 .trueWire = true := by
        rw [evalBal_and_carry S L x (b + 2) hb2 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hT2
      have hDer3 : ∀ v, evalBal S L x (b + 3) hb2 (.der v) = evalBal S L x b (by omega) (.der v) := by
        intro v
        rw [evalBal_and_carry S L x (b + 2) hb2 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hDer2 v
      have hHole3 : ∀ v w,
          evalBal S L x (b + 3) hb2 (.hole v w) = evalBal S L x b (by omega) (.hole v w) := by
        intro v w
        rw [evalBal_and_carry S L x (b + 2) hb2 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hHole2 v w
      -- Phase 3 (`OR`, `b + 3 → b + 4`): NEW `der v` (`Der(v, k + 1)`)! Carry `true`, `hole`.
      have hDer4Iff : ∀ v,
          evalBal S L x (b + 4) hb3 (.der v) = true ↔
            evalBal S L x b (by omega) (.der v) = true ∨
            ∃ w : Fin S.numItems,
              evalBal S L x b (by omega) (.hole v w) = true ∧
              evalBal S L x (b + 2) hb1 (.stepDer w) = true := by
        intro v
        rw [evalBal_or S L x (b + 3) hb3 (by dsimp [b]; omega)]
        have hm : (b + 3) % 10 = 3 := by dsimp [b]; omega
        simp only [balOrInputs, hm, decBalSlot_encBalSlot, List.any_cons, Bool.or_eq_true,
          List.any_map, List.any_eq_true, List.mem_finRange, true_and]
        constructor
        · rintro (h | ⟨w, hw⟩)
          · left
            change evalBal S L x (b + 3) hb2 (.der v) = true at h
            rwa [hDer3] at h
          · right
            change evalBal S L x (b + 3) hb2 (.scratch v w z0) = true at hw
            rw [hScr3, Bool.and_eq_true] at hw
            exact ⟨w, hw.1, hw.2⟩
        · rintro (h | ⟨w, h1, h2⟩)
          · left
            change evalBal S L x (b + 3) hb2 (.der v) = true
            rwa [hDer3]
          · right
            refine ⟨w, ?_⟩
            change evalBal S L x (b + 3) hb2 (.scratch v w z0) = true
            rw [hScr3, h1, h2]; rfl
      -- Soundness and completeness of `Der(v, k + 1)` at layer `b + 4`!
      have hDerS4 : ∀ v, evalBal S L x (b + 4) hb3 (.der v) = true → Derivable (S.atInput x) v := by
        intro v hv
        rcases (hDer4Iff v).mp hv with h0 | ⟨w, hhw, hstep⟩
        · exact hDerS0 v h0
        · obtain ⟨c⟩ := hHoleS0 v w hhw
          rcases (hStepDer2 w).mp hstep with ⟨u, hu, hdu⟩ | ⟨w₁, w₂, hbin, hd₁, hd₂⟩
          · obtain ⟨t₁⟩ := hDerS0 u hdu
            exact ⟨c.plug (.unary w u hu t₁)⟩
          · obtain ⟨t₁⟩ := hDerS0 w₁ hd₁
            obtain ⟨t₂⟩ := hDerS0 w₂ hd₂
            exact ⟨c.plug (.binary w w₁ w₂ hbin t₁ t₂)⟩
      have hDerC4 : ∀ v, (∃ t : DerivTree (S.atInput x) v, t.size ≤ 2 ^ (k + 1)) →
          evalBal S L x (b + 4) hb3 (.der v) = true := by
        intro v ⟨t, ht⟩
        by_cases hle : t.size ≤ 2 ^ k
        · exact (hDer4Iff v).mpr (Or.inl (hDerC0 v ⟨t, hle⟩))
        · have hM : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          obtain ⟨w, c, hcSize, hstep⟩ := derivTree_centroid_split (2 ^ k) hM t (by omega)
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          have hcLt : c.size < 2 ^ k := by omega
          apply (hDer4Iff v).mpr; right
          refine ⟨w, hHoleC0 v w ⟨c, hcLt⟩, (hStepDer2 w).mpr ?_⟩
          rcases hstep with ⟨w₁, hu, t₁, ht₁⟩ | ⟨w₁, w₂, hbin, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
          · exact Or.inl ⟨w₁, hu, hDerC0 w₁ ⟨t₁, ht₁⟩⟩
          · exact Or.inr ⟨w₁, w₂, hbin, hDerC0 w₁ ⟨t₁, ht₁⟩, hDerC0 w₂ ⟨t₂, ht₂⟩⟩
      have hT4 : evalBal S L x (b + 4) hb3 .trueWire = true := by
        rw [evalBal_or_carry S L x (b + 3) hb3 (by dsimp [b]; omega) _
          (by have hm : (b + 3) % 10 = 3 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hT3
      have hHole4 : ∀ v w,
          evalBal S L x (b + 4) hb3 (.hole v w) = evalBal S L x b (by omega) (.hole v w) := by
        intro v w
        rw [evalBal_or_carry S L x (b + 3) hb3 (by dsimp [b]; omega) _
          (by have hm : (b + 3) % 10 = 3 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hHole3 v w
      -- Phase 4 (`AND`, `b + 4 → b + 5`): pure carry for `true`, `der`, `hole`.
      have hT5 : evalBal S L x (b + 5) hb4 .trueWire = true := by
        rw [evalBal_and_carry S L x (b + 4) hb4 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hT4
      have hDer5 : ∀ v, evalBal S L x (b + 5) hb4 (.der v) =
          evalBal S L x (b + 4) hb3 (.der v) :=
        fun v => evalBal_and_carry S L x (b + 4) hb4 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)
      have hHole5 : ∀ v w,
          evalBal S L x (b + 5) hb4 (.hole v w) = evalBal S L x b (by omega) (.hole v w) := by
        intro v w
        rw [evalBal_and_carry S L x (b + 4) hb4 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hHole4 v w
      -- Phase 5 (`OR`, `b + 5 → b + 6`): `stepHole u u'` using `Der(_, k + 1)`! Carry `true`, `der`, `hole`.
      have hStepHole6 : ∀ u u',
          evalBal S L x (b + 6) hb5 (.stepHole u u') = true ↔
            S.unary u u' = true ∨
            (∃ u₂ : Fin S.numItems, S.binary u u' u₂ = true ∧
              evalBal S L x (b + 4) hb3 (.der u₂) = true) ∨
            (∃ u₁ : Fin S.numItems, S.binary u u₁ u' = true ∧
              evalBal S L x (b + 4) hb3 (.der u₁) = true) := by
        intro u u'
        rw [evalBal_or S L x (b + 5) hb5 (by dsimp [b]; omega)]
        have hm : (b + 5) % 10 = 5 := by dsimp [b]; omega
        simp only [balOrInputs, hm, decBalSlot_encBalSlot, List.any_append, Bool.or_eq_true,
          List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and]
        constructor
        · rintro ((hU | ⟨u₂, hbL, hd₂⟩) | ⟨u₁, hbR, hd₁⟩)
          · left
            cases hun : S.unary u u' with
            | true => rfl
            | false => simp [hun] at hU
          · right; left
            change evalBal S L x (b + 5) hb4 (.der u₂) = true at hd₂
            rw [hDer5] at hd₂
            exact ⟨u₂, hbL, hd₂⟩
          · right; right
            change evalBal S L x (b + 5) hb4 (.der u₁) = true at hd₁
            rw [hDer5] at hd₁
            exact ⟨u₁, hbR, hd₁⟩
        · rintro (hU | ⟨u₂, hbL, hd₂⟩ | ⟨u₁, hbR, hd₁⟩)
          · left; left
            simp only [hU, ↓reduceIte]
            exact ⟨_, List.mem_singleton.mpr rfl, hT5⟩
          · left; right
            refine ⟨u₂, hbL, ?_⟩
            change evalBal S L x (b + 5) hb4 (.der u₂) = true
            rwa [hDer5]
          · right
            refine ⟨u₁, hbR, ?_⟩
            change evalBal S L x (b + 5) hb4 (.der u₁) = true
            rwa [hDer5]
      have hT6 : evalBal S L x (b + 6) hb5 .trueWire = true := by
        rw [evalBal_or_carry S L x (b + 5) hb5 (by dsimp [b]; omega) _
          (by have hm : (b + 5) % 10 = 5 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hT5
      have hDer6 : ∀ v, evalBal S L x (b + 6) hb5 (.der v) =
          evalBal S L x (b + 4) hb3 (.der v) := by
        intro v
        rw [evalBal_or_carry S L x (b + 5) hb5 (by dsimp [b]; omega) _
          (by have hm : (b + 5) % 10 = 5 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hDer5 v
      have hHole6 : ∀ v w,
          evalBal S L x (b + 6) hb5 (.hole v w) = evalBal S L x b (by omega) (.hole v w) := by
        intro v w
        rw [evalBal_or_carry S L x (b + 5) hb5 (by dsimp [b]; omega) _
          (by have hm : (b + 5) % 10 = 5 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hHole5 v w
      -- Phase 6 (`AND`, `b + 6 → b + 7`): `scratch u u' w = stepHole u u' && hole u' w`; carry `true`, `der`, `hole`.
      have hScr7 : ∀ u u' w,
          evalBal S L x (b + 7) hb6 (.scratch u u' w) =
            (evalBal S L x (b + 6) hb5 (.stepHole u u') &&
              evalBal S L x b (by omega) (.hole u' w)) := by
        intro u u' w
        rw [evalBal_and S L x (b + 6) hb6 (by dsimp [b]; omega)]
        have hm : (b + 6) % 10 = 6 := by dsimp [b]; omega
        simp only [balAndInputs, hm, decBalSlot_encBalSlot]
        change (evalBal S L x (b + 6) hb5 (.stepHole u u') &&
          evalBal S L x (b + 6) hb5 (.hole u' w)) = _
        rw [hHole6]
      have hT7 : evalBal S L x (b + 7) hb6 .trueWire = true := by
        rw [evalBal_and_carry S L x (b + 6) hb6 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hT6
      have hDer7 : ∀ v, evalBal S L x (b + 7) hb6 (.der v) =
          evalBal S L x (b + 4) hb3 (.der v) := by
        intro v
        rw [evalBal_and_carry S L x (b + 6) hb6 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hDer6 v
      have hHole7 : ∀ v w,
          evalBal S L x (b + 7) hb6 (.hole v w) = evalBal S L x b (by omega) (.hole v w) := by
        intro v w
        rw [evalBal_and_carry S L x (b + 6) hb6 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hHole6 v w
      -- Phase 7 (`OR`, `b + 7 → b + 8`): `midHole u w = ⋁_{u'} (stepHole u u' && hole u' w)`.
      have hMidHole8 : ∀ u w,
          evalBal S L x (b + 8) hb7 (.midHole u w) = true ↔
            ∃ u' : Fin S.numItems,
              evalBal S L x (b + 6) hb5 (.stepHole u u') = true ∧
              evalBal S L x b (by omega) (.hole u' w) = true := by
        intro u w
        rw [evalBal_or S L x (b + 7) hb7 (by dsimp [b]; omega)]
        have hm : (b + 7) % 10 = 7 := by dsimp [b]; omega
        simp only [balOrInputs, hm, decBalSlot_encBalSlot, List.any_map, List.any_eq_true,
          List.mem_finRange, true_and]
        constructor
        · rintro ⟨u', hu'⟩
          change evalBal S L x (b + 7) hb6 (.scratch u u' w) = true at hu'
          rw [hScr7, Bool.and_eq_true] at hu'
          exact ⟨u', hu'.1, hu'.2⟩
        · rintro ⟨u', h1, h2⟩
          refine ⟨u', ?_⟩
          change evalBal S L x (b + 7) hb6 (.scratch u u' w) = true
          rw [hScr7, h1, h2]; rfl
      have hT8 : evalBal S L x (b + 8) hb7 .trueWire = true := by
        rw [evalBal_or_carry S L x (b + 7) hb7 (by dsimp [b]; omega) _
          (by have hm : (b + 7) % 10 = 7 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hT7
      have hDer8 : ∀ v, evalBal S L x (b + 8) hb7 (.der v) =
          evalBal S L x (b + 4) hb3 (.der v) := by
        intro v
        rw [evalBal_or_carry S L x (b + 7) hb7 (by dsimp [b]; omega) _
          (by have hm : (b + 7) % 10 = 7 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hDer7 v
      have hHole8 : ∀ v w,
          evalBal S L x (b + 8) hb7 (.hole v w) = evalBal S L x b (by omega) (.hole v w) := by
        intro v w
        rw [evalBal_or_carry S L x (b + 7) hb7 (by dsimp [b]; omega) _
          (by have hm : (b + 7) % 10 = 7 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hHole7 v w
      -- Phase 8 (`AND`, `b + 8 → b + 9`): `scratch v u w = hole v u && midHole u w`.
      have hScr9 : ∀ v u w,
          evalBal S L x (b + 9) hb8 (.scratch v u w) =
            (evalBal S L x b (by omega) (.hole v u) &&
              evalBal S L x (b + 8) hb7 (.midHole u w)) := by
        intro v u w
        rw [evalBal_and S L x (b + 8) hb8 (by dsimp [b]; omega)]
        have hm : (b + 8) % 10 = 8 := by dsimp [b]; omega
        simp only [balAndInputs, hm, decBalSlot_encBalSlot]
        change (evalBal S L x (b + 8) hb7 (.hole v u) &&
          evalBal S L x (b + 8) hb7 (.midHole u w)) = _
        rw [hHole8]
      have hT9 : evalBal S L x (b + 9) hb8 .trueWire = true := by
        rw [evalBal_and_carry S L x (b + 8) hb8 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hT8
      have hDer9 : ∀ v, evalBal S L x (b + 9) hb8 (.der v) =
          evalBal S L x (b + 4) hb3 (.der v) := by
        intro v
        rw [evalBal_and_carry S L x (b + 8) hb8 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hDer8 v
      have hHole9 : ∀ v w,
          evalBal S L x (b + 9) hb8 (.hole v w) = evalBal S L x b (by omega) (.hole v w) := by
        intro v w
        rw [evalBal_and_carry S L x (b + 8) hb8 (by dsimp [b]; omega) _ (by intro _ _ _ h; cases h)]
        exact hHole8 v w
      -- Phase 9 (`OR`, `b + 9 → b + 10 = 10 * (k + 1)`): NEW `hole v w` (`Hole(v, w, k + 1)`)!
      have hT10 : evalBal S L x (10 * (k + 1)) (by omega) .trueWire = true := by
        change evalBal S L x (b + 9 + 1) hb9 .trueWire = true
        rw [evalBal_or_carry S L x (b + 9) hb9 (by dsimp [b]; omega) _
          (by have hm : (b + 9) % 10 = 9 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hT9
      have hDer10 : ∀ v, evalBal S L x (10 * (k + 1)) (by omega) (.der v) =
          evalBal S L x (b + 4) hb3 (.der v) := by
        intro v
        change evalBal S L x (b + 9 + 1) hb9 (.der v) = _
        rw [evalBal_or_carry S L x (b + 9) hb9 (by dsimp [b]; omega) _
          (by have hm : (b + 9) % 10 = 9 := by dsimp [b]; omega
              simp [balOrInputs, hm])]
        exact hDer9 v
      have hHole10Iff : ∀ v w,
          evalBal S L x (10 * (k + 1)) (by omega) (.hole v w) = true ↔
            evalBal S L x b (by omega) (.hole v w) = true ∨
            ∃ u : Fin S.numItems,
              evalBal S L x b (by omega) (.hole v u) = true ∧
              evalBal S L x (b + 8) hb7 (.midHole u w) = true := by
        intro v w
        change evalBal S L x (b + 9 + 1) hb9 (.hole v w) = true ↔ _
        rw [evalBal_or S L x (b + 9) hb9 (by dsimp [b]; omega)]
        have hm : (b + 9) % 10 = 9 := by dsimp [b]; omega
        simp only [balOrInputs, hm, decBalSlot_encBalSlot, List.any_cons, Bool.or_eq_true,
          List.any_map, List.any_eq_true, List.mem_finRange, true_and]
        constructor
        · rintro (h | ⟨u, hu⟩)
          · left
            change evalBal S L x (b + 9) hb8 (.hole v w) = true at h
            rwa [hHole9] at h
          · right
            change evalBal S L x (b + 9) hb8 (.scratch v u w) = true at hu
            rw [hScr9, Bool.and_eq_true] at hu
            exact ⟨u, hu.1, hu.2⟩
        · rintro (h | ⟨u, h1, h2⟩)
          · left
            change evalBal S L x (b + 9) hb8 (.hole v w) = true
            rwa [hHole9]
          · right
            refine ⟨u, ?_⟩
            change evalBal S L x (b + 9) hb8 (.scratch v u w) = true
            rw [hScr9, h1, h2]; rfl
      refine ⟨hT10, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rw [hDer10] at hv; exact hDerS4 v hv
      · intro v w hvw
        rcases (hHole10Iff v w).mp hvw with h0 | ⟨u, hvu, hmid⟩
        · exact hHoleS0 v w h0
        · obtain ⟨cTop⟩ := hHoleS0 v u hvu
          obtain ⟨u', hstep, hbot⟩ := (hMidHole8 u w).mp hmid
          obtain ⟨cBot⟩ := hHoleS0 u' w hbot
          rcases (hStepHole6 u u').mp hstep with hu | ⟨u₂, hbin, hd₂⟩ | ⟨u₁, hbin, hd₁⟩
          · exact ⟨cTop.comp (.unaryC u u' w hu cBot)⟩
          · obtain ⟨t₂⟩ := hDerS4 u₂ hd₂
            exact ⟨cTop.comp (.binaryL u u' u₂ w hbin cBot t₂)⟩
          · obtain ⟨t₁⟩ := hDerS4 u₁ hd₁
            exact ⟨cTop.comp (.binaryR u u₁ u' w hbin t₁ cBot)⟩
      · intro v ht
        rw [hDer10]; exact hDerC4 v ht
      · intro v w ⟨c, hc⟩
        by_cases hlt : c.size < 2 ^ k
        · exact (hHole10Iff v w).mpr (Or.inl (hHoleC0 v w ⟨c, hlt⟩))
        · have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          obtain ⟨u, u', cTop, cBot, htop, hbot, hstep⟩ :=
            derivCtx_spine_split (2 ^ k - 1) c (by omega)
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          have htopLt : cTop.size < 2 ^ k := by omega
          have hbotLt : cBot.size < 2 ^ k := by omega
          apply (hHole10Iff v w).mpr; right
          refine ⟨u, hHoleC0 v u ⟨cTop, htopLt⟩, (hMidHole8 u w).mpr ⟨u', ?_, hHoleC0 u' w ⟨cBot, hbotLt⟩⟩⟩
          apply (hStepHole6 u u').mpr
          rcases hstep with hu | ⟨u₂, hbin, t₂, ht₂⟩ | ⟨u₁, hbin, t₁, ht₁⟩
          · exact Or.inl hu
          · exact Or.inr (Or.inl ⟨u₂, hbin, hDerC4 u₂ ⟨t₂, by omega⟩⟩)
          · exact Or.inr (Or.inr ⟨u₁, hbin, hDerC4 u₁ ⟨t₁, by omega⟩⟩)

/-- **Soundness of `surfaceToSAC`:** Whenever `evalSAC (surfaceToSAC S L) x = true`, `S.target` is
derivable in `S.atInput x`. -/
theorem surfaceToSAC_sound {n : Nat} (S : InputSurfaceSystem n) (L : Nat) (x : Fin n → Bool)
    (h : evalSAC (surfaceToSAC S L) x = true) :
    Derivable (S.atInput x) S.target :=
  (surfaceToSAC_round_invariant S L x L (le_refl L)).2.1 S.target h

/-- **Completeness of `surfaceToSAC`:** Whenever `S.target` has a derivation tree of size `≤ 2^L`,
`evalSAC (surfaceToSAC S L) x = true`. -/
theorem surfaceToSAC_complete {n : Nat} (S : InputSurfaceSystem n) (L : Nat) (x : Fin n → Bool)
    (h : DerivableWithin (S.atInput x) (2 ^ L) S.target) :
    evalSAC (surfaceToSAC S L) x = true :=
  (surfaceToSAC_round_invariant S L x L (le_refl L)).2.2.2.1 S.target h

/-- Exact size formula for `surfaceToSAC S L`: `(10 * L + 1) * balWidth S.numItems`. -/
theorem surfaceToSAC_size {n : Nat} (S : InputSurfaceSystem n) (L : Nat) :
    (surfaceToSAC S L).size = (10 * L + 1) * balWidth S.numItems := by
  change ∑ _ℓ : Fin (10 * L + 1), balWidth S.numItems = _
  simp

/-- **Direction C (`LOGCFL ⊆ SAC¹`):** Every `InLOGCFL` language is decided by a polynomial-size
layered `SACCircuit` family of **exact `O(log n)` depth**. -/
theorem logcfl_subset_sac1 {L : List Bool → Bool} (hL : InLOGCFL L) : InSAC1 L := by
  obtain ⟨c, d, hS⟩ := hL
  let c₀ := max c 1
  let K := 10 * (Nat.log 2 c₀ + 2 * d + 4) + 7 * c₀ ^ 3 * (10 * (Nat.log 2 c₀ + 2 * d + 4) + 2)
  refine ⟨K, 3 * d + 1, fun n => ?_⟩
  obtain ⟨S, B, hV, hB, hDec⟩ := hS n
  let R := Nat.log 2 B + 1
  refine ⟨surfaceToSAC S R, ?_, ?_, fun x hx => ?_⟩
  · have hBle : B ≤ c₀ * (n + 2) ^ d :=
      Nat.le_trans hB (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
    have hlog2 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := by
      calc Nat.log 2 (n + 2) ≤ Nat.log 2 (2 * (n + 1)) := Nat.log_mono_right (by omega)
        _ = Nat.log 2 (n + 1) + 1 := by
            rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
    have hlogB : Nat.log 2 B ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 1) + 2) + 1 := by
      calc Nat.log 2 B ≤ Nat.log 2 (c₀ * (n + 2) ^ d) := Nat.log_mono_right hBle
        _ ≤ Nat.log 2 c₀ + Nat.log 2 ((n + 2) ^ d) + 1 := log2_mul_le _ _
        _ ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 2) + 1) + 1 := by
            have := log2_pow_le (n + 2) d; omega
        _ ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 1) + 2) + 1 := by
            have := Nat.mul_le_mul_left d (by omega : Nat.log 2 (n + 2) + 1 ≤ Nat.log 2 (n + 1) + 2)
            omega
    change 10 * R ≤ K * (Nat.log 2 (n + 1) + 1) ^ 1
    rw [Nat.pow_one]
    have hR : R ≤ (Nat.log 2 c₀ + 2 * d + 4) * (Nat.log 2 (n + 1) + 1) := by
      dsimp [R]; nlinarith
    have hK : 10 * (Nat.log 2 c₀ + 2 * d + 4) ≤ K := by dsimp [K]; omega
    nlinarith
  · rw [surfaceToSAC_size]
    have hVle : S.numItems ≤ c₀ * (n + 2) ^ d :=
      Nat.le_trans hV (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
    have hBle : B ≤ c₀ * (n + 2) ^ d :=
      Nat.le_trans hB (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
    have hVpos : 1 ≤ S.numItems := S.items_pos
    have hbal : balWidth S.numItems ≤ 7 * S.numItems ^ 3 := by
      unfold balWidth
      have h1 : 1 ≤ S.numItems ^ 3 := Nat.pow_pos hVpos
      have hsq : S.numItems ≤ S.numItems * S.numItems := Nat.le_mul_self _
      have h3 : S.numItems * S.numItems ≤ S.numItems * S.numItems * S.numItems :=
        Nat.le_mul_of_pos_right _ hVpos
      have h4 : S.numItems * S.numItems * S.numItems = S.numItems ^ 3 := by ring
      omega
    have hV3 : 7 * S.numItems ^ 3 ≤ 7 * c₀ ^ 3 * (n + 2) ^ (3 * d) := by
      have hp : S.numItems ^ 3 ≤ (c₀ * (n + 2) ^ d) ^ 3 := Nat.pow_le_pow_left hVle 3
      have heq : (c₀ * (n + 2) ^ d) ^ 3 = c₀ ^ 3 * (n + 2) ^ (3 * d) := by ring
      nlinarith
    have hlog2 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := by
      calc Nat.log 2 (n + 2) ≤ Nat.log 2 (2 * (n + 1)) := Nat.log_mono_right (by omega)
        _ = Nat.log 2 (n + 1) + 1 := by
            rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
    have hlogB : Nat.log 2 B ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 1) + 2) + 1 := by
      calc Nat.log 2 B ≤ Nat.log 2 (c₀ * (n + 2) ^ d) := Nat.log_mono_right hBle
        _ ≤ Nat.log 2 c₀ + Nat.log 2 ((n + 2) ^ d) + 1 := log2_mul_le _ _
        _ ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 2) + 1) + 1 := by
            have := log2_pow_le (n + 2) d; omega
        _ ≤ Nat.log 2 c₀ + d * (Nat.log 2 (n + 1) + 2) + 1 := by
            have := Nat.mul_le_mul_left d (by omega : Nat.log 2 (n + 2) + 1 ≤ Nat.log 2 (n + 1) + 2)
            omega
    have hlogn : Nat.log 2 (n + 1) + 1 ≤ n + 2 := by
      have := Nat.log_le_self 2 (n + 1); omega
    have hD : 10 * R + 1 ≤ (10 * (Nat.log 2 c₀ + 2 * d + 4) + 2) * (n + 2) := by
      have hR : R ≤ (Nat.log 2 c₀ + 2 * d + 4) * (Nat.log 2 (n + 1) + 1) := by
        dsimp [R]; nlinarith
      nlinarith
    calc (10 * R + 1) * balWidth S.numItems
        ≤ ((10 * (Nat.log 2 c₀ + 2 * d + 4) + 2) * (n + 2)) * (7 * c₀ ^ 3 * (n + 2) ^ (3 * d)) :=
          Nat.mul_le_mul hD (Nat.le_trans hbal hV3)
      _ = (7 * c₀ ^ 3 * (10 * (Nat.log 2 c₀ + 2 * d + 4) + 2)) * (n + 2) ^ (3 * d + 1) := by ring
      _ ≤ K * (n + 2) ^ (3 * d + 1) := by
          apply Nat.mul_le_mul_right; dsimp [K]; omega
  · apply Bool.eq_iff_iff.mpr
    constructor
    · intro hev
      exact (hDec x hx).2 (surfaceToSAC_sound S R (listToInput x hx) hev)
    · intro hLx
      obtain ⟨t, ht⟩ := (hDec x hx).1 hLx
      have hpow : B ≤ 2 ^ R := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) B)
      exact surfaceToSAC_complete S R (listToInput x hx) ⟨t, Nat.le_trans ht hpow⟩

/-- **Uniform BCDRT89 Complementation Circuit Compiler (`complementSAC`):** Compiles any layered
`SACCircuit n` into a single uniform `SACCircuit n` computing its exact Boolean negation on every
input `x : Fin n → Bool`, with depth `10 * (Nat.log 2 (compTreeBound C) + 1)`. -/
def complementSAC {n : Nat} (C : SACCircuit n) : SACCircuit n :=
  surfaceToSAC (compSystem C) (Nat.log 2 (compTreeBound C) + 1)

/-- **Uniform Circuit Complementation Correctness:** `complementSAC C` computes `!evalSAC C x`
on every input `x : Fin n → Bool`. -/
theorem evalSAC_complementSAC {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    evalSAC (complementSAC C) x = !(evalSAC C x) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hev
    have hfalse := compSystem_sound C x (surfaceToSAC_sound _ _ x hev)
    simp [hfalse]
  · intro hneg
    have hfalse : evalSAC C x = false := by simpa using hneg
    obtain ⟨t, ht⟩ := compSystem_complete C x hfalse
    have hpow : compTreeBound C ≤ 2 ^ (Nat.log 2 (compTreeBound C) + 1) :=
      Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) (compTreeBound C))
    exact surfaceToSAC_complete (compSystem C) _ x ⟨t, Nat.le_trans ht hpow⟩

end PNP.BCDRT89InductiveGateCountingCore

