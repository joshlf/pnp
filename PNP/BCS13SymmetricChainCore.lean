/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Symmetric Chain Partition, DTK `10`-Marking Confluence, Dyck `TC⁰`, & Exact Chain Counts (BCS13)

This module formalizes the De Bruijn–Tengbergen–Kruyswijk (DTK) monotone symmetric chain partition
of `{0,1}ⁿ` and its structural properties required in Benjamini, Cohen, and Shinkar,
*Bi-Lipschitz Bijection between the Boolean Cube and the Hamming Ball* (`https://arxiv.org/abs/1310.2017`,
FOCS '14, `doi:10.1109/focs.2014.17`; *Israel J. Math.*, `doi:10.1007/s11856-016-1302-0`):

1. **Section 1 (`MarkedBit`, `DTKStep`, Confluence, & `dtkMark` Order-Independence):**
   Formalizes the iterative `10`-marking relation `DTKStep`, proves the strict one-step diamond
   property (`dtkStep_diamond`) and uniqueness of terminal configurations (`dtkReach_unique_terminal`),
   constructs the computable canonical marking function `dtkMark`, and establishes three-stage
   prefix–suffix marking commutation (`dtkMark_three_stage`).
2. **Section 2 (Dyck Equivalence & Depth-3 Unit-Weight `TC0Circuit`):**
   Proves that position `i` is marked in `dtkMark x` if and only if it belongs to a Dyck-balanced
   substring `x[s..e]` (`dtkMark_isMarked_iff_dyck`), together with the one-sided interval
   characterization (`dtkMark_isMarked_iff_one_sided`), and compiles the Dyck predicate directly
   into an explicit well-formed depth-3 unit-weight `TC0Circuit` (`dtkMarkedBitTC0Circuit`) with
   no external complexity black boxes.
3. **Section 3 (Monotone Symmetric Chain Partition `DTKChain`):**
   Defines Hamming weight/distance, monotone symmetric chains (`SymChain`), symmetric chain
   partitions (`SymChainPartition`), and instantiates `dtkPartition n` via DTK chain templates.
4. **Section 4 (`Claim 4.1` and `Corollary 4.2` Exact Chain & Marking Counts):**
   Proves the exact chain-length census `claim4_1_chain_count` for any symmetric chain partition
   and derives the exact unmarked `(a, b)` and `a`-zero counts `corollary4_2_part1` and
   `corollary4_2_part2`.
-/

set_option autoImplicit false

namespace PNP.BCS13SymmetricChainCore

open PNP.ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit tc0EvalGates tc0GateDepth tc0Depths ltfWireSum)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)

/-! ## Section 1: `MarkedBit`, `DTKStep`, Confluence, & `dtkMark` Order-Independence -/

/-- A single bit equipped with its De Bruijn–Tengbergen–Kruyswijk marking flag. -/
structure MarkedBit where
  -- Boolean bit value (`false` for `0`, `true` for `1`).
  bit : Bool
  -- Whether this position has been marked in a `1`-before-`0` pairing step.
  marked : Bool
  deriving DecidableEq, Repr

/-- Initializes a binary list into all-unmarked `MarkedBit` entries. -/
def initMarked (x : List Bool) : List MarkedBit :=
  x.map fun b => ⟨b, false⟩

/-- Exact length of `initMarked x`. -/
@[simp] theorem initMarked_length (x : List Bool) : (initMarked x).length = x.length := by simp [initMarked]

/-- Element access on `initMarked x`. -/
@[simp] theorem initMarked_getElem (x : List Bool) (i : Nat) (hi : i < (initMarked x).length) :
    GetElem.getElem (initMarked x) i hi = MarkedBit.mk (x[i]'(by simpa using hi)) false := by
  simp [initMarked]

/-- Extracts the original bit list from a `List MarkedBit`. -/
def markedBits (s : List MarkedBit) : List Bool :=
  s.map MarkedBit.bit

/-- `markedBits` of `initMarked x` recovers `x`. -/
@[simp] theorem markedBits_initMarked (x : List Bool) : markedBits (initMarked x) = x := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [markedBits, initMarked] at ih ⊢; exact ih

/-- `markedBits` distributes over `List.append`. -/
@[simp] theorem markedBits_append (s₁ s₂ : List MarkedBit) :
    markedBits (s₁ ++ s₂) = markedBits s₁ ++ markedBits s₂ := by
  simp [markedBits]

/-- Extracts the Boolean marking flags from a `List MarkedBit`. -/
def markedMask (s : List MarkedBit) : List Bool :=
  s.map MarkedBit.marked

/-- Extracts the subsequence of unmarked bits from a `List MarkedBit`. -/
def unmarkedBits (s : List MarkedBit) : List Bool :=
  (s.filter fun m => !m.marked).map MarkedBit.bit

/-- Counts the remaining unmarked positions in a `List MarkedBit`. -/
def unmarkedCount (s : List MarkedBit) : Nat :=
  (s.filter fun m => !m.marked).length

/-- `unmarkedCount s ≤ s.length`. -/
theorem unmarkedCount_le_length (s : List MarkedBit) : unmarkedCount s ≤ s.length :=
  List.length_filter_le _ _

/-- Counts unmarked occurrences of bit `b` in `s`. -/
def countUnmarked (s : List MarkedBit) (b : Bool) : Nat :=
  (unmarkedBits s).count b

/-- Sets the `marked` flag at position `idx` of `s` to `true`, preserving all bits. -/
def markOneAt : List MarkedBit → Nat → List MarkedBit
  | [], _ => []
  | m :: ms, 0 => { m with marked := true } :: ms
  | m :: ms, idx + 1 => m :: markOneAt ms idx

/-- `markOneAt` preserves list length. -/
@[simp] theorem markOneAt_length (s : List MarkedBit) (idx : Nat) :
    (markOneAt s idx).length = s.length := by
  induction s generalizing idx with
  | nil => rfl
  | cons m ms ih => cases idx <;> simp [markOneAt, ih]

/-- Element lookup in `markOneAt s idx`. -/
theorem markOneAt_getElem (s : List MarkedBit) (idx k : Nat)
    (hk : k < (markOneAt s idx).length) :
    GetElem.getElem (markOneAt s idx) k hk =
      if k = idx then { s[k]'(by simpa using hk) with marked := true }
      else s[k]'(by simpa using hk) := by
  induction s generalizing idx k with
  | nil => simp at hk
  | cons m ms ih =>
      cases idx with
      | zero =>
          cases k with
          | zero => rfl
          | succ k' =>
              have hk' : k' < ms.length := by simp only [markOneAt, List.length_cons] at hk; omega
              change ms[k']'hk' = if k' + 1 = 0 then _ else ms[k']'hk'
              simp
      | succ idx' =>
          cases k with
          | zero =>
              change m = if 0 = idx' + 1 then _ else m
              simp
          | succ k' =>
              have hk' : k' < (markOneAt ms idx').length := by simp only [markOneAt, List.length_cons] at hk; omega
              change GetElem.getElem (markOneAt ms idx') k' hk' =
                if k' + 1 = idx' + 1 then { ms[k']'(by simpa using hk') with marked := true }
                else ms[k']'(by simpa using hk')
              rw [ih idx' k' hk']; by_cases h : k' = idx' <;> simp [h]

/-- `markOneAt` preserves `markedBits` identically. -/
@[simp] theorem markedBits_markOneAt (s : List MarkedBit) (idx : Nat) :
    markedBits (markOneAt s idx) = markedBits s := by
  induction s generalizing idx with
  | nil => rfl
  | cons m ms ih =>
      cases idx with
      | zero => rfl
      | succ idx' =>
          simp only [markOneAt, markedBits, List.map_cons]
          congr 1; exact ih idx'

/-- Marking an unmarked entry decreases `unmarkedCount` by `1`. -/
theorem unmarkedCount_markOneAt (s : List MarkedBit) (idx : Nat) (hi : idx < s.length)
    (hu : (s[idx]).marked = false) :
    unmarkedCount (markOneAt s idx) + 1 = unmarkedCount s := by
  induction s generalizing idx with
  | nil => simp at hi
  | cons m ms ih =>
      cases idx with
      | zero =>
          have hm : m.marked = false := by simpa using hu
          simp [markOneAt, unmarkedCount, hm]
      | succ idx' =>
          have hi' : idx' < ms.length := by simpa using hi
          have hu' : (ms[idx']).marked = false := by simpa using hu
          have hsub := ih idx' hi' hu'
          cases hm : m.marked <;> simp [markOneAt, unmarkedCount, hm] at hsub ⊢ <;> omega

/-- Marks positions `i` and `j` in `s` while preserving all bits and prior markings. -/
def markPairAt (s : List MarkedBit) (i j : Nat) : List MarkedBit :=
  markOneAt (markOneAt s i) j

/-- `markPairAt` preserves list length. -/
@[simp] theorem markPairAt_length (s : List MarkedBit) (i j : Nat) :
    (markPairAt s i j).length = s.length := by
  simp [markPairAt]

/-- Element lookup in `markPairAt s i j`. -/
theorem markPairAt_getElem (s : List MarkedBit) (i j k : Nat)
    (hk : k < (markPairAt s i j).length) :
    GetElem.getElem (markPairAt s i j) k hk =
      if k = i ∨ k = j then { s[k]'(by simpa using hk) with marked := true }
      else s[k]'(by simpa using hk) := by
  have hk1 : k < (markOneAt s i).length := by simpa [markPairAt] using hk
  change GetElem.getElem (markOneAt (markOneAt s i) j) k hk = _
  rw [markOneAt_getElem (markOneAt s i) j k hk, markOneAt_getElem s i k hk1]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
  split_ifs <;> rfl

/-- `markPairAt` preserves `markedBits` identically. -/
@[simp] theorem markedBits_markPairAt (s : List MarkedBit) (i j : Nat) :
    markedBits (markPairAt s i j) = markedBits s := by
  simp [markPairAt]

/-- `markPairAt` commutes unconditionally across arbitrary index pairs. -/
theorem markPairAt_comm (s : List MarkedBit) (i₁ j₁ i₂ j₂ : Nat) :
    markPairAt (markPairAt s i₁ j₁) i₂ j₂ = markPairAt (markPairAt s i₂ j₂) i₁ j₁ := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    have hL : k < (markPairAt s i₁ j₁).length := by simpa using h1
    have hR : k < (markPairAt s i₂ j₂).length := by simpa using h2
    change GetElem.getElem (markPairAt (markPairAt s i₁ j₁) i₂ j₂) k h1 =
      GetElem.getElem (markPairAt (markPairAt s i₂ j₂) i₁ j₁) k h2
    rw [markPairAt_getElem _ i₂ j₂ k h1, markPairAt_getElem s i₁ j₁ k hL,
      markPairAt_getElem _ i₁ j₁ k h2, markPairAt_getElem s i₂ j₂ k hR]
    by_cases hA : k = i₁ ∨ k = j₁ <;> by_cases hB : k = i₂ ∨ k = j₂ <;> simp [hA, hB]

/-- Valid DTK marking pair `(i, j)` in `s`: `i < j`, `s[i] = ⟨1, false⟩`, `s[j] = ⟨0, false⟩`,
and every intermediate position `k` (`i < k < j`) is already marked. -/
def ValidDTKPair (s : List MarkedBit) (i j : Nat) : Prop :=
  i < j ∧ ∃ hi : i < s.length, ∃ hj : j < s.length,
    s[i] = ⟨true, false⟩ ∧ s[j] = ⟨false, false⟩ ∧
    ∀ k (hk : k < s.length), i < k → k < j → (s[k]).marked = true

/-- Single DTK `10`-marking reduction step `s ⟶ s'`. -/
def DTKStep (s s' : List MarkedBit) : Prop :=
  ∃ i j, ValidDTKPair s i j ∧ s' = markPairAt s i j

/-- Reflexive-transitive closure of `DTKStep`. -/
inductive DTKReach : List MarkedBit → List MarkedBit → Prop where
  -- Zero-step reflexivity.
  | refl (s : List MarkedBit) : DTKReach s s
  -- Prepend one `DTKStep`.
  | step {s₁ s₂ s₃ : List MarkedBit} : DTKStep s₁ s₂ → DTKReach s₂ s₃ → DTKReach s₁ s₃

/-- Transitivity of `DTKReach`. -/
theorem DTKReach.trans {s₁ s₂ s₃ : List MarkedBit}
    (h12 : DTKReach s₁ s₂) (h23 : DTKReach s₂ s₃) : DTKReach s₁ s₃ := by
  induction h12 with
  | refl _ => exact h23
  | step h _ ih => exact .step h (ih h23)

/-- A configuration is terminal when no valid DTK `10`-pair remains. -/
def DTKTerminal (s : List MarkedBit) : Prop :=
  ∀ i j, ¬ ValidDTKPair s i j

/-- Two distinct valid DTK pairs in the same configuration are interval-disjoint. -/
theorem validDTKPair_disjoint {s : List MarkedBit} {i₁ j₁ i₂ j₂ : Nat}
    (h₁ : ValidDTKPair s i₁ j₁) (h₂ : ValidDTKPair s i₂ j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) : j₁ < i₂ ∨ j₂ < i₁ := by
  rcases h₁ with ⟨hij₁, hi₁, hj₁, hs₁i, hs₁j, hmid₁⟩
  rcases h₂ with ⟨hij₂, hi₂, hj₂, hs₂i, hs₂j, hmid₂⟩
  have hi₁_ne_j₂ : i₁ ≠ j₂ := fun h => by
    subst h; rw [hs₁i] at hs₂j; cases hs₂j
  have hj₁_ne_i₂ : j₁ ≠ i₂ := fun h => by
    subst h; rw [hs₁j] at hs₂i; cases hs₂i
  have hi_eq_imp : i₁ = i₂ → j₁ = j₂ := by
    intro hi_eq; subst hi_eq
    by_contra hj_ne
    rcases lt_or_gt_of_ne hj_ne with hlt | hlt
    · have hm := hmid₂ j₁ hj₁ hij₁ hlt
      rw [hs₁j] at hm; cases hm
    · have hm := hmid₁ j₂ hj₂ hij₂ hlt
      rw [hs₂j] at hm; cases hm
  have hj_eq_imp : j₁ = j₂ → i₁ = i₂ := by
    intro hj_eq; subst hj_eq
    by_contra hi_ne
    rcases lt_or_gt_of_ne hi_ne with hlt | hlt
    · have hm := hmid₁ i₂ hi₂ hlt hij₂
      rw [hs₂i] at hm; cases hm
    · have hm := hmid₂ i₁ hi₁ hlt hij₁
      rw [hs₁i] at hm; cases hm
  have hi_ne : i₁ ≠ i₂ := fun h => hne (Prod.ext h (hi_eq_imp h))
  have hj_ne : j₁ ≠ j₂ := fun h => hne (Prod.ext (hj_eq_imp h) h)
  have hnot1 : ¬ (i₁ < i₂ ∧ i₂ < j₁) := fun ⟨ha, hb⟩ => by
    have hm := hmid₁ i₂ hi₂ ha hb; rw [hs₂i] at hm; cases hm
  have hnot2 : ¬ (i₂ < i₁ ∧ i₁ < j₂) := fun ⟨ha, hb⟩ => by
    have hm := hmid₂ i₁ hi₁ ha hb; rw [hs₁i] at hm; cases hm
  omega

/-- Valid DTK pairs remain valid after marking any interval-disjoint pair. -/
theorem validDTKPair_markPairAt_of_disjoint {s : List MarkedBit} {i₁ j₁ i₂ j₂ : Nat}
    (hij₁ : i₁ < j₁) (h₂ : ValidDTKPair s i₂ j₂) (hdisj : j₁ < i₂ ∨ j₂ < i₁) :
    ValidDTKPair (markPairAt s i₁ j₁) i₂ j₂ := by
  rcases h₂ with ⟨hij₂, hi₂, hj₂, hs₂i, hs₂j, hmid₂⟩
  have hi₂' : i₂ < (markPairAt s i₁ j₁).length := by simpa using hi₂
  have hj₂' : j₂ < (markPairAt s i₁ j₁).length := by simpa using hj₂
  refine ⟨hij₂, hi₂', hj₂', ?_, ?_, ?_⟩
  · rw [markPairAt_getElem s i₁ j₁ i₂ hi₂']
    have hnot : ¬ (i₂ = i₁ ∨ i₂ = j₁) := by omega
    simp [hnot, hs₂i]
  · rw [markPairAt_getElem s i₁ j₁ j₂ hj₂']
    have hnot : ¬ (j₂ = i₁ ∨ j₂ = j₁) := by omega
    simp [hnot, hs₂j]
  · intro k hk hlo hhi
    rw [markPairAt_getElem s i₁ j₁ k hk]
    split_ifs
    · rfl
    · exact hmid₂ k (by simpa using hk) hlo hhi

/-- Strict one-step diamond property for `DTKStep`. -/
theorem dtkStep_diamond {s s₁ s₂ : List MarkedBit}
    (h₁ : DTKStep s s₁) (h₂ : DTKStep s s₂) :
    s₁ = s₂ ∨ ∃ s₃, DTKStep s₁ s₃ ∧ DTKStep s₂ s₃ := by
  rcases h₁ with ⟨i₁, j₁, hp₁, rfl⟩
  rcases h₂ with ⟨i₂, j₂, hp₂, rfl⟩
  by_cases hsame : (i₁, j₁) = (i₂, j₂)
  · left; rcases Prod.ext_iff.mp hsame with ⟨rfl, rfl⟩; rfl
  · right
    have hdisj := validDTKPair_disjoint hp₁ hp₂ hsame; refine ⟨markPairAt (markPairAt s i₁ j₁) i₂ j₂, ?_, ?_⟩
    · exact ⟨i₂, j₂, validDTKPair_markPairAt_of_disjoint hp₁.1 hp₂ hdisj, rfl⟩
    · exact ⟨i₁, j₁, validDTKPair_markPairAt_of_disjoint hp₂.1 hp₁ hdisj.symm,
        markPairAt_comm s i₁ j₁ i₂ j₂⟩

/-- Every `DTKStep` preserves `markedBits` and length. -/
theorem dtkStep_bits_and_length {s s' : List MarkedBit} (h : DTKStep s s') :
    markedBits s' = markedBits s ∧ s'.length = s.length := by
  rcases h with ⟨i, j, _, rfl⟩
  exact ⟨markedBits_markPairAt s i j, markPairAt_length s i j⟩

/-- Every `DTKReach` preserves `markedBits` and length. -/
theorem dtkReach_bits_and_length {s s' : List MarkedBit} (h : DTKReach s s') :
    markedBits s' = markedBits s ∧ s'.length = s.length := by
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step hs _ ih =>
      have h1 := dtkStep_bits_and_length hs; exact ⟨ih.1.trans h1.1, ih.2.trans h1.2⟩

/-- Every `DTKStep` strictly decreases `unmarkedCount` by `2`. -/
theorem dtkStep_unmarkedCount {s s' : List MarkedBit} (h : DTKStep s s') :
    unmarkedCount s' + 2 = unmarkedCount s := by
  rcases h with ⟨i, j, ⟨hij, hi, hj, hsi, hsj, _⟩, rfl⟩
  have hui : (s[i]).marked = false := by simp [hsi]
  have hj1 : j < (markOneAt s i).length := by simpa using hj
  have huj : (GetElem.getElem (markOneAt s i) j hj1).marked = false := by
    rw [markOneAt_getElem s i j hj1]
    have hne : j ≠ i := by omega
    simp [hne, hsj]
  have h1 := unmarkedCount_markOneAt s i hi hui; have h2 := unmarkedCount_markOneAt (markOneAt s i) j hj1 huj
  rw [markPairAt]; omega

/-- Deterministic left-to-right scan locating the leftmost valid DTK `10`-pair. -/
def findDTKPairAux : List MarkedBit → Nat → Option Nat → Option (Nat × Nat)
  | [], _, _ => none
  | m :: rest, idx, last1 =>
      if m.marked then findDTKPairAux rest (idx + 1) last1
      else if m.bit then findDTKPairAux rest (idx + 1) (some idx)
      else match last1 with
        | some i => some (i, idx)
        | none => findDTKPairAux rest (idx + 1) none

/-- Soundness invariant for `findDTKPairAux`. -/
theorem findDTKPairAux_spec (orig : List MarkedBit) :
    ∀ (rest : List MarkedBit) (idx : Nat) (last1 : Option Nat),
      idx + rest.length = orig.length →
      (∀ k (hk : k < rest.length) (hko : idx + k < orig.length), rest[k] = orig[idx + k]) →
      (∀ a b, ValidDTKPair orig a b → idx ≤ b) →
      (match last1 with
        | none => ∀ k, k < idx → ∀ (hko : k < orig.length), orig[k] = ⟨true, false⟩ →
            ∃ k', k < k' ∧ k' < idx ∧ ∃ hk' : k' < orig.length, (orig[k']).marked = false
        | some i => i < idx ∧ ∃ hi : i < orig.length, orig[i] = ⟨true, false⟩ ∧
            ∀ k (hk : k < orig.length), i < k → k < idx → (orig[k]).marked = true) →
      (∀ i j, findDTKPairAux rest idx last1 = some (i, j) → ValidDTKPair orig i j) ∧
      (findDTKPairAux rest idx last1 = none →
        ∀ i j, ValidDTKPair orig i j → False) := by
  intro rest
  induction rest with
  | nil =>
      intro idx last1 hlen _ hle _
      have hidx : idx = orig.length := by simpa using hlen
      subst hidx
      constructor
      · intro i j h; simp [findDTKPairAux] at h
      · intro _ i j hp
        have := hle i j hp; have hj := hp.2.2.1; omega
  | cons m ms ih =>
      intro idx last1 hlen hslice hle hinv
      have hlen_c : idx + (ms.length + 1) = orig.length := by simpa using hlen
      have hidx_o : idx < orig.length := by omega
      have hm_eq : m = orig[idx] := by
        have h0 := hslice 0 (by simp) hidx_o
        simpa using h0
      have hslice_ms : ∀ k (hk : k < ms.length) (hko : (idx + 1) + k < orig.length),
          ms[k] = orig[(idx + 1) + k] := fun k hk hko => by
        have h := hslice (k + 1) (by simp; omega) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using h
      by_cases hm_mk : m.marked = true
      · have hle_next : ∀ a b, ValidDTKPair orig a b → idx + 1 ≤ b := by
          intro a b hp
          have hge := hle a b hp
          by_contra hlt
          have hbe : b = idx := by omega
          subst hbe
          have hsb := hp.2.2.2.2.1; have hsb' : m = ⟨false, false⟩ := hm_eq.trans hsb; rw [hsb'] at hm_mk; cases hm_mk
        cases last1 with
        | none =>
            have hinv_next : ∀ k (hk : k < idx + 1) (hko : k < orig.length),
                orig[k] = ⟨true, false⟩ →
                ∃ k', k < k' ∧ k' < idx + 1 ∧ ∃ hk' : k' < orig.length, (orig[k']).marked = false := by
              intro k hk hko hsk; by_cases hkidx : k = idx
              · subst hkidx
                have hsk' : m = ⟨true, false⟩ := hm_eq.trans hsk; rw [hsk'] at hm_mk; cases hm_mk
              · rcases hinv k (by omega) hko hsk with ⟨k', h1, h2, hk', h3⟩
                exact ⟨k', h1, by omega, hk', h3⟩
            have hih := ih (idx + 1) none (by omega) hslice_ms hle_next hinv_next
            simpa [findDTKPairAux, hm_mk] using hih
        | some i =>
            rcases hinv with ⟨h1, hio, h2, h3⟩
            have hinv_next : i < idx + 1 ∧ ∃ hi : i < orig.length, orig[i] = ⟨true, false⟩ ∧
                ∀ k (hk : k < orig.length), i < k → k < idx + 1 → (orig[k]).marked = true := by
              refine ⟨by omega, hio, h2, fun k hk hlo hhi => ?_⟩
              by_cases hkidx : k = idx
              · subst hkidx
                exact hm_eq ▸ hm_mk
              · exact h3 k hk hlo (by omega)
            have hih := ih (idx + 1) (some i) (by omega) hslice_ms hle_next hinv_next
            simpa [findDTKPairAux, hm_mk] using hih
      · have hm_umk : m.marked = false := Bool.eq_false_iff.mpr hm_mk
        by_cases hm_bit : m.bit = true
        · have h1_eq : orig[idx] = ⟨true, false⟩ := by
            rw [← hm_eq]; cases m; simp_all
          have hle_next : ∀ a b, ValidDTKPair orig a b → idx + 1 ≤ b := by
            intro a b hp
            have hge := hle a b hp
            by_contra hlt
            have hbe : b = idx := by omega
            subst hbe
            have hsb := hp.2.2.2.2.1; rw [h1_eq] at hsb; cases hsb
          have hinv_next : idx < idx + 1 ∧ ∃ hi : idx < orig.length,
              orig[idx] = ⟨true, false⟩ ∧
              ∀ k (hk : k < orig.length), idx < k → k < idx + 1 → (orig[k]).marked = true :=
            ⟨Nat.lt_succ_self idx, hidx_o, h1_eq, fun k _ h1 h2 => by omega⟩
          have hih := ih (idx + 1) (some idx) (by omega) hslice_ms hle_next hinv_next
          simpa [findDTKPairAux, hm_mk, hm_bit] using hih
        · have hm_fbit : m.bit = false := Bool.eq_false_iff.mpr hm_bit
          have h0_eq : orig[idx] = ⟨false, false⟩ := by rw [← hm_eq]; cases m; simp_all
          cases last1 with
          | none =>
              have hle_next : ∀ a b, ValidDTKPair orig a b → idx + 1 ≤ b := by
                intro a b hp
                have hge := hle a b hp
                by_contra hlt
                have hbe : b = idx := by omega
                subst hbe
                rcases hp with ⟨hab, hao, hbo, hsa, hsb, hmid⟩
                rcases hinv a hab hao hsa with ⟨k', h1, h2, hk', h3⟩
                have hm := hmid k' hk' h1 h2; rw [h3] at hm; cases hm
              have hinv_next : ∀ k (hk : k < idx + 1) (hko : k < orig.length),
                  orig[k] = ⟨true, false⟩ →
                  ∃ k', k < k' ∧ k' < idx + 1 ∧ ∃ hk' : k' < orig.length, (orig[k']).marked = false := by
                intro k hk hko hsk; by_cases hkidx : k = idx
                · subst hkidx; rw [h0_eq] at hsk; cases hsk
                · rcases hinv k (by omega) hko hsk with ⟨k', h1, h2, hk', h3⟩
                  exact ⟨k', h1, by omega, hk', h3⟩
              have hih := ih (idx + 1) none (by omega) hslice_ms hle_next hinv_next
              simpa [findDTKPairAux, hm_mk, hm_bit] using hih
          | some i =>
              rcases hinv with ⟨hi_lt, hio, hsi, hmid⟩
              have hvalid : ValidDTKPair orig i idx := ⟨hi_lt, hio, hidx_o, hsi, h0_eq, hmid⟩
              constructor
              · intro a b hab
                simp only [findDTKPairAux, hm_umk, Bool.false_eq_true, ↓reduceIte,
                  hm_fbit, Option.some.injEq, Prod.mk.injEq] at hab
                rcases hab with ⟨rfl, rfl⟩
                exact hvalid
              · intro hnone
                simp [findDTKPairAux, hm_umk, hm_fbit] at hnone

/-- Finds the leftmost valid DTK `10`-pair in `s`, if one exists. -/
def findDTKPair? (s : List MarkedBit) : Option (Nat × Nat) :=
  findDTKPairAux s 0 none

/-- `findDTKPair? s = some (i, j)` implies `ValidDTKPair s i j`, and `none` implies `DTKTerminal s`. -/
theorem findDTKPair?_spec (s : List MarkedBit) :
    (∀ i j, findDTKPair? s = some (i, j) → ValidDTKPair s i j) ∧
    (findDTKPair? s = none → DTKTerminal s) := by
  have h := findDTKPairAux_spec s s 0 none (by simp) (fun k hk hko => by simp)
    (fun a b hp => Nat.zero_le b) (fun k hk _ => by omega)
  exact ⟨h.1, fun hn i j hp => h.2 hn i j hp⟩

/-- Fuel-bounded deterministic DTK reduction loop. -/
def dtkFinishFuel : Nat → List MarkedBit → List MarkedBit
  | 0, s => s
  | fuel + 1, s =>
      match findDTKPair? s with
      | none => s
      | some (i, j) => dtkFinishFuel fuel (markPairAt s i j)

/-- Deterministic DTK completion starting from an arbitrary `List MarkedBit`. -/
def dtkFinish (s : List MarkedBit) : List MarkedBit :=
  dtkFinishFuel s.length s

/-- Canonical DTK marking of a Boolean string `x`. -/
def dtkMark (x : List Bool) : List MarkedBit :=
  dtkFinish (initMarked x)

/-- `dtkFinishFuel fuel s` is always reachable via `DTKReach` and terminal when `unmarkedCount s ≤ fuel`. -/
theorem dtkFinishFuel_spec :
    ∀ (fuel : Nat) (s : List MarkedBit),
      DTKReach s (dtkFinishFuel fuel s) ∧
      (unmarkedCount s ≤ fuel → DTKTerminal (dtkFinishFuel fuel s))
  | 0, s => ⟨.refl s, fun h0 i j hp => by
      rcases hp with ⟨hij, hi, hj, hsi, hsj, _⟩
      simp only [dtkFinishFuel] at hi hj hsi hsj
      have hum : (!s[i].marked) = true := by simp [hsi]
      have hmem : s[i] ∈ s.filter (fun m => !m.marked) := List.mem_filter.mpr ⟨List.getElem_mem hi, hum⟩
      have hpos : 0 < unmarkedCount s := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem); omega⟩
  | fuel + 1, s => by
      cases hfind : findDTKPair? s with
      | none => simp only [dtkFinishFuel, hfind]; exact ⟨.refl s, fun _ => (findDTKPair?_spec s).2 hfind⟩
      | some p =>
          rcases p with ⟨i, j⟩
          have hp : ValidDTKPair s i j := (findDTKPair?_spec s).1 i j hfind
          have hstep : DTKStep s (markPairAt s i j) := ⟨i, j, hp, rfl⟩
          have hcnt : unmarkedCount (markPairAt s i j) + 2 = unmarkedCount s := dtkStep_unmarkedCount hstep
          have ih := dtkFinishFuel_spec fuel (markPairAt s i j); simp only [dtkFinishFuel, hfind]
          exact ⟨.step hstep ih.1, fun hle => ih.2 (by omega)⟩

/-- `dtkFinish s` is reachable from `s` and is always terminal. -/
theorem dtkFinish_spec (s : List MarkedBit) :
    DTKReach s (dtkFinish s) ∧ DTKTerminal (dtkFinish s) :=
  let h := dtkFinishFuel_spec s.length s
  ⟨h.1, h.2 (unmarkedCount_le_length s)⟩

/-- `dtkMark x` is reachable from `initMarked x` and terminal. -/
theorem dtkMark_reach_and_terminal (x : List Bool) :
    DTKReach (initMarked x) (dtkMark x) ∧ DTKTerminal (dtkMark x) :=
  dtkFinish_spec (initMarked x)

/-- Exact length of `dtkMark x`. -/
@[simp] theorem dtkMark_length (x : List Bool) : (dtkMark x).length = x.length := by
  have h := (dtkReach_bits_and_length (dtkMark_reach_and_terminal x).1).2; simpa using h

/-- `markedBits (dtkMark x) = x`. -/
@[simp] theorem markedBits_dtkMark (x : List Bool) : markedBits (dtkMark x) = x := by
  have h := (dtkReach_bits_and_length (dtkMark_reach_and_terminal x).1).1; simpa using h

/-- **DTK Order-Independence (`dtkReach_unique_terminal`):**
Any two terminal configurations reachable from `s` via arbitrary `DTKStep` sequences are identical. -/
theorem dtkReach_unique_terminal_aux (N : Nat) :
    ∀ s t₁ t₂ : List MarkedBit, unmarkedCount s ≤ N →
      DTKReach s t₁ → DTKTerminal t₁ → DTKReach s t₂ → DTKTerminal t₂ → t₁ = t₂ := by
  induction N with
  | zero =>
      intro s t₁ t₂ hN h1 ht1 h2 ht2
      have h0 : unmarkedCount s = 0 := Nat.eq_zero_of_le_zero hN
      cases h1 with
      | refl _ =>
          cases h2 with
          | refl _ => rfl
          | step hs _ => have hc := dtkStep_unmarkedCount hs; omega
      | step hs _ => have hc := dtkStep_unmarkedCount hs; omega
  | succ N ih =>
      intro s t₁ t₂ hN h1 ht1 h2 ht2
      match h1, h2 with
      | .refl _, .refl _ => rfl
      | .refl _, .step hs _ =>
          rcases hs with ⟨i, j, hp, _⟩
          exact absurd hp (ht1 i j)
      | .step hs _, .refl _ =>
          rcases hs with ⟨i, j, hp, _⟩
          exact absurd hp (ht2 i j)
      | @DTKReach.step _ s₁' _ hs₁ hr₁, @DTKReach.step _ s₂' _ hs₂ hr₂ =>
          have hc₁ : unmarkedCount s₁' ≤ N := by
            have hd := dtkStep_unmarkedCount hs₁; omega
          rcases dtkStep_diamond hs₁ hs₂ with rfl | ⟨s₃, h₁₃, h₂₃⟩
          · exact ih s₁' t₁ t₂ hc₁ hr₁ ht1 hr₂ ht2
          · have hc₂ : unmarkedCount s₂' ≤ N := by
              have hd := dtkStep_unmarkedCount hs₂; omega
            let t₃ := dtkFinish s₃
            have ht₃ := dtkFinish_spec s₃; have heq₁ : t₁ = t₃ := ih s₁' t₁ t₃ hc₁ hr₁ ht1 (.step h₁₃ ht₃.1) ht₃.2
            have heq₂ : t₂ = t₃ := ih s₂' t₂ t₃ hc₂ hr₂ ht2 (.step h₂₃ ht₃.1) ht₃.2; exact heq₁.trans heq₂.symm

/-- **Uniqueness of Terminal DTK Markings:**
Any terminal configuration reachable from `s` equals `dtkFinish s`. -/
theorem dtkReach_eq_dtkFinish {s t : List MarkedBit}
    (hr : DTKReach s t) (ht : DTKTerminal t) : t = dtkFinish s :=
  dtkReach_unique_terminal_aux (unmarkedCount s) s t (dtkFinish s) le_rfl
    hr ht (dtkFinish_spec s).1 (dtkFinish_spec s).2

/-- Any terminal configuration reachable from `initMarked x` equals `dtkMark x`. -/
theorem dtkMark_eq_of_terminal {x : List Bool} {t : List MarkedBit}
    (hr : DTKReach (initMarked x) t) (ht : DTKTerminal t) : t = dtkMark x :=
  dtkReach_eq_dtkFinish hr ht

/-- Lifting `DTKStep` inside `u ++ s ++ v`. -/
theorem dtkStep_append_mid (u v : List MarkedBit) {s s' : List MarkedBit}
    (h : DTKStep s s') : DTKStep (u ++ s ++ v) (u ++ s' ++ v) := by
  rcases h with ⟨i, j, ⟨hij, hi, hj, hsi, hsj, hmid⟩, rfl⟩
  have hi' : u.length + i < (u ++ s ++ v).length := by simp; omega
  have hj' : u.length + j < (u ++ s ++ v).length := by simp; omega
  refine ⟨u.length + i, u.length + j, ⟨by omega, hi', hj', ?_, ?_, ?_⟩, ?_⟩
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simpa using hsi
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simpa using hsj
  · intro k hk hlo hhi
    rw [List.getElem_append_left (by simp at hk ⊢; omega), List.getElem_append_right (by omega)]
    exact hmid (k - u.length) (by omega) (by omega) (by omega)
  · apply List.ext_getElem
    · simp
    · intro k h1 _
      have hk : k < (u ++ s ++ v).length := by simpa using h1
      have h1' : k < (markPairAt (u ++ s ++ v) (u.length + i) (u.length + j)).length := by simpa using hk
      rw [markPairAt_getElem (u ++ s ++ v) (u.length + i) (u.length + j) k h1']; by_cases hku : k < u.length
      · have hne : ¬ (k = u.length + i ∨ k = u.length + j) := by omega
        simp only [hne, ↓reduceIte]
        have hk1 : k < (u ++ s).length := by simp only [List.length_append]; omega
        have hk2 : k < (u ++ markPairAt s i j).length := by simp only [List.length_append]; omega
        rw [List.getElem_append_left hk1, List.getElem_append_left hk2,
          List.getElem_append_left hku, List.getElem_append_left hku]
      · by_cases hkus : k < u.length + s.length
        · have hk_s : k - u.length < s.length := by omega
          have hk_s' : k - u.length < (markPairAt s i j).length := by simpa using hk_s
          have hk1 : k < (u ++ s).length := by simp only [List.length_append]; omega
          have hk2 : k < (u ++ markPairAt s i j).length := by simp only [List.length_append, markPairAt_length]; omega
          rw [List.getElem_append_left hk1, List.getElem_append_left hk2]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          change GetElem.getElem (markPairAt s i j) (k - u.length) hk_s' =
            if k = u.length + i ∨ k = u.length + j then { s[k - u.length] with marked := true }
            else s[k - u.length]
          rw [markPairAt_getElem s i j (k - u.length) hk_s']; by_cases h_ij : k - u.length = i ∨ k - u.length = j
          · have h_k : k = u.length + i ∨ k = u.length + j := by omega
            simp [h_ij, h_k]
          · have h_k : ¬ (k = u.length + i ∨ k = u.length + j) := by omega
            simp [h_ij, h_k]
        · have hne : ¬ (k = u.length + i ∨ k = u.length + j) := by omega
          simp only [hne, ↓reduceIte]
          have hk1 : (u ++ s).length ≤ k := by simp only [List.length_append]; omega
          have hk2 : (u ++ markPairAt s i j).length ≤ k := by simp only [List.length_append, markPairAt_length]; omega
          rw [List.getElem_append_right hk1, List.getElem_append_right hk2]
          congr 1; simp only [List.length_append, markPairAt_length]

/-- Lifting `DTKReach` inside `u ++ s ++ v`. -/
theorem dtkReach_append_mid (u v : List MarkedBit) {s s' : List MarkedBit}
    (h : DTKReach s s') : DTKReach (u ++ s ++ v) (u ++ s' ++ v) := by
  induction h with
  | refl _ => exact .refl _
  | step hs _ ih => exact .step (dtkStep_append_mid u v hs) ih

/-- `initMarked` distributes over list append. -/
@[simp] theorem initMarked_append (x y : List Bool) :
    initMarked (x ++ y) = initMarked x ++ initMarked y := by
  simp [initMarked]

/-- **Three-Stage Prefix–Suffix DTK Marking Commutation (`dtkMark_three_stage`):**
Marking `pref` and `suff` independently before finishing the combined string yields `dtkMark (pref ++ [b] ++ suff)`. -/
theorem dtkMark_three_stage (pref suff : List Bool) (b : Bool) :
    dtkMark (pref ++ [b] ++ suff) =
      dtkFinish (dtkMark pref ++ [⟨b, false⟩] ++ dtkMark suff) := by
  have h1 : DTKReach (initMarked pref ++ [⟨b, false⟩] ++ initMarked suff)
      (dtkMark pref ++ [⟨b, false⟩] ++ initMarked suff) :=
    dtkReach_append_mid [] ([⟨b, false⟩] ++ initMarked suff) (dtkMark_reach_and_terminal pref).1
      |> fun hr => by simpa [List.append_assoc] using hr
  have h2 : DTKReach (dtkMark pref ++ [⟨b, false⟩] ++ initMarked suff)
      (dtkMark pref ++ [⟨b, false⟩] ++ dtkMark suff) :=
    dtkReach_append_mid (dtkMark pref ++ [⟨b, false⟩]) [] (dtkMark_reach_and_terminal suff).1
      |> fun hr => by simpa [List.append_assoc] using hr
  have hinit : initMarked (pref ++ [b] ++ suff) =
      initMarked pref ++ [⟨b, false⟩] ++ initMarked suff := by
    simp [initMarked, List.append_assoc]
  have hr : DTKReach (initMarked (pref ++ [b] ++ suff))
      (dtkFinish (dtkMark pref ++ [⟨b, false⟩] ++ dtkMark suff)) := by
    rw [hinit]; exact (h1.trans h2).trans (dtkFinish_spec _).1
  exact (dtkMark_eq_of_terminal hr (dtkFinish_spec _).2).symm

/-- In a `DTKTerminal` configuration, no unmarked `1` ever precedes an unmarked `0`. -/
theorem dtkTerminal_no_10_unmarked {s : List MarkedBit} (ht : DTKTerminal s) :
    ∀ d i j (hi : i < s.length) (hj : j < s.length),
      i < j → j - i = d → s[i] = ⟨true, false⟩ → s[j] = ⟨false, false⟩ → False := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro i j hi hj hij hd hsi hsj; by_cases hmid : ∀ k (hk : k < s.length), i < k → k < j → (s[k]).marked = true
      · exact ht i j ⟨hij, hi, hj, hsi, hsj, hmid⟩
      · push Not at hmid
        rcases hmid with ⟨k, hk, hlo, hhi, hmk⟩
        have hkm : (s[k]).marked = false := Bool.eq_false_iff.mpr hmk
        cases hkb : (s[k]).bit with
        | true =>
            have hsk : s[k] = ⟨true, false⟩ := by
              rcases hsk_e : s[k] with ⟨b, mk⟩
              rw [hsk_e] at hkb hkm; dsimp only at hkb hkm; subst b mk; rfl
            exact ih (j - k) (by omega) k j hk hj hhi rfl hsk hsj
        | false =>
            have hsk : s[k] = ⟨false, false⟩ := by
              rcases hsk_e : s[k] with ⟨b, mk⟩
              rw [hsk_e] at hkb hkm; dsimp only at hkb hkm; subst b mk; rfl
            exact ih (k - i) (by omega) i k hi hk hlo rfl hsi hsk

/-- Helper: if a Boolean list has no `true` before `false`, it equals `0^a ++ 1^b`. -/
theorem sorted_boolList_of_no_10 :
    ∀ l : List Bool,
      (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] = true → l[j] = false → False) →
      ∃ a b : Nat, l = List.replicate a false ++ List.replicate b true
  | [], _ => ⟨0, 0, rfl⟩
  | false :: rest, h => by
      have hr : ∀ i j (hi : i < rest.length) (hj : j < rest.length),
          i < j → rest[i] = true → rest[j] = false → False := fun i j hi hj hij h1 h2 =>
        h (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
          (by simpa using h1) (by simpa using h2)
      obtain ⟨a, b, rfl⟩ := sorted_boolList_of_no_10 rest hr
      exact ⟨a + 1, b, by simp [List.replicate_succ]⟩
  | true :: rest, h => by
      have hno0 : ∀ j (hj : j < rest.length), rest[j] = false → False := fun j hj h0 =>
        h 0 (j + 1) (by simp) (by simp; omega) (Nat.succ_pos _) rfl (by simpa using h0)
      have htr : rest = List.replicate rest.length true := by
        apply List.ext_getElem
        · simp
        · intro k hk1 _
          cases hkval : rest[k] with
          | true => simp
          | false => exact False.elim (hno0 k hk1 hkval)
      exact ⟨0, rest.length + 1, by rw [htr]; simp [List.replicate_succ]⟩

/-- Any `false` entry at index `k` of `unmarkedBits l` arises from some `⟨false, false⟩` in `l`. -/
theorem exists_unmarked_false_of_unmarkedBits (l : List MarkedBit) (k : Nat)
    (hk : k < (unmarkedBits l).length) (h0 : GetElem.getElem (unmarkedBits l) k hk = false) :
    ∃ idx, ∃ hidx : idx < l.length, l[idx] = ⟨false, false⟩ := by
  induction l generalizing k with
  | nil => simp [unmarkedBits] at hk
  | cons y ys ih =>
      cases hym : y.marked with
      | true =>
          obtain ⟨idx, hidx, hy⟩ := ih k (by simpa [unmarkedBits, hym] using hk)
            (by simpa [unmarkedBits, hym] using h0)
          exact ⟨idx + 1, by simp; omega, by simpa using hy⟩
      | false =>
          cases k with
          | zero => exact ⟨0, by simp, by cases y; simp_all [unmarkedBits]⟩
          | succ k' =>
              have hcon : unmarkedBits (y :: ys) = y.bit :: unmarkedBits ys := by simp [unmarkedBits, hym]
              have hk' : k' < (unmarkedBits ys).length := by simp [hcon] at hk; exact hk
              obtain ⟨idx, hidx, hy⟩ := ih k' hk' (by simpa [hcon] using h0)
              exact ⟨idx + 1, by simp; omega, by simpa using hy⟩

/-- Helper relating unmarked indices back to original positions in `List MarkedBit`. -/
theorem unmarkedBits_no_10_of_no_10 :
    ∀ l : List MarkedBit,
      (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] = ⟨true, false⟩ → l[j] = ⟨false, false⟩ → False) →
      ∀ i j (hi : i < (unmarkedBits l).length) (hj : j < (unmarkedBits l).length),
        i < j → GetElem.getElem (unmarkedBits l) i hi = true → GetElem.getElem (unmarkedBits l) j hj = false → False
  | [], _, i, _, hi, _, _, _, _ => by simp [unmarkedBits] at hi
  | m :: ms, hl, i, j, hi, hj, hij, h1, h2 => by
      have hms : ∀ a b (ha : a < ms.length) (hb : b < ms.length),
          a < b → ms[a] = ⟨true, false⟩ → ms[b] = ⟨false, false⟩ → False :=
        fun a b ha hb hab hma hmb => hl (a + 1) (b + 1) (by simp; omega) (by simp; omega)
          (by omega) (by simpa using hma) (by simpa using hmb)
      cases hm : m.marked with
      | true =>
          exact unmarkedBits_no_10_of_no_10 ms hms i j (by simpa [unmarkedBits, hm] using hi)
            (by simpa [unmarkedBits, hm] using hj) hij (by simpa [unmarkedBits, hm] using h1)
            (by simpa [unmarkedBits, hm] using h2)
      | false =>
          have hcon : unmarkedBits (m :: ms) = m.bit :: unmarkedBits ms := by simp [unmarkedBits, hm]
          have hj_len : j - 1 < (unmarkedBits ms).length := by simp [hcon] at hj; omega
          have h2' : GetElem.getElem (unmarkedBits ms) (j - 1) hj_len = false := by
            have h2c : GetElem.getElem (m.bit :: unmarkedBits ms) j (by simpa [hcon] using hj) = false := by
              simpa [hcon] using h2
            rw [List.getElem_cons] at h2c
            split_ifs at h2c with hz
            · omega
            · exact h2c
          cases i with
          | zero =>
              have hm_eq : m = ⟨true, false⟩ := by cases m; simp_all [unmarkedBits]
              obtain ⟨idx, hidx, h0⟩ := exists_unmarked_false_of_unmarkedBits ms (j - 1) hj_len h2'
              exact hl 0 (idx + 1) (by simp) (by simp; omega) (Nat.succ_pos _)
                (by simpa using hm_eq) (by simpa using h0)
          | succ i' =>
              have hi' : i' < (unmarkedBits ms).length := by simp [hcon] at hi; omega
              exact unmarkedBits_no_10_of_no_10 ms hms i' (j - 1) hi' hj_len (by omega)
                (by simpa [hcon] using h1) h2'

/-- Every `DTKTerminal` configuration has `unmarkedBits` sorted as `0^a ++ 1^b`. -/
theorem dtkTerminal_unmarkedBits_sorted {s : List MarkedBit} (ht : DTKTerminal s) :
    ∃ a b : Nat, unmarkedBits s = List.replicate a false ++ List.replicate b true := by
  apply sorted_boolList_of_no_10 (unmarkedBits s)
  exact unmarkedBits_no_10_of_no_10 s
    (fun i j hi hj hij h1 h2 => dtkTerminal_no_10_unmarked ht (j - i) i j hi hj hij rfl h1 h2)

/-- Helper lifting `DTKStep` to wrapping `1` and `0` around an all-marked block. -/
theorem dtkReach_mark_block (p : Nat) :
    DTKReach (initMarked (List.replicate p true ++ List.replicate p false))
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) := by
  induction p with
  | zero => exact .refl []
  | succ p ih =>
      have hmid : DTKReach
          ([MarkedBit.mk true false] ++ initMarked (List.replicate p true ++ List.replicate p false) ++
            [MarkedBit.mk false false])
          ([MarkedBit.mk true false] ++
            (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
            [MarkedBit.mk false false]) :=
        dtkReach_append_mid [MarkedBit.mk true false] [MarkedBit.mk false false] ih
      have hinit : initMarked (List.replicate (p + 1) true ++ List.replicate (p + 1) false) =
          [MarkedBit.mk true false] ++ initMarked (List.replicate p true ++ List.replicate p false) ++
            [MarkedBit.mk false false] := by
        rw [List.replicate_succ, List.replicate_add p 1]; simp [initMarked, List.append_assoc]
      let mid := List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)
      let cur := [MarkedBit.mk true false] ++ mid ++ [MarkedBit.mk false false]
      have hlen_mid : mid.length = 2 * p := by simp [mid]; omega
      have hstep : DTKStep cur ([MarkedBit.mk true true] ++ mid ++ [MarkedBit.mk false true]) := by
        refine ⟨0, 2 * p + 1, ⟨by omega, by simp [cur, hlen_mid], by simp [cur, hlen_mid],
          by simp [cur], by simp [cur, List.append_assoc, hlen_mid], ?_⟩, ?_⟩
        · intro k hk hlo hhi
          have hkm : k - 1 < mid.length := by simp [cur, hlen_mid] at hk hhi ⊢; omega
          have hget : cur[k] = mid[k - 1] := by
            simp only [cur, List.append_assoc]
            rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
          rw [hget]; rcases Nat.lt_or_ge (k - 1) p with hlt | hge <;>
            [rw [List.getElem_append_left (by simp; omega)]; rw [List.getElem_append_right (by simp; omega)]] <;> simp
        · apply List.ext_getElem (by simp [cur, hlen_mid])
          intro k hk1 _
          have hk_cur : k < cur.length := by
            simp only [cur, List.length_append, List.length_singleton, hlen_mid] at hk1 ⊢; omega
          rw [markPairAt_getElem cur 0 (2 * p + 1) k (by simpa using hk_cur)]
          rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
          · simp [cur]
          · by_cases hkend : k = 2 * p + 1
            · subst hkend
              simp only [cur, or_true, ↓reduceIte]
              rw [List.getElem_append_right (by simp [hlen_mid]),
                List.getElem_append_right (by simp [hlen_mid])]; simp
            · have hne : ¬ (k = 0 ∨ k = 2 * p + 1) := by omega
              rcases k with _ | k'
              · omega
              · have hk' : k' < mid.length := by
                  simp only [cur, List.length_append, List.length_singleton, hlen_mid] at hk_cur; omega
                simp only [cur, hne, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append,
                  List.getElem_cons_succ]
                rw [List.getElem_append_left hk', List.getElem_append_left hk']
      have hfin : [MarkedBit.mk true true] ++ mid ++ [MarkedBit.mk false true] =
          List.replicate (p + 1) (MarkedBit.mk true true) ++ List.replicate (p + 1) (MarkedBit.mk false true) := by
        have hr0 : List.replicate p (MarkedBit.mk false true) ++ [MarkedBit.mk false true] =
            List.replicate (p + 1) (MarkedBit.mk false true) := by
          simpa using (List.replicate_add (a := MarkedBit.mk false true) p 1).symm
        simp only [mid, List.append_assoc]; rw [hr0]; rfl
      rw [hinit]; exact hmid.trans (.step hstep (hfin ▸ .refl _))

/-- Exact closed form of `dtkMark` on `0^a ++ (1^p ++ 0^p) ++ 1^b`. -/
theorem dtkMark_block_normal_form (a p b : Nat) :
    dtkMark (List.replicate a false ++ (List.replicate p true ++ List.replicate p false) ++
        List.replicate b true) =
      List.replicate a (MarkedBit.mk false false) ++
        (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
        List.replicate b (MarkedBit.mk true false) := by
  let t := List.replicate a (MarkedBit.mk false false) ++
      (List.replicate p (MarkedBit.mk true true) ++ List.replicate p (MarkedBit.mk false true)) ++
      List.replicate b (MarkedBit.mk true false)
  have hreach : DTKReach (initMarked (List.replicate a false ++
      (List.replicate p true ++ List.replicate p false) ++ List.replicate b true)) t := by
    have hinit : initMarked (List.replicate a false ++ (List.replicate p true ++ List.replicate p false) ++
        List.replicate b true) = List.replicate a (MarkedBit.mk false false) ++
        initMarked (List.replicate p true ++ List.replicate p false) ++ List.replicate b (MarkedBit.mk true false) := by
      simp [initMarked, List.map_replicate]
    rw [hinit]; exact dtkReach_append_mid _ _ (dtkReach_mark_block p)
  have hterm : DTKTerminal t := fun i j ⟨hij, hi, hj, hsi, hsj, _⟩ => by
    have htlen : t.length = a + (p + p) + b := by simp [t]; omega
    rcases Nat.lt_or_ge j (a + (p + p)) with hja | hjb
    · rcases Nat.lt_or_ge j a with hja0 | hja1
      · have : GetElem.getElem t i hi = MarkedBit.mk false false := by
          dsimp only [t]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
        rw [this] at hsi; cases hsi
      · have : (GetElem.getElem t j hj).marked = true := by
          dsimp only [t]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; exact hja1)]
          rcases Nat.lt_or_ge (j - a) p with hlt | hge <;>
            [rw [List.getElem_append_left (by simp; exact hlt)];
              rw [List.getElem_append_right (by simp; omega)]] <;> simp
        rw [hsj] at this; cases this
    · have : GetElem.getElem t j hj = MarkedBit.mk true false := by
        dsimp only [t]; rw [List.getElem_append_right (by simp; omega)]; simp
      rw [this] at hsj; cases hsj
  exact (dtkMark_eq_of_terminal hreach hterm).symm

/-! ## Section 2: Dyck Equivalence & Depth-3 Unit-Weight `TC0Circuit` -/

/-- Counts occurrences of Boolean value `b` in slice `x[s..e]` (inclusive endpoints). -/
def countBitRange (x : List Bool) (b : Bool) (s e : Nat) : Nat :=
  ((x.take (e + 1)).drop s).count b

/-- Slice length identity for `(x.take (e + 1)).drop s` when `e < x.length`. -/
theorem slice_length_eq {α : Type} (x : List α) (s e : Nat) (he : e < x.length) :
    ((x.take (e + 1)).drop s).length = e + 1 - s := by
  rw [List.length_drop, List.length_take, Nat.min_eq_left (by omega)]

/-- Total `1`-count plus `0`-count on any Bool list equals its length. -/
theorem bool_count_true_add_false (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih => cases b <;> simp <;> omega

/-- `countBitRange x true s e + countBitRange x false s e = e + 1 - s` for `s ≤ e < x.length`. -/
theorem countBitRange_true_add_false (x : List Bool) (s e : Nat)
    (_hse : s ≤ e) (he : e < x.length) :
    countBitRange x true s e + countBitRange x false s e = e + 1 - s := by
  unfold countBitRange; rw [bool_count_true_add_false, slice_length_eq x s e he]

/-- Upper bound `countBitRange x b s e ≤ e + 1 - s` for `s ≤ e < x.length`. -/
theorem countBitRange_le_len (x : List Bool) (b : Bool) (s e : Nat)
    (hse : s ≤ e) (he : e < x.length) :
    countBitRange x b s e ≤ e + 1 - s := by
  have h := countBitRange_true_add_false x s e hse he; cases b <;> omega

/-- Singleton slice count at index `i < x.length`. -/
theorem countBitRange_singleton (x : List Bool) (b : Bool) (i : Nat) (hi : i < x.length) :
    countBitRange x b i i = if x[i] = b then 1 else 0 := by
  have hslice : (x.take (i + 1)).drop i = [x[i]] := by
    apply List.ext_getElem
    · rw [slice_length_eq x i i hi]; simp
    · intro k hk _
      have hk0 : k = 0 := by rw [slice_length_eq x i i hi] at hk; omega
      subst hk0; rw [List.getElem_drop, List.getElem_take]
      simp
  unfold countBitRange; rw [hslice]; by_cases hb : x[i] = b <;> simp [hb]

/-- Splitting a list slice `(x.take (e + 1)).drop s` at midpoint `k` (`s ≤ k + 1`, `k ≤ e`). -/
theorem slice_split {α : Type} (x : List α) (s k e : Nat) (hsk : s ≤ k + 1) (hke : k ≤ e) :
    (x.take (e + 1)).drop s =
      (x.take (k + 1)).drop s ++ (x.take (e + 1)).drop (k + 1) := by
  have htake : (x.take (e + 1)).take (k + 1) = x.take (k + 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hdrop : ((x.take (e + 1)).drop s).drop (k + 1 - s) = (x.take (e + 1)).drop (k + 1) := by
    rw [List.drop_drop, show s + (k + 1 - s) = k + 1 by omega]
  have htake2 : ((x.take (e + 1)).drop s).take (k + 1 - s) = (x.take (k + 1)).drop s := by
    rw [List.take_drop, show s + (k + 1 - s) = k + 1 by omega, htake]
  conv_lhs => rw [← List.take_append_drop (k + 1 - s) ((x.take (e + 1)).drop s)]
  rw [htake2, hdrop]

/-- Additive splitting of `countBitRange` at any `k` with `s ≤ k < e`. -/
theorem countBitRange_split (x : List Bool) (b : Bool) (s k e : Nat)
    (hsk : s ≤ k) (hke : k < e) :
    countBitRange x b s e = countBitRange x b s k + countBitRange x b (k + 1) e := by
  unfold countBitRange
  rw [slice_split x s k e (by omega) (by omega), List.count_append]

/-- Dyck balance property on interval `x[s..e]`: `s < e < x.length`, equal `1` and `0` counts,
and every prefix `x[s..k]` (`s ≤ k ≤ e`) has at least as many `1`s as `0`s. -/
def IsDyckInterval (x : List Bool) (s e : Nat) : Prop :=
  s < e ∧ e < x.length ∧
  countBitRange x true s e = countBitRange x false s e ∧
  ∀ k, s ≤ k → k ≤ e → countBitRange x false s k ≤ countBitRange x true s k

/-- Boolean decision procedure for `IsDyckInterval x s e`. -/
def isDyckIntervalBool (x : List Bool) (s e : Nat) : Bool :=
  decide (s < e ∧ e < x.length ∧ countBitRange x true s e = countBitRange x false s e) &&
    (List.range (e + 1 - s)).all fun t => decide (countBitRange x false s (s + t) ≤ countBitRange x true s (s + t))

/-- Exact correctness of `isDyckIntervalBool`. -/
theorem isDyckIntervalBool_eq_true_iff (x : List Bool) (s e : Nat) :
    isDyckIntervalBool x s e = true ↔ IsDyckInterval x s e := by
  unfold isDyckIntervalBool IsDyckInterval
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hs, he, heq⟩, hall⟩
    refine ⟨hs, he, heq, fun k hsk hke => ?_⟩
    have hlt : k - s < e + 1 - s := by omega
    simpa [show s + (k - s) = k by omega] using hall (k - s) hlt
  · rintro ⟨hs, he, heq, hall⟩
    refine ⟨⟨hs, he, heq⟩, fun t ht => hall (s + t) (by omega) (by omega)⟩

/-- Decidable `TC⁰`-style Dyck witness predicate: position `i` belongs to some `IsDyckInterval x s e`. -/
def isDtkMarkedDyck (x : List Bool) (i : Nat) : Bool :=
  (List.range x.length).any fun s =>
    (List.range x.length).any fun e => decide (s ≤ i ∧ i ≤ e) && isDyckIntervalBool x s e

/-- `isDtkMarkedDyck x i = true ↔ ∃ s e, s ≤ i ∧ i ≤ e ∧ IsDyckInterval x s e`. -/
theorem isDtkMarkedDyck_eq_true_iff (x : List Bool) (i : Nat) :
    isDtkMarkedDyck x i = true ↔ ∃ s e, s ≤ i ∧ i ≤ e ∧ IsDyckInterval x s e := by
  unfold isDtkMarkedDyck; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    isDyckIntervalBool_eq_true_iff]
  constructor
  · rintro ⟨s, _, e, _, ⟨hsi, hie⟩, hdy⟩
    exact ⟨s, e, hsi, hie, hdy⟩
  · rintro ⟨s, e, hsi, hie, hdy⟩
    exact ⟨s, by have := hdy.1; have := hdy.2.1; omega, e, hdy.2.1, ⟨hsi, hie⟩, hdy⟩

/-- Concatenating two adjacent `IsDyckInterval`s preserves `IsDyckInterval`. -/
theorem isDyckInterval_concat {x : List Bool} {s m e : Nat}
    (h1 : IsDyckInterval x s m) (h2 : IsDyckInterval x (m + 1) e) :
    IsDyckInterval x s e := by
  rcases h1 with ⟨hsm, hm, heq1, hpref1⟩
  rcases h2 with ⟨hme, he, heq2, hpref2⟩
  refine ⟨by omega, he, ?_, fun k hsk hke => ?_⟩
  · rw [countBitRange_split x true s m e (by omega) (by omega),
      countBitRange_split x false s m e (by omega) (by omega), heq1, heq2]
  · rcases Nat.lt_or_ge m k with hkm | hkm
    · rw [countBitRange_split x false s m k (by omega) hkm,
        countBitRange_split x true s m k (by omega) hkm, heq1]
      exact Nat.add_le_add_left (hpref2 k (by omega) hke) _
    · exact hpref1 k hsk hkm

/-- Wrapping a `true` at `i` and a `false` at `j` around either empty (`j = i + 1`) or an
`IsDyckInterval x (i + 1) (j - 1)` produces an `IsDyckInterval x i j`. -/
theorem isDyckInterval_wrap {x : List Bool} {i j : Nat}
    (hij : i < j) (hj : j < x.length) (hxi : x[i] = true) (hxj : x[j] = false)
    (hmid : j = i + 1 ∨ IsDyckInterval x (i + 1) (j - 1)) :
    IsDyckInterval x i j := by
  have hci1 : countBitRange x true i i = 1 := by rw [countBitRange_singleton _ _ _ (by omega), hxi]; rfl
  have hci0 : countBitRange x false i i = 0 := by rw [countBitRange_singleton _ _ _ (by omega), hxi]; rfl
  have hcj1 : countBitRange x true j j = 0 := by rw [countBitRange_singleton _ _ _ hj, hxj]; rfl
  have hcj0 : countBitRange x false j j = 1 := by rw [countBitRange_singleton _ _ _ hj, hxj]; rfl
  rcases hmid with rfl | ⟨hlo, hhi, hmeq, hmpref⟩
  · refine ⟨hij, hj, ?_, fun k h1 h2 => ?_⟩
    · rw [countBitRange_split x true i i (i + 1) (le_refl i) (by omega),
        countBitRange_split x false i i (i + 1) (le_refl i) (by omega),
        hci1, hci0, hcj1, hcj0]
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hkgt
      · rw [hci1, hci0]; omega
      · have hkj : k = i + 1 := by omega
        subst hkj
        rw [countBitRange_split x true i i (i + 1) (le_refl i) (by omega),
          countBitRange_split x false i i (i + 1) (le_refl i) (by omega),
          hci1, hci0, hcj1, hcj0]
  · have hm1_lt_j : j - 1 < j := by omega
    have hi_lt_jm1 : i < j - 1 := by omega
    have hj_succ : (j - 1) + 1 = j := by omega
    have hsplit1 : countBitRange x true i j = 1 + countBitRange x true (i + 1) (j - 1) := by
      rw [countBitRange_split x true i i j (le_refl i) hij,
        countBitRange_split x true (i + 1) (j - 1) j (by omega) hm1_lt_j,
        hj_succ, hci1, hcj1]; omega
    have hsplit0 : countBitRange x false i j = 1 + countBitRange x false (i + 1) (j - 1) := by
      rw [countBitRange_split x false i i j (le_refl i) hij,
        countBitRange_split x false (i + 1) (j - 1) j (by omega) hm1_lt_j,
        hj_succ, hci0, hcj0]; omega
    refine ⟨hij, hj, by rw [hsplit1, hsplit0, hmeq], fun k h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | hkgt
    · rw [hci1, hci0]; omega
    · rcases Nat.lt_or_ge k j with hkj | hkj
      · rw [countBitRange_split x false i i k (le_refl i) hkgt,
          countBitRange_split x true i i k (le_refl i) hkgt, hci0, hci1]
        have := hmpref k (by omega) (by omega)
        omega
      · have hke : k = j := by omega
        subst hke; rw [hsplit1, hsplit0, hmeq]

/-- Maximal contiguous marked block `[s..e]` in configuration `cfg`. -/
def IsMaximalMarkedBlock (cfg : List MarkedBit) (s e : Nat) : Prop :=
  s ≤ e ∧ e < cfg.length ∧
  (∀ k (hk : k < cfg.length), s ≤ k → k ≤ e → (cfg[k]).marked = true) ∧
  (s = 0 ∨ ∃ hs : s - 1 < cfg.length, (cfg[s - 1]).marked = false) ∧
  (e + 1 = cfg.length ∨ ∃ he : e + 1 < cfg.length, (cfg[e + 1]).marked = false)

/-- Invariant asserting that every maximal contiguous marked block in `cfg` is an `IsDyckInterval`. -/
def MarkedBlocksDyck (cfg : List MarkedBit) : Prop :=
  ∀ s e, IsMaximalMarkedBlock cfg s e → IsDyckInterval (markedBits cfg) s e

/-- `initMarked x` satisfies `MarkedBlocksDyck` vacuously. -/
theorem markedBlocksDyck_initMarked (x : List Bool) : MarkedBlocksDyck (initMarked x) := by
  intro s e ⟨hse, he, hall, _, _⟩
  have hm := hall s (by omega) (le_refl s) hse
  simp [initMarked] at hm

/-- `MarkedBlocksDyck` is preserved by every `DTKStep`. -/
theorem markedBlocksDyck_step {s s' : List MarkedBit}
    (hd : MarkedBlocksDyck s) (hst : DTKStep s s') : MarkedBlocksDyck s' := by
  rcases hst with ⟨i, j, ⟨hij, hi, hj, hsi, hsj, hmid⟩, rfl⟩
  have hs'_len : (markPairAt s i j).length = s.length := markPairAt_length s i j
  have hbits : markedBits (markPairAt s i j) = markedBits s := markedBits_markPairAt s i j
  have hbits_len : (markedBits s).length = s.length := by simp [markedBits]
  have hxi : GetElem.getElem (markedBits s) i (by rw [hbits_len]; exact hi) = true := by simp [markedBits, hsi]
  have hxj : GetElem.getElem (markedBits s) j (by rw [hbits_len]; exact hj) = false := by simp [markedBits, hsj]
  intro a b ⟨hab, hb, hall, hleft, hright⟩
  have hb_s : b < s.length := by simpa [hs'_len] using hb
  rw [hbits]; by_cases hdisj : b < i ∨ j < a
  · have hall_s : ∀ k (hk : k < s.length), a ≤ k → k ≤ b → (s[k]).marked = true := by
      intro k hk h1 h2
      have hk' : k < (markPairAt s i j).length := by simpa [hs'_len] using hk
      have hmk := hall k hk' h1 h2; rw [markPairAt_getElem s i j k hk'] at hmk
      have hne : ¬ (k = i ∨ k = j) := by omega
      simpa [hne] using hmk
    have hleft_s : a = 0 ∨ ∃ ha : a - 1 < s.length, (s[a - 1]).marked = false := by
      rcases hleft with rfl | ⟨ha', hfa⟩
      · left; rfl
      · right
        have ha : a - 1 < s.length := by simpa [hs'_len] using ha'
        refine ⟨ha, ?_⟩
        rw [markPairAt_getElem s i j (a - 1) ha'] at hfa; by_cases heq : a - 1 = i ∨ a - 1 = j
        · simp [heq] at hfa
        · simpa [heq] using hfa
    have hright_s : b + 1 = s.length ∨ ∃ hb1 : b + 1 < s.length, (s[b + 1]).marked = false := by
      rcases hright with heq | ⟨hb1', hfb⟩
      · left; simpa [hs'_len] using heq
      · right
        have hb1 : b + 1 < s.length := by simpa [hs'_len] using hb1'
        refine ⟨hb1, ?_⟩
        rw [markPairAt_getElem s i j (b + 1) hb1'] at hfb; by_cases heq : b + 1 = i ∨ b + 1 = j
        · simp [heq] at hfb
        · simpa [heq] using hfb
    exact hd a b ⟨hab, hb_s, hall_s, hleft_s, hright_s⟩
  · have ha_le_i : a ≤ i := by
      by_contra hgt
      rcases hleft with rfl | ⟨ha', hfa⟩
      · omega
      · have hprev_t : (GetElem.getElem (markPairAt s i j) (a - 1) ha').marked = true := by
          rw [markPairAt_getElem s i j (a - 1) ha']
          split_ifs with hcond
          · rfl
          · have hlt_i_am1 : i < a - 1 := by omega
            have ham1_lt_j : a - 1 < j := by omega
            exact hmid (a - 1) (by simpa [hs'_len] using ha') hlt_i_am1 ham1_lt_j
        rw [hprev_t] at hfa; cases hfa
    have hj_le_b : j ≤ b := by
      by_contra hlt
      rcases hright with hlen | ⟨hb1', hfb⟩
      · omega
      · have hnext_t : (GetElem.getElem (markPairAt s i j) (b + 1) hb1').marked = true := by
          rw [markPairAt_getElem s i j (b + 1) hb1']
          split_ifs with hcond
          · rfl
          · have hlt_i_bp1 : i < b + 1 := by omega
            have hbp1_lt_j : b + 1 < j := by omega
            exact hmid (b + 1) (by simpa [hs'_len] using hb1') hlt_i_bp1 hbp1_lt_j
        rw [hnext_t] at hfb; cases hfb
    have hmid_dyck : IsDyckInterval (markedBits s) i j := by
      have hm_sub : j = i + 1 ∨ IsDyckInterval (markedBits s) (i + 1) (j - 1) := by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hji | hji
        · left; omega
        · right
          refine hd (i + 1) (j - 1)
            ⟨by omega, by omega, fun k hk h1 h2 => hmid k hk (by omega) (by omega),
              Or.inr ⟨by omega, by simp [hsi]⟩,
              Or.inr ⟨by omega, by simp [show (j - 1) + 1 = j by omega, hsj]⟩⟩
      exact isDyckInterval_wrap hij (by rw [hbits_len]; exact hj) hxi hxj hm_sub
    have ha_j : IsDyckInterval (markedBits s) a j := by
      rcases Nat.eq_or_lt_of_le ha_le_i with rfl | hai
      · exact hmid_dyck
      · have hL_block : IsMaximalMarkedBlock s a (i - 1) := by
          refine ⟨by omega, by omega, fun k hk h1 h2 => ?_, ?_,
            Or.inr ⟨by omega, by simp [show (i - 1) + 1 = i by omega, hsi]⟩⟩
          · have hk' : k < (markPairAt s i j).length := by simpa [hs'_len] using hk
            have hmk := hall k hk' h1 (by omega)
            rw [markPairAt_getElem s i j k hk'] at hmk
            have hne : ¬ (k = i ∨ k = j) := by omega
            simpa [hne] using hmk
          · rcases hleft with rfl | ⟨ha', hfa⟩
            · left; rfl
            · right
              have ha : a - 1 < s.length := by simpa [hs'_len] using ha'
              refine ⟨ha, ?_⟩
              rw [markPairAt_getElem s i j (a - 1) ha'] at hfa
              have hne : ¬ (a - 1 = i ∨ a - 1 = j) := by omega
              simpa [hne] using hfa
        have hL := hd a (i - 1) hL_block
        have hi_eq : (i - 1) + 1 = i := by omega
        rw [← hi_eq] at hmid_dyck; exact isDyckInterval_concat hL hmid_dyck
    rcases Nat.eq_or_lt_of_le hj_le_b with rfl | hjb
    · exact ha_j
    · have hR_block : IsMaximalMarkedBlock s (j + 1) b := by
        refine ⟨by omega, hb_s, fun k hk h1 h2 => ?_, Or.inr ⟨by omega, by simp [hsj]⟩, ?_⟩
        · have hk' : k < (markPairAt s i j).length := by simpa [hs'_len] using hk
          have hmk := hall k hk' (by omega) h2
          rw [markPairAt_getElem s i j k hk'] at hmk
          have hne : ¬ (k = i ∨ k = j) := by omega
          simpa [hne] using hmk
        · rcases hright with heq | ⟨hb1', hfb⟩
          · left; simpa [hs'_len] using heq
          · right
            have hb1 : b + 1 < s.length := by simpa [hs'_len] using hb1'
            refine ⟨hb1, ?_⟩
            rw [markPairAt_getElem s i j (b + 1) hb1'] at hfb
            have hne : ¬ (b + 1 = i ∨ b + 1 = j) := by omega
            simpa [hne] using hfb
      exact isDyckInterval_concat ha_j (hd (j + 1) b hR_block)

/-- `MarkedBlocksDyck` is preserved along any `DTKReach` derivation. -/
theorem markedBlocksDyck_reach {s t : List MarkedBit}
    (hd : MarkedBlocksDyck s) (hr : DTKReach s t) : MarkedBlocksDyck t := by
  induction hr with
  | refl _ => exact hd
  | step hst _ ih => exact ih (markedBlocksDyck_step hd hst)

/-- Every terminal DTK configuration `dtkMark x` satisfies `MarkedBlocksDyck`. -/
theorem dtkMark_markedBlocksDyck (x : List Bool) : MarkedBlocksDyck (dtkMark x) :=
  markedBlocksDyck_reach (markedBlocksDyck_initMarked x) (dtkMark_reach_and_terminal x).1

/-- Expanding a marked index `i` leftward to the start of its maximal marked block. -/
def expandBlockLeft (cfg : List MarkedBit) : Nat → Nat
  | 0 => 0
  | s + 1 => match cfg[s]? with
      | some m => if m.marked then expandBlockLeft cfg s else s + 1
      | none => s + 1

/-- Properties of `expandBlockLeft cfg s`: `expandBlockLeft cfg s ≤ s`, all entries in
`[expandBlockLeft cfg s .. s - 1]` are marked, and the boundary left of `expandBlockLeft cfg s` is unmarked. -/
theorem expandBlockLeft_spec (cfg : List MarkedBit) :
    ∀ s : Nat, s < cfg.length →
      let l := expandBlockLeft cfg s
      l ≤ s ∧
      (∀ k (hk : k < cfg.length), l ≤ k → k < s → (cfg[k]).marked = true) ∧
      (l = 0 ∨ ∃ hl : l - 1 < cfg.length, (cfg[l - 1]).marked = false)
  | 0, _ => ⟨le_refl 0, fun _ _ h1 h2 => by omega, Or.inl rfl⟩
  | s + 1, hs => by
      have hs' : s < cfg.length := by omega
      dsimp only [expandBlockLeft]; rw [List.getElem?_eq_getElem hs']
      dsimp only; by_cases hm : (cfg[s]).marked = true
      · simp only [hm, ↓reduceIte]
        rcases expandBlockLeft_spec cfg s hs' with ⟨hle, hall, hbound⟩
        refine ⟨by omega, fun k hk h1 h2 => ?_, hbound⟩
        rcases Nat.lt_or_ge k s with hlt_k | hge
        · exact hall k hk h1 hlt_k
        · have hks : k = s := by omega
          subst hks; exact hm
      · have hmf : (cfg[s]).marked = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_refl (s + 1), fun _ _ h1 h2 => by omega, Or.inr ⟨hs', hmf⟩⟩

/-- Expanding a marked index `e` rightward to the end of its maximal marked block. -/
def expandBlockRightFuel (cfg : List MarkedBit) : Nat → Nat → Nat
  | 0, e => e
  | fuel + 1, e => match cfg[e + 1]? with
      | some m => if m.marked then expandBlockRightFuel cfg fuel (e + 1) else e
      | none => e

/-- Properties of `expandBlockRightFuel cfg fuel e` when `cfg.length - 1 - e ≤ fuel`. -/
theorem expandBlockRightFuel_spec (cfg : List MarkedBit) :
    ∀ fuel e : Nat, e < cfg.length → cfg.length - 1 - e ≤ fuel →
      let r := expandBlockRightFuel cfg fuel e
      e ≤ r ∧ r < cfg.length ∧
      (∀ k (hk : k < cfg.length), e < k → k ≤ r → (cfg[k]).marked = true) ∧
      (r + 1 = cfg.length ∨ ∃ hr : r + 1 < cfg.length, (cfg[r + 1]).marked = false)
  | 0, e, he, hfuel => by
      have htop : e + 1 = cfg.length := by omega
      exact ⟨le_refl e, he, fun _ _ h1 h2 => by omega, Or.inl htop⟩
  | fuel + 1, e, he, hfuel => by
      dsimp only [expandBlockRightFuel]; by_cases hlt : e + 1 < cfg.length
      · rw [List.getElem?_eq_getElem hlt]
        dsimp only; by_cases hm : (cfg[e + 1]).marked = true
        · simp only [hm, ↓reduceIte]
          rcases expandBlockRightFuel_spec cfg fuel (e + 1) hlt (by omega) with
            ⟨hle, hr, hall, hbound⟩
          refine ⟨by omega, hr, fun k hk h1 h2 => ?_, hbound⟩
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with rfl | hgt
          · exact hm
          · exact hall k hk hgt h2
        · have hmf : (cfg[e + 1]).marked = false := Bool.eq_false_iff.mpr hm
          simp only [hmf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨le_refl e, he, fun _ _ h1 h2 => by omega, Or.inr ⟨hlt, by simp⟩⟩
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        dsimp only
        exact ⟨le_refl e, he, fun _ _ h1 h2 => by omega, Or.inl (by omega)⟩

/-- Any marked position `i` in `cfg` lies in a maximal contiguous marked block `[l..r]`. -/
theorem exists_maximalMarkedBlock (cfg : List MarkedBit) {i : Nat}
    (hi : i < cfg.length) (hm : (cfg[i]).marked = true) :
    ∃ l r, l ≤ i ∧ i ≤ r ∧ IsMaximalMarkedBlock cfg l r := by
  rcases expandBlockLeft_spec cfg i hi with ⟨hl, hallL, hboundL⟩
  rcases expandBlockRightFuel_spec cfg cfg.length i hi (by omega) with ⟨hr1, hr2, hallR, hboundR⟩
  refine ⟨expandBlockLeft cfg i, expandBlockRightFuel cfg cfg.length i, hl, hr1, ?_⟩
  refine ⟨by omega, hr2, fun k hk h1 h2 => ?_, hboundL, hboundR⟩
  rcases Nat.lt_trichotomy k i with hlt | rfl | hgt
  · exact hallL k hk h1 hlt
  · exact hm
  · exact hallR k hk hgt h2

/-- Excess inequality across an unmarked-all-`1` suffix `[a..e]` starting at a block boundary. -/
theorem dyck_excess_over_unmarked_ones (cfg : List MarkedBit) (hd : MarkedBlocksDyck cfg) :
    ∀ d a e : Nat, d = e + 1 - a → a ≤ e → e < cfg.length →
      (a = 0 ∨ ∃ ha : a - 1 < cfg.length, (cfg[a - 1]).marked = false) →
      (∀ k (hk : k < cfg.length), a ≤ k → k ≤ e → (cfg[k]).marked = false → (cfg[k]).bit = true) →
      countBitRange (markedBits cfg) false a e ≤ countBitRange (markedBits cfg) true a e := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro a e hde hae he hleft hall1
      have hbits_len : (markedBits cfg).length = cfg.length := by simp [markedBits]
      by_cases hma : (cfg[a]).marked = false
      · have hba : (cfg[a]).bit = true := hall1 a (by omega) (le_refl a) hae hma
        have hbit : GetElem.getElem (markedBits cfg) a (by rw [hbits_len]; omega) = true := by simp [markedBits, hba]
        have ha1 : countBitRange (markedBits cfg) true a a = 1 := by
          rw [countBitRange_singleton _ _ _ (by rw [hbits_len]; omega), hbit]; rfl
        have ha0 : countBitRange (markedBits cfg) false a a = 0 := by
          rw [countBitRange_singleton _ _ _ (by rw [hbits_len]; omega), hbit]; rfl
        rcases Nat.eq_or_lt_of_le hae with rfl | halt
        · rw [ha0, ha1]; omega
        · have hsub := ih (e + 1 - (a + 1)) (by omega) (a + 1) e rfl halt he
            (Or.inr ⟨by omega, hma⟩) (fun k hk h1 h2 => hall1 k hk (by omega) h2)
          rw [countBitRange_split (markedBits cfg) false a a e (le_refl a) halt,
            countBitRange_split (markedBits cfg) true a a e (le_refl a) halt, ha0, ha1]
          omega
      · have hma_t : (cfg[a]).marked = true := Bool.eq_true_of_not_eq_false hma
        rcases expandBlockRightFuel_spec cfg cfg.length a (by omega) (by omega) with
          ⟨hre, hrlen, hallR, hboundR⟩
        let r := expandBlockRightFuel cfg cfg.length a
        have hblock : IsMaximalMarkedBlock cfg a r :=
          ⟨hre, hrlen, fun k hk h1 h2 => by
            rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
            · exact hma_t
            · exact hallR k hk hgt h2, hleft, hboundR⟩
        obtain ⟨har_lt, _, hdy_eq, hdy_pref⟩ := hd a r hblock
        rcases Nat.lt_or_ge r e with hr_lt | hr_ge
        · have hrp1_cfg : r + 1 < cfg.length := by omega
          have hrp1_um : (cfg[r + 1]).marked = false := by
            rcases hboundR with hlen | ⟨_, hfm⟩
            · omega
            · exact hfm
          have hrp1_bit : (cfg[r + 1]).bit = true := hall1 (r + 1) hrp1_cfg (by omega) hr_lt hrp1_um
          have hbit_rp1 : GetElem.getElem (markedBits cfg) (r + 1) (by rw [hbits_len]; exact hrp1_cfg) =
              true := by
            simp [markedBits, hrp1_bit]
          have hrp1_1 : countBitRange (markedBits cfg) true (r + 1) (r + 1) = 1 := by
            rw [countBitRange_singleton _ _ _ (by rw [hbits_len]; exact hrp1_cfg), hbit_rp1]; rfl
          have hrp1_0 : countBitRange (markedBits cfg) false (r + 1) (r + 1) = 0 := by
            rw [countBitRange_singleton _ _ _ (by rw [hbits_len]; exact hrp1_cfg), hbit_rp1]; rfl
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hr_lt) with hrp1_eq | hrp1_lt
          · rw [← hrp1_eq, countBitRange_split (markedBits cfg) false a r (r + 1) hre (Nat.lt_succ_self r),
              countBitRange_split (markedBits cfg) true a r (r + 1) hre (Nat.lt_succ_self r),
              hdy_eq, hrp1_0, hrp1_1]
            omega
          · have hsub := ih (e + 1 - (r + 2)) (by omega) (r + 2) e rfl hrp1_lt he
              (Or.inr ⟨hrp1_cfg, by simpa using hrp1_um⟩)
              (fun k hk h1 h2 => hall1 k hk (by omega) h2)
            rw [countBitRange_split (markedBits cfg) false a r e hre hr_lt,
              countBitRange_split (markedBits cfg) true a r e hre hr_lt,
              countBitRange_split (markedBits cfg) false (r + 1) (r + 1) e (le_refl _) hrp1_lt,
              countBitRange_split (markedBits cfg) true (r + 1) (r + 1) e (le_refl _) hrp1_lt,
              show (r + 1) + 1 = r + 2 by omega, hdy_eq, hrp1_0, hrp1_1]
            omega
        · exact hdy_pref e hae hr_ge

/-- Smallest unmarked index inside `[s..e]`. -/
theorem exists_min_unmarked_in_range (cfg : List MarkedBit) {s e i : Nat}
    (hsi : s ≤ i) (hie : i ≤ e) (he : e < cfg.length) (hui : (cfg[i]).marked = false) :
    ∃ u, s ≤ u ∧ u ≤ e ∧ ∃ hu : u < cfg.length, (cfg[u]).marked = false ∧
      ∀ k (hk : k < cfg.length), s ≤ k → k < u → (cfg[k]).marked = true := by
  suffices h : ∀ d s', s' ≤ i → d = i - s' →
      ∃ u, s' ≤ u ∧ u ≤ i ∧ ∃ hu : u < cfg.length, (cfg[u]).marked = false ∧
        ∀ k (hk : k < cfg.length), s' ≤ k → k < u → (cfg[k]).marked = true by
    rcases h (i - s) s hsi rfl with ⟨u, h1, h2, hu, hm, hall⟩
    exact ⟨u, h1, by omega, hu, hm, hall⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro s' hs' hd
      by_cases hs : (cfg[s']'(by omega)).marked = false
      · exact ⟨s', le_refl s', hs', by omega, hs, fun _ _ h1 h2 => by omega⟩
      · have hst : (cfg[s']'(by omega)).marked = true := Bool.eq_true_of_not_eq_false hs
        rcases Nat.eq_or_lt_of_le hs' with rfl | hlt
        · rw [hst] at hui; cases hui
        · rcases ih (i - (s' + 1)) (by omega) (s' + 1) hlt rfl with
            ⟨u, h1, h2, hu, hm, hall⟩
          refine ⟨u, by omega, h2, hu, hm, fun k hk hk1 hk2 => ?_⟩
          rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
          · exact hst
          · exact hall k hk hgt hk2

/-- Upper bound `countBitRange ≤` across a prefix `[s..m]` inside a maximal marked block. -/
theorem suffix_of_dyck_block_le (x : List Bool) {s₀ s m : Nat}
    (hdy : IsDyckInterval x s₀ m) (h0s : s₀ ≤ s) (hsm : s ≤ m) :
    countBitRange x true s m ≤ countBitRange x false s m := by
  rcases Nat.eq_or_lt_of_le h0s with rfl | hlt
  · exact le_of_eq hdy.2.2.1
  · have hsp1 := countBitRange_split x true s₀ (s - 1) m (by omega) (by omega)
    have hsp0 := countBitRange_split x false s₀ (s - 1) m (by omega) (by omega)
    have hpref := hdy.2.2.2 (s - 1) (by omega) (by omega)
    have heq := hdy.2.2.1
    rw [show (s - 1) + 1 = s by omega] at hsp1 hsp0
    omega

/-- **Dyck Characterization of DTK Marking (`dtkMark_isMarked_iff_dyck`):**
Position `i < x.length` is marked in `dtkMark x` iff `i` belongs to an `IsDyckInterval x s e`. -/
theorem dtkMark_isMarked_iff_dyck (x : List Bool) {i : Nat} (hi : i < x.length) :
    (GetElem.getElem (dtkMark x) i (by simpa using hi)).marked = true ↔
      ∃ s e, s ≤ i ∧ i ≤ e ∧ IsDyckInterval x s e := by
  let cfg := dtkMark x
  have hcfg_len : cfg.length = x.length := dtkMark_length x; have hbits : markedBits cfg = x := markedBits_dtkMark x
  have hd : MarkedBlocksDyck cfg := dtkMark_markedBlocksDyck x
  have hterm : DTKTerminal cfg := (dtkMark_reach_and_terminal x).2
  constructor
  · intro hm
    obtain ⟨l, r, hli, hir, hblock⟩ :=
      exists_maximalMarkedBlock cfg (by simpa [cfg, hcfg_len] using hi) hm
    exact ⟨l, r, hli, hir, hbits ▸ hd l r hblock⟩
  · rintro ⟨s, e, hsi, hie, hdy⟩
    by_contra hnm
    have hui : (cfg[i]'(by omega)).marked = false := Bool.eq_false_iff.mpr hnm
    have he_cfg : e < cfg.length := by rw [hcfg_len]; exact hdy.2.1
    obtain ⟨u, hsu, hue, hu_cfg, hum, hall_lt⟩ := exists_min_unmarked_in_range cfg hsi hie he_cfg hui
    have hsu_blocks : ∀ (_ : s < u), countBitRange x true s (u - 1) ≤ countBitRange x false s (u - 1) := by
      intro hsu_lt
      have hum1_cfg : u - 1 < cfg.length := by omega
      have hum1_mk : (cfg[u - 1]).marked = true := hall_lt (u - 1) hum1_cfg (by omega) (by omega)
      rcases expandBlockLeft_spec cfg (u - 1) hum1_cfg with ⟨hl, hallL, hboundL⟩
      let s₀ := expandBlockLeft cfg (u - 1)
      have hblock : IsMaximalMarkedBlock cfg s₀ (u - 1) := by
        refine ⟨hl, hum1_cfg, fun k hk h1 h2 => ?_, hboundL, Or.inr ⟨by omega, ?_⟩⟩
        · rcases Nat.lt_or_ge k (u - 1) with hlt | hge
          · exact hallL k hk h1 hlt
          · have hk_eq : k = u - 1 := by omega
            subst hk_eq; exact hum1_mk
        · simpa [show u - 1 + 1 = u by omega] using hum
      have hdy₀ : IsDyckInterval x s₀ (u - 1) := hbits ▸ hd s₀ (u - 1) hblock
      have hs₀_le_s : s₀ ≤ s := by
        by_contra hs₀_gt
        rcases hboundL with hzero | ⟨hs₀m1, hfm⟩
        · omega
        · have hs_le_m1 : s ≤ s₀ - 1 := by omega
          have hm1_lt_u : s₀ - 1 < u := by omega
          have ht := hall_lt (s₀ - 1) hs₀m1 hs_le_m1 hm1_lt_u; rw [ht] at hfm; cases hfm
      exact suffix_of_dyck_block_le x hdy₀ hs₀_le_s (by omega)
    by_cases hub : (cfg[u]).bit = false
    · have hxu : x[u]'(by omega) = false := by
        have hget : GetElem.getElem (markedBits cfg) u (by simp [markedBits]; omega) = false := by
          simp [markedBits, hub]
        simpa [hbits] using hget
      rcases Nat.eq_or_lt_of_le hsu with rfl | hsu_lt
      · have h0 := hdy.2.2.2 s (le_refl s) hue
        rw [countBitRange_singleton x false s (by omega),
          countBitRange_singleton x true s (by omega), hxu] at h0
        simp at h0
      · have hle := hsu_blocks hsu_lt
        have hpref := hdy.2.2.2 u hsu hue
        rw [countBitRange_split x false s (u - 1) u (by omega) (by omega),
          countBitRange_split x true s (u - 1) u (by omega) (by omega),
          show (u - 1) + 1 = u by omega,
          countBitRange_singleton x false u (by omega),
          countBitRange_singleton x true u (by omega), hxu] at hpref
        simp at hpref
        omega
    · have hub_t : (cfg[u]).bit = true := Bool.eq_true_of_not_eq_false hub
      have hxu : x[u]'(by omega) = true := by
        have hget : GetElem.getElem (markedBits cfg) u (by simp [markedBits]; omega) = true := by
          simp [markedBits, hub_t]
        simpa [hbits] using hget
      have hcu : cfg[u] = ⟨true, false⟩ := by
        rcases hce : cfg[u] with ⟨b, mk⟩
        rw [hce] at hub_t hum; dsimp only at hub_t hum; subst b mk; rfl
      have hall1 : ∀ k (hk : k < cfg.length), u ≤ k → k ≤ e →
          (cfg[k]).marked = false → (cfg[k]).bit = true := by
        intro k hk h1 h2 hmk
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact hub_t
        · cases hkb : (cfg[k]).bit with
          | true => rfl
          | false =>
              have hck : cfg[k] = ⟨false, false⟩ := by
                rcases hce : cfg[k] with ⟨b, mk⟩
                rw [hce] at hkb hmk; dsimp only at hkb hmk; subst b mk; rfl
              exact False.elim (dtkTerminal_no_10_unmarked hterm (k - u) u k hu_cfg hk hlt rfl hcu hck)
      have hue_tot : countBitRange x true u e = countBitRange x false u e := by
        rcases Nat.eq_or_lt_of_le hsu with rfl | hsu_lt
        · exact hdy.2.2.1
        · have hle := hsu_blocks hsu_lt
          have hge := hdy.2.2.2 (u - 1) (by omega) (by omega)
          have heq := hdy.2.2.1
          rw [countBitRange_split x true s (u - 1) e (by omega) (by omega),
            countBitRange_split x false s (u - 1) e (by omega) (by omega),
            show (u - 1) + 1 = u by omega] at heq
          omega
      have hu1 : countBitRange x true u u = 1 := by
        rw [countBitRange_singleton _ _ _ (by omega), hxu]; rfl
      have hu0 : countBitRange x false u u = 0 := by
        rw [countBitRange_singleton _ _ _ (by omega), hxu]; rfl
      rcases Nat.eq_or_lt_of_le hue with rfl | hue_lt
      · rw [hu1, hu0] at hue_tot; omega
      · have hex := dyck_excess_over_unmarked_ones cfg hd (e + 1 - (u + 1)) (u + 1) e rfl hue_lt he_cfg
          (Or.inr ⟨by omega, by simpa using hum⟩) (fun k hk h1 h2 => hall1 k hk (by omega) h2)
        rw [hbits] at hex; rw [countBitRange_split x true u u e (le_refl u) hue_lt,
          countBitRange_split x false u u e (le_refl u) hue_lt, hu1, hu0] at hue_tot
        omega

/-- Decidable `dtkMark` equivalence: `((dtkMark x)[i]).marked = isDtkMarkedDyck x i`. -/
theorem dtkMark_isMarked_eq_isDtkMarkedDyck (x : List Bool) {i : Nat} (hi : i < x.length) :
    (GetElem.getElem (dtkMark x) i (by simpa using hi)).marked = isDtkMarkedDyck x i := by
  apply Bool.eq_iff_iff.mpr
  rw [dtkMark_isMarked_iff_dyck x hi, isDtkMarkedDyck_eq_true_iff]

/-- Walk right from `i` to find the earliest `e' ∈ [i + 1 .. e]` achieving `IsDyckInterval x i e'`. -/
theorem dyck_find_zero_right (x : List Bool) (i e : Nat) (hie : i ≤ e) (he : e < x.length)
    (he_le : countBitRange x true i e ≤ countBitRange x false i e) :
    ∀ rem k : Nat, rem = e - k → i ≤ k → k ≤ e →
      (∀ j, i ≤ j → j ≤ k → countBitRange x false i j + 1 ≤ countBitRange x true i j) →
      ∃ e', i < e' ∧ e' ≤ e ∧ IsDyckInterval x i e' := by
  intro rem
  induction rem with
  | zero =>
      intro k hk hik hke hpos
      have hkeq : k = e := by omega
      subst hkeq
      have := hpos k hik (le_refl k); omega
  | succ rem ih =>
      intro k hk hik hke hpos
      have hk_lt_e : k < e := by omega
      have hkp1_len : k + 1 < x.length := by omega
      have hsp1 := countBitRange_split x true i k (k + 1) hik (Nat.lt_succ_self k)
      have hsp0 := countBitRange_split x false i k (k + 1) hik (Nat.lt_succ_self k)
      have hposk := hpos k hik (le_refl k)
      cases hxb : x[k + 1] with
      | false =>
          have h1s : countBitRange x true (k + 1) (k + 1) = 0 := by
            rw [countBitRange_singleton _ _ _ hkp1_len, hxb]; rfl
          have h0s : countBitRange x false (k + 1) (k + 1) = 1 := by
            rw [countBitRange_singleton _ _ _ hkp1_len, hxb]; rfl
          rw [h1s] at hsp1; rw [h0s] at hsp0
          rcases Nat.eq_or_lt_of_le hposk with heq | hgt
          · refine ⟨k + 1, by omega, by omega, by omega, hkp1_len, by omega, fun j hij hjk1 => ?_⟩
            rcases Nat.lt_or_ge j (k + 1) with hlt | hge
            · have := hpos j hij (by omega); omega
            · have hjk : j = k + 1 := by omega
              subst hjk; omega
          · refine ih (k + 1) (by omega) (by omega) (by omega) fun j hij hjkp1 => ?_
            rcases Nat.lt_or_ge j (k + 1) with hlt | hge
            · exact hpos j hij (by omega)
            · have hjk : j = k + 1 := by omega
              subst hjk; omega
      | true =>
          have h1s : countBitRange x true (k + 1) (k + 1) = 1 := by
            rw [countBitRange_singleton _ _ _ hkp1_len, hxb]; rfl
          have h0s : countBitRange x false (k + 1) (k + 1) = 0 := by
            rw [countBitRange_singleton _ _ _ hkp1_len, hxb]; rfl
          rw [h1s] at hsp1; rw [h0s] at hsp0
          refine ih (k + 1) (by omega) (by omega) (by omega) fun j hij hjkp1 => ?_
          rcases Nat.lt_or_ge j (k + 1) with hlt | hge
          · exact hpos j hij (by omega)
          · have hjk : j = k + 1 := by omega
            subst hjk; omega

/-- Walk left from `i` to find the latest `s' ∈ [s .. i - 1]` achieving `IsDyckInterval x s' i`. -/
theorem dyck_find_zero_left (x : List Bool) (s i : Nat) (hsi : s ≤ i) (hi : i < x.length)
    (hs_ge : countBitRange x false s i ≤ countBitRange x true s i) :
    ∀ rem k : Nat, rem = k - s → s ≤ k → k ≤ i →
      (∀ j, k ≤ j → j ≤ i → countBitRange x true j i + 1 ≤ countBitRange x false j i) →
      ∃ s', s ≤ s' ∧ s' < i ∧ IsDyckInterval x s' i := by
  intro rem
  induction rem with
  | zero =>
      intro k hk hsk _ hneg
      have hks : k = s := by omega
      subst hks
      have := hneg k (le_refl k) hsi; omega
  | succ rem ih =>
      intro k hk hsk hki hneg
      have hs_lt_k : s < k := by omega
      have hkm1_len : k - 1 < x.length := by omega
      have hkm1_lt_i : k - 1 < i := by omega
      have hsp1 := countBitRange_split x true (k - 1) (k - 1) i (le_refl _) hkm1_lt_i
      have hsp0 := countBitRange_split x false (k - 1) (k - 1) i (le_refl _) hkm1_lt_i
      rw [show (k - 1) + 1 = k by omega] at hsp1 hsp0
      have hnegk := hneg k (le_refl k) hki
      cases hxb : x[k - 1] with
      | true =>
          have h1s : countBitRange x true (k - 1) (k - 1) = 1 := by
            rw [countBitRange_singleton _ _ _ hkm1_len, hxb]; rfl
          have h0s : countBitRange x false (k - 1) (k - 1) = 0 := by
            rw [countBitRange_singleton _ _ _ hkm1_len, hxb]; rfl
          rw [h1s] at hsp1; rw [h0s] at hsp0
          rcases Nat.eq_or_lt_of_le hnegk with heq | hgt
          · refine ⟨k - 1, by omega, hkm1_lt_i, hkm1_lt_i, hi, by omega, fun j hjk1 hji => ?_⟩
            rcases Nat.lt_or_ge j i with hlt | hge
            · have hsp_m1 := countBitRange_split x true (k - 1) j i hjk1 hlt
              have hsp_m0 := countBitRange_split x false (k - 1) j i hjk1 hlt
              have hneg_jp1 := hneg (j + 1) (by omega) hlt
              omega
            · have hji_eq : j = i := by omega
              subst hji_eq; omega
          · refine ih (k - 1) (by omega) (by omega) (by omega) fun j hjk1 hji => ?_
            rcases Nat.eq_or_lt_of_le hjk1 with rfl | hgt_k
            · omega
            · exact hneg j (by omega) hji
      | false =>
          have h1s : countBitRange x true (k - 1) (k - 1) = 0 := by
            rw [countBitRange_singleton _ _ _ hkm1_len, hxb]; rfl
          have h0s : countBitRange x false (k - 1) (k - 1) = 1 := by
            rw [countBitRange_singleton _ _ _ hkm1_len, hxb]; rfl
          rw [h1s] at hsp1; rw [h0s] at hsp0
          refine ih (k - 1) (by omega) (by omega) (by omega) fun j hjk1 hji => ?_
          rcases Nat.eq_or_lt_of_le hjk1 with rfl | hgt_k
          · omega
          · exact hneg j (by omega) hji

/-- **One-Sided Interval Characterization of DTK Marking (`dtkMark_isMarked_iff_one_sided`):**
`x[i] = true` is marked iff it opens a Dyck interval `[i..e]`; `x[i] = false` is marked iff it closes `[s..i]`. -/
theorem dtkMark_isMarked_iff_one_sided (x : List Bool) {i : Nat} (hi : i < x.length) :
    (((x[i] = true) → ((GetElem.getElem (dtkMark x) i (by simpa using hi)).marked = true ↔
      ∃ e, i < e ∧ IsDyckInterval x i e)) ∧
     ((x[i] = false) → ((GetElem.getElem (dtkMark x) i (by simpa using hi)).marked = true ↔
      ∃ s, s < i ∧ IsDyckInterval x s i))) := by
  constructor
  · intro hxi
    rw [dtkMark_isMarked_iff_dyck x hi]
    constructor
    · rintro ⟨s, e, hsi, hie, hdy⟩
      rcases Nat.eq_or_lt_of_le hsi with rfl | hsi_lt
      · exact ⟨e, hdy.1, hdy⟩
      · have he_le : countBitRange x true i e ≤ countBitRange x false i e := by
          have hsp1 := countBitRange_split x true s (i - 1) e (by omega) (by omega)
          have hsp0 := countBitRange_split x false s (i - 1) e (by omega) (by omega)
          have hpref := hdy.2.2.2 (i - 1) (by omega) (by omega)
          have heq := hdy.2.2.1
          rw [show (i - 1) + 1 = i by omega] at hsp1 hsp0
          omega
        have hi1 : countBitRange x true i i = 1 := by rw [countBitRange_singleton _ _ _ hi, hxi]; rfl
        have hi0 : countBitRange x false i i = 0 := by rw [countBitRange_singleton _ _ _ hi, hxi]; rfl
        obtain ⟨e', hlt, _, hdy'⟩ := dyck_find_zero_right x i e hie hdy.2.1 he_le (e - i) i rfl
          (le_refl i) hie fun j hij hji => by
            have hji_eq : j = i := by omega
            subst hji_eq; rw [hi1, hi0]
        exact ⟨e', hlt, hdy'⟩
    · rintro ⟨e, hie, hdy⟩
      exact ⟨i, e, le_refl i, le_of_lt hie, hdy⟩
  · intro hxi
    rw [dtkMark_isMarked_iff_dyck x hi]
    constructor
    · rintro ⟨s, e, hsi, hie, hdy⟩
      have hi1 : countBitRange x true i i = 0 := by rw [countBitRange_singleton _ _ _ hi, hxi]; rfl
      have hi0 : countBitRange x false i i = 1 := by rw [countBitRange_singleton _ _ _ hi, hxi]; rfl
      have hs_lt : s < i := by
        rcases Nat.eq_or_lt_of_le hsi with heq | hlt
        · subst heq
          have h0 := hdy.2.2.2 s (le_refl s) hie; rw [hi1, hi0] at h0; omega
        · exact hlt
      have hs_ge := hdy.2.2.2 i hsi hie
      obtain ⟨s', _, hlt, hdy'⟩ := dyck_find_zero_left x s i hsi hi hs_ge (i - s) i rfl hsi
        (le_refl i) fun j hji hij => by
          have hji_eq : j = i := by omega
          subst hji_eq; rw [hi1, hi0]
      exact ⟨s', hlt, hdy'⟩
    · rintro ⟨s, hsi, hdy⟩
      exact ⟨s, i, le_of_lt hsi, le_refl i, hdy⟩

/-- Gate dependency bound for `TC0GateOp` against prefix wire count `off`. -/
def tc0GateUsesBelow (off : Nat) : TC0GateOp → Prop
  | .const _ => True
  | .input _ => True
  | .neg s => s < off
  | .maj srcs => ∀ s ∈ srcs, s < off
  | .ltf srcs _ _ => ∀ s ∈ srcs, s < off

/-- `tc0EvalGates` appends one Boolean output per gate. -/
theorem tc0EvalGates_length (x : List Bool) (gs : List TC0GateOp) (prev : List Bool) :
    (tc0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [tc0EvalGates, List.foldl_cons, List.length_cons]
      change (tc0EvalGates x gs (prev ++ [g.eval x prev])).length = prev.length + (gs.length + 1)
      rw [ih, List.length_append, List.length_singleton]; omega

/-- Concatenation rule for `tc0EvalGates`. -/
theorem tc0EvalGates_append (x : List Bool) (gs₁ gs₂ : List TC0GateOp) (prev : List Bool) :
    tc0EvalGates x (gs₁ ++ gs₂) prev = tc0EvalGates x gs₂ (tc0EvalGates x gs₁ prev) :=
  List.foldl_append

/-- `OracleCircuit.lookup` agrees across appended suffix wires below `prev.length`. -/
theorem lookup_append_left (prev rest : List Bool) {s : Nat} (hs : s < prev.length) :
    OracleCircuit.lookup (prev ++ rest) s = OracleCircuit.lookup prev s := by
  simp only [OracleCircuit.lookup, List.getElem?_append_left hs]

/-- `ltfWireSum` is invariant under extending `prev` when every source wire is `< prev.length`. -/
theorem ltfWireSum_append_left (prev rest : List Bool) (srcs : List Nat) (ws : List Int)
    (hsrcs : ∀ s ∈ srcs, s < prev.length) :
    ltfWireSum (prev ++ rest) srcs ws = ltfWireSum prev srcs ws := by
  unfold ltfWireSum; apply ThresholdAndNaturalProofsFrontier.intSum_congr
  intro pr hpr
  have hs := hsrcs pr.1 (List.of_mem_zip hpr).1; rw [lookup_append_left prev rest hs]

/-- Any `TC0GateOp` referencing only `< prev.length` evaluates identically on `prev ++ rest`. -/
theorem tc0GateOp_eval_append (x : List Bool) (prev rest : List Bool) (g : TC0GateOp)
    (hg : tc0GateUsesBelow prev.length g) :
    g.eval x (prev ++ rest) = g.eval x prev := by
  cases g with
  | const _ => rfl
  | input _ => rfl
  | neg s => simp only [TC0GateOp.eval, lookup_append_left prev rest hg]
  | maj srcs =>
      simp only [TC0GateOp.eval]
      have hf : srcs.filter (OracleCircuit.lookup (prev ++ rest)) =
          srcs.filter (OracleCircuit.lookup prev) :=
        List.filter_congr fun s hs => by rw [lookup_append_left prev rest (hg s hs)]
      rw [hf]
  | ltf srcs ws th => simp only [TC0GateOp.eval, ltfWireSum_append_left prev rest srcs ws hg]

/-- Layer evaluation theorem: appending gates that reference only wires `< (tc0EvalGates x pre []).length`
evaluates them in parallel against `tc0EvalGates x pre []`. -/
theorem tc0EvalGates_layer (x : List Bool) (pre gs : List TC0GateOp)
    (hgs : ∀ g ∈ gs, tc0GateUsesBelow (tc0EvalGates x pre []).length g) :
    tc0EvalGates x (pre ++ gs) [] =
      tc0EvalGates x pre [] ++ gs.map (fun g => g.eval x (tc0EvalGates x pre [])) := by
  let pv := tc0EvalGates x pre []
  change tc0EvalGates x (pre ++ gs) [] = pv ++ gs.map (fun g => g.eval x pv)
  induction gs using List.reverseRecOn with
  | nil => simp [tc0EvalGates, pv]
  | append_singleton gs' g ih =>
      have ih' := ih fun g' hg' => hgs g' (List.mem_append_left _ hg')
      have hg : tc0GateUsesBelow pv.length g := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, tc0EvalGates_append, ih', List.map_append, List.map_cons, List.map_nil]
      simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil]
      rw [tc0GateOp_eval_append x pv (gs'.map (fun g' => g'.eval x pv)) g hg, List.append_assoc]

/-- `OracleCircuit.lookup` on `x` matches `x[k]` for `k < x.length`. -/
theorem lookup_eq_getElem (x : List Bool) {k : Nat} (hk : k < x.length) :
    OracleCircuit.lookup x k = x[k] := by
  simp [OracleCircuit.lookup, List.getElem?_eq_getElem hk]

/-- Monotonicity of `tc0GateUsesBelow` in the wire limit. -/
theorem tc0GateUsesBelow_mono {a b : Nat} (hab : a ≤ b) {g : TC0GateOp}
    (h : tc0GateUsesBelow a g) : tc0GateUsesBelow b g := by
  cases g with
  | const _ => trivial
  | input _ => trivial
  | neg s => exact Nat.lt_of_lt_of_le h hab
  | maj srcs => exact fun s hs => Nat.lt_of_lt_of_le (h s hs) hab
  | ltf srcs _ _ => exact fun s hs => Nat.lt_of_lt_of_le (h s hs) hab

/-- Input layer `(List.range n).map TC0GateOp.input` evaluates to `x` whenever `x.length = n`. -/
theorem tc0EvalGates_inputs_eq (x : List Bool) (n : Nat) (hx : x.length = n) :
    tc0EvalGates x ((List.range n).map TC0GateOp.input) [] = x := by
  have h1 : ∀ k, tc0EvalGates x ((List.range k).map TC0GateOp.input) [] =
      (List.range k).map (OracleCircuit.lookup x) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0EvalGates_append, ih, List.map_append]
        rfl
  rw [h1 n]; apply List.ext_getElem
  · simp [hx]
  · intro i hi1 hi2
    have hlt : i < n := by simpa using hi1
    simp [lookup_eq_getElem x hi2]

/-- Exact length of `tc0Depths gs`. -/
theorem tc0Depths_length (gs : List TC0GateOp) : (tc0Depths gs).length = gs.length := by
  suffices h : ∀ (l : List TC0GateOp) (init : List Nat),
      (l.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init).length = init.length + l.length by
    simpa [tc0Depths] using h gs []
  intro l
  induction l with
  | nil => intro init; rfl
  | cons g gs ih =>
      intro init; simp only [List.foldl_cons, List.length_cons]
      rw [ih, List.length_append, List.length_singleton]; omega

/-- Every `.input` gate layer has depth `0` on all wires. -/
theorem tc0Depths_inputs_zero (n : Nat) :
    ∀ d ∈ tc0Depths ((List.range n).map TC0GateOp.input), d = 0 := by
  induction n with
  | zero => intro d hd; cases hd
  | succ m ih =>
      intro d hd; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil] at hd
      have hstep : tc0Depths ((List.range m).map TC0GateOp.input ++ [TC0GateOp.input m]) =
          tc0Depths ((List.range m).map TC0GateOp.input) ++ [0] := by
        simp [tc0Depths, List.foldl_append, tc0GateDepth]
      rw [hstep] at hd
      rcases List.mem_append.mp hd with hm | hm
      · exact ih d hm
      · exact List.mem_singleton.mp hm

/-- Monotonicity of `List.foldl max`: if `init ≤ d` and every `f x ≤ d`, then `foldl ≤ d`. -/
theorem foldl_max_le {α : Type} (l : List α) (f : α → Nat) (init d : Nat)
    (hi : init ≤ d) (hl : ∀ a ∈ l, f a ≤ d) :
    l.foldl (fun acc a => max acc (f a)) init ≤ d := by
  induction l generalizing init with
  | nil => exact hi
  | cons a as ih =>
      simp only [List.foldl_cons]; exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        (fun b hb => hl b (List.mem_cons_of_mem a hb))

/-- Depth bound along appending a layer `gs` whose dependencies stay strictly within `pre`. -/
theorem tc0Depths_layer_le (pre gs : List TC0GateOp) (D : Nat)
    (hpre : ∀ d ∈ tc0Depths pre, d ≤ D)
    (hgs : ∀ g ∈ gs, tc0GateUsesBelow pre.length g) :
    ∀ d ∈ tc0Depths (pre ++ gs), d ≤ D + 1 := by
  have hlen_pre : (tc0Depths pre).length = pre.length := tc0Depths_length pre
  suffices h : ∀ (l : List TC0GateOp) (rest : List Nat),
      (∀ d ∈ rest, d ≤ D + 1) →
      (∀ g ∈ l, tc0GateUsesBelow pre.length g) →
      ∀ d ∈ l.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths pre ++ rest),
        d ≤ D + 1 by
    simpa [tc0Depths, List.foldl_append] using h gs [] (fun _ h0 => by cases h0) hgs
  intro l
  induction l with
  | nil =>
      intro rest hrest _ d hd
      rcases List.mem_append.mp hd with hm | hm
      · exact Nat.le_trans (hpre d hm) (Nat.le_succ D)
      · exact hrest d hm
  | cons g gs' ih =>
      intro rest hrest hgl d hd; simp only [List.foldl_cons] at hd
      have hg : tc0GateUsesBelow pre.length g := hgl g List.mem_cons_self
      have hgate_le : tc0GateDepth (tc0Depths pre ++ rest) g ≤ D + 1 := by
        have hgetD_le : ∀ s, s < pre.length →
            (tc0Depths pre ++ rest).getD s 0 ≤ D := fun s hs => by
          have hs' : s < (tc0Depths pre).length := by rw [hlen_pre]; exact hs
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hs',
            List.getElem?_eq_getElem hs', Option.getD_some]
          exact hpre _ (List.getElem_mem hs')
        cases g with
        | const _ | input _ => simp [tc0GateDepth]
        | neg s => simp only [tc0GateDepth]; exact Nat.le_trans (hgetD_le s hg) (Nat.le_succ D)
        | maj srcs =>
            simp only [tc0GateDepth]
            have hf := foldl_max_le srcs (fun s => (tc0Depths pre ++ rest).getD s 0) 0 D
              (Nat.zero_le D) (fun s hs => hgetD_le s (hg s hs))
            omega
        | ltf srcs _ _ =>
            simp only [tc0GateDepth]
            have hf := foldl_max_le srcs (fun s => (tc0Depths pre ++ rest).getD s 0) 0 D
              (Nat.zero_le D) (fun s hs => hgetD_le s (hg s hs))
            omega
      rw [List.append_assoc] at hd; refine ih (rest ++ [tc0GateDepth (tc0Depths pre ++ rest) g]) ?_
        (fun g' hg' => hgl g' (List.mem_cons_of_mem g hg')) d hd
      intro d' hd'
      rcases List.mem_append.mp hd' with hm | hm
      · exact hrest d' hm
      · exact (List.mem_singleton.mp hm) ▸ hgate_le

/-- Unit `+1` `ltfWireSum` equals the count of `true` wires among `srcs`. -/
theorem ltfWireSum_replicate_one (prev : List Bool) (srcs : List Nat) :
    ltfWireSum prev srcs (List.replicate srcs.length (1 : Int)) =
      ((srcs.filter (OracleCircuit.lookup prev)).length : Int) := by
  induction srcs with
  | nil => rfl
  | cons s ss ih =>
      unfold ltfWireSum; rw [List.length_cons, List.replicate_succ, List.zip_cons_cons,
        ThresholdAndNaturalProofsFrontier.intSum_cons, List.filter_cons]
      change (if OracleCircuit.lookup prev s then (1 : Int) else 0) +
          ltfWireSum prev ss (List.replicate ss.length 1) = _
      rw [ih]
      cases OracleCircuit.lookup prev s with
      | false => simp
      | true => simp; omega

/-- Unit `-1` `ltfWireSum` equals the negation of the count of `true` wires among `srcs`. -/
theorem ltfWireSum_replicate_neg_one (prev : List Bool) (srcs : List Nat) :
    ltfWireSum prev srcs (List.replicate srcs.length (-1 : Int)) =
      -((srcs.filter (OracleCircuit.lookup prev)).length : Int) := by
  induction srcs with
  | nil => rfl
  | cons s ss ih =>
      unfold ltfWireSum; rw [List.length_cons, List.replicate_succ, List.zip_cons_cons,
        ThresholdAndNaturalProofsFrontier.intSum_cons, List.filter_cons]
      change (if OracleCircuit.lookup prev s then (-1 : Int) else 0) +
          ltfWireSum prev ss (List.replicate ss.length (-1)) = _
      rw [ih]
      cases OracleCircuit.lookup prev s with
      | false => simp
      | true => simp

/-- Counting `true` wires across contiguous range `[s .. s + len - 1]` in `x` equals
`((x.take (s + len)).drop s).count true`. -/
theorem range_filter_eq_countBitRange (x rest : List Bool) (s len : Nat) (hlen : s + len ≤ x.length) :
    (((List.range len).map (fun t => s + t)).filter (OracleCircuit.lookup (x ++ rest))).length =
      ((x.take (s + len)).drop s).count true := by
  induction len with
  | zero =>
      simp only [List.range_zero, List.map_nil, List.filter_nil, List.length_nil, Nat.add_zero]
      have hnil : (x.take s).drop s = [] := List.drop_eq_nil_of_le (by simp [List.length_take])
      rw [hnil]; rfl
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.filter_append, List.length_append, ih (by omega)]
      have hsm : s + m < x.length := by omega
      have htake : (x.take (s + (m + 1))).drop s = (x.take (s + m)).drop s ++ [x[s + m]] := by
        rw [show s + (m + 1) = (s + m) + 1 by omega, List.take_succ_eq_append_getElem hsm,
          List.drop_append_of_le_length (by rw [List.length_take]; omega)]
      have hlook : OracleCircuit.lookup (x ++ rest) (s + m) = x[s + m] := by
        rw [lookup_append_left x rest hsm, lookup_eq_getElem x hsm]
      rw [htake, List.count_append]; simp only [List.filter_cons, List.filter_nil, hlook]; cases x[s + m] <;> simp

/-- `maxAbsWeight ≤ 1` helper for `TC0Circuit` where every `.ltf` gate has weights in `{-1, 0, 1}`. -/
theorem tc0MaxAbsWeight_le_one_of (C : TC0Circuit)
    (hgs : ∀ g ∈ C.gates, ∀ srcs ws th, g = TC0GateOp.ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) :
    C.maxAbsWeight ≤ 1 := by
  suffices h : ∀ (gs : List TC0GateOp) (init : Nat), init ≤ 1 →
      (∀ g ∈ gs, ∀ srcs ws th, g = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) →
      gs.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc) init ≤ 1 from h C.gates 0 (Nat.zero_le 1) hgs
  intro gs
  induction gs with
  | nil => intro init hi _; exact hi
  | cons g _ ih =>
      intro init hi hg; simp only [List.foldl_cons]; apply ih _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem g hg'))
      cases g with
      | const _ | input _ | neg _ | maj _ => exact hi
      | ltf srcs ws th =>
          exact Nat.max_le.mpr ⟨hi, foldl_max_le ws Int.natAbs 0 1 (Nat.zero_le 1)
            (hg _ List.mem_cons_self srcs ws th rfl)⟩

/-- Layer-1 positive threshold gate testing `countBitRange x false s k ≤ countBitRange x true s k`. -/
def dyckGeGate (n s k : Nat) : TC0GateOp :=
  if s ≤ k ∧ k < n then
    let len := k + 1 - s
    .ltf ((List.range len).map (fun t => s + t)) (List.replicate len (1 : Int)) (((len + 1) / 2 : Nat) : Int)
  else .ltf [] [] 1

/-- Layer-1 negative threshold gate testing `countBitRange x true s k ≤ (k + 1 - s) / 2`. -/
def dyckLeGate (n s k : Nat) : TC0GateOp :=
  if s ≤ k ∧ k < n then
    let len := k + 1 - s
    .ltf ((List.range len).map (fun t => s + t)) (List.replicate len (-1 : Int)) (-((len / 2 : Nat) : Int))
  else .ltf [] [] 1

/-- Layer 1a (`n * n` `dyckGeGate` gates indexed by `p = s * n + k`). -/
def dyckGeLayer (n : Nat) : List TC0GateOp :=
  (List.range (n * n)).map fun p => dyckGeGate n (p / n) (p % n)

/-- Layer 1b (`n * n` `dyckLeGate` gates indexed by `p = s * n + k`). -/
def dyckLeLayer (n : Nat) : List TC0GateOp :=
  (List.range (n * n)).map fun p => dyckLeGate n (p / n) (p % n)

/-- Layer-2 unit-weight `AND` gate checking `IsDyckInterval x s e` for `(s, e)` covering `i`. -/
def dyckAndGate (n i s e : Nat) : TC0GateOp :=
  if s ≤ i ∧ i ≤ e ∧ s < e ∧ e < n ∧ (e + 1 - s) % 2 = 0 then
    let len := e + 1 - s
    let srcs := (n + n * n + (s * n + e)) :: (List.range len).map (fun t => n + (s * n + (s + t)))
    .ltf srcs (List.replicate (len + 1) (1 : Int)) ((len + 1 : Nat) : Int)
  else .ltf [] [] 1

/-- Layer 2 (`n * n` `dyckAndGate` gates indexed by `p = s * n + e`). -/
def dyckAndLayer (n i : Nat) : List TC0GateOp :=
  (List.range (n * n)).map fun p => dyckAndGate n i (p / n) (p % n)

/-- Layer-3 unit-weight `OR` gate over all `n * n` candidate pairs `(s, e)`. -/
def dyckOrGate (n : Nat) : TC0GateOp :=
  .ltf ((List.range (n * n)).map (fun p => n + 2 * (n * n) + p)) (List.replicate (n * n) (1 : Int)) 1

/-- Explicit depth-3 polynomial-size (`n + 3 * n² + 1`) unit-weight (`|w| ≤ 1`) `TC0Circuit`
computing `isDtkMarkedDyck x i` on every `n`-bit input without external black boxes. -/
def dtkMarkedBitTC0Circuit (n i : Nat) : TC0Circuit :=
  { varCount := n
    gates := (List.range n).map TC0GateOp.input ++ dyckGeLayer n ++ dyckLeLayer n ++
      dyckAndLayer n i ++ [dyckOrGate n]
    output := n + 3 * (n * n) }

/-- Exact wire-count formulas for `dyckGeLayer`, `dyckLeLayer`, `dyckAndLayer`, and `dtkMarkedBitTC0Circuit`. -/
@[simp] theorem dtkMarkedBitTC0Circuit_layer_lengths (n i : Nat) :
    (dyckGeLayer n).length = n * n ∧
    (dyckLeLayer n).length = n * n ∧
    (dyckAndLayer n i).length = n * n ∧
    (dtkMarkedBitTC0Circuit n i).gates.length = n + 3 * (n * n) + 1 := by
  refine ⟨by simp [dyckGeLayer], by simp [dyckLeLayer], by simp [dyckAndLayer], ?_⟩
  simp only [dtkMarkedBitTC0Circuit, dyckGeLayer, dyckLeLayer, dyckAndLayer,
    List.length_append, List.length_map, List.length_range, List.length_singleton]
  omega

/-- Index bounding helper: if `s < n` and `k < n`, then `s * n + k < n * n`. -/
theorem mul_add_lt_sq {n s k : Nat} (hs : s < n) (hk : k < n) : s * n + k < n * n := by
  have h1 : s + 1 ≤ n := hs; have h2 : (s + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
  rw [Nat.add_mul, Nat.one_mul] at h2; omega

/-- Spec for `dyckGeGate` and `dyckLeGate`: valid against `n` inputs, `tc0GateUsesBelow n`, unit weights `≤ 1`. -/
theorem dyckGeLe_gate_props (n s k : Nat) :
    (dyckGeGate n s k).valid n n = true ∧ tc0GateUsesBelow n (dyckGeGate n s k) ∧
    (dyckLeGate n s k).valid n n = true ∧ tc0GateUsesBelow n (dyckLeGate n s k) ∧
    (∀ srcs ws th, dyckGeGate n s k = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) ∧
    (∀ srcs ws th, dyckLeGate n s k = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) := by
  have hcm : ∀ (u : Int) (len : Nat), u.natAbs ≤ 1 → ∀ w ∈ List.replicate len u, w.natAbs ≤ 1 := by
    intro u len hu w hw; rw [(List.mem_replicate.mp hw).2]; exact hu
  unfold dyckGeGate dyckLeGate
  split_ifs with h
  · have hlen : ((List.range (k + 1 - s)).map (fun t => s + t)).length =
        (List.replicate (k + 1 - s) (1 : Int)).length := by simp
    have hlen2 : ((List.range (k + 1 - s)).map (fun t => s + t)).length =
        (List.replicate (k + 1 - s) (-1 : Int)).length := by simp
    have hmem : ∀ w ∈ (List.range (k + 1 - s)).map (fun t => s + t), w < n := by
      intro w hw
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw; have ht' := List.mem_range.mp ht; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [TC0GateOp.valid, decide_eq_true hlen, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
      exact hmem
    · exact hmem
    · simp only [TC0GateOp.valid, decide_eq_true hlen2, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
      exact hmem
    · exact hmem
    · intro srcs ws th heq; cases heq; exact hcm 1 _ (by decide)
    · intro srcs ws th heq; cases heq; exact hcm (-1) _ (by decide)
  · refine ⟨by simp [TC0GateOp.valid], (fun _ hw => by cases hw),
      by simp [TC0GateOp.valid], (fun _ hw => by cases hw), ?_, ?_⟩
    · intro srcs ws th heq _ hw; cases heq; cases hw
    · intro srcs ws th heq _ hw; cases heq; cases hw

/-- Spec for `dyckAndGate`: valid against `n + 2 * (n * n)`, `tc0GateUsesBelow`, unit weights `≤ 1`. -/
theorem dyckAndGate_props (n i s e : Nat) :
    (dyckAndGate n i s e).valid n (n + 2 * (n * n)) = true ∧
    tc0GateUsesBelow (n + 2 * (n * n)) (dyckAndGate n i s e) ∧
    (∀ srcs ws th, dyckAndGate n i s e = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) := by
  unfold dyckAndGate
  split_ifs with h
  · rcases h with ⟨hsi, hie, hse, hen, _⟩
    have hsn : s < n := by omega
    have hl1 : n + n * n + (s * n + e) < n + 2 * (n * n) := by
      have hm := mul_add_lt_sq hsn hen; omega
    have hmem : ∀ w ∈ (n + n * n + (s * n + e)) ::
        (List.range (e + 1 - s)).map (fun t => n + (s * n + (s + t))),
        w < n + 2 * (n * n) := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hm
      · exact hl1
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        have ht' := List.mem_range.mp ht
        have hst : s + t < n := by omega
        have hsq := mul_add_lt_sq hsn hst; omega
    have hlen : ((n + n * n + (s * n + e)) ::
        (List.range (e + 1 - s)).map (fun t => n + (s * n + (s + t)))).length =
        (List.replicate (e + 1 - s + 1) (1 : Int)).length := by simp
    refine ⟨?_, hmem, ?_⟩
    · simp only [TC0GateOp.valid, decide_eq_true hlen, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
      exact hmem
    · intro srcs ws th heq w hw
      cases heq
      rw [(List.mem_replicate.mp hw).2]
      decide
  · refine ⟨by simp [TC0GateOp.valid], (fun _ hw => by cases hw), ?_⟩
    intro srcs ws th heq _ hw; cases heq; cases hw

/-- Monotonicity of `TC0GateOp.valid` in the prefix wire bound. -/
theorem tc0GateOp_valid_le {vc p₁ p₂ : Nat} (hp : p₁ ≤ p₂) (g : TC0GateOp)
    (h : g.valid vc p₁ = true) : g.valid vc p₂ = true := by
  cases g with
  | const _ | input _ => exact h
  | neg _ => exact decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp h) hp)
  | maj _ =>
      simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at h ⊢
      exact fun s hs => Nat.lt_of_lt_of_le (h s hs) hp
  | ltf _ _ _ =>
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, fun s hs => Nat.lt_of_lt_of_le (h.2 s hs) hp⟩

/-- Layer validity predicate: gate `j` in `gs` is valid against `vc` inputs and `off + j` prior wires. -/
def tc0LayerValid (vc off : Nat) (gs : List TC0GateOp) : Prop :=
  ∀ j (hj : j < gs.length), (gs[j]).valid vc (off + j) = true

/-- Appending two valid layers yields a valid combined layer. -/
theorem tc0LayerValid_append {vc off : Nat} {gs₁ gs₂ : List TC0GateOp}
    (h1 : tc0LayerValid vc off gs₁) (h2 : tc0LayerValid vc (off + gs₁.length) gs₂) :
    tc0LayerValid vc off (gs₁ ++ gs₂) := by
  intro j hj
  rcases Nat.lt_or_ge j gs₁.length with hlt | hge
  · rw [List.getElem_append_left hlt]
    exact h1 j hlt
  · rw [List.getElem_append_right hge]
    have hj2 : j - gs₁.length < gs₂.length := by rw [List.length_append] at hj; omega
    have hv := h2 (j - gs₁.length) hj2
    rw [show off + gs₁.length + (j - gs₁.length) = off + j by omega] at hv
    exact hv

/-- Appending a valid layer when the prefix starts at offset `0`. -/
theorem tc0LayerValid_append0 {vc : Nat} {gs₁ gs₂ : List TC0GateOp}
    (h1 : tc0LayerValid vc 0 gs₁) (h2 : tc0LayerValid vc gs₁.length gs₂) :
    tc0LayerValid vc 0 (gs₁ ++ gs₂) :=
  tc0LayerValid_append h1 ((Nat.zero_add gs₁.length).symm ▸ h2)

/-- `(dtkMarkedBitTC0Circuit n i).WellFormed` holds for every `n, i : Nat`. -/
theorem dtkMarkedBitTC0Circuit_wellFormed (n i : Nat) :
    (dtkMarkedBitTC0Circuit n i).WellFormed := by
  rcases dtkMarkedBitTC0Circuit_layer_lengths n i with ⟨hgl, hll, hal, htot⟩
  refine ⟨by rw [htot]; change n + 3 * (n * n) < n + 3 * (n * n) + 1; omega, ?_⟩
  let l0 := (List.range n).map TC0GateOp.input
  let l1a := dyckGeLayer n
  let l1b := dyckLeLayer n
  let l2 := dyckAndLayer n i
  let l3 := [dyckOrGate n]
  have hv0 : tc0LayerValid n 0 l0 := fun j hj => by
    have hjn : j < n := by simpa [l0] using hj
    simp [l0, TC0GateOp.valid, hjn]
  have hv1a : tc0LayerValid n l0.length l1a := fun j hj => by
    simp only [l1a, dyckGeLayer, List.getElem_map, List.getElem_range]
    have hl0 : l0.length = n := by simp [l0]
    rw [hl0]
    exact tc0GateOp_valid_le (by omega) _ (dyckGeLe_gate_props n (j / n) (j % n)).1
  have hv1b : tc0LayerValid n (l0 ++ l1a).length l1b := fun j hj => by
    simp only [l1b, dyckLeLayer, List.getElem_map, List.getElem_range]
    have hlen : (l0 ++ l1a).length = n + n * n := by simp [l0, l1a, hgl]
    rw [hlen]
    exact tc0GateOp_valid_le (by omega) _ (dyckGeLe_gate_props n (j / n) (j % n)).2.2.1
  have hv2 : tc0LayerValid n (l0 ++ l1a ++ l1b).length l2 := fun j hj => by
    simp only [l2, dyckAndLayer, List.getElem_map, List.getElem_range]
    have hlen : (l0 ++ l1a ++ l1b).length = n + 2 * (n * n) := by simp [l0, l1a, l1b, hgl, hll]; omega
    rw [hlen]
    exact tc0GateOp_valid_le (by omega) _ (dyckAndGate_props n i (j / n) (j % n)).1
  have hv3 : tc0LayerValid n (l0 ++ l1a ++ l1b ++ l2).length l3 := fun j hj => by
    have hj0 : j = 0 := by simp [l3] at hj; omega
    subst hj0
    have hlen : (l0 ++ l1a ++ l1b ++ l2).length = n + 3 * (n * n) := by simp [l0, l1a, l1b, l2, hgl, hll, hal]; omega
    rw [hlen, Nat.add_zero]; simp only [l3, List.getElem_cons_zero, dyckOrGate, TC0GateOp.valid]
    simp only [List.length_map, List.length_range, List.length_replicate, decide_true,
      Bool.true_and, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
    rintro _ ⟨p, hp, rfl⟩
    omega
  have hv := tc0LayerValid_append0 (tc0LayerValid_append0 (tc0LayerValid_append0
    (tc0LayerValid_append0 hv0 hv1a) hv1b) hv2) hv3
  intro ⟨k, hk⟩
  have hvk := hv k (by simpa [dtkMarkedBitTC0Circuit, l0, l1a, l1b, l2, l3] using hk)
  rw [Nat.zero_add] at hvk; simpa [dtkMarkedBitTC0Circuit, l0, l1a, l1b, l2, l3] using hvk

/-- `(dtkMarkedBitTC0Circuit n i).depth ≤ 3` for every `n, i : Nat`. -/
theorem dtkMarkedBitTC0Circuit_depth_le (n i : Nat) :
    (dtkMarkedBitTC0Circuit n i).depth ≤ 3 := by
  unfold TC0Circuit.depth dtkMarkedBitTC0Circuit
  let l0 := (List.range n).map TC0GateOp.input
  let l1 := dyckGeLayer n ++ dyckLeLayer n
  let l2 := dyckAndLayer n i
  let l3 := [dyckOrGate n]
  have hd0 : ∀ d ∈ tc0Depths l0, d ≤ 0 := fun d hd => by
    rw [tc0Depths_inputs_zero n d hd]
  have h1_below : ∀ g ∈ l1, tc0GateUsesBelow l0.length g := by
    intro g hg
    have hl0 : l0.length = n := by simp [l0]
    rw [hl0]
    rcases List.mem_append.mp hg with hm | hm
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
      exact (dyckGeLe_gate_props n (p / n) (p % n)).2.1
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
      exact (dyckGeLe_gate_props n (p / n) (p % n)).2.2.2.1
  have hd1 : ∀ d ∈ tc0Depths (l0 ++ l1), d ≤ 1 := tc0Depths_layer_le l0 l1 0 hd0 h1_below
  have h2_below : ∀ g ∈ l2, tc0GateUsesBelow (l0 ++ l1).length g := by
    intro g hg
    have hl01 : (l0 ++ l1).length = n + 2 * (n * n) := by
      have hl := dtkMarkedBitTC0Circuit_layer_lengths n i; simp [l0, l1, hl.1, hl.2.1]; omega
    rw [hl01]
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg; exact (dyckAndGate_props n i (p / n) (p % n)).2.1
  have hd2 : ∀ d ∈ tc0Depths ((l0 ++ l1) ++ l2), d ≤ 2 := tc0Depths_layer_le (l0 ++ l1) l2 1 hd1 h2_below
  have h3_below : ∀ g ∈ l3, tc0GateUsesBelow ((l0 ++ l1) ++ l2).length g := by
    intro g hg
    have hg_eq : g = dyckOrGate n := List.mem_singleton.mp hg; subst hg_eq
    have hl012 : ((l0 ++ l1) ++ l2).length = n + 3 * (n * n) := by
      have hl := dtkMarkedBitTC0Circuit_layer_lengths n i; simp [l0, l1, l2, hl.1, hl.2.1, hl.2.2.1]; omega
    rw [hl012]
    intro s hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; have := List.mem_range.mp hp; omega
  have hd3 := tc0Depths_layer_le ((l0 ++ l1) ++ l2) l3 2 hd2 h3_below
  rw [show l0 ++ dyckGeLayer n ++ dyckLeLayer n ++ dyckAndLayer n i ++ [dyckOrGate n] =
      ((l0 ++ l1) ++ l2) ++ l3 by simp only [l0, l1, l2, l3, List.append_assoc]]
  exact foldl_max_le _ id 0 3 (Nat.zero_le 3) hd3

/-- `(dtkMarkedBitTC0Circuit n i).maxAbsWeight ≤ 1` for every `n, i : Nat`. -/
theorem dtkMarkedBitTC0Circuit_maxAbsWeight_le (n i : Nat) :
    (dtkMarkedBitTC0Circuit n i).maxAbsWeight ≤ 1 := by
  apply tc0MaxAbsWeight_le_one_of
  intro g hg srcs ws th hltf w hw
  unfold dtkMarkedBitTC0Circuit at hg; simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (((hm | hm) | hm) | hm) | rfl
  · obtain ⟨_, _, h⟩ := List.mem_map.mp hm; rw [← h] at hltf; cases hltf
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
    exact (dyckGeLe_gate_props n (p / n) (p % n)).2.2.2.2.1 srcs ws th hltf w hw
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
    exact (dyckGeLe_gate_props n (p / n) (p % n)).2.2.2.2.2 srcs ws th hltf w hw
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
    exact (dyckAndGate_props n i (p / n) (p % n)).2.2 srcs ws th hltf w hw
  · simp only [dyckOrGate, TC0GateOp.ltf.injEq] at hltf
    rcases hltf with ⟨_, rfl, _⟩
    rw [(List.mem_replicate.mp hw).2]
    decide

/-- Evaluation semantics of `dyckGeGate n s k` on `x` extended with suffix `rest`. -/
theorem dyckGeGate_eval (n s k : Nat) (x rest : List Bool) (hx : x.length = n) :
    (dyckGeGate n s k).eval x (x ++ rest) =
      decide (s ≤ k ∧ k < n ∧ countBitRange x false s k ≤ countBitRange x true s k) := by
  unfold dyckGeGate
  split_ifs with h
  · rcases h with ⟨hsk, hkn⟩
    have hk_len : k < x.length := by omega
    simp only [TC0GateOp.eval]
    have hsum : ltfWireSum (x ++ rest) ((List.range (k + 1 - s)).map (fun t => s + t))
        (List.replicate (k + 1 - s) (1 : Int)) = (countBitRange x true s k : Int) := by
      let srcs := (List.range (k + 1 - s)).map (fun t => s + t)
      have hlen : srcs.length = k + 1 - s := by simp [srcs]
      change ltfWireSum (x ++ rest) srcs (List.replicate (k + 1 - s) (1 : Int)) = _
      conv_lhs => rw [← hlen]
      rw [ltfWireSum_replicate_one]; dsimp only [srcs]
      rw [range_filter_eq_countBitRange x rest s (k + 1 - s) (by omega)]
      simp [countBitRange, show s + (k + 1 - s) = k + 1 by omega]
    rw [hsum]; have hsum_counts := countBitRange_true_add_false x s k hsk hk_len
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun hc => ⟨hsk, hkn, by omega⟩, fun ⟨_, _, hle⟩ => by omega⟩
  · have hfalse : (TC0GateOp.ltf [] [] 1).eval x (x ++ rest) = false := rfl
    rw [hfalse]; apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_eq_true, decide_eq_true_eq]; exact ⟨False.elim, fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩⟩

/-- Evaluation semantics of `dyckLeGate n s k` on `x` extended with suffix `rest`. -/
theorem dyckLeGate_eval (n s k : Nat) (x rest : List Bool) (hx : x.length = n) :
    (dyckLeGate n s k).eval x (x ++ rest) =
      decide (s ≤ k ∧ k < n ∧ countBitRange x true s k ≤ (k + 1 - s) / 2) := by
  unfold dyckLeGate
  split_ifs with h
  · rcases h with ⟨hsk, hkn⟩
    have hk_len : k < x.length := by omega
    simp only [TC0GateOp.eval]
    have hsum : ltfWireSum (x ++ rest) ((List.range (k + 1 - s)).map (fun t => s + t))
        (List.replicate (k + 1 - s) (-1 : Int)) = -((countBitRange x true s k : Nat) : Int) := by
      let srcs := (List.range (k + 1 - s)).map (fun t => s + t)
      have hlen : srcs.length = k + 1 - s := by simp [srcs]
      change ltfWireSum (x ++ rest) srcs (List.replicate (k + 1 - s) (-1 : Int)) = _
      conv_lhs => rw [← hlen]
      rw [ltfWireSum_replicate_neg_one]; dsimp only [srcs]
      rw [range_filter_eq_countBitRange x rest s (k + 1 - s) (by omega)]
      simp [countBitRange, show s + (k + 1 - s) = k + 1 by omega]
    rw [hsum]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun hc => ⟨hsk, hkn, by omega⟩, fun ⟨_, _, hle⟩ => by omega⟩
  · have hfalse : (TC0GateOp.ltf [] [] 1).eval x (x ++ rest) = false := rfl
    rw [hfalse]; apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_eq_true, decide_eq_true_eq]; exact ⟨False.elim, fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩⟩

/-- Non-dependent lookup helper for `u ++ v` at index `off + j` with `u.length = off`. -/
theorem lookup_append_right_getElem {u v : List Bool} {off k j : Nat}
    (hoff : u.length = off) (hj : j < v.length) (hk : k = off + j) :
    OracleCircuit.lookup (u ++ v) k = v[j]'hj := by
  subst hk hoff; simp [OracleCircuit.lookup, hj]

/-- Quotient and remainder of packed square index `s * n + k` (`k < n`). -/
theorem sq_div_mod (s k n : Nat) (hk : k < n) : (s * n + k) / n = s ∧ (s * n + k) % n = k :=
  ⟨by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add],
   by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]⟩

/-- Exact evaluation theorem: `(dtkMarkedBitTC0Circuit n i).eval x = isDtkMarkedDyck x i` on `n`-bit inputs. -/
theorem dtkMarkedBitTC0Circuit_eval (n i : Nat) (x : List Bool) (hx : x.length = n) :
    (dtkMarkedBitTC0Circuit n i).eval x = isDtkMarkedDyck x i := by
  unfold TC0Circuit.eval dtkMarkedBitTC0Circuit
  let l0 := (List.range n).map TC0GateOp.input; let l1a := dyckGeLayer n; let l1b := dyckLeLayer n
  let l2 := dyckAndLayer n i; let l3 := [dyckOrGate n]
  have h0 : tc0EvalGates x l0 [] = x := tc0EvalGates_inputs_eq x n hx
  have h1a : tc0EvalGates x (l0 ++ l1a) [] = x ++ l1a.map (fun g => g.eval x x) := by
    rw [tc0EvalGates_layer x l0 l1a (fun g hg => by
      rw [h0, hx]; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg; exact (dyckGeLe_gate_props n (p / n) (p % n)).2.1), h0]
  let vals1a := l1a.map (fun g => g.eval x x)
  have h1a_len : vals1a.length = n * n := by simp [vals1a, l1a, dyckGeLayer]
  have h1b : tc0EvalGates x (l0 ++ l1a ++ l1b) [] =
      (x ++ vals1a) ++ l1b.map (fun g => g.eval x (x ++ vals1a)) := by
    rw [tc0EvalGates_layer x (l0 ++ l1a) l1b (fun g hg => by
      rw [h1a, List.length_append, hx, h1a_len]; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
      exact tc0GateUsesBelow_mono (Nat.le_add_right n (n * n)) (dyckGeLe_gate_props n (p / n) (p % n)).2.2.2.1), h1a]
  let vals1b := l1b.map (fun g => g.eval x (x ++ vals1a))
  have h1b_len : vals1b.length = n * n := by simp [vals1b, l1b, dyckLeLayer]
  have hv12_len : (x ++ vals1a ++ vals1b).length = n + 2 * (n * n) := by simp [hx, h1a_len, h1b_len]; omega
  have h2 : tc0EvalGates x (l0 ++ l1a ++ l1b ++ l2) [] =
      (x ++ vals1a ++ vals1b) ++ l2.map (fun g => g.eval x (x ++ vals1a ++ vals1b)) := by
    have hpre_eq : tc0EvalGates x (l0 ++ l1a ++ l1b) [] = x ++ vals1a ++ vals1b := by
      simpa [List.append_assoc] using h1b
    rw [tc0EvalGates_layer x (l0 ++ l1a ++ l1b) l2 (fun g hg => by
      rw [hpre_eq, hv12_len]; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg
      exact (dyckAndGate_props n i (p / n) (p % n)).2.1), hpre_eq]
  let vals2 := l2.map (fun g => g.eval x (x ++ vals1a ++ vals1b))
  have h2_len : vals2.length = n * n := by simp [vals2, l2, dyckAndLayer]
  have hv123_len : (x ++ vals1a ++ vals1b ++ vals2).length = n + 3 * (n * n) := by
    rw [List.length_append, hv12_len, h2_len]; omega
  have h3 : tc0EvalGates x (l0 ++ l1a ++ l1b ++ l2 ++ l3) [] =
      (x ++ vals1a ++ vals1b ++ vals2) ++ [(dyckOrGate n).eval x (x ++ vals1a ++ vals1b ++ vals2)] := by
    rw [tc0EvalGates_layer x (l0 ++ l1a ++ l1b ++ l2) l3 (fun g hg => by
      have hgeq : g = dyckOrGate n := List.mem_singleton.mp hg; subst hgeq
      rw [h2, List.length_append, hv12_len, h2_len]; intro s hs
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; have := List.mem_range.mp hp; omega), h2]; rfl
  rw [h3, lookup_append_right_getElem hv123_len (by simp) (Nat.add_zero _).symm]; simp only [List.getElem_cons_zero]
  have hge_lookup : ∀ s k, s ≤ k → k < n →
      OracleCircuit.lookup (x ++ vals1a ++ vals1b) (n + (s * n + k)) =
        decide (countBitRange x false s k ≤ countBitRange x true s k) := by
    intro s k hsk hkn; have hsn : s < n := (by omega)
    have hp := mul_add_lt_sq hsn hkn; obtain ⟨hp_div, hp_mod⟩ := sq_div_mod s k n hkn
    rw [lookup_append_left (x ++ vals1a) vals1b (by rw [List.length_append, hx, h1a_len]; omega),
      lookup_append_right_getElem hx (by rw [h1a_len]; exact hp) rfl]
    simp only [vals1a, l1a, dyckGeLayer, List.getElem_map, List.getElem_range, hp_div, hp_mod]
    have hev := dyckGeGate_eval n s k x [] hx; rw [List.append_nil] at hev; rw [hev]
    apply Bool.eq_iff_iff.mpr; simp [hsk, hkn]
  have hle_lookup : ∀ s e, s ≤ e → e < n →
      OracleCircuit.lookup (x ++ vals1a ++ vals1b) (n + n * n + (s * n + e)) =
        decide (countBitRange x true s e ≤ (e + 1 - s) / 2) := by
    intro s e hse hen; have hsn : s < n := (by omega)
    have hp := mul_add_lt_sq hsn hen; obtain ⟨hp_div, hp_mod⟩ := sq_div_mod s e n hen
    rw [lookup_append_right_getElem (by rw [List.length_append, hx, h1a_len]) (by rw [h1b_len]; exact hp) rfl]
    simp only [vals1b, l1b, dyckLeLayer, List.getElem_map, List.getElem_range, hp_div, hp_mod]
    rw [dyckLeGate_eval n s e x vals1a hx]; apply Bool.eq_iff_iff.mpr; simp [hse, hen]
  have hand_eval : ∀ p, p < n * n →
      (OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2) (n + 2 * (n * n) + p) = true ↔
        (p / n ≤ i ∧ i ≤ p % n ∧ IsDyckInterval x (p / n) (p % n))) := by
    intro p hp; rw [lookup_append_right_getElem hv12_len (by rw [h2_len]; exact hp) rfl]
    simp only [vals2, l2, dyckAndLayer, List.getElem_map, List.getElem_range]
    let s := p / n; let e := p % n
    change (dyckAndGate n i s e).eval x (x ++ vals1a ++ vals1b) = true ↔ s ≤ i ∧ i ≤ e ∧ IsDyckInterval x s e
    unfold dyckAndGate; split_ifs with h
    · rcases h with ⟨hsi, hie, hse, hen, heven⟩
      have hsn : s < n := (by omega); have hps : s * n + e = p := Nat.div_add_mod' p n
      let len := e + 1 - s
      let srcs := (n + n * n + (s * n + e)) :: (List.range len).map (fun t => n + (s * n + (s + t)))
      have hsrcs_len : srcs.length = len + 1 := by simp [srcs]
      have hsum_and : ltfWireSum (x ++ vals1a ++ vals1b) srcs (List.replicate (len + 1) (1 : Int)) =
          ((srcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b))).length : Int) := by
        conv_lhs => rw [← hsrcs_len]
        exact ltfWireSum_replicate_one (x ++ vals1a ++ vals1b) srcs
      change decide (((len + 1 : Nat) : Int) ≤ ltfWireSum (x ++ vals1a ++ vals1b) srcs
        (List.replicate (len + 1) (1 : Int))) = true ↔ _
      rw [hsum_and, decide_eq_true_eq]
      have hfilt_all : (srcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b))).length = srcs.length ↔
          ∀ w ∈ srcs, OracleCircuit.lookup (x ++ vals1a ++ vals1b) w = true :=
        ⟨fun heq w hw => by by_contra hnf; have := List.length_filter_lt_length_iff_exists.mpr ⟨w, hw, hnf⟩; omega,
         fun hall => by rw [List.filter_eq_self.mpr hall]⟩
      have hge_le : (srcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b))).length ≤ srcs.length :=
        List.length_filter_le _ _
      constructor
      · intro hge
        have hall := hfilt_all.mp (by omega); have hle_b := hall (n + n * n + (s * n + e)) List.mem_cons_self
        rw [hle_lookup s e (le_of_lt hse) hen, decide_eq_true_eq] at hle_b
        have hpref_b : ∀ k, s ≤ k → k ≤ e → countBitRange x false s k ≤ countBitRange x true s k := by
          intro k hsk hke
          have hmem : n + (s * n + k) ∈ srcs := List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨k - s, List.mem_range.mpr (by omega), by simp [show s + (k - s) = k by omega]⟩)
          have hgk := hall _ hmem; rw [hge_lookup s k hsk (by omega), decide_eq_true_eq] at hgk; exact hgk
        have hge_e := hpref_b e (le_of_lt hse) (le_refl e)
        have htot := countBitRange_true_add_false x s e (le_of_lt hse) (by omega)
        refine ⟨hsi, hie, hse, by omega, by omega, hpref_b⟩
      · rintro ⟨_, _, hdy⟩
        have hall : ∀ w ∈ srcs, OracleCircuit.lookup (x ++ vals1a ++ vals1b) w = true := fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hm
          · rw [hle_lookup s e (le_of_lt hse) hen, decide_eq_true_eq]
            have htot := countBitRange_true_add_false x s e (le_of_lt hse) (by omega); have := hdy.2.2.1; omega
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm; have ht' := List.mem_range.mp ht
            rw [hge_lookup s (s + t) (Nat.le_add_right s t) (by omega), decide_eq_true_eq]
            exact hdy.2.2.2 (s + t) (Nat.le_add_right s t) (by omega)
        rw [hfilt_all.mpr hall, hsrcs_len]
    · simp only [TC0GateOp.eval, ltfWireSum, List.zip_nil_left, ThresholdAndNaturalProofsFrontier.intSum_nil]
      refine ⟨fun hf => by simp at hf, fun ⟨hsi, hie, hdy⟩ => ?_⟩
      have htot := countBitRange_true_add_false x s e (le_of_lt hdy.1) hdy.2.1
      exact False.elim (h ⟨hsi, hie, hdy.1, by rw [← hx]; exact hdy.2.1, by have := hdy.2.2.1; omega⟩)
  let orSrcs := (List.range (n * n)).map (fun p => n + 2 * (n * n) + p)
  have hor_len : orSrcs.length = n * n := by simp [orSrcs]
  have hsum_or : ltfWireSum (x ++ vals1a ++ vals1b ++ vals2) orSrcs (List.replicate (n * n) (1 : Int)) =
      ((orSrcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2))).length : Int) := by
    conv_lhs => rw [← hor_len]
    exact ltfWireSum_replicate_one (x ++ vals1a ++ vals1b ++ vals2) orSrcs
  change decide (1 ≤ ltfWireSum (x ++ vals1a ++ vals1b ++ vals2) orSrcs
    (List.replicate (n * n) (1 : Int))) = isDtkMarkedDyck x i
  rw [hsum_or, Bool.eq_iff_iff, decide_eq_true_eq, isDtkMarkedDyck_eq_true_iff]
  constructor
  · intro hpos
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega) :
      orSrcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2)) ≠ [])
    rcases List.mem_filter.mp hw with ⟨hm, hlook⟩; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hsi, hie, hdy⟩ := (hand_eval p (List.mem_range.mp hp)).mp hlook; exact ⟨p / n, p % n, hsi, hie, hdy⟩
  · rintro ⟨s, e, hsi, hie, hdy⟩
    have hen : e < n := by rw [← hx]; exact hdy.2.1
    let p := s * n + e
    have hp_lt : p < n * n := mul_add_lt_sq (by omega) hen
    obtain ⟨hp_div, hp_mod⟩ := sq_div_mod s e n hen
    have hp_div' : p / n = s := hp_div; have hp_mod' : p % n = e := hp_mod
    have hlook : OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2) (n + 2 * (n * n) + p) = true :=
      (hand_eval p hp_lt).mpr ⟨hp_div' ▸ hsi, hp_mod' ▸ hie, hp_div' ▸ hp_mod' ▸ hdy⟩
    have hmem : n + 2 * (n * n) + p ∈ orSrcs.filter (OracleCircuit.lookup (x ++ vals1a ++ vals1b ++ vals2)) :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, List.mem_range.mpr hp_lt, rfl⟩, hlook⟩
    have := List.length_pos_of_mem hmem; omega

/-- Complete `TC⁰` marking circuit correctness: on any `n`-bit input and `i < n`,
`(dtkMarkedBitTC0Circuit n i).eval x = ((dtkMark x)[i]).marked`. -/
theorem dtkMarkedBitTC0Circuit_spec (n i : Nat) (hi : i < n) (x : List Bool) (hx : x.length = n) :
    (dtkMarkedBitTC0Circuit n i).eval x =
      (GetElem.getElem (dtkMark x) i (by simpa [hx] using hi)).marked := by
  rw [dtkMarkedBitTC0Circuit_eval n i x hx, ← dtkMark_isMarked_eq_isDtkMarkedDyck x (by omega)]

/-! ## Section 3: Unmarked Replacement, Hamming Metrics, & DTK Symmetric Chain Partition -/

/-- Unmarked bit extraction on a marked entry drops it. -/
@[simp] theorem unmarkedBits_cons_true {m : MarkedBit} (ms : List MarkedBit) (hm : m.marked = true) :
    unmarkedBits (m :: ms) = unmarkedBits ms := by simp [unmarkedBits, hm]

/-- Unmarked bit extraction on an unmarked entry prepends `m.bit`. -/
@[simp] theorem unmarkedBits_cons_false {m : MarkedBit} (ms : List MarkedBit) (hm : m.marked = false) :
    unmarkedBits (m :: ms) = m.bit :: unmarkedBits ms := by simp [unmarkedBits, hm]

/-- Unmarked count on a marked entry ignores it. -/
@[simp] theorem unmarkedCount_cons_true {m : MarkedBit} (ms : List MarkedBit) (hm : m.marked = true) :
    unmarkedCount (m :: ms) = unmarkedCount ms := by simp [unmarkedCount, hm]

/-- Unmarked count on an unmarked entry increments by `1`. -/
@[simp] theorem unmarkedCount_cons_false {m : MarkedBit} (ms : List MarkedBit) (hm : m.marked = false) :
    unmarkedCount (m :: ms) = unmarkedCount ms + 1 := by simp [unmarkedCount, hm]

/-- `(unmarkedBits s).length = unmarkedCount s`. -/
@[simp] theorem unmarkedBits_length (s : List MarkedBit) : (unmarkedBits s).length = unmarkedCount s := by
  simp [unmarkedBits, unmarkedCount]

/-- Replaces the unmarked bit values of `s` from left to right using bits from `u`. -/
def replaceUnmarked : List MarkedBit → List Bool → List MarkedBit
  | [], _ => []
  | m :: ms, u =>
      if m.marked then m :: replaceUnmarked ms u
      else match u with
        | [] => m :: replaceUnmarked ms []
        | b :: bs => ⟨b, false⟩ :: replaceUnmarked ms bs

/-- `replaceUnmarked` preserves list length. -/
@[simp] theorem replaceUnmarked_length (s : List MarkedBit) (u : List Bool) :
    (replaceUnmarked s u).length = s.length := by
  induction s generalizing u with
  | nil => rfl
  | cons m ms ih => dsimp only [replaceUnmarked]; split_ifs <;> [simp [ih]; cases u <;> simp [ih]]

/-- `replaceUnmarked` preserves `unmarkedCount`. -/
@[simp] theorem unmarkedCount_replaceUnmarked (s : List MarkedBit) (u : List Bool) :
    unmarkedCount (replaceUnmarked s u) = unmarkedCount s := by
  induction s generalizing u with
  | nil => rfl
  | cons m ms ih =>
      cases hm : m.marked <;> [(cases u <;> simp [replaceUnmarked, hm, ih]); simp [replaceUnmarked, hm, ih]]

/-- Extracting `unmarkedBits` after `replaceUnmarked s u` recovers `u` when `u.length = unmarkedCount s`. -/
theorem unmarkedBits_replaceUnmarked (s : List MarkedBit) (u : List Bool)
    (hu : u.length = unmarkedCount s) : unmarkedBits (replaceUnmarked s u) = u := by
  induction s generalizing u with
  | nil =>
      have hu0 : u.length = 0 := by simpa [unmarkedCount] using hu
      rw [List.length_eq_zero_iff.mp hu0]; rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true => simpa [replaceUnmarked, hm] using ih u (by simpa [hm] using hu)
      | false =>
          cases u with
          | nil => simp [hm] at hu
          | cons b bs => simpa [replaceUnmarked, hm] using ih bs (by simp [hm] at hu; omega)

/-- `replaceUnmarked s (unmarkedBits s) = s`. -/
theorem replaceUnmarked_unmarkedBits (s : List MarkedBit) : replaceUnmarked s (unmarkedBits s) = s := by
  induction s with
  | nil => rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true => simp [replaceUnmarked, hm, ih]
      | false => have hme : MarkedBit.mk m.bit false = m := by cases m; simp_all
                 simp [replaceUnmarked, hm, ih, hme]

/-- Iterated `replaceUnmarked` overwrites the prior unmarked list cleanly. -/
theorem replaceUnmarked_replaceUnmarked (s : List MarkedBit) (u₁ u₂ : List Bool)
    (hu₁ : u₁.length = unmarkedCount s) (hu₂ : u₂.length = unmarkedCount s) :
    replaceUnmarked (replaceUnmarked s u₁) u₂ = replaceUnmarked s u₂ := by
  induction s generalizing u₁ u₂ with
  | nil => rfl
  | cons m ms ih =>
      cases hm : m.marked with
      | true => simp [replaceUnmarked, hm, ih u₁ u₂ (by simpa [hm] using hu₁) (by simpa [hm] using hu₂)]
      | false =>
          cases u₁ with
          | nil => simp [hm] at hu₁
          | cons _ bs₁ => cases u₂ with
            | nil => simp [hm] at hu₂
            | cons _ bs₂ =>
                simp [replaceUnmarked, hm, ih bs₁ bs₂ (by simp [hm] at hu₁; omega) (by simp [hm] at hu₂; omega)]

/-- Element access in `replaceUnmarked s u`: marked indices keep `s[k]`; unmarked indices keep `.marked = false`. -/
theorem replaceUnmarked_getElem_spec (s : List MarkedBit) (u : List Bool) (k : Nat) (hk : k < s.length) :
    (GetElem.getElem (replaceUnmarked s u) k (by simpa using hk)).marked = (s[k]).marked ∧
    ((s[k]).marked = true → GetElem.getElem (replaceUnmarked s u) k (by simpa using hk) = s[k]) := by
  induction s generalizing u k with
  | nil => simp at hk
  | cons m ms ih => cases k with
    | zero => cases hm : m.marked <;> [(cases u <;> simp [replaceUnmarked, hm]); simp [replaceUnmarked, hm]]
    | succ k' =>
        have hk' : k' < ms.length := by simpa using hk
        cases hm : m.marked <;>
          [(cases u <;> simpa [replaceUnmarked, hm] using ih _ k' hk'); simpa [replaceUnmarked, hm] using ih u k' hk']

/-- `DTKReach` preserves all marked positions. -/
theorem dtkReach_marked_mono {s₁ s₂ : List MarkedBit} (hr : DTKReach s₁ s₂)
    {k : Nat} (h1 : k < s₁.length) (h2 : k < s₂.length) (hm : (s₁[k]).marked = true) :
    (s₂[k]).marked = true := by
  induction hr generalizing k with
  | refl _ => exact hm
  | @step a b _ hst _ ih =>
      rcases hst with ⟨i, j, _, rfl⟩
      have hm' : (GetElem.getElem (markPairAt a i j) k (by simpa using h1)).marked = true := by
        rw [markPairAt_getElem a i j k (by simpa using h1)]; split_ifs <;> [rfl; exact hm]
      exact ih (by simpa using h1) h2 hm'

/-- Ordered list of unmarked indices in `s`, offset by `off`. -/
def unmarkedPositionsAux : List MarkedBit → Nat → List Nat
  | [], _ => []
  | m :: ms, off => if m.marked then unmarkedPositionsAux ms (off + 1) else off :: unmarkedPositionsAux ms (off + 1)

/-- Ordered list of unmarked coordinate positions in `s`. -/
def unmarkedPositions (s : List MarkedBit) : List Nat := unmarkedPositionsAux s 0

/-- `unmarkedPositionsAux` length equals `unmarkedCount`. -/
@[simp] theorem unmarkedPositionsAux_length (s : List MarkedBit) (off : Nat) :
    (unmarkedPositionsAux s off).length = unmarkedCount s := by
  induction s generalizing off with
  | nil => rfl
  | cons m ms ih => cases hm : m.marked <;> simp [unmarkedPositionsAux, hm, ih]

/-- `unmarkedPositions` length equals `unmarkedCount`. -/
@[simp] theorem unmarkedPositions_length (s : List MarkedBit) :
    (unmarkedPositions s).length = unmarkedCount s := unmarkedPositionsAux_length s 0

/-- Elements of `unmarkedPositionsAux s off` stay within `[off, off + s.length)`. -/
theorem unmarkedPositionsAux_bounds (s : List MarkedBit) (off k : Nat)
    (hk : k < (unmarkedPositionsAux s off).length) :
    off ≤ GetElem.getElem (unmarkedPositionsAux s off) k hk ∧
    GetElem.getElem (unmarkedPositionsAux s off) k hk < off + s.length := by
  induction s generalizing off k with
  | nil => simp [unmarkedPositionsAux] at hk
  | cons m ms ih => cases hm : m.marked with
    | true =>
        have := ih (off + 1) k (by simpa [unmarkedPositionsAux, hm] using hk)
        simp only [unmarkedPositionsAux, hm, ↓reduceIte, List.length_cons] at hk ⊢; omega
    | false => cases k with
      | zero => simp [unmarkedPositionsAux, hm]
      | succ k' =>
          have := ih (off + 1) k' (by simpa [unmarkedPositionsAux, hm] using hk)
          simp only [unmarkedPositionsAux, hm, Bool.false_eq_true, ↓reduceIte,
            List.getElem_cons_succ, List.length_cons]; omega

/-- `unmarkedPositionsAux` is strictly increasing. -/
theorem unmarkedPositionsAux_strictMono (s : List MarkedBit) (off a b : Nat)
    (ha : a < (unmarkedPositionsAux s off).length)
    (hb : b < (unmarkedPositionsAux s off).length) (hab : a < b) :
    GetElem.getElem (unmarkedPositionsAux s off) a ha <
    GetElem.getElem (unmarkedPositionsAux s off) b hb := by
  induction s generalizing off a b with
  | nil => simp [unmarkedPositionsAux] at ha
  | cons m ms ih => cases hm : m.marked with
    | true =>
        simpa [unmarkedPositionsAux, hm] using
          ih (off + 1) a b (by simpa [unmarkedPositionsAux, hm] using ha)
            (by simpa [unmarkedPositionsAux, hm] using hb) hab
    | false => cases a with
      | zero => cases b with
        | zero => omega
        | succ b' =>
            have := unmarkedPositionsAux_bounds ms (off + 1) b' (by simpa [unmarkedPositionsAux, hm] using hb)
            simp [unmarkedPositionsAux, hm]; omega
      | succ a' => cases b with
        | zero => omega
        | succ b' =>
            simpa [unmarkedPositionsAux, hm] using
              ih (off + 1) a' b' (by simpa [unmarkedPositionsAux, hm] using ha)
                (by simpa [unmarkedPositionsAux, hm] using hb) (by omega)

/-- `unmarkedPositionsAux` maps `k` to its exact unmarked `MarkedBit` and `unmarkedBits` entry. -/
theorem unmarkedPositionsAux_getElem (s : List MarkedBit) (off k : Nat)
    (hk : k < (unmarkedPositionsAux s off).length) :
    ∃ hp : GetElem.getElem (unmarkedPositionsAux s off) k hk - off < s.length,
      (s[GetElem.getElem (unmarkedPositionsAux s off) k hk - off]'hp).marked = false ∧
      (s[GetElem.getElem (unmarkedPositionsAux s off) k hk - off]'hp).bit =
        GetElem.getElem (unmarkedBits s) k (by simp at hk ⊢; exact hk) := by
  induction s generalizing off k with
  | nil => simp [unmarkedPositionsAux] at hk
  | cons m ms ih => cases hm : m.marked with
    | true =>
        have hk' : k < (unmarkedPositionsAux ms (off + 1)).length := by simpa [unmarkedPositionsAux, hm] using hk
        obtain ⟨hp, hmk, hbt⟩ := ih (off + 1) k hk'; have hbd := unmarkedPositionsAux_bounds ms (off + 1) k hk'
        have hidx : GetElem.getElem (unmarkedPositionsAux ms (off + 1)) k hk' - off =
            (GetElem.getElem (unmarkedPositionsAux ms (off + 1)) k hk' - (off + 1)) + 1 := by omega
        refine ⟨by simp [unmarkedPositionsAux, hm]; omega, ?_, ?_⟩ <;> simp [unmarkedPositionsAux, hm, hidx, hmk, hbt]
    | false => cases k with
      | zero => exact ⟨by simp [unmarkedPositionsAux, hm], by simp [unmarkedPositionsAux, hm],
          by simp [unmarkedPositionsAux, hm]⟩
      | succ k' =>
          have hk' : k' < (unmarkedPositionsAux ms (off + 1)).length := by simpa [unmarkedPositionsAux, hm] using hk
          obtain ⟨hp, hmk, hbt⟩ := ih (off + 1) k' hk'; have hbd := unmarkedPositionsAux_bounds ms (off + 1) k' hk'
          have hidx : GetElem.getElem (unmarkedPositionsAux ms (off + 1)) k' hk' - off =
              (GetElem.getElem (unmarkedPositionsAux ms (off + 1)) k' hk' - (off + 1)) + 1 := by omega
          refine ⟨by simp [unmarkedPositionsAux, hm]; omega, ?_, ?_⟩ <;> simp [unmarkedPositionsAux, hm, hidx, hmk, hbt]

/-- `replaceUnmarked` preserves `unmarkedPositionsAux`. -/
@[simp] theorem unmarkedPositionsAux_replaceUnmarked (s : List MarkedBit) (u : List Bool) (off : Nat) :
    unmarkedPositionsAux (replaceUnmarked s u) off = unmarkedPositionsAux s off := by
  induction s generalizing u off with
  | nil => rfl
  | cons m ms ih => cases hm : m.marked with
    | true => simp [replaceUnmarked, unmarkedPositionsAux, hm, ih]
    | false => cases u <;> simp [replaceUnmarked, unmarkedPositionsAux, hm, ih]

/-- Every unmarked position `p` in `s` appears in `unmarkedPositions s` at its matching `unmarkedBits` index. -/
theorem exists_unmarkedPosition_of_unmarked (s : List MarkedBit) (p : Nat) (hp : p < s.length)
    (hm : (s[p]).marked = false) :
    ∃ k, ∃ hk : k < (unmarkedPositions s).length, GetElem.getElem (unmarkedPositions s) k hk = p ∧
      GetElem.getElem (unmarkedBits s) k (by simp at hk ⊢; exact hk) = (s[p]).bit := by
  suffices h : ∀ (l : List MarkedBit) (q off : Nat) (hq : q < l.length),
      (l[q]).marked = false → ∃ k, ∃ hk : k < (unmarkedPositionsAux l off).length,
        GetElem.getElem (unmarkedPositionsAux l off) k hk = off + q ∧
        GetElem.getElem (unmarkedBits l) k (by simp at hk ⊢; exact hk) = (l[q]).bit from
    by simpa [unmarkedPositions] using h s p 0 hp hm
  intro l q off hq hmq
  induction l generalizing q off with
  | nil => simp at hq
  | cons m ms ih => cases hmk : m.marked with
    | true => cases q with
      | zero => simp [hmk] at hmq
      | succ q' =>
          obtain ⟨k, hk, heq, hbt⟩ := ih q' (off + 1) (by simpa using hq) (by simpa using hmq)
          exact ⟨k, by simpa [unmarkedPositionsAux, hmk] using hk,
            by simpa [unmarkedPositionsAux, hmk, Nat.add_assoc, Nat.add_comm 1 q'] using heq,
            by simpa [hmk] using hbt⟩
    | false => cases q with
      | zero => exact ⟨0, by simp [unmarkedPositionsAux, hmk],
          by simp [unmarkedPositionsAux, hmk], by simp [hmk]⟩
      | succ q' =>
          obtain ⟨k, hk, heq, hbt⟩ := ih q' (off + 1) (by simpa using hq) (by simpa using hmq)
          refine ⟨k + 1, by simp [unmarkedPositionsAux, hmk] at hk ⊢; exact hk, ?_, by simpa [hmk] using hbt⟩
          simp [unmarkedPositionsAux, hmk, heq]; omega

/-- If `unmarkedBits s` has no `true` before `false`, then no unmarked `1` precedes an unmarked `0` in `s`. -/
theorem no_10_unmarked_of_unmarkedBits (s : List MarkedBit)
    (hno : ∀ i j (hi : i < (unmarkedBits s).length) (hj : j < (unmarkedBits s).length),
      i < j → GetElem.getElem (unmarkedBits s) i hi = true → GetElem.getElem (unmarkedBits s) j hj = false → False) :
    ∀ i j (hi : i < s.length) (hj : j < s.length),
      i < j → s[i] = ⟨true, false⟩ → s[j] = ⟨false, false⟩ → False := by
  intro i j hi hj hij hsi hsj
  obtain ⟨ki, hki, hpi, hbi⟩ := exists_unmarkedPosition_of_unmarked s i hi (by simp [hsi])
  obtain ⟨kj, hkj, hpj, hbj⟩ := exists_unmarkedPosition_of_unmarked s j hj (by simp [hsj])
  have hlt : ki < kj := by
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hgt
    · omega
    · have := unmarkedPositionsAux_strictMono s 0 kj ki hkj hki hgt
      change GetElem.getElem (unmarkedPositions s) kj hkj < GetElem.getElem (unmarkedPositions s) ki hki at this
      omega
  exact hno ki kj (by simp at hki ⊢; exact hki) (by simp at hkj ⊢; exact hkj) hlt
    (by simp [hbi, hsi]) (by simp [hbj, hsj])

/-- Shadow-marking invariant linking `DTKReach s₁ t` to `DTKReach s₂ cfg`. -/
def DTKShadow (t cfg s₁ s₂ : List MarkedBit) : Prop :=
  s₁.length = t.length ∧ s₂.length = t.length ∧ cfg.length = t.length ∧
  ∀ k (h1 : k < s₁.length) (h2 : k < s₂.length) (ht : k < t.length) (hc : k < cfg.length),
    (s₂[k]).marked = (s₁[k]).marked ∧
    ((t[k]).marked = true → (s₂[k]).bit = (s₁[k]).bit) ∧
    ((t[k]).marked = false → (s₁[k]).marked = false → (s₂[k]).bit = (cfg[k]).bit)

/-- Inductive helper for `dtkReach_shadow` without target-list variable shadowing. -/
theorem dtkReach_shadow_aux (cfg : List MarkedBit) :
    ∀ {s₁ u : List MarkedBit}, DTKReach s₁ u → ∀ s₂, cfg.length = u.length →
      (∀ k (hu : k < u.length) (hc : k < cfg.length), (cfg[k]).marked = (u[k]).marked) →
      (∀ k (hu : k < u.length) (hc : k < cfg.length), (u[k]).marked = true → (cfg[k]).bit = (u[k]).bit) →
      DTKShadow u cfg s₁ s₂ → DTKReach s₂ cfg := by
  intro s₁ u hr
  induction hr with
  | @refl u =>
      intro s₂ hcfg_len hcfg_mk hcfg_bit hsh
      have h_eq : s₂ = cfg := by
        rcases hsh with ⟨_, h2, _, hall⟩
        apply List.ext_getElem (h2.trans hcfg_len.symm)
        intro k hk2 hkc
        have hk1 : k < u.length := h2 ▸ hk2
        obtain ⟨hm, hb_t, hb_f⟩ := hall k hk1 hk2 hk1 hkc
        have hmk : (s₂[k]).marked = (cfg[k]).marked := hm.trans (hcfg_mk k hk1 hkc).symm
        have hbt : (s₂[k]).bit = (cfg[k]).bit := by
          cases htm : (u[k]).marked with
          | true => exact (hb_t htm).trans (hcfg_bit k hk1 hkc htm).symm
          | false => exact hb_f htm htm
        rcases hs2 : s₂[k] with ⟨b₂, m₂⟩; rcases hcf : cfg[k] with ⟨bc, mc⟩
        rw [hs2, hcf] at hmk hbt; dsimp only at hmk hbt; subst hmk hbt; rfl
      exact h_eq ▸ .refl cfg
  | @step s₁' s₁'' t hst hr' ih =>
      intro s₂ hcfg_len hcfg_mk hcfg_bit hsh
      rcases hst with ⟨i, j, ⟨hij, hi, hj, hsi, hsj, hmid⟩, rfl⟩
      rcases hsh with ⟨hl1, hl2, hlc, hall⟩
      have hit : i < t.length := hl1 ▸ hi; have hjt : j < t.length := hl1 ▸ hj
      have his2 : i < s₂.length := hl2 ▸ hit; have hjs2 : j < s₂.length := hl2 ▸ hjt
      have hti : (t[i]).marked = true := dtkReach_marked_mono hr' (by simp [hi]) hit (by
        rw [markPairAt_getElem s₁' i j i (by simp [hi])]; simp)
      have htj : (t[j]).marked = true := dtkReach_marked_mono hr' (by simp [hj]) hjt (by
        rw [markPairAt_getElem s₁' i j j (by simp [hj])]; simp)
      obtain ⟨hmi, hbi, _⟩ := hall i hi his2 hit (hlc ▸ hit)
      obtain ⟨hmj, hbj, _⟩ := hall j hj hjs2 hjt (hlc ▸ hjt)
      have hs2i : s₂[i] = ⟨true, false⟩ := by
        rcases hs_eq : s₂[i] with ⟨b, mk⟩; have hb := hbi hti; have hm := hmi
        rw [hs_eq] at hb hm; rw [hsi] at hb hm; dsimp only at hb hm; subst hb hm; rfl
      have hs2j : s₂[j] = ⟨false, false⟩ := by
        rcases hs_eq : s₂[j] with ⟨b, mk⟩; have hb := hbj htj; have hm := hmj
        rw [hs_eq] at hb hm; rw [hsj] at hb hm; dsimp only at hb hm; subst hb hm; rfl
      have hstep2 : DTKStep s₂ (markPairAt s₂ i j) := ⟨i, j, ⟨hij, his2, hjs2, hs2i, hs2j, fun k hk hlo hhi =>
        (hall k (by omega) hk (by omega) (by omega)).1.trans (hmid k (by omega) hlo hhi)⟩, rfl⟩
      have hsh' : DTKShadow t cfg (markPairAt s₁' i j) (markPairAt s₂ i j) := by
        refine ⟨by simp [hl1], by simp [hl2], hlc, fun k hk1 hk2 hkt hkc => ?_⟩
        obtain ⟨hmk, hbt, hbf⟩ := hall k (by simpa using hk1) (by simpa using hk2) hkt hkc
        rw [markPairAt_getElem s₁' i j k hk1, markPairAt_getElem s₂ i j k hk2]
        split_ifs with hcond
        · exact ⟨rfl, fun htm => hbt htm, fun _ hm_eq => by simp at hm_eq⟩
        · exact ⟨hmk, hbt, hbf⟩
      exact .step hstep2 (ih (markPairAt s₂ i j) hcfg_len hcfg_mk hcfg_bit hsh')

/-- Stepping `s₁ → s₁'` along `DTKReach s₁ t` lifts to `DTKReach s₂ cfg`. -/
theorem dtkReach_shadow (t cfg : List MarkedBit) (hcfg_len : cfg.length = t.length)
    (hcfg_mk : ∀ k (ht : k < t.length) (hc : k < cfg.length), (cfg[k]).marked = (t[k]).marked)
    (hcfg_bit : ∀ k (ht : k < t.length) (hc : k < cfg.length), (t[k]).marked = true → (cfg[k]).bit = (t[k]).bit) :
    ∀ s₁ s₂ : List MarkedBit, DTKReach s₁ t → DTKShadow t cfg s₁ s₂ → DTKReach s₂ cfg :=
  fun _ _ hr hsh => dtkReach_shadow_aux cfg hr _ hcfg_len hcfg_mk hcfg_bit hsh

/-- **Confluence After Unmarked Replacement:**
Replacing the unmarked bits of `dtkMark x` by any `u` containing no `1` before `0` preserves the exact DTK marking. -/
theorem dtkMark_replaceUnmarked_of_no_10 (x u : List Bool)
    (hlen : u.length = unmarkedCount (dtkMark x))
    (hno : ∀ i j (hi : i < u.length) (hj : j < u.length), i < j → u[i] = true → u[j] = false → False) :
    dtkMark (markedBits (replaceUnmarked (dtkMark x) u)) = replaceUnmarked (dtkMark x) u := by
  let t := dtkMark x; let cfg := replaceUnmarked t u
  have ht_len : t.length = x.length := dtkMark_length x
  have hcfg_len : cfg.length = t.length := replaceUnmarked_length t u
  have hsh : DTKShadow t cfg (initMarked x) (initMarked (markedBits cfg)) := by
    refine ⟨by simp [ht_len], by simp [markedBits, hcfg_len, ht_len], hcfg_len, fun k h1 h2 hkt hkc => ?_⟩
    simp only [initMarked_getElem]
    refine ⟨trivial, fun htm => ?_, fun _ _ => by simp [markedBits]⟩
    have hsp := (replaceUnmarked_getElem_spec t u k hkt).2 htm
    have hg := congrArg (fun l : List Bool => l[k]?) (markedBits_dtkMark x)
    rw [List.getElem?_eq_getElem (by simp [markedBits]; omega), List.getElem?_eq_getElem (by omega)] at hg
    have hbit_tx : (t[k]).bit = x[k]'(by omega) := by
      have hg' := Option.some.inj hg; simpa [markedBits, t] using hg'
    simp [markedBits, cfg, congrArg MarkedBit.bit hsp, hbit_tx]
  have hreach := dtkReach_shadow t cfg hcfg_len
    (fun k ht _ => (replaceUnmarked_getElem_spec t u k ht).1)
    (fun k ht _ htm => congrArg MarkedBit.bit ((replaceUnmarked_getElem_spec t u k ht).2 htm))
    (initMarked x) (initMarked (markedBits cfg)) (dtkMark_reach_and_terminal x).1 hsh
  have hub : unmarkedBits cfg = u := unmarkedBits_replaceUnmarked t u hlen
  have hterm : DTKTerminal cfg := fun i j ⟨_, hi, hj, hsi, hsj, _⟩ =>
    no_10_unmarked_of_unmarkedBits cfg (fun a b ha hb hab ha1 hb0 => hno a b (by simpa [hub] using ha)
      (by simpa [hub] using hb) hab (by simpa [hub] using ha1) (by simpa [hub] using hb0)) i j hi hj ‹i < j› hsi hsj
  exact (dtkMark_eq_of_terminal hreach hterm).symm

/-- `dtkMark_replaceUnmarked_of_no_10` specialized to sorted `0^a ++ 1^b`. -/
theorem dtkMark_replaceUnmarked_sorted (x : List Bool) (a b : Nat)
    (hab : a + b = unmarkedCount (dtkMark x)) :
    dtkMark (markedBits (replaceUnmarked (dtkMark x) (List.replicate a false ++ List.replicate b true))) =
      replaceUnmarked (dtkMark x) (List.replicate a false ++ List.replicate b true) := by
  apply dtkMark_replaceUnmarked_of_no_10 _ _ (by simp [hab])
  intro i j hi hj hij h1 h0
  rcases Nat.lt_or_ge i a with hia | hia
  · rw [List.getElem_append_left (by simp [hia])] at h1; simp at h1
  · rw [List.getElem_append_right (by simp; omega)] at h0; simp at h0

/-- Hamming weight of a Boolean list. -/
def hammingWeight (x : List Bool) : Nat := x.count true

/-- `hammingWeight` distributes over append. -/
@[simp] theorem hammingWeight_append (x y : List Bool) :
    hammingWeight (x ++ y) = hammingWeight x + hammingWeight y := by simp [hammingWeight, List.count_append]

/-- Structural Hamming distance between two Boolean lists. -/
def hammingDist : List Bool → List Bool → Nat
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys => (if x = y then 0 else 1) + hammingDist xs ys

/-- `hammingDist x x = 0`. -/
@[simp] theorem hammingDist_self (x : List Bool) : hammingDist x x = 0 := by
  induction x with | nil => rfl | cons b bs ih => simp [hammingDist, ih]

/-- Symmetry of `hammingDist`. -/
theorem hammingDist_symm (x y : List Bool) : hammingDist x y = hammingDist y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih => cases y with | nil => rfl | cons b ys => simp [hammingDist, eq_comm, ih ys]

/-- `hammingDist` splits across equal-length prefixes. -/
theorem hammingDist_append {x₁ x₂ y₁ y₂ : List Bool} (h : x₁.length = y₁.length) :
    hammingDist (x₁ ++ x₂) (y₁ ++ y₂) = hammingDist x₁ y₁ + hammingDist x₂ y₂ := by
  induction x₁ generalizing y₁ with
  | nil => have hy : y₁ = [] := List.length_eq_zero_iff.mp h.symm; subst hy; simp [hammingDist]
  | cons a xs ih => cases y₁ with
    | nil => simp at h
    | cons b ys => simp only [List.cons_append, hammingDist, ih (by simpa using h)]; omega

/-- `hammingDist` on replicated constants. -/
@[simp] theorem hammingDist_replicate_same (a : Nat) (b : Bool) :
    hammingDist (List.replicate a b) (List.replicate a b) = 0 := hammingDist_self _

/-- `hammingDist` between `0^a` and `1^a` equals `a`. -/
@[simp] theorem hammingDist_replicate_ne (a : Nat) {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) :
    hammingDist (List.replicate a b₁) (List.replicate a b₂) = a := by
  induction a with | zero => rfl | succ m ih => simp [List.replicate_succ, hammingDist, hne, ih]; omega

/-- `hammingDist` on empty left list. -/
@[simp] theorem hammingDist_nil_left (y : List Bool) : hammingDist [] y = y.length := rfl

/-- `hammingDist` on empty right list. -/
@[simp] theorem hammingDist_nil_right (x : List Bool) : hammingDist x [] = x.length := by cases x <;> rfl

/-- Base case for triangle inequality of `hammingDist`: `z.length ≤ y.length + hammingDist y z`. -/
theorem hammingDist_triangle_nil (y z : List Bool) : z.length ≤ y.length + hammingDist y z := by
  induction y generalizing z with
  | nil => simp [hammingDist]
  | cons _ ys ih => cases z with
    | nil => simp [hammingDist]
    | cons _ zs => have := ih zs; simp [hammingDist]; omega

/-- Triangle inequality for `hammingDist`. -/
theorem hammingDist_triangle (x y z : List Bool) : hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  induction x generalizing y z with
  | nil => simpa [hammingDist] using hammingDist_triangle_nil y z
  | cons a xs ih => cases y with
    | nil => cases z with
      | nil => simp [hammingDist]
      | cons c zs => have := ih [] zs; simp at this; simp [hammingDist]; split_ifs <;> omega
    | cons b ys => cases z with
      | nil => have := ih ys []; simp at this; simp [hammingDist]; split_ifs <;> omega
      | cons c zs => simp only [hammingDist]; have := ih ys zs; cases a <;> cases b <;> cases c <;> simp <;> omega

/-- Upper bound `hammingDist x y ≤ x.length` on equal-length lists. -/
theorem hammingDist_le_length {x y : List Bool} (h : x.length = y.length) : hammingDist x y ≤ x.length := by
  induction x generalizing y with
  | nil => have hy : y = [] := List.length_eq_zero_iff.mp h.symm; simp [hy, hammingDist]
  | cons a xs ih => cases y with | nil => simp at h | cons b ys =>
      have := ih (by simpa using h); simp [hammingDist]; split_ifs <;> omega

/-- Hamming distance vanishes iff two equal-length lists are equal. -/
theorem hammingDist_eq_zero_iff {x y : List Bool} (h : x.length = y.length) : hammingDist x y = 0 ↔ x = y := by
  induction x generalizing y with
  | nil => have hy : y = [] := List.length_eq_zero_iff.mp h.symm; simp [hy]
  | cons a xs ih => cases y with
    | nil => simp at h
    | cons b ys =>
        simp only [hammingDist, Nat.add_eq_zero_iff, List.cons.injEq, ← ih (by simpa using h)]
        by_cases hab : a = b <;> simp [hab]

/-- Hamming weight on `Fin n → Bool`. -/
def hammingWeightFin {n : Nat} (u : Fin n → Bool) : Nat := (List.finRange n).countP u

/-- Hamming distance on `Fin n → Bool`. -/
def hammingDistFin {n : Nat} (u v : Fin n → Bool) : Nat :=
  (List.finRange n).countP (fun i => decide (u i != v i))

/-- `hammingWeight (List.ofFn u) = hammingWeightFin u`. -/
theorem hammingWeight_ofFn {n : Nat} (u : Fin n → Bool) : hammingWeight (List.ofFn u) = hammingWeightFin u := by
  unfold hammingWeight hammingWeightFin; rw [List.count_eq_countP, List.ofFn_eq_map, List.countP_map]
  congr 1; funext x; simp

/-- Flipping unmarked entry `t` to `true` flips coordinate `(unmarkedPositions s)[t]` in
`markedBits (replaceUnmarked s u)`. -/
theorem markedBits_replaceUnmarked_set (s : List MarkedBit) (u : List Bool) (t off : Nat)
    (hu : u.length = unmarkedCount s) (ht : t < u.length) :
    markedBits (replaceUnmarked s (u.set t true)) = (markedBits (replaceUnmarked s u)).set
      (GetElem.getElem (unmarkedPositionsAux s off) t (by rw [unmarkedPositionsAux_length]; omega) - off) true := by
  induction s generalizing u t off with
  | nil => change u.length = 0 at hu; omega
  | cons m ms ih => cases hm : m.marked with
    | true =>
        have hu' : u.length = unmarkedCount ms := by simpa [hm] using hu
        have hlt : t < (unmarkedPositionsAux ms (off + 1)).length := by rw [unmarkedPositionsAux_length]; omega
        have hsub := ih u t (off + 1) hu' ht; have hbd := unmarkedPositionsAux_bounds ms (off + 1) t hlt
        have hunm : GetElem.getElem (unmarkedPositionsAux (m :: ms) off) t
            (by rw [unmarkedPositionsAux_length]; omega) =
            GetElem.getElem (unmarkedPositionsAux ms (off + 1)) t hlt := by simp [unmarkedPositionsAux, hm]
        have hpos : GetElem.getElem (unmarkedPositionsAux ms (off + 1)) t hlt - off =
            (GetElem.getElem (unmarkedPositionsAux ms (off + 1)) t hlt - (off + 1)) + 1 := by omega
        simp only [replaceUnmarked, hm, ↓reduceIte, markedBits, List.map_cons] at hsub ⊢
        rw [hsub, hunm, hpos, List.set_cons_succ]
    | false => cases u with
      | nil => simp [hm] at hu
      | cons b bs => cases t with
        | zero => simp [replaceUnmarked, hm, markedBits, unmarkedPositionsAux]
        | succ t' =>
            have hu' : bs.length = unmarkedCount ms := by simp [hm] at hu; omega
            simp only [List.length_cons] at ht hu
            have hlt : t' < (unmarkedPositionsAux ms (off + 1)).length := by rw [unmarkedPositionsAux_length]; omega
            have hsub := ih bs t' (off + 1) hu' (by omega)
            have hbd := unmarkedPositionsAux_bounds ms (off + 1) t' hlt
            have hunm : GetElem.getElem (unmarkedPositionsAux (m :: ms) off) (t' + 1)
                (by rw [unmarkedPositionsAux_length, unmarkedCount_cons_false _ hm]; omega) =
                GetElem.getElem (unmarkedPositionsAux ms (off + 1)) t' hlt := by simp [unmarkedPositionsAux, hm]
            have hpos : GetElem.getElem (unmarkedPositionsAux ms (off + 1)) t' hlt - off =
                (GetElem.getElem (unmarkedPositionsAux ms (off + 1)) t' hlt - (off + 1)) + 1 := by omega
            simp only [replaceUnmarked, hm, Bool.false_eq_true, ↓reduceIte,
              List.set_cons_succ, markedBits, List.map_cons] at hsub ⊢
            rw [hsub, hunm, hpos, List.set_cons_succ]

/-- Setting position `k - 1 - r` of `0^{k-r} ++ 1^r` to `true` yields `0^{k-(r+1)} ++ 1^{r+1}`. -/
theorem replicate_zero_one_set (k r : Nat) (hr : r < k) :
    (List.replicate (k - r) false ++ List.replicate r true).set (k - 1 - r) true =
      List.replicate (k - (r + 1)) false ++ List.replicate (r + 1) true := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2; by_cases heq : i = k - 1 - r
  · subst heq; rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]; simp
  · rw [List.getElem_set_ne (by omega)]
    rcases Nat.lt_or_ge i (k - (r + 1)) with hlt | hge
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]; simp

/-- Marked `1`s and unmarked bits satisfy `2 * #marked1 + #unmarked = len` on every DTK-reachable configuration. -/
def BalancedMarked (s : List MarkedBit) : Prop :=
  2 * (s.filter (fun m => m.marked && m.bit)).length + unmarkedCount s = s.length

/-- Helper: `markOneAt` on unmarked position `idx` preserves
`2 * #marked1 + #unmarked` up to `-1 + 2*(bit ? 1 : 0)`. -/
theorem filter_marked_true_markOneAt (s : List MarkedBit) (idx : Nat) (hi : idx < s.length)
    (hu : (s[idx]).marked = false) :
    ((markOneAt s idx).filter (fun m => m.marked && m.bit)).length =
      (s.filter (fun m => m.marked && m.bit)).length + (if (s[idx]).bit then 1 else 0) := by
  induction s generalizing idx with
  | nil => simp at hi
  | cons m ms ih => cases idx with
    | zero =>
        have hm : m.marked = false := by simpa using hu
        cases hb : m.bit <;> simp [markOneAt, hm, hb]
    | succ idx' =>
        have hi' : idx' < ms.length := by simpa using hi
        have hu' : (ms[idx']).marked = false := by simpa using hu
        have ih' := ih idx' hi' hu'; simp only [markOneAt, List.filter_cons, List.getElem_cons_succ] at ih' ⊢
        cases (m.marked && m.bit) <;> [simp [ih']; (simp [ih']; omega)]

/-- Every `DTKReach` transition from `initMarked x` maintains `BalancedMarked`. -/
theorem balancedMarked_dtkMark (x : List Bool) : BalancedMarked (dtkMark x) := by
  have hstep : ∀ s₁ s₂ : List MarkedBit, DTKStep s₁ s₂ → BalancedMarked s₁ → BalancedMarked s₂ := by
    rintro s₁ s₂ ⟨i, j, ⟨hij, hi, hj, hsi, hsj, _⟩, rfl⟩ hb
    have hj1 : j < (markOneAt s₁ i).length := by simpa using hj
    have hjm : (GetElem.getElem (markOneAt s₁ i) j hj1).marked = false := by
      rw [markOneAt_getElem s₁ i j hj1]; simp [Nat.ne_of_gt hij, hsj]
    have hjb : (GetElem.getElem (markOneAt s₁ i) j hj1).bit = false := by
      rw [markOneAt_getElem s₁ i j hj1]; simp [Nat.ne_of_gt hij, hsj]
    have hf1 := filter_marked_true_markOneAt s₁ i hi (by simp [hsi])
    have hf2 := filter_marked_true_markOneAt (markOneAt s₁ i) j hj1 hjm
    have hc2 : unmarkedCount (markOneAt (markOneAt s₁ i) j) + 2 = unmarkedCount s₁ := by
      have hu1 := unmarkedCount_markOneAt s₁ i hi (by simp [hsi])
      have hu2 := unmarkedCount_markOneAt (markOneAt s₁ i) j hj1 hjm; omega
    dsimp [BalancedMarked]
    rw [show markPairAt s₁ i j = markOneAt (markOneAt s₁ i) j by rfl]
    have hsib : (s₁[i]).bit = true := by simp [hsi]
    rw [hf2, hf1, hjb, hsib]; simp only [markOneAt_length, ↓reduceIte, Bool.false_eq_true]
    dsimp [BalancedMarked] at hb; omega
  have hreach : ∀ s₁ s₂ : List MarkedBit, DTKReach s₁ s₂ → BalancedMarked s₁ → BalancedMarked s₂ := by
    intro s₁ s₂ hr hb; induction hr with
    | refl => exact hb
    | @step a b _ hst _ ih => exact ih (hstep a b hst hb)
  refine hreach _ _ (dtkMark_reach_and_terminal x).1 ?_
  dsimp [BalancedMarked]
  have hf0 : ((initMarked x).filter (fun m => m.marked && m.bit)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro m hm; simp only [initMarked, List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm; simp
  have hu0 : unmarkedCount (initMarked x) = x.length := by
    simp [unmarkedCount, initMarked, List.filter_map, Function.comp_def]
  rw [hf0, hu0, initMarked_length]; omega

/-- Hamming weight of `replaceUnmarked s (replicate k b)` splits into marked `1`s plus `b ? k : 0`. -/
theorem hammingWeight_replaceUnmarked_const (s : List MarkedBit) (b : Bool) :
    hammingWeight (markedBits (replaceUnmarked s (List.replicate (unmarkedCount s) b))) =
      (s.filter (fun m => m.marked && m.bit)).length + (if b then unmarkedCount s else 0) := by
  induction s with
  | nil => cases b <;> rfl
  | cons m ms ih => cases hm : m.marked with
    | true =>
        simp only [unmarkedCount_cons_true _ hm, replaceUnmarked, hm, ↓reduceIte, markedBits,
          List.map_cons, hammingWeight, List.count_cons, List.filter_cons, Bool.true_and] at ih ⊢
        cases m.bit <;> simp at ih ⊢ <;> omega
    | false =>
        simp only [unmarkedCount_cons_false _ hm, List.replicate_succ, replaceUnmarked, hm,
          Bool.false_eq_true, ↓reduceIte, markedBits, List.map_cons, hammingWeight,
          List.count_cons, List.filter_cons, Bool.false_and] at ih ⊢
        cases b <;> simp at ih ⊢ <;> omega

/-- Complementary unmarked replacements (`0^k` vs `1^k`) on any `BalancedMarked` config sum to `s.length`. -/
theorem replaceUnmarked_comp_weights {s : List MarkedBit} (hb : BalancedMarked s) :
    hammingWeight (markedBits (replaceUnmarked s (List.replicate (unmarkedCount s) false))) +
      hammingWeight (markedBits (replaceUnmarked s (List.replicate (unmarkedCount s) true))) = s.length := by
  rw [hammingWeight_replaceUnmarked_const s false, hammingWeight_replaceUnmarked_const s true]
  dsimp [BalancedMarked] at hb; simp; omega

/-- Injectivity of `l.set _ true` on `false` entries. -/
theorem list_set_true_inj {l : List Bool} {a b : Nat} (ha : a < l.length) (_hb : b < l.length)
    (haf : l[a] = false) (_hbf : l[b] = false) (hse : l.set a true = l.set b true) : a = b := by
  by_contra hne
  have hget : GetElem.getElem (l.set a true) a (by simp [ha]) =
      GetElem.getElem (l.set b true) a (by simp [ha]) := by simp [hse]
  rw [List.getElem_set_self, List.getElem_set_ne (by omega)] at hget
  rw [haf] at hget; cases hget

/-- If `l.set j true = l'`, `l'[j] = true` implies `l[j] = false` whenever `l' ≠ l`. -/
theorem list_false_of_set_true_ne {l : List Bool} {j : Nat} (hj : j < l.length)
    (hne : l.set j true ≠ l) : l[j] = false := by
  by_contra hnt; apply hne; apply List.ext_getElem (by simp); intro p hp _
  by_cases hpj : p = j
  · subst hpj; simp [Bool.eq_true_of_not_eq_false hnt]
  · rw [List.getElem_set_ne (by omega)]

/-- Monotone symmetric chain in `{0,1}ⁿ` (right-to-left coordinate flip indices `j_{r+1} < j_r`). -/
structure SymChain (n : Nat) where
  -- Ordered list of binary strings along the chain from minimum weight to maximum weight.
  elems : List (List Bool)
  -- Every symmetric chain is non-empty.
  nonempty : elems ≠ []
  -- Every element has length `n`.
  allLen : ∀ x ∈ elems, x.length = n
  -- Symmetric endpoint weights (`|c_0| + |c_{l-1}| = n`).
  symWeights : hammingWeight (elems.head nonempty) + hammingWeight (elems.getLast nonempty) = n
  -- Adjacent elements differ by flipping a single `false` coordinate to `true`.
  stepProp : ∀ r (hr : r + 1 < elems.length), ∃ idx : Nat, ∃ hidx : idx < n,
    GetElem.getElem (elems[r]'(by omega)) idx
      ((allLen (elems[r]'(by omega)) (List.getElem_mem (by omega))).symm ▸ hidx) = false ∧
    elems[r + 1] = (elems[r]'(by omega)).set idx true
  -- Monotonicity of flipped coordinates (`j_{r+1} < j_r`).
  monotoneSteps : ∀ r (hr : r + 2 < elems.length) j₁ j₂, j₁ < n → j₂ < n →
    elems[r + 1] = (elems[r]'(by omega)).set j₁ true →
    elems[r + 2] = (elems[r + 1]'(by omega)).set j₂ true → j₂ < j₁

/-- Weight progression along a `SymChain`: `hammingWeight elems[r] = hammingWeight elems.head + r`. -/
theorem symChain_weight_at {n : Nat} (C : SymChain n) :
    ∀ r (hr : r < C.elems.length), hammingWeight (C.elems[r]) = hammingWeight (C.elems.head C.nonempty) + r := by
  intro r; induction r with
  | zero => intro hr; simp [List.head_eq_getElem]
  | succ r ih =>
      intro hr; obtain ⟨idx, hidx, hfalse, hset⟩ := C.stepProp r hr
      have hw : ∀ (l : List Bool) (k : Nat) (hk : k < l.length),
          l[k] = false → hammingWeight (l.set k true) = hammingWeight l + 1 := fun l k hk hf => by
        induction l generalizing k with
        | nil => simp at hk
        | cons b bs ihl => cases k with
          | zero =>
              have hb : b = false := by simpa using hf
              subst hb; simp [hammingWeight]
          | succ k' =>
              have := ihl k' (by simpa using hk) (by simpa using hf)
              cases b <;> simp [hammingWeight] at this ⊢ <;> omega
      rw [hset, hw _ idx ((C.allLen (C.elems[r]'(by omega)) (List.getElem_mem (by omega))).symm ▸ hidx) hfalse,
        ih (by omega)]; omega

/-- Every `SymChain` has duplicate-free element list (by strictly increasing Hamming weight). -/
theorem symChain_nodup {n : Nat} (C : SymChain n) : C.elems.Nodup := by
  refine List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq => ?_
  have hw := congrArg hammingWeight heq; rw [symChain_weight_at C i hi, symChain_weight_at C j hj] at hw
  simp [show i = j by omega]

/-- Symmetric chain partition of `{0,1}ⁿ`. -/
structure SymChainPartition (n : Nat) where
  -- Disjoint list of monotone symmetric chains covering `{0,1}ⁿ`.
  chains : List (SymChain n)
  -- The concatenation of all chains is a permutation of `wordsOfLen n`.
  perm : (chains.flatMap SymChain.elems).Perm (wordsOfLen n)

/-- Canonical `SymChain` generated from a DTK chain head (`countUnmarked (dtkMark h) true = 0`). -/
def dtkChainOfHead (n : Nat) (h : List Bool) (hh : h.length = n)
    (_h0 : countUnmarked (dtkMark h) true = 0) : SymChain n :=
  let t := dtkMark h; let k := unmarkedCount t
  let elems := (List.range (k + 1)).map fun r =>
    markedBits (replaceUnmarked t (List.replicate (k - r) false ++ List.replicate r true))
  have ht_len : t.length = n := by simp [t, hh]
  have hne : elems ≠ [] := by intro he; have := congrArg List.length he; simp [elems] at this
  have hall : ∀ x ∈ elems, x.length = n := fun x hx => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; simp [markedBits, ht_len]
  have hsym : hammingWeight (elems.head hne) + hammingWeight (elems.getLast hne) = n := by
    have h1 : elems.head hne = markedBits (replaceUnmarked t (List.replicate k false)) := by
      simp [elems, List.head_eq_getElem]
    have h2 : elems.getLast hne = markedBits (replaceUnmarked t (List.replicate k true)) := by
      simp [elems, List.getLast_eq_getElem]
    rw [h1, h2, replaceUnmarked_comp_weights (balancedMarked_dtkMark h), dtkMark_length, hh]
  have hstep_gen : ∀ r (hr : r + 1 < elems.length),
      let hp : k - 1 - r < (unmarkedPositions t).length := by rw [unmarkedPositions_length]; simp [elems] at hr; omega
      let idx := GetElem.getElem (unmarkedPositions t) (k - 1 - r) hp
      ∃ hidx : idx < n,
        GetElem.getElem (elems[r]'(by omega)) idx
          ((hall (elems[r]'(by omega)) (List.getElem_mem (by omega))).symm ▸ hidx) = false ∧
        elems[r + 1] = (elems[r]'(by omega)).set idx true := by
    intro r hr
    have hrk : r < k := by simp [elems] at hr; omega
    have hp : k - 1 - r < (unmarkedPositions t).length := by rw [unmarkedPositions_length]; omega
    let idx := GetElem.getElem (unmarkedPositions t) (k - 1 - r) hp
    have hbd := unmarkedPositionsAux_bounds t 0 (k - 1 - r) hp
    have hbd_n : idx < n := by have h2 := hbd.2; rw [Nat.zero_add, ht_len] at h2; exact h2
    let u := List.replicate (k - r) false ++ List.replicate r true
    have hu_len : u.length = unmarkedCount t := by simp [u, k]; omega
    have hset_u := markedBits_replaceUnmarked_set t u (k - 1 - r) 0 hu_len (by rw [hu_len]; omega)
    rw [Nat.sub_zero, replicate_zero_one_set k r hrk] at hset_u
    let cfg := replaceUnmarked t u
    have hpc : k - 1 - r < (unmarkedPositions cfg).length := by simpa [cfg, unmarkedPositions] using hp
    obtain ⟨hp_c, _, hbt_c⟩ := unmarkedPositionsAux_getElem cfg 0 (k - 1 - r) hpc
    have hub_c : GetElem.getElem (unmarkedBits cfg) (k - 1 - r) (by simp [cfg, k]; omega) = false := by
      have hg := congrArg (fun ll : List Bool => ll[k - 1 - r]?) (unmarkedBits_replaceUnmarked t u hu_len)
      rw [List.getElem?_eq_getElem (by simp [k]; omega), List.getElem?_eq_getElem (by simp [u]; omega)] at hg
      rw [Option.some.inj hg, List.getElem_append_left (by simp; omega)]; simp
    have he : idx = GetElem.getElem (unmarkedPositionsAux cfg 0) (k - 1 - r) hpc - 0 := by
      simp [idx, unmarkedPositions, cfg]
    have hgf : GetElem.getElem (markedBits cfg) idx (by simp [markedBits, cfg, ht_len]; exact hbd_n) = false := by
      simp only [he, markedBits, List.getElem_map]; exact hbt_c.trans hub_c
    exact ⟨hbd_n, by simpa [elems, u, cfg] using hgf,
      by simpa [elems, u, cfg, idx, unmarkedPositions] using hset_u⟩
  { elems := elems, nonempty := hne, allLen := hall, symWeights := hsym,
    stepProp := fun r hr => ⟨_, hstep_gen r hr⟩,
    monotoneSteps := fun r hr j₁ j₂ hj₁ hj₂ hs1 hs2 => by
      have hstep1 := hstep_gen r (by omega); have hstep2 := hstep_gen (r + 1) hr
      have hlen_r : (elems[r]'(by omega)).length = n := hall _ (List.getElem_mem (by omega))
      have hlen_r1 : (elems[r + 1]'(by omega)).length = n := hall _ (List.getElem_mem (by omega))
      have hne_fn : ∀ (r0 : Nat) (hr0 : r0 + 1 < elems.length) (idx : Nat) (hi : idx < n)
          (hf : GetElem.getElem (elems[r0]'(by omega)) idx
            ((hall (elems[r0]'(by omega)) (List.getElem_mem (by omega))).symm ▸ hi) = false)
          (hs : elems[r0 + 1] = (elems[r0]'(by omega)).set idx true), elems[r0 + 1] ≠ elems[r0]'(by omega) :=
        fun r0 hr0 idx hi hf hs heq => by
          have hl0 : (elems[r0]'(by omega)).length = n := hall _ (List.getElem_mem (by omega))
          have hg := congrArg (fun ll : List Bool => ll[idx]?) (heq ▸ hs)
          rw [List.getElem?_eq_getElem (by rw [hl0]; exact hi),
            List.getElem?_eq_getElem (by simp [hl0, hi]), List.getElem_set_self, hf] at hg
          cases hg
      have hp1 : k - 1 - r < (unmarkedPositions t).length := by rw [unmarkedPositions_length]; simp [elems] at hr; omega
      have hp2 : k - 1 - (r + 1) < (unmarkedPositions t).length := by
        rw [unmarkedPositions_length]; simp [elems] at hr; omega
      have hne1 := hne_fn r (by omega) _ hstep1.1 hstep1.2.1 hstep1.2.2
      have hne2 := hne_fn (r + 1) hr _ hstep2.1 hstep2.2.1 hstep2.2.2
      have he1 := list_set_true_inj (by rw [hlen_r]; exact hj₁) (by rw [hlen_r]; exact hstep1.1)
        (list_false_of_set_true_ne (by rw [hlen_r]; exact hj₁) (hs1 ▸ hne1)) hstep1.2.1 (hs1.symm.trans hstep1.2.2)
      have he2 := list_set_true_inj (by rw [hlen_r1]; exact hj₂) (by rw [hlen_r1]; exact hstep2.1)
        (list_false_of_set_true_ne (by rw [hlen_r1]; exact hj₂) (hs2 ▸ hne2)) hstep2.2.1 (hs2.symm.trans hstep2.2.2)
      rw [he1, he2]
      exact unmarkedPositionsAux_strictMono t 0 (k - 1 - (r + 1)) (k - 1 - r) hp2 hp1 (by simp [elems] at hr; omega) }

/-- Element list of `dtkChainOfHead n h hh h0` unfolds definitionally. -/
@[simp] theorem dtkChainOfHead_elems (n : Nat) (h : List Bool) (hh : h.length = n)
    (h0 : countUnmarked (dtkMark h) true = 0) :
    (dtkChainOfHead n h hh h0).elems = (List.range (unmarkedCount (dtkMark h) + 1)).map fun r =>
      markedBits (replaceUnmarked (dtkMark h)
        (List.replicate (unmarkedCount (dtkMark h) - r) false ++ List.replicate r true)) := rfl

/-- Helper: `wordsOfLen n` has no duplicate strings. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ m ih =>
      simp only [wordsOfLen, List.nodup_append]; refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), fun x hx1 y hx2 heq => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx2; cases heq

/-- Canonical DTK symmetric chain partition of `{0,1}ⁿ`. -/
def dtkPartition (n : Nat) : SymChainPartition n :=
  let heads := (wordsOfLen n).filter fun h => decide (countUnmarked (dtkMark h) true = 0)
  let mkChain : { h : List Bool // h ∈ heads } → SymChain n := fun ⟨h, hh⟩ =>
    have hm := List.mem_filter.mp hh
    dtkChainOfHead n h ((mem_wordsOfLen_iff n h).mp hm.1) (decide_eq_true_eq.mp hm.2)
  have hhead_zero : ∀ h, countUnmarked (dtkMark h) true = 0 →
      unmarkedBits (dtkMark h) = List.replicate (unmarkedCount (dtkMark h)) false := fun h hz => by
    apply List.ext_getElem (by simp)
    intro idx hi1 _; by_contra hnt
    have htr : GetElem.getElem (unmarkedBits (dtkMark h)) idx hi1 = true :=
      Bool.eq_true_of_not_eq_false (by simpa using hnt)
    have hc : 0 < countUnmarked (dtkMark h) true := List.count_pos_iff.mpr (htr ▸ List.getElem_mem hi1); omega
  have hheads_nd : heads.Nodup := (wordsOfLen_nodup n).filter _
  have hnd_flat : (heads.attach.flatMap (fun p => (mkChain p).elems)).Nodup := by
    rw [List.nodup_flatMap]; refine ⟨fun ⟨h, hh⟩ _ => symChain_nodup _, ?_⟩
    refine (List.Pairwise.imp_of_mem ?_ hheads_nd.attach)
    intro ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ _ _ hne x hx1 hx2
    simp only [mkChain, dtkChainOfHead_elems, List.mem_map, List.mem_range] at hx1 hx2
    obtain ⟨r₁, hr₁, rfl⟩ := hx1; obtain ⟨r₂, hr₂, hx_eq⟩ := hx2
    have hsame : replaceUnmarked (dtkMark h₁)
        (List.replicate (unmarkedCount (dtkMark h₁) - r₁) false ++ List.replicate r₁ true) =
        replaceUnmarked (dtkMark h₂)
        (List.replicate (unmarkedCount (dtkMark h₂) - r₂) false ++ List.replicate r₂ true) := by
      rw [← dtkMark_replaceUnmarked_sorted h₁ (unmarkedCount (dtkMark h₁) - r₁) r₁ (by omega),
        ← hx_eq, dtkMark_replaceUnmarked_sorted h₂ (unmarkedCount (dtkMark h₂) - r₂) r₂ (by omega)]
    have h01 := decide_eq_true_eq.mp (List.mem_filter.mp hh₁).2
    have h02 := decide_eq_true_eq.mp (List.mem_filter.mp hh₂).2
    have hz := congrArg (fun s => markedBits (replaceUnmarked s (List.replicate (unmarkedCount s) false))) hsame
    simp only [unmarkedCount_replaceUnmarked] at hz
    rw [replaceUnmarked_replaceUnmarked _ _ _ (by simp; omega) (by simp),
      replaceUnmarked_replaceUnmarked _ _ _ (by simp; omega) (by simp),
      ← hhead_zero h₁ h01, ← hhead_zero h₂ h02, replaceUnmarked_unmarkedBits,
      replaceUnmarked_unmarkedBits, markedBits_dtkMark, markedBits_dtkMark] at hz
    exact hne (Subtype.ext hz)
  have hmem_flat : ∀ x, x ∈ heads.attach.flatMap (fun p => (mkChain p).elems) ↔ x ∈ wordsOfLen n := fun x => by
    constructor
    · intro hx; obtain ⟨⟨h, hh⟩, _, hxm⟩ := List.mem_flatMap.mp hx
      rcases List.mem_filter.mp hh with ⟨hm, hdec⟩
      rw [mem_wordsOfLen_iff]
      exact (dtkChainOfHead n h ((mem_wordsOfLen_iff n h).mp hm) (decide_eq_true_eq.mp hdec)).allLen x hxm
    · intro hx; have hx_len := (mem_wordsOfLen_iff n x).mp hx
      let t := dtkMark x; let k := unmarkedCount t
      obtain ⟨a₀, b₀, hsort⟩ := dtkTerminal_unmarkedBits_sorted (dtkMark_reach_and_terminal x).2
      have hk_ab : k = a₀ + b₀ := by
        have hu : (unmarkedBits t).length = k := unmarkedBits_length t
        rw [hsort, List.length_append, List.length_replicate, List.length_replicate] at hu; omega
      let h := markedBits (replaceUnmarked t (List.replicate k false))
      have hmh : dtkMark h = replaceUnmarked t (List.replicate k false) := by
        simpa [h, t] using dtkMark_replaceUnmarked_sorted x k 0 (by dsimp [k, t])
      have hhm : h ∈ heads := List.mem_filter.mpr ⟨(mem_wordsOfLen_iff n h).mpr (by simp [h, markedBits, t, hx_len]),
        decide_eq_true (by
          rw [hmh, countUnmarked, unmarkedBits_replaceUnmarked t _ (by simp [k])]; simp [List.count_replicate])⟩
      have huch : unmarkedCount (dtkMark h) = k := by rw [hmh, unmarkedCount_replaceUnmarked]
      refine List.mem_flatMap.mpr ⟨⟨h, hhm⟩, List.mem_attach _ _, ?_⟩
      simp only [mkChain, dtkChainOfHead_elems, List.mem_map, List.mem_range]
      refine ⟨b₀, by omega, ?_⟩
      rw [hmh, unmarkedCount_replaceUnmarked, replaceUnmarked_replaceUnmarked t _ _ (by simp [k]) (by simp; omega),
        show k - b₀ = a₀ by omega, ← hsort, replaceUnmarked_unmarkedBits, markedBits_dtkMark]
  { chains := heads.attach.map mkChain,
    perm := by rw [List.flatMap_map]; exact (List.perm_ext_iff_of_nodup hnd_flat (wordsOfLen_nodup n)).mpr hmem_flat }

/-! ## Section 4: `Claim 4.1` and `Corollary 4.2` Exact Chain & Marking Counts -/

/-- Exact census of `k`-weight binary words of length `n`: `|{x ∈ {0,1}ⁿ | |x| = k}| = choose n k`. -/
theorem wordsOfLen_filter_weight_length (n k : Nat) :
    ((wordsOfLen n).filter (fun x => decide (hammingWeight x = k))).length = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [wordsOfLen, hammingWeight]
  | succ m ih =>
      rw [wordsOfLen, List.filter_append, List.length_append, List.filter_map, List.filter_map,
        List.length_map, List.length_map]
      have h0 : ((wordsOfLen m).filter ((fun x => decide (hammingWeight x = k)) ∘ (false :: ·))).length =
          ((wordsOfLen m).filter (fun x => decide (hammingWeight x = k))).length := by congr 1
      rw [h0, ih k]
      cases k with
      | zero =>
          have h1 : ((wordsOfLen m).filter ((fun x => decide (hammingWeight x = 0)) ∘ (true :: ·))).length = 0 :=
            List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun x _ => by simp [hammingWeight])
          rw [h1, Nat.choose_zero_right, Nat.choose_zero_right]
      | succ k' =>
          have h1 : ((wordsOfLen m).filter ((fun x => decide (hammingWeight x = k' + 1)) ∘ (true :: ·))).length =
              ((wordsOfLen m).filter (fun x => decide (hammingWeight x = k'))).length := by
            congr 1; exact List.filter_congr fun x _ => by
              change decide (hammingWeight (true :: x) = k' + 1) = decide (hammingWeight x = k')
              rw [decide_eq_decide]; simp [hammingWeight]
          rw [h1, ih k', Nat.add_comm, Nat.choose_succ_succ]

/-- A duplicate-free list with a unique element satisfying `p` has `(l.filter p).length = 1`. -/
theorem nodup_filter_singleton_length {α : Type} {l : List α} (hnd : l.Nodup)
    (p : α → Bool) {a : α} (ha : a ∈ l) (hpa : p a = true)
    (huniq : ∀ x ∈ l, p x = true → x = a) : (l.filter p).length = 1 := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hb_nmem, hbs_nd⟩
      rcases List.mem_cons.mp ha with rfl | ha_bs
      · have hnil : bs.filter p = [] := List.filter_eq_nil_iff.mpr fun x hxb hpx =>
          hb_nmem ((huniq x (List.mem_cons_of_mem _ hxb) hpx) ▸ hxb)
        simp [hpa, hnil]
      · have hpb : p b = false := Bool.eq_false_iff.mpr fun hpt =>
          hb_nmem ((huniq b List.mem_cons_self hpt) ▸ ha_bs)
        simp [hpb, ih hbs_nd ha_bs fun x hx hpx => huniq x (List.mem_cons_of_mem b hx) hpx]

/-- Sum-decomposition of `(l.flatMap f).filter p` length via `natSum`. -/
theorem flatMap_filter_length {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length =
      ThresholdAndNaturalProofsFrontier.natSum l (fun a => ((f a).filter p).length) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.filter_append, List.length_append,
      ThresholdAndNaturalProofsFrontier.natSum_cons, ih]

/-- Parity and length formula for any `SymChain n`: `n + 1 - C.elems.length = 2 * minWeight`. -/
theorem symChain_len_formula {n : Nat} (C : SymChain n) :
    C.elems.length + 2 * hammingWeight (C.elems.head C.nonempty) = n + 1 := by
  have hlast_pos : 0 < C.elems.length := List.length_pos_iff.mpr C.nonempty; have hlast_eq := C.symWeights
  rw [List.getLast_eq_getElem, symChain_weight_at C (C.elems.length - 1) (by omega)] at hlast_eq; omega

/-- Each `SymChain n` contains at most one element of weight `k`,
and exactly one when `minWeight ≤ k ≤ n - minWeight`. -/
theorem symChain_filter_weight_length {n k : Nat} (C : SymChain n) (hk : 2 * k ≤ n) :
    (C.elems.filter (fun x => decide (hammingWeight x = k))).length =
      if n + 1 - 2 * k ≤ C.elems.length then 1 else 0 := by
  have hf := symChain_len_formula C; by_cases hcond : n + 1 - 2 * k ≤ C.elems.length
  · let r := k - hammingWeight (C.elems.head C.nonempty)
    have hr : r < C.elems.length := by omega
    have hlen1 := nodup_filter_singleton_length (symChain_nodup C)
      (fun x => decide (hammingWeight x = k)) (List.getElem_mem hr)
      (decide_eq_true (by rw [symChain_weight_at C r hr]; omega)) fun x hx hxd => by
        obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem hx
        have := symChain_weight_at C r' hr'; have hkeq := decide_eq_true_eq.mp hxd
        have hreq : r' = r := by omega
        subst hreq; rfl
    simp [hcond, hlen1]
  · have hnil : C.elems.filter (fun x => decide (hammingWeight x = k)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem hx
      have := symChain_weight_at C r' hr'; simp; omega
    simp [hcond, hnil]

/-- **Claim 4.1 (Exact Symmetric-Chain Census):**
In any `SymChainPartition n`, the number of chains of length `t` (`1 ≤ t ≤ n + 1`) is `0` if
`n + 1 - t` is odd, and `choose n k - (if k = 0 then 0 else choose n (k - 1))` for `k = (n + 1 - t) / 2` if even. -/
theorem claim4_1_chain_count {n t : Nat} (ht1 : 1 ≤ t) (ht2 : t ≤ n + 1) (P : SymChainPartition n) :
    (P.chains.filter (fun C => decide (C.elems.length = t))).length =
      if (n + 1 - t) % 2 ≠ 0 then 0
      else let k := (n + 1 - t) / 2; Nat.choose n k - (if k = 0 then 0 else Nat.choose n (k - 1)) := by
  have hf_len : ∀ {α : Type} (p : α → Bool) (x : α) (xs : List α),
      ((x :: xs).filter p).length = (if p x = true then 1 else 0) + (xs.filter p).length := fun p x xs => by
    cases hx : p x <;> simp [hx, Nat.add_comm]
  have hge_count : ∀ k : Nat, 2 * k ≤ n →
      (P.chains.filter (fun C => decide (n + 1 - 2 * k ≤ C.elems.length))).length = Nat.choose n k := by
    intro k hk; have hp := (P.perm.filter (fun x => decide (hammingWeight x = k))).length_eq
    rw [flatMap_filter_length, wordsOfLen_filter_weight_length] at hp; rw [← hp]
    induction P.chains with
    | nil => rfl
    | cons C Cs ih =>
        rw [ThresholdAndNaturalProofsFrontier.natSum_cons, symChain_filter_weight_length C hk, ← ih, hf_len]
        simp only [decide_eq_true_eq]
  by_cases hodd : (n + 1 - t) % 2 ≠ 0
  · split_ifs
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro C _; have := symChain_len_formula C; simp; omega
  · split_ifs
    have heven : (n + 1 - t) % 2 = 0 := Decidable.of_not_not hodd
    let k := (n + 1 - t) / 2; have h2k : 2 * k = n + 1 - t := by omega
    have hfull := hge_count k (by omega)
    dsimp only; by_cases hk0 : k = 0
    · have hkz : (if k = 0 then 0 else Nat.choose n (k - 1)) = 0 := by split_ifs; rfl
      change _ = Nat.choose n k - (if k = 0 then 0 else Nat.choose n (k - 1))
      rw [hkz, hk0, Nat.choose_zero_right, Nat.sub_zero]
      have hf : P.chains.filter (fun C => decide (C.elems.length = t)) =
          P.chains.filter (fun C => decide (n + 1 - 2 * 0 ≤ C.elems.length)) :=
        List.filter_congr fun C _ => by have := symChain_len_formula C; rw [decide_eq_decide]; omega
      rw [hf]; simpa [hk0] using hfull
    · have hk_ne : (if k = 0 then 0 else Nat.choose n (k - 1)) = Nat.choose n (k - 1) := by split_ifs; rfl
      have hprev := hge_count (k - 1) (by omega)
      have hpart : (P.chains.filter (fun C => decide (n + 1 - 2 * k ≤ C.elems.length))).length =
          (P.chains.filter (fun C => decide (C.elems.length = t))).length +
            (P.chains.filter (fun C => decide (n + 1 - 2 * (k - 1) ≤ C.elems.length))).length := by
        clear hfull hprev; induction P.chains with
        | nil => rfl
        | cons C Cs ih =>
            have := symChain_len_formula C
            rw [hf_len, hf_len, hf_len]; simp only [decide_eq_true_eq]; split_ifs <;> omega
      rw [hfull, hprev] at hpart
      change _ = Nat.choose n k - (if k = 0 then 0 else Nat.choose n (k - 1)); rw [hk_ne]; omega

/-- Unmarked zero and one counts for element `r ≤ unmarkedCount (dtkMark h)` of `dtkChainOfHead`. -/
theorem dtkChainOfHead_unmarked_counts (h : List Bool) (r : Nat) (hr : r ≤ unmarkedCount (dtkMark h)) :
    let k := unmarkedCount (dtkMark h)
    let x := markedBits (replaceUnmarked (dtkMark h) (List.replicate (k - r) false ++ List.replicate r true))
    countUnmarked (dtkMark x) false = k - r ∧ countUnmarked (dtkMark x) true = r := by
  intro k x
  have hmk := dtkMark_replaceUnmarked_sorted h (k - r) r (by omega)
  have hub := unmarkedBits_replaceUnmarked (dtkMark h)
    (List.replicate (k - r) false ++ List.replicate r true) (by simp [k]; omega)
  rw [hmk, countUnmarked, countUnmarked, hub]; simp [List.count_append, List.count_replicate]

/-- **Corollary 4.2(1) (Exact DTK Unmarked `(a, b)` Census):**
Counts `{x ∈ {0,1}ⁿ | unmarkedZeros(dtkMark x) = a ∧ unmarkedOnes(dtkMark x) = b}` via `claim4_1_chain_count`. -/
theorem corollary4_2_part1 (n a b : Nat) (hab : a + b ≤ n) :
    ((wordsOfLen n).filter (fun x =>
      decide (countUnmarked (dtkMark x) false = a ∧ countUnmarked (dtkMark x) true = b))).length =
      if (n - (a + b)) % 2 ≠ 0 then 0
      else let k := (n - (a + b)) / 2; Nat.choose n k - (if k = 0 then 0 else Nat.choose n (k - 1)) := by
  let P := dtkPartition n
  have hc := claim4_1_chain_count (n := n) (t := a + b + 1) (by omega) (by omega) P
  rw [show n + 1 - (a + b + 1) = n - (a + b) by omega] at hc
  rw [← hc, ← (P.perm.filter _).length_eq, flatMap_filter_length]
  have hchains : ∀ C ∈ P.chains, ∃ h, ∃ hl : h.length = n, ∃ h0 : countUnmarked (dtkMark h) true = 0,
      C = dtkChainOfHead n h hl h0 := fun C hC => by
    dsimp only [P, dtkPartition] at hC; obtain ⟨⟨h, hh⟩, _, rfl⟩ := List.mem_map.mp hC
    rcases List.mem_filter.mp hh with ⟨hm, hdec⟩
    exact ⟨h, (mem_wordsOfLen_iff n h).mp hm, decide_eq_true_eq.mp hdec, rfl⟩
  suffices hsum : ∀ cs : List (SymChain n),
      (∀ C ∈ cs, ∃ h, ∃ hl : h.length = n, ∃ h0 : countUnmarked (dtkMark h) true = 0, C = dtkChainOfHead n h hl h0) →
      ThresholdAndNaturalProofsFrontier.natSum cs (fun C => (C.elems.filter (fun x =>
        decide (countUnmarked (dtkMark x) false = a ∧ countUnmarked (dtkMark x) true = b))).length) =
        (cs.filter (fun C => decide (C.elems.length = a + b + 1))).length from hsum P.chains hchains
  intro cs hcs; induction cs with
  | nil => rfl
  | cons C cs' ih =>
      rw [ThresholdAndNaturalProofsFrontier.natSum_cons, ih (fun C' hC' => hcs C' (List.mem_cons_of_mem C hC'))]
      obtain ⟨h, hl, h0, rfl⟩ := hcs C List.mem_cons_self
      let k := unmarkedCount (dtkMark h)
      have hlen_c : (dtkChainOfHead n h hl h0).elems.length = k + 1 := by simp [dtkChainOfHead_elems, k]
      by_cases hkab : k = a + b
      · have hfilt_len : ((dtkChainOfHead n h hl h0).elems.filter (fun x =>
            decide (countUnmarked (dtkMark x) false = a ∧ countUnmarked (dtkMark x) true = b))).length = 1 :=
          nodup_filter_singleton_length (symChain_nodup _)
            (fun x => decide (countUnmarked (dtkMark x) false = a ∧ countUnmarked (dtkMark x) true = b))
            (a := markedBits (replaceUnmarked (dtkMark h) (List.replicate a false ++ List.replicate b true)))
            (by simp only [dtkChainOfHead_elems, List.mem_map, List.mem_range]
                exact ⟨b, by omega, by simp [k, show k - b = a by omega]⟩)
            (decide_eq_true (by simpa [k, show k - b = a by omega] using dtkChainOfHead_unmarked_counts h b (by omega)))
            fun x hx hxd => by
              rw [dtkChainOfHead_elems, List.mem_map] at hx; obtain ⟨r, hr, rfl⟩ := hx
              have hr_lt : r < k + 1 := List.mem_range.mp hr
              have ⟨_, hc1⟩ := dtkChainOfHead_unmarked_counts h r (by omega)
              have hdec := decide_eq_true_eq.mp hxd; rw [hc1] at hdec; have hr_eq : r = b := hdec.2
              simp [k, hr_eq, show k - b = a by omega]
        have hdc : decide ((dtkChainOfHead n h hl h0).elems.length = a + b + 1) = true := decide_eq_true (by omega)
        simp only [List.filter_cons, hfilt_len, hdc, ↓reduceIte, List.length_cons]; omega
      · have hnil : (dtkChainOfHead n h hl h0).elems.filter (fun x =>
            decide (countUnmarked (dtkMark x) false = a ∧ countUnmarked (dtkMark x) true = b)) = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx
          rw [dtkChainOfHead_elems, List.mem_map] at hx; obtain ⟨r, hr, rfl⟩ := hx
          have hr_lt : r < k + 1 := List.mem_range.mp hr
          have ⟨hc0, hc1⟩ := dtkChainOfHead_unmarked_counts h r (by omega)
          simp only [hc0, hc1, decide_eq_true_eq]; omega
        have hdc : decide ((dtkChainOfHead n h hl h0).elems.length = a + b + 1) = false := decide_eq_false (by omega)
        simp only [List.filter_cons, hnil, hdc, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add]

/-- Telescoping binomial identity: summing `claim4_1` counts over `0 ≤ k ≤ K` yields `choose n K`. -/
theorem choose_telescope_sum (n K : Nat) (hK : 2 * K ≤ n) :
    ThresholdAndNaturalProofsFrontier.natSum (List.range (K + 1)) (fun k =>
      Nat.choose n k - (if k = 0 then 0 else Nat.choose n (k - 1))) = Nat.choose n K := by
  induction K with
  | zero => simp [ThresholdAndNaturalProofsFrontier.natSum]
  | succ K' ih =>
      rw [List.range_succ, ThresholdAndNaturalProofsFrontier.natSum_append, ih (by omega)]
      simp only [ThresholdAndNaturalProofsFrontier.natSum_cons,
        ThresholdAndNaturalProofsFrontier.natSum_nil, Nat.add_zero]
      have hmono : Nat.choose n K' ≤ Nat.choose n (K' + 1) := by
        have hstep := Nat.choose_succ_right_eq n K'
        exact Nat.le_of_mul_le_mul_right (hstep ▸ Nat.mul_le_mul_left _ (by omega)) (Nat.succ_pos K')
      simp; omega

/-- Helper partitioning `xs.filter p` over `f : α → Nat` in `List.range M`. -/
theorem sum_filter_partition_range {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) (M : Nat)
    (hbound : ∀ x ∈ xs, p x = true → f x < M) :
    ThresholdAndNaturalProofsFrontier.natSum (List.range M) (fun k =>
      (xs.filter (fun x => p x && decide (f x = k))).length) = (xs.filter p).length := by
  have hadd1 : ∀ (m k₀ : Nat) (g : Nat → Nat),
      ThresholdAndNaturalProofsFrontier.natSum (List.range m) (fun k => g k + (if k = k₀ then 1 else 0)) =
        ThresholdAndNaturalProofsFrontier.natSum (List.range m) g + (if k₀ < m then 1 else 0) := by
    intro m k₀ g; induction m with
    | zero => simp [ThresholdAndNaturalProofsFrontier.natSum]
    | succ m' ih =>
        rw [List.range_succ, ThresholdAndNaturalProofsFrontier.natSum_append,
          ThresholdAndNaturalProofsFrontier.natSum_append, ih]
        simp only [ThresholdAndNaturalProofsFrontier.natSum_cons,
          ThresholdAndNaturalProofsFrontier.natSum_nil, Nat.add_zero]
        split_ifs <;> omega
  induction xs with
  | nil => simp [ThresholdAndNaturalProofsFrontier.natSum_const]
  | cons x rest ih =>
      have ih' := ih fun y hy => hbound y (List.mem_cons_of_mem x hy)
      cases hpx : p x with
      | false =>
          have hc : ThresholdAndNaturalProofsFrontier.natSum (List.range M) (fun k =>
              ((x :: rest).filter (fun y => p y && decide (f y = k))).length) =
              ThresholdAndNaturalProofsFrontier.natSum (List.range M) (fun k =>
                (rest.filter (fun y => p y && decide (f y = k))).length) :=
            ThresholdAndNaturalProofsFrontier.natSum_congr fun k _ => by simp [hpx]
          rw [hc, ih']; simp [hpx]
      | true =>
          have hfx := hbound x List.mem_cons_self hpx
          have hc : ThresholdAndNaturalProofsFrontier.natSum (List.range M) (fun k =>
              ((x :: rest).filter (fun y => p y && decide (f y = k))).length) =
              ThresholdAndNaturalProofsFrontier.natSum (List.range M) (fun k =>
                (rest.filter (fun y => p y && decide (f y = k))).length + (if k = f x then 1 else 0)) := by
            refine ThresholdAndNaturalProofsFrontier.natSum_congr fun k _ => ?_
            simp only [List.filter_cons, hpx, Bool.true_and]; by_cases hk : k = f x
            · subst hk; simp
            · simp [hk, Ne.symm hk]
          rw [hc, hadd1 M (f x) _, ih']; simp [hpx, hfx]

/-- Parity invariant for `dtkMark x`: `x.length - unmarkedCount (dtkMark x)` is always even. -/
theorem dtkMark_marked_count_even (x : List Bool) : (x.length - unmarkedCount (dtkMark x)) % 2 = 0 := by
  have heven : ∀ s₁ s₂ : List MarkedBit, DTKReach s₁ s₂ →
      (s₁.length - unmarkedCount s₁) % 2 = (s₂.length - unmarkedCount s₂) % 2 := fun s₁ s₂ hr => by
    induction hr with
    | refl _ => rfl
    | @step a b _ hst _ ih =>
        have hc := dtkStep_unmarkedCount hst; have hl := (dtkStep_bits_and_length hst).2
        have := unmarkedCount_le_length a; have := unmarkedCount_le_length b; omega
  have hinit : unmarkedCount (initMarked x) = x.length := by
    simp [unmarkedCount, initMarked, List.filter_map, Function.comp_def]
  have hr := heven (initMarked x) (dtkMark x) (dtkMark_reach_and_terminal x).1
  rw [initMarked_length, dtkMark_length, hinit, Nat.sub_self] at hr; omega

/-- **Corollary 4.2(2) (Exact Number of `a`-Zero Configurations):**
`# { x ∈ {0,1}ⁿ | unmarkedZeros(dtkMark x) = a } = choose n ((n - a) / 2)` for every `a ≤ n`. -/
theorem corollary4_2_part2 (n a : Nat) (ha : a ≤ n) :
    ((wordsOfLen n).filter (fun x => decide (countUnmarked (dtkMark x) false = a))).length =
      Nat.choose n ((n - a) / 2) := by
  let K := (n - a) / 2; have hK : 2 * K ≤ n := by omega
  have hsum := sum_filter_partition_range (wordsOfLen n)
    (fun x => decide (countUnmarked (dtkMark x) false = a))
    (fun x => (n - (countUnmarked (dtkMark x) false + countUnmarked (dtkMark x) true)) / 2) (K + 1)
    (fun x hx hxa => by
      have hx_len := (mem_wordsOfLen_iff n x).mp hx; have hxb := bool_count_true_add_false (unmarkedBits (dtkMark x))
      have hxm := decide_eq_true_eq.mp hxa
      have hu_le : unmarkedCount (dtkMark x) ≤ n := by simpa [hx_len] using unmarkedCount_le_length (dtkMark x)
      omega)
  rw [← hsum]
  have hcongr : ThresholdAndNaturalProofsFrontier.natSum (List.range (K + 1)) (fun k =>
      ((wordsOfLen n).filter (fun x => decide (countUnmarked (dtkMark x) false = a) &&
        decide ((n - (countUnmarked (dtkMark x) false + countUnmarked (dtkMark x) true)) / 2 = k))).length) =
      ThresholdAndNaturalProofsFrontier.natSum (List.range (K + 1)) (fun k =>
        Nat.choose n k - (if k = 0 then 0 else Nat.choose n (k - 1))) := by
    refine ThresholdAndNaturalProofsFrontier.natSum_congr fun k hk => ?_
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    have hc := corollary4_2_part1 n a (n - a - 2 * k) (by omega)
    rw [show n - (a + (n - a - 2 * k)) = 2 * k by omega] at hc
    rw [← (by simpa using hc : ((wordsOfLen n).filter (fun x =>
      decide (countUnmarked (dtkMark x) false = a ∧ countUnmarked (dtkMark x) true = n - a - 2 * k))).length =
      Nat.choose n k - (if k = 0 then 0 else Nat.choose n (k - 1)))]
    congr 1; apply List.filter_congr; intro x hx
    have hx_len := (mem_wordsOfLen_iff n x).mp hx; have hev := dtkMark_marked_count_even x; rw [hx_len] at hev
    have hxb := bool_count_true_add_false (unmarkedBits (dtkMark x))
    have hu_eq : unmarkedCount (dtkMark x) = countUnmarked (dtkMark x) true + countUnmarked (dtkMark x) false :=
      (unmarkedBits_length (dtkMark x)).symm.trans hxb.symm
    rw [hu_eq] at hev
    have hle_n : countUnmarked (dtkMark x) false + countUnmarked (dtkMark x) true ≤ n := by
      have := unmarkedCount_le_length (dtkMark x); rw [dtkMark_length, hx_len] at this; omega
    rw [← Bool.decide_and, decide_eq_decide]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, by omega⟩
  rw [hcongr, choose_telescope_sum n K hK]

end PNP.BCS13SymmetricChainCore
