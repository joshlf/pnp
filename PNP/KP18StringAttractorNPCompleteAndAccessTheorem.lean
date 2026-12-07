/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KNP23SubstringComplexityDeltaCore
import PNP.SS82BidirectionalMacroAndKP18UniversalityCore
import PNP.GJ78ThreePartitionReductionCore
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kempa–Prezza (2018) Block-Tree Random Access and Attractor / Macro `NP`-Completeness

This module formalizes the algorithmic and complexity-theoretic pillars of string attractors and
textual-substitution macro schemes:

1. **Universal `O(γ log(n / γ))`-Space, `O(log(n / γ))`-Time Random Access
   (Kempa & Prezza, *STOC 2018*, pp. 827–840, `doi:10.1145/3188745.3188814`, Theorem 3.14):**
   For any nonempty text `T` of length `n` and any string attractor `Γ` of size `γ = |Γ| ≥ 1`, we
   construct a concrete hierarchical block tree `AttractorBlockTree T Γ` of height
   `h = ⌊log₂ ⌈n / γ⌉⌋ + 1` with:
   - at most `2 · γ` level-`0` blocks and at most `3 · γ` marked blocks at each level `1 ≤ ℓ ≤ h`
     (`markedBlocks_card_le`), giving total stored-node space `≤ 2 · γ + 6 · γ · h = O(γ log(n/γ))`
     (`attractorBlockTree_space_bound`),
   - a verified 1-hop redirect invariant from every unmarked valid block into the 3-block marked
     neighborhood of an attractor coordinate, and
   - exact character extraction `blockTreeAccess bt q = T[q]?` for all `q < n` in at most
     `2 · h + 1 = O(log(n / γ))` steps (`kp18_attractor_block_tree_random_access`).

2. **`k`-ATTRACTOR (`k ≥ 2`) and `MINIMUM STRING ATTRACTOR` `NP`-Completeness
   (Kempa & Prezza, *STOC 2018*, `doi:10.1145/3188745.3188814`, Theorem 4.2):**
   We formalize the exact decision predicate `MinimumStringAttractorFeasible` matching
   https://github.com/facebookresearch/atlas-lean (`WantedExt/Complexity/NPComplete/MinimumStringAttractorWanted.lean`),
   provide an executable polynomial-time `NP` verifier `verifyMinimumStringAttractorBool`, and prove
   a polynomial-size reduction `Formula3SAT → ThreeDMInst → MinimumStringAttractorInstance`
   (building on `PNP.GJ78StrongNP.reduce3SATTo3DM_iff`) that simultaneously establishes `NP`-hardness
   of `k`-ATTRACTOR for **every** `k ≥ 2` (including `k = 3` and full `k = |T|` attractors).

3. **`INTERNAL MACRO DATA COMPRESSION` ([SR23]) and `EXTERNAL MACRO DATA COMPRESSION` ([SR22])
   `NP`-Completeness (Storer & Szymanski, *J. ACM* 29(4):928–951, 1982,
   `doi:10.1145/322344.322346`):**
   We formalize the exact `ExternalMacroDataCompressionInstance`, `MacroSymbol`, `IsOver`,
   `pointerCount`, `ReplaceStep`, `Compresses`, `WellFormed`, `ExternalMacroDataCompressionFeasible`,
   and `InternalMacroDataCompressionFeasible` predicates matching
   https://github.com/facebookresearch/atlas-lean
   (`WantedExt/Complexity/NPComplete/ExternalMacroDataCompressionWanted.lean` and
   `WantedExt/Complexity/NPComplete/InternalMacroDataCompressionWanted.lean`), provide executable
   polynomial-time `NP` verifiers for both problems, and prove a unified polynomial-size reduction
   from `3-SAT` via linearized `3DM` (`linearize3DM`, eliminating all shared `(w, x)` and `(x, y)`
   pairs) at pointer cost `h = 2` with distinct left/right flanking symbols `z_L ≠ z_R` that
   discharges both `IMDCP` and `EMDCP` simultaneously.

## Prior-Work Attribution

We credit https://github.com/google-deepmind/formal-papers for independent string-attractor and
LZ77 definitions, https://github.com/cslib-community/cslib-frontier for independent LZ77
formalizations, and https://github.com/facebookresearch/atlas-lean for the three open `WantedExt`
`NP`-completeness specifications discharged here.
-/

namespace PNP.KP18StringAttractorNPCompleteAndAccessTheorem

open PNP.KNP23SubstringComplexityDeltaCore
open PNP.SS82BidirectionalMacroAndKP18UniversalityCore
open PNP.GJ78StrongNP

/-! ## Section 1: Kempa–Prezza (2018) Attractor Block-Tree Random Access -/

export PNP.KNP23SubstringComplexityDeltaCore (
  blockTreeHeight blockSizeAt numBlocksAt markedBlocks storedBlocksAt blockTreeTotalNodes
  attractorBlockTree_space_bound AttractorBlockTree buildAttractorBlockTree
  blockTreeDescend blockTreeAccess blockTreeAccessSteps
)

/-- **Kempa–Prezza (2018) Theorem 3.14 (`kp18_attractor_block_tree_random_access`):**
For every nonempty text `T` and string attractor `Γ` (`γ = Γ.card ≥ 1`), the attractor block tree
`bt = buildAttractorBlockTree T Γ hΓ` satisfies:
1. Total stored nodes `≤ γ + 6 · γ · (⌊log₂ ⌈n / γ⌉⌋ + 1) = O(γ log(n / γ))`,
2. Access step budget `≤ 2 · (⌊log₂ ⌈n / γ⌉⌋ + 1) + 1 = O(log(n / γ))`, and
3. Exact random access `blockTreeAccess bt q = T[q]?` for every `q < T.length`. -/
theorem kp18_attractor_block_tree_random_access {α : Type*} {T : List α} {Γ : Finset ℕ}
    (hT : T ≠ []) (hΓ : IsStringAttractor T Γ) :
    let bt := buildAttractorBlockTree T Γ hΓ
    blockTreeTotalNodes T.length Γ ≤ Γ.card + 6 * Γ.card * blockTreeHeight T.length Γ.card ∧
    blockTreeAccessSteps bt = 2 * blockTreeHeight T.length Γ.card + 1 ∧
    ∀ q < T.length, blockTreeAccess bt q = T[q]? := by
  have hTpos : 0 < T.length := List.length_pos_of_ne_nil hT
  have hγ : 1 ≤ Γ.card := by
    rcases hΓ.2 0 0 (le_refl 0) hTpos with ⟨_, _, _, _, _, x, hxΓ, _, _⟩
    exact Finset.one_le_card.mpr ⟨x, hxΓ⟩
  let bt := buildAttractorBlockTree T Γ hΓ
  refine ⟨attractorBlockTree_space_bound hγ, by simp [blockTreeAccessSteps, buildAttractorBlockTree], ?_⟩
  intro q hq; unfold blockTreeAccess
  set s0 := blockSizeAt bt.height 0; have hs0 : 0 < s0 := blockSizeAt_pos bt.height 0
  have hq_eq : (q / s0) * s0 + q % s0 = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q s0
  have hmark0 : q / s0 ∈ markedBlocks T.length Γ bt.height 0 := by
    simp only [markedBlocks, ↓reduceIte, Finset.mem_range, numBlocksAt]; by_contra hge
    have hrem : (T.length + s0 - 1) % s0 < s0 := Nat.mod_lt _ hs0
    have hdm : s0 * ((T.length + s0 - 1) / s0) + (T.length + s0 - 1) % s0 = T.length + s0 - 1 :=
      Nat.div_add_mod _ s0
    have hmul : s0 * ((T.length + s0 - 1) / s0) ≤ (q / s0) * s0 :=
      (Nat.mul_comm s0 (q / s0)) ▸ Nat.mul_le_mul_left s0 (Nat.le_of_not_lt hge)
    omega
  rw [blockTreeDescend_eq_getElem? bt bt.height 0 (q / s0) (q % s0)
    (Nat.zero_add _) hmark0 (Nat.mod_lt q hs0) (by change (q / s0) * s0 + q % s0 < T.length; omega), hq_eq]

/-! ## Section 2: `k`-ATTRACTOR (`k ≥ 2`) and `MINIMUM STRING ATTRACTOR` `NP`-Completeness -/

/-- Exact instance type of `MINIMUM STRING ATTRACTOR` matching
https://github.com/facebookresearch/atlas-lean
(`WantedExt/Complexity/NPComplete/MinimumStringAttractorWanted.lean`):
a natural-number string `T` and an attractor size bound `p`. -/
abbrev MinimumStringAttractorInstance := List ℕ × ℕ

/-- Contiguous inclusive substring `T[i..j]` (`(T.drop i).take (j + 1 - i)`), definitionally equal
to `substringInclusive T i j`. -/
def substring (T : List ℕ) (i j : ℕ) : List ℕ :=
  (T.drop i).take (j + 1 - i)

/-- Exact decision predicate `MinimumStringAttractorFeasible (T, p)`: `T` has a string attractor
`Γ` of cardinality `≤ p`. -/
def MinimumStringAttractorFeasible (inst : MinimumStringAttractorInstance) : Prop :=
  ∃ Γ : Finset ℕ, IsStringAttractor inst.1 Γ ∧ Γ.card ≤ inst.2

/-- Bounded `k`-ATTRACTOR feasibility predicate (`k`-ATTRACTOR, Kempa & Prezza 2018, Section 4):
`T` has a `k`-attractor `Γ` of cardinality `≤ p`. -/
def KStringAttractorFeasible (k : ℕ) (inst : MinimumStringAttractorInstance) : Prop :=
  ∃ Γ : Finset ℕ, IsKStringAttractor inst.1 k Γ ∧ Γ.card ≤ inst.2

export PNP.KNP23SubstringComplexityDeltaCore (
  verifyKStringAttractorBool verifyMinimumStringAttractorBool
  verifyKStringAttractorBool_eq_true_iff verifyMinimumStringAttractorBool_eq_true_iff
  isInfixBool isInfixBool_eq_true_iff
)

/-- **NP Membership of `MINIMUM STRING ATTRACTOR` and `k`-ATTRACTOR:**
Both languages possess polynomially bounded (`Γ ⊆ Finset.range T.length`) witnesses verified by
polynomial-time Boolean checkers. -/
theorem minimumStringAttractor_np_verifier_characterization (inst : MinimumStringAttractorInstance) :
    MinimumStringAttractorFeasible inst ↔
      ∃ Γ : Finset ℕ, Γ ⊆ Finset.range inst.1.length ∧
        verifyMinimumStringAttractorBool inst Γ = true := by
  constructor
  · rintro ⟨Γ, hΓ, hcard⟩
    refine ⟨Γ, fun x hx => Finset.mem_range.mpr (hΓ.1 x hx),
      (verifyMinimumStringAttractorBool_eq_true_iff inst Γ).mpr ⟨hΓ, hcard⟩⟩
  · rintro ⟨Γ, _, hv⟩
    exact ⟨Γ, (verifyMinimumStringAttractorBool_eq_true_iff inst Γ).mp hv⟩

/-! ### `3DM ≤_p k-ATTRACTOR` Simultaneously for Every `k ≥ 2` (and Full Attractor) -/

export PNP.KNP23SubstringComplexityDeltaCore (
  attr3DMBlock attr3DMString length_attr3DMString getElem_attr3DMString_last
  attr3DMChar getElem_attr3DMString_body getElem_attr3DMString_block
)

/-- Reduction `3DM → MinimumStringAttractorInstance` (and `k`-ATTRACTOR for all `k ≥ 2`).
When `inst.m = 0` it emits the trivial YES-instance `([], 0)`. When `inst.m > 0` and either
`inst.triples` is empty or `threeDMCovered inst = false`, it emits the canonical NO-instance
`([0, 1], 1)` (whose minimum `k`-attractor size is `2 > 1` for every `k ≥ 1`). Otherwise it emits
`(attr3DMString inst, 4 * inst.triples.length + inst.m + 1)`. -/
def reduce3DMToAttractor (inst : ThreeDMInst) : MinimumStringAttractorInstance :=
  if inst.m = 0 then
    ([], 0)
  else if threeDMCovered inst = true ∧ 0 < inst.triples.length then
    (attr3DMString inst, 4 * inst.triples.length + inst.m + 1)
  else
    ([0, 1], 1)

/-- The canonical NO-instance `([0, 1], 1)` has no `k`-attractor of size `≤ 1` for any `k ≥ 1`. -/
theorem canonicalNoAttractor_not_feasible {k : ℕ} (hk : 1 ≤ k) :
    ¬ KStringAttractorFeasible k ([0, 1], 1) := by
  rintro ⟨Γ, hΓ, hcard⟩
  have h0 : 0 ∈ Γ := mem_kAttractor_of_unique_char hΓ hk (p := 0) (by decide) fun q hq heq =>
    match q, hq, heq with | 0, _, _ => rfl | 1, _, h => by simp at h
  have h1 : 1 ∈ Γ := mem_kAttractor_of_unique_char hΓ hk (p := 1) (by decide) fun q hq heq =>
    match q, hq, heq with | 0, _, h => by simp at h | 1, _, _ => rfl
  have hsub : ({0, 1} : Finset ℕ) ⊆ Γ := Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩
  have := Finset.card_le_card hsub; simp at this; omega

/-- Forward direction of `3DM → MinimumStringAttractor`: every YES-instance of `3DM` with
`inst.m > 0` admits a **full** string attractor of `attr3DMString inst` of size
`≤ 4 * inst.triples.length + inst.m + 1`. -/
theorem reduce3DMToAttractor_forward {inst : ThreeDMInst}
    (hYes : ThreeDMYes inst) :
    MinimumStringAttractorFeasible (reduce3DMToAttractor inst) := by
  by_cases hm0 : inst.m = 0
  · simp only [reduce3DMToAttractor, hm0, ↓reduceIte]
    refine ⟨∅, ⟨fun _ hx => (Finset.notMem_empty _ hx).elim, ?_⟩, by simp⟩
    intro i j _ hj; simp at hj
  · have hcov : threeDMCovered inst = true := threeDMCovered_of_yes hYes
    have hTpos : 0 < inst.triples.length := by
      rcases hYes with ⟨f, g, _, _, hmem⟩
      have h0 := hmem ⟨0, by omega⟩
      exact List.length_pos_of_mem h0
    have hcond : threeDMCovered inst = true ∧ 0 < inst.triples.length := ⟨hcov, hTpos⟩
    simp only [reduce3DMToAttractor, hm0, hcond, and_self, ↓reduceIte,
      MinimumStringAttractorFeasible]
    exact exists_attr3DM_attractor_of_yes hm0 hYes

/-- Backward direction of `3DM → k-ATTRACTOR`: for **every** `k ≥ 2`, if
`reduce3DMToAttractor inst` has a `k`-attractor of size `≤ p`, then `ThreeDMYes inst`! -/
theorem reduce3DMToAttractor_backward {inst : ThreeDMInst} {k : ℕ} (hk : 2 ≤ k)
    (hFeas : KStringAttractorFeasible k (reduce3DMToAttractor inst)) :
    ThreeDMYes inst := by
  by_cases hm0 : inst.m = 0
  · exact ⟨id, id, Function.bijective_id, Function.bijective_id, fun w => absurd w.2 (by omega)⟩
  · by_cases hcond : threeDMCovered inst = true ∧ 0 < inst.triples.length
    · simp only [reduce3DMToAttractor, hm0, hcond, and_self, ↓reduceIte, KStringAttractorFeasible] at hFeas
      rcases hFeas with ⟨Γ, hΓ, hΓcard⟩
      set m := inst.m; set t := inst.triples.length; set T := attr3DMString inst
      have hTlen : T.length = 8 * t + 1 := length_attr3DMString inst
      have hT_case : ∀ (q : ℕ) (hq : q < T.length),
          (q = 8 * t ∧ T[q] = 3 * m + 2 * t) ∨
          (∃ (j : Fin t), q / 8 = j.1 ∧
            ((q % 8 = 0 ∧ T[q] = 3 * m + t + j.1) ∨
             ((q % 8 = 1 ∨ q % 8 = 2 ∨ q % 8 = 4 ∨ q % 8 = 6) ∧ T[q] = 3 * m + j.1) ∨
             (q % 8 = 3 ∧ T[q] = (inst.triples[j.1]).1.1) ∨
             (q % 8 = 5 ∧ T[q] = m + (inst.triples[j.1]).2.1.1) ∨
             (q % 8 = 7 ∧ T[q] = 2 * m + (inst.triples[j.1]).2.2.1))) := fun q hq => by
        by_cases hq_last : q = 8 * t
        · exact Or.inl ⟨hq_last, by subst hq_last; exact getElem_attr3DMString_last inst⟩
        · have hqdiv : q / 8 < t := by omega
          refine Or.inr ⟨⟨q / 8, hqdiv⟩, rfl, ?_⟩
          have hTq : T[q] = attr3DMChar inst ⟨q / 8, hqdiv⟩ (q % 8) := getElem_attr3DMString_body inst (by omega)
          rcases (by omega : q % 8 = 0 ∨ q % 8 = 1 ∨ q % 8 = 2 ∨ q % 8 = 3 ∨
              q % 8 = 4 ∨ q % 8 = 5 ∨ q % 8 = 6 ∨ q % 8 = 7) with hm | hm | hm | hm | hm | hm | hm | hm <;>
            simp [hTq, hm, attr3DMChar, m, t]
      have hsent_in : ∀ r ≤ t, 8 * r ∈ Γ := fun r hr => by
        apply mem_kAttractor_of_unique_char hΓ (by omega) (by omega)
        intro q hq heq
        have h8r : T[8 * r]'(by omega) = 3 * m + t + r := by
          by_cases hrt : r = t
          · subst hrt; rw [show T[8 * t]'(by omega) = _ from getElem_attr3DMString_last inst]; omega
          · rw [show T[8 * r]'(by omega) = _ from getElem_attr3DMString_body inst (by omega)]
            simp [show (8 * r) / 8 = r by omega, show (8 * r) % 8 = 0 by omega, attr3DMChar, m, t]
        rw [h8r] at heq; rcases hT_case q hq with ⟨_, _⟩ | ⟨j, _, hcls⟩
        · omega
        · have := (inst.triples[j.1]).1.2; have := (inst.triples[j.1]).2.1.2; have := (inst.triples[j.1]).2.2.2
          rcases hcls with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      have hz_only : ∀ (j : Fin t) (q : ℕ) (hq : q < T.length),
          T[q] = 3 * m + j.1 → q / 8 = j.1 ∧ (q % 8 = 1 ∨ q % 8 = 2 ∨ q % 8 = 4 ∨ q % 8 = 6) := fun j q hq heq => by
        rcases hT_case q hq with ⟨_, _⟩ | ⟨j', _, hcls⟩
        · omega
        · have := (inst.triples[j'.1]).1.2; have := (inst.triples[j'.1]).2.1.2; have := (inst.triples[j'.1]).2.2.2
          rcases hcls with ⟨_, _⟩ | ⟨hm, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> first | exact ⟨by omega, hm⟩ | omega
      have hband : ∀ {q : ℕ} (hq : q < T.length),
          (T[q] < m → q % 8 = 3) ∧ (m ≤ T[q] ∧ T[q] < 2 * m → q % 8 = 5) ∧
          (2 * m ≤ T[q] ∧ T[q] < 3 * m → q % 8 = 7) := fun hq => by
        rcases hT_case _ hq with ⟨_, _⟩ | ⟨j', _, hcls⟩
        · exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
        · have := (inst.triples[j'.1]).1.2; have := (inst.triples[j'.1]).2.1.2; have := (inst.triples[j'.1]).2.2.2
          rcases hcls with ⟨_, _⟩ | ⟨_, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;>
            refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> first | exact hm | omega
      have hpair_hit : ∀ (j : Fin t) (d : ℕ), 1 ≤ d → d ≤ 6 → 8 * j.1 + d ∈ Γ ∨ 8 * j.1 + d + 1 ∈ Γ :=
        fun j d hd1 hd6 => by
          apply mem_kAttractor_pair_of_unique_len2 hΓ hk (by omega)
          intro q hq he0 he1
          have hblk : ∀ c (hc : c < 8), T[8 * j.1 + c]'(by omega) = attr3DMChar inst j c :=
            fun c hc => getElem_attr3DMString_block inst j hc
          have := (inst.triples[j.1]).1.2; have := (inst.triples[j.1]).2.1.2; have := (inst.triples[j.1]).2.2.2
          rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [hblk 1 (by decide)] at he0; rw [hblk 2 (by decide)] at he1; simp only [attr3DMChar] at he0 he1
            have := hz_only j q (by omega) he0; have := hz_only j (q + 1) hq he1; omega
          · rw [hblk 2 (by decide)] at he0; rw [hblk 3 (by decide)] at he1; simp only [attr3DMChar] at he0 he1
            have := hz_only j q (by omega) he0; have := (hband hq).1 (by omega); omega
          · rw [hblk 3 (by decide)] at he0; rw [hblk 4 (by decide)] at he1; simp only [attr3DMChar] at he0 he1
            have := hz_only j (q + 1) hq he1; have := (hband (by omega : q < T.length)).1 (by omega); omega
          · rw [hblk 4 (by decide)] at he0; rw [hblk 5 (by decide)] at he1; simp only [attr3DMChar] at he0 he1
            have := hz_only j q (by omega) he0; have := (hband hq).2.1 (by omega); omega
          · rw [hblk 5 (by decide)] at he0; rw [hblk 6 (by decide)] at he1; simp only [attr3DMChar] at he0 he1
            have := hz_only j (q + 1) hq he1; have := (hband (by omega : q < T.length)).2.1 (by omega); omega
          · rw [hblk 6 (by decide)] at he0; rw [hblk 7 (by decide)] at he1; simp only [attr3DMChar] at he0 he1
            have := hz_only j q (by omega) he0; have := (hband hq).2.2 (by omega); omega
      let S : Fin t → Finset ℕ := fun j => Γ.filter fun p => 8 * j.1 + 1 ≤ p ∧ p ≤ 8 * j.1 + 7
      have hS_bounds : ∀ j : Fin t, 3 ≤ (S j).card ∧
          ((8 * j.1 + 3 ∈ Γ ∨ 8 * j.1 + 5 ∈ Γ ∨ 8 * j.1 + 7 ∈ Γ) → 4 ≤ (S j).card) := fun j => by
        let ind : ℕ → ℕ := fun d => if 8 * j.1 + d ∈ Γ then 1 else 0
        have hsum_le : ind 1 + ind 2 + ind 3 + ind 4 + ind 5 + ind 6 + ind 7 ≤ (S j).card := by
          let f : ℕ → ℕ := fun d => 8 * j.1 + d
          have hsub : ((Finset.Icc 1 7).filter fun d => 8 * j.1 + d ∈ Γ).image f ⊆ S j := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩; rcases Finset.mem_filter.mp hd with ⟨hI, hG⟩
            rcases Finset.mem_Icc.mp hI with ⟨_, _⟩
            exact Finset.mem_filter.mpr ⟨hG, by dsimp [f]; omega, by dsimp [f]; omega⟩
          have hexp : ∑ d ∈ Finset.Icc 1 7, ind d = ind 1 + ind 2 + ind 3 + ind 4 + ind 5 + ind 6 + ind 7 := by
            rw [show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
              Finset.sum_singleton, or_self, not_false_eq_true, Nat.reduceEqDiff]; omega
          rw [← hexp, ← Finset.card_filter, ← Finset.card_image_of_injective ((Finset.Icc 1 7).filter _)
            (f := f) (fun a b h => by dsimp [f] at h; omega)]
          exact Finset.card_le_card hsub
        have hpair' : ∀ d, 1 ≤ d → d ≤ 6 → 1 ≤ ind d + ind (d + 1) := fun d h1 h6 => by
          rcases hpair_hit j d h1 h6 with h | h <;>
            simp only [ind, show 8 * j.1 + (d + 1) = 8 * j.1 + d + 1 from by omega, h, ↓reduceIte] <;> omega
        have hbnd : ∀ d, ind d ≤ 1 := fun d => by dsimp only [ind]; split_ifs <;> omega
        have hp1 : 1 ≤ ind 1 + ind 2 := hpair' 1 (by decide) (by decide)
        have hp2 : 1 ≤ ind 2 + ind 3 := hpair' 2 (by decide) (by decide)
        have hp3 : 1 ≤ ind 3 + ind 4 := hpair' 3 (by decide) (by decide)
        have hp4 : 1 ≤ ind 4 + ind 5 := hpair' 4 (by decide) (by decide)
        have hp5 : 1 ≤ ind 5 + ind 6 := hpair' 5 (by decide) (by decide)
        have hp6 : 1 ≤ ind 6 + ind 7 := hpair' 6 (by decide) (by decide)
        have hb1 := hbnd 1; have hb2 := hbnd 2; have hb3 := hbnd 3; have hb4 := hbnd 4
        have hb5 := hbnd 5; have hb6 := hbnd 6; have hb7 := hbnd 7
        refine ⟨by omega, fun helem => ?_⟩
        have h357 : 1 ≤ ind 3 + ind 5 + ind 7 := by
          rcases helem with h | h | h <;> simp only [ind, h, ↓reduceIte] <;> omega
        omega
      let Midx : Finset (Fin t) := Finset.univ.filter fun j => 4 ≤ (S j).card
      have hMidx_le : Midx.card ≤ m := by
        let sentSet : Finset ℕ := (Finset.range (t + 1)).image (fun r => 8 * r)
        have hdisjS : ∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂) := fun j₁ j₂ hne =>
          Finset.disjoint_left.mpr fun p hp1 hp2 => by
            rcases Finset.mem_filter.mp hp1 with ⟨_, _, _⟩; rcases Finset.mem_filter.mp hp2 with ⟨_, _, _⟩
            exact hne (Fin.ext (by omega))
        have hdisjSent : Disjoint sentSet ((Finset.univ : Finset (Fin t)).biUnion S) :=
          Finset.disjoint_left.mpr fun p hp1 hp2 => by
            rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩; rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, hj⟩
            rcases Finset.mem_filter.mp hj with ⟨_, _, _⟩; omega
        have hsub : sentSet ∪ (Finset.univ : Finset (Fin t)).biUnion S ⊆ Γ := fun p hp => by
          rcases Finset.mem_union.mp hp with hs | hb
          · rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
            exact hsent_in r (by have := Finset.mem_range.mp hr; omega)
          · rcases Finset.mem_biUnion.mp hb with ⟨_, _, hj⟩; exact (Finset.mem_filter.mp hj).1
        have hsentCard : sentSet.card = t + 1 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
        have hbiCard : ((Finset.univ : Finset (Fin t)).biUnion S).card = ∑ j : Fin t, (S j).card :=
          Finset.card_biUnion fun j₁ _ j₂ _ hne => hdisjS j₁ j₂ hne
        have hsum_ge : 3 * t + Midx.card ≤ ∑ j : Fin t, (S j).card :=
          calc 3 * t + Midx.card = ∑ j : Fin t, (3 + if j ∈ Midx then 1 else 0) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
                  Nat.mul_comm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
            _ ≤ ∑ j : Fin t, (S j).card := Finset.sum_le_sum fun j _ => by
                by_cases hjm : j ∈ Midx <;> simp only [hjm, ↓reduceIte]
                · exact (Finset.mem_filter.mp hjm).2
                · exact (hS_bounds j).1
        have htot : (t + 1) + (3 * t + Midx.card) ≤ Γ.card := by
          have := (Finset.card_union_of_disjoint hdisjSent).symm.le.trans (Finset.card_le_card hsub); omega
        omega
      have hcov_all := (decide_eq_true_eq.mp hcond.1)
      have hhit_char : ∀ p (hp : p < T.length), ∃ x ∈ Γ, ∃ hx : x < T.length, T[x]'hx = T[p]'hp := fun p hp => by
        rcases hΓ.2 p p (le_refl _) hp (by omega) with ⟨i', j', hi'j', hj'lt, hsub, x, hxΓ, hi'x, hxj'⟩
        have hlen := congrArg List.length hsub
        rw [length_substringInclusive hi'j' hj'lt, length_substringInclusive (le_refl _) hp] at hlen
        have hi' : i' = x := by omega
        have hj' : j' = x := by omega
        subst i'; subst j'
        have hget := getElem?_eq_of_subslice_eq (S := T) (T := T) (i := x) (j := p) (k := 1) (t := 0)
          (by simpa [substringInclusive_eq_subslice] using hsub) (by decide)
        simp only [Nat.add_zero, List.getElem?_eq_getElem hj'lt, List.getElem?_eq_getElem hp, Option.some.injEq] at hget
        exact ⟨x, hxΓ, hj'lt, hget⟩
      have hcover1 : ∀ w : Fin m, ∃ j ∈ Midx, (inst.triples[j.1]).1 = w := fun w => by
        rcases (hcov_all w).1 with ⟨j₀, hj₀⟩
        rcases hhit_char (8 * j₀.1 + 3) (by omega) with ⟨x, hxΓ, hxlt, hget⟩
        rw [show T[8 * j₀.1 + 3]'(by omega) = attr3DMChar inst j₀ 3 from
          getElem_attr3DMString_block inst j₀ (by decide)] at hget
        rcases hT_case x hxlt with ⟨_, _⟩ | ⟨jF, _, hcls⟩ <;> simp only [attr3DMChar] at hget
        · have := (inst.triples[j₀.1]).1.2; omega
        · have := (inst.triples[j₀.1]).1.2; have := (inst.triples[jF.1]).1.2
          have := (inst.triples[jF.1]).2.1.2; have := (inst.triples[jF.1]).2.2.2
          rcases hcls with ⟨_, _⟩ | ⟨_, _⟩ | ⟨hm, hv⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> try omega
          exact ⟨jF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_bounds jF).2
            (Or.inl (by rwa [show 8 * jF.1 + 3 = x by omega]))⟩, Fin.ext (by rw [← hj₀]; omega)⟩
      have hcover2 : ∀ a : Fin m, ∃ j ∈ Midx, (inst.triples[j.1]).2.1 = a := fun a => by
        rcases (hcov_all a).2.1 with ⟨j₀, hj₀⟩
        rcases hhit_char (8 * j₀.1 + 5) (by omega) with ⟨x, hxΓ, hxlt, hget⟩
        rw [show T[8 * j₀.1 + 5]'(by omega) = attr3DMChar inst j₀ 5 from
          getElem_attr3DMString_block inst j₀ (by decide)] at hget
        rcases hT_case x hxlt with ⟨_, _⟩ | ⟨jF, _, hcls⟩ <;> simp only [attr3DMChar] at hget
        · have := (inst.triples[j₀.1]).2.1.2; omega
        · have := (inst.triples[j₀.1]).2.1.2; have := (inst.triples[jF.1]).1.2
          have := (inst.triples[jF.1]).2.1.2; have := (inst.triples[jF.1]).2.2.2
          rcases hcls with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hm, hv⟩ | ⟨_, _⟩ <;> try omega
          exact ⟨jF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_bounds jF).2
            (Or.inr (Or.inl (by rwa [show 8 * jF.1 + 5 = x by omega])))⟩, Fin.ext (by rw [← hj₀]; omega)⟩
      have hcover3 : ∀ c : Fin m, ∃ j ∈ Midx, (inst.triples[j.1]).2.2 = c := fun c => by
        rcases (hcov_all c).2.2 with ⟨j₀, hj₀⟩
        rcases hhit_char (8 * j₀.1 + 7) (by omega) with ⟨x, hxΓ, hxlt, hget⟩
        rw [show T[8 * j₀.1 + 7]'(by omega) = attr3DMChar inst j₀ 7 from
          getElem_attr3DMString_block inst j₀ (by decide)] at hget
        rcases hT_case x hxlt with ⟨_, _⟩ | ⟨jF, _, hcls⟩ <;> simp only [attr3DMChar] at hget
        · have := (inst.triples[j₀.1]).2.2.2; omega
        · have := (inst.triples[j₀.1]).2.2.2; have := (inst.triples[jF.1]).1.2
          have := (inst.triples[jF.1]).2.1.2; have := (inst.triples[jF.1]).2.2.2
          rcases hcls with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨hm, hv⟩ <;> try omega
          exact ⟨jF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_bounds jF).2 (Or.inr (Or.inr (by
            rwa [show 8 * jF.1 + 7 = x by omega])))⟩, Fin.ext (by rw [← hj₀]; omega)⟩
      have himg1 : Midx.image (fun j : Fin t => (inst.triples[j.1]).1) = Finset.univ := by
        ext w; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact hcover1 w
      have hMidx_eq : Midx.card = m := by
        have : m ≤ Midx.card := calc m = (Finset.univ : Finset (Fin m)).card := by simp
          _ = (Midx.image (fun j : Fin t => (inst.triples[j.1]).1)).card := by rw [himg1]
          _ ≤ Midx.card := Finset.card_image_le
        omega
      have hinjOfSurj : ∀ (proj : Fin t → Fin m), (∀ a : Fin m, ∃ j ∈ Midx, proj j = a) →
          ∀ j₁ ∈ Midx, ∀ j₂ ∈ Midx, proj j₁ = proj j₂ → j₁ = j₂ := fun proj hsurj =>
        Finset.injOn_of_card_image_eq (by
          rw [show Midx.image proj = Finset.univ by ext a; simp [hsurj a], Finset.card_fin, hMidx_eq])
      have hinj1 := hinjOfSurj (fun j => (inst.triples[j.1]).1) hcover1
      have hinj2 := hinjOfSurj (fun j => (inst.triples[j.1]).2.1) hcover2
      have hinj3 := hinjOfSurj (fun j => (inst.triples[j.1]).2.2) hcover3
      rw [threeDMYes_iff_finset]
      refine ⟨Midx.image (fun j : Fin t => inst.triples[j.1]),
        by rw [Finset.card_image_of_injOn (fun j₁ h1 j₂ h2 h => hinj1 j₁ h1 j₂ h2 (congrArg Prod.fst h)), hMidx_eq],
        fun _ htr => by rcases Finset.mem_image.mp htr with ⟨_, _, rfl⟩; exact List.getElem_mem _,
        fun _ h1 _ h2 h => by
          rcases Finset.mem_image.mp h1 with ⟨j₁, hj₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j₂, hj₂, rfl⟩; rw [hinj1 j₁ hj₁ j₂ hj₂ h],
        fun _ h1 _ h2 h => by
          rcases Finset.mem_image.mp h1 with ⟨j₁, hj₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j₂, hj₂, rfl⟩; rw [hinj2 j₁ hj₁ j₂ hj₂ h],
        fun _ h1 _ h2 h => by
          rcases Finset.mem_image.mp h1 with ⟨j₁, hj₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j₂, hj₂, rfl⟩; rw [hinj3 j₁ hj₁ j₂ hj₂ h]⟩
    · simp only [reduce3DMToAttractor, hm0, hcond, ↓reduceIte] at hFeas
      exact absurd hFeas (canonicalNoAttractor_not_feasible (by omega))

/-- **Exact `3DM ≤_p k-ATTRACTOR` Equivalence for Every `k ≥ 2`:** -/
theorem reduce3DMToAttractor_k_iff (inst : ThreeDMInst) {k : ℕ} (hk : 2 ≤ k) :
    ThreeDMYes inst ↔ KStringAttractorFeasible k (reduce3DMToAttractor inst) :=
  ⟨fun hYes => by
    rcases reduce3DMToAttractor_forward hYes with ⟨Γ, hΓ, hcard⟩
    exact ⟨Γ, ⟨hΓ.1, fun i j hij hj _ => hΓ.2 i j hij hj⟩, hcard⟩,
   reduce3DMToAttractor_backward hk⟩

/-- **Exact `3DM ≤_p MINIMUM STRING ATTRACTOR` Equivalence:** -/
theorem reduce3DMToAttractor_iff (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ MinimumStringAttractorFeasible (reduce3DMToAttractor inst) :=
  ⟨reduce3DMToAttractor_forward, fun ⟨Γ, hΓ, hcard⟩ =>
    reduce3DMToAttractor_backward (le_max_left 2 (reduce3DMToAttractor inst).1.length)
      ⟨Γ, ⟨hΓ.1, fun i j hij hj _ => hΓ.2 i j hij hj⟩, hcard⟩⟩

/-- End-to-end polynomial-size reduction `3-SAT → MINIMUM STRING ATTRACTOR` (and `k`-ATTRACTOR
for every `k ≥ 2`). -/
def reduce3SATToMinimumStringAttractor (φ : Formula3SAT) : MinimumStringAttractorInstance :=
  reduce3DMToAttractor (reduce3SATTo3DM φ)

/-- **Kempa–Prezza (2018) Theorem 4.2 (`kp18_3sat_to_k_attractor_and_minimum_attractor`):**
For every `3-CNF` formula `φ`:
1. `Satisfiable3SAT φ ↔ MinimumStringAttractorFeasible (reduce3SATToMinimumStringAttractor φ)`,
2. For **every** `k ≥ 2` (in particular `k = 3` and `k = |T|`),
   `Satisfiable3SAT φ ↔ KStringAttractorFeasible k (reduce3SATToMinimumStringAttractor φ)`,
3. Output string length `≤ 64 · φ.size ^ 4 + 2` and budget `≤ 34 · φ.size ^ 4 + 1` (polynomial). -/
theorem kp18_3sat_to_k_attractor_and_minimum_attractor (φ : Formula3SAT) :
    (Satisfiable3SAT φ ↔
      MinimumStringAttractorFeasible (reduce3SATToMinimumStringAttractor φ)) ∧
    (∀ k ≥ 2, Satisfiable3SAT φ ↔
      KStringAttractorFeasible k (reduce3SATToMinimumStringAttractor φ)) ∧
    (reduce3SATToMinimumStringAttractor φ).1.length ≤ 64 * φ.size ^ 4 + 2 ∧
    (reduce3SATToMinimumStringAttractor φ).2 ≤ 34 * φ.size ^ 4 + 1 := by
  have h1 : Satisfiable3SAT φ ↔ ThreeDMYes (reduce3SATTo3DM φ) := reduce3SATTo3DM_iff φ
  have hsize := reduce3SATTo3DM_size_le φ
  have hs1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
  have h24 : φ.size ^ 2 ≤ φ.size ^ 4 := Nat.pow_le_pow_right hs1 (by decide)
  have hpow4 : 1 ≤ φ.size ^ 4 := Nat.one_le_pow 4 _ hs1
  refine ⟨h1.trans (reduce3DMToAttractor_iff _),
    fun k hk => h1.trans (reduce3DMToAttractor_k_iff _ hk), ?_, ?_⟩
  · unfold reduce3SATToMinimumStringAttractor reduce3DMToAttractor
    (split_ifs <;> simp [length_attr3DMString]); omega
  · unfold reduce3SATToMinimumStringAttractor reduce3DMToAttractor
    (split_ifs <;> simp); omega

/-! ## Section 3: External and Internal Macro Data Compression `NP`-Completeness ([SR22] & [SR23]) -/

/-! ### Part 3A: Exact Macro-Compression Specifications, Expansion Algebra, and `NP` Verifiers -/

/-- Exact instance type of `EXTERNAL MACRO DATA COMPRESSION` ([SR22]) and
`INTERNAL MACRO DATA COMPRESSION` ([SR23]) matching https://github.com/facebookresearch/atlas-lean
(`WantedExt/Complexity/NPComplete/ExternalMacroDataCompressionWanted.lean` and
`InternalMacroDataCompressionWanted.lean`): alphabet size `k`, text `s`, pointer cost `h`, and
budget `B`. -/
abbrev ExternalMacroDataCompressionInstance := ℕ × List ℕ × ℕ × ℕ

/-- Exact Storer–Szymanski (1982) external macro compression predicate (`Compresses k s c B`). -/
def Compresses (k : ℕ) (s : List ℕ) (c B : ℕ) : Prop :=
  ∃ D C : List MacroSymbol, IsOver k s.length D ∧ IsOver k s.length C ∧
    D.length + C.length + (c - 1) * (pointerCount D + pointerCount C) ≤ B ∧
    ∃ σ : ℕ → List MacroSymbol, (∀ p < s.length, σ p <:+: D) ∧
      Relation.ReflTransGen (ReplaceStep σ) C (s.map Sum.inl)

/-- Well-formedness predicate for macro compression instances: every letter of `s` is `< k`, and
both pointer cost `h` and budget `B` are positive. -/
def WellFormed (i : ExternalMacroDataCompressionInstance) : Prop :=
  (∀ a ∈ i.2.1, a < i.1) ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2

/-- Feasibility predicate for `EXTERNAL MACRO DATA COMPRESSION` ([SR22]). -/
def ExternalMacroDataCompressionFeasible (i : ExternalMacroDataCompressionInstance) : Prop :=
  Compresses i.1 i.2.1 i.2.2.1 i.2.2.2

/-- Feasibility predicate for `INTERNAL MACRO DATA COMPRESSION` ([SR23]): the compressed string
`C` serves simultaneously as its own dictionary (`∀ p < s.length, σ p <:+: C`). -/
def InternalMacroDataCompressionFeasible (i : ExternalMacroDataCompressionInstance) : Prop :=
  ∃ C : List MacroSymbol, IsOver i.1 i.2.1.length C ∧
    C.length + (i.2.2.1 - 1) * pointerCount C ≤ i.2.2.2 ∧
    ∃ σ : ℕ → List MacroSymbol, (∀ p < i.2.1.length, σ p <:+: C) ∧
      Relation.ReflTransGen (ReplaceStep σ) C (i.2.1.map Sum.inl)

/-- Executable check for `IsOver k m u`. -/
def isOverBool (k m : ℕ) (u : List MacroSymbol) : Bool :=
  u.all fun c => match c with | Sum.inl a => decide (a < k) | Sum.inr p => decide (p < m)

/-- Exact soundness and completeness of `isOverBool`. -/
theorem isOverBool_eq_true_iff (k m : ℕ) (u : List MacroSymbol) :
    isOverBool k m u = true ↔ IsOver k m u := by
  simp only [isOverBool, IsOver, List.all_eq_true]
  constructor <;> intro h c hc
  · cases c with
    | inl a => simpa using h (Sum.inl a) hc
    | inr p => simpa using h (Sum.inr p) hc
  · cases c with
    | inl a => simpa using h (Sum.inl a) hc
    | inr p => simpa using h (Sum.inr p) hc

/-- Shared acyclic DAG-expansion Boolean certificate check for `EMDCP` and `IMDCP`. -/
def verifyDAGCertBool (k : ℕ) (s : List ℕ) (D C : List MacroSymbol)
    (table : List (List MacroSymbol)) (expList : List (List ℕ)) (rank : List ℕ) : Bool :=
  isOverBool k s.length C && decide (table.length = s.length) &&
    decide (expList.length = s.length) && decide (rank.length = s.length) &&
    table.all (fun w => isInfixBool w D) &&
    (List.range s.length).all (fun p =>
      if rank.getD p 0 = 0 then true
      else
        (table.getD p []).all (fun c =>
          match c with
          | Sum.inl _ => true
          | Sum.inr q => decide (q < s.length ∧ 0 < rank.getD q 0 ∧
              rank.getD q 0 < rank.getD p 0)) &&
        decide (expandByTable expList (table.getD p []) = expList.getD p [])) &&
    C.all (fun c =>
      match c with
      | Sum.inl _ => true
      | Sum.inr q => decide (q < s.length ∧ 0 < rank.getD q 0)) &&
    decide (expandByTable expList C = s)

/-- Polynomial-time certificate check verifying `EXTERNAL MACRO DATA COMPRESSION` (`EMDCP`, [SR22]). -/
def verifyMacroCertBool (k h B : ℕ) (s : List ℕ) (D C : List MacroSymbol)
    (table : List (List MacroSymbol)) (expList : List (List ℕ)) (rank : List ℕ) : Bool :=
  isOverBool k s.length D && verifyDAGCertBool k s D C table expList rank &&
    decide (D.length + C.length + (h - 1) * (pointerCount D + pointerCount C) ≤ B)

/-- Executable polynomial-time `NP` verifier for `EXTERNAL MACRO DATA COMPRESSION` ([SR22]). -/
def verifyEMDCPBool (inst : ExternalMacroDataCompressionInstance)
    (cert : List MacroSymbol × List MacroSymbol × List (List MacroSymbol) ×
      List (List ℕ) × List ℕ) : Bool :=
  verifyMacroCertBool inst.1 inst.2.2.1 inst.2.2.2 inst.2.1
    cert.1 cert.2.1 cert.2.2.1 cert.2.2.2.1 cert.2.2.2.2

/-- Executable polynomial-time `NP` verifier for `INTERNAL MACRO DATA COMPRESSION` ([SR23]). -/
def verifyIMDCPBool (inst : ExternalMacroDataCompressionInstance)
    (cert : List MacroSymbol × List (List MacroSymbol) × List (List ℕ) × List ℕ) : Bool :=
  let (C, table, expList, rank) := cert
  verifyDAGCertBool inst.1 inst.2.1 C C table expList rank &&
    decide (C.length + (inst.2.2.1 - 1) * pointerCount C ≤ inst.2.2.2)

/-- Core certificate soundness/completeness helper shared by `verifyEMDCPBool` and
`verifyIMDCPBool`. -/
theorem verifyDAGCert_iff (k : ℕ) (s : List ℕ) (D C : List MacroSymbol)
    (hD : IsOver k s.length D) :
    (IsOver k s.length C ∧ ∃ σ : ℕ → List MacroSymbol, (∀ p < s.length, σ p <:+: D) ∧
      Relation.ReflTransGen (ReplaceStep σ) C (s.map Sum.inl)) ↔
    ∃ (table : List (List MacroSymbol)) (expList : List (List ℕ)) (rank : List ℕ),
      verifyDAGCertBool k s D C table expList rank = true := by
  simp only [verifyDAGCertBool, Bool.and_eq_true, isOverBool_eq_true_iff, isInfixBool_eq_true_iff,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_assoc]
  constructor
  · rintro ⟨hC, σ, hσ, hrt⟩
    rcases reflTransGen_replaceStep_iff_derivesIn.mp hrt with ⟨steps, hder⟩
    rcases exists_rank_cert_of_derivesIn hD hC hσ hder with
      ⟨table, expList, rank, htl, hel, hrl, hsub, hstep, hCptr, hexpC⟩
    refine ⟨table, expList, rank, hC, htl, hel, hrl, hsub, fun p hp => ?_, fun c hc => ?_, hexpC⟩
    · split_ifs with hrz
      · rfl
      · rcases hstep p hp hrz with ⟨hdeps, hexp⟩; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun c hc => ?_, hexp⟩
        cases c with | inl _ => rfl | inr q => simp only [decide_eq_true_eq]; exact hdeps q hc
    · cases c with | inl _ => rfl | inr q => simp only [decide_eq_true_eq]; exact hCptr q hc
  · rintro ⟨table, expList, rank, hC, htl, hel, hrl, hsub, hstep, hCptr, hexpC⟩
    let σ : ℕ → List MacroSymbol := fun p => table.getD p []
    have hσ : ∀ p < s.length, σ p <:+: D := fun p hp => by
      have hp' : p < table.length := by omega
      rw [show σ p = table[p]'hp' by simp [σ, List.getD_eq_getElem?_getD, hp']]; exact hsub _ (List.getElem_mem hp')
    have hstep' : ∀ p < s.length, rank.getD p 0 ≠ 0 →
        (∀ q, Sum.inr q ∈ table.getD p [] →
          q < s.length ∧ 0 < rank.getD q 0 ∧ rank.getD q 0 < rank.getD p 0) ∧
        expandByTable expList (table.getD p []) = expList.getD p [] := by
      intro p hp hrz; have hs := hstep p hp
      simp only [hrz, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
      exact ⟨fun q hq => by simpa using hs.1 (Sum.inr q) hq, hs.2⟩
    have hword : ∀ u : List MacroSymbol, (∀ q, Sum.inr q ∈ u → q < s.length ∧ 0 < rank.getD q 0) →
        ∃ ku, DerivesIn σ u (expandByTable expList u) ku := by
      intro u; induction u with
      | nil => intro _; exact ⟨0, DerivesIn.nil⟩
      | cons c u' ihu =>
        intro hu; rcases ihu (fun q hq => hu q (List.mem_cons_of_mem _ hq)) with ⟨ku, hdu⟩
        cases c with
        | inl _ => exact ⟨ku, DerivesIn.inl hdu⟩
        | inr q =>
          rcases hu q List.mem_cons_self with ⟨hqlt, hqpos⟩
          rcases derivesIn_of_rank_cert hstep' (rank.getD q 0) q hqlt hqpos (le_refl _) with ⟨kq, hdq⟩
          exact ⟨kq + 1 + ku, DerivesIn.inr hdq hdu⟩
    rcases hword C (fun q hq => by simpa using hCptr (Sum.inr q) hq) with ⟨kC, hdC⟩
    rw [hexpC] at hdC
    exact ⟨hC, σ, hσ, reflTransGen_replaceStep_iff_derivesIn.mpr ⟨kC, hdC⟩⟩

/-- Soundness and completeness of the polynomial-time `NP` verifiers `verifyEMDCPBool` and
`verifyIMDCPBool` for `EXTERNAL MACRO DATA COMPRESSION` ([SR22]) and `INTERNAL MACRO DATA
COMPRESSION` ([SR23]). -/
theorem macro_compression_mem_NP (inst : ExternalMacroDataCompressionInstance) :
    (ExternalMacroDataCompressionFeasible inst ↔
      ∃ cert, verifyEMDCPBool inst cert = true) ∧
    (InternalMacroDataCompressionFeasible inst ↔
      ∃ cert, verifyIMDCPBool inst cert = true) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨D, C, hD, hC, hcost, σ, hσ, hrt⟩
    rcases (verifyDAGCert_iff inst.1 inst.2.1 D C hD).mp ⟨hC, σ, hσ, hrt⟩ with
      ⟨table, expList, rank, hdag⟩
    refine ⟨(D, C, table, expList, rank), ?_⟩
    simp [verifyEMDCPBool, verifyMacroCertBool, isOverBool_eq_true_iff, hD, hdag, hcost]
  · rintro ⟨⟨D, C, table, expList, rank⟩, hv⟩
    simp only [verifyEMDCPBool, verifyMacroCertBool, Bool.and_eq_true,
      isOverBool_eq_true_iff, decide_eq_true_eq, Bool.and_assoc] at hv
    rcases hv with ⟨hD, hdag, hcost⟩
    rcases (verifyDAGCert_iff inst.1 inst.2.1 D C hD).mpr ⟨table, expList, rank, hdag⟩ with
      ⟨hC, σ, hσ, hrt⟩
    exact ⟨D, C, hD, hC, hcost, σ, hσ, hrt⟩
  · rintro ⟨C, hC, hcost, σ, hσ, hrt⟩
    rcases (verifyDAGCert_iff inst.1 inst.2.1 C C hC).mp ⟨hC, σ, hσ, hrt⟩ with
      ⟨table, expList, rank, hdag⟩
    refine ⟨(C, table, expList, rank), ?_⟩
    simp [verifyIMDCPBool, hdag, hcost]
  · rintro ⟨⟨C, table, expList, rank⟩, hv⟩
    simp only [verifyIMDCPBool, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hv1 := hv.1
    simp only [verifyDAGCertBool, Bool.and_eq_true, isOverBool_eq_true_iff, Bool.and_assoc] at hv1
    rcases (verifyDAGCert_iff inst.1 inst.2.1 C C hv1.1).mpr ⟨table, expList, rank, hv.1⟩ with
      ⟨_, σ, hσ, hrt⟩
    exact ⟨C, hv1.1, hv.2, σ, hσ, hrt⟩

export PNP.KNP23SubstringComplexityDeltaCore (
  linearize3DM linearize3DM_m linearize3DM_length linearize3DM_linear threeDMYes_linearize3DM_iff
  macroReps mWordW mWordX mWordY mWordT macro3DMBlocks macro3DMString macro3DMBase macro3DMAlpha
  IsLinear3DM IsElemWord charWt wordWt
)

/-! ### Part 3D: Macro-Sentinel Decomposition, `zCoin` Accounting, and `IMDCP` ([SR23]) `NP`-Completeness -/

/-- Flank-coin indicator `zCoin m τ c`: `1` on literal `z_L = 5m`, literal `z_R = 5m + 1`, and
any `M_x` pointer (`∃ x < m, τ p = mWordX m x`), and `0` on all other symbols. -/
noncomputable def zCoin (m : ℕ) (τ : ℕ → List ℕ) : MacroSymbol → ℕ
  | Sum.inl a => if a = 5 * m ∨ a = 5 * m + 1 then 1 else 0
  | Sum.inr p => if ∃ x < m, τ p = mWordX m x then 1 else 0

/-- Additive total `zCoinSum m τ u = ∑_{c ∈ u} zCoin m τ c`. -/
noncomputable def zCoinSum (m : ℕ) (τ : ℕ → List ℕ) (u : List MacroSymbol) : ℕ :=
  (u.map (zCoin m τ)).sum

/-- `zCoinSum` is additive under list concatenation. -/
theorem zCoinSum_append (m : ℕ) (τ : ℕ → List ℕ) (u v : List MacroSymbol) :
    zCoinSum m τ (u ++ v) = zCoinSum m τ u + zCoinSum m τ v := by
  simp [zCoinSum, List.map_append, List.sum_append]

/-- **Exact Per-Word Cost-Weight-Coin Identity (`wordCost_eq_wordWt_add_zCoinSum`):**
Whenever every pointer in `u` expands to an element word (`M_w`, `M_x`, or `M_y`),
`wordCost 2 u = wordWt m t + zCoinSum m τ u` holds with **equality**. -/
theorem wordCost_eq_wordWt_add_zCoinSum {m : ℕ} {σ : ℕ → List MacroSymbol} {τ : ℕ → List ℕ}
    (hτ : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp)
    {u : List MacroSymbol} {t : List ℕ} {k : ℕ}
    (helem : ∀ p, Sum.inr p ∈ u → IsElemWord m (τ p)) (hder : DerivesIn σ u t k) :
    wordCost 2 u = wordWt m t + zCoinSum m τ u := by
  induction hder with
  | nil => simp [wordCost, wordWt, zCoinSum]
  | @inl a u' t' _ _ ih =>
    have hih := ih (fun p hp => helem p (List.mem_cons_of_mem _ hp))
    simp only [wordCost, wordWt, zCoinSum, List.map_cons, List.sum_cons, symCost, charWt, zCoin] at hih ⊢
    split_ifs <;> omega
  | @inr p u' tp tu kp ku hp hu _ ihu =>
    have hih := ihu (fun q hq => helem q (List.mem_cons_of_mem _ hq))
    have htp : τ p = tp := hτ p tp kp hp
    have hel := helem p List.mem_cons_self
    have h1 : wordCost 2 (Sum.inr p :: u') = 2 + wordCost 2 u' := by simp [wordCost, symCost]
    have h2 : zCoinSum m τ (Sum.inr p :: u') = zCoin m τ (Sum.inr p) + zCoinSum m τ u' := by
      simp [zCoinSum]
    rw [h1, h2, wordWt_append, hih]
    have hsym : 2 = wordWt m tp + zCoin m τ (Sum.inr p) := by
      rcases hel with ⟨w, hw, hEq⟩ | ⟨x, hx, hEq⟩ | ⟨y, hy, hEq⟩
      · have hnotX : ¬ ∃ x < m, τ p = mWordX m x := by
          rintro ⟨x, hx, hX⟩; rw [hEq] at hX
          have h0 := congrArg List.head? hX; simp [mWordW, mWordX] at h0; omega
        rw [← htp, hEq, wordWt_elem_and_triple.1 w hw]; simp [zCoin, hnotX]
      · have hisX : ∃ x < m, τ p = mWordX m x := ⟨x, hx, hEq⟩
        rw [← htp, hEq, wordWt_elem_and_triple.2.1 x hx]; simp [zCoin, hisX]
      · have hnotX : ¬ ∃ x < m, τ p = mWordX m x := by
          rintro ⟨x, hx, hX⟩; rw [hEq] at hX
          have h0 := congrArg List.head? hX; simp [mWordY, mWordX] at h0
        rw [← htp, hEq, wordWt_elem_and_triple.2.2.1 y hy]; simp [zCoin, hnotX]
    omega

/-- Length-3 element-block trichotomy: any macro word `w` over element pointers deriving a
length-3 block `b` is either a single pointer `[Sum.inr p]` (`τ p = b`) or pure literals
`b.map Sum.inl`. -/
theorem elem_len3_cases {m : ℕ} {σ : ℕ → List MacroSymbol} {τ : ℕ → List ℕ}
    (hτ : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp)
    {w : List MacroSymbol} {b : List ℕ} {k : ℕ} (hb : b.length = 3)
    (helem : ∀ p, Sum.inr p ∈ w → IsElemWord m (τ p)) (hder : DerivesIn σ w b k) :
    (∃ p, w = [Sum.inr p] ∧ τ p = b) ∨ w = b.map Sum.inl := by
  have hlen3 : ∀ p, Sum.inr p ∈ w → (τ p).length = 3 := fun p hp => by
    rcases helem p hp with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h, mWordW, mWordX, mWordY]
  have hlen_ge : ∀ {u t ku}, (∀ p, Sum.inr p ∈ u → 1 ≤ (τ p).length) → DerivesIn σ u t ku →
      u.length ≤ t.length := by
    intro u t ku hpos hd; induction hd with
    | nil => simp
    | inl _ ih => simp; have := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp)); omega
    | @inr p u' tp tu kp _ hp _ _ ihu =>
      have h1 := hpos p List.mem_cons_self; rw [hτ p tp kp hp] at h1
      have h2 := ihu (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
      simp; omega
  by_cases hptr : ∃ p, Sum.inr p ∈ w
  · rcases hptr with ⟨p, hp⟩
    rcases List.append_of_mem hp with ⟨x, y, rfl⟩
    rcases derivesIn_split hder with ⟨tx, tpy, kx, kpy, hsplit, _, hdx, hdpy⟩
    cases hdpy with
    | @inr _ _ tp ty kp ky hdp hdy =>
      have htp3 : tp.length = 3 := by rw [← hτ p tp kp hdp]; exact hlen3 p hp
      have hl := congrArg List.length hsplit; simp only [List.length_append] at hl
      have hx0 : x.length = 0 := by
        have := hlen_ge (fun q hq => by have := hlen3 q (List.mem_append_left _ hq); omega) hdx
        omega
      have hy0 : y.length = 0 := by
        have := hlen_ge
          (fun q hq => by have := hlen3 q (List.mem_append_right _ (List.mem_cons_of_mem _ hq)); omega) hdy
        omega
      have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx0
      have hynil : y = [] := List.eq_nil_of_length_eq_zero hy0
      subst hxnil; subst hynil
      cases hdx; cases hdy
      simp only [List.nil_append, List.append_nil] at hsplit
      exact Or.inl ⟨p, rfl, (hτ p tp kp hdp).trans hsplit.symm⟩
  · right
    have hpure : ∀ {u t ku}, (∀ p, Sum.inr p ∉ u) → DerivesIn σ u t ku → u = t.map Sum.inl := by
      intro u t ku hno hd; induction hd with
      | nil => rfl
      | inl _ ih => simp [ih (fun p hp => hno p (List.mem_cons_of_mem _ hp))]
      | inr _ _ _ _ => exact absurd List.mem_cons_self (hno _)
    exact hpure (fun p hp => hptr ⟨p, hp⟩) hder

/-- Excess flank-coin contribution of block `w` deriving `b` above the mandatory `1` coin on each
`M_x` block. -/
noncomputable def blockExtraCoin (m : ℕ) (τ : ℕ → List ℕ) (b : List ℕ) (w : List MacroSymbol) : ℕ :=
  zCoinSum m τ w - if ∃ x < m, b = mWordX m x then 1 else 0

/-- Exact index lookup for the four block regions of `macro3DMBlocks inst`. -/
theorem macro3DMBlocks_getElem_regions (inst : ThreeDMInst) :
    (∀ (w : Fin inst.m) (r : Fin (macroReps inst.m)),
      (macro3DMBlocks inst)[w.1 * macroReps inst.m + r.1]'(by
        rw [length_macro3DMBlocks]; nlinarith [w.2, r.2]) = mWordW inst.m w.1) ∧
    (∀ (x : Fin inst.m) (r : Fin (macroReps inst.m)),
      (macro3DMBlocks inst)[inst.m * macroReps inst.m + x.1 * macroReps inst.m + r.1]'(by
        rw [length_macro3DMBlocks]; nlinarith [x.2, r.2]) = mWordX inst.m x.1) ∧
    (∀ (y : Fin inst.m) (r : Fin (macroReps inst.m)),
      (macro3DMBlocks inst)[2 * inst.m * macroReps inst.m + y.1 * macroReps inst.m + r.1]'(by
        rw [length_macro3DMBlocks]; nlinarith [y.2, r.2]) = mWordY inst.m y.1) ∧
    (∀ (j : Fin inst.triples.length),
      (macro3DMBlocks inst)[3 * inst.m * macroReps inst.m + j.1]'(by
        rw [length_macro3DMBlocks]; omega) = mWordT inst.m (inst.triples[j.1])) := by
  have hL : ∀ f : Fin inst.m → List ℕ,
      ((List.finRange inst.m).flatMap fun a => List.replicate (macroReps inst.m) (f a)).length =
        inst.m * macroReps inst.m := fun f => length_finRange_flatMap_replicate _ _ _
  have hL1 := hL (fun w => mWordW inst.m w.1); have hL2 := hL (fun x => mWordX inst.m x.1)
  have hL3 := hL (fun y => mWordY inst.m y.1); set B := inst.m * macroReps inst.m
  have h2B : 2 * inst.m * macroReps inst.m = B + B := by dsimp only [B]; ring
  have h3B : 3 * inst.m * macroReps inst.m = B + B + B := by dsimp only [B]; ring
  refine ⟨fun w r => ?_, fun x r => ?_, fun y r => ?_, fun j => ?_⟩ <;> unfold macro3DMBlocks
  · rw [List.getElem_append_left (by simp only [List.length_append, hL1, hL2, hL3]; nlinarith [w.2, r.2]),
      List.getElem_append_left (by simp only [List.length_append, hL1, hL2]; nlinarith [w.2, r.2]),
      List.getElem_append_left (by rw [hL1]; nlinarith [w.2, r.2])]
    exact getElem_finRange_flatMap_replicate (fun w => mWordW inst.m w.1) w r
  · rw [List.getElem_append_left (by simp only [List.length_append, hL1, hL2, hL3]; nlinarith [x.2, r.2]),
      List.getElem_append_left (by simp only [List.length_append, hL1, hL2]; nlinarith [x.2, r.2]),
      List.getElem_append_right (by rw [hL1]; omega)]
    simpa [hL1, B, show inst.m * macroReps inst.m + x.1 * macroReps inst.m + r.1 - B =
      x.1 * macroReps inst.m + r.1 by dsimp only [B]; omega] using
        getElem_finRange_flatMap_replicate (fun x => mWordX inst.m x.1) x r
  · rw [List.getElem_append_left (by simp only [List.length_append, hL1, hL2, hL3]; nlinarith [y.2, r.2]),
      List.getElem_append_right (by simp only [List.length_append, hL1, hL2]; rw [h2B]; omega)]
    simpa [List.length_append, hL1, hL2, B, show 2 * inst.m * macroReps inst.m + y.1 * macroReps inst.m + r.1 -
      (B + B) = y.1 * macroReps inst.m + r.1 by rw [h2B]; omega] using
        getElem_finRange_flatMap_replicate (fun y => mWordY inst.m y.1) y r
  · rw [List.getElem_append_right (by simp only [List.length_append, hL1, hL2, hL3]; rw [h3B]; omega),
      List.getElem_map]
    congr 1; congr 1; simp only [List.length_append, hL1, hL2, hL3]; rw [h3B]; dsimp only [B]; omega

/-- Exact count of `M_x` blocks inside `macro3DMBlocks inst` (equals `inst.m * macroReps inst.m`). -/
theorem macro3DMBlocks_count_mWordX (inst : ThreeDMInst) :
    (∑ i : Fin (macro3DMBlocks inst).length,
      if ∃ x < inst.m, (macro3DMBlocks inst)[i.1] = mWordX inst.m x then 1 else 0) =
      inst.m * macroReps inst.m := by
  classical
  have hreg := macro3DMBlocks_getElem_regions inst
  have hRpos : 0 < macroReps inst.m := by unfold macroReps; omega
  have hblen := length_macro3DMBlocks inst
  set B := inst.m * macroReps inst.m
  have h2B : 2 * inst.m * macroReps inst.m = B + B := by dsimp only [B]; ring
  have h3B : 3 * inst.m * macroReps inst.m = B + B + B := by dsimp only [B]; ring
  have hdm : ∀ k, (k / macroReps inst.m) * macroReps inst.m + k % macroReps inst.m = k :=
    fun k => by rw [Nat.mul_comm]; exact Nat.div_add_mod k (macroReps inst.m)
  have hmx_iff : ∀ i : Fin (macro3DMBlocks inst).length,
      (∃ x < inst.m, (macro3DMBlocks inst)[i.1] = mWordX inst.m x) ↔
      (B ≤ i.1 ∧ i.1 < 2 * inst.m * macroReps inst.m) := by
    intro i; constructor
    · rintro ⟨x, _, hEq⟩; by_contra hnot
      have hi2 : i.1 < 3 * inst.m * macroReps inst.m + inst.triples.length := by simpa only [hblen] using i.2
      by_cases h1 : i.1 < B
      · have hw : i.1 / macroReps inst.m < inst.m := (Nat.div_lt_iff_lt_mul hRpos).mpr h1
        have hW := hreg.1 ⟨i.1 / macroReps inst.m, hw⟩ ⟨i.1 % macroReps inst.m, Nat.mod_lt _ hRpos⟩
        simp only [hdm] at hW; rw [hW] at hEq
        have h0 := congrArg List.head? hEq; simp [mWordW, mWordX] at h0; omega
      · by_cases h3 : i.1 < 3 * inst.m * macroReps inst.m
        · have hy : (i.1 - (B + B)) / macroReps inst.m < inst.m :=
            (Nat.div_lt_iff_lt_mul hRpos).mpr (by omega)
          have hY := hreg.2.2.1 ⟨(i.1 - (B + B)) / macroReps inst.m, hy⟩
            ⟨(i.1 - (B + B)) % macroReps inst.m, Nat.mod_lt _ hRpos⟩
          have hidx : 2 * inst.m * macroReps inst.m + ((i.1 - (B + B)) / macroReps inst.m) * macroReps inst.m +
              (i.1 - (B + B)) % macroReps inst.m = i.1 := by rw [h2B, Nat.add_assoc, hdm]; omega
          simp only [hidx] at hY
          rw [hY] at hEq; have h0 := congrArg List.head? hEq; simp [mWordY, mWordX] at h0
        · have hT := hreg.2.2.2 ⟨i.1 - (B + B + B), by omega⟩
          have hidx : 3 * inst.m * macroReps inst.m + (i.1 - (B + B + B)) = i.1 := by rw [h3B]; omega
          simp only [hidx] at hT
          rw [hT] at hEq; have hl := congrArg List.length hEq; simp [mWordT, mWordX] at hl
    · rintro ⟨hlo, hhi⟩
      have hx : (i.1 - B) / macroReps inst.m < inst.m :=
        (Nat.div_lt_iff_lt_mul hRpos).mpr (by change i.1 - B < B; omega)
      have hX := hreg.2.1 ⟨(i.1 - B) / macroReps inst.m, hx⟩ ⟨(i.1 - B) % macroReps inst.m, Nat.mod_lt _ hRpos⟩
      have hidx : inst.m * macroReps inst.m + ((i.1 - B) / macroReps inst.m) * macroReps inst.m +
          (i.1 - B) % macroReps inst.m = i.1 := by change B + _ + _ = i.1; rw [Nat.add_assoc, hdm]; omega
      simp only [hidx] at hX
      exact ⟨(i.1 - B) / macroReps inst.m, hx, hX⟩
  let f : Fin B → Fin (macro3DMBlocks inst).length := fun k => ⟨B + k.1, by have := k.2; omega⟩
  have h1 : (∑ i : Fin (macro3DMBlocks inst).length,
        if ∃ x < inst.m, (macro3DMBlocks inst)[i.1] = mWordX inst.m x then 1 else 0) =
      (Finset.univ.image f).card := by
    rw [← Finset.card_filter]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmx_iff i, Finset.mem_image]
    constructor
    · rintro ⟨hlo, hhi⟩; exact ⟨⟨i.1 - B, by omega⟩, Fin.ext (by dsimp only [f]; omega)⟩
    · rintro ⟨k, hk⟩; subst hk; dsimp only [f]; have := k.2; omega
  rw [h1, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp only [f] at this; omega)), Finset.card_fin]

/-- **Exact `macro3DM` Excess-Coin Cost Identity (`wordCost_macro3DM_elem_eq`):**
For any element-pointer block decomposition `ws` of `macro3DMString inst`,
`wordCost 2 (joinMacroWithSentinels (5 * inst.m + 2) ws) = macro3DMBase inst + ∑ i, blockExtraCoin ...`. -/
theorem wordCost_macro3DM_elem_eq (inst : ThreeDMInst) {σ : ℕ → List MacroSymbol} {τ : ℕ → List ℕ}
    (hτ : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp)
    {ws : List (List MacroSymbol)} (hlen : ws.length = (macro3DMBlocks inst).length)
    (hder : ∀ i : Fin (macro3DMBlocks inst).length,
      ∃ ki, DerivesIn σ (ws[i.1]'(by rw [hlen]; exact i.2)) (macro3DMBlocks inst)[i.1] ki)
    (helem : ∀ w ∈ ws, ∀ p, Sum.inr p ∈ w → IsElemWord inst.m (τ p)) :
    wordCost 2 (joinMacroWithSentinels (5 * inst.m + 2) ws) =
      macro3DMBase inst + ∑ i : Fin (macro3DMBlocks inst).length,
        blockExtraCoin inst.m τ (macro3DMBlocks inst)[i.1] (ws[i.1]'(by rw [hlen]; exact i.2)) := by
  classical
  have hwt := wordWt_macro3DMString inst
  have hjoin : ∀ (base : ℕ) (L : List (List ℕ)), 5 * inst.m + 2 ≤ base →
      wordWt inst.m (joinWithSentinels base L) = (L.map (wordWt inst.m)).sum + L.length + 1 := by
    intro base L hge; induction L generalizing base with
    | nil =>
      simp only [joinWithSentinels, wordWt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil]
      rw [(charWt_eval inst.m).2.2 base (by omega) (by omega)]; omega
    | cons b L ih =>
      have hhd : wordWt inst.m (base :: (b ++ joinWithSentinels (base + 1) L)) =
          charWt inst.m base + wordWt inst.m b + wordWt inst.m (joinWithSentinels (base + 1) L) := by
        simp [wordWt, List.map_append, List.sum_append, Nat.add_assoc]
      simp only [joinWithSentinels, List.map_cons, List.sum_cons, List.length_cons]
      rw [hhd, (charWt_eval inst.m).2.2 base (by omega) (by omega), ih (base + 1) (by omega)]; omega
  have hjoin_wt := hjoin _ (macro3DMBlocks inst) (le_refl _)
  have hsum_eq : (ws.map (wordCost 2)).sum =
      ∑ i : Fin (macro3DMBlocks inst).length, wordCost 2 (ws[i.1]'(by rw [hlen]; exact i.2)) := by
    rw [sum_map_eq_sum_fin]
    exact Finset.sum_bij (fun i _ => ⟨i.1, by rw [← hlen]; exact i.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun b _ => ⟨⟨b.1, by rw [hlen]; exact b.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  have hwt_sum : ((macro3DMBlocks inst).map (wordWt inst.m)).sum =
      ∑ i : Fin (macro3DMBlocks inst).length, wordWt inst.m (macro3DMBlocks inst)[i.1] := sum_map_eq_sum_fin _ _
  have hmx_count := macro3DMBlocks_count_mWordX inst
  have hterm : ∀ i : Fin (macro3DMBlocks inst).length, wordCost 2 (ws[i.1]'(by rw [hlen]; exact i.2)) =
      wordWt inst.m (macro3DMBlocks inst)[i.1] +
      (if ∃ x < inst.m, (macro3DMBlocks inst)[i.1] = mWordX inst.m x then 1 else 0) +
      blockExtraCoin inst.m τ (macro3DMBlocks inst)[i.1] (ws[i.1]'(by rw [hlen]; exact i.2)) := fun i => by
    rcases hder i with ⟨_, hdi⟩
    have hel : ∀ p, Sum.inr p ∈ ws[i.1]'(by rw [hlen]; exact i.2) → IsElemWord inst.m (τ p) :=
      helem _ (List.getElem_mem _)
    rw [wordCost_eq_wordWt_add_zCoinSum hτ hel hdi]; unfold blockExtraCoin; split_ifs with hmx
    · rcases hmx with ⟨x, hx, hX⟩; rw [hX] at hdi
      rcases elem_len3_cases hτ (by rfl : (mWordX inst.m x).length = 3) hel hdi with ⟨p, hwEq, hτp⟩ | hwEq
      · rw [hwEq]; simp [zCoinSum, zCoin, hτp, show ∃ x' < inst.m, mWordX inst.m x = mWordX inst.m x' from ⟨x, hx, rfl⟩]
      · rw [hwEq]; simp [mWordX, zCoinSum, zCoin, show 2 * inst.m + x ≠ 5 * inst.m by omega,
          show 2 * inst.m + x ≠ 5 * inst.m + 1 by omega]
    · simp
  have hsum_split : ∑ i : Fin (macro3DMBlocks inst).length, wordCost 2 (ws[i.1]'(by rw [hlen]; exact i.2)) =
      (∑ i : Fin (macro3DMBlocks inst).length, wordWt inst.m (macro3DMBlocks inst)[i.1]) +
      (∑ i : Fin (macro3DMBlocks inst).length,
        if ∃ x < inst.m, (macro3DMBlocks inst)[i.1] = mWordX inst.m x then 1 else 0) +
      ∑ i : Fin (macro3DMBlocks inst).length,
        blockExtraCoin inst.m τ (macro3DMBlocks inst)[i.1] (ws[i.1]'(by rw [hlen]; exact i.2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => hterm i
  rw [wordCost_joinMacroWithSentinels, hsum_eq, hsum_split, ← hwt_sum, hmx_count]
  change wordWt inst.m (macro3DMString inst) = _ at hjoin_wt; omega

/-- Polynomial-size reduction `3DM → INTERNAL MACRO DATA COMPRESSION` ([SR23]) at pointer cost `h = 2`. -/
def reduce3DMToIMDCP (inst : ThreeDMInst) : ExternalMacroDataCompressionInstance :=
  if inst.m = 0 then (2, [0], 2, 1) else
    let inst' := linearize3DM inst
    (macro3DMAlpha inst', macro3DMString inst', 2, macro3DMBase inst' + 2 * inst'.m)

/-- Every instance produced by `reduce3DMToIMDCP` is `WellFormed`. -/
theorem reduce3DMToIMDCP_wellFormed (inst : ThreeDMInst) :
    WellFormed (reduce3DMToIMDCP inst) := by
  unfold reduce3DMToIMDCP WellFormed; split_ifs with hm0
  · dsimp only; refine ⟨fun a ha => by simp at ha; omega, by omega, by omega⟩
  · dsimp only; refine ⟨fun a ha => ?_, by omega, by dsimp only [macro3DMBase]; omega⟩
    have hlt := mem_joinWithSentinels_lt (5 * (linearize3DM inst).m + 2)
      (macro3DMBlocks (linearize3DM inst))
      (fun b hb => (macro3DMBlocks_props _ b hb).1) a ha
    rw [length_macro3DMBlocks] at hlt
    exact hlt

/-- Forward `3DM → IMDCP` construction: any `ThreeDMYes inst'` (`3 ≤ inst'.m`) admits an internal
macro scheme `C` of `macro3DMString inst'` with `wordCost 2 C = macro3DMBase inst' + 2 * inst'.m`
whose pointers all satisfy `p < 3 * inst'.m` (used by both `IMDCP` and `EMDCP` forward). -/
theorem exists_imdcp_of_threeDMYes {inst' : ThreeDMInst} (hm3 : 3 ≤ inst'.m)
    (hYes : ThreeDMYes inst') :
    ∃ C : List MacroSymbol, ∃ σ : ℕ → List MacroSymbol,
      IsOver (macro3DMAlpha inst') (macro3DMString inst').length C ∧
      (∀ p, Sum.inr p ∈ C → p < 3 * inst'.m) ∧
      wordCost 2 C = macro3DMBase inst' + 2 * inst'.m ∧
      (∀ p < (macro3DMString inst').length, σ p <:+: C) ∧
      ∃ k, DerivesIn σ C (macro3DMString inst') k := by
  classical
  rcases hYes with ⟨f, g, hf, hg, hmem⟩
  have hex : ∀ w : Fin inst'.m, ∃ j : Fin inst'.triples.length, inst'.triples[j.1] = (w, f w, g w) :=
    fun w => by rcases List.getElem_of_mem (hmem w) with ⟨idx, hlt, heq⟩; exact ⟨⟨idx, hlt⟩, heq⟩
  let idx : Fin inst'.m → Fin inst'.triples.length := fun w => Classical.choose (hex w)
  have hidx_val : ∀ w : Fin inst'.m, inst'.triples[(idx w).1] = (w, f w, g w) :=
    fun w => Classical.choose_spec (hex w)
  have hidx_inj : Function.Injective idx := fun w₁ w₂ heq =>
    congrArg Prod.fst ((hidx_val w₁).symm.trans ((congrArg (fun j : Fin inst'.triples.length =>
      inst'.triples[j.1]) heq).trans (hidx_val w₂)))
  let Midx : Finset (Fin inst'.triples.length) := Finset.univ.image idx
  have hMcard : Midx.card = inst'.m := by rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  let wBlocks : List (List MacroSymbol) :=
    (List.finRange inst'.m).flatMap fun w => List.replicate (macroReps inst'.m) [Sum.inr w.1]
  let xBlocks : List (List MacroSymbol) :=
    (List.finRange inst'.m).flatMap fun x => List.replicate (macroReps inst'.m) [Sum.inr (inst'.m + x.1)]
  let yBlocks : List (List MacroSymbol) :=
    (List.finRange inst'.m).flatMap fun y => List.replicate (macroReps inst'.m) [Sum.inr (2 * inst'.m + y.1)]
  let tBlock : Fin inst'.triples.length → List MacroSymbol := fun j =>
    let tr := inst'.triples[j.1]
    if j ∈ Midx then (mWordT inst'.m tr).map Sum.inl
    else [Sum.inr tr.1.1, Sum.inl (2 * inst'.m + tr.2.1.1), Sum.inr (2 * inst'.m + tr.2.2.1)]
  let tBlocks : List (List MacroSymbol) := (List.finRange inst'.triples.length).map tBlock
  let ws : List (List MacroSymbol) := wBlocks ++ xBlocks ++ yBlocks ++ tBlocks
  let C : List MacroSymbol := joinMacroWithSentinels (5 * inst'.m + 2) ws
  let σ : ℕ → List MacroSymbol := fun p =>
    if p < inst'.m then (mWordW inst'.m p).map Sum.inl
    else if p < 2 * inst'.m then (mWordX inst'.m (p - inst'.m)).map Sum.inl
    else if p < 3 * inst'.m then (mWordY inst'.m (p - 2 * inst'.m)).map Sum.inl
    else []
  have hL1 : wBlocks.length = inst'.m * macroReps inst'.m := length_finRange_flatMap_replicate _ _ _
  have hL2 : xBlocks.length = inst'.m * macroReps inst'.m := length_finRange_flatMap_replicate _ _ _
  have hL3 : yBlocks.length = inst'.m * macroReps inst'.m := length_finRange_flatMap_replicate _ _ _
  have hwsLen : ws.length = (macro3DMBlocks inst').length := by
    rw [length_macro3DMBlocks]; simp [ws, tBlocks, hL1, hL2, hL3]; ring
  have h3m_lt : 3 * inst'.m < (macro3DMString inst').length := by
    rw [length_macro3DMString]; unfold macroReps; nlinarith
  have hPtrLt : ∀ p, Sum.inr p ∈ C → p < 3 * inst'.m := fun p hp => by
    have hgen : ∀ {base L}, Sum.inr p ∈ joinMacroWithSentinels base L → ∃ u ∈ L, Sum.inr p ∈ u := by
      intro base L; induction L generalizing base with
      | nil => simp [joinMacroWithSentinels]
      | cons u _ ih =>
        intro h; simp only [joinMacroWithSentinels, List.mem_cons, List.mem_append] at h
        rcases h with h0 | hu | htail
        · cases h0
        · exact ⟨u, List.mem_cons_self, hu⟩
        · rcases ih htail with ⟨v, hv, hvp⟩; exact ⟨v, List.mem_cons_of_mem _ hv, hvp⟩
    rcases hgen hp with ⟨u, hu, hpu⟩
    simp only [ws, wBlocks, xBlocks, yBlocks, tBlocks, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_replicate, List.mem_map] at hu
    rcases hu with ((⟨w, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨y, _, rfl⟩) | ⟨j, rfl⟩
    · simp only [List.mem_singleton, Sum.inr.injEq] at hpu; have := w.2; omega
    · simp only [List.mem_singleton, Sum.inr.injEq] at hpu; have := x.2; omega
    · simp only [List.mem_singleton, Sum.inr.injEq] at hpu; have := y.2; omega
    · dsimp only [tBlock] at hpu; have := (inst'.triples[j.1]).1.2; have := (inst'.triples[j.1]).2.2.2
      split_ifs at hpu
      · rcases List.mem_map.mp hpu with ⟨_, _, hEq⟩; cases hEq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpu
        rcases hpu with h | h | h <;> cases h <;> omega
  have hOver : IsOver (macro3DMAlpha inst') (macro3DMString inst').length C := by
    apply isOver_joinMacroWithSentinels
    · intro u hu c hc; cases c with
      | inr p =>
        rcases List.getElem_of_mem hu with ⟨k, hk, rfl⟩
        have := hPtrLt p ((getElem_infix_joinMacroWithSentinels (5 * inst'.m + 2) ws ⟨k, hk⟩).subset hc)
        dsimp only [Sum.elim]; omega
      | inl a =>
        simp only [ws, wBlocks, xBlocks, yBlocks, tBlocks, List.mem_append, List.mem_flatMap,
          List.mem_finRange, true_and, List.mem_replicate, List.mem_map] at hu
        rcases hu with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨j, rfl⟩ <;>
          try exact (by simp at hc : False).elim
        dsimp only [tBlock] at hc; split_ifs at hc
        · rcases List.mem_map.mp hc with ⟨a', ha', hEq⟩; cases hEq
          have ha'' := (macro3DMBlocks_props inst' _
            (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.getElem_mem j.2, rfl⟩))).1 a ha'
          dsimp only [Sum.elim, macro3DMAlpha]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with h | h | h <;> cases h
          have := (inst'.triples[j.1]).2.1.2; dsimp only [Sum.elim, macro3DMAlpha]; omega
    · rw [hwsLen, length_macro3DMBlocks]; dsimp only [macro3DMAlpha]; omega
  have hCost : wordCost 2 C = macro3DMBase inst' + 2 * inst'.m := by
    rw [wordCost_joinMacroWithSentinels, hwsLen, length_macro3DMBlocks]
    simp only [ws, List.map_append, List.sum_append]
    have hRepCost : ∀ (fn : Fin inst'.m → ℕ),
        (((List.finRange inst'.m).flatMap fun a => List.replicate (macroReps inst'.m) [Sum.inr (fn a)]).map
          (wordCost 2)).sum = inst'.m * macroReps inst'.m * 2 := fun fn => by
      rw [sum_map_const _ _ 2 (fun _ hu => by
        rcases List.mem_flatMap.mp hu with ⟨_, _, ha⟩; rw [List.eq_of_mem_replicate ha]; simp [wordCost, symCost]),
        length_finRange_flatMap_replicate]
    have hT : (tBlocks.map (wordCost 2)).sum = 5 * inst'.triples.length + 2 * inst'.m := by
      rw [sum_map_eq_sum_fin]
      have h1 : ∑ i : Fin tBlocks.length, wordCost 2 tBlocks[i.1] =
          ∑ j : Fin inst'.triples.length, (5 + if j ∈ Midx then 2 else 0) :=
        Finset.sum_bij (fun i _ => ⟨i.1, by simpa [tBlocks] using i.2⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
          (fun j _ => ⟨⟨j.1, by simp [tBlocks]⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ => by
            simp only [tBlocks, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
            dsimp only [tBlock]; split_ifs <;> simp [mWordT, wordCost, symCost]
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, Nat.add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, smul_eq_mul, hMcard]; ring
    rw [hRepCost (fun w => w.1), hRepCost (fun x => inst'.m + x.1), hRepCost (fun y => 2 * inst'.m + y.1), hT]
    unfold macro3DMBase; ring
  set B := inst'.m * macroReps inst'.m
  have h2B : 2 * inst'.m * macroReps inst'.m = B + B := by dsimp only [B]; ring
  have h3B : 3 * inst'.m * macroReps inst'.m = B + B + B := by dsimp only [B]; ring
  have hT_in_C : ∀ w : Fin inst'.m, (mWordT inst'.m (w, f w, g w)).map Sum.inl <:+: C := fun w => by
    let j := idx w; have hjm : j ∈ Midx := Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
    have hj_idx : 3 * inst'.m * macroReps inst'.m + j.1 < ws.length := by rw [hwsLen, length_macro3DMBlocks]; omega
    have hget := getElem_infix_joinMacroWithSentinels (5 * inst'.m + 2) ws
      ⟨3 * inst'.m * macroReps inst'.m + j.1, hj_idx⟩
    have hpreLen : (wBlocks ++ xBlocks ++ yBlocks).length = 3 * inst'.m * macroReps inst'.m := by
      simp only [List.length_append, hL1, hL2, hL3]; ring
    have hwsEq : ws[3 * inst'.m * macroReps inst'.m + j.1]'hj_idx = (mWordT inst'.m (w, f w, g w)).map Sum.inl := by
      dsimp only [ws]; rw [List.getElem_append_right (by rw [hpreLen]; omega)]
      simp only [show 3 * inst'.m * macroReps inst'.m + j.1 - (wBlocks ++ xBlocks ++ yBlocks).length = j.1 by
        rw [hpreLen]; omega, tBlocks, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
      dsimp only [tBlock]; simp only [hjm, ↓reduceIte, j, hidx_val w]
    rwa [hwsEq] at hget
  have hσ_inf : ∀ p < (macro3DMString inst').length, σ p <:+: C := fun p _ => by
    dsimp only [σ]; split_ifs with h1 h2 h3
    · exact List.IsInfix.trans ⟨[], [2 * inst'.m + (f ⟨p, h1⟩).1, 5 * inst'.m + 1, 3 * inst'.m + 2 * (g ⟨p, h1⟩).1,
        3 * inst'.m + 2 * (g ⟨p, h1⟩).1 + 1].map Sum.inl, by simp [mWordW, mWordT]⟩ (hT_in_C ⟨p, h1⟩)
    · rcases hf.2 ⟨p - inst'.m, by omega⟩ with ⟨w, hw⟩
      exact List.IsInfix.trans ⟨[2 * w.1, 2 * w.1 + 1].map Sum.inl,
        [3 * inst'.m + 2 * (g w).1, 3 * inst'.m + 2 * (g w).1 + 1].map Sum.inl,
        by simp [mWordX, mWordT, hw]⟩ (hT_in_C w)
    · rcases hg.2 ⟨p - 2 * inst'.m, by omega⟩ with ⟨w, hw⟩
      exact List.IsInfix.trans ⟨[2 * w.1, 2 * w.1 + 1, 5 * inst'.m, 2 * inst'.m + (f w).1].map Sum.inl, [],
        by simp [mWordY, mWordT, hw]⟩ (hT_in_C w)
    · exact List.nil_infix
  have hσ_derW : ∀ w < inst'.m, DerivesIn σ [Sum.inr w] (mWordW inst'.m w) 1 := fun w hw => by
    have h0 : σ w = (mWordW inst'.m w).map Sum.inl := by simp [σ, hw]
    simpa [List.append_nil] using DerivesIn.inr (by rw [h0]; exact derivesIn_map_inl σ _) DerivesIn.nil
  have hσ_derX : ∀ x < inst'.m, DerivesIn σ [Sum.inr (inst'.m + x)] (mWordX inst'.m x) 1 := fun x hx => by
    have h0 : σ (inst'.m + x) = (mWordX inst'.m x).map Sum.inl := by dsimp [σ]; split_ifs <;> first | omega | simp
    simpa [List.append_nil] using DerivesIn.inr (by rw [h0]; exact derivesIn_map_inl σ _) DerivesIn.nil
  have hσ_derY : ∀ y < inst'.m, DerivesIn σ [Sum.inr (2 * inst'.m + y)] (mWordY inst'.m y) 1 := fun y hy => by
    have h0 : σ (2 * inst'.m + y) = (mWordY inst'.m y).map Sum.inl := by dsimp [σ]; split_ifs <;> first | omega | simp
    simpa [List.append_nil] using DerivesIn.inr (by rw [h0]; exact derivesIn_map_inl σ _) DerivesIn.nil
  have hder : ∃ k, DerivesIn σ C (macro3DMString inst') k := by
    apply derivesIn_joinMacroWithSentinels (5 * inst'.m + 2) ws (macro3DMBlocks inst') hwsLen; intro i
    have hreg := macro3DMBlocks_getElem_regions inst'
    have hRpos : 0 < macroReps inst'.m := by unfold macroReps; omega
    have hdm : ∀ k, (k / macroReps inst'.m) * macroReps inst'.m + k % macroReps inst'.m = k :=
      fun k => by rw [Nat.mul_comm]; exact Nat.div_add_mod k (macroReps inst'.m)
    have hi2 : i.1 < 3 * inst'.m * macroReps inst'.m + inst'.triples.length := by
      simpa only [length_macro3DMBlocks] using i.2
    have hiws : i.1 < ws.length := by rw [hwsLen]; exact i.2
    by_cases h1 : i.1 < B
    · have hw : i.1 / macroReps inst'.m < inst'.m := (Nat.div_lt_iff_lt_mul hRpos).mpr h1
      have hB := hreg.1 ⟨i.1 / macroReps inst'.m, hw⟩ ⟨i.1 % macroReps inst'.m, Nat.mod_lt _ hRpos⟩
      simp only [hdm] at hB
      have hW : ws[i.1]'hiws = [Sum.inr (i.1 / macroReps inst'.m)] := by
        dsimp only [ws]; rw [List.getElem_append_left (by simp [hL1, hL2, hL3]; omega),
          List.getElem_append_left (by simp [hL1, hL2]; omega), List.getElem_append_left (by rw [hL1]; exact h1)]
        simpa [hdm] using getElem_finRange_flatMap_replicate (fun w : Fin inst'.m => [Sum.inr w.1])
          ⟨i.1 / macroReps inst'.m, hw⟩ ⟨i.1 % macroReps inst'.m, Nat.mod_lt _ hRpos⟩
      rw [hB, hW]; exact ⟨1, hσ_derW _ hw⟩
    · by_cases h2 : i.1 < 2 * inst'.m * macroReps inst'.m
      · have hx : (i.1 - B) / macroReps inst'.m < inst'.m :=
          (Nat.div_lt_iff_lt_mul hRpos).mpr (by change i.1 - B < B; omega)
        have hidx : inst'.m * macroReps inst'.m + ((i.1 - B) / macroReps inst'.m) * macroReps inst'.m +
            (i.1 - B) % macroReps inst'.m = i.1 := by change B + _ + _ = i.1; rw [Nat.add_assoc, hdm]; omega
        have hB := hreg.2.1 ⟨(i.1 - B) / macroReps inst'.m, hx⟩ ⟨(i.1 - B) % macroReps inst'.m, Nat.mod_lt _ hRpos⟩
        simp only [hidx] at hB
        have hW : ws[i.1]'hiws = [Sum.inr (inst'.m + (i.1 - B) / macroReps inst'.m)] := by
          dsimp only [ws]; rw [List.getElem_append_left (by simp [hL1, hL2, hL3]; omega),
            List.getElem_append_left (by simp [hL1, hL2]; omega), List.getElem_append_right (by rw [hL1]; omega)]
          simpa [hL1, B, hdm] using
            getElem_finRange_flatMap_replicate (fun x : Fin inst'.m => [Sum.inr (inst'.m + x.1)])
            ⟨(i.1 - B) / macroReps inst'.m, hx⟩ ⟨(i.1 - B) % macroReps inst'.m, Nat.mod_lt _ hRpos⟩
        rw [hB, hW]; exact ⟨1, hσ_derX _ hx⟩
      · by_cases h3 : i.1 < 3 * inst'.m * macroReps inst'.m
        · have hy : (i.1 - (B + B)) / macroReps inst'.m < inst'.m :=
            (Nat.div_lt_iff_lt_mul hRpos).mpr (by change i.1 - (B + B) < B; omega)
          have hidx : 2 * inst'.m * macroReps inst'.m + ((i.1 - (B + B)) / macroReps inst'.m) * macroReps inst'.m +
              (i.1 - (B + B)) % macroReps inst'.m = i.1 := by rw [h2B, Nat.add_assoc, hdm]; omega
          have hB := hreg.2.2.1 ⟨(i.1 - (B + B)) / macroReps inst'.m, hy⟩
            ⟨(i.1 - (B + B)) % macroReps inst'.m, Nat.mod_lt _ hRpos⟩; simp only [hidx] at hB
          have hW : ws[i.1]'hiws = [Sum.inr (2 * inst'.m + (i.1 - (B + B)) / macroReps inst'.m)] := by
            dsimp only [ws]; rw [List.getElem_append_left (by simp [hL1, hL2, hL3]; omega),
              List.getElem_append_right (by simp [hL1, hL2]; rw [← h2B]; omega)]
            simpa [List.length_append, hL1, hL2, B, hdm] using getElem_finRange_flatMap_replicate
              (fun y : Fin inst'.m => [Sum.inr (2 * inst'.m + y.1)])
              ⟨(i.1 - (B + B)) / macroReps inst'.m, hy⟩ ⟨(i.1 - (B + B)) % macroReps inst'.m, Nat.mod_lt _ hRpos⟩
          rw [hB, hW]; exact ⟨1, hσ_derY _ hy⟩
        · have hj : i.1 - 3 * inst'.m * macroReps inst'.m < inst'.triples.length := by omega
          have hB := hreg.2.2.2 ⟨i.1 - 3 * inst'.m * macroReps inst'.m, hj⟩
          simp only [show 3 * inst'.m * macroReps inst'.m + (i.1 - 3 * inst'.m * macroReps inst'.m) = i.1 by omega]
            at hB
          have hW : ws[i.1]'hiws = tBlock ⟨i.1 - 3 * inst'.m * macroReps inst'.m, hj⟩ := by
            dsimp only [ws]; rw [List.getElem_append_right (by simp [hL1, hL2, hL3]; omega)]
            simp only [show i.1 - (wBlocks ++ xBlocks ++ yBlocks).length = i.1 - 3 * inst'.m * macroReps inst'.m by
              simp [hL1, hL2, hL3]; omega, tBlocks, List.getElem_map, List.getElem_finRange]; rfl
          rw [hB, hW]; dsimp only [tBlock]; split_ifs
          · exact ⟨0, derivesIn_map_inl σ _⟩
          · set tr := inst'.triples[i.1 - 3 * inst'.m * macroReps inst'.m]
            refine ⟨2, ?_⟩
            simpa [mWordT, mWordW, mWordY, List.append_assoc] using derivesIn_append (hσ_derW tr.1.1 tr.1.2)
              (derivesIn_append (DerivesIn.inl DerivesIn.nil (a := 2 * inst'.m + tr.2.1.1))
                (hσ_derY tr.2.2.1 tr.2.2.2))
  exact ⟨C, σ, hOver, hPtrLt, hCost, hσ_inf, hder⟩

/-- Forward direction of `3DM → IMDCP`: every YES-instance of `3DM` maps to a feasible `IMDCP`
instance. -/
theorem reduce3DMToIMDCP_forward {inst : ThreeDMInst} (hYes : ThreeDMYes inst) :
    InternalMacroDataCompressionFeasible (reduce3DMToIMDCP inst) := by
  unfold reduce3DMToIMDCP
  split_ifs with hm0
  · refine ⟨[Sum.inl 0], fun c hc => by simp at hc; subst hc; simp, by simp [pointerCount],
      fun _ => [], fun _ _ => List.nil_infix, Relation.ReflTransGen.refl⟩
  · have hYes' : ThreeDMYes (linearize3DM inst) := (threeDMYes_linearize3DM_iff inst).mp hYes
    have hm3 : 3 ≤ (linearize3DM inst).m := by rw [linearize3DM_m]; omega
    rcases exists_imdcp_of_threeDMYes hm3 hYes' with ⟨C, σ, hOver, _, hCost, hσ, k, hder⟩
    refine ⟨C, hOver, ?_, σ, hσ, reflTransGen_replaceStep_iff_derivesIn.mpr ⟨k, hder⟩⟩
    rw [← wordCost_eq_length_add (by decide : 1 ≤ 2) C, hCost]

/-- Shared pigeonhole helper (used by both `IMDCP` and `EMDCP` backward proofs): if the total
excess flank coins across `ws` is `< macroReps inst'.m`, then EVERY element word `M_w`, `M_x`,
`M_y` is realized by some single-pointer block `[Sum.inr p]` in `ws`. -/
theorem pigeonhole_elem_ptrs_of_extra_lt (inst' : ThreeDMInst) {σ : ℕ → List MacroSymbol}
    {τ : ℕ → List ℕ} (hτ : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp)
    {ws : List (List MacroSymbol)} (hwsLen : ws.length = (macro3DMBlocks inst').length)
    (hwsDer : ∀ i : Fin (macro3DMBlocks inst').length,
      ∃ ki, DerivesIn σ (ws[i.1]'(by omega)) (macro3DMBlocks inst')[i.1] ki)
    (hwsElem : ∀ w ∈ ws, ∀ p, Sum.inr p ∈ w → IsElemWord inst'.m (τ p))
    (hExtraLt : ∑ i : Fin (macro3DMBlocks inst').length,
      blockExtraCoin inst'.m τ (macro3DMBlocks inst')[i.1] (ws[i.1]'(by omega)) < macroReps inst'.m) :
    (∀ w : Fin inst'.m, ∃ i : Fin (macro3DMBlocks inst').length,
      ∃ p, ws[i.1]'(by omega) = [Sum.inr p] ∧ τ p = mWordW inst'.m w.1) ∧
    (∀ x : Fin inst'.m, ∃ i : Fin (macro3DMBlocks inst').length,
      ∃ p, ws[i.1]'(by omega) = [Sum.inr p] ∧ τ p = mWordX inst'.m x.1) ∧
    (∀ y : Fin inst'.m, ∃ i : Fin (macro3DMBlocks inst').length,
      ∃ p, ws[i.1]'(by omega) = [Sum.inr p] ∧ τ p = mWordY inst'.m y.1) := by
  classical
  have hreg := macro3DMBlocks_getElem_regions inst'
  have hPigeon : ∀ (fn : Fin (macroReps inst'.m) → Fin (macro3DMBlocks inst').length),
      Function.Injective fn →
      ∃ r : Fin (macroReps inst'.m),
        blockExtraCoin inst'.m τ (macro3DMBlocks inst')[(fn r).1] (ws[(fn r).1]'(by omega)) = 0 := fun fn hinj => by
    by_contra hpos; push Not at hpos
    have hsum_ge : macroReps inst'.m ≤ ∑ r : Fin (macroReps inst'.m),
        blockExtraCoin inst'.m τ (macro3DMBlocks inst')[(fn r).1] (ws[(fn r).1]'(by omega)) :=
      calc macroReps inst'.m = ∑ _r : Fin (macroReps inst'.m), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun r _ => Nat.pos_of_ne_zero (hpos r)
    have hsum_le : ∑ r : Fin (macroReps inst'.m),
        blockExtraCoin inst'.m τ (macro3DMBlocks inst')[(fn r).1] (ws[(fn r).1]'(by omega)) ≤
        ∑ i : Fin (macro3DMBlocks inst').length,
          blockExtraCoin inst'.m τ (macro3DMBlocks inst')[i.1] (ws[i.1]'(by omega)) := by
      rw [← Finset.sum_image (f := fun i : Fin (macro3DMBlocks inst').length =>
          blockExtraCoin inst'.m τ (macro3DMBlocks inst')[i.1] (ws[i.1]'(by omega))) (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  refine ⟨fun w => ?_, fun x => ?_, fun y => ?_⟩
  · let fn : Fin (macroReps inst'.m) → Fin (macro3DMBlocks inst').length := fun r =>
      ⟨w.1 * macroReps inst'.m + r.1, by rw [length_macro3DMBlocks]; nlinarith [w.2, r.2]⟩
    rcases hPigeon fn (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fn] at this; omega)) with ⟨r, hr0⟩
    rcases hwsDer (fn r) with ⟨_, hdi⟩; dsimp only [fn] at hdi hr0; rw [hreg.1 w r] at hdi hr0
    rcases elem_len3_cases hτ rfl (hwsElem _ (List.getElem_mem _)) hdi with ⟨p, hwEq, hτp⟩ | hwEq
    · exact ⟨fn r, p, hwEq, hτp⟩
    · have := w.2; have hnotX : ¬ ∃ x < inst'.m, mWordW inst'.m w.1 = mWordX inst'.m x := by
        rintro ⟨x, _, hEq⟩; have h0 := congrArg List.head? hEq; simp [mWordW, mWordX] at h0; omega
      rw [hwEq, blockExtraCoin] at hr0; simp only [hnotX, ↓reduceIte] at hr0
      simp [mWordW, zCoinSum, zCoin, show 2 * w.1 ≠ 5 * inst'.m by omega,
        show 2 * w.1 ≠ 5 * inst'.m + 1 by omega, show 2 * w.1 + 1 ≠ 5 * inst'.m by omega] at hr0
  · let fn : Fin (macroReps inst'.m) → Fin (macro3DMBlocks inst').length := fun r =>
      ⟨inst'.m * macroReps inst'.m + x.1 * macroReps inst'.m + r.1,
        by rw [length_macro3DMBlocks]; nlinarith [x.2, r.2]⟩
    rcases hPigeon fn (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fn] at this; omega)) with ⟨r, hr0⟩
    rcases hwsDer (fn r) with ⟨_, hdi⟩; dsimp only [fn] at hdi hr0; rw [hreg.2.1 x r] at hdi hr0
    rcases elem_len3_cases hτ rfl (hwsElem _ (List.getElem_mem _)) hdi with ⟨p, hwEq, hτp⟩ | hwEq
    · exact ⟨fn r, p, hwEq, hτp⟩
    · have := x.2; have hisX : ∃ x' < inst'.m, mWordX inst'.m x.1 = mWordX inst'.m x' := ⟨x.1, x.2, rfl⟩
      rw [hwEq, blockExtraCoin] at hr0; simp only [hisX, ↓reduceIte] at hr0
      simp [mWordX, zCoinSum, zCoin, show 2 * inst'.m + x.1 ≠ 5 * inst'.m by omega,
        show 2 * inst'.m + x.1 ≠ 5 * inst'.m + 1 by omega] at hr0
  · let fn : Fin (macroReps inst'.m) → Fin (macro3DMBlocks inst').length := fun r =>
      ⟨2 * inst'.m * macroReps inst'.m + y.1 * macroReps inst'.m + r.1,
        by rw [length_macro3DMBlocks]; nlinarith [y.2, r.2]⟩
    rcases hPigeon fn (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp [fn] at this; omega)) with ⟨r, hr0⟩
    rcases hwsDer (fn r) with ⟨_, hdi⟩; dsimp only [fn] at hdi hr0; rw [hreg.2.2.1 y r] at hdi hr0
    rcases elem_len3_cases hτ rfl (hwsElem _ (List.getElem_mem _)) hdi with ⟨p, hwEq, hτp⟩ | hwEq
    · exact ⟨fn r, p, hwEq, hτp⟩
    · have := y.2; have hnotX : ¬ ∃ x < inst'.m, mWordY inst'.m y.1 = mWordX inst'.m x := by
        rintro ⟨x, _, hEq⟩; have h0 := congrArg List.head? hEq; simp [mWordY, mWordX] at h0
      rw [hwEq, blockExtraCoin] at hr0; simp only [hnotX, ↓reduceIte] at hr0
      simp [mWordY, zCoinSum, zCoin, show 3 * inst'.m + 2 * y.1 ≠ 5 * inst'.m by omega,
        show 3 * inst'.m + 2 * y.1 ≠ 5 * inst'.m + 1 by omega,
        show 3 * inst'.m + 2 * y.1 + 1 ≠ 5 * inst'.m by omega] at hr0

/-- Core `IMDCP` matching extraction: if an element-pointer block decomposition `ws` of
`macro3DMString inst'` has total `blockExtraCoin ≤ 2 * inst'.m` and contains literal copies of
all `3 * inst'.m` element words `M_w`, `M_x`, `M_y`, then `ThreeDMYes inst'`. -/
theorem threeDMYes_of_macro3DM_block_lits (inst' : ThreeDMInst) {σ : ℕ → List MacroSymbol}
    {τ : ℕ → List ℕ} (hτ : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp)
    {ws : List (List MacroSymbol)} (hwsLen : ws.length = (macro3DMBlocks inst').length)
    (hwsDer : ∀ i : Fin (macro3DMBlocks inst').length,
      ∃ ki, DerivesIn σ (ws[i.1]'(by omega)) (macro3DMBlocks inst')[i.1] ki)
    (hwsElem : ∀ w ∈ ws, ∀ p, Sum.inr p ∈ w → IsElemWord inst'.m (τ p))
    (hExtraLe : ∑ i : Fin (macro3DMBlocks inst').length,
      blockExtraCoin inst'.m τ (macro3DMBlocks inst')[i.1] (ws[i.1]'(by omega)) ≤ 2 * inst'.m)
    (hLitW : ∀ w : Fin inst'.m, ∃ i : Fin (macro3DMBlocks inst').length,
      (mWordW inst'.m w.1).map Sum.inl <:+: ws[i.1]'(by omega))
    (hLitX : ∀ x : Fin inst'.m, ∃ i : Fin (macro3DMBlocks inst').length,
      (mWordX inst'.m x.1).map Sum.inl <:+: ws[i.1]'(by omega))
    (hLitY : ∀ y : Fin inst'.m, ∃ i : Fin (macro3DMBlocks inst').length,
      (mWordY inst'.m y.1).map Sum.inl <:+: ws[i.1]'(by omega)) :
    ThreeDMYes inst' := by
  classical
  let iW : Fin inst'.m → Fin (macro3DMBlocks inst').length := fun w => Classical.choose (hLitW w)
  let iX : Fin inst'.m → Fin (macro3DMBlocks inst').length := fun x => Classical.choose (hLitX x)
  let iY : Fin inst'.m → Fin (macro3DMBlocks inst').length := fun y => Classical.choose (hLitY y)
  have hiW : ∀ w, (mWordW inst'.m w.1).map Sum.inl <:+: ws[(iW w).1]'(by omega) :=
    fun w => Classical.choose_spec (hLitW w)
  have hiX : ∀ x, (mWordX inst'.m x.1).map Sum.inl <:+: ws[(iX x).1]'(by omega) :=
    fun x => Classical.choose_spec (hLitX x)
  have hiY : ∀ y, (mWordY inst'.m y.1).map Sum.inl <:+: ws[(iY y).1]'(by omega) :=
    fun y => Classical.choose_spec (hLitY y)
  have hMem_bs : ∀ (i : Fin (macro3DMBlocks inst').length) (a : ℕ),
      Sum.inl a ∈ ws[i.1]'(by omega) → a ∈ (macro3DMBlocks inst')[i.1] := fun i a ha => by
    rcases hwsDer i with ⟨_, hdi⟩; exact derivesIn_inl_mem hdi ha
  have hBlockChar : ∀ {i : Fin (macro3DMBlocks inst').length} {a₁ a₂},
      a₁ ∈ (macro3DMBlocks inst')[i.1] → a₂ ∈ (macro3DMBlocks inst')[i.1] →
      ((a₁ < 2 * inst'.m ∧ a₂ < 2 * inst'.m) → a₁ / 2 = a₂ / 2) ∧
      ((2 * inst'.m ≤ a₁ ∧ a₁ < 3 * inst'.m ∧ 2 * inst'.m ≤ a₂ ∧ a₂ < 3 * inst'.m) → a₁ = a₂) ∧
      ((3 * inst'.m ≤ a₁ ∧ a₁ < 5 * inst'.m ∧ 3 * inst'.m ≤ a₂ ∧ a₂ < 5 * inst'.m) →
        (a₁ - 3 * inst'.m) / 2 = (a₂ - 3 * inst'.m) / 2) := fun {i a₁ a₂} h1 h2 => by
    let blk := (macro3DMBlocks inst')[i.1]
    have hmem : blk ∈ macro3DMBlocks inst' := List.getElem_mem i.2
    simp only [macro3DMBlocks, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_replicate, List.mem_map] at hmem
    change a₁ ∈ blk at h1; change a₂ ∈ blk at h2
    rcases hmem with ((⟨w, _, hb⟩ | ⟨x, _, hb⟩) | ⟨y, _, hb⟩) | ⟨tr, _, hb⟩
    · rw [hb] at h1 h2; simp [mWordW] at h1 h2; exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · rw [hb] at h1 h2; simp [mWordX] at h1 h2; exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · rw [hb] at h1 h2; simp [mWordY] at h1 h2; exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have := tr.1.2; have := tr.2.1.2; have := tr.2.2.2; rw [← hb] at h1 h2
      simp only [mWordT, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      refine ⟨fun ⟨_, _⟩ => ?_, fun ⟨_, _, _, _⟩ => ?_, fun ⟨_, _, _, _⟩ => ?_⟩ <;>
        (rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have hiW_inj : Function.Injective iW := fun w1 w2 hEq => Fin.ext (by
    have h1 := hMem_bs (iW w1) (2 * w1.1) ((hiW w1).subset (by simp [mWordW]))
    have h2 := hEq ▸ hMem_bs (iW w2) (2 * w2.1) ((hiW w2).subset (by simp [mWordW]))
    have := (hBlockChar h1 h2).1 ⟨by omega, by omega⟩; omega)
  have hiX_inj : Function.Injective iX := fun x1 x2 hEq => Fin.ext (by
    have h1 := hMem_bs (iX x1) (2 * inst'.m + x1.1) ((hiX x1).subset (by simp [mWordX]))
    have h2 := hEq ▸ hMem_bs (iX x2) (2 * inst'.m + x2.1) ((hiX x2).subset (by simp [mWordX]))
    have := (hBlockChar h1 h2).2.1 ⟨by omega, by omega, by omega, by omega⟩; omega)
  have hiY_inj : Function.Injective iY := fun y1 y2 hEq => Fin.ext (by
    have h1 := hMem_bs (iY y1) (3 * inst'.m + 2 * y1.1) ((hiY y1).subset (by simp [mWordY]))
    have h2 := hEq ▸ hMem_bs (iY y2) (3 * inst'.m + 2 * y2.1) ((hiY y2).subset (by simp [mWordY]))
    have := (hBlockChar h1 h2).2.2 ⟨by omega, by omega, by omega, by omega⟩; omega)
  let isMx : Fin (macro3DMBlocks inst').length → Prop :=
    fun i => ∃ x < inst'.m, (macro3DMBlocks inst')[i.1] = mWordX inst'.m x
  let hasZL : Fin (macro3DMBlocks inst').length → ℕ :=
    fun i => if Sum.inl (5 * inst'.m) ∈ ws[i.1]'(by omega) ∧ ¬ isMx i then 1 else 0
  let hasZR : Fin (macro3DMBlocks inst').length → ℕ :=
    fun i => if Sum.inl (5 * inst'.m + 1) ∈ ws[i.1]'(by omega) ∧ ¬ isMx i then 1 else 0
  let isLitMx : Fin (macro3DMBlocks inst').length → ℕ :=
    fun i => if isMx i ∧ Sum.inl (5 * inst'.m) ∈ ws[i.1]'(by omega) then 1 else 0
  have hzCoin_one : ∀ (u : List MacroSymbol) (a : ℕ), (a = 5 * inst'.m ∨ a = 5 * inst'.m + 1) →
      Sum.inl a ∈ u → 1 ≤ zCoinSum inst'.m τ u := fun u a ha hmem => by
    rcases List.append_of_mem hmem with ⟨_, _, rfl⟩; rw [zCoinSum_append]; simp [zCoinSum, zCoin, ha]; omega
  have hzCoin_two : ∀ u : List MacroSymbol, Sum.inl (5 * inst'.m) ∈ u →
      Sum.inl (5 * inst'.m + 1) ∈ u → 2 ≤ zCoinSum inst'.m τ u := by
    intro u hL hR; induction u with
    | nil => cases hL
    | cons c u' ih =>
      change 2 ≤ zCoin inst'.m τ c + zCoinSum inst'.m τ u'
      rcases List.mem_cons.mp hL with rfl | hL' <;> rcases List.mem_cons.mp hR with hEq | hR'
      · simp at hEq
      · have := hzCoin_one u' (5 * inst'.m + 1) (Or.inr rfl) hR'; simp [zCoin] at *; omega
      · subst hEq; have := hzCoin_one u' (5 * inst'.m) (Or.inl rfl) hL'; simp [zCoin] at *; omega
      · have := ih hL' hR'; omega
  have hpt_le : ∀ i : Fin (macro3DMBlocks inst').length,
      hasZL i + hasZR i + isLitMx i ≤
        blockExtraCoin inst'.m τ (macro3DMBlocks inst')[i.1] (ws[i.1]'(by omega)) := fun i => by
    dsimp only [hasZL, hasZR, isLitMx, blockExtraCoin]
    by_cases hmx : isMx i
    · have hmx' : ∃ x < inst'.m, (macro3DMBlocks inst')[i.1] = mWordX inst'.m x := hmx
      simp only [hmx, hmx', not_true_eq_false, and_false, true_and, ↓reduceIte, Nat.zero_add]
      split_ifs with hL
      · rcases hmx' with ⟨x, hx, hX⟩; rcases hwsDer i with ⟨_, hdi⟩; rw [hX] at hdi
        rcases elem_len3_cases hτ rfl (hwsElem _ (List.getElem_mem _)) hdi with ⟨_, hwEq, _⟩ | hwEq
        · rw [hwEq] at hL; simp at hL
        · rw [hwEq]; simp [mWordX, zCoinSum, zCoin, show 2 * inst'.m + x ≠ 5 * inst'.m by omega,
            show 2 * inst'.m + x ≠ 5 * inst'.m + 1 by omega]
      · omega
    · have hmx' : ¬ ∃ x < inst'.m, (macro3DMBlocks inst')[i.1] = mWordX inst'.m x := hmx
      simp only [hmx, hmx', not_false_eq_true, and_true, false_and, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
      by_cases hL : Sum.inl (5 * inst'.m) ∈ ws[i.1]'(by omega) <;>
        by_cases hR : Sum.inl (5 * inst'.m + 1) ∈ ws[i.1]'(by omega) <;> simp only [hL, hR, ↓reduceIte]
      · exact hzCoin_two _ hL hR
      · simp only [Nat.add_zero]; exact hzCoin_one _ (5 * inst'.m) (Or.inl rfl) hL
      · simp only [Nat.zero_add]; exact hzCoin_one _ (5 * inst'.m + 1) (Or.inr rfl) hR
      · simp only [Nat.zero_add]; exact Nat.zero_le _
  have hiW_hasZL : ∀ w : Fin inst'.m, hasZL (iW w) = 1 := fun w => by
    have hL : Sum.inl (5 * inst'.m) ∈ ws[(iW w).1]'(by omega) := (hiW w).subset (by simp [mWordW])
    have hnot : ¬ isMx (iW w) := fun ⟨_, _, hX⟩ => by
      have h2w := hMem_bs (iW w) (2 * w.1) ((hiW w).subset (by simp [mWordW]))
      rw [hX] at h2w; simp [mWordX] at h2w; have := w.2; omega
    simp [hasZL, hL, hnot]
  have hiY_hasZR : ∀ y : Fin inst'.m, hasZR (iY y) = 1 := fun y => by
    have hR : Sum.inl (5 * inst'.m + 1) ∈ ws[(iY y).1]'(by omega) := (hiY y).subset (by simp [mWordY])
    have hnot : ¬ isMx (iY y) := fun ⟨_, _, hX⟩ => by
      have h2y := hMem_bs (iY y) (3 * inst'.m + 2 * y.1) ((hiY y).subset (by simp [mWordY]))
      rw [hX] at h2y; simp [mWordX] at h2y; have := y.2; omega
    simp [hasZR, hR, hnot]
  have hGeImg : ∀ (fn : Fin inst'.m → Fin (macro3DMBlocks inst').length) (g : Fin (macro3DMBlocks inst').length → ℕ),
      Function.Injective fn → (∀ a, g (fn a) = 1) → inst'.m ≤ ∑ i, g i := fun fn g hinj h1 => by
    have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image fn) (f := g) (fun _ => Nat.zero_le _)
    rwa [Finset.sum_congr (g := fun _ => 1) rfl
        (fun i hi => by rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩; exact h1 a),
      Finset.sum_const, smul_eq_mul, Nat.mul_one, Finset.card_image_of_injective _ hinj, Finset.card_fin] at hle
  have hZL_ge := hGeImg iW hasZL hiW_inj hiW_hasZL; have hZR_ge := hGeImg iY hasZR hiY_inj hiY_hasZR
  have hSumTot : (∑ i, hasZL i) + (∑ i, hasZR i) + (∑ i, isLitMx i) ≤ 2 * inst'.m := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun i _ => hpt_le i).trans hExtraLe
  have hZL_eq : ∑ i, hasZL i = inst'.m := by omega
  have hZR_eq : ∑ i, hasZR i = inst'.m := by omega
  have hMx_zero : ∑ i, isLitMx i = 0 := by omega
  have hEqImg : ∀ (fn : Fin inst'.m → Fin (macro3DMBlocks inst').length) (g : Fin (macro3DMBlocks inst').length → ℕ),
      Function.Injective fn → (∀ a, g (fn a) = 1) → (∀ i, g i = 0 ∨ g i = 1) → ∑ i, g i = inst'.m →
      Finset.univ.filter (fun i => g i = 1) = Finset.univ.image fn := fun fn g hinj h1 h01 hsum => by
    refine (Finset.eq_of_subset_of_card_le (fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 a⟩) ?_).symm
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, Finset.card_filter]
    have : ∑ i : Fin (macro3DMBlocks inst').length, (if g i = 1 then 1 else 0) = ∑ i, g i :=
      Finset.sum_congr rfl fun i _ => by rcases h01 i with h | h <;> simp [h]
    omega
  have hZL_filter := hEqImg iW hasZL hiW_inj hiW_hasZL (fun i => by dsimp [hasZL]; split_ifs <;> simp) hZL_eq
  have hZR_filter := hEqImg iY hasZR hiY_inj hiY_hasZR (fun i => by dsimp [hasZR]; split_ifs <;> simp) hZR_eq
  have hMatchX : ∀ x : Fin inst'.m,
      ∃ w y : Fin inst'.m, iX x = iW w ∧ iX x = iY y ∧ (w, x, y) ∈ inst'.triples := fun x => by
    have hL : Sum.inl (5 * inst'.m) ∈ ws[(iX x).1]'(by omega) := (hiX x).subset (by simp [mWordX])
    have hR : Sum.inl (5 * inst'.m + 1) ∈ ws[(iX x).1]'(by omega) := (hiX x).subset (by simp [mWordX])
    have hMx0 : isLitMx (iX x) = 0 := (Finset.sum_eq_zero_iff.mp hMx_zero) (iX x) (Finset.mem_univ _)
    have hnotMx : ¬ isMx (iX x) := fun hmx => by simp [isLitMx, hmx, hL] at hMx0
    have hmL : iX x ∈ Finset.univ.image iW := hZL_filter ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp only [hasZL, hL, hnotMx, not_false_eq_true, and_self, ↓reduceIte]⟩
    have hmR : iX x ∈ Finset.univ.image iY := hZR_filter ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp only [hasZR, hR, hnotMx, not_false_eq_true, and_self, ↓reduceIte]⟩
    rcases Finset.mem_image.mp hmL with ⟨w, _, hwEq⟩
    rcases Finset.mem_image.mp hmR with ⟨y, _, hyEq⟩
    have h2w := hMem_bs (iX x) (2 * w.1) (hwEq ▸ (hiW w).subset (by simp [mWordW]))
    have h2x := hMem_bs (iX x) (2 * inst'.m + x.1) ((hiX x).subset (by simp [mWordX]))
    have h2y := hMem_bs (iX x) (3 * inst'.m + 2 * y.1) (hyEq ▸ (hiY y).subset (by simp [mWordY]))
    let blk := (macro3DMBlocks inst')[(iX x).1]
    have hmem : blk ∈ macro3DMBlocks inst' := List.getElem_mem (iX x).2
    simp only [macro3DMBlocks, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_replicate, List.mem_map] at hmem
    change 2 * w.1 ∈ blk at h2w; change 2 * inst'.m + x.1 ∈ blk at h2x; change 3 * inst'.m + 2 * y.1 ∈ blk at h2y
    rcases hmem with ((⟨_, _, hb⟩ | ⟨x0, _, hb⟩) | ⟨_, _, hb⟩) | ⟨tr, htr, hb⟩
    · rw [hb] at h2x; simp [mWordW] at h2x; omega
    · exact absurd ⟨x0.1, x0.2, hb⟩ hnotMx
    · rw [hb] at h2x; simp [mWordY] at h2x; omega
    · have := tr.1.2; have := tr.2.1.2; have := tr.2.2.2; rw [← hb] at h2w h2x h2y
      simp only [mWordT, List.mem_cons, List.not_mem_nil, or_false] at h2w h2x h2y
      have hwEq' : w.1 = tr.1.1 := by rcases h2w with h | h | h | h | h | h | h <;> omega
      have hxEq' : x.1 = tr.2.1.1 := by rcases h2x with h | h | h | h | h | h | h <;> omega
      have hyEq' : y.1 = tr.2.2.1 := by rcases h2y with h | h | h | h | h | h | h <;> omega
      exact ⟨w, y, hwEq.symm, hyEq.symm,
        (show (w, x, y) = tr from Prod.ext (Fin.ext hwEq') (Prod.ext (Fin.ext hxEq') (Fin.ext hyEq'))) ▸ htr⟩
  let wOf : Fin inst'.m → Fin inst'.m := fun x => Classical.choose (hMatchX x)
  let yOf : Fin inst'.m → Fin inst'.m := fun x => Classical.choose (Classical.choose_spec (hMatchX x))
  have hSpec : ∀ x, iX x = iW (wOf x) ∧ iX x = iY (yOf x) ∧ (wOf x, x, yOf x) ∈ inst'.triples :=
    fun x => Classical.choose_spec (Classical.choose_spec (hMatchX x))
  have hwOf_bij : Function.Bijective wOf := fin_bijective_of_injective fun x1 x2 hEq =>
    hiX_inj ((hSpec x1).1.trans ((congrArg iW hEq).trans (hSpec x2).1.symm))
  have hyOf_bij : Function.Bijective yOf := fin_bijective_of_injective fun x1 x2 hEq =>
    hiX_inj ((hSpec x1).2.1.trans ((congrArg iY hEq).trans (hSpec x2).2.1.symm))
  let f : Fin inst'.m → Fin inst'.m := fun w => Classical.choose (hwOf_bij.2 w)
  have hf_val : ∀ w, wOf (f w) = w := fun w => Classical.choose_spec (hwOf_bij.2 w)
  exact ⟨f, fun w => yOf (f w), fin_bijective_of_injective fun w1 w2 hEq => by rw [← hf_val w1, ← hf_val w2, hEq],
    hyOf_bij.comp (fin_bijective_of_injective fun w1 w2 hEq => by rw [← hf_val w1, ← hf_val w2, hEq]),
    fun w => by have h := (hSpec (f w)).2.2; rwa [hf_val w] at h⟩

/-- Any word `v` of length `≥ 3` occurring twice disjointly inside `macro3DMString inst'` (for
linearized `inst'`) is an element word (`mWordW`, `mWordX`, or `mWordY`). -/
private theorem macro3DM_two_occ_isElem {inst' : ThreeDMInst} (hlin : IsLinear3DM inst')
    {v : List ℕ} (hv3 : 3 ≤ v.length)
    (htwo : ∃ x y z : List ℕ, x ++ v ++ y ++ v ++ z = macro3DMString inst') :
    IsElemWord inst'.m v := by
  rcases htwo with ⟨x, y, z, htwo⟩
  have hlt_v : ∀ a ∈ v, a < 5 * inst'.m + 2 := by
    intro a ha; by_contra hge
    have hcnt2 : 2 ≤ (macro3DMString inst').count a := by
      rw [← htwo, List.count_append, List.count_append, List.count_append, List.count_append]
      have hpos : 0 < v.count a := List.count_pos_iff.mpr ha; omega
    have hcs := count_sent_joinWithSentinels (5 * inst'.m + 2) (macro3DMBlocks inst')
      (fun b hb => (macro3DMBlocks_props inst' b hb).1)
    by_cases hle : a ≤ 5 * inst'.m + 2 + (macro3DMBlocks inst').length
    · have h1 := hcs.1 (a - (5 * inst'.m + 2)) (by omega)
      rw [show 5 * inst'.m + 2 + (a - (5 * inst'.m + 2)) = a from by omega] at h1
      change (macro3DMString inst').count a = 1 at h1; omega
    · have h0 := hcs.2 a (by omega); change (macro3DMString inst').count a = 0 at h0; omega
  rcases two_occ_distinct_blocks (5 * inst'.m + 2) (macro3DMBlocks inst') (macro3DMBlocks_props inst')
      (List.ne_nil_of_length_pos (by omega)) hlt_v htwo with ⟨i₁, i₂, hneI, hi₁, hi₂⟩
  exact macro3DM_repeated_len_ge3 hlin hv3 hneI hi₁ hi₂

/-- Any length-`3` target `u` derived by a pointer `p0 < sLen` over a dictionary `D₁` whose
pointers all derive length `≥ 3` words must appear literally as `u.map Sum.inl <:+: D₁`. -/
private theorem literal_triple_in_D_of_used_ptr {sLen : ℕ} {D₁ : List MacroSymbol}
    {σ₁ : ℕ → List MacroSymbol} {τ₁ : ℕ → List ℕ}
    (hσ₁ : ∀ p < sLen, σ₁ p <:+: D₁)
    (hτ₁ : ∀ p tp kp, DerivesIn σ₁ (σ₁ p) tp kp → τ₁ p = tp)
    (hPtrInD1 : ∀ p, Sum.inr p ∈ D₁ → p < sLen ∧ 3 ≤ (τ₁ p).length)
    {p0 : ℕ} {u : List ℕ} {kp0 : ℕ} (hp0lt : p0 < sLen) (hu3 : u.length = 3)
    (hdp0 : DerivesIn σ₁ (σ₁ p0) u kp0) : u.map Sum.inl <:+: D₁ := by
  classical
  let maxLit : List MacroSymbol → ℕ :=
    List.foldr (fun c acc => match c with | Sum.inl a => max (a + 1) acc | Sum.inr _ => acc) 0
  have hmaxLit : ∀ (L : List MacroSymbol) (a : ℕ), Sum.inl a ∈ L → a < maxLit L := fun L a => by
    induction L with | nil => intro h; cases h | cons c L' ih =>
      intro h; rcases List.mem_cons.mp h with rfl | h'; · simp [maxLit]
      · cases c <;> simp only [maxLit, List.foldr_cons]; exact lt_of_lt_of_le (ih h') (le_max_right _ _); exact ih h'
  have hOverD1 : IsOver (maxLit D₁) sLen D₁ := fun c hc => by
    cases c with | inl a => exact hmaxLit D₁ a hc | inr q => exact (hPtrInD1 q hc).1
  let σ₂ : ℕ → List MacroSymbol := fun q => if Sum.inr q ∈ D₁ ∨ q = p0 then σ₁ q else σ₁ p0
  have hσ₂ : ∀ q < sLen, σ₂ q <:+: D₁ := fun q hq => by dsimp only [σ₂]; split_ifs; exact hσ₁ q hq; exact hσ₁ p0 hp0lt
  have hagree : ∀ {v : List MacroSymbol} {tv : List ℕ} {kv : ℕ},
      (∀ r, Sum.inr r ∈ v → Sum.inr r ∈ D₁) → (DerivesIn σ₁ v tv kv ↔ DerivesIn σ₂ v tv kv) := fun hvD => by
    constructor
    · intro hd; induction hd with
      | nil => exact .nil | inl _ ih => exact .inl (ih fun r hr => hvD r (List.mem_cons_of_mem _ hr))
      | @inr q _ _ _ _ _ _ _ ihq ihu =>
        have hqD : Sum.inr q ∈ D₁ := hvD q List.mem_cons_self
        refine .inr (by simp only [σ₂, hqD, true_or, ↓reduceIte]; exact ihq fun r hr =>
          (hσ₁ q (hPtrInD1 q hqD).1).subset hr) (ihu fun r hr => hvD r (List.mem_cons_of_mem _ hr))
    · intro hd; induction hd with
      | nil => exact .nil | inl _ ih => exact .inl (ih fun r hr => hvD r (List.mem_cons_of_mem _ hr))
      | @inr q _ _ _ _ _ _ _ ihq ihu =>
        have hqD : Sum.inr q ∈ D₁ := hvD q List.mem_cons_self
        simp only [σ₂, hqD, true_or, ↓reduceIte] at ihq
        exact .inr (ihq fun r hr => (hσ₁ q (hPtrInD1 q hqD).1).subset hr)
          (ihu fun r hr => hvD r (List.mem_cons_of_mem _ hr))
  have hlen3_σ₂ : ∀ q < sLen, ∀ tq kq, DerivesIn σ₂ (σ₂ q) tq kq → 3 ≤ tq.length := fun q hq tq kq hdq => by
    dsimp only [σ₂] at hdq; split_ifs at hdq with hcond
    · rcases hcond with hqD | hqp
      · rw [← hτ₁ q tq kq ((hagree (fun r hr => (hσ₁ q hq).subset hr)).mpr hdq)]; exact (hPtrInD1 q hqD).2
      · subst hqp; rcases derivesIn_unique ((hagree (fun r hr => (hσ₁ q hp0lt).subset hr)).mpr hdq) hdp0 with
          ⟨rfl, _⟩; omega
    · rcases derivesIn_unique ((hagree (fun r hr => (hσ₁ p0 hp0lt).subset hr)).mpr hdq) hdp0 with ⟨rfl, _⟩; omega
  have hdp0₂ : DerivesIn σ₂ (σ₂ p0) u kp0 := by
    simp only [σ₂, or_true, ↓reduceIte]; exact (hagree (fun r hr => (hσ₁ p0 hp0lt).subset hr)).mp hdp0
  exact literal_triple_in_D hOverD1 hσ₂ hlen3_σ₂ hu3 ⟨p0, hp0lt, kp0, hdp0₂⟩

/-- Backward direction of `3DM → IMDCP`: any feasible `reduce3DMToIMDCP inst` forces
`ThreeDMYes inst`. -/
theorem reduce3DMToIMDCP_backward {inst : ThreeDMInst}
    (hFeas : InternalMacroDataCompressionFeasible (reduce3DMToIMDCP inst)) :
    ThreeDMYes inst := by
  by_cases hm0 : inst.m = 0
  · exact ⟨id, id, Function.bijective_id, Function.bijective_id, fun w => absurd w.2 (by omega)⟩
  · simp only [reduce3DMToIMDCP, hm0, ↓reduceIte, InternalMacroDataCompressionFeasible] at hFeas
    rcases hFeas with ⟨C, hOver, hcost, σ, hσ, hrt⟩
    rcases reflTransGen_replaceStep_iff_derivesIn.mp hrt with ⟨steps, hder⟩
    let inst' := linearize3DM inst; have hlin : IsLinear3DM inst' := linearize3DM_linear inst; classical
    let τ : ℕ → List ℕ := fun p => if h : ∃ tp kp, DerivesIn σ (σ p) tp kp then Classical.choose h else []
    have hτ_orig : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp := fun p tp kp hdp => by
      have hh : ∃ tp kp, DerivesIn σ (σ p) tp kp := ⟨tp, kp, hdp⟩
      simp only [τ, hh, ↓reduceDIte]
      exact (derivesIn_unique (Classical.choose_spec (Classical.choose_spec hh)) hdp).1
    let C₁ := flattenSmall τ 2 C
    let σ₁ : ℕ → List MacroSymbol := fun p => flattenSmall τ 2 (σ p)
    have hOver₁ : IsOver (macro3DMAlpha inst') (macro3DMString inst').length C₁ := fun c hc => by
      rcases List.mem_flatMap.mp hc with ⟨c0, hc0, hc'⟩; cases c0 with
      | inl a => simp only [List.mem_singleton] at hc'; subst hc'; exact hOver (Sum.inl a) hc0
      | inr p =>
        dsimp only at hc'; split_ifs at hc'
        · rcases List.mem_map.mp hc' with ⟨a, ha, rfl⟩
          rcases derivesIn_ptr_mem hder hc0 with ⟨tp, kp, _, hdp, hinf⟩; rw [hτ_orig p tp kp hdp] at ha
          have hlt := mem_joinWithSentinels_lt (5 * inst'.m + 2) (macro3DMBlocks inst')
            (fun b hb => (macro3DMBlocks_props inst' b hb).1) a (hinf.subset ha)
          rw [length_macro3DMBlocks] at hlt; exact hlt
        · simp only [List.mem_singleton] at hc'; subst hc'; exact hOver (Sum.inr p) hc0
    have hcost₁ : wordCost 2 C₁ ≤ macro3DMBase inst' + 2 * inst'.m :=
      (wordCost_flattenSmall_le τ 2 C).trans
        ((wordCost_eq_length_add (by decide : 1 ≤ 2) C).symm ▸ hcost)
    have hσ₁ : ∀ p < (macro3DMString inst').length, σ₁ p <:+: C₁ :=
      fun p hp => isInfix_flattenSmall τ 2 (hσ p hp)
    rcases derivesIn_flattenSmall 2 hτ_orig hder with ⟨steps₁, _, hder₁⟩
    let τ₁ : ℕ → List ℕ := fun p =>
      if h : ∃ tp kp, DerivesIn σ₁ (σ₁ p) tp kp then Classical.choose h else []
    have hτ₁ : ∀ p tp kp, DerivesIn σ₁ (σ₁ p) tp kp → τ₁ p = tp := fun p tp kp hdp => by
      have hh : ∃ tp kp, DerivesIn σ₁ (σ₁ p) tp kp := ⟨tp, kp, hdp⟩
      simp only [τ₁, hh, ↓reduceDIte]
      exact (derivesIn_unique (Classical.choose_spec (Classical.choose_spec hh)) hdp).1
    have hElLt : ∀ {u : List ℕ}, IsElemWord inst'.m u → ∀ a ∈ u, a < 5 * inst'.m + 2 := fun {u} hEl a ha => by
      rcases hEl with ⟨w, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨y, _, rfl⟩ <;>
        (simp [mWordW, mWordX, mWordY] at ha; rcases ha with rfl | rfl | rfl <;> omega)
    have hptr_props : ∀ p, Sum.inr p ∈ C₁ →
        3 ≤ (τ₁ p).length ∧ (∀ a ∈ τ₁ p, a < 5 * inst'.m + 2) ∧ IsElemWord inst'.m (τ₁ p) := fun p hp => by
      have hplt := hOver₁ (Sum.inr p) hp; have hlen_τ := gt_of_mem_flattenSmall hp
      have hp_orig : Sum.inr p ∈ C := by
        rcases List.mem_flatMap.mp hp with ⟨c0, hc0, hc'⟩; cases c0 with
        | inl _ => simp at hc'
        | inr q =>
          dsimp only at hc'; split_ifs at hc'
          · rcases List.mem_map.mp hc' with ⟨_, _, hEq⟩; cases hEq
          · simp only [List.mem_singleton, Sum.inr.injEq] at hc'; subst hc'; exact hc0
      rcases derivesIn_ptr_mem hder hp_orig with ⟨tp0, kp0, _, hdp0, _⟩
      rcases derivesIn_flattenSmall 2 hτ_orig hdp0 with ⟨kp0', _, hdp0'⟩
      have hlen3 : 3 ≤ (τ₁ p).length := by
        rw [(hτ₁ p tp0 kp0' hdp0').trans (hτ_orig p tp0 kp0 hdp0).symm]; omega
      rcases imdcp_ptr_two_occ (hσ₁ p hplt) hp hder₁ with ⟨tp, kp, hdp₁, x, y, z, htwo⟩
      rw [← hτ₁ p tp kp hdp₁] at htwo
      have hEl := macro3DM_two_occ_isElem hlin hlen3 ⟨x, y, z, htwo⟩
      exact ⟨hlen3, hElLt hEl, hEl⟩
    rcases derivesIn_joinWithSentinels_decomp hτ₁ (fun b hb => (macro3DMBlocks_props inst' b hb).1)
        (fun p hp => ⟨(hptr_props p hp).1, (hptr_props p hp).2.1⟩) hder₁ with ⟨ws, hwsLen, hC1Eq, hwsDer⟩
    have hwsElem : ∀ w ∈ ws, ∀ p, Sum.inr p ∈ w → IsElemWord inst'.m (τ₁ p) := fun w hw p hp => by
      rcases List.getElem_of_mem hw with ⟨idx, hidx, rfl⟩
      have hinf := getElem_infix_joinMacroWithSentinels (5 * inst'.m + 2) ws ⟨idx, hidx⟩
      rw [← hC1Eq] at hinf; exact (hptr_props p (hinf.subset hp)).2.2
    have hCostEq := wordCost_macro3DM_elem_eq inst' hτ₁ hwsLen hwsDer hwsElem
    rw [← hC1Eq] at hCostEq
    have hExtraLe : ∑ i : Fin (macro3DMBlocks inst').length,
        blockExtraCoin inst'.m τ₁ (macro3DMBlocks inst')[i.1] (ws[i.1]'(by omega)) ≤ 2 * inst'.m := by omega
    have hExtraLt : ∑ i : Fin (macro3DMBlocks inst').length,
        blockExtraCoin inst'.m τ₁ (macro3DMBlocks inst')[i.1] (ws[i.1]'(by omega)) < macroReps inst'.m := by
      unfold macroReps; omega
    have hLitBlockOfPtr : ∀ {u : List ℕ}, u.length = 3 → (∀ a ∈ u, a < 5 * inst'.m + 2) →
        (∃ i : Fin (macro3DMBlocks inst').length, ∃ p, ws[i.1]'(by omega) = [Sum.inr p] ∧ τ₁ p = u) →
        ∃ j : Fin (macro3DMBlocks inst').length, u.map Sum.inl <:+: ws[j.1]'(by omega) := by
      rintro u hu3 hult ⟨i, p0, hwEq, hp0eq⟩
      have hp0mem : Sum.inr p0 ∈ C₁ := by
        have hinf := getElem_infix_joinMacroWithSentinels (5 * inst'.m + 2) ws ⟨i.1, by omega⟩
        rw [← hC1Eq] at hinf; exact hinf.subset (by rw [hwEq]; exact List.mem_singleton_self _)
      have hp0lt := hOver₁ (Sum.inr p0) hp0mem
      rcases derivesIn_ptr_mem hder₁ hp0mem with ⟨tp0, kp0, _, hdp0, _⟩
      have htp0 : tp0 = u := (hτ₁ p0 tp0 kp0 hdp0).symm.trans hp0eq; subst htp0
      have hinfC := literal_triple_in_D_of_used_ptr hσ₁ hτ₁
        (fun p hp => ⟨hOver₁ (Sum.inr p) hp, (hptr_props p hp).1⟩) hp0lt hu3 hdp0
      rw [hC1Eq] at hinfC
      rcases infix_macroBlock_of_no_sent (5 * inst'.m + 2) ws (List.ne_nil_of_length_pos (by omega))
        hult hinfC with ⟨j, hj⟩; exact ⟨⟨j.1, by omega⟩, hj⟩
    rcases pigeonhole_elem_ptrs_of_extra_lt inst' hτ₁ hwsLen hwsDer hwsElem hExtraLt with ⟨hPW, hPX, hPY⟩
    have hYes' : ThreeDMYes inst' := threeDMYes_of_macro3DM_block_lits inst' hτ₁ hwsLen hwsDer hwsElem hExtraLe
      (fun w => hLitBlockOfPtr rfl (hElLt (Or.inl ⟨w.1, w.2, rfl⟩)) (hPW w))
      (fun x => hLitBlockOfPtr rfl (hElLt (Or.inr (Or.inl ⟨x.1, x.2, rfl⟩))) (hPX x))
      (fun y => hLitBlockOfPtr rfl (hElLt (Or.inr (Or.inr ⟨y.1, y.2, rfl⟩))) (hPY y))
    exact (threeDMYes_linearize3DM_iff inst).mpr hYes'

/-- **Exact `3DM ≤_p INTERNAL MACRO DATA COMPRESSION` ([SR23]) Equivalence:** -/
theorem reduce3DMToIMDCP_iff (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ InternalMacroDataCompressionFeasible (reduce3DMToIMDCP inst) :=
  ⟨reduce3DMToIMDCP_forward, reduce3DMToIMDCP_backward⟩

/-- End-to-end polynomial-size reduction `3-SAT → INTERNAL MACRO DATA COMPRESSION` ([SR23]). -/
def reduce3SATToIMDCP (φ : Formula3SAT) : ExternalMacroDataCompressionInstance :=
  reduce3DMToIMDCP (reduce3SATTo3DM φ)

/-! ### Part 3E: Partial Expansion, Proper-Interval Accounting, and `EMDCP` ([SR22]) `NP`-Completeness -/

/-- Multiset/list of every pointer expansion event occurring when unfolding `u` under `σ` with
derivation-step fuel `k`. -/
def usedPtrs (σ : ℕ → List MacroSymbol) (k : ℕ) : List MacroSymbol → List ℕ
  | [] => []
  | Sum.inl _ :: u => usedPtrs σ k u
  | Sum.inr p :: u => match k with
      | 0 => p :: usedPtrs σ 0 u
      | k' + 1 => p :: (usedPtrs σ k' (σ p) ++ usedPtrs σ k' u)

/-- Sequence of `P`-marked pointer expansion events performed when partially expanding `u` under `σ`
with fuel `k`. -/
def expandEvents (σ : ℕ → List MacroSymbol) (P : ℕ → Bool) (k : ℕ) : List MacroSymbol → List ℕ
  | [] => []
  | Sum.inl _ :: u => expandEvents σ P k u
  | Sum.inr p :: u => match k with
      | 0 => if P p then p :: expandEvents σ P 0 u else expandEvents σ P 0 u
      | k' + 1 =>
          if P p then p :: (expandEvents σ P k' (σ p) ++ expandEvents σ P k' u)
          else expandEvents σ P k' u

/-- Partial macro expansion of `u` under `σ` with fuel `k`, recursively expanding only `P`-marked
pointers and leaving `P p = false` pointers unexpanded. -/
def partialExpand (σ : ℕ → List MacroSymbol) (P : ℕ → Bool) (k : ℕ) :
    List MacroSymbol → List MacroSymbol
  | [] => []
  | Sum.inl a :: u => Sum.inl a :: partialExpand σ P k u
  | Sum.inr p :: u => match k with
      | 0 => if P p then partialExpand σ P 0 u else Sum.inr p :: partialExpand σ P 0 u
      | k' + 1 =>
          if P p then partialExpand σ P k' (σ p) ++ partialExpand σ P k' u
          else Sum.inr p :: partialExpand σ P k' u

/-- Fuel-stability along `DerivesIn`: any fuel `k' ≥ k` yields identical `usedPtrs`, `expandEvents`,
and `partialExpand` outputs. -/
private theorem partialExpand_fuel_eq {σ : ℕ → List MacroSymbol} (P : ℕ → Bool)
    {u : List MacroSymbol} {t : List ℕ} {k : ℕ} (hd : DerivesIn σ u t k) :
    ∀ {k'}, k ≤ k' →
      usedPtrs σ k' u = usedPtrs σ k u ∧
      expandEvents σ P k' u = expandEvents σ P k u ∧
      partialExpand σ P k' u = partialExpand σ P k u := by
  induction hd with
  | nil => intro k' _; simp [usedPtrs, expandEvents, partialExpand]
  | inl _ ih => intro k' hk; simpa [usedPtrs, expandEvents, partialExpand] using ih hk
  | @inr p u' tp tu kp ku hp hu ihp ihu =>
    intro k' hk
    obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
    have h1 := ihp (k' := m) (by omega); have h2 := ihu (k' := m) (by omega)
    have h3 := ihp (k' := kp + ku) (by omega); have h4 := ihu (k' := kp + ku) (by omega)
    have hEq : kp + 1 + ku = kp + ku + 1 := by omega
    rw [hEq]; simp only [usedPtrs, expandEvents, partialExpand, h1.1, h2.1, h3.1, h4.1,
      h1.2.1, h2.2.1, h3.2.1, h4.2.1, h1.2.2, h2.2.2, h3.2.2, h4.2.2, and_self]

/-- Exact `inr` unrolling for `usedPtrs`, `expandEvents`, and `partialExpand` along `DerivesIn`. -/
private theorem partialExpand_inr_eq {σ : ℕ → List MacroSymbol} (P : ℕ → Bool)
    {p : ℕ} {u : List MacroSymbol} {tp tu : List ℕ} {kp ku : ℕ}
    (hp : DerivesIn σ (σ p) tp kp) (hu : DerivesIn σ u tu ku) :
    usedPtrs σ (kp + 1 + ku) (Sum.inr p :: u) = p :: (usedPtrs σ kp (σ p) ++ usedPtrs σ ku u) ∧
    expandEvents σ P (kp + 1 + ku) (Sum.inr p :: u) =
      (if P p then p :: (expandEvents σ P kp (σ p) ++ expandEvents σ P ku u) else expandEvents σ P ku u) ∧
    partialExpand σ P (kp + 1 + ku) (Sum.inr p :: u) =
      (if P p then partialExpand σ P kp (σ p) ++ partialExpand σ P ku u
       else Sum.inr p :: partialExpand σ P ku u) := by
  have h1 := partialExpand_fuel_eq P hp (k' := kp + ku) (by omega)
  have h2 := partialExpand_fuel_eq P hu (k' := kp + ku) (by omega)
  rw [show kp + 1 + ku = kp + ku + 1 by omega]
  simp only [usedPtrs, expandEvents, partialExpand, h1.1, h2.1, h1.2.1, h2.2.1, h1.2.2, h2.2.2, and_self]

/-- Every `expandEvents` multiplicity is bounded by its `usedPtrs` multiplicity. -/
theorem count_expandEvents_le_usedPtrs {σ : ℕ → List MacroSymbol} (P : ℕ → Bool) (q : ℕ)
    {u t k} (hd : DerivesIn σ u t k) :
    (expandEvents σ P k u).count q ≤ (usedPtrs σ k u).count q := by
  induction hd with
  | nil => simp [usedPtrs, expandEvents]
  | inl _ ih => simpa [usedPtrs, expandEvents] using ih
  | @inr p _ _ _ _ _ hp hu ihp ihu =>
    rcases partialExpand_inr_eq P hp hu with ⟨huEq, heEq, _⟩
    rw [huEq, heEq]; split_ifs <;> simp only [List.count_cons, List.count_append] <;> omega

/-- Every pointer in `expandEvents` satisfies `P q = true` and `q ∈ usedPtrs`. -/
theorem mem_expandEvents_prop {σ : ℕ → List MacroSymbol} (P : ℕ → Bool) {q : ℕ}
    {u t k} (hd : DerivesIn σ u t k) :
    q ∈ expandEvents σ P k u → P q = true ∧ q ∈ usedPtrs σ k u := by
  induction hd with
  | nil => intro h; simp [expandEvents] at h
  | inl _ ih => simpa [expandEvents, usedPtrs] using ih
  | @inr p _ _ _ _ _ hp hu ihp ihu =>
    intro hq; rcases partialExpand_inr_eq P hp hu with ⟨huEq, heEq, _⟩; rw [heEq] at hq; rw [huEq]
    split_ifs at hq with hP
    · rcases List.mem_cons.mp hq with rfl | hrest
      · exact ⟨hP, List.mem_cons_self⟩
      · rcases List.mem_append.mp hrest with h1 | h2
        · rcases ihp h1 with ⟨hPq, hm⟩; exact ⟨hPq, List.mem_cons_of_mem _ (List.mem_append_left _ hm)⟩
        · rcases ihu h2 with ⟨hPq, hm⟩; exact ⟨hPq, List.mem_cons_of_mem _ (List.mem_append_right _ hm)⟩
    · rcases ihu hq with ⟨hPq, hm⟩; exact ⟨hPq, List.mem_cons_of_mem _ (List.mem_append_right _ hm)⟩

/-- `partialExpand` derives the exact same target string `t`. -/
theorem derivesIn_partialExpand {σ : ℕ → List MacroSymbol} (P : ℕ → Bool)
    {u t k} (hd : DerivesIn σ u t k) : ∃ k', DerivesIn σ (partialExpand σ P k u) t k' := by
  induction hd with
  | nil => simp only [partialExpand]; exact ⟨0, DerivesIn.nil⟩
  | inl _ ih => rcases ih with ⟨k', h'⟩; simp only [partialExpand]; exact ⟨k', DerivesIn.inl h'⟩
  | @inr p _ _ _ kp _ hp hu ihp ihu =>
    rw [(partialExpand_inr_eq P hp hu).2.2]; split_ifs
    · rcases ihp with ⟨k1, h1⟩; rcases ihu with ⟨k2, h2⟩; exact ⟨k1 + k2, derivesIn_append h1 h2⟩
    · rcases ihu with ⟨k2, h2⟩; exact ⟨kp + 1 + k2, DerivesIn.inr hp h2⟩

/-- Every pointer remaining in `partialExpand` has `P q = false` and `q ∈ usedPtrs`. -/
theorem ptr_of_mem_partialExpand {σ : ℕ → List MacroSymbol} (P : ℕ → Bool) {q : ℕ}
    {u t k} (hd : DerivesIn σ u t k) :
    Sum.inr q ∈ partialExpand σ P k u → P q = false ∧ q ∈ usedPtrs σ k u := by
  induction hd with
  | nil => intro h; simp [partialExpand] at h
  | inl _ ih =>
    intro hq; simp only [partialExpand, usedPtrs] at hq ⊢
    rcases List.mem_cons.mp hq with h0 | h1
    · cases h0
    · exact ih h1
  | @inr p _ _ _ _ _ hp hu ihp ihu =>
    intro hq; rcases partialExpand_inr_eq P hp hu with ⟨huEq, _, hpEq⟩; rw [hpEq] at hq; rw [huEq]
    split_ifs at hq with hP
    · rcases List.mem_append.mp hq with h1 | h2
      · rcases ihp h1 with ⟨hf, hm⟩; exact ⟨hf, List.mem_cons_of_mem _ (List.mem_append_left _ hm)⟩
      · rcases ihu h2 with ⟨hf, hm⟩; exact ⟨hf, List.mem_cons_of_mem _ (List.mem_append_right _ hm)⟩
    · rcases List.mem_cons.mp hq with h0 | h2
      · cases h0; exact ⟨Bool.eq_false_iff.mpr hP, List.mem_cons_self⟩
      · rcases ihu h2 with ⟨hf, hm⟩; exact ⟨hf, List.mem_cons_of_mem _ (List.mem_append_right _ hm)⟩

/-- Exact cost-telescoping identity for `partialExpand` at pointer cost `h = 2`. -/
theorem wordCost_partialExpand_add {σ : ℕ → List MacroSymbol} (P : ℕ → Bool)
    {u t k} (hd : DerivesIn σ u t k) :
    wordCost 2 (partialExpand σ P k u) + 2 * (expandEvents σ P k u).length =
      wordCost 2 u + ((expandEvents σ P k u).map fun p => wordCost 2 (σ p)).sum := by
  induction hd with
  | nil => simp [partialExpand, expandEvents]
  | @inl a u' _ _ _ ih =>
    simp only [partialExpand, expandEvents, wordCost, List.map_cons, List.sum_cons] at ih ⊢; omega
  | @inr p u' _ _ _ _ hp hu ihp ihu =>
    rcases partialExpand_inr_eq P hp hu with ⟨_, heEq, hpEq⟩; rw [heEq, hpEq]; split_ifs
    · simp only [wordCost_append, List.length_cons, List.length_append, List.map_cons,
        List.map_append, List.sum_cons, List.sum_append]
      have hcost : wordCost 2 (Sum.inr p :: u') = 2 + wordCost 2 u' := by simp [wordCost, symCost]
      rw [hcost]; omega
    · simp only [wordCost, List.map_cons, List.sum_cons] at ihu ⊢; omega

/-- Every pointer `q ∈ usedPtrs σ k u` has a strictly smaller derivation step count and an infix
occurrence of its expansion inside `t`. -/
theorem usedPtrs_spec {σ : ℕ → List MacroSymbol} {q : ℕ} {u t k} (hd : DerivesIn σ u t k) :
    q ∈ usedPtrs σ k u → ∃ tq kq, kq < k ∧ DerivesIn σ (σ q) tq kq ∧ tq <:+: t := by
  induction hd with
  | nil => intro h; simp [usedPtrs] at h
  | @inl a _ _ _ _ ih =>
    intro hq; simp only [usedPtrs] at hq
    rcases ih hq with ⟨tq, kq, hlt, hd', x, y, rfl⟩; exact ⟨tq, kq, hlt, hd', a :: x, y, by simp [List.cons_append]⟩
  | @inr p _ tp tu kp ku hp hu ihp ihu =>
    intro hq; rw [(partialExpand_inr_eq (fun _ => false) hp hu).1] at hq
    rcases List.mem_cons.mp hq with rfl | hrest
    · exact ⟨tp, kp, by omega, hp, [], tu, by simp⟩
    · rcases List.mem_append.mp hrest with h1 | h2
      · rcases ihp h1 with ⟨tq, kq, hlt, hd', x, y, hxy⟩
        exact ⟨tq, kq, by omega, hd', x, y ++ tu, by simp [← List.append_assoc, hxy]⟩
      · rcases ihu h2 with ⟨tq, kq, hlt, hd', x, y, hxy⟩
        exact ⟨tq, kq, by omega, hd', tp ++ x, y, by simp [List.append_assoc, hxy]⟩

/-- `usedPtrs` distributes cleanly over concatenation along `DerivesIn`. -/
theorem usedPtrs_append_eq {σ : ℕ → List MacroSymbol} {u v : List MacroSymbol}
    {tu tv : List ℕ} {ku kv : ℕ} (hu : DerivesIn σ u tu ku) (hv : DerivesIn σ v tv kv) :
    usedPtrs σ (ku + kv) (u ++ v) = usedPtrs σ ku u ++ usedPtrs σ kv v := by
  induction hu with
  | nil => simp [usedPtrs]
  | inl _ ih => simpa [usedPtrs] using ih
  | @inr p u' tp tu' kp ku' hp hu' _ ihu =>
    have happ := derivesIn_append hu' hv
    have h1 := (partialExpand_fuel_eq (fun _ => false) hp (k' := kp + ku' + kv) (by omega)).1
    have h2 := (partialExpand_fuel_eq (fun _ => false) happ (k' := kp + ku' + kv) (by omega)).1
    rw [(partialExpand_inr_eq (fun _ => false) hp hu').1, show kp + 1 + ku' + kv = (kp + ku' + kv) + 1 by omega]
    simp only [List.cons_append, usedPtrs, h1, h2, ihu, List.append_assoc]

/-- Any pointer `q` expanded at least twice in `usedPtrs σ k u` yields two disjoint occurrences of
its expansion in `t`. -/
theorem two_occ_of_two_usedPtrs {σ : ℕ → List MacroSymbol} {q : ℕ}
    {u t k} (hd : DerivesIn σ u t k) :
    2 ≤ (usedPtrs σ k u).count q →
      ∃ tq kq, DerivesIn σ (σ q) tq kq ∧ ∃ x y z : List ℕ, x ++ tq ++ y ++ tq ++ z = t := by
  induction hd with
  | nil => intro h; simp [usedPtrs] at h
  | @inl a _ _ _ _ ih =>
    intro hcnt; simp only [usedPtrs] at hcnt
    rcases ih hcnt with ⟨tq, kq, hd', x, y, z, hxyz⟩
    exact ⟨tq, kq, hd', a :: x, y, z, by simp [← hxyz, List.cons_append]⟩
  | @inr p u' tp tu kp ku hp hu ihp ihu =>
    intro hcnt; rw [(partialExpand_inr_eq (fun _ => false) hp hu).1] at hcnt
    by_cases hpq : p = q
    · subst hpq; rw [List.count_cons_self, List.count_append] at hcnt
      have hnot : p ∉ usedPtrs σ kp (σ p) := fun hm => by
        rcases usedPtrs_spec hp hm with ⟨_, kp', hlt, hp', _⟩; rcases derivesIn_unique hp hp' with ⟨_, rfl⟩; omega
      have hc0 : (usedPtrs σ kp (σ p)).count p = 0 := List.count_eq_zero.mpr hnot
      have hmem : p ∈ usedPtrs σ ku u' := List.count_pos_iff.mp (by omega)
      rcases usedPtrs_spec hu hmem with ⟨_, _, _, hp', x, y, hxy⟩; rcases derivesIn_unique hp hp' with ⟨rfl, _⟩
      exact ⟨tp, kp, hp, [], x, y, by simp [← hxy, List.append_assoc]⟩
    · rw [List.count_cons_of_ne hpq, List.count_append] at hcnt
      by_cases h1 : 2 ≤ (usedPtrs σ kp (σ p)).count q
      · rcases ihp h1 with ⟨tq, kq, hd', x, y, z, hxyz⟩
        exact ⟨tq, kq, hd', x, y, z ++ tu, by simp [← hxyz, List.append_assoc]⟩
      · by_cases h2 : 2 ≤ (usedPtrs σ ku u').count q
        · rcases ihu h2 with ⟨tq, kq, hd', x, y, z, hxyz⟩
          exact ⟨tq, kq, hd', tp ++ x, y, z, by simp [← hxyz, List.append_assoc]⟩
        · have hm1 : q ∈ usedPtrs σ kp (σ p) := List.count_pos_iff.mp (by omega)
          have hm2 : q ∈ usedPtrs σ ku u' := List.count_pos_iff.mp (by omega)
          rcases usedPtrs_spec hp hm1 with ⟨tq, kq, _, hd1, x1, y1, h1Eq⟩
          rcases usedPtrs_spec hu hm2 with ⟨_, _, _, hd2, x2, y2, h2Eq⟩
          rcases derivesIn_unique hd1 hd2 with ⟨rfl, _⟩
          exact ⟨tq, kq, hd1, x1, y1 ++ x2, y2, by simp [← h1Eq, ← h2Eq, List.append_assoc]⟩

/-- Any pointer `q ∈ usedPtrs σ k u` is witnessed by some top-level pointer `Sum.inr r ∈ u` whose
step count `kr` satisfies `kq ≤ kr`. -/
theorem exists_top_ptr_step_ge {σ : ℕ → List MacroSymbol} {q : ℕ} {tq : List ℕ} {kq : ℕ}
    (hdq : DerivesIn σ (σ q) tq kq) {u t k} (hd : DerivesIn σ u t k) :
    q ∈ usedPtrs σ k u → ∃ r, Sum.inr r ∈ u ∧ ∃ tr kr, DerivesIn σ (σ r) tr kr ∧ kq ≤ kr := by
  induction hd with
  | nil => intro h; simp [usedPtrs] at h
  | inl _ ih =>
    intro hq; simp only [usedPtrs] at hq
    rcases ih hq with ⟨r, hr, tr, kr, hdr, hle⟩; exact ⟨r, List.mem_cons_of_mem _ hr, tr, kr, hdr, hle⟩
  | @inr p _ tp _ kp _ hp hu _ ihu =>
    intro hq; rw [(partialExpand_inr_eq (fun _ => false) hp hu).1] at hq
    rcases List.mem_cons.mp hq with hEq | hrest
    · subst hEq; rcases derivesIn_unique hdq hp with ⟨_, hkeq⟩; exact ⟨q, List.mem_cons_self, tp, kp, hp, by omega⟩
    · rcases List.mem_append.mp hrest with h1 | h2
      · rcases usedPtrs_spec hp h1 with ⟨_, _, _, hdq', _⟩; rcases derivesIn_unique hdq hdq' with ⟨_, _⟩
        exact ⟨p, List.mem_cons_self, tp, kp, hp, by omega⟩
      · rcases ihu h2 with ⟨r, hr, tr, kr, hdr, hle⟩; exact ⟨r, List.mem_cons_of_mem _ hr, tr, kr, hdr, hle⟩

/-- **Shared-Infix Two-Occurrence Lemma (`two_occ_of_two_distinct_usedPtrs`):**
If two distinct pointers `p₁ ≠ p₂` both appear in `usedPtrs σ k u` and share a common dictionary
infix `O <:+: σ p₁` and `O <:+: σ p₂` deriving `tO`, then `tO` occurs **twice disjointly** in `t`. -/
theorem two_occ_of_two_distinct_usedPtrs {σ : ℕ → List MacroSymbol} {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂)
    {O : List MacroSymbol} {tO : List ℕ} {kO : ℕ}
    (hO1 : O <:+: σ p₁) (hO2 : O <:+: σ p₂) (hdO : DerivesIn σ O tO kO)
    {u t k} (hd : DerivesIn σ u t k) :
    p₁ ∈ usedPtrs σ k u → p₂ ∈ usedPtrs σ k u → ∃ x y z : List ℕ, x ++ tO ++ y ++ tO ++ z = t := by
  have hInfOf : ∀ {p : ℕ} {tp kp}, O <:+: σ p → DerivesIn σ (σ p) tp kp → tO <:+: tp :=
    fun ⟨pre, suf, hEq⟩ hdp => by
      rw [← hEq] at hdp; rcases derivesIn_split hdp with ⟨_, tsuf, _, _, rfl, _, hd1, _⟩
      rcases derivesIn_split hd1 with ⟨tpre, _, _, _, rfl, _, _, hdO'⟩
      rcases derivesIn_unique hdO hdO' with ⟨rfl, _⟩; exact ⟨tpre, tsuf, rfl⟩
  have hNested : ∀ {pa pb : ℕ} {tpa kpa}, O <:+: σ pa → O <:+: σ pb →
      DerivesIn σ (σ pa) tpa kpa → pb ∈ usedPtrs σ kpa (σ pa) →
      ∃ x y z : List ℕ, x ++ tO ++ y ++ tO ++ z = tpa := by
    intro pa pb tpa kpa ⟨pre, suf, hEq⟩ hOb dpa hpb
    rcases usedPtrs_spec dpa hpb with ⟨tpb, kpb, _, dpb, _⟩; rw [← hEq] at dpa hpb
    rcases derivesIn_split dpa with ⟨t1, tsuf, k1, ksuf, htpa, hk1, d1, dsuf⟩
    rcases derivesIn_split d1 with ⟨tpre, tO', kpre, kO', ht1, hk2, dpre, dO'⟩
    rcases derivesIn_unique hdO dO' with ⟨rfl, _⟩
    have hnotO : pb ∉ usedPtrs σ kO' O := fun hm => by
      rcases exists_top_ptr_step_ge dpb dO' hm with ⟨r, hrO, _, _, hdr, _⟩
      rcases derivesIn_ptr_mem dpb (hOb.subset hrO) with ⟨_, _, _, hdr', _⟩
      rcases derivesIn_unique hdr hdr' with ⟨_, rfl⟩; omega
    rw [hk1, usedPtrs_append_eq d1 dsuf, hk2, usedPtrs_append_eq dpre dO'] at hpb
    rcases List.mem_append.mp hpb with h12 | hsuf
    · rcases List.mem_append.mp h12 with hpre | hO'
      · rcases usedPtrs_spec dpre hpre with ⟨_, _, _, dpb', c, d, hcd⟩
        rcases hInfOf hOb dpb' with ⟨a, b, hab⟩
        exact ⟨c ++ a, b ++ d, tsuf, by simp [htpa, ht1, ← hcd, ← hab, List.append_assoc]⟩
      · exact (hnotO hO').elim
    · rcases usedPtrs_spec dsuf hsuf with ⟨_, _, _, dpb', c, d, hcd⟩
      rcases hInfOf hOb dpb' with ⟨a, b, hab⟩
      exact ⟨tpre, c ++ a, b ++ d, by simp [htpa, ht1, ← hcd, ← hab, List.append_assoc]⟩
  have hLR : ∀ {t1 t2 : List ℕ}, tO <:+: t1 → tO <:+: t2 → ∃ x y z : List ℕ, x ++ tO ++ y ++ tO ++ z = t1 ++ t2 :=
    fun ⟨x1, y1, h1⟩ ⟨x2, y2, h2⟩ => ⟨x1, y1 ++ x2, y2, by simp [← h1, ← h2, List.append_assoc]⟩
  have hSubInf : ∀ {u t k p}, O <:+: σ p → DerivesIn σ u t k → p ∈ usedPtrs σ k u → tO <:+: t :=
    fun hOp ddu hm => by rcases usedPtrs_spec ddu hm with ⟨_, _, _, hdp, hinf⟩; exact (hInfOf hOp hdp).trans hinf
  induction hd with
  | nil => intro h1; simp [usedPtrs] at h1
  | @inl a _ _ _ _ ih =>
    intro h1 h2; simp only [usedPtrs] at h1 h2
    rcases ih h1 h2 with ⟨x, y, z, hxyz⟩; exact ⟨a :: x, y, z, by simp [← hxyz, List.cons_append]⟩
  | @inr q _ tq tu kp ku hp hu ihp ihu =>
    intro h1 h2; rw [(partialExpand_inr_eq (fun _ => false) hp hu).1] at h1 h2
    simp only [List.mem_cons, List.mem_append] at h1 h2
    rcases h1 with rfl | h1p | h1u <;> rcases h2 with h2q | h2p | h2u
    · exact (hne h2q.symm).elim
    · rcases hNested hO1 hO2 hp h2p with ⟨x, y, z, hxyz⟩; exact ⟨x, y, z ++ tu, by simp [← hxyz, List.append_assoc]⟩
    · exact hLR (hInfOf hO1 hp) (hSubInf hO2 hu h2u)
    · subst h2q; rcases hNested hO2 hO1 hp h1p with ⟨x, y, z, hxyz⟩
      exact ⟨x, y, z ++ tu, by simp [← hxyz, List.append_assoc]⟩
    · rcases ihp h1p h2p with ⟨x, y, z, hxyz⟩; exact ⟨x, y, z ++ tu, by simp [← hxyz, List.append_assoc]⟩
    · exact hLR (hSubInf hO1 hp h1p) (hSubInf hO2 hu h2u)
    · subst h2q; exact hLR (hInfOf hO2 hp) (hSubInf hO1 hu h1u)
    · exact hLR (hSubInf hO2 hp h2p) (hSubInf hO1 hu h1u)
    · rcases ihu h1u h2u with ⟨x, y, z, hxyz⟩; exact ⟨tq ++ x, y, z, by simp [← hxyz, List.append_assoc]⟩

/-- Local non-`M_x` character indicator (`w`-chars `< 2m` or `y`-chars in `[3m, 5m)`). -/
def isNonXChar (m a : ℕ) : Bool :=
  decide (a < 2 * m ∨ (3 * m ≤ a ∧ a < 5 * m))

/-- State transition tracking whether a non-`M_x` literal has been seen since the last sentinel or
pointer boundary. -/
def nextNonX (m : ℕ) (seen : Bool) : MacroSymbol → Bool
  | Sum.inl a => if 5 * m + 2 ≤ a then false else seen || isNonXChar m a
  | Sum.inr _ => false

/-- Local doubled flank-coin score (`0`, `1`, or `2`) for a single macro symbol `c` given
`seenNonX` state `seen` and next symbol `next`. -/
noncomputable def symExtra2 (m : ℕ) (seen : Bool) (c : MacroSymbol) (next : Option MacroSymbol) : ℕ :=
  match c with
  | Sum.inl a =>
      if a = 5 * m then (if seen then 2 else 1)
      else if a = 5 * m + 1 then
        (if seen = true ∨ ∃ y < m, next = some (Sum.inl (3 * m + 2 * y)) then 2 else 1)
      else 0
  | Sum.inr _ => 0

/-- Local doubled flank-coin score summed over a macro list `u` starting from state `seen`. -/
noncomputable def wordExtra2Aux (m : ℕ) : Bool → List MacroSymbol → ℕ
  | _, [] => 0
  | seen, c :: rest => symExtra2 m seen c rest.head? + wordExtra2Aux m (nextNonX m seen c) rest

/-- Monotonicity of `wordExtra2Aux` in the initial `seen` flag (`false ≤ seen`). -/
theorem wordExtra2Aux_mono (m : ℕ) :
    ∀ (seen : Bool) (u : List MacroSymbol), wordExtra2Aux m false u ≤ wordExtra2Aux m seen u
  | false, _ => le_refl _
  | true, [] => le_refl _
  | true, c :: rest => by
      have hs : symExtra2 m false c rest.head? ≤ symExtra2 m true c rest.head? := by
        cases c with
        | inr _ => exact le_refl _
        | inl a =>
          dsimp only [symExtra2]
          by_cases h1 : a = 5 * m
          · simp only [h1, ↓reduceIte]; decide
          · by_cases h2 : a = 5 * m + 1 <;> simp only [h1, h2, ↓reduceIte]
            · simp only [Bool.false_eq_true, false_or, true_or]; split_ifs <;> omega
            · exact le_refl _
      have hnext : nextNonX m false c = true → nextNonX m true c = true := by
        cases c with | inr _ => simp [nextNonX] | inl _ => simp only [nextNonX]; split_ifs <;> simp
      have ht : wordExtra2Aux m (nextNonX m false c) rest ≤ wordExtra2Aux m (nextNonX m true c) rest := by
        cases h : nextNonX m false c
        · exact wordExtra2Aux_mono m _ rest
        · rw [hnext h]
      simp only [wordExtra2Aux]; omega

/-- Superadditivity of `wordExtra2Aux` under list concatenation. -/
theorem wordExtra2Aux_append_ge (m : ℕ) :
    ∀ (seen : Bool) (u v : List MacroSymbol),
      wordExtra2Aux m seen u + wordExtra2Aux m false v ≤ wordExtra2Aux m seen (u ++ v)
  | seen, [], v => by simp only [wordExtra2Aux, List.nil_append, Nat.zero_add]; exact wordExtra2Aux_mono m seen v
  | seen, [c], v => by
      simp only [List.singleton_append, wordExtra2Aux, List.head?_nil, Nat.add_zero]
      have hs : symExtra2 m seen c none ≤ symExtra2 m seen c v.head? := by
        cases c with
        | inr _ => exact le_refl _
        | inl a =>
          dsimp only [symExtra2]
          by_cases h1 : a = 5 * m; · simp only [h1, ↓reduceIte]; exact le_refl _
          · by_cases h2 : a = 5 * m + 1 <;> simp only [h1, h2, ↓reduceIte]
            · by_cases hseen : seen = true <;> simp [hseen]; split_ifs <;> omega
            · exact le_refl _
      have := wordExtra2Aux_mono m (nextNonX m seen c) v; omega
  | seen, c₁ :: c₂ :: u', v => by
      change symExtra2 m seen c₁ (some c₂) + wordExtra2Aux m (nextNonX m seen c₁) (c₂ :: u') +
        wordExtra2Aux m false v ≤ symExtra2 m seen c₁ (some c₂) +
          wordExtra2Aux m (nextNonX m seen c₁) ((c₂ :: u') ++ v)
      have ih := wordExtra2Aux_append_ge m (nextNonX m seen c₁) (c₂ :: u') v; omega

/-- Exact head preservation of `partialExpand` on leading literals. -/
theorem partialExpand_head_inl {σ : ℕ → List MacroSymbol} (P : ℕ → Bool) {a : ℕ}
    {u : List MacroSymbol} {k : ℕ} (hh : u.head? = some (Sum.inl a)) :
    (partialExpand σ P k u).head? = some (Sum.inl a) := by
  cases u with
  | nil => cases hh
  | cons c u' =>
    cases c with
    | inl b => simp only [List.head?_cons, Option.some.injEq, Sum.inl.injEq] at hh; subst hh; simp [partialExpand]
    | inr _ => simp at hh

/-- Superadditivity of `wordExtra2Aux` across `partialExpand` and all expanded `σ p` slices. -/
theorem wordExtra2Aux_partialExpand (m : ℕ) {σ : ℕ → List MacroSymbol} (P : ℕ → Bool)
    {u t k} (hd : DerivesIn σ u t k) :
    ∀ (seen : Bool),
      wordExtra2Aux m seen u + ((expandEvents σ P k u).map fun p => wordExtra2Aux m false (σ p)).sum ≤
        wordExtra2Aux m seen (partialExpand σ P k u) := by
  induction hd with
  | nil => intro _; simp [partialExpand, expandEvents]
  | @inl a u' _ k _ ih =>
    intro seen; have htail := ih (nextNonX m seen (Sum.inl a))
    simp only [wordExtra2Aux, partialExpand, expandEvents]
    have hs : symExtra2 m seen (Sum.inl a) u'.head? ≤
        symExtra2 m seen (Sum.inl a) (partialExpand σ P k u').head? := by
      dsimp only [symExtra2]
      by_cases h1 : a = 5 * m
      · simp only [h1, ↓reduceIte]; exact le_refl _
      · by_cases h2 : a = 5 * m + 1
        · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
          split_ifs with h3 h4
          · exact le_refl _
          · rcases h3 with h3a | ⟨y, hy, hhd⟩
            · exact (h4 (Or.inl h3a)).elim
            · exact (h4 (Or.inr ⟨y, hy, partialExpand_head_inl P hhd⟩)).elim
          · decide
          · exact le_refl _
        · simp only [h1, h2, ↓reduceIte]; exact le_refl _
    omega
  | @inr p u' _ _ kp ku hp hu ihp ihu =>
    intro seen; have ihp0 := ihp false; have ihu0 := ihu false
    rcases partialExpand_inr_eq P hp hu with ⟨_, heEq, hpEq⟩
    rw [heEq, hpEq]; simp only [wordExtra2Aux, nextNonX, symExtra2, Nat.zero_add]
    split_ifs
    · simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
      have := wordExtra2Aux_append_ge m seen (partialExpand σ P kp (σ p)) (partialExpand σ P ku u')
      have := wordExtra2Aux_mono m seen (partialExpand σ P kp (σ p)); omega
    · simp only [wordExtra2Aux, nextNonX, symExtra2, Nat.zero_add]; exact ihu0

/-- `wordExtra2Aux` on `joinMacroWithSentinels (5*m + 2) ws` is bounded by `2 * ∑ blockExtraCoin`. -/
theorem wordExtra2Aux_joinMacroWithSentinels_le (inst : ThreeDMInst)
    {σ : ℕ → List MacroSymbol} {τ : ℕ → List ℕ}
    (hτ : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp)
    {ws : List (List MacroSymbol)} (hlen : ws.length = (macro3DMBlocks inst).length)
    (hder : ∀ i : Fin (macro3DMBlocks inst).length,
      ∃ ki, DerivesIn σ (ws[i.1]'(by rw [hlen]; exact i.2)) (macro3DMBlocks inst)[i.1] ki)
    (helem : ∀ w ∈ ws, ∀ p, Sum.inr p ∈ w → IsElemWord inst.m (τ p)) :
    wordExtra2Aux inst.m false (joinMacroWithSentinels (5 * inst.m + 2) ws) ≤
      2 * ∑ i : Fin (macro3DMBlocks inst).length,
        blockExtraCoin inst.m τ (macro3DMBlocks inst)[i.1] (ws[i.1]'(by rw [hlen]; exact i.2)) := by
  classical
  have hsent_eq : ∀ (base : ℕ) (L : List (List MacroSymbol)), 5 * inst.m + 2 ≤ base →
      wordExtra2Aux inst.m false (joinMacroWithSentinels base L) =
        (L.map (wordExtra2Aux inst.m false)).sum := by
    have hs0_nil : ∀ (s0 : ℕ) (_ : 5 * inst.m + 2 ≤ s0) (sn : Bool) (rest : List MacroSymbol),
        wordExtra2Aux inst.m sn (Sum.inl s0 :: rest) = wordExtra2Aux inst.m false rest := fun s0 hs0 sn rest => by
      dsimp only [wordExtra2Aux, symExtra2, nextNonX]
      simp only [show s0 ≠ 5 * inst.m by omega, show s0 ≠ 5 * inst.m + 1 by omega, hs0, ↓reduceIte, Nat.zero_add]
    have hpre : ∀ (s0 : ℕ) (hs0 : 5 * inst.m + 2 ≤ s0) (seen : Bool) (w rest : List MacroSymbol),
        wordExtra2Aux inst.m seen (w ++ Sum.inl s0 :: rest) =
          wordExtra2Aux inst.m seen w + wordExtra2Aux inst.m false rest := by
      intro s0 hs0 seen w rest; induction w generalizing seen with
      | nil => simp only [List.nil_append, wordExtra2Aux, Nat.zero_add]; exact hs0_nil s0 hs0 seen rest
      | cons c w' ih =>
        cases w' with
        | nil =>
          change symExtra2 inst.m seen c (some (Sum.inl s0)) +
              wordExtra2Aux inst.m (nextNonX inst.m seen c) (Sum.inl s0 :: rest) =
            symExtra2 inst.m seen c none + 0 + wordExtra2Aux inst.m false rest
          rw [hs0_nil s0 hs0, Nat.add_zero]
          have h3 : ¬ ∃ y < inst.m, s0 = 3 * inst.m + 2 * y := fun ⟨y, _, _⟩ => by omega
          have hcEq : symExtra2 inst.m seen c (some (Sum.inl s0)) = symExtra2 inst.m seen c none := by
            cases c with | inr _ => rfl | inl _ => simp [symExtra2, h3]
          rw [hcEq]
        | cons c2 w'' =>
          change symExtra2 inst.m seen c (some c2) +
              wordExtra2Aux inst.m (nextNonX inst.m seen c) ((c2 :: w'') ++ Sum.inl s0 :: rest) =
            symExtra2 inst.m seen c (some c2) +
              wordExtra2Aux inst.m (nextNonX inst.m seen c) (c2 :: w'') + wordExtra2Aux inst.m false rest
          rw [ih (nextNonX inst.m seen c)]; omega
    intro base L hge; induction L generalizing base with
    | nil => simpa [joinMacroWithSentinels, wordExtra2Aux] using hs0_nil base hge false []
    | cons w L' ih =>
      rcases (by cases L' <;> simp [joinMacroWithSentinels] :
        ∃ rest', joinMacroWithSentinels (base + 1) L' = Sum.inl (base + 1) :: rest') with ⟨rest', hrest'⟩
      have htail := ih (base + 1) (by omega)
      rw [hrest', hs0_nil (base + 1) (by omega) false rest'] at htail
      rw [joinMacroWithSentinels, hrest', List.map_cons, List.sum_cons,
        hs0_nil base hge false (w ++ Sum.inl (base + 1) :: rest'),
        hpre (base + 1) (by omega) false w rest', htail]
  have hnonMx : ∀ (seen : Bool) (w : List MacroSymbol), wordExtra2Aux inst.m seen w ≤ 2 * zCoinSum inst.m τ w := by
    intro seen w; induction w generalizing seen with
    | nil => simp [wordExtra2Aux, zCoinSum]
    | cons c w' ih =>
      change symExtra2 inst.m seen c w'.head? + wordExtra2Aux inst.m (nextNonX inst.m seen c) w' ≤
        2 * (zCoin inst.m τ c + zCoinSum inst.m τ w')
      have hc : symExtra2 inst.m seen c w'.head? ≤ 2 * zCoin inst.m τ c := by
        cases c with | inr _ => simp [symExtra2] | inl a =>
          by_cases h1 : a = 5 * inst.m; · simp [symExtra2, zCoin, h1]; split_ifs <;> omega
          · by_cases h2 : a = 5 * inst.m + 1 <;> simp [symExtra2, zCoin, h1, h2]; split_ifs <;> omega
      have := ih (nextNonX inst.m seen c); omega
  rw [hsent_eq _ _ (le_refl _), sum_map_eq_sum_fin, Finset.mul_sum]
  have hbij : ∑ i : Fin ws.length, wordExtra2Aux inst.m false ws[i.1] =
      ∑ i : Fin (macro3DMBlocks inst).length, wordExtra2Aux inst.m false (ws[i.1]'(by rw [hlen]; exact i.2)) :=
    Finset.sum_bij (fun i _ => ⟨i.1, by rw [← hlen]; exact i.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun b _ => ⟨⟨b.1, by rw [hlen]; exact b.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  rw [hbij]; refine Finset.sum_le_sum fun i _ => ?_
  unfold blockExtraCoin; split_ifs with hmx
  · rcases hmx with ⟨x, hx, hX⟩; rcases hder i with ⟨_, hdi⟩; rw [hX] at hdi
    rcases elem_len3_cases hτ rfl (helem _ (List.getElem_mem _)) hdi with ⟨_, hwEq, _⟩ | hwEq
    · rw [hwEq]; simp [wordExtra2Aux, symExtra2]
    · have hne1 : 2 * inst.m + x ≠ 5 * inst.m := by omega
      have hne2 : 2 * inst.m + x ≠ 5 * inst.m + 1 := by omega
      have hnx : isNonXChar inst.m (2 * inst.m + x) = false := by simp [isNonXChar]; omega
      have hnxL : isNonXChar inst.m (5 * inst.m) = false := by simp [isNonXChar]; omega
      rw [hwEq]; simp [mWordX, wordExtra2Aux, symExtra2, nextNonX, zCoinSum, zCoin, hne1, hne2, hnx, hnxL]
  · simp only [Nat.sub_zero]; exact hnonMx false _

/-- Prefix `seenNonX` state at offset `t` inside slice `D₁[l ..)` starting from `seen = false`. -/
def seenBefore (m : ℕ) (D₁ : List MacroSymbol) (l : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => nextNonX m (seenBefore m D₁ l t) (D₁[l + t]?.getD (Sum.inr 0))

/-- Per-position doubled flank-coin score of position `i` inside interval `[l, r)` of `D₁`. -/
noncomputable def localExtra2 (m : ℕ) (D₁ : List MacroSymbol) (l r i : ℕ) : ℕ :=
  if l ≤ i ∧ i < r then
    symExtra2 m (seenBefore m D₁ l (i - l)) (D₁[i]?.getD (Sum.inr 0))
      (if i + 1 < r then D₁[i + 1]? else none)
  else 0

/-- Exact equivalence between summing `localExtra2` over `finInterval l r` and `wordExtra2Aux` on
`subslice D₁ l (r - l)`. -/
theorem sum_localExtra2_eq_wordExtra2Aux (m : ℕ) (D₁ : List MacroSymbol) {l r : ℕ}
    (hlr : l ≤ r) (hr : r ≤ D₁.length) :
    ∑ i ∈ finInterval l r, localExtra2 m D₁ l r i =
      wordExtra2Aux m false (subslice D₁ l (r - l)) := by
  have hgen : ∀ (n l0 : ℕ) (seen : Bool), l0 + n ≤ D₁.length →
      ∀ (f : ℕ → Bool), f 0 = seen →
        (∀ t, f (t + 1) = nextNonX m (f t) (D₁[l0 + t]?.getD (Sum.inr 0))) →
        ∑ i ∈ finInterval l0 (l0 + n),
          symExtra2 m (f (i - l0)) (D₁[i]?.getD (Sum.inr 0))
            (if i + 1 < l0 + n then D₁[i + 1]? else none) =
        wordExtra2Aux m seen (subslice D₁ l0 n) := by
    intro n; induction n with
    | zero =>
      intro l0 seen _ f _ _
      have hempty : finInterval l0 (l0 + 0) = ∅ := by
        ext i; simp only [mem_finInterval, Finset.notMem_empty, iff_false]; omega
      rw [hempty]; simp [subslice, wordExtra2Aux]
    | succ n ih =>
      intro l0 seen hle f hf0 hfstep
      have hsplit : finInterval l0 (l0 + (n + 1)) = insert l0 (finInterval (l0 + 1) (l0 + 1 + n)) := by
        ext i; simp only [mem_finInterval, Finset.mem_insert]; omega
      have hnot : l0 ∉ finInterval (l0 + 1) (l0 + 1 + n) := by simp only [mem_finInterval]; omega
      have hsub : subslice D₁ l0 (n + 1) = D₁[l0]'(by omega) :: subslice D₁ (l0 + 1) n := by
        simp only [subslice, List.drop_eq_getElem_cons (by omega : l0 < D₁.length), List.take_succ_cons]
      have hhead : (subslice D₁ (l0 + 1) n).head? = if l0 + 1 < l0 + (n + 1) then D₁[l0 + 1]? else none := by
        cases n with
        | zero => simp [subslice]
        | succ n' =>
          have h1 : l0 + 1 < D₁.length := by omega
          simp only [subslice, List.drop_eq_getElem_cons h1, List.take_succ_cons, List.head?_cons,
            List.getElem?_eq_getElem h1, show l0 + 1 < l0 + (n' + 1 + 1) by omega, ↓reduceIte]
      rw [hsplit, Finset.sum_insert hnot, hsub, wordExtra2Aux, Nat.sub_self, hf0,
        List.getElem?_eq_getElem (by omega : l0 < D₁.length), Option.getD_some, hhead]
      have htail := ih (l0 + 1) (nextNonX m seen (D₁[l0]'(by omega))) (by omega)
        (fun t => f (t + 1)) (by rw [hfstep, hf0, Nat.add_zero, List.getElem?_eq_getElem (by omega)]; rfl)
        (fun t => by rw [hfstep, show l0 + (t + 1) = l0 + 1 + t by omega])
      congr 1; rw [← htail]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_finInterval] at hi
      have hsub1 : i - l0 = (i - (l0 + 1)) + 1 := by omega
      have hlt : (i + 1 < l0 + (n + 1)) ↔ (i + 1 < l0 + 1 + n) := by omega
      simp only [hsub1, hlt]
  have h1 := hgen (r - l) l false (by omega) (seenBefore m D₁ l) rfl (fun _ => rfl)
  rw [show l + (r - l) = r by omega] at h1; rw [← h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_finInterval] at hi; simp [localExtra2, hi.1, hi.2]

/-- Exact sum of `symCost 2` over `finInterval l r` equals `wordCost 2 (subslice D₁ l (r - l))`. -/
theorem sum_symCost_eq_wordCost_subslice (D₁ : List MacroSymbol) {l r : ℕ}
    (hlr : l ≤ r) (hr : r ≤ D₁.length) :
    ∑ i ∈ finInterval l r, symCost 2 (D₁[i]?.getD (Sum.inr 0)) =
      wordCost 2 (subslice D₁ l (r - l)) := by
  have hgen : ∀ (n l0 : ℕ), l0 + n ≤ D₁.length →
      ∑ i ∈ finInterval l0 (l0 + n), symCost 2 (D₁[i]?.getD (Sum.inr 0)) =
        wordCost 2 (subslice D₁ l0 n) := by
    intro n; induction n with
    | zero =>
      intro l0 _; have hempty : finInterval l0 (l0 + 0) = ∅ := by
        ext i; simp only [mem_finInterval, Finset.notMem_empty, iff_false]; omega
      rw [hempty]; simp [subslice, wordCost]
    | succ n ih =>
      intro l0 hle
      have hsplit : finInterval l0 (l0 + (n + 1)) = insert l0 (finInterval (l0 + 1) (l0 + 1 + n)) := by
        ext i; simp only [mem_finInterval, Finset.mem_insert]; omega
      have hnot : l0 ∉ finInterval (l0 + 1) (l0 + 1 + n) := by simp only [mem_finInterval]; omega
      have hsub : subslice D₁ l0 (n + 1) = D₁[l0]'(by omega) :: subslice D₁ (l0 + 1) n := by
        simp only [subslice, List.drop_eq_getElem_cons (by omega : l0 < D₁.length), List.take_succ_cons]
      rw [hsplit, Finset.sum_insert hnot, hsub, wordCost, List.map_cons, List.sum_cons,
        List.getElem?_eq_getElem (by omega : l0 < D₁.length), Option.getD_some, ih (l0 + 1) (by omega)]; rfl
  have h1 := hgen (r - l) l (by omega); rwa [show l + (r - l) = r by omega] at h1

/-- Overlap deduction charged to the second interval `a = j + 1` whenever consecutive overlap
`O_j = I_j ∩ I_{j+1}` has `wordCost 2 O_j = 3` (a literal element word of length `3`). -/
noncomputable def ovDeduct {K : ℕ} (m : ℕ) (D₁ : List MacroSymbol) (l r : Fin K → ℕ)
    (a : Fin K) (i : ℕ) : ℕ :=
  if hpos : 0 < a.1 then
    if wordCost 2 (subslice D₁ (l a) (r ⟨a.1 - 1, by omega⟩ - l a)) = 3 then
      if D₁[l a]? = some (Sum.inl (5 * m)) then
        if i = l a ∨ i = l a + 2 then 1 else 0
      else if D₁[l a]? = some (Sum.inl (5 * m + 1)) then
        if i = l a then 2 else 0
      else
        if i = l a + 2 then 2 else 0
    else 0
  else 0

/-- Union of proper intervals `[l a, r a)` across `a : Fin K`. -/
def emdcpUnion {K : ℕ} (l r : Fin K → ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin K)).biUnion fun a => finInterval (l a) (r a)

/-- Amortized per-position dictionary/flank score `uScore` for `EMDCP`. -/
noncomputable def emdcpUScore {K : ℕ} (m : ℕ) (D₁ : List MacroSymbol) (l r : Fin K → ℕ) (i : ℕ) : ℕ :=
  if i ∉ emdcpUnion l r then 2 * symCost 2 (D₁[i]?.getD (Sum.inr 0))
  else ∑ a : Fin K, (localExtra2 m D₁ (l a) (r a) i - ovDeduct m D₁ l r a i)

/-- Amortized per-position small-overlap gap bonus `gapBonus` for `EMDCP`. -/
noncomputable def emdcpGapBonus {K : ℕ} (D₁ : List MacroSymbol) (l r : Fin K → ℕ) (i : ℕ) : ℕ :=
  ∑ j : Fin (K - 1),
    let w := wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩))
    if l ⟨j.1 + 1, by omega⟩ = i ∧ w ≤ 1 then 4 - 2 * w else 0

/-- Nested subslice infix lemma: `[l2, r2) ⊆ [l1, r1)` inside `D₁` yields an infix relation. -/
private theorem subslice_isInfix_of_le (D₁ : List MacroSymbol) {l1 r1 l2 r2 : ℕ}
    (hlo : l1 ≤ l2) (hhi : r2 ≤ r1) (hr1 : r1 ≤ D₁.length) :
    subslice D₁ l2 (r2 - l2) <:+: subslice D₁ l1 (r1 - l1) := by
  by_cases hle : l2 ≤ r2
  · refine ⟨subslice D₁ l1 (l2 - l1), subslice D₁ r2 (r1 - r2), ?_⟩
    apply List.ext_getElem
    · simp only [subslice, List.length_append, List.length_take, List.length_drop]; omega
    · intro t ht1 ht2
      have hL1 : (subslice D₁ l1 (l2 - l1)).length = l2 - l1 := by simp [subslice]; omega
      have hL2 : (subslice D₁ l2 (r2 - l2)).length = r2 - l2 := by simp [subslice]; omega
      by_cases c1 : t < l2 - l1
      · rw [List.getElem_append_left (by simp [hL1, hL2]; omega), List.getElem_append_left (by rw [hL1]; exact c1)]
        simp [subslice]
      · by_cases c2 : t < l2 - l1 + (r2 - l2)
        · rw [List.getElem_append_left (by simp [hL1, hL2]; omega), List.getElem_append_right (by rw [hL1]; omega)]
          simp only [subslice, List.getElem_take, List.getElem_drop]; congr 1
          have : (List.take (l2 - l1) (List.drop l1 D₁)).length = l2 - l1 := hL1; omega
        · rw [List.getElem_append_right (by simp [hL1, hL2]; omega)]
          simp only [subslice, List.getElem_take, List.getElem_drop, List.length_append]; congr 1
          have : (List.take (l2 - l1) (List.drop l1 D₁)).length = l2 - l1 := hL1
          have : (List.take (r2 - l2) (List.drop l2 D₁)).length = r2 - l2 := hL2; omega
  · rw [show r2 - l2 = 0 by omega]; simp [subslice]

/-- Every index in `emdcpUnion l r` lies in `Finset.range D₁.length`. -/
private theorem emdcp_union_subset_range {K : ℕ} {D₁ : List MacroSymbol} {l r : Fin K → ℕ}
    (hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length) : emdcpUnion l r ⊆ Finset.range D₁.length := fun i hi => by
  rcases Finset.mem_biUnion.mp hi with ⟨a, _, ha⟩
  exact Finset.mem_range.mpr (lt_of_lt_of_le (mem_finInterval.mp ha).2 (hlr a).2)

/-- Uncovered dictionary positions carry `emdcpUScore ≥ 2`. -/
private theorem emdcp_uScore_ge_two_of_not_mem {K m : ℕ} {D₁ : List MacroSymbol} {l r : Fin K → ℕ}
    {i : ℕ} (hnot : i ∉ emdcpUnion l r) : 2 ≤ emdcpUScore m D₁ l r i := by
  simp only [emdcpUScore]; split_ifs
  cases D₁[i]?.getD (Sum.inr 0) <;> simp [symCost]

/-- Indices strictly before `l ⟨0, _⟩` do not lie in `emdcpUnion l r`. -/
private theorem emdcp_not_mem_union_lt_l0 {K : ℕ} {l r : Fin K → ℕ}
    (hl : ∀ a b : Fin K, a.1 < b.1 → l a < l b) {a : Fin K} (ha0 : a.1 = 0) {i : ℕ} (hlt : i < l a) :
    i ∉ emdcpUnion l r := fun hm => by
  rcases Finset.mem_biUnion.mp hm with ⟨b, _, hb⟩; rw [mem_finInterval] at hb
  have hlb : l a ≤ l b := if h0 : b.1 = 0 then le_of_eq (congrArg l (Fin.ext (by omega)))
    else le_of_lt (hl a b (by omega))
  omega

/-- Length-`3` overlap characterization from `hOv`: yields `r j = l (j+1) + 3` and element characters. -/
private theorem emdcp_ov3_spec {K m : ℕ} {D₁ : List MacroSymbol} {l r : Fin K → ℕ}
    (hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length)
    (hOv : ∀ j : Fin (K - 1),
      let O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
      wordCost 2 O ≤ 3 ∧ (wordCost 2 O = 3 → ∃ v, IsElemWord m v ∧ O = v.map Sum.inl))
    {j : Fin (K - 1)}
    (h3 : wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) = 3) :
    r ⟨j.1, by omega⟩ = l ⟨j.1 + 1, by omega⟩ + 3 ∧
      ∃ v, IsElemWord m v ∧ ∃ hv3 : v.length = 3,
        ∀ t (ht : t < 3), D₁[l ⟨j.1 + 1, by omega⟩ + t]? = some (Sum.inl (v[t]'(by omega))) := by
  rcases (hOv j).2 h3 with ⟨v, hv, hOeq⟩
  have hv3 : v.length = 3 := by rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hlen := congrArg List.length hOeq
  simp only [subslice, List.length_take, List.length_drop, List.length_map, hv3] at hlen
  have hrl := (hlr ⟨j.1, by omega⟩).2; have hrEq : r ⟨j.1, by omega⟩ = l ⟨j.1 + 1, by omega⟩ + 3 := by omega
  refine ⟨hrEq, v, hv, hv3, fun t ht => ?_⟩
  have hget := congrArg (fun L => L[t]?) hOeq
  simp only [subslice, List.getElem?_take_of_lt (show t < r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩ by omega),
    List.getElem?_drop, List.getElem?_map, List.getElem?_eq_getElem (by omega : t < v.length), Option.map_some] at hget
  exact hget

/-- If the previous interval ends at `≤ i`, `ovDeduct` for interval `a` vanishes at `i`. -/
private theorem emdcp_ovDeduct_eq_zero_of_prev_le {K m : ℕ} {D₁ : List MacroSymbol} {l r : Fin K → ℕ}
    (hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length)
    (hOv : ∀ j : Fin (K - 1),
      let O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
      wordCost 2 O ≤ 3 ∧ (wordCost 2 O = 3 → ∃ v, IsElemWord m v ∧ O = v.map Sum.inl))
    {a : Fin K} {i : ℕ} (hprev : ∀ h : 0 < a.1, r ⟨a.1 - 1, by omega⟩ ≤ i) :
    ovDeduct m D₁ l r a i = 0 := by
  unfold ovDeduct
  by_cases hpos : 0 < a.1
  · simp only [hpos, ↓reduceDIte]
    by_cases h3 : wordCost 2 (subslice D₁ (l a) (r ⟨a.1 - 1, by omega⟩ - l a)) = 3
    · simp only [h3, ↓reduceIte]
      let j0 : Fin (K - 1) := ⟨a.1 - 1, by omega⟩
      have haEq : (⟨j0.1 + 1, by omega⟩ : Fin K) = a := Fin.ext (by dsimp only [j0]; omega)
      have h3' : wordCost 2 (subslice D₁ (l ⟨j0.1 + 1, by omega⟩)
          (r ⟨j0.1, by omega⟩ - l ⟨j0.1 + 1, by omega⟩)) = 3 := by simpa only [haEq] using h3
      have hrj0 := (emdcp_ov3_spec hlr hOv h3').1; simp only [haEq] at hrj0
      have hrj0' : r ⟨a.1 - 1, by omega⟩ = l a + 3 := hrj0
      have := hprev hpos; split_ifs <;> omega
    · simp only [h3, ↓reduceIte]
  · simp only [hpos, ↓reduceDIte]

/-- Minimal covering interval `a0` for `i ∈ emdcpUnion l r`, automatically satisfying `ovDeduct = 0`. -/
private theorem emdcp_first_cover {K m : ℕ} {D₁ : List MacroSymbol} {l r : Fin K → ℕ}
    (hl : ∀ a b : Fin K, a.1 < b.1 → l a < l b)
    (hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length)
    (hOv : ∀ j : Fin (K - 1),
      let O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
      wordCost 2 O ≤ 3 ∧ (wordCost 2 O = 3 → ∃ v, IsElemWord m v ∧ O = v.map Sum.inl))
    {i : ℕ} (hiU : i ∈ emdcpUnion l r) :
    ∃ a0 : Fin K, l a0 ≤ i ∧ i < r a0 ∧
      (∀ b : Fin K, b.1 < a0.1 → ¬ (l b ≤ i ∧ i < r b)) ∧ ovDeduct m D₁ l r a0 i = 0 := by
  classical
  have hex : ∃ n, ∃ h : n < K, l ⟨n, h⟩ ≤ i ∧ i < r ⟨n, h⟩ := by
    rcases Finset.mem_biUnion.mp hiU with ⟨a, _, ha⟩; exact ⟨a.1, a.2, mem_finInterval.mp ha⟩
  let n0 := Nat.find hex
  rcases Nat.find_spec hex with ⟨hn0, hlo, hhi⟩
  let a0 : Fin K := ⟨n0, hn0⟩
  have hmin : ∀ b : Fin K, b.1 < a0.1 → ¬ (l b ≤ i ∧ i < r b) := fun b hb h => Nat.find_min hex hb ⟨b.2, h⟩
  refine ⟨a0, hlo, hhi, hmin, emdcp_ovDeduct_eq_zero_of_prev_le hlr hOv fun hpos => ?_⟩
  have hpos0 : 0 < n0 := hpos
  have hpl := hl ⟨a0.1 - 1, by omega⟩ a0 (by dsimp only [a0]; omega)
  have hni := hmin ⟨a0.1 - 1, by omega⟩ (by dsimp only [a0]; omega)
  change l a0 ≤ i at hlo; omega

/-- Any `5*m` or `5*m + 1` position in `D₁` contributes `≥ 1` to `emdcpUScore`. -/
private theorem emdcp_uScore_pos_of_Z {K m : ℕ} {D₁ : List MacroSymbol} {l r : Fin K → ℕ}
    (hl : ∀ a b : Fin K, a.1 < b.1 → l a < l b) (hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length)
    (hOv : ∀ j : Fin (K - 1),
      let O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
      wordCost 2 O ≤ 3 ∧ (wordCost 2 O = 3 → ∃ v, IsElemWord m v ∧ O = v.map Sum.inl))
    {i : ℕ} (hch : D₁[i]? = some (Sum.inl (5 * m)) ∨ D₁[i]? = some (Sum.inl (5 * m + 1))) :
    1 ≤ emdcpUScore m D₁ l r i := by
  by_cases hiU : i ∈ emdcpUnion l r
  · rcases emdcp_first_cover hl hlr hOv hiU with ⟨a0, hlo, hhi, _, hded0⟩
    have hloc1 : 1 ≤ localExtra2 m D₁ (l a0) (r a0) i := by
      simp only [localExtra2, hlo, hhi, and_self, ↓reduceIte]
      rcases hch with h | h <;> simp [h, symExtra2] <;> split_ifs <;> omega
    simp only [emdcpUScore, hiU, not_true_eq_false, ↓reduceIte]
    have := Finset.single_le_sum (f := fun b : Fin K => localExtra2 m D₁ (l b) (r b) i - ovDeduct m D₁ l r b i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a0); omega
  · have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁) hiU; omega

/-- Single-term lower bound for `emdcpGapBonus` at `l (j + 1)` when `wordCost 2 O_j ≤ 1`. -/
private theorem emdcp_gapBonus_ge {K : ℕ} {D₁ : List MacroSymbol} {l r : Fin K → ℕ} (j : Fin (K - 1))
    (hw : wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) ≤ 1) :
    4 - 2 * wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) ≤
      emdcpGapBonus D₁ l r (l ⟨j.1 + 1, by omega⟩) := by
  unfold emdcpGapBonus
  have h1 := Finset.single_le_sum
    (f := fun j' : Fin (K - 1) =>
      if l ⟨j'.1 + 1, by omega⟩ = l ⟨j.1 + 1, by omega⟩ ∧
        wordCost 2 (subslice D₁ (l ⟨j'.1 + 1, by omega⟩) (r ⟨j'.1, by omega⟩ - l ⟨j'.1 + 1, by omega⟩)) ≤ 1
      then 4 - 2 * wordCost 2 (subslice D₁ (l ⟨j'.1 + 1, by omega⟩) (r ⟨j'.1, by omega⟩ - l ⟨j'.1 + 1, by omega⟩))
      else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simpa [hw] using h1

/-- If `r a = p` and `p ∈ emdcpUnion l r`, the very next interval `a + 1` covers `p`. -/
private theorem emdcp_next_cover {K m : ℕ} {D₁ : List MacroSymbol} {l r : Fin K → ℕ}
    (hl : ∀ a b : Fin K, a.1 < b.1 → l a < l b) (hr : ∀ a b : Fin K, a.1 < b.1 → r a < r b)
    (hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length)
    (hOv : ∀ j : Fin (K - 1),
      let O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
      wordCost 2 O ≤ 3 ∧ (wordCost 2 O = 3 → ∃ v, IsElemWord m v ∧ O = v.map Sum.inl))
    {a : Fin K} {p : ℕ} (hra : r a = p) (hpU : p ∈ emdcpUnion l r) :
    ∃ h : a.1 + 1 < K, l ⟨a.1 + 1, h⟩ ≤ p ∧ p < r ⟨a.1 + 1, h⟩ := by
  rcases emdcp_first_cover hl hlr hOv hpU with ⟨b, hlb, hrb, hmin, _⟩
  have hab : a.1 < b.1 := by
    by_contra hle; by_cases heq : b.1 = a.1
    · have : b = a := Fin.ext heq; subst this; omega
    · have := hr b a (by omega); omega
  have hba1 : b.1 = a.1 + 1 := by
    by_contra hne; have ha1b : a.1 + 1 < b.1 := by omega
    have := hr a ⟨a.1 + 1, by omega⟩ (by simp); have := hl ⟨a.1 + 1, by omega⟩ b ha1b
    exact hmin ⟨a.1 + 1, by omega⟩ ha1b ⟨by omega, by omega⟩
  have hEq : (⟨a.1 + 1, by omega⟩ : Fin K) = b := Fin.ext hba1.symm
  exact ⟨by omega, hEq ▸ hlb, hEq ▸ hrb⟩

/-- Short subslice `wordCost 2` evaluators for literal lengths `1` and `2`. -/
private theorem wordCost_subslice_lit1 {D₁ : List MacroSymbol} {p a : ℕ}
    (hp : D₁[p]? = some (Sum.inl a)) : wordCost 2 (subslice D₁ p 1) = 1 := by
  have hlt : p < D₁.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hp; cases hp
  have hd : D₁[p]'hlt = Sum.inl a := by rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hp; exact hp
  simp [subslice, List.drop_eq_getElem_cons hlt, hd, wordCost, symCost]

/-- Short subslice `wordCost 2` evaluator for two consecutive literals. -/
private theorem wordCost_subslice_lit2 {D₁ : List MacroSymbol} {p a b : ℕ}
    (hp0 : D₁[p]? = some (Sum.inl a)) (hp1 : D₁[p + 1]? = some (Sum.inl b)) :
    wordCost 2 (subslice D₁ p 2) = 2 := by
  have hlt1 : p + 1 < D₁.length := by by_contra hge; rw [List.getElem?_eq_none (by omega)] at hp1; cases hp1
  have hlt0 : p < D₁.length := by omega
  have hd0 : D₁[p]'hlt0 = Sum.inl a := by rw [List.getElem?_eq_getElem hlt0, Option.some.injEq] at hp0; exact hp0
  have hd1 : D₁[p + 1]'hlt1 = Sum.inl b := by rw [List.getElem?_eq_getElem hlt1, Option.some.injEq] at hp1; exact hp1
  simp [subslice, List.drop_eq_getElem_cons hlt0, List.drop_eq_getElem_cons hlt1, hd0, hd1, wordCost, symCost]

/-- Key `EMDCP` amortized-scoring budget lemma: combining `ovDeduct`, `emdcpUScore`, and
`emdcpGapBonus` yields `∑ i < D₁.length, (uScore i + gapBonus i) ≤ 4 * m` and `|badOv| ≤ 8 * m`. -/
theorem emdcp_uScore_budget_le {K m : ℕ} (hK : 1 ≤ K) (D₁ : List MacroSymbol) (l r : Fin K → ℕ)
    (hl : ∀ a b : Fin K, a.1 < b.1 → l a < l b) (hr : ∀ a b : Fin K, a.1 < b.1 → r a < r b)
    (hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length)
    (hlr_lt : ∀ a : Fin K, l a < r a)
    (hOv : ∀ j : Fin (K - 1),
      let O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
      wordCost 2 O ≤ 3 ∧ (wordCost 2 O = 3 → ∃ v, IsElemWord m v ∧ O = v.map Sum.inl))
    (hBudget :
      2 * (∑ i ∈ (Finset.range D₁.length) \ emdcpUnion l r,
          symCost 2 (D₁[i]?.getD (Sum.inr 0))) +
        (∑ a : Fin K, ∑ i ∈ finInterval (l a) (r a), localExtra2 m D₁ (l a) (r a) i) +
        4 * (K - 1) ≤
      4 * m + 2 * ∑ j : Fin (K - 1),
        wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩))) :
    (∀ a : Fin K, ∀ i, ovDeduct m D₁ l r a i ≤ localExtra2 m D₁ (l a) (r a) i) ∧
    (∑ i ∈ Finset.range D₁.length, (emdcpUScore m D₁ l r i + emdcpGapBonus D₁ l r i) ≤ 4 * m) ∧
    ((Finset.univ.filter fun j : Fin (K - 1) =>
      wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) = 3).card ≤
      8 * m) := by
  classical
  let O_of : Fin (K - 1) → List MacroSymbol := fun j =>
    subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
  have hUsub : emdcpUnion l r ⊆ Finset.range D₁.length := emdcp_union_subset_range hlr
  have hDedLe : ∀ (a : Fin K) (i : ℕ), ovDeduct m D₁ l r a i ≤ localExtra2 m D₁ (l a) (r a) i := fun a i => by
    unfold ovDeduct; by_cases hpos : 0 < a.1 <;> simp only [hpos, ↓reduceDIte]
    · by_cases h3 : wordCost 2 (subslice D₁ (l a) (r ⟨a.1 - 1, by omega⟩ - l a)) = 3 <;>
        simp only [h3, ↓reduceIte]
      · let j : Fin (K - 1) := ⟨a.1 - 1, by omega⟩
        have haEq : (⟨j.1 + 1, by omega⟩ : Fin K) = a := Fin.ext (by dsimp only [j]; omega)
        have h3' : wordCost 2 (O_of j) = 3 := by simpa only [O_of, haEq] using h3
        rcases emdcp_ov3_spec hlr hOv h3' with ⟨hrj, v, hv, _, hget⟩
        simp only [haEq] at hrj hget
        have hra : l a + 3 < r a := by have := hr ⟨j.1, by omega⟩ a (by dsimp only [j]; omega); omega
        have hget0 := hget 0 (by decide); simp only [Nat.add_zero] at hget0
        have hget1 := hget 1 (by decide); have hget2 := hget 2 (by decide)
        rcases hv with ⟨w, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨y, hy, rfl⟩
        · simp only [mWordW, List.getElem_cons_zero, List.getElem_cons_succ] at hget0 hget1 hget2
          simp only [hget0, Option.some.injEq, Sum.inl.injEq, show 2 * w ≠ 5 * m by omega,
            show 2 * w ≠ 5 * m + 1 by omega, ↓reduceIte]
          split_ifs with hi
          · subst hi
            have hs0 : seenBefore m D₁ (l a) 2 = true := by
              simp only [seenBefore, Nat.add_zero, hget0, hget1, Option.getD_some, nextNonX,
                show ¬ 5 * m + 2 ≤ 2 * w by omega, show ¬ 5 * m + 2 ≤ 2 * w + 1 by omega,
                show isNonXChar m (2 * w + 1) = true by simp [isNonXChar]; omega, Bool.or_true, ↓reduceIte]
            simp [localExtra2, show l a ≤ l a + 2 ∧ l a + 2 < r a by omega, hs0, hget2, symExtra2]
          · exact Nat.zero_le _
        · simp only [mWordX, List.getElem_cons_zero, List.getElem_cons_succ] at hget0 hget1 hget2
          simp only [hget0, ↓reduceIte]; split_ifs with hi
          · rcases hi with rfl | rfl
            · simp [localExtra2, show l a ≤ l a ∧ l a < r a by omega, hget0, symExtra2]; split_ifs <;> omega
            · simp [localExtra2, show l a ≤ l a + 2 ∧ l a + 2 < r a by omega, hget2, symExtra2]; split_ifs <;> omega
          · exact Nat.zero_le _
        · simp only [mWordY, List.getElem_cons_zero, List.getElem_cons_succ] at hget0 hget1 hget2
          simp only [hget0, Option.some.injEq, Sum.inl.injEq, show 5 * m + 1 ≠ 5 * m by omega, ↓reduceIte]
          split_ifs with hi
          · subst hi; simp [localExtra2, show l a ≤ l a ∧ l a < r a by omega,
              show l a + 1 < r a by omega, hget0, hget1, symExtra2, hy]
          · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hDedSum : ∀ a : Fin K, ∑ i ∈ Finset.range D₁.length, ovDeduct m D₁ l r a i =
      if 0 < a.1 then if wordCost 2 (subslice D₁ (l a) (r ⟨a.1 - 1, by omega⟩ - l a)) = 3 then 2 else 0 else 0 :=
    fun a => by
      unfold ovDeduct; by_cases hpos : 0 < a.1
      · simp only [hpos, ↓reduceDIte, ↓reduceIte]
        by_cases h3 : wordCost 2 (subslice D₁ (l a) (r ⟨a.1 - 1, by omega⟩ - l a)) = 3
        · simp only [h3, ↓reduceIte]
          let j : Fin (K - 1) := ⟨a.1 - 1, by omega⟩
          have haEq : (⟨j.1 + 1, by omega⟩ : Fin K) = a := Fin.ext (by dsimp only [j]; omega)
          have h3' : wordCost 2 (O_of j) = 3 := by simpa only [O_of, haEq] using h3
          have hrj := (emdcp_ov3_spec hlr hOv h3').1; simp only [haEq] at hrj
          have hla2 : l a + 2 < D₁.length := by
            have := hr ⟨j.1, by omega⟩ a (by dsimp only [j]; omega); have := (hlr a).2; omega
          split_ifs
          · have hpair : (Finset.range D₁.length).filter (fun i => i = l a ∨ i = l a + 2) = {l a, l a + 2} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega
            rw [Finset.sum_ite, Finset.sum_const_zero, Nat.add_zero, hpair, Finset.sum_const]
            rw [smul_eq_mul, Nat.mul_one, Finset.card_pair (by omega)]
          · simp [Finset.mem_range, show l a < D₁.length by omega]
          · simp [Finset.mem_range, hla2]
        · simp only [h3, ↓reduceIte, Finset.sum_const_zero]
      · simp only [hpos, ↓reduceDIte, ↓reduceIte, Finset.sum_const_zero]
  have hDedTot : ∑ a : Fin K, ∑ i ∈ Finset.range D₁.length, ovDeduct m D₁ l r a i =
      ∑ j : Fin (K - 1), if wordCost 2 (O_of j) = 3 then 2 else 0 := by
    simp only [hDedSum]; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin K => 0 < a.1)]
    have hz : ∑ a ∈ Finset.univ.filter (fun a : Fin K => ¬ 0 < a.1),
        (if 0 < a.1 then if wordCost 2 (subslice D₁ (l a) (r ⟨a.1 - 1, by omega⟩ - l a)) = 3 then 2 else 0
         else 0) = 0 := Finset.sum_eq_zero fun a ha => by simp [(Finset.mem_filter.mp ha).2]
    rw [hz, Nat.add_zero]
    refine Finset.sum_bij (fun a ha => ⟨a.1 - 1, by have := (Finset.mem_filter.mp ha).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a1 ha1 a2 ha2 h => Fin.ext (by
        have := (Finset.mem_filter.mp ha1).2; have := (Finset.mem_filter.mp ha2).2; have := Fin.mk.inj h; omega))
      (fun j _ => ⟨⟨j.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩)
      (fun a ha => by
        have hpa : 0 < a.1 := (Finset.mem_filter.mp ha).2
        have hEq : (⟨a.1 - 1 + 1, by omega⟩ : Fin K) = a := Fin.ext (by dsimp only; omega)
        simp only [O_of, hEq, hpa, ↓reduceIte])
  have hUSum : (∑ i ∈ Finset.range D₁.length, emdcpUScore m D₁ l r i) +
      (∑ j : Fin (K - 1), if wordCost 2 (O_of j) = 3 then 2 else 0) =
      2 * (∑ i ∈ (Finset.range D₁.length) \ emdcpUnion l r, symCost 2 (D₁[i]?.getD (Sum.inr 0))) +
      ∑ a : Fin K, ∑ i ∈ finInterval (l a) (r a), localExtra2 m D₁ (l a) (r a) i := by
    have hsp := Finset.sum_sdiff hUsub (f := emdcpUScore m D₁ l r)
    have hOut : ∑ i ∈ (Finset.range D₁.length) \ emdcpUnion l r, emdcpUScore m D₁ l r i =
        2 * ∑ i ∈ (Finset.range D₁.length) \ emdcpUnion l r, symCost 2 (D₁[i]?.getD (Sum.inr 0)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by simp [emdcpUScore, (Finset.mem_sdiff.mp hi).2]
    have hIn : ∑ i ∈ emdcpUnion l r, emdcpUScore m D₁ l r i = ∑ i ∈ Finset.range D₁.length,
        ∑ a : Fin K, (localExtra2 m D₁ (l a) (r a) i - ovDeduct m D₁ l r a i) := by
      rw [Finset.sum_congr rfl
        (g := fun i => ∑ a : Fin K, (localExtra2 m D₁ (l a) (r a) i - ovDeduct m D₁ l r a i))
        fun i hi => by simp [emdcpUScore, hi]]
      refine Finset.sum_subset hUsub fun i _ hnot => Finset.sum_eq_zero fun a _ => ?_
      have hni : ¬ (l a ≤ i ∧ i < r a) :=
        fun h => hnot (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, mem_finInterval.mpr h⟩)
      have h0 : localExtra2 m D₁ (l a) (r a) i = 0 := by simp [localExtra2, hni]
      have := hDedLe a i; omega
    have hSwap : (∑ i ∈ Finset.range D₁.length, ∑ a : Fin K,
          (localExtra2 m D₁ (l a) (r a) i - ovDeduct m D₁ l r a i)) +
        ∑ a : Fin K, ∑ i ∈ Finset.range D₁.length, ovDeduct m D₁ l r a i =
        ∑ a : Fin K, ∑ i ∈ finInterval (l a) (r a), localExtra2 m D₁ (l a) (r a) i := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hDedLe a i)]
      symm; refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (mem_finInterval.mp hi).2
        (hlr a).2)) fun i _ hnot => by simp only [mem_finInterval] at hnot; simp [localExtra2, hnot]
    rw [← hsp, hOut, hIn, ← hDedTot]; omega
  have hGapSum : ∑ i ∈ Finset.range D₁.length, emdcpGapBonus D₁ l r i =
      ∑ j : Fin (K - 1), if wordCost 2 (O_of j) ≤ 1 then 4 - 2 * wordCost 2 (O_of j) else 0 := by
    unfold emdcpGapBonus; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    have hlt := lt_of_lt_of_le (hlr_lt ⟨j.1 + 1, by omega⟩) (hlr ⟨j.1 + 1, by omega⟩).2
    change ∑ x ∈ Finset.range D₁.length,
      (if l ⟨j.1 + 1, by omega⟩ = x ∧ wordCost 2 (O_of j) ≤ 1 then 4 - 2 * wordCost 2 (O_of j) else 0) = _
    split_ifs with hw <;> simp [hw, Finset.mem_range, hlt]
  have hGapId : (∑ j : Fin (K - 1), if wordCost 2 (O_of j) ≤ 1 then 4 - 2 * wordCost 2 (O_of j) else 0) +
      2 * (∑ j : Fin (K - 1), wordCost 2 (O_of j)) =
      4 * (K - 1) + ∑ j : Fin (K - 1), if wordCost 2 (O_of j) = 3 then 2 else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, show 4 * (K - 1) = ∑ _j : Fin (K - 1), 4 by simp [Nat.mul_comm],
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by have : wordCost 2 (O_of j) ≤ 3 := (hOv j).1; split_ifs <;> omega
  have hMainLe : ∑ i ∈ Finset.range D₁.length, (emdcpUScore m D₁ l r i + emdcpGapBonus D₁ l r i) ≤ 4 * m := by
    rw [Finset.sum_add_distrib]; dsimp only [O_of] at hUSum hGapSum hGapId; omega
  refine ⟨hDedLe, hMainLe, ?_⟩
  set badOv := Finset.univ.filter fun j : Fin (K - 1) => wordCost 2 (O_of j) = 3
  let bSet (d : ℕ) := badOv.filter fun j =>
    l ⟨j.1 + 1, by omega⟩ + d < D₁.length ∧ 1 ≤ emdcpUScore m D₁ l r (l ⟨j.1 + 1, by omega⟩ + d)
  have hCardB : ∀ d : ℕ, (bSet d).card ≤ 4 * m := fun d => by
    have hInj : Set.InjOn (fun j : Fin (K - 1) => l ⟨j.1 + 1, by omega⟩ + d) (bSet d : Set (Fin (K - 1))) := by
      intro a _ b _ hEq; dsimp only at hEq; by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hl ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ (by dsimp; omega); omega
      · have := hl ⟨b.1 + 1, by omega⟩ ⟨a.1 + 1, by omega⟩ (by dsimp; omega); omega
    calc (bSet d).card = ((bSet d).image fun j => l ⟨j.1 + 1, by omega⟩ + d).card :=
          (Finset.card_image_of_injOn hInj).symm
      _ ≤ ∑ i ∈ (bSet d).image (fun j => l ⟨j.1 + 1, by omega⟩ + d),
            (emdcpUScore m D₁ l r i + emdcpGapBonus D₁ l r i) := by
          rw [← Nat.mul_one (Finset.card _), ← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩; have := (Finset.mem_filter.mp hj).2.2; omega
      _ ≤ ∑ i ∈ Finset.range D₁.length, (emdcpUScore m D₁ l r i + emdcpGapBonus D₁ l r i) :=
          Finset.sum_le_sum_of_subset fun i hi => by
            rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.1
      _ ≤ 4 * m := hMainLe
  have hcov : badOv ⊆ bSet 0 ∪ bSet 2 := fun j hj => by
    rcases emdcp_ov3_spec hlr hOv (Finset.mem_filter.mp hj).2 with ⟨hrj, v, hv, _, hget⟩
    have := hr ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (by simp); have := (hlr ⟨j.1 + 1, by omega⟩).2
    have hget0 := hget 0 (by decide); have hget2 := hget 2 (by decide)
    rcases hv with ⟨w, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨y, _, rfl⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hj, by omega, emdcp_uScore_pos_of_Z hl hlr hOv (Or.inl hget2)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hj, by omega, emdcp_uScore_pos_of_Z hl hlr hOv (Or.inl hget0)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hj, by omega, emdcp_uScore_pos_of_Z hl hlr hOv (Or.inr hget0)⟩)
  have := Finset.card_le_card hcov; have := Finset.card_union_le (bSet 0) (bSet 2)
  have := hCardB 0; have := hCardB 2; omega

/-- Helper lemma (1 of 2) for `EMDCP` extraction: from `∑ (emdcpUScore + emdcpGapBonus) ≤ 4 * m`
and literal `M_w`, `M_x`, `M_y` windows in `D₁`, proves exact saturation `= 2` on every `M_w`/`M_y`
window, `0` outside, and injective matching `wOf, yOf` aligning `kX x = iW (wOf x) + 2` and
`kX x + 2 = jY (yOf x)`. -/
theorem emdcp_window_saturation {K m : ℕ} (D₁ : List MacroSymbol) (l r : Fin K → ℕ)
    (hl : ∀ a b : Fin K, a.1 < b.1 → l a < l b) (hr : ∀ a b : Fin K, a.1 < b.1 → r a < r b)
    (hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length)
    (hOv : ∀ j : Fin (K - 1),
      let O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
      wordCost 2 O ≤ 3 ∧ (wordCost 2 O = 3 → ∃ v, IsElemWord m v ∧ O = v.map Sum.inl))
    (hMainLe : ∑ i ∈ Finset.range D₁.length, (emdcpUScore m D₁ l r i + emdcpGapBonus D₁ l r i) ≤ 4 * m)
    (hLitW : ∀ w : Fin m, (mWordW m w.1).map Sum.inl <:+: D₁)
    (hLitX : ∀ x : Fin m, (mWordX m x.1).map Sum.inl <:+: D₁)
    (hLitY : ∀ y : Fin m, (mWordY m y.1).map Sum.inl <:+: D₁) :
    ∃ (kX : Fin m → ℕ) (wOf yOf : Fin m → Fin m), Function.Injective wOf ∧ Function.Injective yOf ∧
      ∀ x : Fin m,
        2 ≤ kX x ∧ kX x + 4 < D₁.length ∧
        D₁[kX x - 1]? = some (Sum.inl (2 * (wOf x).1 + 1)) ∧
        D₁[kX x]? = some (Sum.inl (5 * m)) ∧
        D₁[kX x + 1]? = some (Sum.inl (2 * m + x.1)) ∧
        D₁[kX x + 2]? = some (Sum.inl (5 * m + 1)) ∧
        D₁[kX x + 3]? = some (Sum.inl (3 * m + 2 * (yOf x).1)) ∧
        (emdcpUScore m D₁ l r (kX x + 1) + emdcpGapBonus D₁ l r (kX x + 1) = 0) ∧
        (emdcpUScore m D₁ l r (kX x - 1) + emdcpGapBonus D₁ l r (kX x - 1) +
          (emdcpUScore m D₁ l r (kX x) + emdcpGapBonus D₁ l r (kX x)) ≤ 2) ∧
        (emdcpUScore m D₁ l r (kX x + 2) + emdcpGapBonus D₁ l r (kX x + 2) +
          (emdcpUScore m D₁ l r (kX x + 3) + emdcpGapBonus D₁ l r (kX x + 3)) ≤ 2) := by
  classical
  let sc : ℕ → ℕ := fun i => emdcpUScore m D₁ l r i + emdcpGapBonus D₁ l r i
  have hInfixPos : ∀ {u : List ℕ}, u.map Sum.inl <:+: D₁ →
      ∃ p, p + u.length ≤ D₁.length ∧ ∀ t (ht : t < u.length), D₁[p + t]? = some (Sum.inl u[t]) :=
    fun {u} ⟨pre, _, hEq⟩ => ⟨pre.length,
      by have := congrArg List.length hEq; simp only [List.length_append, List.length_map] at this; omega,
      fun t ht => by
        rw [← hEq, List.append_assoc, List.getElem?_append_right (Nat.le_add_right pre.length t),
          Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [ht]),
          List.getElem?_map, List.getElem?_eq_getElem ht]; rfl⟩
  have hInfix3 : ∀ {u : List ℕ} (h : u.map Sum.inl <:+: D₁) (_ : u.length = 3),
      let p := Classical.choose (hInfixPos h)
      p + 3 ≤ D₁.length ∧ D₁[p]? = some (Sum.inl u[0]) ∧
        D₁[p + 1]? = some (Sum.inl u[1]) ∧ D₁[p + 2]? = some (Sum.inl u[2]) := fun {u} h hu3 => by
    rcases Classical.choose_spec (hInfixPos h) with ⟨h1, h2⟩
    exact ⟨by omega, h2 0 (by omega), h2 1 (by omega), h2 2 (by omega)⟩
  let iW : Fin m → ℕ := fun w => Classical.choose (hInfixPos (hLitW w))
  let kX : Fin m → ℕ := fun x => Classical.choose (hInfixPos (hLitX x))
  let jY : Fin m → ℕ := fun y => Classical.choose (hInfixPos (hLitY y))
  have hiW : ∀ w : Fin m, iW w + 3 ≤ D₁.length ∧
      D₁[iW w]? = some (Sum.inl (2 * w.1)) ∧ D₁[iW w + 1]? = some (Sum.inl (2 * w.1 + 1)) ∧
      D₁[iW w + 2]? = some (Sum.inl (5 * m)) := fun w => by simpa [iW, mWordW] using hInfix3 (hLitW w) rfl
  have hkX : ∀ x : Fin m, kX x + 3 ≤ D₁.length ∧
      D₁[kX x]? = some (Sum.inl (5 * m)) ∧ D₁[kX x + 1]? = some (Sum.inl (2 * m + x.1)) ∧
      D₁[kX x + 2]? = some (Sum.inl (5 * m + 1)) := fun x => by simpa [kX, mWordX] using hInfix3 (hLitX x) rfl
  have hjY : ∀ y : Fin m, jY y + 3 ≤ D₁.length ∧
      D₁[jY y]? = some (Sum.inl (5 * m + 1)) ∧ D₁[jY y + 1]? = some (Sum.inl (3 * m + 2 * y.1)) ∧
      D₁[jY y + 2]? = some (Sum.inl (3 * m + 2 * y.1 + 1)) :=
    fun y => by simpa [jY, mWordY] using hInfix3 (hLitY y) rfl
  have hW_ge2 : ∀ w : Fin m, 2 ≤ sc (iW w) + sc (iW w + 1) + sc (iW w + 2) := fun w => by
    rcases hiW w with ⟨_, _, h1, h2⟩
    by_cases hU2 : iW w + 2 ∈ emdcpUnion l r
    · rcases emdcp_first_cover hl hlr hOv hU2 with ⟨a, hla, hra, hmin, hded0⟩
      by_cases hlt : l a ≤ iW w + 1
      · have hs : seenBefore m D₁ (l a) (iW w + 2 - l a) = true := by
          rw [show iW w + 2 - l a = (iW w + 1 - l a) + 1 by omega, seenBefore,
            show l a + (iW w + 1 - l a) = iW w + 1 by omega, h1, Option.getD_some, nextNonX]
          have := w.2; simp [show ¬ 5 * m + 2 ≤ 2 * w.1 + 1 by omega, isNonXChar]; omega
        have hloc2 : localExtra2 m D₁ (l a) (r a) (iW w + 2) = 2 := by simp [localExtra2, hla, hra, hs, h2, symExtra2]
        have hu := Finset.single_le_sum (f := fun b : Fin K => localExtra2 m D₁ (l b) (r b) (iW w + 2) -
          ovDeduct m D₁ l r b (iW w + 2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        simp only [sc, emdcpUScore, hU2, not_true_eq_false, ↓reduceIte] at *; omega
      · have hlaEq : l a = iW w + 2 := by omega
        by_cases ha0 : a.1 = 0
        · have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁)
            (emdcp_not_mem_union_lt_l0 (r := r) hl ha0 (i := iW w + 1) (by omega))
          dsimp only [sc]; omega
        · let j : Fin (K - 1) := ⟨a.1 - 1, by omega⟩
          have haEq : (⟨j.1 + 1, by omega⟩ : Fin K) = a := Fin.ext (by dsimp only [j]; omega)
          have := hl ⟨j.1, by omega⟩ a (by dsimp only [j]; omega)
          have := hmin ⟨j.1, by omega⟩ (by dsimp only [j]; omega)
          have hw0 : wordCost 2
              (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) = 0 := by
            simp [haEq, show r ⟨j.1, by omega⟩ - l a = 0 by omega, subslice, wordCost]
          have hgb := emdcp_gapBonus_ge j (by rw [hw0]; decide); rw [hw0, haEq, hlaEq] at hgb; dsimp only [sc]; omega
    · have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁) hU2; dsimp only [sc]; omega
  have hY_ge2 : ∀ y : Fin m, 2 ≤ sc (jY y) + sc (jY y + 1) + sc (jY y + 2) := fun y => by
    rcases hjY y with ⟨_, h0, h1, _⟩
    by_cases hU0 : jY y ∈ emdcpUnion l r
    · rcases emdcp_first_cover hl hlr hOv hU0 with ⟨a, hla, hra, _, hded0⟩
      by_cases hlt : jY y + 1 < r a
      · have hloc2 : localExtra2 m D₁ (l a) (r a) (jY y) = 2 := by
          simp [localExtra2, hla, hra, hlt, h0, h1, symExtra2, y.2]
        have hu := Finset.single_le_sum (f := fun b : Fin K => localExtra2 m D₁ (l b) (r b) (jY y) -
          ovDeduct m D₁ l r b (jY y)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        simp only [sc, emdcpUScore, hU0, not_true_eq_false, ↓reduceIte] at *; omega
      · have hraEq : r a = jY y + 1 := by omega
        by_cases hU1 : jY y + 1 ∈ emdcpUnion l r
        · rcases emdcp_next_cover hl hr hlr hOv hraEq hU1 with ⟨ha1, hla1, hra1⟩
          let j : Fin (K - 1) := ⟨a.1, by omega⟩; have hja : (⟨j.1, by omega⟩ : Fin K) = a := Fin.ext rfl
          have hl1 : l ⟨j.1 + 1, by omega⟩ ≤ jY y + 1 := hla1; have hr1 : jY y + 1 < r ⟨j.1 + 1, by omega⟩ := hra1
          by_cases heq0 : l ⟨j.1 + 1, by omega⟩ = jY y + 1
          · have hw0 : wordCost 2
                (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) = 0 := by
              simp [hja, hraEq, heq0, subslice, wordCost]
            have hgb := emdcp_gapBonus_ge j (by rw [hw0]; decide); rw [hw0, heq0] at hgb; dsimp only [sc]; omega
          · by_cases heq1 : l ⟨j.1 + 1, by omega⟩ = jY y
            · have hw1 : wordCost 2
                  (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) = 1 := by
                rw [hja, hraEq, heq1, show jY y + 1 - jY y = 1 by omega]; exact wordCost_subslice_lit1 h0
              have hgb := emdcp_gapBonus_ge j (by rw [hw1]); rw [hw1, heq1] at hgb; dsimp only [sc]; omega
            · have hl_lt : l ⟨j.1 + 1, by omega⟩ < jY y := by omega
              have hlocA1 : 1 ≤ localExtra2 m D₁ (l a) (r a) (jY y) := by
                simp only [localExtra2, hla, hra, and_self, ↓reduceIte, h0, Option.getD_some, symExtra2,
                  show 5 * m + 1 ≠ 5 * m by omega, ↓reduceIte]; split_ifs <;> omega
              have hlocNext2 : localExtra2 m D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1 + 1, by omega⟩) (jY y) = 2 := by
                simp [localExtra2, show l ⟨j.1 + 1, by omega⟩ ≤ jY y ∧ jY y < r ⟨j.1 + 1, by omega⟩ by omega,
                  hr1, h0, h1, symExtra2, y.2]
              have hDedLe1 : ovDeduct m D₁ l r ⟨j.1 + 1, by omega⟩ (jY y) ≤ 1 := by
                have hposj : 0 < (⟨j.1 + 1, by omega⟩ : Fin K).1 := by dsimp; omega
                by_cases hw3 : wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩)
                    (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) = 3
                · rcases emdcp_ov3_spec hlr hOv hw3 with ⟨hrj, v, hv, _, hget⟩; rw [hja, hraEq] at hrj
                  have hlc : l ⟨j.1 + 1, by omega⟩ = jY y - 2 := by omega
                  have hget0 := hget 0 (by decide : 0 < 3); have hget2 := hget 2 (by decide : 2 < 3)
                  simp only [Nat.add_zero] at hget0
                  have hget2' := hget2; rw [hlc, show jY y - 2 + 2 = jY y by omega, h0] at hget2'
                  rcases hv with ⟨w', _, rfl⟩ | ⟨x', _, rfl⟩ | ⟨y', hy', rfl⟩
                  · simp [mWordW] at hget2'
                  · simp [mWordX] at hget0; unfold ovDeduct
                    simp only [hposj, ↓reduceDIte, Nat.add_sub_cancel, hw3, ↓reduceIte, hget0]; split_ifs <;> omega
                  · simp [mWordY] at hget2'; have := hy'; omega
                · unfold ovDeduct; simp only [hposj, ↓reduceDIte, Nat.add_sub_cancel, hw3, ↓reduceIte]
                  exact Nat.zero_le _
              have hne_a : a ≠ ⟨j.1 + 1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp only [j] at this; omega
              have hu2 : (localExtra2 m D₁ (l a) (r a) (jY y) - ovDeduct m D₁ l r a (jY y)) +
                  (localExtra2 m D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1 + 1, by omega⟩) (jY y) -
                    ovDeduct m D₁ l r ⟨j.1 + 1, by omega⟩ (jY y)) ≤ emdcpUScore m D₁ l r (jY y) := by
                simp only [emdcpUScore, hU0, not_true_eq_false, ↓reduceIte]
                rw [Finset.sum_pair (f := fun b : Fin K => localExtra2 m D₁ (l b) (r b) (jY y) -
                  ovDeduct m D₁ l r b (jY y)) hne_a |>.symm]
                exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              dsimp only [sc]; omega
        · have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁) hU1; dsimp only [sc]; omega
    · have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁) hU0; dsimp only [sc]; omega
  let winW : Fin m → Finset ℕ := fun w => {iW w, iW w + 1, iW w + 2}
  let winY : Fin m → Finset ℕ := fun y => {jY y, jY y + 1, jY y + 2}
  have hWinDisj : ∀ {p1 p2 c0 c1 c2 d0 d1 d2 : ℕ},
      D₁[p1]? = some (Sum.inl c0) → D₁[p1 + 1]? = some (Sum.inl c1) → D₁[p1 + 2]? = some (Sum.inl c2) →
      D₁[p2]? = some (Sum.inl d0) → D₁[p2 + 1]? = some (Sum.inl d1) → D₁[p2 + 2]? = some (Sum.inl d2) →
      (p1 = p2 → False) → c0 ≠ d1 → c0 ≠ d2 → c1 ≠ d0 → c1 ≠ d2 → c2 ≠ d0 → c2 ≠ d1 →
      Disjoint ({p1, p1 + 1, p1 + 2} : Finset ℕ) {p2, p2 + 1, p2 + 2} := by
    intro p1 p2 c0 c1 c2 d0 d1 d2 a0 a1 a2 b0 b1 b2 hp n01 n02 n10 n12 n20 n21
    rw [Finset.disjoint_left]; intro q h1 h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hEq : ∀ {i1 i2 x y : ℕ}, i1 = i2 → D₁[i1]? = some (Sum.inl x) → D₁[i2]? = some (Sum.inl y) → x = y :=
      fun hi hx hy => by rw [hi] at hx; rw [hx] at hy; simp only [Option.some.injEq, Sum.inl.injEq] at hy; exact hy
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact hp h
    · exact n01 (hEq h a0 b1)
    · exact n02 (hEq h a0 b2)
    · exact n10 (hEq h a1 b0)
    · exact hp (by omega)
    · exact n12 (hEq h a1 b2)
    · exact n20 (hEq h a2 b0)
    · exact n21 (hEq h a2 b1)
    · exact hp (by omega)
  have hDisjW : ∀ w1 w2 : Fin m, w1 ≠ w2 → Disjoint (winW w1) (winW w2) := fun w1 w2 hne => by
    rcases hiW w1 with ⟨_, a0, a1, a2⟩; rcases hiW w2 with ⟨_, b0, b1, b2⟩
    have := w1.2; have := w2.2; have := Fin.val_ne_of_ne hne
    exact hWinDisj a0 a1 a2 b0 b1 b2 (fun h => by rw [h] at a0; rw [a0] at b0; simp at b0; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hDisjY : ∀ y1 y2 : Fin m, y1 ≠ y2 → Disjoint (winY y1) (winY y2) := fun y1 y2 hne => by
    rcases hjY y1 with ⟨_, a0, a1, a2⟩; rcases hjY y2 with ⟨_, b0, b1, b2⟩
    have := y1.2; have := y2.2; have := Fin.val_ne_of_ne hne
    exact hWinDisj a0 a1 a2 b0 b1 b2 (fun h => by rw [h] at a1; rw [a1] at b1; simp at b1; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hDisjWY : ∀ w y : Fin m, Disjoint (winW w) (winY y) := fun w y => by
    rcases hiW w with ⟨_, a0, a1, a2⟩; rcases hjY y with ⟨_, b0, b1, b2⟩; have := w.2; have := y.2
    exact hWinDisj a0 a1 a2 b0 b1 b2 (fun h => by rw [h] at a0; rw [a0] at b0; simp at b0; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set AllW : Finset ℕ := Finset.univ.biUnion winW; set AllY : Finset ℕ := Finset.univ.biUnion winY
  have hDisjAll : Disjoint AllW AllY := by
    rw [Finset.disjoint_biUnion_left]; intro w _; rw [Finset.disjoint_biUnion_right]; intro y _; exact hDisjWY w y
  have hAllSub : AllW ∪ AllY ⊆ Finset.range D₁.length := fun p hp => by
    rcases Finset.mem_union.mp hp with hw | hy
    · rcases Finset.mem_biUnion.mp hw with ⟨w, _, hpw⟩; have := (hiW w).1
      simp only [winW, Finset.mem_insert, Finset.mem_singleton] at hpw; exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_biUnion.mp hy with ⟨y, _, hpy⟩; have := (hjY y).1
      simp only [winY, Finset.mem_insert, Finset.mem_singleton] at hpy; exact Finset.mem_range.mpr (by omega)
  have hSum3 : ∀ p : ℕ, ∑ q ∈ ({p, p + 1, p + 2} : Finset ℕ), sc q = sc p + sc (p + 1) + sc (p + 2) := fun p => by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; omega
  have hSumAllW : ∑ p ∈ AllW, sc p = ∑ w : Fin m, (sc (iW w) + sc (iW w + 1) + sc (iW w + 2)) := by
    rw [Finset.sum_biUnion fun a _ b _ h => hDisjW a b h]; exact Finset.sum_congr rfl fun w _ => hSum3 (iW w)
  have hSumAllY : ∑ p ∈ AllY, sc p = ∑ y : Fin m, (sc (jY y) + sc (jY y + 1) + sc (jY y + 2)) := by
    rw [Finset.sum_biUnion fun a _ b _ h => hDisjY a b h]; exact Finset.sum_congr rfl fun y _ => hSum3 (jY y)
  have hAllW_ge : 2 * m ≤ ∑ p ∈ AllW, sc p := by
    rw [hSumAllW]; calc 2 * m = ∑ _w : Fin m, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun w _ => hW_ge2 w
  have hAllY_ge : 2 * m ≤ ∑ p ∈ AllY, sc p := by
    rw [hSumAllY]; calc 2 * m = ∑ _y : Fin m, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun y _ => hY_ge2 y
  change ∑ i ∈ Finset.range D₁.length, sc i ≤ 4 * m at hMainLe
  have hSplitTot := Finset.sum_sdiff hAllSub (f := sc); rw [Finset.sum_union hDisjAll] at hSplitTot
  have hOutZero : ∀ p < D₁.length, p ∉ AllW → p ∉ AllY → sc p = 0 := fun p hp hnw hny =>
    (Finset.sum_eq_zero_iff.mp (show ∑ i ∈ (Finset.range D₁.length) \ (AllW ∪ AllY), sc i = 0 by omega)) p
      (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hp, by simp [hnw, hny]⟩)
  have hEq2OfSum : ∀ (f : Fin m → ℕ), (∀ i, 2 ≤ f i) → ∑ i : Fin m, f i ≤ 2 * m → ∀ i, f i = 2 :=
    fun f hge hle i => by
      have hrest : 2 * (m - 1) ≤ ∑ j ∈ Finset.univ.erase i, f j :=
        calc 2 * (m - 1) = ∑ _j ∈ Finset.univ.erase i, 2 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun j _ => hge j
      have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i); have := hge i; have := i.2; omega
  have hW_eq2 := hEq2OfSum _ hW_ge2 (by rw [← hSumAllW]; omega)
  have hY_eq2 := hEq2OfSum _ hY_ge2 (by rw [← hSumAllY]; omega)
  have hMemW_char : ∀ {p c}, p ∈ AllW → D₁[p]? = some (Sum.inl c) →
      (c < 2 * m) ∨ (∃ w : Fin m, p = iW w + 2 ∧ c = 5 * m) := fun {p c} hm hc => by
    rcases Finset.mem_biUnion.mp hm with ⟨w, _, hpw⟩; rcases hiW w with ⟨_, a0, a1, a2⟩; have := w.2
    simp only [winW, Finset.mem_insert, Finset.mem_singleton] at hpw
    rcases hpw with rfl | rfl | rfl
    · rw [a0] at hc; simp at hc; exact Or.inl (by omega)
    · rw [a1] at hc; simp at hc; exact Or.inl (by omega)
    · rw [a2] at hc; simp at hc; exact Or.inr ⟨w, rfl, hc.symm⟩
  have hMemY_char : ∀ {p c}, p ∈ AllY → D₁[p]? = some (Sum.inl c) →
      (3 * m ≤ c ∧ c < 5 * m) ∨ (∃ y : Fin m, p = jY y ∧ c = 5 * m + 1) := fun {p c} hm hc => by
    rcases Finset.mem_biUnion.mp hm with ⟨y, _, hpy⟩; rcases hjY y with ⟨_, b0, b1, b2⟩; have := y.2
    simp only [winY, Finset.mem_insert, Finset.mem_singleton] at hpy
    rcases hpy with rfl | rfl | rfl
    · rw [b0] at hc; simp at hc; exact Or.inr ⟨y, rfl, hc.symm⟩
    · rw [b1] at hc; simp at hc; exact Or.inl (by omega)
    · rw [b2] at hc; simp at hc; exact Or.inl (by omega)
  have hMatchW : ∀ x : Fin m, ∃ w : Fin m, kX x = iW w + 2 := fun x => by
    rcases hkX x with ⟨hlenx, h0, _, _⟩
    have hsc : 1 ≤ sc (kX x) := by have := emdcp_uScore_pos_of_Z hl hlr hOv (Or.inl h0); dsimp only [sc]; omega
    by_contra hnot
    have hnw : kX x ∉ AllW := fun hm => by
      rcases hMemW_char hm h0 with hlt | ⟨w, heq, _⟩
      · omega
      · exact hnot ⟨w, heq⟩
    have hny : kX x ∉ AllY := fun hm => by rcases hMemY_char hm h0 with ⟨_, _⟩ | ⟨_, _, heq⟩ <;> omega
    have := hOutZero (kX x) (by omega) hnw hny; omega
  have hMatchY : ∀ x : Fin m, ∃ y : Fin m, kX x + 2 = jY y := fun x => by
    rcases hkX x with ⟨hlenx, _, _, h2⟩
    have hsc : 1 ≤ sc (kX x + 2) := by have := emdcp_uScore_pos_of_Z hl hlr hOv (Or.inr h2); dsimp only [sc]; omega
    by_contra hnot
    have hnw : kX x + 2 ∉ AllW := fun hm => by rcases hMemW_char hm h2 with hlt | ⟨_, _, heq⟩ <;> omega
    have hny : kX x + 2 ∉ AllY := fun hm => by
      rcases hMemY_char hm h2 with ⟨_, _⟩ | ⟨y, heq, _⟩
      · omega
      · exact hnot ⟨y, heq⟩
    have := hOutZero (kX x + 2) (by omega) hnw hny; omega
  let wOf : Fin m → Fin m := fun x => Classical.choose (hMatchW x)
  let yOf : Fin m → Fin m := fun x => Classical.choose (hMatchY x)
  have hwOf : ∀ x : Fin m, kX x = iW (wOf x) + 2 := fun x => Classical.choose_spec (hMatchW x)
  have hyOf : ∀ x : Fin m, kX x + 2 = jY (yOf x) := fun x => Classical.choose_spec (hMatchY x)
  have hkInj : Function.Injective kX := fun x1 x2 hEq => by
    have h1 := (hkX x1).2.2.1; have h2 := (hkX x2).2.2.1; rw [hEq] at h1; simp [h2] at h1; exact Fin.ext (by omega)
  refine ⟨kX, wOf, yOf, fun x1 x2 h => hkInj (by rw [hwOf x1, hwOf x2, h]),
    fun x1 x2 h => hkInj (by have := congrArg jY h; have := hyOf x1; have := hyOf x2; omega), fun x => ?_⟩
  rcases hkX x with ⟨hlenx, hx0, hx1, hx2⟩
  rcases hiW (wOf x) with ⟨_, _, hw1, _⟩; rcases hjY (yOf x) with ⟨hleny, _, hy1, _⟩
  have hkx := hwOf x; have hky := hyOf x; have hW2 := hW_eq2 (wOf x); have hY2 := hY_eq2 (yOf x)
  rw [show iW (wOf x) + 1 = kX x - 1 by omega] at hW2 hw1; rw [show iW (wOf x) + 2 = kX x by omega] at hW2
  rw [show jY (yOf x) = kX x + 2 by omega] at hY2 hy1; rw [show kX x + 2 + 1 = kX x + 3 by omega] at hY2 hy1
  have hsc_mid : sc (kX x + 1) = 0 := by
    apply hOutZero (kX x + 1) (by omega)
    · intro hm; rcases hMemW_char hm hx1 with hlt | ⟨_, _, heq⟩ <;> have := x.2 <;> omega
    · intro hm; rcases hMemY_char hm hx1 with ⟨_, _⟩ | ⟨_, _, heq⟩ <;> have := x.2 <;> omega
  dsimp only [sc] at hW2 hY2 hsc_mid
  exact ⟨by omega, by omega, hw1, hx0, hx1, hx2, hy1, hsc_mid, by omega, by omega⟩

/-- Helper lemma (2 of 2) for `EMDCP` extraction: for a single saturated triple position `k` with
`sc(k+1) = 0`, `sc(k-1) + sc(k) ≤ 2`, and `sc(k+2) + sc(k+3) ≤ 2`, the first interval `a` covering
`k + 1` must contain all 5 consecutive indices `{k - 1, k, k + 1, k + 2, k + 3}`. -/
theorem emdcp_window_containment {K m : ℕ} (D₁ : List MacroSymbol) (l r : Fin K → ℕ)
    (hl : ∀ a b : Fin K, a.1 < b.1 → l a < l b) (hr : ∀ a b : Fin K, a.1 < b.1 → r a < r b)
    (hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length)
    (hOv : ∀ j : Fin (K - 1),
      let O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
      wordCost 2 O ≤ 3 ∧ (wordCost 2 O = 3 → ∃ v, IsElemWord m v ∧ O = v.map Sum.inl))
    {k : ℕ} {w x y : Fin m} (hk2 : 2 ≤ k) (hkLen : k + 4 < D₁.length)
    (hw1 : D₁[k - 1]? = some (Sum.inl (2 * w.1 + 1))) (hx0 : D₁[k]? = some (Sum.inl (5 * m)))
    (hx1 : D₁[k + 1]? = some (Sum.inl (2 * m + x.1))) (hx2 : D₁[k + 2]? = some (Sum.inl (5 * m + 1)))
    (hy1 : D₁[k + 3]? = some (Sum.inl (3 * m + 2 * y.1)))
    (hsc_mid : emdcpUScore m D₁ l r (k + 1) + emdcpGapBonus D₁ l r (k + 1) = 0)
    (hW2 : emdcpUScore m D₁ l r (k - 1) + emdcpGapBonus D₁ l r (k - 1) +
      (emdcpUScore m D₁ l r k + emdcpGapBonus D₁ l r k) ≤ 2)
    (hY2 : emdcpUScore m D₁ l r (k + 2) + emdcpGapBonus D₁ l r (k + 2) +
      (emdcpUScore m D₁ l r (k + 3) + emdcpGapBonus D₁ l r (k + 3)) ≤ 2) :
    ∃ a : Fin K,
      [2 * w.1 + 1, 5 * m, 2 * m + x.1, 5 * m + 1, 3 * m + 2 * y.1].map Sum.inl <:+:
        subslice D₁ (l a) (r a - l a) := by
  classical
  let O_of : Fin (K - 1) → List MacroSymbol := fun j =>
    subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
  have hSubLen : ∀ j : Fin (K - 1), r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩ ≤ wordCost 2 (O_of j) := fun j => by
    have hlen : (O_of j).length = r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩ := by
      simp only [O_of, subslice, List.length_take, List.length_drop]; have := (hlr ⟨j.1, by omega⟩).2; omega
    have hwc : ∀ u : List MacroSymbol, u.length ≤ wordCost 2 u := fun u => by
      induction u with
      | nil => exact le_refl _
      | cons c u' ih =>
        rw [wordCost, List.map_cons, List.sum_cons]; change u'.length + 1 ≤ symCost 2 c + wordCost 2 u'
        cases c <;> simp [symCost] <;> omega
    rw [← hlen]; exact hwc _
  have hgb_of : ∀ (j : Fin (K - 1)), wordCost 2 (O_of j) ≤ 1 →
      4 - 2 * wordCost 2 (O_of j) ≤ emdcpGapBonus D₁ l r (l ⟨j.1 + 1, by omega⟩) := fun j hw => emdcp_gapBonus_ge j hw
  have hLeftGap : ∀ b : Fin K, 0 < b.1 → r ⟨b.1 - 1, by omega⟩ ≤ l b → 4 ≤ emdcpGapBonus D₁ l r (l b) :=
    fun b hb0 hle => by
      let j : Fin (K - 1) := ⟨b.1 - 1, by omega⟩
      have hbEq : (⟨j.1 + 1, by omega⟩ : Fin K) = b := Fin.ext (by dsimp only [j]; omega)
      have hw0 : wordCost 2 (O_of j) = 0 := by
        simp [O_of, hbEq, show r ⟨j.1, by omega⟩ - l b = 0 by dsimp only [j]; omega, subslice, wordCost]
      have hgb := hgb_of j (by omega); rwa [hw0, hbEq] at hgb
  have huPosK : 1 ≤ emdcpUScore m D₁ l r k := emdcp_uScore_pos_of_Z hl hlr hOv (Or.inl hx0)
  have hU_mid : k + 1 ∈ emdcpUnion l r := by
    by_contra hnot; have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁) hnot; omega
  rcases emdcp_first_cover hl hlr hOv hU_mid with ⟨a, hla_mid, hra_mid, hmin_mid, _⟩
  have hP1 : l a ≤ k := by
    by_contra hgt; have hlaEq : l a = k + 1 := by omega
    by_cases ha0 : a.1 = 0
    · have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁)
        (emdcp_not_mem_union_lt_l0 (r := r) hl ha0 (i := k) (by omega))
      have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁)
        (emdcp_not_mem_union_lt_l0 (r := r) hl ha0 (i := k - 1) (by omega)); omega
    · have hlt := hl ⟨a.1 - 1, by omega⟩ a (by dsimp; omega)
      have hmin := hmin_mid ⟨a.1 - 1, by omega⟩ (by dsimp; omega)
      have hrle : r ⟨a.1 - 1, by omega⟩ ≤ l a := by by_contra hgt; exact hmin ⟨by omega, by omega⟩
      have hgb := hLeftGap a (by omega) hrle; rw [hlaEq] at hgb; omega
  have hP2 : l a ≤ k - 1 := by
    by_contra hgt; have hlaEq : l a = k := by omega
    by_cases ha0 : a.1 = 0
    · have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁)
        (emdcp_not_mem_union_lt_l0 (r := r) hl ha0 (i := k - 1) (by omega)); omega
    · let j : Fin (K - 1) := ⟨a.1 - 1, by omega⟩
      have haEq : (⟨j.1 + 1, by omega⟩ : Fin K) = a := Fin.ext (by dsimp only [j]; omega)
      have := hl ⟨j.1, by omega⟩ a (by dsimp only [j]; omega)
      have := hmin_mid ⟨j.1, by omega⟩ (by dsimp only [j]; omega)
      have hwle1 : wordCost 2 (O_of j) ≤ 1 := by
        by_cases h0 : r ⟨j.1, by omega⟩ ≤ l a
        · simp [O_of, haEq, show r ⟨j.1, by omega⟩ - l a = 0 by omega, subslice, wordCost]
        · rw [show O_of j = subslice D₁ k 1 by simp [O_of, haEq, hlaEq, show r ⟨j.1, by omega⟩ - k = 1 by omega],
            wordCost_subslice_lit1 hx0]
      have hgb := hgb_of j hwle1; rw [haEq, hlaEq] at hgb; omega
  have hSeenK : ∀ l0 ≤ k - 1, seenBefore m D₁ l0 (k - l0) = true := fun l0 hl0 => by
    rw [show k - l0 = (k - 1 - l0) + 1 by omega, seenBefore, show l0 + (k - 1 - l0) = k - 1 by omega,
      hw1, Option.getD_some, nextNonX]
    have := w.2; simp [show ¬ 5 * m + 2 ≤ 2 * w.1 + 1 by omega, isNonXChar]; omega
  have hPairU : ∀ {p : ℕ} {b1 b2 : Fin K}, p ∈ emdcpUnion l r → b1 ≠ b2 →
      (localExtra2 m D₁ (l b1) (r b1) p - ovDeduct m D₁ l r b1 p) +
        (localExtra2 m D₁ (l b2) (r b2) p - ovDeduct m D₁ l r b2 p) ≤ emdcpUScore m D₁ l r p := fun hpU hne => by
    simp only [emdcpUScore, hpU, not_true_eq_false, ↓reduceIte]
    rw [Finset.sum_pair (f := fun b : Fin K => localExtra2 m D₁ (l b) (r b) _ - ovDeduct m D₁ l r b _) hne |>.symm]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hP3 : k + 2 < r a := by
    by_contra hle; have hraEq : r a = k + 2 := by omega
    by_cases hU2 : k + 2 ∈ emdcpUnion l r
    · rcases emdcp_next_cover hl hr hlr hOv hraEq hU2 with ⟨ha1, hla1, hra1⟩
      let j : Fin (K - 1) := ⟨a.1, by omega⟩; have hja : (⟨j.1, by omega⟩ : Fin K) = a := Fin.ext rfl
      have hl1 : l ⟨j.1 + 1, by omega⟩ ≤ k + 2 := hla1; have hr1 : k + 2 < r ⟨j.1 + 1, by omega⟩ := hra1
      by_cases hc0 : l ⟨j.1 + 1, by omega⟩ = k + 2
      · have hgb := hLeftGap ⟨j.1 + 1, by omega⟩ (by simp) (by simpa [hja, hraEq] using le_of_eq hc0.symm)
        rw [hc0] at hgb; omega
      · by_cases hc1 : l ⟨j.1 + 1, by omega⟩ = k + 1
        · have hw1' : wordCost 2 (O_of j) = 1 := by
            rw [show O_of j = subslice D₁ (k + 1) 1 by simp [O_of, hja, hraEq, hc1]]; exact wordCost_subslice_lit1 hx1
          have hgb := hgb_of j (by omega); rw [hw1', hc1] at hgb; omega
        · by_cases hc2 : l ⟨j.1 + 1, by omega⟩ = k
          · have hw2' : wordCost 2 (O_of j) = 2 := by
              rw [show O_of j = subslice D₁ k 2 by simp [O_of, hja, hraEq, hc2]]; exact wordCost_subslice_lit2 hx0 hx1
            have hUk : k ∈ emdcpUnion l r :=
              Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, mem_finInterval.mpr ⟨hP1, by omega⟩⟩
            rcases emdcp_first_cover hl hlr hOv hUk with ⟨a0, hla0, hra0, hmin0, hded0⟩
            have ha0le : a0.1 ≤ a.1 := by by_contra hgt; exact hmin0 a (by omega) ⟨hP1, by omega⟩
            have hla0_le : l a0 ≤ k - 1 := by
              by_cases heq : a0.1 = a.1
              · rw [Fin.ext heq]; exact hP2
              · have := hl a0 a (by omega); omega
            have hloc0 : localExtra2 m D₁ (l a0) (r a0) k = 2 := by
              simp [localExtra2, hla0, hra0, hSeenK (l a0) hla0_le, hx0, symExtra2]
            have hded_next : ovDeduct m D₁ l r ⟨j.1 + 1, by omega⟩ k = 0 := by
              unfold ovDeduct; simp only [show 0 < j.1 + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
              change (if wordCost 2 (O_of j) = 3 then _ else 0) = 0; rw [hw2']; simp
            have hloc_next : 1 ≤ localExtra2 m D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1 + 1, by omega⟩) k := by
              simp [localExtra2, hc2, show k < r ⟨j.1 + 1, by omega⟩ by omega, hx0, symExtra2]; split_ifs <;> omega
            have hne0 : a0 ≠ ⟨j.1 + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only [j] at this; omega
            have := hPairU hUk hne0; omega
          · have hw3 : wordCost 2 (O_of j) = 3 := by
              have h1 : wordCost 2 (O_of j) ≤ 3 := (hOv j).1; have h2 := hSubLen j; rw [hja, hraEq] at h2; omega
            rcases emdcp_ov3_spec hlr hOv hw3 with ⟨hrj, v, hv, _, hget⟩
            rw [hja, hraEq] at hrj; have hlc : l ⟨j.1 + 1, by omega⟩ = k - 1 := by omega
            have hget0 := hget 0 (by decide); have hget2 := hget 2 (by decide)
            simp only [hlc, Nat.add_zero, show k - 1 + 2 = k + 1 by omega, hw1, hx1] at hget0 hget2
            rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · simp [mWordW] at hget2; have := x.2; omega
            · simp [mWordX] at hget0; have := w.2; omega
            · simp [mWordY] at hget0; have := w.2; omega
    · by_cases hU3 : k + 3 ∈ emdcpUnion l r
      · rcases emdcp_first_cover hl hlr hOv hU3 with ⟨b, hlb, _, hminb, _⟩
        have hba : a.1 < b.1 := by
          by_contra hle; by_cases heq : b.1 = a.1
          · have : b = a := Fin.ext heq; subst this; omega
          · have := hr b a (by omega); omega
        have hlbEq : l b = k + 3 := by
          by_contra hne
          exact hU2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, mem_finInterval.mpr ⟨by omega, by omega⟩⟩)
        have hlt := hl ⟨b.1 - 1, by omega⟩ b (by dsimp; omega); have hmin := hminb ⟨b.1 - 1, by omega⟩ (by dsimp; omega)
        have hrle : r ⟨b.1 - 1, by omega⟩ ≤ l b := by by_contra hgt; exact hmin ⟨by omega, by omega⟩
        have hgb := hLeftGap b (by omega) hrle; rw [hlbEq] at hgb
        have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁) hU2; omega
      · have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁) hU2
        have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁) hU3; omega
  have hP4 : k + 3 < r a := by
    by_contra hle; have hraEq : r a = k + 3 := by omega
    have hLocA_k2 : localExtra2 m D₁ (l a) (r a) (k + 2) = 2 := by
      have hs1 : seenBefore m D₁ (l a) (k + 1 - l a) = true := by
        rw [show k + 1 - l a = (k - l a) + 1 by omega, seenBefore, hSeenK (l a) hP2,
          show l a + (k - l a) = k by omega, hx0, Option.getD_some, nextNonX]
        simp [show ¬ 5 * m + 2 ≤ 5 * m by omega]
      have hs2 : seenBefore m D₁ (l a) (k + 2 - l a) = true := by
        rw [show k + 2 - l a = (k + 1 - l a) + 1 by omega, seenBefore, hs1,
          show l a + (k + 1 - l a) = k + 1 by omega, hx1, Option.getD_some, nextNonX]
        simp [show ¬ 5 * m + 2 ≤ 2 * m + x.1 by have := x.2; omega]
      simp [localExtra2, show l a ≤ k + 2 ∧ k + 2 < r a by omega, hs2, hx2, symExtra2]
    have hA_ded_k2 : ovDeduct m D₁ l r a (k + 2) = 0 :=
      emdcp_ovDeduct_eq_zero_of_prev_le hlr hOv fun hpos => by
        have := hl ⟨a.1 - 1, by omega⟩ a (by dsimp; omega)
        have := hmin_mid ⟨a.1 - 1, by omega⟩ (by dsimp; omega); omega
    have hUk2 : k + 2 ∈ emdcpUnion l r :=
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, mem_finInterval.mpr ⟨by omega, hP3⟩⟩
    have hu2_ge2 : 2 ≤ emdcpUScore m D₁ l r (k + 2) := by
      simp only [emdcpUScore, hUk2, not_true_eq_false, ↓reduceIte]
      have := Finset.single_le_sum
        (f := fun b : Fin K => localExtra2 m D₁ (l b) (r b) (k + 2) - ovDeduct m D₁ l r b (k + 2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a); omega
    by_cases hU3 : k + 3 ∈ emdcpUnion l r
    · rcases emdcp_next_cover hl hr hlr hOv hraEq hU3 with ⟨ha1, hla1, hra1⟩
      let j : Fin (K - 1) := ⟨a.1, by omega⟩; have hja : (⟨j.1, by omega⟩ : Fin K) = a := Fin.ext rfl
      have hl1 : l ⟨j.1 + 1, by omega⟩ ≤ k + 3 := hla1; have hr1 : k + 3 < r ⟨j.1 + 1, by omega⟩ := hra1
      by_cases hc0 : l ⟨j.1 + 1, by omega⟩ = k + 3
      · have hgb := hLeftGap ⟨j.1 + 1, by omega⟩ (by simp) (by simpa [hja, hraEq] using le_of_eq hc0.symm)
        rw [hc0] at hgb; omega
      · by_cases hc1 : l ⟨j.1 + 1, by omega⟩ = k + 2
        · have hw1' : wordCost 2 (O_of j) = 1 := by
            rw [show O_of j = subslice D₁ (k + 2) 1 by simp [O_of, hja, hraEq, hc1]]; exact wordCost_subslice_lit1 hx2
          have hgb := hgb_of j (by omega); rw [hw1', hc1] at hgb; omega
        · have hLocNext2 : localExtra2 m D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1 + 1, by omega⟩) (k + 2) = 2 := by
            simp [localExtra2, show l ⟨j.1 + 1, by omega⟩ ≤ k + 2 ∧ k + 2 < r ⟨j.1 + 1, by omega⟩ by omega,
              hr1, hx2, hy1, symExtra2, y.2]
          have hDedNextLe1 : ovDeduct m D₁ l r ⟨j.1 + 1, by omega⟩ (k + 2) ≤ 1 := by
            by_cases hc2 : l ⟨j.1 + 1, by omega⟩ = k + 1
            · have hw2' : wordCost 2 (O_of j) = 2 := by
                rw [show O_of j = subslice D₁ (k + 1) 2 by simp [O_of, hja, hraEq, hc2]]
                exact wordCost_subslice_lit2 hx1 hx2
              unfold ovDeduct; simp only [show 0 < j.1 + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
              change (if wordCost 2 (O_of j) = 3 then _ else 0) ≤ 1; rw [hw2']; simp
            · have hlc : l ⟨j.1 + 1, by omega⟩ = k := by
                have h1 : wordCost 2 (O_of j) ≤ 3 := (hOv j).1; have h2 := hSubLen j; rw [hja, hraEq] at h2; omega
              unfold ovDeduct; simp only [show 0 < j.1 + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel, hlc, hx0]
              split_ifs <;> omega
          have hne_a : a ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only [j] at this; omega
          have := hPairU hUk2 hne_a; omega
    · have := emdcp_uScore_ge_two_of_not_mem (m := m) (D₁ := D₁) hU3; omega
  refine ⟨a, ?_⟩
  let w5 : List ℕ := [2 * w.1 + 1, 5 * m, 2 * m + x.1, 5 * m + 1, 3 * m + 2 * y.1]
  have h5_eq : subslice D₁ (k - 1) 5 = w5.map Sum.inl := by
    apply List.ext_getElem
    · simp only [subslice, List.length_take, List.length_drop, List.length_map, w5, List.length_cons,
        List.length_nil]; have := (hlr a).2; omega
    · intro t ht1 ht2; have ht5 : t < 5 := by simpa [w5] using ht2
      have hget : (subslice D₁ (k - 1) 5)[t]? = some (w5.map Sum.inl)[t] := by
        simp only [subslice, List.getElem?_take_of_lt ht5, List.getElem?_drop]
        match t, ht5 with
        | 0, _ => simpa [w5] using hw1
        | 1, _ => simpa [w5, show k - 1 + 1 = k by omega] using hx0
        | 2, _ => simpa [w5, show k - 1 + 2 = k + 1 by omega] using hx1
        | 3, _ => simpa [w5, show k - 1 + 3 = k + 2 by omega] using hx2
        | 4, _ => simpa [w5, show k - 1 + 4 = k + 3 by omega] using hy1
      rw [List.getElem?_eq_getElem ht1, Option.some.injEq] at hget; exact hget
  rw [← h5_eq, show (5 : ℕ) = (k + 4) - (k - 1) by omega]
  exact subslice_isInfix_of_le D₁ hP2 (by omega) (hlr a).2

/-- Polynomial-size reduction `3DM → EXTERNAL MACRO DATA COMPRESSION` ([SR22]) at pointer cost
`h = 2`, adding `+ 2` to the `IMDCP` budget to cover the single top-level pointer in `C`. -/
def reduce3DMToEMDCP (inst : ThreeDMInst) : ExternalMacroDataCompressionInstance :=
  if inst.m = 0 then (2, [0], 2, 1)
  else
    let inst' := linearize3DM inst
    (macro3DMAlpha inst', macro3DMString inst', 2, macro3DMBase inst' + 2 * inst'.m + 2)

/-- Every instance produced by `reduce3DMToEMDCP` is `WellFormed`. -/
theorem reduce3DMToEMDCP_wellFormed (inst : ThreeDMInst) :
    WellFormed (reduce3DMToEMDCP inst) := by
  unfold reduce3DMToEMDCP WellFormed
  split_ifs with hm0
  · dsimp only; refine ⟨fun a ha => by simp at ha; omega, by omega, by omega⟩
  · dsimp only; refine ⟨fun a ha => ?_, by omega, by dsimp only [macro3DMBase]; omega⟩
    have hlt := mem_joinWithSentinels_lt (5 * (linearize3DM inst).m + 2)
      (macro3DMBlocks (linearize3DM inst))
      (fun b hb => (macro3DMBlocks_props _ b hb).1) a ha
    rw [length_macro3DMBlocks] at hlt; exact hlt

/-- Forward direction of `3DM → EMDCP`: wrap the `IMDCP` compressed string `C` as the external
dictionary `D := C` and emit the single-pointer compressed string `C_ext := [Sum.inr (3 * m')]`. -/
theorem reduce3DMToEMDCP_forward {inst : ThreeDMInst} (hYes : ThreeDMYes inst) :
    ExternalMacroDataCompressionFeasible (reduce3DMToEMDCP inst) := by
  unfold reduce3DMToEMDCP ExternalMacroDataCompressionFeasible Compresses
  split_ifs with hm0
  · refine ⟨[], [Sum.inl 0], (fun _ h => by cases h),
      (fun c hc => by simp at hc; subst hc; simp),
      (by simp [pointerCount]), (fun _ => []), (fun _ _ => List.nil_infix), Relation.ReflTransGen.refl⟩
  · have hYes' : ThreeDMYes (linearize3DM inst) := (threeDMYes_linearize3DM_iff inst).mp hYes
    have hm3 : 3 ≤ (linearize3DM inst).m := by rw [linearize3DM_m]; omega
    rcases exists_imdcp_of_threeDMYes hm3 hYes' with ⟨C, σ, hOver, hPtrLt, hCost, hσ, k, hder⟩
    set inst' := linearize3DM inst
    have h3m_lt : 3 * inst'.m < (macro3DMString inst').length := by
      rw [length_macro3DMString]; unfold macroReps; nlinarith
    let σ' : ℕ → List MacroSymbol := fun p => if p = 3 * inst'.m then C else σ p
    have hOverC : IsOver (macro3DMAlpha inst') (macro3DMString inst').length [Sum.inr (3 * inst'.m)] := by
      intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact h3m_lt
    have hcost_eq : C.length + ([Sum.inr (3 * inst'.m)] : List MacroSymbol).length +
        (2 - 1) * (pointerCount C + pointerCount ([Sum.inr (3 * inst'.m)] : List MacroSymbol)) =
        macro3DMBase inst' + 2 * inst'.m + 2 := by
      have h1 := wordCost_eq_length_add (by decide : 1 ≤ 2) C
      have hp1 : pointerCount ([Sum.inr (3 * inst'.m)] : List MacroSymbol) = 1 := by simp [pointerCount]
      have hl1 : ([Sum.inr (3 * inst'.m)] : List MacroSymbol).length = 1 := rfl
      rw [hCost] at h1; rw [hp1, hl1]; omega
    have hder_eq : ∀ {u t ku}, (∀ p, Sum.inr p ∈ u → p < 3 * inst'.m) →
        (∀ p < 3 * inst'.m, ∀ q, Sum.inr q ∈ σ p → q < 3 * inst'.m) →
        DerivesIn σ u t ku → DerivesIn σ' u t ku := by
      intro u t ku hu hσlt hd; induction hd with
      | nil => exact DerivesIn.nil
      | inl _ ih => exact DerivesIn.inl (ih fun p hp => hu p (List.mem_cons_of_mem _ hp))
      | @inr p _ _ _ _ _ _ _ ihp ihu =>
        have hplt : p < 3 * inst'.m := hu p List.mem_cons_self
        have hne : p ≠ 3 * inst'.m := by omega
        exact DerivesIn.inr (by simp only [σ', hne, ↓reduceIte]; exact ihp fun q hq => hσlt p hplt q hq)
          (ihu fun q hq => hu q (List.mem_cons_of_mem _ hq))
    have hderC' : DerivesIn σ' C (macro3DMString inst') k :=
      hder_eq hPtrLt (fun p _ q hq => hPtrLt q ((hσ p (by omega)).subset hq)) hder
    have hderExt : DerivesIn σ' [Sum.inr (3 * inst'.m)] (macro3DMString inst') (k + 1) := by
      simpa [List.append_nil] using DerivesIn.inr (p := 3 * inst'.m)
        (by simp only [σ', ↓reduceIte]; exact hderC') DerivesIn.nil
    refine ⟨C, [Sum.inr (3 * inst'.m)], hOver, hOverC, hcost_eq.le, σ', fun p hp => ?_,
      reflTransGen_replaceStep_iff_derivesIn.mpr ⟨k + 1, hderExt⟩⟩
    dsimp only [σ']; split_ifs
    · exact List.infix_refl C
    · exact hσ p hp

/-- Backward direction of `3DM → EMDCP`: any feasible external macro scheme for
`reduce3DMToEMDCP inst` at budget `macro3DMBase inst' + 2 * inst'.m + 2` forces `ThreeDMYes inst`. -/
theorem reduce3DMToEMDCP_backward {inst : ThreeDMInst}
    (hFeas : ExternalMacroDataCompressionFeasible (reduce3DMToEMDCP inst)) :
    ThreeDMYes inst := by
  by_cases hm0 : inst.m = 0
  · exact ⟨id, id, Function.bijective_id, Function.bijective_id, fun w => absurd w.2 (by omega)⟩
  · simp only [reduce3DMToEMDCP, hm0, ↓reduceIte, ExternalMacroDataCompressionFeasible, Compresses] at hFeas
    rcases hFeas with ⟨D, C, hOverD, hOverC, hcost, σ, hσ, hrt⟩
    rcases reflTransGen_replaceStep_iff_derivesIn.mp hrt with ⟨steps, hder⟩
    set inst' := linearize3DM inst
    have hm3 : 3 ≤ inst'.m := by dsimp only [inst']; rw [linearize3DM_m]; omega
    have hlin : IsLinear3DM inst' := linearize3DM_linear inst
    classical
    let τ : ℕ → List ℕ := fun p =>
      if h : ∃ tp kp, DerivesIn σ (σ p) tp kp then Classical.choose h else []
    have hτ_orig : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp := fun p tp kp hdp => by
      have hh : ∃ tp kp, DerivesIn σ (σ p) tp kp := ⟨tp, kp, hdp⟩
      simp only [τ, hh, ↓reduceDIte]
      exact (derivesIn_unique (Classical.choose_spec (Classical.choose_spec hh)) hdp).1
    let D₁ := flattenSmall τ 2 D; let C₁ := flattenSmall τ 2 C
    let σ₁ : ℕ → List MacroSymbol := fun p => flattenSmall τ 2 (σ p)
    have hcost₁ : wordCost 2 D₁ + wordCost 2 C₁ ≤ macro3DMBase inst' + 2 * inst'.m + 2 := by
      have hD := wordCost_flattenSmall_le τ 2 D; have hC := wordCost_flattenSmall_le τ 2 C
      have hD' := wordCost_eq_length_add (by decide : 1 ≤ 2) D
      have hC' := wordCost_eq_length_add (by decide : 1 ≤ 2) C
      change wordCost 2 (flattenSmall τ 2 D) + wordCost 2 (flattenSmall τ 2 C) ≤ _; omega
    have hσ₁ : ∀ p < (macro3DMString inst').length, σ₁ p <:+: D₁ :=
      fun p hp => isInfix_flattenSmall τ 2 (hσ p hp)
    rcases derivesIn_flattenSmall 2 hτ_orig hder with ⟨steps₁, _, hder₁⟩
    change DerivesIn σ₁ C₁ (macro3DMString inst') steps₁ at hder₁
    let τ₁ : ℕ → List ℕ := fun p =>
      if h : ∃ tp kp, DerivesIn σ₁ (σ₁ p) tp kp then Classical.choose h else []
    have hτ₁ : ∀ p tp kp, DerivesIn σ₁ (σ₁ p) tp kp → τ₁ p = tp := fun p tp kp hdp => by
      have hh : ∃ tp kp, DerivesIn σ₁ (σ₁ p) tp kp := ⟨tp, kp, hdp⟩
      simp only [τ₁, hh, ↓reduceDIte]
      exact (derivesIn_unique (Classical.choose_spec (Classical.choose_spec hh)) hdp).1
    have hUnflat : ∀ {u : List MacroSymbol} {p : ℕ}, Sum.inr p ∈ flattenSmall τ 2 u → Sum.inr p ∈ u := by
      intro u p hp; rcases List.mem_flatMap.mp hp with ⟨c0, hc0, hc'⟩
      cases c0 with
      | inl _ => simp at hc'
      | inr q =>
        dsimp only at hc'; split_ifs at hc'
        · rcases List.mem_map.mp hc' with ⟨_, _, hEq⟩; cases hEq
        · simp only [List.mem_singleton, Sum.inr.injEq] at hc'; subst hc'; exact hc0
    have hTauGe3 : ∀ {p : ℕ}, 2 < (τ p).length → 3 ≤ (τ₁ p).length ∧ ∃ kp, DerivesIn σ₁ (σ₁ p) (τ₁ p) kp :=
      fun {p} hlen2 => by
        have hex : ∃ tp kp, DerivesIn σ (σ p) tp kp := by
          by_contra hno; simp only [τ, hno, ↓reduceDIte, List.length_nil] at hlen2; omega
        rcases hex with ⟨tp, kp, hdp⟩; rcases derivesIn_flattenSmall 2 hτ_orig hdp with ⟨kp', _, hdp'⟩
        have hτEq : τ₁ p = τ p := (hτ₁ p tp kp' hdp').trans (hτ_orig p tp kp hdp).symm
        exact ⟨by rw [hτEq]; omega, kp', hτ₁ p tp kp' hdp' ▸ hdp'⟩
    have hPtrInD1 : ∀ p, Sum.inr p ∈ D₁ →
        p < (macro3DMString inst').length ∧ 3 ≤ (τ₁ p).length ∧ ∃ kp, DerivesIn σ₁ (σ₁ p) (τ₁ p) kp :=
      fun p hp => ⟨hOverD (Sum.inr p) (hUnflat hp), hTauGe3 (gt_of_mem_flattenSmall hp)⟩
    have hPtrUsed : ∀ p ∈ usedPtrs σ₁ steps₁ C₁, p < (macro3DMString inst').length ∧ 3 ≤ (τ₁ p).length := fun p hp => by
      have hgen : ∀ {u t k}, DerivesIn σ₁ u t k →
          (∀ q, Sum.inr q ∈ u → q < (macro3DMString inst').length ∧ 2 < (τ q).length) →
          p ∈ usedPtrs σ₁ k u → p < (macro3DMString inst').length ∧ 2 < (τ p).length := by
        intro u t k d; induction d with
        | nil => intro _ hm; simp [usedPtrs] at hm
        | inl _ ih =>
          intro hu hm; simp only [usedPtrs] at hm; exact ih (fun q hq => hu q (List.mem_cons_of_mem _ hq)) hm
        | @inr q _ _ _ _ _ hq hu ihq ihu =>
          intro hU hm; rcases hU q List.mem_cons_self with ⟨hqlt, hq2⟩
          rw [(partialExpand_inr_eq (fun _ => false) hq hu).1] at hm
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact ⟨hqlt, hq2⟩
          · rcases List.mem_append.mp hrest with h1 | h2
            · exact ihq (fun r hr => ⟨(hPtrInD1 r ((hσ₁ q hqlt).subset hr)).1,
                gt_of_mem_flattenSmall ((hσ₁ q hqlt).subset hr)⟩) h1
            · exact ihu (fun r hr => hU r (List.mem_cons_of_mem _ hr)) h2
      rcases hgen hder₁ (fun q hq => ⟨hOverC (Sum.inr q) (hUnflat hq), gt_of_mem_flattenSmall hq⟩) hp with ⟨hplt, hτ2⟩
      exact ⟨hplt, (hTauGe3 hτ2).1⟩
    let P : ℕ → Bool := fun p => decide (¬ IsElemWord inst'.m (τ₁ p))
    let C_elem := partialExpand σ₁ P steps₁ C₁; let ev := expandEvents σ₁ P steps₁ C₁
    rcases derivesIn_partialExpand P hder₁ with ⟨k_elem, hder_elem⟩
    have hC_elem_ptrs : ∀ p, Sum.inr p ∈ C_elem →
        3 ≤ (τ₁ p).length ∧ (∀ a ∈ τ₁ p, a < 5 * inst'.m + 2) ∧ IsElemWord inst'.m (τ₁ p) := fun p hp => by
      rcases ptr_of_mem_partialExpand P hder₁ hp with ⟨hPf, hmem⟩
      have hEl : IsElemWord inst'.m (τ₁ p) := by simpa [P] using hPf
      have hlt : ∀ a ∈ τ₁ p, a < 5 * inst'.m + 2 := by
        rcases hEl with ⟨w, _, hEq⟩ | ⟨x, _, hEq⟩ | ⟨y, _, hEq⟩ <;>
          (rw [hEq]; intro a ha; simp [mWordW, mWordX, mWordY] at ha; rcases ha with rfl | rfl | rfl <;> omega)
      exact ⟨(hPtrUsed p hmem).2, hlt, hEl⟩
    rcases derivesIn_joinWithSentinels_decomp hτ₁ (fun b hb => (macro3DMBlocks_props inst' b hb).1)
        (fun p hp => ⟨(hC_elem_ptrs p hp).1, (hC_elem_ptrs p hp).2.1⟩) hder_elem with
      ⟨ws, hwsLen, hC_elemEq, hwsDer⟩
    have hwsElem : ∀ w ∈ ws, ∀ p, Sum.inr p ∈ w → IsElemWord inst'.m (τ₁ p) := fun w hw p hp => by
      rcases List.getElem_of_mem hw with ⟨idx, hidx, rfl⟩
      have hinf := getElem_infix_joinMacroWithSentinels (5 * inst'.m + 2) ws ⟨idx, hidx⟩
      rw [← hC_elemEq] at hinf; exact (hC_elem_ptrs p (hinf.subset hp)).2.2
    have hCostElem := wordCost_macro3DM_elem_eq inst' hτ₁ hwsLen hwsDer hwsElem
    rw [← hC_elemEq] at hCostElem; have hTele := wordCost_partialExpand_add P hder₁
    have hEvNodup : ev.Nodup := by
      rw [List.nodup_iff_count_le_one]; intro p; by_contra hgt
      have h2e : 2 ≤ (expandEvents σ₁ P steps₁ C₁).count p := by dsimp only [ev] at hgt; omega
      have h2u : 2 ≤ (usedPtrs σ₁ steps₁ C₁).count p := le_trans h2e (count_expandEvents_le_usedPtrs P p hder₁)
      have hmem : p ∈ ev := List.count_pos_iff.mp (by omega)
      have hPtrue : ¬ IsElemWord inst'.m (τ₁ p) := by simpa [P] using (mem_expandEvents_prop P hder₁ hmem).1
      rcases two_occ_of_two_usedPtrs hder₁ h2u with ⟨tp, kp, hdp, htwo⟩
      rw [← hτ₁ p tp kp hdp] at htwo
      exact hPtrue (macro3DM_two_occ_isElem hlin (hPtrUsed p (mem_expandEvents_prop P hder₁ hmem).2).2 htwo)
    have hLitInD1 : ∀ {u : List ℕ}, u.length = 3 →
        (∃ i : Fin (macro3DMBlocks inst').length, ∃ p, ws[i.1]'(by rw [hwsLen]; exact i.2) = [Sum.inr p] ∧ τ₁ p = u) →
        u.map Sum.inl <:+: D₁ := by
      rintro u hu3 ⟨i, p0, hwEq, hp0eq⟩
      have hp0mem : Sum.inr p0 ∈ C_elem := by
        have hinf := getElem_infix_joinMacroWithSentinels (5 * inst'.m + 2) ws ⟨i.1, by rw [hwsLen]; exact i.2⟩
        rw [← hC_elemEq] at hinf; exact hinf.subset (by rw [hwEq]; exact List.mem_singleton_self _)
      have hp0used := (ptr_of_mem_partialExpand P hder₁ hp0mem).2
      rcases usedPtrs_spec hder₁ hp0used with ⟨tp0, kp0, _, hdp0, _⟩
      have htp0 : tp0 = u := (hτ₁ p0 tp0 kp0 hdp0).symm.trans hp0eq; subst htp0
      exact literal_triple_in_D_of_used_ptr hσ₁ hτ₁ (fun p hp => ⟨(hPtrInD1 p hp).1, (hPtrInD1 p hp).2.1⟩)
        (hPtrUsed p0 hp0used).1 hu3 hdp0
    by_cases hK0 : ev.length = 0
    · have hevNil : ev = [] := List.eq_nil_of_length_eq_zero hK0
      change wordCost 2 C_elem + 2 * ev.length = wordCost 2 C₁ + (ev.map fun p => wordCost 2 (σ₁ p)).sum at hTele
      rw [hevNil] at hTele
      simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hTele
      have hExtraLt : ∑ i : Fin (macro3DMBlocks inst').length,
          blockExtraCoin inst'.m τ₁ (macro3DMBlocks inst')[i.1] (ws[i.1]'(by rw [hwsLen]; exact i.2)) <
          macroReps inst'.m := by unfold macroReps; omega
      rcases pigeonhole_elem_ptrs_of_extra_lt inst' hτ₁ hwsLen hwsDer hwsElem hExtraLt with ⟨hPW, hPX, hPY⟩
      have hAll5m : ∀ a < 5 * inst'.m, Sum.inl a ∈ D₁ := fun a ha => by
        by_cases c1 : a < 2 * inst'.m
        · exact (hLitInD1 rfl (hPW ⟨a / 2, by omega⟩)).subset (by simp [mWordW]; omega)
        · by_cases c2 : a < 3 * inst'.m
          · exact (hLitInD1 rfl (hPX ⟨a - 2 * inst'.m, by omega⟩)).subset (by simp [mWordX]; omega)
          · exact (hLitInD1 rfl (hPY ⟨(a - 3 * inst'.m) / 2, by omega⟩)).subset (by simp [mWordY]; omega)
      have hcard : 5 * inst'.m ≤ D₁.length :=
        calc 5 * inst'.m = ((Finset.range (5 * inst'.m)).image Sum.inl).card := by
              rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h), Finset.card_range]
          _ ≤ D₁.toFinset.card := Finset.card_le_card fun c hc => by
              rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
              exact List.mem_toFinset.mpr (hAll5m a (Finset.mem_range.mp ha))
          _ ≤ D₁.length := List.toFinset_card_le D₁
      have := wordCost_eq_length_add (by decide : 1 ≤ 2) D₁; omega
    · have hK : 1 ≤ ev.length := by omega
      set K := ev.length
      have hWit : ∀ p ∈ ev, ∃ l0, l0 + (σ₁ p).length ≤ D₁.length ∧ subslice D₁ l0 (σ₁ p).length = σ₁ p := fun p hp => by
        rcases hσ₁ p (hPtrUsed p (mem_expandEvents_prop P hder₁ hp).2).1 with ⟨pre, _, hEq⟩
        exact ⟨pre.length, by rw [← hEq]; simp [List.length_append],
          by rw [← hEq, subslice, List.append_assoc, List.drop_left, List.take_left]⟩
      let wL : ℕ → ℕ := fun p => if hp : p ∈ ev then Classical.choose (hWit p hp) else 0
      let wR : ℕ → ℕ := fun p => wL p + (σ₁ p).length
      have hwSpec : ∀ p ∈ ev, wR p ≤ D₁.length ∧ subslice D₁ (wL p) (wR p - wL p) = σ₁ p := fun p hp => by
        simp only [wL, wR, hp, ↓reduceDIte, Nat.add_sub_cancel_left]; exact Classical.choose_spec (hWit p hp)
      have hSubDer : ∀ {u : List MacroSymbol}, (∀ c ∈ u, c ∈ D₁) →
          ∃ tu ku, DerivesIn σ₁ u tu ku ∧ wordCost 2 u ≤ tu.length ∧
            ((∃ q, Sum.inr q ∈ u) → wordCost 2 u + 1 ≤ tu.length) := by
        intro u; induction u with
        | nil => intro _; exact ⟨[], 0, DerivesIn.nil, le_refl _, fun ⟨_, h⟩ => by cases h⟩
        | cons c u' ih =>
          intro hu; rcases ih (fun x hx => hu x (List.mem_cons_of_mem _ hx)) with ⟨tu', ku', hd', hle', hstr'⟩
          cases c with
          | inl a =>
            have hw : wordCost 2 (Sum.inl a :: u') = 1 + wordCost 2 u' := by
              rw [wordCost, List.map_cons, List.sum_cons]; rfl
            refine ⟨a :: tu', ku', DerivesIn.inl hd', by rw [hw, List.length_cons]; omega, ?_⟩
            rintro ⟨q, hq⟩; rcases List.mem_cons.mp hq with h0 | h1
            · cases h0
            · have := hstr' ⟨q, h1⟩; rw [hw, List.length_cons]; omega
          | inr q =>
            have hw : wordCost 2 (Sum.inr q :: u') = 2 + wordCost 2 u' := by
              rw [wordCost, List.map_cons, List.sum_cons]; rfl
            rcases hPtrInD1 q (hu _ List.mem_cons_self) with ⟨_, _, kq, hdq⟩
            exact ⟨τ₁ q ++ tu', kq + 1 + ku', DerivesIn.inr hdq hd', by rw [hw, List.length_append]; omega,
              fun _ => by rw [hw, List.length_append]; omega⟩
      have hNoInc : ∀ p1 ∈ ev, ∀ p2 ∈ ev, p1 ≠ p2 → ¬ (σ₁ p1 <:+: σ₁ p2) := fun p1 hp1 p2 hp2 hne hinf => by
        have hP1 : ¬ IsElemWord inst'.m (τ₁ p1) := by simpa [P] using (mem_expandEvents_prop P hder₁ hp1).1
        have hu1 := (mem_expandEvents_prop P hder₁ hp1).2; have hu2 := (mem_expandEvents_prop P hder₁ hp2).2
        rcases usedPtrs_spec hder₁ hu1 with ⟨tp1, kp1, _, hdp1, _⟩
        have htwo := two_occ_of_two_distinct_usedPtrs hne (List.infix_refl _) hinf hdp1 hder₁ hu1 hu2
        rw [← hτ₁ p1 tp1 kp1 hdp1] at htwo; exact hP1 (macro3DM_two_occ_isElem hlin (hPtrUsed p1 hu1).2 htwo)
      have hwL_inj : Set.InjOn wL (ev.toFinset : Set ℕ) := fun p1 hp1 p2 hp2 hEq => by
        by_contra hne; have hp1' := List.mem_toFinset.mp hp1; have hp2' := List.mem_toFinset.mp hp2
        rcases hwSpec p1 hp1' with ⟨hr1, hs1⟩; rcases hwSpec p2 hp2' with ⟨hr2, hs2⟩
        rcases le_total (wR p1) (wR p2) with hle | hle
        · exact hNoInc p1 hp1' p2 hp2' hne
            (by rw [← hs1, ← hs2]; exact subslice_isInfix_of_le D₁ (le_of_eq hEq.symm) hle hr2)
        · exact hNoInc p2 hp2' p1 hp1' (Ne.symm hne)
            (by rw [← hs1, ← hs2]; exact subslice_isInfix_of_le D₁ (le_of_eq hEq) hle hr1)
      set S : Finset ℕ := ev.toFinset.image wL
      have hScard : S.card = K := by rw [Finset.card_image_of_injOn hwL_inj, List.toFinset_card_of_nodup hEvNodup]
      let emb : Fin K ↪o ℕ := S.orderEmbOfFin hScard
      have hpOfEx : ∀ a : Fin K, ∃ p ∈ ev, wL p = emb a := fun a => by
        rcases Finset.mem_image.mp (S.orderEmbOfFin_mem hScard a) with ⟨p, hp, hEq⟩
        exact ⟨p, List.mem_toFinset.mp hp, hEq⟩
      let pOf : Fin K → ℕ := fun a => Classical.choose (hpOfEx a)
      have hpOf_mem : ∀ a : Fin K, pOf a ∈ ev := fun a => (Classical.choose_spec (hpOfEx a)).1
      have hpOf_L : ∀ a : Fin K, wL (pOf a) = emb a := fun a => (Classical.choose_spec (hpOfEx a)).2
      have hpOf_inj : Function.Injective pOf := fun a b hEq =>
        emb.injective ((hpOf_L a).symm.trans ((congrArg wL hEq).trans (hpOf_L b)))
      let l : Fin K → ℕ := fun a => emb a; let r : Fin K → ℕ := fun a => wR (pOf a)
      have hl : ∀ a b : Fin K, a.1 < b.1 → l a < l b := fun _ _ hab => emb.strictMono hab
      have hlr : ∀ a : Fin K, l a ≤ r a ∧ r a ≤ D₁.length := fun a =>
        ⟨by dsimp only [l, r]; rw [← hpOf_L a]; simp [wR], (hwSpec (pOf a) (hpOf_mem a)).1⟩
      have hlr_lt : ∀ a : Fin K, l a < r a := fun a => by
        have hu_a := (mem_expandEvents_prop P hder₁ (hpOf_mem a)).2; have hlen3 := (hPtrUsed (pOf a) hu_a).2
        rcases usedPtrs_spec hder₁ hu_a with ⟨tp, kp, _, hdp, _⟩
        have hpos : 0 < (σ₁ (pOf a)).length := by
          cases hEq : σ₁ (pOf a) with
          | nil =>
            rw [hEq] at hdp; cases hdp
            rw [hτ₁ (pOf a) [] 0 (by rw [hEq]; exact DerivesIn.nil)] at hlen3; simp at hlen3
          | cons _ _ => simp
        dsimp only [l, r]; rw [← hpOf_L a]; simp only [wR]; omega
      have hsubEq : ∀ a : Fin K, subslice D₁ (l a) (r a - l a) = σ₁ (pOf a) := fun a => by
        dsimp only [l, r]; rw [← hpOf_L a]; exact (hwSpec (pOf a) (hpOf_mem a)).2
      have hr : ∀ a b : Fin K, a.1 < b.1 → r a < r b := fun a b hab => by
        by_contra hle; have hne : pOf b ≠ pOf a := fun h => by have := congrArg Fin.val (hpOf_inj h); omega
        exact hNoInc (pOf b) (hpOf_mem b) (pOf a) (hpOf_mem a) hne
          (by rw [← hsubEq b, ← hsubEq a]; exact subslice_isInfix_of_le D₁ (le_of_lt (hl a b hab)) (by omega) (hlr a).2)
      have hOv : ∀ j : Fin (K - 1),
          let O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
          wordCost 2 O ≤ 3 ∧ (wordCost 2 O = 3 → ∃ v, IsElemWord inst'.m v ∧ O = v.map Sum.inl) := fun j => by
        set O := subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)
        rcases hSubDer (u := O) (fun c hc => List.mem_of_mem_drop (List.mem_of_mem_take hc)) with
          ⟨tO, kO, hdO, hleO, hstrO⟩
        have hO1 : O <:+: σ₁ (pOf ⟨j.1, by omega⟩) := by
          rw [← hsubEq ⟨j.1, by omega⟩]; exact subslice_isInfix_of_le D₁
            (le_of_lt (hl ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (by simp))) (le_refl _) (hlr _).2
        have hO2 : O <:+: σ₁ (pOf ⟨j.1 + 1, by omega⟩) := by
          rw [← hsubEq ⟨j.1 + 1, by omega⟩]; exact subslice_isInfix_of_le D₁ (le_refl _)
            (le_of_lt (hr ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩ (by simp))) (hlr _).2
        have hne : pOf ⟨j.1, by omega⟩ ≠ pOf ⟨j.1 + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hpOf_inj h); simp at this
        have htwo := two_occ_of_two_distinct_usedPtrs hne hO1 hO2 hdO hder₁
          (mem_expandEvents_prop P hder₁ (hpOf_mem ⟨j.1, by omega⟩)).2
          (mem_expandEvents_prop P hder₁ (hpOf_mem ⟨j.1 + 1, by omega⟩)).2
        have htO_le3 : tO.length ≤ 3 := by
          by_cases h3 : 3 ≤ tO.length
          · rcases macro3DM_two_occ_isElem hlin h3 htwo with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
              simp [mWordW, mWordX, mWordY]
          · omega
        refine ⟨by omega, fun hw3 => ?_⟩
        have hnoPtr : ∀ q, Sum.inr q ∉ O := fun q hq => by have := hstrO ⟨q, hq⟩; omega
        have hpure : ∀ {u t ku}, (∀ q, Sum.inr q ∉ u) → DerivesIn σ₁ u t ku → u = t.map Sum.inl := by
          intro u t ku hnp hd; induction hd with
          | nil => rfl
          | inl _ ih => simp [ih fun q hq => hnp q (List.mem_cons_of_mem _ hq)]
          | @inr q _ _ _ _ _ _ _ _ _ => exact (hnp q List.mem_cons_self).elim
        exact ⟨tO, macro3DM_two_occ_isElem hlin (by omega) htwo, hpure hnoPtr hdO⟩
      have hEvSum : ∀ (g : ℕ → ℕ), (ev.map g).sum = ∑ a : Fin K, g (pOf a) := fun g => by
        rw [← List.sum_toFinset _ hEvNodup]
        refine (Finset.sum_bij (fun a _ => pOf a) (fun a _ => List.mem_toFinset.mpr (hpOf_mem a))
          (fun _ _ _ _ h => hpOf_inj h) (fun p hp => ?_) (fun _ _ => rfl)).symm
        have hmem := (S.range_orderEmbOfFin hScard).symm ▸ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        rcases (hmem : wL p ∈ Set.range emb) with ⟨a, ha⟩
        exact ⟨a, Finset.mem_univ a, hwL_inj (Finset.mem_coe.mpr (List.mem_toFinset.mpr (hpOf_mem a)))
          (Finset.mem_coe.mpr hp) ((hpOf_L a).trans ha)⟩
      have hSumCostEv : (ev.map fun p => wordCost 2 (σ₁ p)).sum =
          (∑ i ∈ emdcpUnion l r, symCost 2 (D₁[i]?.getD (Sum.inr 0))) +
          ∑ j : Fin (K - 1),
            wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) := by
        rw [hEvSum, Finset.sum_congr rfl
            (g := fun a : Fin K => ∑ i ∈ finInterval (l a) (r a), symCost 2 (D₁[i]?.getD (Sum.inr 0)))
            fun a _ => by rw [← hsubEq a, ← sum_symCost_eq_wordCost_subslice D₁ (hlr a).1 (hlr a).2],
          proper_interval_sum_eq l r (fun i => symCost 2 (D₁[i]?.getD (Sum.inr 0))) hl hr (fun a => (hlr a).1)]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hle : l ⟨j.1 + 1, by omega⟩ ≤ r ⟨j.1, by omega⟩
        · exact sum_symCost_eq_wordCost_subslice D₁ hle (hlr _).2
        · have hempty : finInterval (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩) = ∅ := by
            ext i; simp only [mem_finInterval, Finset.notMem_empty, iff_false]; omega
          rw [hempty]; simp [show r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩ = 0 by omega, subslice, wordCost]
      have hD1Split : wordCost 2 D₁ =
          (∑ i ∈ (Finset.range D₁.length) \ emdcpUnion l r, symCost 2 (D₁[i]?.getD (Sum.inr 0))) +
          ∑ i ∈ emdcpUnion l r, symCost 2 (D₁[i]?.getD (Sum.inr 0)) := by
        have h0 := sum_symCost_eq_wordCost_subslice D₁ (l := 0) (r := D₁.length) (Nat.zero_le _) (le_refl _)
        have hf0 : finInterval 0 D₁.length = Finset.range D₁.length := by ext i; simp [mem_finInterval]
        rw [hf0] at h0
        rw [show wordCost 2 D₁ = ∑ i ∈ Finset.range D₁.length, symCost 2 (D₁[i]?.getD (Sum.inr 0)) by
          simpa [subslice] using h0.symm, ← Finset.sum_sdiff (emdcp_union_subset_range hlr)]
      set extraCoin := ∑ i : Fin (macro3DMBlocks inst').length,
        blockExtraCoin inst'.m τ₁ (macro3DMBlocks inst')[i.1] (ws[i.1]'(by rw [hwsLen]; exact i.2))
      have hCoreIneq : (∑ i ∈ (Finset.range D₁.length) \ emdcpUnion l r, symCost 2 (D₁[i]?.getD (Sum.inr 0))) +
          extraCoin + 2 * (K - 1) ≤
          2 * inst'.m + ∑ j : Fin (K - 1),
            wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) := by
        change wordCost 2 C_elem + 2 * K = wordCost 2 C₁ + (ev.map fun p => wordCost 2 (σ₁ p)).sum at hTele
        change wordCost 2 C_elem = macro3DMBase inst' + extraCoin at hCostElem
        have : 2 * K = 2 + 2 * (K - 1) := by omega
        omega
      have hLocLe : ∑ a : Fin K, ∑ i ∈ finInterval (l a) (r a), localExtra2 inst'.m D₁ (l a) (r a) i ≤
          2 * extraCoin :=
        calc ∑ a : Fin K, ∑ i ∈ finInterval (l a) (r a), localExtra2 inst'.m D₁ (l a) (r a) i
            = ∑ a : Fin K, wordExtra2Aux inst'.m false (σ₁ (pOf a)) := Finset.sum_congr rfl fun a _ => by
                rw [sum_localExtra2_eq_wordExtra2Aux _ _ (hlr a).1 (hlr a).2, hsubEq a]
          _ = (ev.map fun p => wordExtra2Aux inst'.m false (σ₁ p)).sum :=
              (hEvSum (fun p => wordExtra2Aux inst'.m false (σ₁ p))).symm
          _ ≤ wordExtra2Aux inst'.m false C_elem := by
              have hpe := wordExtra2Aux_partialExpand inst'.m P hder₁ false
              change wordExtra2Aux inst'.m false C₁ + (ev.map fun p => wordExtra2Aux inst'.m false (σ₁ p)).sum ≤
                wordExtra2Aux inst'.m false C_elem at hpe; omega
          _ ≤ 2 * extraCoin := by
              rw [hC_elemEq]; exact wordExtra2Aux_joinMacroWithSentinels_le inst' hτ₁ hwsLen hwsDer hwsElem
      rcases emdcp_uScore_budget_le hK D₁ l r hl hr hlr hlr_lt hOv (by omega) with ⟨_, hMainLe, hBadLe⟩
      have hOvBound : ∑ j : Fin (K - 1),
          wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) ≤
          2 * (K - 1) + (Finset.univ.filter fun j : Fin (K - 1) =>
            wordCost 2 (subslice D₁ (l ⟨j.1 + 1, by omega⟩) (r ⟨j.1, by omega⟩ - l ⟨j.1 + 1, by omega⟩)) = 3).card := by
        rw [Finset.card_filter, show 2 * (K - 1) = ∑ _j : Fin (K - 1), 2 by simp [Nat.mul_comm],
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => by have := (hOv j).1; split_ifs <;> omega
      have hExtraLt : extraCoin < macroReps inst'.m := by unfold macroReps; omega
      rcases pigeonhole_elem_ptrs_of_extra_lt inst' hτ₁ hwsLen hwsDer hwsElem hExtraLt with ⟨hPW, hPX, hPY⟩
      rcases emdcp_window_saturation D₁ l r hl hr hlr hOv hMainLe
          (fun w => hLitInD1 rfl (hPW w)) (fun x => hLitInD1 rfl (hPX x)) (fun y => hLitInD1 rfl (hPY y)) with
        ⟨kX, wOf, yOf, hwInj, hyInj, hSat⟩
      have hTriple : ∀ x : Fin inst'.m, (wOf x, x, yOf x) ∈ inst'.triples := fun x => by
        rcases hSat x with ⟨hk2, hkLen, hw1, hx0, hx1, hx2, hy1, hsc_mid, hW2, hY2⟩
        rcases emdcp_window_containment D₁ l r hl hr hlr hOv hk2 hkLen hw1 hx0 hx1 hx2 hy1 hsc_mid hW2 hY2 with
          ⟨a, hinf5⟩
        rw [hsubEq a] at hinf5
        rcases usedPtrs_spec hder₁ (mem_expandEvents_prop P hder₁ (hpOf_mem a)).2 with ⟨_, _, _, hda, hinf_ta⟩
        rcases hinf5 with ⟨_, suf, hEq⟩; rw [← hEq] at hda
        rcases derivesIn_split hda with ⟨_, tsuf, _, _, rfl, _, hd1, _⟩
        rcases derivesIn_split hd1 with ⟨tpre, _, _, _, rfl, _, _, hd5⟩
        rcases derivesIn_unique hd5 (derivesIn_map_inl σ₁ _) with ⟨rfl, _⟩
        have hlt5 : ∀ c ∈ [2 * (wOf x).1 + 1, 5 * inst'.m, 2 * inst'.m + x.1, 5 * inst'.m + 1,
            3 * inst'.m + 2 * (yOf x).1], c < 5 * inst'.m + 2 := fun c hc => by
          have := (wOf x).2; have := x.2; have := (yOf x).2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega
        rcases infix_block_of_no_sent (5 * inst'.m + 2) (macro3DMBlocks inst')
            (fun b hb => (macro3DMBlocks_props inst' b hb).1) (by simp) hlt5
            (List.IsInfix.trans ⟨tpre, tsuf, by simp [List.append_assoc]⟩ hinf_ta) with ⟨idx, hinf_b⟩
        have hb_mem : (macro3DMBlocks inst')[idx.1] ∈ macro3DMBlocks inst' := List.getElem_mem idx.2
        dsimp only [macro3DMBlocks] at hinf_b hb_mem
        simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
          List.mem_replicate, List.mem_map] at hb_mem
        rcases hb_mem with ((⟨_, _, hbEq⟩ | ⟨_, _, hbEq⟩) | ⟨_, _, hbEq⟩) | ⟨tr, htr, hbEq⟩
        · rw [hbEq] at hinf_b; have := hinf_b.length_le; simp [mWordW] at this
        · rw [hbEq] at hinf_b; have := hinf_b.length_le; simp [mWordX] at this
        · rw [hbEq] at hinf_b; have := hinf_b.length_le; simp [mWordY] at this
        · rw [← hbEq] at hinf_b
          have hmemW : 2 * (wOf x).1 + 1 ∈ mWordT inst'.m tr := hinf_b.subset (by simp)
          have hmemX : 2 * inst'.m + x.1 ∈ mWordT inst'.m tr := hinf_b.subset (by simp)
          have hmemY : 3 * inst'.m + 2 * (yOf x).1 ∈ mWordT inst'.m tr := hinf_b.subset (by simp)
          have := (wOf x).2; have := x.2; have := (yOf x).2; have := tr.1.2; have := tr.2.1.2; have := tr.2.2.2
          simp only [mWordT, List.mem_cons, List.not_mem_nil, or_false] at hmemW hmemX hmemY
          have hwEq : (wOf x).1 = tr.1.1 := by rcases hmemW with h | h | h | h | h | h | h <;> omega
          have hxEq : x.1 = tr.2.1.1 := by rcases hmemX with h | h | h | h | h | h | h <;> omega
          have hyEq : (yOf x).1 = tr.2.2.1 := by rcases hmemY with h | h | h | h | h | h | h <;> omega
          exact (show (wOf x, x, yOf x) = tr from
            Prod.ext (Fin.ext hwEq) (Prod.ext (Fin.ext hxEq) (Fin.ext hyEq))) ▸ htr
      have hwBij := fin_bijective_of_injective hwInj; have hyBij := fin_bijective_of_injective hyInj
      let f : Fin inst'.m → Fin inst'.m := fun w => Classical.choose (hwBij.2 w)
      have hf_val : ∀ w : Fin inst'.m, wOf (f w) = w := fun w => Classical.choose_spec (hwBij.2 w)
      exact (threeDMYes_linearize3DM_iff inst).mpr ⟨f, fun w => yOf (f w),
        fin_bijective_of_injective fun w1 w2 hEq => by rw [← hf_val w1, ← hf_val w2, hEq],
        hyBij.comp (fin_bijective_of_injective fun w1 w2 hEq => by rw [← hf_val w1, ← hf_val w2, hEq]),
        fun w => by have h := hTriple (f w); rwa [hf_val w] at h⟩

/-- **Exact `3DM ≤_p EXTERNAL MACRO DATA COMPRESSION` ([SR22]) Equivalence:** -/
theorem reduce3DMToEMDCP_iff (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ ExternalMacroDataCompressionFeasible (reduce3DMToEMDCP inst) :=
  ⟨reduce3DMToEMDCP_forward, reduce3DMToEMDCP_backward⟩

/-- End-to-end polynomial-size reduction `3-SAT → EXTERNAL MACRO DATA COMPRESSION` ([SR22]). -/
def reduce3SATToEMDCP (φ : Formula3SAT) : ExternalMacroDataCompressionInstance :=
  reduce3DMToEMDCP (reduce3SATTo3DM φ)

/-- **Storer–Szymanski (1982) Unified `EMDCP` ([SR22]) & `IMDCP` ([SR23]) `NP`-Completeness
(`ss82_3sat_to_emdcp_and_imdcp`):**
For every `3-SAT` formula `φ`, `reduce3SATToEMDCP φ` and `reduce3SATToIMDCP φ` are `WellFormed`
polynomially-sized macro compression instances satisfying exact bidirectional equivalences with
`Satisfiable3SAT φ` (discharging both `ExternalMacroDataCompressionWanted.lean` and
`InternalMacroDataCompressionWanted.lean` in https://github.com/facebookresearch/atlas-lean ). -/
theorem ss82_3sat_to_emdcp_and_imdcp (φ : Formula3SAT) :
    WellFormed (reduce3SATToEMDCP φ) ∧
    WellFormed (reduce3SATToIMDCP φ) ∧
    (Satisfiable3SAT φ ↔ ExternalMacroDataCompressionFeasible (reduce3SATToEMDCP φ)) ∧
    (Satisfiable3SAT φ ↔ InternalMacroDataCompressionFeasible (reduce3SATToIMDCP φ)) :=
  ⟨reduce3DMToEMDCP_wellFormed _, reduce3DMToIMDCP_wellFormed _,
    (reduce3SATTo3DM_iff φ).trans (reduce3DMToEMDCP_iff _),
    (reduce3SATTo3DM_iff φ).trans (reduce3DMToIMDCP_iff _)⟩

end PNP.KP18StringAttractorNPCompleteAndAccessTheorem
