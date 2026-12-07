/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CES86KripkeAndCTLSemanticsCore
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.FixedPoints

/-!
# Tarski–Knaster Fixed Points, Non-Trivial Cycles, and the Bottom-Up CTL Labeling Decider

This module develops the fixed-point semantics and executable model-checking algorithm of
E. M. Clarke, E. A. Emerson, and A. P. Sistla, *"Automatic verification of finite-state
concurrent systems using temporal logic specifications"*, *ACM Transactions on Programming
Languages and Systems* **8**(2):244–263 (April 1986), `doi:10.1145/5397.5399`.

## Contents

1. **Tarski–Knaster Monotone Fixed-Point Semantics (`Set S`):**
   - Existential and universal preimage operators `preESet`, `preASet` bundled as order
     homomorphisms `preEHom`, `preAHom`.
   - Exact fixed-point characterizations for every CTL temporal operator on left-total Kripke
     structures: `EX`, `AX`, `EU` (`lfp`), `EG` (`gfp`), `EF` (`lfp`), `AG` (`gfp`), `AF` (`lfp`),
     and `AU` (`lfp`).
2. **Finite-Lattice Kleene Stabilization (`Finset S`):**
   - Computable preimage operators `preE`, `preA` and monotone finite-set iteration lemmas
     showing that ascending chains from `∅` and descending chains from `Finset.univ` stabilize
     within `Fintype.card S` rounds (`finset_lfp_stabilizes`, `finset_gfp_stabilizes`).
   - Exact correspondence between the `|S|`-step Kleene approximants `euIterSet`, `egIterSet`
     and the Tarski–Knaster fixed points `lfp`/`gfp`.
3. **Non-Trivial Strongly Connected Component / Cycle Characterization of `EG`:**
   - Proof that `s ∈ satSet M (.EG φ)` holds iff `s` can reach a non-trivial cycle
     (`HasCycleIn`)—equivalently, a non-trivial strongly connected subgraph (`NonTrivialSCC`)—
     contained entirely inside `satSet M φ` (`ctlSat_EG_iff_hasCycleIn`,
     `ctlSat_EG_iff_nonTrivialSCC`).
4. **Executable Bottom-Up Labeling Algorithm & Flagship Theorem 1 (`ctlLabel`, `decideCTLSat`):**
   - Computable bottom-up labeling `ctlLabel M φ : Finset S`, proved sound and complete
     (`ctlLabel_sound_complete : s ∈ ctlLabel M φ ↔ ctlSat M s φ`), yielding the verified
     decider `decideCTLSat` and `Decidable (ctlSat M s φ)`.
   - Explicit work-cost accounting for both the elementary iterative fixed-point bound
     `O(|φ| · |S| · (|S| + |R|))` (`iterWorkCost_le`) and the bilinear backward-graph / SCC
     cost model `O(|φ| · (|S| + |R|))` (`bilinearWorkCost_le`).
-/

namespace PNP.CES86FixedPointLabelingCore

open PNP.CES86KripkeAndCTLSemanticsCore

/-! ## Section 1: Set-Level Preimage Operators and Tarski–Knaster Fixed Points -/

section SetFixedPoints

variable {S AP : Type}

/-- The semantic satisfaction set `{s | ctlSat M s φ}` of a CTL formula `φ` in `M`. -/
def satSet (M : KripkeStruct S AP) (φ : CTLFormula AP) : Set S :=
  {s | ctlSat M s φ}

/-- Existential preimage `preE(Z) = {s | ∃ t ∈ Z, s → t}`. -/
def preESet (M : KripkeStruct S AP) (Z : Set S) : Set S :=
  {s | ∃ t ∈ Z, M.rel s t = true}

/-- Universal preimage `preA(Z) = {s | ∀ t, s → t → t ∈ Z}`. -/
def preASet (M : KripkeStruct S AP) (Z : Set S) : Set S :=
  {s | ∀ t : S, M.rel s t = true → t ∈ Z}

/-- `preESet M` is monotone with respect to set inclusion. -/
theorem preESet_mono (M : KripkeStruct S AP) : Monotone (preESet M) := by
  intro X Y hXY s ⟨t, ht, hrel⟩
  exact ⟨t, hXY ht, hrel⟩

/-- `preASet M` is monotone with respect to set inclusion. -/
theorem preASet_mono (M : KripkeStruct S AP) : Monotone (preASet M) := by
  intro X Y hXY s hs t hrel
  exact hXY (hs t hrel)

/-- `preESet M` bundled as a monotone `OrderHom` on the complete lattice `Set S`. -/
def preEHom (M : KripkeStruct S AP) : Set S →o Set S :=
  ⟨preESet M, preESet_mono M⟩

/-- `preASet M` bundled as a monotone `OrderHom` on the complete lattice `Set S`. -/
def preAHom (M : KripkeStruct S AP) : Set S →o Set S :=
  ⟨preASet M, preASet_mono M⟩

/-- `EX φ` is characterized directly by `preESet`. -/
theorem satSet_EX (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    satSet M (.EX φ) = preESet M (satSet M φ) := by
  ext s
  simp only [satSet, preESet, ctlSat, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, hrel, hφ⟩; exact ⟨t, hφ, hrel⟩
  · rintro ⟨t, hφ, hrel⟩; exact ⟨t, hrel, hφ⟩

/-- `AX φ` is characterized directly by `preASet`. -/
theorem satSet_AX (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    satSet M (.AX φ) = preASet M (satSet M φ) := by
  ext s
  simp only [satSet, preASet, Set.mem_ofPred_eq, ctlSat_AX_iff]

/-- Monotone one-step `EU` transformer `Z ↦ B ∪ (A ∩ preESet M Z)`. -/
def euStepHom (M : KripkeStruct S AP) (A B : Set S) : Set S →o Set S where
  toFun Z := B ∪ (A ∩ preESet M Z)
  monotone' _ _ hXY :=
    Set.union_subset_union_right B (Set.inter_subset_inter_right A (preESet_mono M hXY))

/-- Monotone one-step `EG` transformer `Z ↦ A ∩ preESet M Z`. -/
def egStepHom (M : KripkeStruct S AP) (A : Set S) : Set S →o Set S where
  toFun Z := A ∩ preESet M Z
  monotone' _ _ hXY := Set.inter_subset_inter_right A (preESet_mono M hXY)

/-- Monotone one-step `AG` transformer `Z ↦ A ∩ preASet M Z`. -/
def agStepHom (M : KripkeStruct S AP) (A : Set S) : Set S →o Set S where
  toFun Z := A ∩ preASet M Z
  monotone' _ _ hXY := Set.inter_subset_inter_right A (preASet_mono M hXY)

/-- Monotone one-step `AU` transformer `Z ↦ B ∪ (A ∩ preASet M Z)`. -/
def auStepHom (M : KripkeStruct S AP) (A B : Set S) : Set S →o Set S where
  toFun Z := B ∪ (A ∩ preASet M Z)
  monotone' _ _ hXY :=
    Set.union_subset_union_right B (Set.inter_subset_inter_right A (preASet_mono M hXY))

/-- Monotone one-step `AF` transformer `Z ↦ A ∪ preASet M Z`. -/
def afStepHom (M : KripkeStruct S AP) (A : Set S) : Set S →o Set S where
  toFun Z := A ∪ preASet M Z
  monotone' _ _ hXY := Set.union_subset_union_right A (preASet_mono M hXY)

/-- **Tarski–Knaster Least Fixed-Point Theorem for `EU`:**
`satSet(E[φ U ψ]) = lfp (fun Z => satSet ψ ∪ (satSet φ ∩ preE Z))`. -/
theorem satSet_EU_eq_lfp (M : KripkeStruct S AP) (φ ψ : CTLFormula AP) :
    satSet M (.EU φ ψ) = (euStepHom M (satSet M φ) (satSet M ψ)).lfp := by
  set F := euStepHom M (satSet M φ) (satSet M ψ)
  apply le_antisymm
  · -- `satSet (EU φ ψ) ⊆ F.lfp` by induction on the witness step index `k`.
    have hstep : ∀ k (s : S) (π : KPath M s),
        ctlSat M (π.atStep k) ψ → (∀ j < k, ctlSat M (π.atStep j) φ) → s ∈ F.lfp := by
      intro k
      induction k with
      | zero =>
          intro s π hψ _
          rw [π.start] at hψ
          rw [← F.map_lfp]
          exact Or.inl hψ
      | succ k ih =>
          intro s π hψ hpre
          have hsφ : ctlSat M s φ := by
            have h0 := hpre 0 (Nat.zero_lt_succ k)
            rwa [π.start] at h0
          have hrel : M.rel s (π.atStep 1) = true := by
            have hs0 := π.step 0
            rwa [π.start] at hs0
          have ht : π.atStep 1 ∈ F.lfp := by
            apply ih (π.atStep 1) (π.shift 1)
            · simpa [KPath.shift, Nat.add_comm] using hψ
            · intro j hj
              simpa [KPath.shift, Nat.add_comm] using hpre (j + 1) (Nat.succ_lt_succ hj)
          rw [← F.map_lfp]
          exact Or.inr ⟨hsφ, ⟨π.atStep 1, ht, hrel⟩⟩
    intro s ⟨π, k, hψ, hpre⟩
    exact hstep k s π hψ hpre
  · -- `F.lfp ⊆ satSet (EU φ ψ)` because `satSet (EU φ ψ)` is a pre-fixed point of `F`.
    apply F.lfp_le
    intro s hs
    rcases hs with hψ | ⟨hφ, t, ⟨π, k, hkψ, hpre⟩, hrel⟩
    · obtain ⟨π⟩ := KPath.exists_from M s
      exact ⟨π, 0, by rwa [π.start], fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · refine ⟨KPath.cons hrel π, k + 1, hkψ, fun j hj => ?_⟩
      cases j with
      | zero => exact hφ
      | succ m => exact hpre m (Nat.lt_of_succ_lt_succ hj)

/-- **Tarski–Knaster Greatest Fixed-Point Theorem for `EG`:**
`satSet(EG φ) = gfp (fun Z => satSet φ ∩ preE Z)`. -/
theorem satSet_EG_eq_gfp (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    satSet M (.EG φ) = (egStepHom M (satSet M φ)).gfp := by
  set F := egStepHom M (satSet M φ)
  apply le_antisymm
  · -- `satSet (EG φ) ⊆ F.gfp` because `satSet (EG φ)` is a post-fixed point of `F`.
    apply F.le_gfp
    intro s ⟨π, hall⟩
    have hsφ : ctlSat M s φ := by
      have h0 := hall 0
      rwa [π.start] at h0
    have hrel : M.rel s (π.atStep 1) = true := by
      have hs0 := π.step 0
      rwa [π.start] at hs0
    exact ⟨hsφ, ⟨π.atStep 1, ⟨π.shift 1, fun k => hall (1 + k)⟩, hrel⟩⟩
  · -- `F.gfp ⊆ satSet (EG φ)` by coinductive path construction inside `F.gfp`.
    intro s hs
    have hstep : ∀ u ∈ F.gfp, ctlSat M u φ ∧ ∃ v ∈ F.gfp, M.rel u v = true := by
      intro u hu
      have hu' : u ∈ F F.gfp := by rwa [F.map_gfp]
      exact hu'
    let nextG : {u : S // u ∈ F.gfp} → {u : S // u ∈ F.gfp} := fun u =>
      let hex := (hstep u.1 u.2).2
      ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
    let seq : Nat → {u : S // u ∈ F.gfp} := Nat.rec ⟨s, hs⟩ (fun _ prev => nextG prev)
    have hrel : ∀ k, M.rel (seq k).1 (seq (k + 1)).1 = true := fun k => by
      change M.rel (seq k).1 (nextG (seq k)).1 = true
      exact (Classical.choose_spec (hstep (seq k).1 (seq k).2).2).2
    refine ⟨{ atStep := fun k => (seq k).1, start := rfl, step := hrel }, fun k => ?_⟩
    exact (hstep (seq k).1 (seq k).2).1

/-- **Tarski–Knaster Least Fixed-Point Theorem for `EF`:**
`satSet(EF φ) = lfp (fun Z => satSet φ ∪ (Set.univ ∩ preE Z))`. -/
theorem satSet_EF_eq_lfp (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    satSet M (.EF φ) = (euStepHom M Set.univ (satSet M φ)).lfp := by
  have htt : satSet M .tt = Set.univ := by ext s; simp [satSet, ctlSat]
  rw [CTLFormula.EF, satSet_EU_eq_lfp, htt]

/-- **Tarski–Knaster Greatest Fixed-Point Theorem for `AG`:**
`satSet(AG φ) = gfp (fun Z => satSet φ ∩ preA Z)`. -/
theorem satSet_AG_eq_gfp (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    satSet M (.AG φ) = (agStepHom M (satSet M φ)).gfp := by
  set F := agStepHom M (satSet M φ)
  apply le_antisymm
  · apply F.le_gfp
    intro s hs
    have hAG := (ctlSat_AG_iff M s φ).mp hs
    constructor
    · obtain ⟨π⟩ := KPath.exists_from M s
      have h0 := hAG π 0
      rwa [π.start] at h0
    · intro t hrel
      rw [satSet, Set.mem_ofPred_eq, ctlSat_AG_iff]
      intro π k
      exact hAG (KPath.cons hrel π) (k + 1)
  · intro s hs
    rw [satSet, Set.mem_ofPred_eq, ctlSat_AG_iff]
    intro π k
    have hmem : ∀ j, π.atStep j ∈ F.gfp := by
      intro j
      induction j with
      | zero => rwa [π.start]
      | succ j ih =>
          have ih' : π.atStep j ∈ F F.gfp := by rwa [F.map_gfp]
          exact ih'.2 (π.atStep (j + 1)) (π.step j)
    have hk : π.atStep k ∈ F F.gfp := by
      rw [F.map_gfp]
      exact hmem k
    exact hk.1

/-- **Tarski–Knaster Least Fixed-Point Theorem for `AU`:**
`satSet(A[φ U ψ]) = lfp (fun Z => satSet ψ ∪ (satSet φ ∩ preA Z))`. -/
theorem satSet_AU_eq_lfp (M : KripkeStruct S AP) (φ ψ : CTLFormula AP) :
    satSet M (.AU φ ψ) = (auStepHom M (satSet M φ) (satSet M ψ)).lfp := by
  classical
  set F := auStepHom M (satSet M φ) (satSet M ψ)
  apply le_antisymm
  · -- Contrapositive: if `s ∉ F.lfp`, build an infinite path from `s` violating `φ U ψ`.
    intro s hs
    by_contra hnot
    have hAU := (ctlSat_AU_iff M s φ ψ).mp hs
    have hstep : ∀ u, u ∉ F.lfp →
        ¬ ctlSat M u ψ ∧ (¬ ctlSat M u φ ∨ ∃ v, M.rel u v = true ∧ v ∉ F.lfp) := by
      intro u hu
      have hu' : u ∉ F F.lfp := by rwa [F.map_lfp]
      simp only [F, auStepHom, OrderHom.coe_mk, Set.mem_union, Set.mem_inter_iff, satSet, preASet,
        Set.mem_ofPred_eq, not_or, not_and] at hu'
      refine ⟨hu'.1, ?_⟩
      by_cases hφ : ctlSat M u φ
      · right
        have hnotAll := hu'.2 hφ
        push Not at hnotAll
        exact hnotAll
      · exact Or.inl hφ
    -- Choose a successor staying outside `F.lfp` whenever possible, otherwise any successor.
    let chooseNext : S → S := fun u =>
      if h : ∃ v, M.rel u v = true ∧ v ∉ F.lfp then Classical.choose h
      else Classical.choose (M.total u)
    have hrelNext : ∀ u, M.rel u (chooseNext u) = true := fun u => by
      dsimp only [chooseNext]
      split_ifs with h
      · exact (Classical.choose_spec h).1
      · exact Classical.choose_spec (M.total u)
    let seq : Nat → S := Nat.rec s (fun _ prev => chooseNext prev)
    let π : KPath M s := { atStep := seq, start := rfl, step := fun i => hrelNext (seq i) }
    obtain ⟨k, hkψ, hpre⟩ := hAU π
    have hout : ∀ j ≤ k, seq j ∉ F.lfp := by
      intro j
      induction j with
      | zero => intro _; exact hnot
      | succ j ih =>
          intro hle
          have hjout : seq j ∉ F.lfp := ih (Nat.le_of_succ_le hle)
          have hjφ : ctlSat M (seq j) φ := hpre j (Nat.lt_of_succ_le hle)
          have hex : ∃ v, M.rel (seq j) v = true ∧ v ∉ F.lfp :=
            (hstep (seq j) hjout).2.resolve_left (not_not.mpr hjφ)
          change chooseNext (seq j) ∉ F.lfp
          dsimp only [chooseNext]
          rw [dite_eq_left hex]
          exact (Classical.choose_spec hex).2
    exact (hstep (seq k) (hout k (le_refl k))).1 hkψ
  · -- `F.lfp ⊆ satSet (AU φ ψ)` because `satSet (AU φ ψ)` is a pre-fixed point of `F`.
    apply F.lfp_le
    intro s hs
    rw [satSet, Set.mem_ofPred_eq, ctlSat_AU_iff]
    rcases hs with hψ | ⟨hφ, hall⟩
    · intro π
      exact ⟨0, by rwa [π.start], fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · intro π
      have hrel : M.rel s (π.atStep 1) = true := by
        have h0 := π.step 0
        rwa [π.start] at h0
      have h1 : ctlSat M (π.atStep 1) (.AU φ ψ) := hall (π.atStep 1) hrel
      obtain ⟨k, hkψ, hpre⟩ := (ctlSat_AU_iff M (π.atStep 1) φ ψ).mp h1 (π.shift 1)
      refine ⟨k + 1, ?_, fun j hj => ?_⟩
      · simpa [KPath.shift, Nat.add_comm] using hkψ
      · cases j with
        | zero => rwa [π.start]
        | succ m =>
            simpa [KPath.shift, Nat.add_comm] using hpre m (Nat.lt_of_succ_lt_succ hj)

/-- **Tarski–Knaster Least Fixed-Point Theorem for `AF`:**
`satSet(AF φ) = lfp (fun Z => satSet φ ∪ preA Z)`. -/
theorem satSet_AF_eq_lfp (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    satSet M (.AF φ) = (afStepHom M (satSet M φ)).lfp := by
  have hEq : satSet M (.AF φ) = satSet M (.AU .tt φ) := by
    ext s
    simp only [satSet, Set.mem_ofPred_eq, ctlSat_AF_iff, ctlSat_AU_iff, PathF, PathU, ctlSat]
    constructor
    · intro h π
      obtain ⟨k, hk⟩ := h π
      exact ⟨k, hk, fun _ _ => trivial⟩
    · intro h π
      obtain ⟨k, hk, _⟩ := h π
      exact ⟨k, hk⟩
  have hHom : auStepHom M (satSet M .tt) (satSet M φ) = afStepHom M (satSet M φ) := by
    ext Z s
    simp [auStepHom, afStepHom, satSet, ctlSat]
  rw [hEq, satSet_AU_eq_lfp, hHom]

end SetFixedPoints

/-! ## Section 2: Finite-Lattice Kleene Iteration and Stabilization (`Finset S`) -/

section FinsetFixedPoints

variable {S AP : Type}

/-- Computable existential preimage `preE M Z = {s | ∃ t ∈ Z, s → t}` on `Finset S`. -/
def preE [Fintype S] (M : KripkeStruct S AP) (Z : Finset S) : Finset S :=
  Finset.univ.filter (fun s => ∃ t ∈ Z, M.rel s t = true)

/-- Computable universal preimage `preA M Z = {s | ∀ t, s → t → t ∈ Z}` on `Finset S`. -/
def preA [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (Z : Finset S) : Finset S :=
  Finset.univ.filter (fun s => ∀ t : S, M.rel s t = true → t ∈ Z)

/-- Membership specification for computable `preE`. -/
@[simp] theorem mem_preE [Fintype S] (M : KripkeStruct S AP) (Z : Finset S) (s : S) :
    s ∈ preE M Z ↔ ∃ t ∈ Z, M.rel s t = true := by
  simp [preE]

/-- Membership specification for computable `preA`. -/
@[simp] theorem mem_preA [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (Z : Finset S) (s : S) :
    s ∈ preA M Z ↔ ∀ t : S, M.rel s t = true → t ∈ Z := by
  simp [preA]

/-- Coercing `preE M Z` to `Set S` matches `preESet M ↑Z`. -/
theorem coe_preE [Fintype S] (M : KripkeStruct S AP) (Z : Finset S) :
    (preE M Z : Set S) = preESet M (Z : Set S) := by
  ext s
  simp [preESet]

/-- Coercing `preA M Z` to `Set S` matches `preASet M ↑Z`. -/
theorem coe_preA [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (Z : Finset S) :
    (preA M Z : Set S) = preASet M (Z : Set S) := by
  ext s
  simp [preASet]

/-- `preE M` is monotone on `Finset S`. -/
theorem preE_mono [Fintype S] (M : KripkeStruct S AP) : Monotone (preE M) := by
  intro X Y hXY s hs
  rw [mem_preE] at hs ⊢
  obtain ⟨t, ht, hrel⟩ := hs
  exact ⟨t, hXY ht, hrel⟩

/-- `preA M` is monotone on `Finset S`. -/
theorem preA_mono [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) : Monotone (preA M) := by
  intro X Y hXY s hs
  rw [mem_preA] at hs ⊢
  intro t hrel
  exact hXY (hs t hrel)

/-- If a monotone map `F` on `Finset S` fixes `X`, then all further iterates equal `X`. -/
theorem iterate_fixed {F : Finset S → Finset S} {X : Finset S} (hfix : F X = X) :
    ∀ k : Nat, F^[k] X = X
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hfix, iterate_fixed hfix k]

/-- Ascending Kleene chain from `∅` is monotone: `F^[k] ∅ ⊆ F^[k + 1] ∅`. -/
theorem iterate_empty_subset_succ {F : Finset S → Finset S} (hmono : Monotone F) :
    ∀ k : Nat, F^[k] ∅ ⊆ F^[k + 1] ∅
  | 0 => Finset.empty_subset _
  | k + 1 =>
      calc F^[k + 1] ∅ = F (F^[k] ∅) := Function.iterate_succ_apply' F k ∅
        _ ⊆ F (F^[k + 1] ∅) := hmono (iterate_empty_subset_succ hmono k)
        _ = F^[k + 2] ∅ := (Function.iterate_succ_apply' F (k + 1) ∅).symm

/-- Descending Kleene chain from `Finset.univ` is antitone: `F^[k + 1] univ ⊆ F^[k] univ`. -/
theorem iterate_univ_succ_subset [Fintype S] {F : Finset S → Finset S} (hmono : Monotone F) :
    ∀ k : Nat, F^[k + 1] Finset.univ ⊆ F^[k] Finset.univ
  | 0 => Finset.subset_univ _
  | k + 1 =>
      calc F^[k + 2] Finset.univ = F (F^[k + 1] Finset.univ) :=
            Function.iterate_succ_apply' F (k + 1) Finset.univ
        _ ⊆ F (F^[k] Finset.univ) := hmono (iterate_univ_succ_subset hmono k)
        _ = F^[k + 1] Finset.univ := (Function.iterate_succ_apply' F k Finset.univ).symm

/-- **Finite Ascending Kleene Stabilization:** Any monotone map `F : Finset S → Finset S`
reaches its least fixed point within `Fintype.card S` iterations from `∅`. -/
theorem finset_lfp_stabilizes [Fintype S] {F : Finset S → Finset S} (hmono : Monotone F) :
    F (F^[Fintype.card S] ∅) = F^[Fintype.card S] ∅ ∧
      ∀ Z : Finset S, F Z ⊆ Z → F^[Fintype.card S] ∅ ⊆ Z := by
  have hstab : F (F^[Fintype.card S] ∅) = F^[Fintype.card S] ∅ := by
    by_contra hne
    have hlt : ∀ k ≤ Fintype.card S, (F^[k] ∅).card < (F^[k + 1] ∅).card := by
      intro k hk
      have hsub := iterate_empty_subset_succ hmono k
      by_cases heq : F^[k] ∅ = F^[k + 1] ∅
      · exfalso
        have hfix : F (F^[k] ∅) = F^[k] ∅ := by
          rw [← Function.iterate_succ_apply' F k ∅]
          exact heq.symm
        have hcard : F^[Fintype.card S] ∅ = F^[k] ∅ := by
          have hadd : Fintype.card S = (Fintype.card S - k) + k := by omega
          rw [hadd, Function.iterate_add_apply, iterate_fixed hfix]
        exact hne (by rw [hcard, hfix])
      · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
    have hgrow : ∀ k ≤ Fintype.card S + 1, k ≤ (F^[k] ∅).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hlt k (by omega)
          omega
    have hbig := hgrow (Fintype.card S + 1) (le_refl _)
    have hle := Finset.card_le_univ (F^[Fintype.card S + 1] ∅)
    omega
  have hleast : ∀ k Z, F Z ⊆ Z → F^[k] ∅ ⊆ Z := by
    intro k
    induction k with
    | zero => intro Z _; exact Finset.empty_subset Z
    | succ k ih =>
        intro Z hZ
        rw [Function.iterate_succ_apply']
        exact (hmono (ih Z hZ)).trans hZ
  exact ⟨hstab, hleast (Fintype.card S)⟩

/-- **Finite Descending Kleene Stabilization:** Any monotone map `F : Finset S → Finset S`
reaches its greatest fixed point within `Fintype.card S` iterations from `Finset.univ`. -/
theorem finset_gfp_stabilizes [Fintype S] {F : Finset S → Finset S} (hmono : Monotone F) :
    F (F^[Fintype.card S] Finset.univ) = F^[Fintype.card S] Finset.univ ∧
      ∀ Z : Finset S, Z ⊆ F Z → Z ⊆ F^[Fintype.card S] Finset.univ := by
  have hstab : F (F^[Fintype.card S] Finset.univ) = F^[Fintype.card S] Finset.univ := by
    by_contra hne
    have hlt : ∀ k ≤ Fintype.card S,
        (F^[k + 1] Finset.univ).card < (F^[k] Finset.univ).card := by
      intro k hk
      have hsub := iterate_univ_succ_subset hmono k
      by_cases heq : F^[k + 1] Finset.univ = F^[k] Finset.univ
      · exfalso
        have hfix : F (F^[k] Finset.univ) = F^[k] Finset.univ := by
          rw [← Function.iterate_succ_apply' F k Finset.univ]
          exact heq
        have hcard : F^[Fintype.card S] Finset.univ = F^[k] Finset.univ := by
          have hadd : Fintype.card S = (Fintype.card S - k) + k := by omega
          rw [hadd, Function.iterate_add_apply, iterate_fixed hfix]
        exact hne (by rw [hcard, hfix])
      · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
    have hshrink : ∀ k ≤ Fintype.card S + 1,
        (F^[k] Finset.univ).card + k ≤ Fintype.card S := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hlt k (by omega)
          omega
    have hbad := hshrink (Fintype.card S + 1) (le_refl _)
    omega
  have hgreatest : ∀ k Z, Z ⊆ F Z → Z ⊆ F^[k] Finset.univ := by
    intro k
    induction k with
    | zero => intro Z _; exact Finset.subset_univ Z
    | succ k ih =>
        intro Z hZ
        rw [Function.iterate_succ_apply']
        exact hZ.trans (hmono (ih Z hZ))
  exact ⟨hstab, hgreatest (Fintype.card S)⟩

/-- Computable one-step `EU` operator `Z ↦ B ∪ (A ∩ preE M Z)` on `Finset S`. -/
def euStep [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A B Z : Finset S) : Finset S :=
  B ∪ (A ∩ preE M Z)

/-- Computable one-step `EG` operator `Z ↦ A ∩ preE M Z` on `Finset S`. -/
def egStep [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A Z : Finset S) : Finset S :=
  A ∩ preE M Z

/-- `k`-step Kleene least-fixed-point approximant for `E[A U B]`. -/
def euIterSet [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A B : Finset S) (k : Nat) :
    Finset S :=
  (euStep M A B)^[k] ∅

/-- `k`-step Kleene greatest-fixed-point approximant for `EG A`. -/
def egIterSet [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A : Finset S) (k : Nat) :
    Finset S :=
  (egStep M A)^[k] Finset.univ

/-- `euStep M A B` is monotone on `Finset S`. -/
theorem euStep_mono [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A B : Finset S) :
    Monotone (euStep M A B) := by
  intro X Y hXY
  exact Finset.union_subset_union_right
    (Finset.inter_subset_inter_left (preE_mono M hXY))

/-- `egStep M A` is monotone on `Finset S`. -/
theorem egStep_mono [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A : Finset S) :
    Monotone (egStep M A) := by
  intro X Y hXY
  exact Finset.inter_subset_inter_left (preE_mono M hXY)

/-- Coercing `euStep M A B Z` to `Set S` matches `euStepHom M ↑A ↑B ↑Z`. -/
theorem coe_euStep [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A B Z : Finset S) :
    (euStep M A B Z : Set S) = euStepHom M (A : Set S) (B : Set S) (Z : Set S) := by
  ext s
  simp [euStep, euStepHom, preESet]

/-- Coercing `egStep M A Z` to `Set S` matches `egStepHom M ↑A ↑Z`. -/
theorem coe_egStep [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A Z : Finset S) :
    (egStep M A Z : Set S) = egStepHom M (A : Set S) (Z : Set S) := by
  ext s
  simp [egStep, egStepHom, preESet]

/-- The `|S|`-step Kleene approximant `euIterSet M A B |S|` coincides with the Tarski–Knaster
least fixed point `(euStepHom M ↑A ↑B).lfp`. -/
theorem coe_euIterSet_eq_lfp [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A B : Finset S) :
    (euIterSet M A B (Fintype.card S) : Set S) =
      (euStepHom M (A : Set S) (B : Set S)).lfp := by
  classical
  set F := euStepHom M (A : Set S) (B : Set S)
  obtain ⟨hfix, hleast⟩ := finset_lfp_stabilizes (euStep_mono M A B)
  apply le_antisymm
  · let lfpFin : Finset S := Finset.univ.filter (fun s => s ∈ F.lfp)
    have hcoe : (lfpFin : Set S) = F.lfp := by ext s; simp [lfpFin]
    have hpre : euStep M A B lfpFin ⊆ lfpFin := by
      intro s hs
      have hs' : s ∈ F (lfpFin : Set S) := by
        rw [← coe_euStep]
        exact hs
      rw [hcoe, F.map_lfp] at hs'
      simpa [lfpFin] using hs'
    have hsub := hleast lfpFin hpre
    intro s hs
    have hmem : s ∈ lfpFin := hsub hs
    simpa [lfpFin] using hmem
  · apply F.lfp_le
    rw [← coe_euStep]
    exact le_of_eq (congrArg (fun X : Finset S => (X : Set S)) hfix)

/-- The `|S|`-step Kleene approximant `egIterSet M A |S|` coincides with the Tarski–Knaster
greatest fixed point `(egStepHom M ↑A).gfp`. -/
theorem coe_egIterSet_eq_gfp [Fintype S] [DecidableEq S] (M : KripkeStruct S AP) (A : Finset S) :
    (egIterSet M A (Fintype.card S) : Set S) = (egStepHom M (A : Set S)).gfp := by
  classical
  set F := egStepHom M (A : Set S)
  obtain ⟨hfix, hgreatest⟩ := finset_gfp_stabilizes (egStep_mono M A)
  apply le_antisymm
  · apply F.le_gfp
    rw [← coe_egStep]
    exact le_of_eq (congrArg (fun X : Finset S => (X : Set S)) hfix).symm
  · let gfpFin : Finset S := Finset.univ.filter (fun s => s ∈ F.gfp)
    have hcoe : (gfpFin : Set S) = F.gfp := by ext s; simp [gfpFin]
    have hpost : gfpFin ⊆ egStep M A gfpFin := by
      intro s hs
      have hs' : s ∈ F.gfp := by simpa [gfpFin] using hs
      rw [← F.map_gfp, ← hcoe, ← coe_egStep] at hs'
      exact hs'
    have hsub := hgreatest gfpFin hpost
    intro s hs
    have hmem : s ∈ gfpFin := by simpa [gfpFin] using hs
    exact hsub hmem

end FinsetFixedPoints

/-! ## Section 3: Non-Trivial Cycle and Strongly Connected Component Characterization of `EG` -/

section CycleAndSCC

variable {S AP : Type}

/-- `HasCycleIn M P s` holds when `s` can reach a state `c` on a non-empty directed cycle,
with every visited state satisfying `P`. -/
def HasCycleIn (M : KripkeStruct S AP) (P : S → Prop) (s : S) : Prop :=
  ∃ c : S, ReachWithin M P s c ∧ ReachWithinPos M P c c

/-- A finite set `C` of states is a non-trivial strongly connected subgraph inside `P` when
`C` is nonempty, contained in `P`, every pair in `C` is mutually reachable inside `P`, and
`C` contains at least one internal transition `u → v`. -/
structure NonTrivialSCC (M : KripkeStruct S AP) (P : S → Prop) (C : Finset S) : Prop where
  -- `C` is nonempty.
  nonempty : C.Nonempty
  -- Every state of `C` satisfies `P`.
  inPred : ∀ u ∈ C, P u
  -- Every ordered pair of states in `C` is mutually reachable inside `P`.
  stronglyConnected : ∀ u ∈ C, ∀ v ∈ C, ReachWithin M P u v
  -- `C` contains at least one directed transition (non-triviality).
  hasEdge : ∃ u ∈ C, ∃ v ∈ C, M.rel u v = true

/-- Every state in a `NonTrivialSCC M P C` lies on a positive-length cycle inside `P`. -/
theorem NonTrivialSCC.hasSelfCycle {M : KripkeStruct S AP} {P : S → Prop} {C : Finset S}
    (hC : NonTrivialSCC M P C) {c : S} (hc : c ∈ C) : ReachWithinPos M P c c := by
  obtain ⟨u, hu, v, hv, hrel⟩ := hC.hasEdge
  have h1 : ReachWithin M P c u := hC.stronglyConnected c hc u hu
  have h2 : ReachWithinPos M P u v :=
    ⟨FinWalk.single (hC.inPred u hu) (hC.inPred v hv) hrel, Nat.zero_lt_one⟩
  have h3 : ReachWithin M P v c := hC.stronglyConnected v hv c hc
  exact (h1.trans_pos h2).trans_reach h3

/-- From a finite cycle `cyc : FinWalk M P c c` with `0 < cyc.len`, the set of states visited
along `cyc` forms a `NonTrivialSCC M P` containing `c`. -/
theorem nonTrivialSCC_of_cycle [DecidableEq S] {M : KripkeStruct S AP} {P : S → Prop} {c : S}
    (cyc : FinWalk M P c c) (hpos : 0 < cyc.len) :
    ∃ C : Finset S, NonTrivialSCC M P C ∧ c ∈ C := by
  let C : Finset S := (Finset.range cyc.len).image cyc.atStep
  have hcMem : c ∈ C := by
    rw [← cyc.start]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hpos, rfl⟩
  -- Helper: walk along `cyc` from index `a` to index `b` with `a ≤ b ≤ cyc.len`.
  have hseg : ∀ a b, a ≤ b → b ≤ cyc.len → ReachWithin M P (cyc.atStep a) (cyc.atStep b) := by
    intro a b hab hble
    refine ⟨{
      len := b - a
      atStep := fun i => cyc.atStep (a + i)
      start := by simp
      finish := by rw [show a + (b - a) = b by omega]
      inPred := fun i hi => cyc.inPred (a + i) (by omega)
      step := fun i hi => by
        rw [show a + (i + 1) = (a + i) + 1 by omega]
        exact cyc.step (a + i) (by omega)
    }⟩
  refine ⟨C, {
    nonempty := ⟨c, hcMem⟩
    inPred := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      exact cyc.inPred i (le_of_lt (Finset.mem_range.mp hi))
    stronglyConnected := by
      intro u hu v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hilt : i < cyc.len := Finset.mem_range.mp hi
      have hjlt : j < cyc.len := Finset.mem_range.mp hj
      by_cases hij : i ≤ j
      · exact hseg i j hij (le_of_lt hjlt)
      · have h1 : ReachWithin M P (cyc.atStep i) (cyc.atStep cyc.len) :=
          hseg i cyc.len (le_of_lt hilt) (le_refl _)
        have h2 : ReachWithin M P (cyc.atStep 0) (cyc.atStep j) :=
          hseg 0 j (Nat.zero_le _) (le_of_lt hjlt)
        rw [cyc.finish] at h1
        rw [cyc.start] at h2
        exact h1.trans h2
    hasEdge := by
      by_cases hlen1 : cyc.len = 1
      · refine ⟨c, hcMem, c, hcMem, ?_⟩
        have hs0 := cyc.step 0 hpos
        simp only [Nat.zero_add, cyc.start, ← hlen1, cyc.finish] at hs0
        exact hs0
      · have h1lt : 1 < cyc.len := by omega
        have h1mem : cyc.atStep 1 ∈ C :=
          Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr h1lt, rfl⟩
        refine ⟨c, hcMem, cyc.atStep 1, h1mem, ?_⟩
        have hs0 := cyc.step 0 hpos
        rwa [cyc.start] at hs0
  }, hcMem⟩

/-- **Cycle Characterization of `EG` on Finite Kripke Structures:**
`s` has an infinite `P`-path iff `s` can reach a non-empty directed cycle staying inside `P`. -/
theorem exists_pathG_iff_hasCycleIn [Fintype S] (M : KripkeStruct S AP) (P : S → Prop) (s : S) :
    (∃ π : KPath M s, PathG P π) ↔ HasCycleIn M P s := by
  constructor
  · rintro ⟨π, hall⟩
    have hcard : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by
      simp
    obtain ⟨a, b, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card S + 1) => π.atStep i.1) hcard
    -- WLOG order `a.1 < b.1`.
    have hordered : ∃ i j : Nat, i < j ∧ π.atStep i = π.atStep j := by
      by_cases hlt : a.1 < b.1
      · exact ⟨a.1, b.1, hlt, heq⟩
      · exact ⟨b.1, a.1, by omega, heq.symm⟩
    obtain ⟨i, j, hij, hπeq⟩ := hordered
    let pref : FinWalk M P s (π.atStep i) := {
      len := i
      atStep := π.atStep
      start := π.start
      finish := rfl
      inPred := fun k _ => hall k
      step := fun k _ => π.step k
    }
    let cyc : FinWalk M P (π.atStep i) (π.atStep i) := {
      len := j - i
      atStep := fun k => π.atStep (i + k)
      start := by simp
      finish := by rw [show i + (j - i) = j by omega, hπeq]
      inPred := fun k _ => hall (i + k)
      step := fun k _ => by
        rw [show i + (k + 1) = (i + k) + 1 by omega]
        exact π.step (i + k)
    }
    exact ⟨π.atStep i, ⟨pref⟩, ⟨cyc, by show 0 < j - i; omega⟩⟩
  · rintro ⟨c, ⟨pref⟩, ⟨cyc, hpos⟩⟩
    exact ⟨KPath.ofLasso pref cyc hpos, KPath.ofLasso_inPred pref cyc hpos⟩

/-- **Cycle Characterization of `EG φ`:** `ctlSat M s (.EG φ)` holds iff `s` can reach a
non-empty cycle within `satSet M φ`. -/
theorem ctlSat_EG_iff_hasCycleIn [Fintype S] (M : KripkeStruct S AP) (φ : CTLFormula AP) (s : S) :
    ctlSat M s (.EG φ) ↔ HasCycleIn M (fun u => ctlSat M u φ) s :=
  exists_pathG_iff_hasCycleIn M (fun u => ctlSat M u φ) s

/-- **Non-Trivial SCC Characterization of `EG φ`:** `ctlSat M s (.EG φ)` holds iff `s` can reach
some non-trivial strongly connected subgraph contained inside `satSet M φ`. -/
theorem ctlSat_EG_iff_nonTrivialSCC [Fintype S] [DecidableEq S]
    (M : KripkeStruct S AP) (φ : CTLFormula AP) (s : S) :
    ctlSat M s (.EG φ) ↔
      ∃ C : Finset S, NonTrivialSCC M (fun u => ctlSat M u φ) C ∧
        ∃ c ∈ C, ReachWithin M (fun u => ctlSat M u φ) s c := by
  rw [ctlSat_EG_iff_hasCycleIn]
  constructor
  · rintro ⟨c, hreach, ⟨cyc, hpos⟩⟩
    obtain ⟨C, hC, hc⟩ := nonTrivialSCC_of_cycle cyc hpos
    exact ⟨C, hC, c, hc, hreach⟩
  · rintro ⟨C, hC, c, hc, hreach⟩
    exact ⟨c, hreach, hC.hasSelfCycle hc⟩

end CycleAndSCC

/-! ## Section 4: Executable Bottom-Up CES86 Labeling Algorithm and Flagship Theorem 1 -/

section LabelingAlgorithm

variable {S AP : Type} [Fintype S] [DecidableEq S]

/-- **CES86 Executable Bottom-Up CTL Labeling Algorithm (`ctlLabel M φ`):**
Recursively computes the exact finite satisfaction set `{s : S | ctlSat M s φ}` bottom-up
over the subformulas of `φ` using the `|S|`-step Kleene approximants for `EU` and `EG`. -/
def ctlLabel (M : KripkeStruct S AP) : CTLFormula AP → Finset S
  | .tt => Finset.univ
  | .atom p => Finset.univ.filter (fun s => M.label s p = true)
  | .neg φ => Finset.univ \ ctlLabel M φ
  | .and φ ψ => ctlLabel M φ ∩ ctlLabel M ψ
  | .EX φ => preE M (ctlLabel M φ)
  | .EU φ ψ => euIterSet M (ctlLabel M φ) (ctlLabel M ψ) (Fintype.card S)
  | .EG φ => egIterSet M (ctlLabel M φ) (Fintype.card S)

/-- Formula-level `k`-step `EU` iterative Kleene approximant using `ctlLabel`. -/
def euIter (M : KripkeStruct S AP) (φ ψ : CTLFormula AP) (k : Nat) : Finset S :=
  euIterSet M (ctlLabel M φ) (ctlLabel M ψ) k

/-- Formula-level `k`-step `EG` iterative Kleene approximant using `ctlLabel`. -/
def egIter (M : KripkeStruct S AP) (φ : CTLFormula AP) (k : Nat) : Finset S :=
  egIterSet M (ctlLabel M φ) k

/-- **Flagship Theorem 1 (Soundness & Completeness of CES86 Bottom-Up Labeling):**
For every finite left-total Kripke structure `M`, state `s`, and CTL formula `φ`,
`s ∈ ctlLabel M φ ↔ ctlSat M s φ`. -/
theorem ctlLabel_sound_complete (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    ∀ s : S, s ∈ ctlLabel M φ ↔ ctlSat M s φ := by
  induction φ with
  | tt =>
      intro s
      simp [ctlLabel, ctlSat]
  | atom p =>
      intro s
      simp [ctlLabel, ctlSat]
  | neg φ ih =>
      intro s
      simp [ctlLabel, ctlSat, ih s]
  | and φ ψ ih₁ ih₂ =>
      intro s
      simp [ctlLabel, ctlSat, ih₁ s, ih₂ s]
  | EX φ ih =>
      intro s
      simp only [ctlLabel, mem_preE, ctlSat, ih]
      constructor
      · rintro ⟨t, hφ, hrel⟩; exact ⟨t, hrel, hφ⟩
      · rintro ⟨t, hrel, hφ⟩; exact ⟨t, hφ, hrel⟩
  | EU φ ψ ih₁ ih₂ =>
      intro s
      have hA : (ctlLabel M φ : Set S) = satSet M φ := by ext u; exact ih₁ u
      have hB : (ctlLabel M ψ : Set S) = satSet M ψ := by ext u; exact ih₂ u
      have heq : (ctlLabel M (.EU φ ψ) : Set S) = satSet M (.EU φ ψ) := by
        rw [ctlLabel, coe_euIterSet_eq_lfp, hA, hB, satSet_EU_eq_lfp]
      exact Set.ext_iff.mp heq s
  | EG φ ih =>
      intro s
      have hA : (ctlLabel M φ : Set S) = satSet M φ := by ext u; exact ih u
      have heq : (ctlLabel M (.EG φ) : Set S) = satSet M (.EG φ) := by
        rw [ctlLabel, coe_egIterSet_eq_gfp, hA, satSet_EG_eq_gfp]
      exact Set.ext_iff.mp heq s

/-- Coercion form of Flagship Theorem 1: `(ctlLabel M φ : Set S) = satSet M φ`. -/
theorem coe_ctlLabel_eq_satSet (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    (ctlLabel M φ : Set S) = satSet M φ := by
  ext s
  exact ctlLabel_sound_complete M φ s

/-- Formula-level `|S|`-step Kleene approximant equality for `EU`. -/
theorem coe_euIter_eq_lfp (M : KripkeStruct S AP) (φ ψ : CTLFormula AP) :
    (euIter M φ ψ (Fintype.card S) : Set S) =
      (euStepHom M (satSet M φ) (satSet M ψ)).lfp := by
  rw [euIter, coe_euIterSet_eq_lfp, coe_ctlLabel_eq_satSet, coe_ctlLabel_eq_satSet]

/-- Formula-level `|S|`-step Kleene approximant equality for `EG`. -/
theorem coe_egIter_eq_gfp (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    (egIter M φ (Fintype.card S) : Set S) = (egStepHom M (satSet M φ)).gfp := by
  rw [egIter, coe_egIterSet_eq_gfp, coe_ctlLabel_eq_satSet]

/-- Verified executable Boolean decider for CTL model checking on finite Kripke structures. -/
def decideCTLSat (M : KripkeStruct S AP) (s : S) (φ : CTLFormula AP) : Bool :=
  decide (s ∈ ctlLabel M φ)

/-- **Decidability Theorem for CTL Model Checking:** `decideCTLSat M s φ = true ↔ ctlSat M s φ`. -/
theorem decideCTLSat_iff (M : KripkeStruct S AP) (s : S) (φ : CTLFormula AP) :
    decideCTLSat M s φ = true ↔ ctlSat M s φ := by
  simp [decideCTLSat, ctlLabel_sound_complete]

/-- Constructive `Decidable` instance for `ctlSat M s φ` on any finite Kripke structure. -/
instance decidableCtlSat (M : KripkeStruct S AP) (s : S) (φ : CTLFormula AP) :
    Decidable (ctlSat M s φ) :=
  decidable_of_iff (decideCTLSat M s φ = true) (decideCTLSat_iff M s φ)

/-- Verified executable Boolean decider for `FullCTL` via adequate-basis translation. -/
def decideFullCTLSat (M : KripkeStruct S AP) (s : S) (φ : FullCTL AP) : Bool :=
  decideCTLSat M s φ.toAdequate

/-- **Decidability Theorem for Full CTL:** `decideFullCTLSat M s φ = true ↔ fullCtlSat M s φ`. -/
theorem decideFullCTLSat_iff (M : KripkeStruct S AP) (s : S) (φ : FullCTL AP) :
    decideFullCTLSat M s φ = true ↔ fullCtlSat M s φ := by
  rw [decideFullCTLSat, decideCTLSat_iff, fullCtlSat_iff_toAdequate]

end LabelingAlgorithm

/-! ## Section 5: Elementary Iterative vs. Bilinear Work-Cost Accounting -/

section WorkCostAccounting

variable {S AP : Type} [Fintype S]

/-- Graph size `|M| = |S| + |R|` of a finite Kripke structure `M`. -/
def graphSize (M : KripkeStruct S AP) : Nat :=
  Fintype.card S + M.edgeCount

/-- Work-cost model for elementary bottom-up iterative Kleene labeling (`|S|` sweeps of
`|S| + |R|` per `EU`/`EG` subformula, `|S| + |R|` per `EX`, `|S|` per Boolean node). -/
def iterWorkCost (M : KripkeStruct S AP) : CTLFormula AP → Nat
  | .tt => Fintype.card S
  | .atom _ => Fintype.card S
  | .neg φ => iterWorkCost M φ + Fintype.card S
  | .and φ ψ => iterWorkCost M φ + iterWorkCost M ψ + Fintype.card S
  | .EX φ => iterWorkCost M φ + graphSize M
  | .EU φ ψ => iterWorkCost M φ + iterWorkCost M ψ + Fintype.card S * graphSize M
  | .EG φ => iterWorkCost M φ + Fintype.card S * graphSize M

/-- **Elementary Iterative Fixed-Point Complexity Bound:**
`iterWorkCost M φ ≤ |φ| · max(1, |S|) · (|S| + |R|) = O(|φ| · |S| · (|S| + |R|))`. -/
theorem iterWorkCost_le (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    iterWorkCost M φ ≤ φ.size * max 1 (Fintype.card S) * graphSize M := by
  have hS_le_G : Fintype.card S ≤ graphSize M := Nat.le_add_right _ _
  have h1_le_m : 1 ≤ max 1 (Fintype.card S) := le_max_left _ _
  have hS_le_m : Fintype.card S ≤ max 1 (Fintype.card S) := le_max_right _ _
  have hG_le : graphSize M ≤ max 1 (Fintype.card S) * graphSize M := by
    calc graphSize M = 1 * graphSize M := (Nat.one_mul _).symm
      _ ≤ max 1 (Fintype.card S) * graphSize M := Nat.mul_le_mul_right _ h1_le_m
  have hS_le_mG : Fintype.card S ≤ max 1 (Fintype.card S) * graphSize M := hS_le_G.trans hG_le
  have hSG_le : Fintype.card S * graphSize M ≤ max 1 (Fintype.card S) * graphSize M :=
    Nat.mul_le_mul_right _ hS_le_m
  induction φ with
  | tt =>
      simp only [iterWorkCost, CTLFormula.size, Nat.one_mul]
      exact hS_le_mG
  | atom _ =>
      simp only [iterWorkCost, CTLFormula.size, Nat.one_mul]
      exact hS_le_mG
  | neg φ ih =>
      simp only [iterWorkCost, CTLFormula.size, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih hS_le_mG
  | and φ ψ ih₁ ih₂ =>
      simp only [iterWorkCost, CTLFormula.size, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.add_le_add ih₁ ih₂) hS_le_mG
  | EX φ ih =>
      simp only [iterWorkCost, CTLFormula.size, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih hG_le
  | EU φ ψ ih₁ ih₂ =>
      simp only [iterWorkCost, CTLFormula.size, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.add_le_add ih₁ ih₂) hSG_le
  | EG φ ih =>
      simp only [iterWorkCost, CTLFormula.size, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih hSG_le

/-- Work-cost model for the CES86 linear-time backward-BFS (`EU`) and Tarjan-SCC (`EG`)
labeling algorithm: `O(|S| + |R|)` per temporal operator and `|S|` per Boolean node. -/
def bilinearWorkCost (M : KripkeStruct S AP) : CTLFormula AP → Nat
  | .tt => Fintype.card S
  | .atom _ => Fintype.card S
  | .neg φ => bilinearWorkCost M φ + Fintype.card S
  | .and φ ψ => bilinearWorkCost M φ + bilinearWorkCost M ψ + Fintype.card S
  | .EX φ => bilinearWorkCost M φ + graphSize M
  | .EU φ ψ => bilinearWorkCost M φ + bilinearWorkCost M ψ + 2 * graphSize M
  | .EG φ => bilinearWorkCost M φ + 3 * graphSize M

/-- **CES86 Bilinear Step-Count Bound (`O(|φ| · (|S| + |R|))`):**
The backward-graph / SCC labeling cost satisfies `bilinearWorkCost M φ ≤ 3 · |φ| · (|S| + |R|)`. -/
theorem bilinearWorkCost_le (M : KripkeStruct S AP) (φ : CTLFormula AP) :
    bilinearWorkCost M φ ≤ 3 * φ.size * graphSize M := by
  have hS_le_G : Fintype.card S ≤ graphSize M := Nat.le_add_right _ _
  have hG1 : graphSize M ≤ 3 * graphSize M := by omega
  have hG2 : 2 * graphSize M ≤ 3 * graphSize M := by omega
  have hS3 : Fintype.card S ≤ 3 * graphSize M := hS_le_G.trans hG1
  induction φ with
  | tt =>
      simp only [bilinearWorkCost, CTLFormula.size, Nat.mul_one]
      exact hS3
  | atom _ =>
      simp only [bilinearWorkCost, CTLFormula.size, Nat.mul_one]
      exact hS3
  | neg φ ih =>
      simp only [bilinearWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add ih hS3
  | and φ ψ ih₁ ih₂ =>
      simp only [bilinearWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add ih₁ ih₂) hS3
  | EX φ ih =>
      simp only [bilinearWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add ih hG1
  | EU φ ψ ih₁ ih₂ =>
      simp only [bilinearWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add ih₁ ih₂) hG2
  | EG φ ih =>
      simp only [bilinearWorkCost, CTLFormula.size, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      exact Nat.add_le_add ih (le_refl _)

end WorkCostAccounting

end PNP.CES86FixedPointLabelingCore
