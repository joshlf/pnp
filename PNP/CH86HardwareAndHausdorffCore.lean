/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import PNP.BinarySATCodecBridge
import PNP.CH86BooleanHierarchyCore
import PNP.PolyTimeTransducerBridge

/-!
# Cai–Hemachandra (1986) Hardware / `k`-Query Equivalence and `k`-Tuple `CNF-SAT` Completeness

This module proves Flagship Theorem 1 of Jin-yi Cai and Lane Hemachandra, *"The boolean hierarchy:
Hardware over NP"*, *Structure in Complexity Theory*, LNCS 223, pp. 105–124 (1986),
`doi:10.1007/3-540-16486-3_93`, together with concrete `BH_k(NP)` completeness on physical
step-bounded `BinaryMachine` `NP` (`ConcreteNP`) and binary-indexed `CNF-SAT` (`satWordBin`).

## Main Contents

1. **Elementary Symmetric Threshold Chains & Parity-Query Equivalence (`bh_eq_parityQuery`):**
   For any `k`-tuple `A : Fin k → Set α` in a closed set ring `IsClosedClass 𝒞`, the elementary
   symmetric threshold sets `symThreshold A j := { x | j + 1 ≤ |{ i < k | x ∈ A i }| }` stay
   in `𝒞` by finite union/intersection closure and form a descending Hausdorff chain
   `S₀ ⊇ S₁ ⊇ ... ⊇ S_{k-1}` whose parity language equals `ParitySet A`. Consequently,
   `BH_k(𝒞) = ParityQuery k 𝒞` for every `k : ℕ`.
2. **Non-Adaptive `k`-Query Truth-Table Hardware (`bh_eq_parity_and_tt_hardware`):**
   Defines `TTQueryClass k 𝒞` (arbitrary fixed `k`-input Boolean gate `g : (Fin k → Bool) → Bool`
   evaluated on `k` queries from `𝒞`), `ReducedTTQueryClass k ℱ 𝒞` (queries mediated by a
   reduction class `ℱ` preserving `𝒞`), and `ZeroPreservingTTQueryClass k 𝒞` (`g 0 = false`).
   Proves the exact characterizations:
   - `TTQueryClass k 𝒞 = BH_k(𝒞) ∪ co-BH_k(𝒞)` (`tt_hardware_eq_bh_union_coBH`),
   - `TTQueryClass k 𝒞 ⊆ BH_{k+1}(𝒞)` (`tt_hardware_subset_bh_succ`),
   - `ZeroPreservingTTQueryClass k 𝒞 = BH_k(𝒞)` (`zeroPreserving_tt_hardware_eq_bh`), including
     every positive monotone threshold gate and odd-parity `k`-query hardware.
3. **Concrete Step-Bounded `NP` (`ConcreteNP`) and `k`-Tuple `CNF-SAT` Completeness
   (`bh_complete_sat_tuple`):**
   Instantiates `IsClosedClass` on physical clocked `BinaryMachine` `NP` (`ConcreteNP`, backed by
   `UniversalMachineNKt.InBM_NP` with explicit polynomial witness-length and step bounds), proves
   closure under `∅`, `Set.univ`, `∪`, `∩`, and `CorePolyTimeFn` (`↔ BMPolyTimeFn`) many-one
   reductions (`concreteNP_isClosedClass`, `concreteNP_closed_polyManyOneRed`), defines the
   canonical `k`-tuple `CNF-SAT` Hausdorff-chain language `BL k` over `BinarySATCodecBridge.BinCNF`,
   and proves that `BL k` (and `parityCNFSAT k`) is complete for `BH_k(ConcreteNP)` under
   polynomial-time many-one reductions (`CorePolyTimeFn` / `BMPolyTimeFn`), producing descending
   `CNF-SAT` chains on every instance.
-/

set_option autoImplicit false

namespace PNP.CH86

/-! ## Section 1: Symmetric Thresholds and Exact Parity-Query Equivalence -/

/-- Parity (odd-count) language of an arbitrary `k`-tuple `A : Fin k → Set α`:
`x ∈ ParitySet A` iff `|{ i : Fin k | x ∈ A i }|` is odd. -/
def ParitySet {α : Type*} {k : ℕ} (A : Fin k → Set α) : Set α :=
  { x | Odd (chainCount A x) }

/-- The class `ParityQuery k 𝒞` of odd-parity combinations of `k` predicates from `𝒞`
(without requiring the `k` predicates to be nested). -/
def ParityQuery {α : Type*} (k : ℕ) (𝒞 : Set (Set α)) : Set (Set α) :=
  { L | ∃ A : Fin k → Set α, (∀ i, A i ∈ 𝒞) ∧ L = ParitySet A }

/-- The `j`-th elementary symmetric threshold set of `A : Fin k → Set α`:
`symThreshold A j = ⋃_{|I| = j + 1} ⋂_{i ∈ I} A i`, containing `x` iff at least `j + 1` of the
sets `A i` contain `x`. -/
def symThreshold {α : Type*} {k : ℕ} (A : Fin k → Set α) (j : Fin k) : Set α :=
  ⋃ I ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = j.1 + 1), ⋂ i ∈ I, A i

/-- Each elementary symmetric threshold set `symThreshold A j` remains in `𝒞` whenever every
`A i ∈ 𝒞` and `IsClosedClass 𝒞`. -/
theorem symThreshold_mem_class {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} {A : Fin k → Set α} (hA : ∀ i, A i ∈ 𝒞) (j : Fin k) :
    symThreshold A j ∈ 𝒞 := by
  refine h𝒞.finset_biUnion_mem _ _ fun I _ => ?_
  exact h𝒞.finset_biInter_mem I A fun i _ => hA i

/-- Exact threshold characterization: `x ∈ symThreshold A j` iff `j + 1 ≤ chainCount A x`. -/
theorem mem_symThreshold_iff {α : Type*} {k : ℕ} (A : Fin k → Set α) (j : Fin k) (x : α) :
    x ∈ symThreshold A j ↔ j.1 + 1 ≤ chainCount A x := by
  classical
  simp only [symThreshold, Set.mem_iUnion, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
    true_and]
  unfold chainCount
  set Sx : Finset (Fin k) := Finset.univ.filter fun i : Fin k => x ∈ A i
  constructor
  · rintro ⟨I, hIcard, hxI⟩
    have hsub : I ⊆ Sx := fun i hi => by
      simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hxI i hi
    have hle := Finset.card_le_card hsub
    omega
  · intro hle
    rcases Finset.exists_subset_card_eq hle with ⟨I, hIsub, hIcard⟩
    refine ⟨I, hIcard, fun i hi => ?_⟩
    have hiSx := hIsub hi
    simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hiSx
    exact hiSx

/-- The elementary symmetric threshold sets form a descending Hausdorff chain
`symThreshold A 0 ⊇ symThreshold A 1 ⊇ ... ⊇ symThreshold A (k - 1)`. -/
theorem symThreshold_descending {α : Type*} {k : ℕ} (A : Fin k → Set α) :
    IsDescendingChain (symThreshold A) := by
  intro i j hij x hx
  rw [mem_symThreshold_iff] at hx ⊢
  omega

/-- Symmetrizing `A` via `symThreshold` preserves `chainCount` pointwise on every input `x`. -/
theorem chainCount_symThreshold_eq {α : Type*} {k : ℕ} (A : Fin k → Set α) (x : α) :
    chainCount (symThreshold A) x = chainCount A x := by
  classical
  unfold chainCount
  have hfilt : (Finset.univ.filter fun j : Fin k => x ∈ symThreshold A j) =
      Finset.univ.filter fun j : Fin k => j.1 < chainCount A x := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_symThreshold_iff]
    omega
  rw [hfilt]
  have hle : chainCount A x ≤ k := chainCount_le A x
  have hinj : (Finset.univ.filter fun j : Fin k => j.1 < chainCount A x).card =
      (Finset.range (chainCount A x)).card := by
    refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨⟨r, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr
  simpa [chainCount] using hinj

/-- The Hausdorff parity language of `symThreshold A` equals `ParitySet A` identically. -/
theorem hausdorffChain_symThreshold_eq_paritySet {α : Type*} {k : ℕ} (A : Fin k → Set α) :
    HausdorffChain (symThreshold A) = ParitySet A := by
  ext x
  simp only [HausdorffChain, ParitySet, Set.mem_ofPred_eq, chainCount_symThreshold_eq]

/-- **Exact Parity-Query Equivalence (`bh_eq_parityQuery`):**
For every closed class `IsClosedClass 𝒞` and every `k : ℕ`, `BH_k(𝒞) = ParityQuery k 𝒞`. -/
theorem bh_eq_parityQuery {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞) (k : ℕ) :
    BHClass 𝒞 k = ParityQuery k 𝒞 := by
  ext L
  constructor
  · intro hL
    rw [bh_iff_hausdorff_chain h𝒞] at hL
    rcases hL with ⟨A, hA, _, rfl⟩
    exact ⟨A, hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    rw [← hausdorffChain_symThreshold_eq_paritySet A]
    exact hausdorffChain_mem_bh (symThreshold A) (symThreshold_mem_class h𝒞 hA)
      (symThreshold_descending A)

/-! ## Section 2: Non-Adaptive `k`-Query Truth-Table Hardware over `𝒞` -/

/-- Evaluates a fixed `k`-input Boolean hardware gate `g : (Fin k → Bool) → Bool` on `k`
predicates `A : Fin k → Set α`. -/
def evalGate {α : Type*} {k : ℕ} (g : (Fin k → Bool) → Bool) (A : Fin k → Set α) : Set α :=
  { x | g (fun i => letI := Classical.dec (x ∈ A i); decide (x ∈ A i)) = true }

/-- Non-adaptive `k`-query truth-table hardware class `TTQueryClass k 𝒞`: languages obtained by
applying a fixed `k`-input Boolean gate `g` to `k` predicates from `𝒞`. -/
def TTQueryClass {α : Type*} (k : ℕ) (𝒞 : Set (Set α)) : Set (Set α) :=
  { L | ∃ (g : (Fin k → Bool) → Bool) (A : Fin k → Set α), (∀ i, A i ∈ 𝒞) ∧ L = evalGate g A }

/-- Non-adaptive `k`-query truth-table hardware mediated by a query-map family `ℱ : Set (α → α)`:
languages `{ x | g (q_0 x ∈ A_0, ..., q_{k-1} x ∈ A_{k-1}) = true }` with `q_i ∈ ℱ`, `A_i ∈ 𝒞`. -/
def ReducedTTQueryClass {α : Type*} (k : ℕ) (ℱ : Set (α → α)) (𝒞 : Set (Set α)) :
    Set (Set α) :=
  { L | ∃ (g : (Fin k → Bool) → Bool) (q : Fin k → α → α) (A : Fin k → Set α),
      (∀ i, q i ∈ ℱ) ∧ (∀ i, A i ∈ 𝒞) ∧ L = evalGate g (fun i => q i ⁻¹' A i) }

/-- Zero-preserving `k`-query truth-table hardware class: gates `g` with `g (fun _ => false) = false`. -/
def ZeroPreservingTTQueryClass {α : Type*} (k : ℕ) (𝒞 : Set (Set α)) : Set (Set α) :=
  { L | ∃ (g : (Fin k → Bool) → Bool) (A : Fin k → Set α),
      g (fun _ => false) = false ∧ (∀ i, A i ∈ 𝒞) ∧ L = evalGate g A }

/-- The `k`-input odd-parity Boolean gate. -/
def parityGate (k : ℕ) : (Fin k → Bool) → Bool := fun v =>
  decide (Odd (Finset.univ.filter fun i : Fin k => v i = true).card)

/-- The `k`-input monotone `t`-threshold Boolean gate (`true` iff at least `t` inputs are `true`). -/
def thresholdGate (k t : ℕ) : (Fin k → Bool) → Bool := fun v =>
  decide (t ≤ (Finset.univ.filter fun i : Fin k => v i = true).card)

/-- A `k`-input Boolean gate is monotone if flipping inputs from `false` to `true` preserves `true`. -/
def IsMonotoneGate {k : ℕ} (g : (Fin k → Bool) → Bool) : Prop :=
  ∀ u v : Fin k → Bool, (∀ i, u i = true → v i = true) → g u = true → g v = true

/-- Evaluating `parityGate k` on `A` produces `ParitySet A`. -/
theorem evalGate_parityGate {α : Type*} {k : ℕ} (A : Fin k → Set α) :
    evalGate (parityGate k) A = ParitySet A := by
  classical
  ext x
  simp only [evalGate, parityGate, ParitySet, Set.mem_ofPred_eq, decide_eq_true_eq]
  unfold chainCount
  rfl

/-- Complementing the Boolean gate complements `evalGate`. -/
theorem evalGate_not {α : Type*} {k : ℕ} (g : (Fin k → Bool) → Bool) (A : Fin k → Set α) :
    evalGate (fun v => !g v) A = (evalGate g A)ᶜ := by
  ext x
  simp [evalGate]

/-- Every positive monotone threshold gate `thresholdGate k t` (`1 ≤ t`) is monotone and
zero-preserving. -/
theorem thresholdGate_monotone_and_zero {k t : ℕ} (ht : 1 ≤ t) :
    IsMonotoneGate (thresholdGate k t) ∧ thresholdGate k t (fun _ => false) = false := by
  constructor
  · intro u v huv hu
    simp only [thresholdGate, decide_eq_true_eq] at hu ⊢
    have hsub : (Finset.univ.filter fun i : Fin k => u i = true) ⊆
        (Finset.univ.filter fun i : Fin k => v i = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact huv i hi
    exact hu.trans (Finset.card_le_card hsub)
  · simp only [thresholdGate, decide_eq_false_iff_not]
    have hempty : (Finset.univ.filter fun _ : Fin k => (false : Bool) = true) = ∅ := by
      ext i
      simp
    rw [hempty]
    simp only [Finset.card_empty]
    omega

/-- **Zero-Preserving Hardware Characterization (`zeroPreserving_tt_hardware_eq_bh`):**
`ZeroPreservingTTQueryClass k 𝒞 = BH_k(𝒞)` for every closed class `𝒞` and every `k : ℕ`. -/
theorem zeroPreserving_tt_hardware_eq_bh {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    (k : ℕ) : ZeroPreservingTTQueryClass k 𝒞 = BHClass 𝒞 k := by
  ext L
  constructor
  · rintro ⟨g, A, hg0, hA, rfl⟩
    exact boolean_eval_mem_bh_of_false_zero h𝒞 g hg0 A hA
  · intro hL
    rw [bh_eq_parityQuery h𝒞] at hL
    rcases hL with ⟨A, hA, rfl⟩
    refine ⟨parityGate k, A, ?_, hA, (evalGate_parityGate A).symm⟩
    simp [parityGate]

/-- **Exact `k`-Query Hardware Characterization (`tt_hardware_eq_bh_union_coBH`):**
Every fixed `k`-input Boolean gate over `𝒞` lies in `BH_k(𝒞) ∪ co-BH_k(𝒞)`, and conversely
every language in `BH_k(𝒞) ∪ co-BH_k(𝒞)` is realized by a `k`-input parity or inverted-parity
hardware gate over `𝒞`. -/
theorem tt_hardware_eq_bh_union_coBH {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    (k : ℕ) : TTQueryClass k 𝒞 = BHClass 𝒞 k ∪ coBHClass 𝒞 k := by
  ext L
  constructor
  · rintro ⟨g, A, hA, rfl⟩
    cases hg0 : g (fun _ => false) with
    | false =>
        exact Or.inl (boolean_eval_mem_bh_of_false_zero h𝒞 g hg0 A hA)
    | true =>
        right
        rw [mem_coBH_iff, ← evalGate_not]
        exact boolean_eval_mem_bh_of_false_zero h𝒞 (fun v => !g v) (by simp [hg0]) A hA
  · rintro (hL | hL)
    · rw [bh_eq_parityQuery h𝒞] at hL
      rcases hL with ⟨A, hA, rfl⟩
      exact ⟨parityGate k, A, hA, (evalGate_parityGate A).symm⟩
    · rw [mem_coBH_iff, bh_eq_parityQuery h𝒞] at hL
      rcases hL with ⟨A, hA, hEq⟩
      refine ⟨fun v => !parityGate k v, A, hA, ?_⟩
      rw [evalGate_not, evalGate_parityGate, ← hEq, compl_compl]

/-- **Non-Adaptive `k`-Query Hardware Inclusion (`tt_hardware_subset_bh_succ`):**
Every `k`-input Boolean gate over `𝒞` lies in `BH_{k + 1}(𝒞)`. -/
theorem tt_hardware_subset_bh_succ {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    (k : ℕ) : TTQueryClass k 𝒞 ⊆ BHClass 𝒞 (k + 1) := by
  rw [tt_hardware_eq_bh_union_coBH h𝒞 k]
  exact Set.union_subset (bh_mono_succ h𝒞 k) (coBH_subset_bh_succ h𝒞 k)

/-- Mediated `k`-query hardware inclusion: whenever every reduction `f ∈ ℱ` preserves `𝒞` under
preimage (`f ⁻¹' A ∈ 𝒞`), `ReducedTTQueryClass k ℱ 𝒞 ⊆ BH_{k + 1}(𝒞)`. -/
theorem reducedTT_hardware_subset_bh_succ {α : Type*} {ℱ : Set (α → α)} {𝒞 : Set (Set α)}
    (h𝒞 : IsClosedClass 𝒞) (hℱ : ∀ ⦃f : α → α⦄, f ∈ ℱ → ∀ ⦃A : Set α⦄, A ∈ 𝒞 → f ⁻¹' A ∈ 𝒞)
    (k : ℕ) : ReducedTTQueryClass k ℱ 𝒞 ⊆ BHClass 𝒞 (k + 1) := by
  rintro L ⟨g, q, A, hq, hA, rfl⟩
  exact tt_hardware_subset_bh_succ h𝒞 k ⟨g, fun i => q i ⁻¹' A i, fun i => hℱ (hq i) (hA i), rfl⟩

/-- Every positive threshold gate (`1 ≤ t`) and the odd-parity gate on `k` predicates from `𝒞`
belong to `BH_k(𝒞)`. -/
theorem monotone_threshold_and_parity_in_bh {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} (A : Fin k → Set α) (hA : ∀ i, A i ∈ 𝒞) :
    (∀ t : ℕ, 1 ≤ t → evalGate (thresholdGate k t) A ∈ BHClass 𝒞 k) ∧
      evalGate (parityGate k) A ∈ BHClass 𝒞 k := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [← zeroPreserving_tt_hardware_eq_bh h𝒞 k]
    exact ⟨thresholdGate k t, A, (thresholdGate_monotone_and_zero ht).2, hA, rfl⟩
  · rw [evalGate_parityGate, bh_eq_parityQuery h𝒞]
    exact ⟨A, hA, rfl⟩

/-- **Flagship Theorem 1 (`bh_eq_parity_and_tt_hardware`):**
For every closed class `IsClosedClass 𝒞` and every `k : ℕ`:
1. `BH_k(𝒞) = ParityQuery k 𝒞` (exact parity-query normal form via symmetric thresholds),
2. `TTQueryClass k 𝒞 = BH_k(𝒞) ∪ co-BH_k(𝒞)` and `TTQueryClass k 𝒞 ⊆ BH_{k + 1}(𝒞)`,
3. `ZeroPreservingTTQueryClass k 𝒞 = BH_k(𝒞)` (every positive threshold and odd-parity `k`-query
   hardware gate lands in `BH_k(𝒞)`). -/
theorem bh_eq_parity_and_tt_hardware {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    (k : ℕ) :
    BHClass 𝒞 k = ParityQuery k 𝒞 ∧
    TTQueryClass k 𝒞 = BHClass 𝒞 k ∪ coBHClass 𝒞 k ∧
    TTQueryClass k 𝒞 ⊆ BHClass 𝒞 (k + 1) ∧
    ZeroPreservingTTQueryClass k 𝒞 = BHClass 𝒞 k :=
  ⟨bh_eq_parityQuery h𝒞 k,
   tt_hardware_eq_bh_union_coBH h𝒞 k,
   tt_hardware_subset_bh_succ h𝒞 k,
   zeroPreserving_tt_hardware_eq_bh h𝒞 k⟩

/-! ## Section 3: Concrete Step-Bounded `NP` (`ConcreteNP`) and `k`-Tuple `CNF-SAT` Completeness -/

open PNP.SATCertificate (Word)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length fstWord_pairWord
  sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn BMPolyTimeFn core_id core_const core_headBit
  core_tailW core_isNil core_fst core_snd core_comp core_pair core_eq core_iteBool
  corePolyTimeFn_iff_bmPolyTimeFn)
open PNP.UniversalMachineNKt (InBM_NP inBM_NP_iff_satCertificate_inNP inBM_NP_satWord)
open PNP.OptimalProofSystems (ClockedVerifierFor PolyBoundedFor
  inNP_imp_exists_polyBounded_verifier exists_polyBounded_verifier_imp_inNP)
open PNP.PolyTimeTransducerBridge (pairWord_eq_pairProof inBM_P_iff_satInP
  inBM_P_iff_corePolyTimeFn_singleton inBM_P_implies_inBM_NP corePolyTimeFn_iff_polyTimeBlockMap
  inBM_NP_of_corePolyTimeReduces inBM_NP_cookLevin_reduction)
open PNP.BinarySATCodecBridge (BinCNF evalFormula encodeFormulaBin satWordBin
  satWordBin_encodeFormulaBin_iff polyTimeReduces_satWord_satWordBin
  polyTimeReduces_satWordBin_satWord)

/-- Concrete step-bounded `NP` over binary words: languages decided by a clocked
`BinaryMachine.Program` verifier with explicit polynomial witness-length and step bounds
(`UniversalMachineNKt.InBM_NP`). -/
def ConcreteNP : Set (Set Word) :=
  { S | ∃ L : Word → Bool, InBM_NP L ∧ S = { x | L x = true } }

/-- Concrete polynomial-time many-one reducibility between binary languages, backed by
`CorePolyTimeFn` (equivalently physical clocked `BinaryMachine` transducers `BMPolyTimeFn`). -/
def PolyManyOneRed (S₁ S₂ : Set Word) : Prop :=
  ∃ f : Word → Word, CorePolyTimeFn f ∧ ∀ x : Word, x ∈ S₁ ↔ f x ∈ S₂

/-- Reflexivity of `PolyManyOneRed`. -/
theorem polyManyOneRed_refl (S : Set Word) : PolyManyOneRed S S :=
  ⟨fun x => x, core_id, fun _ => Iff.rfl⟩

/-- Transitivity of `PolyManyOneRed`. -/
theorem polyManyOneRed_trans {S₁ S₂ S₃ : Set Word}
    (h₁₂ : PolyManyOneRed S₁ S₂) (h₂₃ : PolyManyOneRed S₂ S₃) :
    PolyManyOneRed S₁ S₃ := by
  rcases h₁₂ with ⟨f, hf, hcf⟩
  rcases h₂₃ with ⟨g, hg, hcg⟩
  exact ⟨fun x => g (f x), core_comp hg hf, fun x => (hcf x).trans (hcg (f x))⟩

/-- Any language `L : Word → Bool` with a polynomial-time `CorePolyTimeFn` pair verifier and
polynomially bounded witnesses lies in `UniversalMachineNKt.InBM_NP`. -/
theorem inBM_NP_of_coreVerifier (L : Word → Bool) (check : Word → Bool)
    (hcheck : CorePolyTimeFn (fun z => [check z])) (cw kw : ℕ)
    (hsound : ∀ x pf : Word, check (pairWord x pf) = true → L x = true)
    (hcomp : ∀ x : Word, L x = true →
      ∃ pf : Word, pf.length ≤ cw * (x.length + 1) ^ kw ∧ check (pairWord x pf) = true) :
    InBM_NP L := by
  have hP : PNP.SATCertificate.InP check :=
    (inBM_P_iff_satInP check).mp ((inBM_P_iff_corePolyTimeFn_singleton check).mpr hcheck)
  rcases hP with ⟨prog, c, k, hprog⟩
  let V : ClockedVerifierFor L := {
    prog := prog
    c := c
    k := k
    total := fun z => ⟨check z, hprog z⟩
    sound := fun x pf h => by
      rw [← pairWord_eq_pairProof, hprog] at h
      exact hsound x pf (Option.some.inj h)
    complete := fun x hx => by
      rcases hcomp x hx with ⟨pf, _, hpf⟩
      refine ⟨pf, ?_⟩
      rw [← pairWord_eq_pairProof, hprog, hpf]
  }
  have hpoly : PolyBoundedFor V := by
    refine ⟨cw, kw, fun x hx => ?_⟩
    rcases hcomp x hx with ⟨pf, hlen, hpf⟩
    refine ⟨pf, hlen, ?_⟩
    simp only [ClockedVerifierFor.accepts, V, ← pairWord_eq_pairProof, hprog, hpf,
      beq_self_eq_true]
  exact (inBM_NP_iff_satCertificate_inNP L).mpr (exists_polyBounded_verifier_imp_inNP ⟨V, hpoly⟩)

/-- Extracts a `CorePolyTimeFn` pair verifier with polynomial witness bounds from any
`UniversalMachineNKt.InBM_NP` language. -/
private theorem coreVerifier_of_inBM_NP {L : Word → Bool} (hL : InBM_NP L) :
    ∃ (check : Word → Bool) (cp kp : ℕ),
      CorePolyTimeFn (fun z => [check z]) ∧
      (∀ x pf : Word, check (pairWord x pf) = true → L x = true) ∧
      (∀ x : Word, L x = true →
        ∃ pf : Word, pf.length ≤ cp * (x.length + 1) ^ kp ∧ check (pairWord x pf) = true) := by
  obtain ⟨V, cp, kp, hpoly⟩ :=
    inNP_imp_exists_polyBounded_verifier ((inBM_NP_iff_satCertificate_inNP L).mp hL)
  let check : Word → Bool := fun z =>
    (PNP.BinaryMachine.evaluate V.prog z (V.c * (z.length + 1) ^ V.k) == some true)
  have hcheck_eval : ∀ z : Word,
      PNP.BinaryMachine.evaluate V.prog z (V.c * (z.length + 1) ^ V.k) = some (check z) := by
    intro z
    rcases V.total z with ⟨b, hb⟩
    simp only [check, hb]
    cases b <;> rfl
  have hP : PNP.SATCertificate.InP check := ⟨V.prog, V.c, V.k, hcheck_eval⟩
  have hcore : CorePolyTimeFn (fun z => [check z]) :=
    (inBM_P_iff_corePolyTimeFn_singleton check).mp ((inBM_P_iff_satInP check).mpr hP)
  refine ⟨check, cp, kp, hcore, ?_, ?_⟩
  · intro x pf h
    apply V.sound x pf
    rw [← pairWord_eq_pairProof, hcheck_eval, h]
  · intro x hx
    rcases hpoly x hx with ⟨pf, hlen, hacc⟩
    refine ⟨pf, hlen, ?_⟩
    simp only [ClockedVerifierFor.accepts, ← pairWord_eq_pairProof] at hacc
    exact hacc

/-- Helper: testing whether the head bit of a word equals `true` lies in `CorePolyTimeFn`. -/
private theorem core_headIsTrue : CorePolyTimeFn (fun x : Word => [x.headD false]) :=
  (core_eq core_headBit (core_const [true])).of_eq fun x => by
    cases x with
    | nil => rfl
    | cons b _ => cases b <;> rfl

/-- `UniversalMachineNKt.InBM_NP` is closed under binary union (`L₁ || L₂`). -/
theorem inBM_NP_or {L₁ L₂ : Word → Bool} (h₁ : InBM_NP L₁) (h₂ : InBM_NP L₂) :
    InBM_NP (fun x => L₁ x || L₂ x) := by
  rcases coreVerifier_of_inBM_NP h₁ with ⟨c₁, cp₁, kp₁, hc₁, hs₁, hcomp₁⟩
  rcases coreVerifier_of_inBM_NP h₂ with ⟨c₂, cp₂, kp₂, hc₂, hs₂, hcomp₂⟩
  let check : Word → Bool := fun z =>
    let x := fstWord z
    let pf := sndWord z
    if pf.isEmpty then false
    else if pf.headD false then c₂ (pairWord x pf.tail)
    else c₁ (pairWord x pf.tail)
  have hc_inner : CorePolyTimeFn (fun z =>
      [if (sndWord z).headD false then c₂ (pairWord (fstWord z) (sndWord z).tail)
       else c₁ (pairWord (fstWord z) (sndWord z).tail)]) := by
    have hcond : CorePolyTimeFn (fun z => [(sndWord z).headD false]) :=
      core_comp core_headIsTrue core_snd
    have harg : CorePolyTimeFn (fun z => pairWord (fstWord z) (sndWord z).tail) :=
      core_pair core_fst (core_comp core_tailW core_snd)
    have hbr2 : CorePolyTimeFn (fun z => [c₂ (pairWord (fstWord z) (sndWord z).tail)]) :=
      core_comp hc₂ harg
    have hbr1 : CorePolyTimeFn (fun z => [c₁ (pairWord (fstWord z) (sndWord z).tail)]) :=
      core_comp hc₁ harg
    exact (core_iteBool hcond hbr2 hbr1).of_eq fun z => by
      cases (sndWord z).headD false <;> rfl
  have hcheck : CorePolyTimeFn (fun z => [check z]) := by
    have hisnil : CorePolyTimeFn (fun z => [(sndWord z).isEmpty]) :=
      core_comp core_isNil core_snd
    exact (core_iteBool hisnil (core_const [false]) hc_inner).of_eq fun z => by
      dsimp only [check]
      cases (sndWord z).isEmpty <;> rfl
  refine inBM_NP_of_coreVerifier (fun x => L₁ x || L₂ x) check hcheck
    (cp₁ + cp₂ + 1) (max kp₁ kp₂) ?_ ?_
  · intro x pf h
    dsimp only [check] at h
    rw [fstWord_pairWord, sndWord_pairWord] at h
    cases pf with
    | nil => simp at h
    | cons b tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
          List.tail_cons] at h
        cases b with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            simp [hs₁ x tl h]
        | true =>
            simp only [↓reduceIte] at h
            simp [hs₂ x tl h]
  · intro x hx
    have hN1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1pow : 1 ≤ (x.length + 1) ^ max kp₁ kp₂ := Nat.one_le_pow _ _ hN1
    simp only [Bool.or_eq_true] at hx
    rcases hx with hx₁ | hx₂
    · rcases hcomp₁ x hx₁ with ⟨pf, hlen, hacc⟩
      refine ⟨false :: pf, ?_, ?_⟩
      · have hp : (x.length + 1) ^ kp₁ ≤ (x.length + 1) ^ max kp₁ kp₂ :=
          Nat.pow_le_pow_right hN1 (le_max_left _ _)
        have hm : cp₁ * (x.length + 1) ^ kp₁ ≤ cp₁ * (x.length + 1) ^ max kp₁ kp₂ :=
          Nat.mul_le_mul_left cp₁ hp
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only [check]
        rw [fstWord_pairWord, sndWord_pairWord]
        simpa using hacc
    · rcases hcomp₂ x hx₂ with ⟨pf, hlen, hacc⟩
      refine ⟨true :: pf, ?_, ?_⟩
      · have hp : (x.length + 1) ^ kp₂ ≤ (x.length + 1) ^ max kp₁ kp₂ :=
          Nat.pow_le_pow_right hN1 (le_max_right _ _)
        have hm : cp₂ * (x.length + 1) ^ kp₂ ≤ cp₂ * (x.length + 1) ^ max kp₁ kp₂ :=
          Nat.mul_le_mul_left cp₂ hp
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · dsimp only [check]
        rw [fstWord_pairWord, sndWord_pairWord]
        simpa using hacc

/-- `UniversalMachineNKt.InBM_NP` is closed under binary intersection (`L₁ && L₂`). -/
theorem inBM_NP_and {L₁ L₂ : Word → Bool} (h₁ : InBM_NP L₁) (h₂ : InBM_NP L₂) :
    InBM_NP (fun x => L₁ x && L₂ x) := by
  rcases coreVerifier_of_inBM_NP h₁ with ⟨c₁, cp₁, kp₁, hc₁, hs₁, hcomp₁⟩
  rcases coreVerifier_of_inBM_NP h₂ with ⟨c₂, cp₂, kp₂, hc₂, hs₂, hcomp₂⟩
  let check : Word → Bool := fun z =>
    let x := fstWord z
    let pf := sndWord z
    c₁ (pairWord x (fstWord pf)) && c₂ (pairWord x (sndWord pf))
  have hcheck : CorePolyTimeFn (fun z => [check z]) := by
    have h1 : CorePolyTimeFn (fun z => [c₁ (pairWord (fstWord z) (fstWord (sndWord z)))]) :=
      core_comp hc₁ (core_pair core_fst (core_comp core_fst core_snd))
    have h2 : CorePolyTimeFn (fun z => [c₂ (pairWord (fstWord z) (sndWord (sndWord z)))]) :=
      core_comp hc₂ (core_pair core_fst (core_comp core_snd core_snd))
    exact (core_iteBool h1 h2 (core_const [false])).of_eq fun z => by
      dsimp only [check]
      cases c₁ (pairWord (fstWord z) (fstWord (sndWord z))) <;> rfl
  refine inBM_NP_of_coreVerifier (fun x => L₁ x && L₂ x) check hcheck
    (2 * cp₁ + cp₂ + 1) (max kp₁ kp₂) ?_ ?_
  · intro x pf h
    dsimp only [check] at h
    rw [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at h
    simp [hs₁ x (fstWord pf) h.1, hs₂ x (sndWord pf) h.2]
  · intro x hx
    simp only [Bool.and_eq_true] at hx
    rcases hcomp₁ x hx.1 with ⟨pf₁, hlen₁, hacc₁⟩
    rcases hcomp₂ x hx.2 with ⟨pf₂, hlen₂, hacc₂⟩
    have hN1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1pow : 1 ≤ (x.length + 1) ^ max kp₁ kp₂ := Nat.one_le_pow _ _ hN1
    have hp₁ : (x.length + 1) ^ kp₁ ≤ (x.length + 1) ^ max kp₁ kp₂ :=
      Nat.pow_le_pow_right hN1 (le_max_left _ _)
    have hp₂ : (x.length + 1) ^ kp₂ ≤ (x.length + 1) ^ max kp₁ kp₂ :=
      Nat.pow_le_pow_right hN1 (le_max_right _ _)
    have hm₁ : cp₁ * (x.length + 1) ^ kp₁ ≤ cp₁ * (x.length + 1) ^ max kp₁ kp₂ :=
      Nat.mul_le_mul_left cp₁ hp₁
    have hm₂ : cp₂ * (x.length + 1) ^ kp₂ ≤ cp₂ * (x.length + 1) ^ max kp₁ kp₂ :=
      Nat.mul_le_mul_left cp₂ hp₂
    refine ⟨pairWord pf₁ pf₂, ?_, ?_⟩
    · rw [pairWord_length]
      have h2m : 2 * (cp₁ * (x.length + 1) ^ max kp₁ kp₂) =
          (2 * cp₁) * (x.length + 1) ^ max kp₁ kp₂ := by
        rw [Nat.mul_assoc]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    · dsimp only [check]
      rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hacc₁, hacc₂]
      rfl

/-- **Concrete `NP` is a Closed Set Ring (`concreteNP_isClosedClass`):**
Physical clocked `BinaryMachine` `NP` (`ConcreteNP`) contains `∅` and `Set.univ` and is closed
under finite union and finite intersection. -/
theorem concreteNP_isClosedClass : IsClosedClass ConcreteNP where
  empty_mem := by
    refine ⟨fun _ => false,
      inBM_P_implies_inBM_NP ((inBM_P_iff_corePolyTimeFn_singleton _).mpr (core_const [false])), ?_⟩
    ext x
    simp
  univ_mem := by
    refine ⟨fun _ => true,
      inBM_P_implies_inBM_NP ((inBM_P_iff_corePolyTimeFn_singleton _).mpr (core_const [true])), ?_⟩
    ext x
    simp
  union_mem := by
    rintro A B ⟨LA, hLA, rfl⟩ ⟨LB, hLB, rfl⟩
    refine ⟨fun x => LA x || LB x, inBM_NP_or hLA hLB, ?_⟩
    ext x
    simp
  inter_mem := by
    rintro A B ⟨LA, hLA, rfl⟩ ⟨LB, hLB, rfl⟩
    refine ⟨fun x => LA x && LB x, inBM_NP_and hLA hLB, ?_⟩
    ext x
    simp

/-- `ConcreteNP` is closed downward under `PolyManyOneRed` (`CorePolyTimeFn` / `BMPolyTimeFn`)
many-one reductions. -/
theorem concreteNP_closed_polyManyOneRed {S₁ S₂ : Set Word}
    (hred : PolyManyOneRed S₁ S₂) (h₂ : S₂ ∈ ConcreteNP) : S₁ ∈ ConcreteNP := by
  rcases hred with ⟨f, hf, hcorr⟩
  rcases h₂ with ⟨L₂, hL₂, rfl⟩
  refine ⟨fun x => L₂ (f x), inBM_NP_of_corePolyTimeReduces f hf (fun _ => rfl) hL₂, ?_⟩
  ext x
  exact hcorr x

/-- The concrete binary-indexed `CNF-SAT` language as a `Set Word`. -/
def cnfSatSet : Set Word :=
  { x | satWordBin x = true }

/-- `cnfSatSet` belongs to `ConcreteNP`. -/
theorem cnfSatSet_mem_concreteNP : cnfSatSet ∈ ConcreteNP := by
  rcases polyTimeReduces_satWordBin_satWord with ⟨f, hfBlock, hcorr⟩
  have hfCore : CorePolyTimeFn f := (corePolyTimeFn_iff_polyTimeBlockMap f).mpr hfBlock
  exact ⟨satWordBin, inBM_NP_of_corePolyTimeReduces f hfCore hcorr inBM_NP_satWord, rfl⟩

/-- **`CNF-SAT` Completeness for `ConcreteNP` (`cnfSatSet_concreteNP_complete`):**
Every language in `ConcreteNP` reduces to `cnfSatSet` via a real polynomial-time `CorePolyTimeFn`
(equivalently `BMPolyTimeFn`) many-one reduction, composing Cook–Levin with Tseitin CNF conversion. -/
theorem cnfSatSet_concreteNP_complete {S : Set Word} (hS : S ∈ ConcreteNP) :
    PolyManyOneRed S cnfSatSet := by
  rcases hS with ⟨L, hL, rfl⟩
  obtain ⟨fCL, hfCL, hcorrCL⟩ := inBM_NP_cookLevin_reduction hL
  rcases polyTimeReduces_satWord_satWordBin with ⟨fT, hfTBlock, hcorrT⟩
  have hfTCore : CorePolyTimeFn fT := (corePolyTimeFn_iff_polyTimeBlockMap fT).mpr hfTBlock
  refine ⟨fun x => fT (fCL x), core_comp hfTCore hfCL, fun x => ?_⟩
  simp only [cnfSatSet, Set.mem_ofPred_eq]
  rw [hcorrCL x, hcorrT (fCL x)]

/-- Self-delimiting `k`-tuple binary encoding via nested `pairWord`. -/
def encTuple : (k : ℕ) → (Fin k → Word) → Word
  | 0, _ => []
  | k + 1, w => pairWord (w 0) (encTuple k fun i => w i.succ)

/-- Polynomial-time projection extracting coordinate `i : Fin k` from an `encTuple k`-encoded word. -/
def projTuple : (k : ℕ) → Fin k → Word → Word
  | 0, i, _ => i.elim0
  | k + 1, i, z => Fin.cases (fstWord z) (fun j => projTuple k j (sndWord z)) i

/-- `projTuple k i` exactly inverts `encTuple k` on coordinate `i`. -/
@[simp] theorem projTuple_encTuple :
    ∀ (k : ℕ) (i : Fin k) (w : Fin k → Word), projTuple k i (encTuple k w) = w i
  | 0, i, _ => i.elim0
  | k + 1, i, w => by
      cases i using Fin.cases with
      | zero =>
          simp [projTuple, encTuple, fstWord_pairWord]
      | succ j =>
          simpa [projTuple, encTuple, sndWord_pairWord] using
            projTuple_encTuple k j (fun r => w r.succ)

/-- Every coordinate projection `projTuple k i` is polynomial-time (`CorePolyTimeFn`). -/
theorem core_projTuple : ∀ (k : ℕ) (i : Fin k), CorePolyTimeFn (projTuple k i)
  | 0, i => i.elim0
  | k + 1, i => by
      cases i using Fin.cases with
      | zero =>
          simpa [projTuple] using core_fst
      | succ j =>
          simpa [projTuple] using core_comp (core_projTuple k j) core_snd

/-- Tupling `k` `CorePolyTimeFn` reductions via `encTuple k` stays in `CorePolyTimeFn`. -/
theorem core_encTuple :
    ∀ (k : ℕ) (f : Fin k → Word → Word),
      (∀ i, CorePolyTimeFn (f i)) → CorePolyTimeFn (fun x => encTuple k fun i => f i x)
  | 0, _, _ => core_const []
  | k + 1, f, hf =>
      core_pair (hf 0) (core_encTuple k (fun j => f j.succ) (fun j => hf j.succ))

/-- The `i`-th coordinate `CNF-SAT` language on `k`-tuples of binary words. -/
def coordCNFSAT (k : ℕ) (i : Fin k) : Set Word :=
  { z | satWordBin (projTuple k i z) = true }

/-- The `j`-th descending-prefix `CNF-SAT` language on `k`-tuples: coordinates `0, ..., j` are
all satisfiable `BinCNF` formulas. -/
def prefixCNFSAT (k : ℕ) (j : Fin k) : Set Word :=
  ⋂ i ∈ Finset.univ.filter (fun i : Fin k => i ≤ j), coordCNFSAT k i

/-- The canonical `k`-tuple `CNF-SAT` difference-hierarchy language `BL k`: Hausdorff parity
language of the descending prefix chain `prefixCNFSAT k 0 ⊇ ... ⊇ prefixCNFSAT k (k - 1)`. -/
def blSatTuple (k : ℕ) : Set Word :=
  HausdorffChain (prefixCNFSAT k)

/-- The unconstrained `k`-tuple odd-parity `CNF-SAT` language: `z` encodes `k` `CNF` formulas
among which an odd number are satisfiable. -/
def parityCNFSAT (k : ℕ) : Set Word :=
  ParitySet (coordCNFSAT k)

/-- Each coordinate `CNF-SAT` predicate lies in `ConcreteNP`. -/
theorem coordCNFSAT_mem_concreteNP (k : ℕ) (i : Fin k) :
    coordCNFSAT k i ∈ ConcreteNP :=
  concreteNP_closed_polyManyOneRed ⟨projTuple k i, core_projTuple k i, fun _ => Iff.rfl⟩
    cnfSatSet_mem_concreteNP

/-- Each descending-prefix `CNF-SAT` predicate lies in `ConcreteNP`. -/
theorem prefixCNFSAT_mem_concreteNP (k : ℕ) (j : Fin k) :
    prefixCNFSAT k j ∈ ConcreteNP :=
  concreteNP_isClosedClass.finset_biInter_mem _ _ fun i _ => coordCNFSAT_mem_concreteNP k i

/-- `prefixCNFSAT k` is unconditionally a descending chain on every binary word. -/
theorem prefixCNFSAT_descending (k : ℕ) : IsDescendingChain (prefixCNFSAT k) := by
  intro i j hij z hz
  simp only [prefixCNFSAT, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  intro r hr
  exact hz r (hr.trans hij)

/-- On any word `z` whose `k` projected `CNF` coordinates form a descending satisfiability chain
(`satWordBin (projTuple k j z) = true → satWordBin (projTuple k i z) = true` for `i ≤ j`),
`z ∈ blSatTuple k` holds iff an odd number of its `k` `CNF` coordinates are satisfiable. -/
theorem mem_blSatTuple_of_descending {k : ℕ} {z : Word}
    (hdesc : ∀ i j : Fin k, i ≤ j →
      satWordBin (projTuple k j z) = true → satWordBin (projTuple k i z) = true) :
    z ∈ blSatTuple k ↔ z ∈ parityCNFSAT k := by
  have hcnt : chainCount (prefixCNFSAT k) z = chainCount (coordCNFSAT k) z := by
    apply chainCount_congr
    intro j
    simp only [prefixCNFSAT, coordCNFSAT, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    exact ⟨fun h => h j le_rfl, fun hj i hij => hdesc i j hij hj⟩
  simp only [blSatTuple, parityCNFSAT, HausdorffChain, ParitySet, Set.mem_ofPred_eq, hcnt]

/-- Satisfiability predicate for a concrete `BinCNF` formula. -/
def BinCNFSat (φ : BinCNF) : Prop :=
  ∃ σ : ℕ → Bool, evalFormula σ φ = true

open Classical in
/-- On any descending `k`-tuple of concrete `BinCNF` formulas `φ : Fin k → BinCNF`, encoding
`φ` via `encTuple` belongs to `blSatTuple k` iff the number of satisfiable formulas among
`φ 0, ..., φ (k - 1)` is odd. -/
theorem encTuple_cnf_mem_blSatTuple_iff {k : ℕ} (φ : Fin k → BinCNF)
    (hdesc : ∀ i j : Fin k, i ≤ j → BinCNFSat (φ j) → BinCNFSat (φ i)) :
    encTuple k (fun i => encodeFormulaBin (φ i)) ∈ blSatTuple k ↔
      Odd (Finset.univ.filter fun i : Fin k => BinCNFSat (φ i)).card := by
  have hz_desc : ∀ i j : Fin k, i ≤ j →
      satWordBin (projTuple k j (encTuple k fun r => encodeFormulaBin (φ r))) = true →
      satWordBin (projTuple k i (encTuple k fun r => encodeFormulaBin (φ r))) = true := by
    intro i j hij hj
    rw [projTuple_encTuple, satWordBin_encodeFormulaBin_iff] at hj ⊢
    exact hdesc i j hij hj
  rw [mem_blSatTuple_of_descending hz_desc]
  simp only [parityCNFSAT, ParitySet, Set.mem_ofPred_eq]
  have hcnt : chainCount (coordCNFSAT k) (encTuple k fun r => encodeFormulaBin (φ r)) =
      (Finset.univ.filter fun i : Fin k => BinCNFSat (φ i)).card := by
    unfold chainCount
    apply congrArg Finset.card
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [coordCNFSAT, projTuple_encTuple, satWordBin_encodeFormulaBin_iff, BinCNFSat]
  rw [hcnt]

/-- **Concrete `k`-Tuple `CNF-SAT` Completeness (`bh_complete_sat_tuple`):**
For every `k : ℕ`, the canonical `k`-tuple `CNF-SAT` difference language `blSatTuple k` (and
`parityCNFSAT k`) is complete for `BH_k(ConcreteNP)` under physical polynomial-time many-one
reductions (`CorePolyTimeFn` / `BMPolyTimeFn`):
1. `blSatTuple k ∈ BH_k(ConcreteNP)` and `parityCNFSAT k ∈ BH_k(ConcreteNP)`;
2. Every `L ∈ BH_k(ConcreteNP)` reduces via a `CorePolyTimeFn` (and `BMPolyTimeFn`) map `F` to
   `blSatTuple k` (and simultaneously `parityCNFSAT k`), where every output `F x` is a descending
   `k`-tuple of `BinCNF` satisfiability instances (`satWordBin (projTuple k j (F x)) = true →
   satWordBin (projTuple k i (F x)) = true` for `i ≤ j`). -/
theorem bh_complete_sat_tuple (k : ℕ) :
    blSatTuple k ∈ BHClass ConcreteNP k ∧
    parityCNFSAT k ∈ BHClass ConcreteNP k ∧
    ∀ L ∈ BHClass ConcreteNP k,
      ∃ F : Word → Word,
        CorePolyTimeFn F ∧
        BMPolyTimeFn F ∧
        (∀ x (i j : Fin k), i ≤ j →
          satWordBin (projTuple k j (F x)) = true → satWordBin (projTuple k i (F x)) = true) ∧
        (∀ x, x ∈ L ↔ F x ∈ blSatTuple k) ∧
        (∀ x, x ∈ L ↔ F x ∈ parityCNFSAT k) := by
  have hBL : blSatTuple k ∈ BHClass ConcreteNP k :=
    hausdorffChain_mem_bh (prefixCNFSAT k) (prefixCNFSAT_mem_concreteNP k)
      (prefixCNFSAT_descending k)
  have hPar : parityCNFSAT k ∈ BHClass ConcreteNP k := by
    rw [bh_eq_parityQuery concreteNP_isClosedClass]
    exact ⟨coordCNFSAT k, coordCNFSAT_mem_concreteNP k, rfl⟩
  refine ⟨hBL, hPar, fun L hL => ?_⟩
  rw [bh_iff_hausdorff_chain concreteNP_isClosedClass] at hL
  rcases hL with ⟨A, hA, hdesc, rfl⟩
  have hred : ∀ i : Fin k, ∃ fi : Word → Word, CorePolyTimeFn fi ∧
      ∀ x : Word, x ∈ A i ↔ satWordBin (fi x) = true := fun i =>
    cnfSatSet_concreteNP_complete (hA i)
  choose f hfCore hfCorr using hred
  let F : Word → Word := fun x => encTuple k fun i => f i x
  have hFCore : CorePolyTimeFn F := core_encTuple k f hfCore
  have hFBM : BMPolyTimeFn F := (corePolyTimeFn_iff_bmPolyTimeFn F).mp hFCore
  have hFdesc : ∀ x (i j : Fin k), i ≤ j →
      satWordBin (projTuple k j (F x)) = true → satWordBin (projTuple k i (F x)) = true := by
    intro x i j hij hj
    dsimp only [F] at hj ⊢
    rw [projTuple_encTuple] at hj ⊢
    exact (hfCorr i x).mp (hdesc i j hij ((hfCorr j x).mpr hj))
  have hFpar : ∀ x : Word, x ∈ HausdorffChain A ↔ F x ∈ parityCNFSAT k := by
    intro x
    have hcnt : chainCount A x = chainCount (coordCNFSAT k) (F x) := by
      classical
      unfold chainCount
      apply congrArg Finset.card
      ext i
      simp [F, coordCNFSAT, projTuple_encTuple, hfCorr i x]
    simp only [HausdorffChain, parityCNFSAT, ParitySet, Set.mem_ofPred_eq, hcnt]
  refine ⟨F, hFCore, hFBM, hFdesc, fun x => ?_, hFpar⟩
  exact (hFpar x).trans (mem_blSatTuple_of_descending (hFdesc x)).symm

/-- Corollary: `blSatTuple k` is `BH_k(ConcreteNP)`-hard under `PolyManyOneRed`. -/
theorem blSatTuple_bh_hard (k : ℕ) {L : Set Word} (hL : L ∈ BHClass ConcreteNP k) :
    PolyManyOneRed L (blSatTuple k) := by
  rcases (bh_complete_sat_tuple k).2.2 L hL with ⟨F, hFCore, _, _, hBL, _⟩
  exact ⟨F, hFCore, hBL⟩

end PNP.CH86
