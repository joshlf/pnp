/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Hedonic Coalition-Formation Games: Stability Lattice, Top-Coalition Core, & Exact Potential

This module formalizes the foundational cooperative-game and algorithmic-game-theory pillars of
hedonic coalition formation over finite player sets `Fin n`:

1. **General Hedonic Games & Complete Stability Hierarchy (Sections 1–2):**
   - `HedonicGame n`: complete preorders `weakPref i` over coalitions `S : Finset (Fin n)` with
     derived strict preference `strictPref i S T := weakPref i S T ∧ ¬ weakPref i T S`, plus
     `IsStrictGame` (antisymmetry on coalitions containing `i`).
   - Exact coalition partitions `CoalitionPartition n := Finpartition (Finset.univ : Finset (Fin n))`,
     setoid/function constructor `partitionOfFn`, and unilateral deviation move operator `movePlayer`.
   - All five canonical stability concepts from Bogomolnaia & Jackson (*Games and Economic Behavior*
     **38**(2):201–230, 2002, `doi:10.1006/game.2001.0877`) and Banerjee, Konishi, & Sönmez
     (*Social Choice and Welfare* **18**(1):135–153, 2001, `doi:10.1007/s003550000067`):
     - `IsIR` (individually rational),
     - `IsCoreStable` (core: no nonempty strongly blocking coalition),
     - `IsStrictCoreStable` (strict core: no nonempty weakly blocking coalition),
     - `IsNashStable` (Nash stability: no unilateral deviation to an existing or empty coalition),
     - `IsIndividuallyStable` (individual stability: no unilateral deviation acceptable to the target),
     - `IsCIS` (contractual individual stability: acceptable to both target and abandoned coalition).
   - Complete inclusion lattice: `StrictCore ⊆ Core ⊆ IR` and `NS ⊆ IS ⊆ CIS`, `IS ⊆ IR`, together
     with explicit finite witnesses proving every inclusion is **strict** (`StrictCore ⊂ Core`,
     `NS ⊂ IS`, `IS ⊂ CIS`).
2. **Banerjee–Konishi–Sönmez (2001) Top-Coalition Property ⇒ Nonempty Core (Section 3):**
   - `IsTopCoalition`, `SatisfiesTopCoalition`, and `bks01_topCoalition_implies_nonempty_core`
     (proved by strong induction peeling off top coalitions on remaining player subsets `V`).
   - `IsStrictTopCoalition`, `SatisfiesStrictTopCoalition`, and
     `bks01_strictTopCoalition_implies_unique_strictCore`: the strict top-coalition property
     implies a nonempty strict core and uniqueness of the core-stable partition.
3. **Additively Separable Hedonic Games (ASHGs) & Bogomolnaia–Jackson (2002) Exact Potential
   (Section 4):**
   - `ASHG n`: integer edge valuations `val : Fin n → Fin n → ℤ` with `val i i = 0`, additive
     utility `u_i(S) = ∑ j ∈ S, val i j`, and symmetry `IsSymmetric`.
   - Exact potential `exactPotential G P : ℚ := (1 / 2 : ℚ) * ∑ i, u_i(P.part i)` and integer
     double-potential `doublePotential G P : ℤ := ∑ i, u_i(P.part i)`.
   - Exact single-player deviation identity (`bj02_symmetric_ashg_exact_potential_move`):
     `Φ(P') - Φ(P) = u_i(insert i T) - u_i(P.part i)` for every symmetric ASHG.
   - Finite Improvement Property (`bj02_symmetric_ashg_fip`) and unconditional Nash-stability
     existence (`bj02_symmetric_ashg_has_nash_stable`), plus nonnegative-weight triviality
     (`nonneg_symmetric_ashg_grandCoalition_stable`: grand coalition is both Nash-stable and
     core-stable whenever `∀ i j, 0 ≤ val i j`).
4. **Sharpness Counterexamples & Empty-Core Gadgets (Section 5):**
   - **Asymmetric 3-Player Nash-Improvement Cycle (`bj02_asymmetric_3player_nash_cycle_and_no_ns`):**
     an explicit 3-player asymmetric ASHG exhibiting both a 3-step cyclic Nash-improvement loop
     and zero Nash-stable partitions.
   - **Core-vs.-Nash Incomparability on Symmetric ASHGs (`symmetric_ashg_core_vs_nash_incomparable`):**
     explicit `(Core ∧ ¬NS)` witness on 3 players and `(NS ∧ ¬Core)` witness on 4 players.
   - **5-Player Asymmetric Empty-Core Cycle `C₅`:**
     `c5_asymmetric_ashg_empty_core` (zero core-stable partitions on 5 players), reused as the
     core-emptiness gadget in the `Σ₂ᵖ`-hardness reduction.

## Prior Art Attribution
- S. Banerjee, H. Konishi, & T. Sönmez, *"Core in a simple coalition formation game"*,
  *Social Choice and Welfare* **18**(1):135–153 (2001), `doi:10.1007/s003550000067`.
- A. Bogomolnaia & M. O. Jackson, *"The Stability of Hedonic Coalition Structures"*,
  *Games and Economic Behavior* **38**(2):201–230 (2002), `doi:10.1006/game.2001.0877`.
- Distinct from two-person stable roommates (`Even n` pairs only) in
  `https://github.com/cslib-community/complexitylib` (`Roommates.lean`, commit `6992f3ef`) and
  from definitions-only hedonic core specifications in
  `https://github.com/facebookresearch/atlas-lean` (`HedonicCoreStablePartitionDefs.lean`, commit
  `ecdb4691`).
-/

set_option autoImplicit false

namespace PNP.HedonicStabilityLatticeAndPotentialCore

open Finset

/-! ## Section 1: Hedonic Games, Coalition Partitions, and Unilateral Moves -/

/-- A finite hedonic game on `n` players (`Fin n`), assigning each player `i` a complete preorder
`weakPref i S T` ("player `i` weakly prefers coalition `S` to coalition `T`"). -/
structure HedonicGame (n : ℕ) where
  /- Weak preference relation `S ⪰_i T` for player `i`. -/
  weakPref : Fin n → Finset (Fin n) → Finset (Fin n) → Prop
  /- Reflexivity: `S ⪰_i S`. -/
  pref_refl : ∀ i S, weakPref i S S
  /- Transitivity: `S ⪰_i T → T ⪰_i U → S ⪰_i U`. -/
  pref_trans : ∀ i S T U, weakPref i S T → weakPref i T U → weakPref i S U
  /- Completeness (totality): `S ⪰_i T ∨ T ⪰_i S`. -/
  pref_total : ∀ i S T, weakPref i S T ∨ weakPref i T S

namespace HedonicGame

/-- Strict preference `S ≻_i T`: `i` weakly prefers `S` to `T` and does not weakly prefer `T` to `S`. -/
def strictPref {n : ℕ} (G : HedonicGame n) (i : Fin n) (S T : Finset (Fin n)) : Prop :=
  G.weakPref i S T ∧ ¬ G.weakPref i T S

/-- Indifference `S ∼_i T`: `i` weakly prefers `S` to `T` and `T` to `S`. -/
def indiff {n : ℕ} (G : HedonicGame n) (i : Fin n) (S T : Finset (Fin n)) : Prop :=
  G.weakPref i S T ∧ G.weakPref i T S

/-- Strict preference implies weak preference. -/
theorem strictPref_imp_weakPref {n : ℕ} (G : HedonicGame n) {i : Fin n} {S T : Finset (Fin n)}
    (h : G.strictPref i S T) : G.weakPref i S T := h.1

/-- Strict preference is irreflexive. -/
theorem strictPref_irrefl {n : ℕ} (G : HedonicGame n) (i : Fin n) (S : Finset (Fin n)) :
    ¬ G.strictPref i S S := fun h => h.2 (G.pref_refl i S)

/-- Strict preference is asymmetric. -/
theorem strictPref_asymm {n : ℕ} (G : HedonicGame n) {i : Fin n} {S T : Finset (Fin n)}
    (h : G.strictPref i S T) : ¬ G.strictPref i T S := fun h' => h.2 h'.1

/-- By totality, `¬ (S ≻_i T)` is equivalent to `T ⪰_i S`. -/
theorem not_strictPref_iff_weakPref {n : ℕ} (G : HedonicGame n) (i : Fin n)
    (S T : Finset (Fin n)) : ¬ G.strictPref i S T ↔ G.weakPref i T S := by
  constructor
  · intro h
    rcases G.pref_total i S T with hST | hTS
    · by_contra hnot
      exact h ⟨hST, hnot⟩
    · exact hTS
  · intro hTS hST
    exact hST.2 hTS

/-- A hedonic game has strict preferences (no ties among distinct coalitions containing `i`). -/
def IsStrictGame {n : ℕ} (G : HedonicGame n) : Prop :=
  ∀ i : Fin n, ∀ S T : Finset (Fin n), i ∈ S → i ∈ T → G.indiff i S T → S = T

end HedonicGame

/-- A coalition structure (partition) of all `n` players is a `Finpartition` of `Finset.univ`. -/
abbrev CoalitionPartition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

/-- The equivalence relation induced by a function `f : Fin n → β` ("same coalition key"). -/
def fnSetoid {n : ℕ} {β : Type*} (f : Fin n → β) : Setoid (Fin n) where
  r a b := f a = f b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/- Decidability of `fnSetoid f` when `β` has decidable equality. -/
instance instDecidableRelFnSetoid {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) :
    DecidableRel (fnSetoid f).r := fun a b => inferInstanceAs (Decidable (f a = f b))

/-- Constructs a `CoalitionPartition n` whose parts are the nonempty fibers of `f : Fin n → β`. -/
def partitionOfFn {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) : CoalitionPartition n :=
  Finpartition.ofSetoid (fnSetoid f)

/-- Exact membership characterization for parts of `partitionOfFn f`. -/
@[simp] theorem mem_part_partitionOfFn {n : ℕ} {β : Type*} [DecidableEq β]
    (f : Fin n → β) (a b : Fin n) :
    b ∈ (partitionOfFn f).part a ↔ f a = f b :=
  Finpartition.mem_part_ofSetoid_iff_rel

/-- Every player `i` belongs to its own part `P.part i`. -/
theorem mem_part_self {n : ℕ} (P : CoalitionPartition n) (i : Fin n) : i ∈ P.part i :=
  P.mem_part (Finset.mem_univ i)

/-- Every part `P.part i` belongs to `P.parts`. -/
theorem part_mem_parts {n : ℕ} (P : CoalitionPartition n) (i : Fin n) : P.part i ∈ P.parts :=
  P.part_mem.2 (Finset.mem_univ i)

/-- Two players have the same part iff one lies in the other's part. -/
theorem part_eq_iff_mem_part {n : ℕ} (P : CoalitionPartition n) (i j : Fin n) :
    P.part i = P.part j ↔ i ∈ P.part j :=
  (P.mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ j)).symm

/-- If `S ∈ P.parts` and `i ∈ S`, then `P.part i = S`. -/
theorem part_eq_of_mem_parts {n : ℕ} (P : CoalitionPartition n) {S : Finset (Fin n)}
    (hS : S ∈ P.parts) {i : Fin n} (hi : i ∈ S) : P.part i = S :=
  P.part_eq_of_mem hS hi

/- Every `CoalitionPartition n` has finitely many states (injective into `Finset (Finset (Fin n))`). -/
noncomputable instance instFintypeCoalitionPartition (n : ℕ) : Fintype (CoalitionPartition n) :=
  Fintype.ofInjective Finpartition.parts fun _ _ h => Finpartition.ext h

/-- The discrete singleton partition `{{0}, ..., {n - 1}}` always exists. -/
def discretePartition (n : ℕ) : CoalitionPartition n := ⊥

/-- In `discretePartition n`, every player's part is the singleton `{i}`. -/
@[simp] theorem discretePartition_part (n : ℕ) (i : Fin n) :
    (discretePartition n).part i = {i} := by
  apply part_eq_of_mem_parts
  · exact Finpartition.mem_bot_iff.mpr ⟨i, Finset.mem_univ i, rfl⟩
  · exact Finset.mem_singleton_self i

/-- The grand coalition partition `{Finset.univ}` for `n > 0`. -/
def grandPartition {n : ℕ} (hn : 0 < n) : CoalitionPartition n :=
  Finpartition.indiscrete (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩).ne_empty

/-- In `grandPartition hn`, every player's part is `Finset.univ`. -/
@[simp] theorem grandPartition_part {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (grandPartition hn).part i = Finset.univ := by
  apply part_eq_of_mem_parts
  · simp [grandPartition]
  · exact Finset.mem_univ i

/-- Key function implementing a unilateral deviation of player `i` to target coalition `T`
(either `T ∈ P.parts` or `T = ∅`). -/
def moveKey {n : ℕ} (P : CoalitionPartition n) (i : Fin n) (T : Finset (Fin n))
    (j : Fin n) : Option (Finset (Fin n)) :=
  if j = i then (if T = ∅ then none else some T) else some (P.part j)

/-- Unilateral deviation operator: moves player `i` from `P.part i` to `T` (forming `insert i T`,
and leaving `(P.part i).erase i` behind if nonempty). -/
def movePlayer {n : ℕ} (P : CoalitionPartition n) (i : Fin n) (T : Finset (Fin n)) :
    CoalitionPartition n :=
  partitionOfFn (moveKey P i T)

/-- Helper: when `T ∈ P.parts ∨ T = ∅` and `T ≠ P.part i`, player `i` is not in `T`. -/
theorem not_mem_of_target_ne_part {n : ℕ} (P : CoalitionPartition n) {i : Fin n}
    {T : Finset (Fin n)} (hT : T ∈ P.parts ∨ T = ∅) (hne : T ≠ P.part i) : i ∉ T := by
  intro hi
  rcases hT with hTp | rfl
  · exact hne (part_eq_of_mem_parts P hTp hi).symm
  · exact Finset.notMem_empty i hi

/-- After `movePlayer P i T` (with `T ∈ P.parts ∨ T = ∅`, `T ≠ P.part i`), player `i`'s new part
is exactly `insert i T`. -/
theorem movePlayer_part_self {n : ℕ} (P : CoalitionPartition n) {i : Fin n}
    {T : Finset (Fin n)} (hT : T ∈ P.parts ∨ T = ∅) (hne : T ≠ P.part i) :
    (movePlayer P i T).part i = insert i T := by
  ext j
  simp only [movePlayer, mem_part_partitionOfFn, moveKey, ↓reduceIte, Finset.mem_insert]
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp only [hji, ↓reduceIte, false_or]
    rcases hT with hTp | rfl
    · have hneE : T ≠ ∅ := (P.nonempty_of_mem_parts hTp).ne_empty
      simp only [hneE, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; rw [h]; exact mem_part_self P j
      · intro hjT; exact (part_eq_of_mem_parts P hTp hjT).symm
    · simp

/-- After `movePlayer P i T`, every player `k ∈ T` has new part `insert i T`. -/
theorem movePlayer_part_mem_target {n : ℕ} (P : CoalitionPartition n) {i k : Fin n}
    {T : Finset (Fin n)} (hT : T ∈ P.parts ∨ T = ∅) (hne : T ≠ P.part i) (hk : k ∈ T) :
    (movePlayer P i T).part k = insert i T := by
  have hi_eq := movePlayer_part_self P hT hne
  have hk_in : k ∈ (movePlayer P i T).part i := hi_eq ▸ Finset.mem_insert_of_mem hk
  rw [(part_eq_iff_mem_part (movePlayer P i T) k i).mpr hk_in, hi_eq]

/-- After `movePlayer P i T`, every remaining member `k ∈ (P.part i).erase i` has new part
`(P.part i).erase i`. -/
theorem movePlayer_part_old {n : ℕ} (P : CoalitionPartition n) {i k : Fin n}
    {T : Finset (Fin n)} (_hT : T ∈ P.parts ∨ T = ∅) (hne : T ≠ P.part i)
    (hk : k ∈ (P.part i).erase i) :
    (movePlayer P i T).part k = (P.part i).erase i := by
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  have hkp : P.part k = P.part i := (part_eq_iff_mem_part P k i).mpr (Finset.mem_erase.mp hk).2
  ext j
  simp only [movePlayer, mem_part_partitionOfFn, moveKey, hki, ↓reduceIte, Finset.mem_erase]
  rcases eq_or_ne j i with rfl | hji
  · simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
    split_ifs with hTe
    · simp
    · simp only [Option.some.injEq]; exact fun h => hne (hkp.symm.trans h).symm
  · simp only [hji, ↓reduceIte, Option.some.injEq, hkp, ne_eq, not_false_eq_true, true_and]
    constructor
    · intro h; rw [h]; exact mem_part_self P j
    · intro hj; exact ((part_eq_iff_mem_part P j i).mpr hj).symm

/-- After `movePlayer P i T`, every player `k ∉ P.part i` and `k ∉ T` keeps its original part `P.part k`. -/
theorem movePlayer_part_other {n : ℕ} (P : CoalitionPartition n) {i k : Fin n}
    {T : Finset (Fin n)} (_hT : T ∈ P.parts ∨ T = ∅) (_hne : T ≠ P.part i)
    (hk1 : k ∉ P.part i) (hk2 : k ∉ T) :
    (movePlayer P i T).part k = P.part k := by
  have hki : k ≠ i := fun h => hk1 (h ▸ mem_part_self P i)
  have hkp_ne_T : P.part k ≠ T := fun h => hk2 (h ▸ mem_part_self P k)
  ext j
  simp only [movePlayer, mem_part_partitionOfFn, moveKey, hki, ↓reduceIte]
  rcases eq_or_ne j i with rfl | hji
  · simp only [↓reduceIte]
    constructor
    · intro h
      by_cases hTe : T = ∅
      · simp [hTe] at h
      · simp only [hTe, ↓reduceIte, Option.some.injEq] at h
        exact absurd h hkp_ne_T
    · intro hj_in
      have heq : P.part j = P.part k := (part_eq_iff_mem_part P j k).mpr hj_in
      exact absurd (heq ▸ mem_part_self P k) hk1
  · simp only [hji, ↓reduceIte, Option.some.injEq]
    constructor
    · intro h; rw [h]; exact mem_part_self P j
    · intro hj; exact ((part_eq_iff_mem_part P j k).mpr hj).symm

/-! ## Section 2: Stability Concepts and Strict Inclusion Lattice -/

/-- Individual Rationality (`IR`): every player weakly prefers its coalition to being alone. -/
def IsIR {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n) : Prop :=
  ∀ i : Fin n, G.weakPref i (P.part i) {i}

/-- Coalition `S` strongly blocks `P` (Core blocking): `S` is nonempty and every `i ∈ S` strictly
prefers `S` to `P.part i`. -/
def StronglyBlocks {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n)
    (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, G.strictPref i S (P.part i)

/-- Core stability (`Core`): no nonempty coalition strongly blocks `P`. -/
def IsCoreStable {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n) : Prop :=
  ∀ S : Finset (Fin n), ¬ StronglyBlocks G P S

/-- Coalition `S` weakly blocks `P` (Strict-Core blocking): `S` is nonempty, every `i ∈ S` weakly
prefers `S` to `P.part i`, and at least one `i ∈ S` strictly prefers `S` to `P.part i`. -/
def WeaklyBlocks {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n)
    (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ (∀ i ∈ S, G.weakPref i S (P.part i)) ∧ (∃ i ∈ S, G.strictPref i S (P.part i))

/-- Strict Core stability (`StrictCore`): no nonempty coalition weakly blocks `P`. -/
def IsStrictCoreStable {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n) : Prop :=
  ∀ S : Finset (Fin n), ¬ WeaklyBlocks G P S

/-- Nash stability (`NS`): no player `i` strictly prefers unilaterally moving to an existing
coalition `T ∈ P.parts` or to an empty coalition `T = ∅`. -/
def IsNashStable {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n) : Prop :=
  ∀ i : Fin n, ∀ T : Finset (Fin n),
    (T ∈ P.parts ∨ T = ∅) → ¬ G.strictPref i (insert i T) (P.part i)

/-- One strictly improving unilateral Nash-deviation step `P → P'`. -/
def NashStep {n : ℕ} (G : HedonicGame n) (P P' : CoalitionPartition n) : Prop :=
  ∃ (i : Fin n) (T : Finset (Fin n)),
    (T ∈ P.parts ∨ T = ∅) ∧ T ≠ P.part i ∧
    G.strictPref i (insert i T) (P.part i) ∧ P' = movePlayer P i T

/-- Individual stability (`IS`): no player `i` can strictly improve by moving to `T ∈ P.parts ∪ {∅}`
such that every existing member `j ∈ T` weakly prefers `insert i T` to `T`. -/
def IsIndividuallyStable {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n) : Prop :=
  ∀ i : Fin n, ∀ T : Finset (Fin n),
    (T ∈ P.parts ∨ T = ∅) →
    G.strictPref i (insert i T) (P.part i) →
    ∃ j ∈ T, G.strictPref j T (insert i T)

/-- Contractual individual stability (`CIS`): no player `i` can strictly improve by moving to
`T ∈ P.parts ∪ {∅}` without either some member of `T` strictly losing or some remaining member of
`(P.part i).erase i` strictly losing. -/
def IsCIS {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n) : Prop :=
  ∀ i : Fin n, ∀ T : Finset (Fin n),
    (T ∈ P.parts ∨ T = ∅) →
    G.strictPref i (insert i T) (P.part i) →
    (∃ j ∈ T, G.strictPref j T (insert i T)) ∨
    (∃ j ∈ (P.part i).erase i, G.strictPref j (P.part i) ((P.part i).erase i))

/-- **Inclusion 1 (`StrictCore ⊆ Core`):** every strict-core-stable partition is core-stable. -/
theorem isStrictCoreStable_imp_isCoreStable {n : ℕ} {G : HedonicGame n} {P : CoalitionPartition n}
    (h : IsStrictCoreStable G P) : IsCoreStable G P := by
  intro S ⟨hSne, hS⟩
  obtain ⟨i, hi⟩ := hSne
  exact h S ⟨⟨i, hi⟩, fun j hj => (hS j hj).1, ⟨i, hi, hS i hi⟩⟩

/-- **Inclusion 2 (`Core ⊆ IR`):** every core-stable partition is individually rational. -/
theorem isCoreStable_imp_isIR {n : ℕ} {G : HedonicGame n} {P : CoalitionPartition n}
    (h : IsCoreStable G P) : IsIR G P := by
  intro i
  rw [← G.not_strictPref_iff_weakPref]
  intro hst
  exact h {i} ⟨Finset.singleton_nonempty i, fun j hj => by
    rw [Finset.mem_singleton.mp hj]; exact hst⟩

/-- **Inclusion 3 (`NS ⊆ IS`):** every Nash-stable partition is individually stable. -/
theorem isNashStable_imp_isIndividuallyStable {n : ℕ} {G : HedonicGame n}
    {P : CoalitionPartition n} (h : IsNashStable G P) : IsIndividuallyStable G P :=
  fun i T hT hst => absurd hst (h i T hT)

/-- **Inclusion 4 (`IS ⊆ CIS`):** every individually stable partition is contractually individually
stable. -/
theorem isIndividuallyStable_imp_isCIS {n : ℕ} {G : HedonicGame n} {P : CoalitionPartition n}
    (h : IsIndividuallyStable G P) : IsCIS G P :=
  fun i T hT hst => Or.inl (h i T hT hst)

/-- **Inclusion 5 (`IS ⊆ IR`):** every individually stable partition is individually rational
(deviating to `T = ∅` has no receiving players to object). -/
theorem isIndividuallyStable_imp_isIR {n : ℕ} {G : HedonicGame n} {P : CoalitionPartition n}
    (h : IsIndividuallyStable G P) : IsIR G P := by
  intro i
  rw [← G.not_strictPref_iff_weakPref]
  intro hst
  obtain ⟨j, hj, _⟩ := h i ∅ (Or.inr rfl) (by simpa using hst)
  exact Finset.notMem_empty j hj

/-- **Inclusion 6 (`NS ⊆ IR`):** every Nash-stable partition is individually rational. -/
theorem isNashStable_imp_isIR {n : ℕ} {G : HedonicGame n} {P : CoalitionPartition n}
    (h : IsNashStable G P) : IsIR G P :=
  isIndividuallyStable_imp_isIR (isNashStable_imp_isIndividuallyStable h)

/-- **Complete Bogomolnaia–Jackson (2002) Inclusion Lattice (`bj02_stability_lattice_inclusions`):**
summarizes `StrictCore ⊆ Core ⊆ IR` and `NS ⊆ IS ⊆ CIS` together with `IS ⊆ IR`. -/
theorem bj02_stability_lattice_inclusions {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n) :
    (IsStrictCoreStable G P → IsCoreStable G P) ∧
    (IsCoreStable G P → IsIR G P) ∧
    (IsNashStable G P → IsIndividuallyStable G P) ∧
    (IsIndividuallyStable G P → IsCIS G P) ∧
    (IsIndividuallyStable G P → IsIR G P) ∧
    (IsNashStable G P → IsIR G P) :=
  ⟨isStrictCoreStable_imp_isCoreStable,
   isCoreStable_imp_isIR,
   isNashStable_imp_isIndividuallyStable,
   isIndividuallyStable_imp_isCIS,
   isIndividuallyStable_imp_isIR,
   isNashStable_imp_isIR⟩

/-! ## Section 3: Banerjee–Konishi–Sönmez (2001) Top-Coalition Property ⇒ Nonempty Core -/

/-- A nonempty subset `S ⊆ V` is a **top coalition of `V`** (Banerjee–Konishi–Sönmez 2001) if
every `i ∈ S` weakly prefers `S` to every coalition `T ⊆ V` containing `i`. -/
def IsTopCoalition {n : ℕ} (G : HedonicGame n) (V S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S ⊆ V ∧ ∀ i ∈ S, ∀ T : Finset (Fin n), T ⊆ V → i ∈ T → G.weakPref i S T

/-- A nonempty subset `S ⊆ V` is a **strict top coalition of `V`** if every `i ∈ S` strictly
prefers `S` to every *distinct* coalition `T ⊆ V` containing `i`. -/
def IsStrictTopCoalition {n : ℕ} (G : HedonicGame n) (V S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ S ⊆ V ∧ ∀ i ∈ S, ∀ T : Finset (Fin n), T ⊆ V → i ∈ T → T ≠ S → G.strictPref i S T

/-- The **Top-Coalition Property** (Banerjee–Konishi–Sönmez 2001, Definition 2): every nonempty
subset of players `V` admits a top coalition `S ⊆ V`. -/
def SatisfiesTopCoalition {n : ℕ} (G : HedonicGame n) : Prop :=
  ∀ V : Finset (Fin n), V.Nonempty → ∃ S : Finset (Fin n), IsTopCoalition G V S

/-- The **Strict Top-Coalition Property**: every nonempty subset `V` admits a strict top coalition. -/
def SatisfiesStrictTopCoalition {n : ℕ} (G : HedonicGame n) : Prop :=
  ∀ V : Finset (Fin n), V.Nonempty → ∃ S : Finset (Fin n), IsStrictTopCoalition G V S

/-- Every strict top coalition is in particular a top coalition. -/
theorem isStrictTopCoalition_imp_isTopCoalition {n : ℕ} {G : HedonicGame n}
    {V S : Finset (Fin n)} (h : IsStrictTopCoalition G V S) : IsTopCoalition G V S := by
  refine ⟨h.1, h.2.1, fun i hi T hTV hiT => ?_⟩
  by_cases hEq : T = S
  · subst hEq; exact G.pref_refl i T
  · exact (h.2.2 i hi T hTV hiT hEq).1

/-- Core stability restricted to a subset `V` of players for a `Finpartition V`. -/
def IsCoreStableOn {n : ℕ} (G : HedonicGame n) {V : Finset (Fin n)} (P : Finpartition V) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ⊆ V → ∃ i ∈ S, ¬ G.strictPref i S (P.part i)

/-- Strict-core stability restricted to a subset `V` of players for a `Finpartition V`. -/
def IsStrictCoreStableOn {n : ℕ} (G : HedonicGame n) {V : Finset (Fin n)}
    (P : Finpartition V) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ⊆ V →
    (∃ i ∈ S, ¬ G.weakPref i S (P.part i)) ∨ (∀ i ∈ S, ¬ G.strictPref i S (P.part i))

/-- Helper: extending a `Finpartition (V \ S)` by a disjoint nonempty subset `S ⊆ V` yields a
`Finpartition V` whose parts are `insert S Q.parts`. -/
def extendByTop {n : ℕ} {V S : Finset (Fin n)} (hSV : S ⊆ V) (hSne : S.Nonempty)
    (Q : Finpartition (V \ S)) : Finpartition V where
  parts := insert S Q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hA hB
    rcases hA with rfl | hAQ <;> rcases hB with rfl | hBQ
    · exact absurd rfl hAB
    · exact Finset.disjoint_left.mpr fun x hxA hxB =>
        (Finset.mem_sdiff.mp (Q.le hBQ hxB)).2 hxA
    · exact Finset.disjoint_left.mpr fun x hxA hxB =>
        (Finset.mem_sdiff.mp (Q.le hAQ hxA)).2 hxB
    · exact Q.disjoint hAQ hBQ hAB
  sup_parts := by
    rw [Finset.sup_insert, Q.sup_parts]
    ext x
    simp only [id_eq, Finset.sup_eq_union, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun hx => hSV hx) (fun hx => hx.1),
           fun hx => by by_cases hxS : x ∈ S; exact Or.inl hxS; exact Or.inr ⟨hx, hxS⟩⟩
  bot_notMem := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hSne.ne_empty.symm, Q.bot_notMem⟩

/-- For `i ∈ S`, `(extendByTop hSV hSne Q).part i = S`. -/
theorem extendByTop_part_of_mem {n : ℕ} {V S : Finset (Fin n)} (hSV : S ⊆ V) (hSne : S.Nonempty)
    (Q : Finpartition (V \ S)) {i : Fin n} (hi : i ∈ S) :
    (extendByTop hSV hSne Q).part i = S :=
  (extendByTop hSV hSne Q).part_eq_of_mem (Finset.mem_insert_self S Q.parts) hi

/-- For `i ∈ V \ S`, `(extendByTop hSV hSne Q).part i = Q.part i`. -/
theorem extendByTop_part_of_sdiff {n : ℕ} {V S : Finset (Fin n)} (hSV : S ⊆ V) (hSne : S.Nonempty)
    (Q : Finpartition (V \ S)) {i : Fin n} (hi : i ∈ V \ S) :
    (extendByTop hSV hSne Q).part i = Q.part i :=
  (extendByTop hSV hSne Q).part_eq_of_mem
    (Finset.mem_insert_of_mem (Q.part_mem.2 hi)) (Q.mem_part hi)

/-- Strong-induction engine for Banerjee–Konishi–Sönmez (2001): every subset `V` in a game with
the top-coalition property admits a core-stable partition `Finpartition V`. -/
theorem bks01_topCoalition_on {n : ℕ} (G : HedonicGame n) (htop : SatisfiesTopCoalition G) :
    ∀ k : ℕ, ∀ V : Finset (Fin n), V.card ≤ k → ∃ P : Finpartition V, IsCoreStableOn G P := by
  intro k
  induction k with
  | zero =>
    intro V hcard
    have hVe : V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hVe
    refine ⟨⊥, fun S hSne hSV => ?_⟩
    obtain ⟨i, hi⟩ := hSne
    exact absurd (hSV hi) (Finset.notMem_empty i)
  | succ k ih =>
    intro V hcard
    by_cases hVe : V = ∅
    · subst hVe
      refine ⟨⊥, fun S hSne hSV => ?_⟩
      obtain ⟨i, hi⟩ := hSne
      exact absurd (hSV hi) (Finset.notMem_empty i)
    · have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVe
      obtain ⟨S, hSne, hSV, hStop⟩ := htop V hVne
      have hcard_rem : (V \ S).card ≤ k := by
        have hlt : (V \ S).card < V.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSV]
          have hpos : 0 < S.card := hSne.card_pos
          have hle : S.card ≤ V.card := Finset.card_le_card hSV
          omega
        omega
      obtain ⟨Q, hQ⟩ := ih (V \ S) hcard_rem
      refine ⟨extendByTop hSV hSne Q, fun T hTne hTV => ?_⟩
      by_cases hdisj : Disjoint T S
      · have hTsub : T ⊆ V \ S := fun x hx =>
          Finset.mem_sdiff.mpr ⟨hTV hx, Finset.disjoint_left.mp hdisj hx⟩
        obtain ⟨i, hiT, hnot⟩ := hQ T hTne hTsub
        refine ⟨i, hiT, ?_⟩
        rw [extendByTop_part_of_sdiff hSV hSne Q (hTsub hiT)]
        exact hnot
      · rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨i, hiT, hiS⟩ := hdisj
        refine ⟨i, hiT, ?_⟩
        rw [extendByTop_part_of_mem hSV hSne Q hiS, G.not_strictPref_iff_weakPref]
        exact hStop i hiS T hTV hiT

/-- **Banerjee–Konishi–Sönmez (2001) Flagship Theorem (`bks01_topCoalition_implies_nonempty_core`):**
Every finite hedonic game satisfying the top-coalition property (`SatisfiesTopCoalition G`) admits
a core-stable coalition partition (`*Social Choice and Welfare* 18(1):135–153, 2001`,
`doi:10.1007/s003550000067`). -/
theorem bks01_topCoalition_implies_nonempty_core {n : ℕ} (G : HedonicGame n)
    (htop : SatisfiesTopCoalition G) : ∃ P : CoalitionPartition n, IsCoreStable G P := by
  obtain ⟨P, hP⟩ := bks01_topCoalition_on G htop n Finset.univ (by simp)
  refine ⟨P, fun S ⟨hSne, hS⟩ => ?_⟩
  obtain ⟨i, hiS, hnot⟩ := hP S hSne (Finset.subset_univ S)
  exact hnot (hS i hiS)

/-- Strong-induction engine for the Strict Top-Coalition Property: builds a strict-core-stable
partition on `V` and proves it is the **unique** core-stable partition on `V`. -/
theorem bks01_strictTopCoalition_on {n : ℕ} (G : HedonicGame n)
    (htop : SatisfiesStrictTopCoalition G) :
    ∀ k : ℕ, ∀ V : Finset (Fin n), V.card ≤ k →
      ∃ P : Finpartition V, IsStrictCoreStableOn G P ∧
        ∀ P' : Finpartition V, IsCoreStableOn G P' → P' = P := by
  intro k
  induction k with
  | zero =>
    intro V hcard
    have hVe : V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hVe
    refine ⟨⊥, fun S hSne hSV => ?_, fun P' _ => by
      ext A
      simp only [Finpartition.parts_bot, Finset.map_empty, Finset.notMem_empty, iff_false]
      intro hA
      obtain ⟨x, hx⟩ := P'.nonempty_of_mem_parts hA
      exact Finset.notMem_empty x (P'.le hA hx)⟩
    obtain ⟨i, hi⟩ := hSne
    exact absurd (hSV hi) (Finset.notMem_empty i)
  | succ k ih =>
    intro V hcard
    by_cases hVe : V = ∅
    · subst hVe
      refine ⟨⊥, fun S hSne hSV => ?_, fun P' _ => by
        ext A
        simp only [Finpartition.parts_bot, Finset.map_empty, Finset.notMem_empty, iff_false]
        intro hA
        obtain ⟨x, hx⟩ := P'.nonempty_of_mem_parts hA
        exact Finset.notMem_empty x (P'.le hA hx)⟩
      obtain ⟨i, hi⟩ := hSne
      exact absurd (hSV hi) (Finset.notMem_empty i)
    · have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hVe
      obtain ⟨S, hSne, hSV, hStop⟩ := htop V hVne
      have hcard_rem : (V \ S).card ≤ k := by
        have hlt : (V \ S).card < V.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSV]
          have hpos : 0 < S.card := hSne.card_pos
          have hle : S.card ≤ V.card := Finset.card_le_card hSV
          omega
        omega
      obtain ⟨Q, hQsc, hQuniq⟩ := ih (V \ S) hcard_rem
      refine ⟨extendByTop hSV hSne Q, ?_, ?_⟩
      · -- Strict-core stability on `V`
        intro T hTne hTV
        by_cases hdisj : Disjoint T S
        · have hTsub : T ⊆ V \ S := fun x hx =>
            Finset.mem_sdiff.mpr ⟨hTV hx, Finset.disjoint_left.mp hdisj hx⟩
          rcases hQsc T hTne hTsub with ⟨i, hiT, hnw⟩ | hall
          · left; refine ⟨i, hiT, ?_⟩
            rw [extendByTop_part_of_sdiff hSV hSne Q (hTsub hiT)]; exact hnw
          · right; intro i hiT
            rw [extendByTop_part_of_sdiff hSV hSne Q (hTsub hiT)]; exact hall i hiT
        · rw [Finset.not_disjoint_iff] at hdisj
          obtain ⟨i, hiT, hiS⟩ := hdisj
          by_cases hEq : T = S
          · subst hEq
            right; intro j hjS
            rw [extendByTop_part_of_mem hSV hSne Q hjS]
            exact G.strictPref_irrefl j T
          · left; refine ⟨i, hiT, ?_⟩
            rw [extendByTop_part_of_mem hSV hSne Q hiS]
            exact (hStop i hiS T hTV hiT hEq).2
      · -- Uniqueness among all core-stable partitions on `V`
        intro P' hP'
        -- Step 1: `S ∈ P'.parts`
        have hSmem : S ∈ P'.parts := by
          obtain ⟨i, hiS, hnot⟩ := hP' S hSne hSV
          by_cases hEq : P'.part i = S
          · rw [← hEq]; exact P'.part_mem.2 (hSV hiS)
          · have hsub : P'.part i ⊆ V := P'.le (P'.part_mem.2 (hSV hiS))
            have himem : i ∈ P'.part i := P'.mem_part (hSV hiS)
            exact absurd (hStop i hiS (P'.part i) hsub himem hEq) hnot
        -- Step 2: Rest of `P'.parts.erase S` forms a core-stable `Finpartition (V \ S)`
        let Q' : Finpartition (V \ S) :=
          P'.ofSubset (Finset.erase_subset S P'.parts) (by
            ext x
            simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
            constructor
            · rintro ⟨A, ⟨hAne, hAp⟩, hxA⟩
              refine ⟨P'.le hAp hxA, fun hxS => ?_⟩
              exact Finset.disjoint_left.mp (P'.disjoint hAp hSmem hAne) hxA hxS
            · rintro ⟨hxV, hxnotS⟩
              obtain ⟨A, hAp, hxA⟩ := P'.exists_mem hxV
              exact ⟨A, ⟨fun h => hxnotS (h ▸ hxA), hAp⟩, hxA⟩)
        have hQ'core : IsCoreStableOn G Q' := by
          intro T hTne hTsub
          have hTV : T ⊆ V := Finset.Subset.trans hTsub Finset.sdiff_subset
          obtain ⟨i, hiT, hnot⟩ := hP' T hTne hTV
          refine ⟨i, hiT, ?_⟩
          have hiS : i ∉ S := (Finset.mem_sdiff.mp (hTsub hiT)).2
          have hpart_ne : P'.part i ≠ S := fun h => hiS (h ▸ P'.mem_part (hTV hiT))
          have hpart_eq : Q'.part i = P'.part i :=
            Q'.part_eq_of_mem (Finset.mem_erase.mpr ⟨hpart_ne, P'.part_mem.2 (hTV hiT)⟩)
              (P'.mem_part (hTV hiT))
          rw [hpart_eq]; exact hnot
        have hQ'eq : Q' = Q := hQuniq Q' hQ'core
        ext A
        simp only [extendByTop, Finset.mem_insert]
        rw [← hQ'eq]
        simp only [Q', Finpartition.ofSubset_parts, Finset.mem_erase]
        constructor
        · intro hA
          by_cases hEq : A = S
          · exact Or.inl hEq
          · exact Or.inr ⟨hEq, hA⟩
        · rintro (rfl | ⟨_, hA⟩)
          · exact hSmem
          · exact hA

/-- **Banerjee–Konishi–Sönmez (2001) Strict Top-Coalition Theorem
(`bks01_strictTopCoalition_implies_unique_strictCore`):**
If `G` satisfies the strict top-coalition property, then `G` has a nonempty strict core and a
**unique** core-stable (and strict-core-stable) partition. -/
theorem bks01_strictTopCoalition_implies_unique_strictCore {n : ℕ} (G : HedonicGame n)
    (htop : SatisfiesStrictTopCoalition G) :
    ∃ P : CoalitionPartition n, IsStrictCoreStable G P ∧
      ∀ P' : CoalitionPartition n, IsCoreStable G P' → P' = P := by
  obtain ⟨P, hPsc, hPuniq⟩ := bks01_strictTopCoalition_on G htop n Finset.univ (by simp)
  refine ⟨P, fun S ⟨hSne, hSw, ⟨i, hiS, hSst⟩⟩ => ?_, fun P' hP' => ?_⟩
  · rcases hPsc S hSne (Finset.subset_univ S) with ⟨j, hjS, hnw⟩ | hall
    · exact hnw (hSw j hjS)
    · exact hall i hiS hSst
  · exact hPuniq P' fun S hSne _ => by
      by_contra hall
      push Not at hall
      exact hP' S ⟨hSne, hall⟩

/-! ## Section 4: Additively Separable Hedonic Games & Bogomolnaia–Jackson (2002) Exact Potential -/

/-- An Additively Separable Hedonic Game (ASHG) on `n` players with integer edge valuations
`val i j : ℤ` normalized by `val i i = 0`. -/
structure ASHG (n : ℕ) where
  /- Valuation `v(i, j)` that player `i` assigns to player `j`. -/
  val : Fin n → Fin n → ℤ
  /- Self-valuation is normalized to zero (`v(i, i) = 0`). -/
  val_self : ∀ i : Fin n, val i i = 0

namespace ASHG

/-- Additive utility `u_i(S) = ∑ j ∈ S, v(i, j)` of player `i` in coalition `S`. -/
def util {n : ℕ} (G : ASHG n) (i : Fin n) (S : Finset (Fin n)) : ℤ :=
  ∑ j ∈ S, G.val i j

/-- Since `v(i, i) = 0`, `u_i(S.erase i) = u_i(S)`. -/
@[simp] theorem util_erase_self {n : ℕ} (G : ASHG n) (i : Fin n) (S : Finset (Fin n)) :
    G.util i (S.erase i) = G.util i S := by
  unfold util
  by_cases hi : i ∈ S
  · have h := Finset.add_sum_erase S (fun j => G.val i j) hi
    rw [G.val_self i, zero_add] at h
    exact h
  · rw [Finset.erase_eq_of_notMem hi]

/-- Utility in a singleton `{i}` is `0`. -/
@[simp] theorem util_singleton {n : ℕ} (G : ASHG n) (i : Fin n) : G.util i {i} = 0 := by
  simp [util, G.val_self]

/-- Utility of inserting `j ∉ S` into `S`. -/
theorem util_insert {n : ℕ} (G : ASHG n) (i j : Fin n) {S : Finset (Fin n)} (hj : j ∉ S) :
    G.util i (insert j S) = G.val i j + G.util i S :=
  Finset.sum_insert hj

/-- Utility of erasing `j ∈ S` from `S`. -/
theorem util_erase_add {n : ℕ} (G : ASHG n) (i j : Fin n) {S : Finset (Fin n)} (hj : j ∈ S) :
    G.val i j + G.util i (S.erase j) = G.util i S :=
  Finset.add_sum_erase S (fun k => G.val i k) hj

/-- Converts an `ASHG n` into a `HedonicGame n` via `S ⪰_i T ↔ u_i(S) ≥ u_i(T)`. -/
def toHedonicGame {n : ℕ} (G : ASHG n) : HedonicGame n where
  weakPref i S T := G.util i T ≤ G.util i S
  pref_refl _ _ := le_rfl
  pref_trans _ _ _ _ h1 h2 := le_trans h2 h1
  pref_total i S T := le_total (G.util i T) (G.util i S)

/-- Strict preference in `G.toHedonicGame` is exact strict integer inequality `u_i(T) < u_i(S)`. -/
@[simp] theorem strictPref_iff {n : ℕ} (G : ASHG n) (i : Fin n) (S T : Finset (Fin n)) :
    G.toHedonicGame.strictPref i S T ↔ G.util i T < G.util i S := by
  simp only [HedonicGame.strictPref, toHedonicGame, not_le]
  exact ⟨fun h => h.2, fun h => ⟨le_of_lt h, h⟩⟩

/-- Weak preference in `G.toHedonicGame` is `u_i(T) ≤ u_i(S)`. -/
@[simp] theorem weakPref_iff {n : ℕ} (G : ASHG n) (i : Fin n) (S T : Finset (Fin n)) :
    G.toHedonicGame.weakPref i S T ↔ G.util i T ≤ G.util i S := Iff.rfl

/-- Symmetry condition for an ASHG: `v(i, j) = v(j, i)` for all players `i, j`. -/
def IsSymmetric {n : ℕ} (G : ASHG n) : Prop :=
  ∀ i j : Fin n, G.val i j = G.val j i

/-- Integer double-potential `Φ₂(P) = ∑ i, u_i(P.part i) : ℤ` (twice the Bogomolnaia–Jackson
potential `Φ(P) = ½ ∑ u_i`). -/
def doublePotential {n : ℕ} (G : ASHG n) (P : CoalitionPartition n) : ℤ :=
  ∑ i : Fin n, G.util i (P.part i)

/-- Exact Bogomolnaia–Jackson (2002) potential `Φ(P) = (1 / 2 : ℚ) * ∑ i, u_i(P.part i)`. -/
def exactPotential {n : ℕ} (G : ASHG n) (P : CoalitionPartition n) : ℚ :=
  (1 / 2 : ℚ) * (G.doublePotential P : ℚ)

/-- **Bogomolnaia–Jackson (2002) Integer Double-Potential Identity
(`bj02_symmetric_ashg_doublePotential_move`):**
In any symmetric ASHG, when player `i` unilaterally moves from `P.part i` to `T ∈ P.parts ∪ {∅}`
(`T ≠ P.part i`), the integer double-potential changes by exact `2 * (u_i(insert i T) - u_i(P.part i))`. -/
theorem bj02_symmetric_ashg_doublePotential_move {n : ℕ} (G : ASHG n) (hsym : G.IsSymmetric)
    (P : CoalitionPartition n) {i : Fin n} {T : Finset (Fin n)}
    (hT : T ∈ P.parts ∨ T = ∅) (hne : T ≠ P.part i) :
    G.doublePotential (movePlayer P i T) - G.doublePotential P =
      2 * (G.util i (insert i T) - G.util i (P.part i)) := by
  have hi_not_T : i ∉ T := not_mem_of_target_ne_part P hT hne
  have hdisj_AT : Disjoint (P.part i) T := by
    rcases hT with hTp | rfl
    · exact P.disjoint (part_mem_parts P i) hTp hne.symm
    · exact Finset.disjoint_empty_right _
  -- Rewrite difference as sum over `k : Fin n` of individual utility changes
  have hsum_diff :
      G.doublePotential (movePlayer P i T) - G.doublePotential P =
        ∑ k : Fin n, (G.util k ((movePlayer P i T).part k) - G.util k (P.part k)) := by
    unfold doublePotential
    rw [← Finset.sum_sub_distrib]
  rw [hsum_diff]
  -- Partition `Finset.univ` into `{i}`, `T`, `(P.part i).erase i`, and the rest
  have hpoint : ∀ k : Fin n,
      G.util k ((movePlayer P i T).part k) - G.util k (P.part k) =
        (if k = i then G.util i (insert i T) - G.util i (P.part i) else 0) +
        (if k ∈ T then G.val k i else 0) +
        (if k ∈ (P.part i).erase i then -G.val k i else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki
      rw [movePlayer_part_self P hT hne]
      simp [hi_not_T]
    · by_cases hkT : k ∈ T
      · have hk_not_old : k ∉ (P.part i).erase i := fun h =>
          Finset.disjoint_left.mp hdisj_AT (Finset.mem_erase.mp h).2 hkT
        have hpartk : P.part k = T := by
          rcases hT with hTp | rfl
          · exact part_eq_of_mem_parts P hTp hkT
          · exact absurd hkT (Finset.notMem_empty k)
        rw [movePlayer_part_mem_target P hT hne hkT, hpartk, G.util_insert k i hi_not_T]
        simp [hki, hkT, hk_not_old]
      · by_cases hkOld : k ∈ (P.part i).erase i
        · have hpartk : P.part k = P.part i :=
            (part_eq_iff_mem_part P k i).mpr (Finset.mem_erase.mp hkOld).2
          rw [movePlayer_part_old P hT hne hkOld, hpartk]
          have hsub := G.util_erase_add k i (mem_part_self P i)
          simp only [hki, hkT, hkOld, ↓reduceIte, zero_add]
          linarith
        · have hk_not_part : k ∉ P.part i := fun h => hkOld (Finset.mem_erase.mpr ⟨hki, h⟩)
          rw [movePlayer_part_other P hT hne hk_not_part hkT]
          simp [hki, hkT, hkOld]
  simp_rw [hpoint, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin n, if k = i then G.util i (insert i T) - G.util i (P.part i) else 0) =
      G.util i (insert i T) - G.util i (P.part i) := by
    simp
  have h2 : (∑ k : Fin n, if k ∈ T then G.val k i else 0) = G.util i (insert i T) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [G.util_insert i i hi_not_T, G.val_self i, zero_add]
    unfold util
    exact Finset.sum_congr rfl fun k _ => hsym k i
  have h3 : (∑ k : Fin n, if k ∈ (P.part i).erase i then -G.val k i else 0) =
      -G.util i (P.part i) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_neg_distrib]
    rw [← G.util_erase_self i (P.part i)]
    unfold util
    congr 1
    exact Finset.sum_congr rfl fun k _ => hsym k i
  rw [h1, h2, h3]
  ring

/-- **Bogomolnaia–Jackson (2002) Exact Potential Theorem
(`bj02_symmetric_ashg_exact_potential_move`, *GEB* 38(2):201–230, `doi:10.1006/game.2001.0877`):**
For every symmetric ASHG `G`, `Φ(P) = (1 / 2) ∑ i, u_i(P.part i)` is an **exact** potential
function for unilateral Nash deviations: `Φ(movePlayer P i T) - Φ(P) = u_i(insert i T) - u_i(P.part i)`. -/
theorem bj02_symmetric_ashg_exact_potential_move {n : ℕ} (G : ASHG n) (hsym : G.IsSymmetric)
    (P : CoalitionPartition n) {i : Fin n} {T : Finset (Fin n)}
    (hT : T ∈ P.parts ∨ T = ∅) (hne : T ≠ P.part i) :
    G.exactPotential (movePlayer P i T) - G.exactPotential P =
      ((G.util i (insert i T) - G.util i (P.part i) : ℤ) : ℚ) := by
  unfold exactPotential
  have h2 := bj02_symmetric_ashg_doublePotential_move G hsym P hT hne
  have h2q : ((G.doublePotential (movePlayer P i T) : ℚ) - (G.doublePotential P : ℚ)) =
      2 * ((G.util i (insert i T) - G.util i (P.part i) : ℤ) : ℚ) := by
    exact_mod_cast h2
  linarith

/-- **Finite Improvement Property (`bj02_symmetric_ashg_fip`):**
In any symmetric ASHG, every strictly improving Nash-deviation step strictly increases
`doublePotential`, hence there is no infinite (and in particular no cyclic) Nash-improvement path. -/
theorem bj02_symmetric_ashg_fip {n : ℕ} (G : ASHG n) (hsym : G.IsSymmetric) :
    (∀ P P' : CoalitionPartition n, NashStep G.toHedonicGame P P' →
      G.doublePotential P < G.doublePotential P') ∧
    ¬ ∃ (seq : ℕ → CoalitionPartition n),
        ∀ t : ℕ, NashStep G.toHedonicGame (seq t) (seq (t + 1)) := by
  have hstep : ∀ P P' : CoalitionPartition n, NashStep G.toHedonicGame P P' →
      G.doublePotential P < G.doublePotential P' := by
    rintro P P' ⟨i, T, hT, hne, hst, rfl⟩
    have hlt : G.util i (P.part i) < G.util i (insert i T) := (G.strictPref_iff i _ _).mp hst
    have hdiff := bj02_symmetric_ashg_doublePotential_move G hsym P hT hne
    omega
  refine ⟨hstep, ?_⟩
  rintro ⟨seq, hseq⟩
  -- Strictly increasing sequence in a finite type is impossible by pigeonhole
  have hmono : ∀ a b : ℕ, a < b → G.doublePotential (seq a) < G.doublePotential (seq b) := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hEq : a = b
      · subst hEq; exact hstep _ _ (hseq a)
      · exact lt_trans (ih (by omega)) (hstep _ _ (hseq b))
  have hinj : Function.Injective seq := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hmono a b hlt) (congrArg G.doublePotential hab)
    · exact ne_of_lt (hmono b a hgt) (congrArg G.doublePotential hab.symm)
  have hcard := Fintype.card_le_of_injective
    (fun k : Fin (Fintype.card (CoalitionPartition n) + 1) => seq k.1)
    (fun a b h => Fin.ext (hinj h))
  rw [Fintype.card_fin] at hcard
  omega

/-- **Bogomolnaia–Jackson (2002) Nash-Stability Existence (`bj02_symmetric_ashg_has_nash_stable`):**
Every symmetric ASHG admits a Nash-stable partition (any maximizer of `doublePotential`), and
therefore also an individually stable and contractually individually stable partition. -/
theorem bj02_symmetric_ashg_has_nash_stable {n : ℕ} (G : ASHG n) (hsym : G.IsSymmetric) :
    ∃ P : CoalitionPartition n,
      IsNashStable G.toHedonicGame P ∧
      IsIndividuallyStable G.toHedonicGame P ∧
      IsCIS G.toHedonicGame P := by
  have hne : (Finset.univ : Finset (CoalitionPartition n)).Nonempty :=
    ⟨discretePartition n, Finset.mem_univ _⟩
  obtain ⟨P, _, hPmax⟩ := Finset.exists_max_image Finset.univ G.doublePotential hne
  have hNS : IsNashStable G.toHedonicGame P := by
    intro i T hT hst
    by_cases hEq : T = P.part i
    · subst hEq
      have hins : insert i (P.part i) = P.part i := Finset.insert_eq_of_mem (mem_part_self P i)
      rw [hins] at hst
      exact G.toHedonicGame.strictPref_irrefl i _ hst
    · have hlt : G.doublePotential P < G.doublePotential (movePlayer P i T) :=
        (bj02_symmetric_ashg_fip G hsym).1 P (movePlayer P i T) ⟨i, T, hT, hEq, hst, rfl⟩
      exact not_lt_of_ge (hPmax (movePlayer P i T) (Finset.mem_univ _)) hlt
  exact ⟨P, hNS, isNashStable_imp_isIndividuallyStable hNS,
    isIndividuallyStable_imp_isCIS (isNashStable_imp_isIndividuallyStable hNS)⟩

/-- **Nonnegative-Weight Triviality (Signed-Weight Necessity Anchor):**
In any ASHG with nonnegative weights (`∀ i j, 0 ≤ G.val i j`), the grand coalition `grandPartition`
is immediately both Nash-stable and Core-stable (and Strict-Core-stable) in `O(1)` time without
search; hence negative edge weights are strictly necessary for non-triviality and `PLS`-hardness. -/
theorem nonneg_ashg_grandCoalition_stable {n : ℕ} (hn : 0 < n) (G : ASHG n)
    (hnn : ∀ i j : Fin n, 0 ≤ G.val i j) :
    IsNashStable G.toHedonicGame (grandPartition hn) ∧
    IsCoreStable G.toHedonicGame (grandPartition hn) ∧
    IsStrictCoreStable G.toHedonicGame (grandPartition hn) := by
  have hle : ∀ i : Fin n, ∀ S : Finset (Fin n), G.util i S ≤ G.util i Finset.univ := by
    intro i S
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ => hnn i j
  have hNS : IsNashStable G.toHedonicGame (grandPartition hn) := by
    intro i T _ hst
    rw [grandPartition_part, G.strictPref_iff] at hst
    exact not_lt_of_ge (hle i (insert i T)) hst
  have hSC : IsStrictCoreStable G.toHedonicGame (grandPartition hn) := by
    rintro S ⟨_, _, ⟨i, _, hst⟩⟩
    rw [grandPartition_part, G.strictPref_iff] at hst
    exact not_lt_of_ge (hle i S) hst
  exact ⟨hNS, isStrictCoreStable_imp_isCoreStable hSC, hSC⟩

end ASHG

/-! ## Section 5: Sharpness Counterexamples, Core-vs.-Nash Incomparability, & `C₅` Empty-Core Gadget -/

/-- Auxiliary 2-player game separating `StrictCore ⊂ Core`: player `0` strictly prefers `{0, 1}`
over `{0}`, while player `1` is indifferent (`0`). Partition `{{0}, {1}}` is in `Core` but not
in `StrictCore`. -/
def strictCoreGapASHG : ASHG 2 where
  val i j := if i.1 = 0 ∧ j.1 = 1 then 1 else 0
  val_self i := by fin_cases i <;> rfl

/-- **Strict Inclusion `StrictCore ⊂ Core`:** on `strictCoreGapASHG`, the singleton partition is
Core-stable yet NOT Strict-Core-stable (weakly blocked by `{0, 1}`). -/
theorem strictCore_strictSubset_core :
    IsCoreStable strictCoreGapASHG.toHedonicGame (discretePartition 2) ∧
    ¬ IsStrictCoreStable strictCoreGapASHG.toHedonicGame (discretePartition 2) := by
  constructor
  · rintro S ⟨⟨i, hiS⟩, hS⟩
    have h1 : (1 : Fin 2) ∈ S := by
      have hst := (strictCoreGapASHG.strictPref_iff i S _).mp (hS i hiS)
      rw [discretePartition_part, strictCoreGapASHG.util_singleton] at hst
      fin_cases i
      · change 0 < strictCoreGapASHG.util 0 S at hst
        by_contra hnot
        have h0 : strictCoreGapASHG.util 0 S = 0 := by
          unfold ASHG.util strictCoreGapASHG
          exact Finset.sum_eq_zero fun j hj => by
            fin_cases j
            · rfl
            · exact absurd hj hnot
        omega
      · change 0 < strictCoreGapASHG.util 1 S at hst
        have h0 : strictCoreGapASHG.util 1 S = 0 := by
          unfold ASHG.util strictCoreGapASHG
          exact Finset.sum_eq_zero fun j _ => by fin_cases j <;> rfl
        omega
    have hst1 := (strictCoreGapASHG.strictPref_iff 1 S _).mp (hS 1 h1)
    rw [discretePartition_part, strictCoreGapASHG.util_singleton] at hst1
    have h0 : strictCoreGapASHG.util 1 S = 0 := by
      unfold ASHG.util strictCoreGapASHG
      exact Finset.sum_eq_zero fun j _ => by fin_cases j <;> rfl
    omega
  · intro hSC
    refine hSC Finset.univ ⟨⟨0, Finset.mem_univ 0⟩, ?_, ⟨0, Finset.mem_univ 0, ?_⟩⟩
    · intro j _
      rw [discretePartition_part, strictCoreGapASHG.weakPref_iff, strictCoreGapASHG.util_singleton]
      fin_cases j <;> decide
    · rw [discretePartition_part, strictCoreGapASHG.strictPref_iff, strictCoreGapASHG.util_singleton]
      decide

/-- Auxiliary 2-player game separating `NS ⊂ IS`: player `0` likes `1` (`+1`), while player `1`
dislikes `0` (`-1`). Partition `{{0}, {1}}` is Individually Stable yet NOT Nash-stable. -/
def nsVsIsASHG : ASHG 2 where
  val i j := if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0
  val_self i := by fin_cases i <;> rfl

/-- **Strict Inclusion `NS ⊂ IS`:** on `nsVsIsASHG`, `discretePartition 2` is Individually Stable
yet NOT Nash-stable (`0` wants to join `{1}`, but `1` objects). -/
theorem ns_strictSubset_is :
    IsIndividuallyStable nsVsIsASHG.toHedonicGame (discretePartition 2) ∧
    ¬ IsNashStable nsVsIsASHG.toHedonicGame (discretePartition 2) := by
  constructor
  · intro i T hT hst
    rw [discretePartition_part, nsVsIsASHG.strictPref_iff, nsVsIsASHG.util_singleton] at hst
    fin_cases i
    · change 0 < nsVsIsASHG.util 0 (insert 0 T) at hst
      have h1T : (1 : Fin 2) ∈ T := by
        by_contra hnot
        have hu : nsVsIsASHG.util 0 (insert 0 T) = 0 := by
          unfold ASHG.util nsVsIsASHG
          exact Finset.sum_eq_zero fun j hj => by
            fin_cases j
            · rfl
            · rcases Finset.mem_insert.mp hj with h | h
              · cases h
              · exact absurd h hnot
        omega
      refine ⟨1, h1T, ?_⟩
      rw [nsVsIsASHG.strictPref_iff]
      rcases hT with hTp | rfl
      · obtain ⟨a, _, ha⟩ := Finpartition.mem_bot_iff.mp hTp
        subst ha
        have ha1 : a = 1 := (Finset.mem_singleton.mp h1T).symm
        subst ha1; decide
      · exact absurd h1T (Finset.notMem_empty 1)
    · change 0 < nsVsIsASHG.util 1 (insert 1 T) at hst
      have hu : nsVsIsASHG.util 1 (insert 1 T) ≤ 0 := by
        unfold ASHG.util nsVsIsASHG
        exact Finset.sum_nonpos fun j _ => by fin_cases j <;> decide
      omega
  · intro hNS
    have hT : ({(1 : Fin 2)} : Finset (Fin 2)) ∈ (discretePartition 2).parts :=
      Finpartition.mem_bot_iff.mpr ⟨1, Finset.mem_univ 1, rfl⟩
    refine hNS 0 {1} (Or.inl hT) ?_
    rw [discretePartition_part, nsVsIsASHG.strictPref_iff, nsVsIsASHG.util_singleton]
    decide

/-- Auxiliary 2-player game separating `IS ⊂ CIS`: player `0` dislikes `1` (`-1`), while player `1`
likes `0` (`+1`). The grand coalition `{0, 1}` is CIS (`1` blocks `0`'s exit) yet NOT IS (`0`
wants to become a singleton). -/
def isVsCisASHG : ASHG 2 where
  val i j := if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then 1 else 0
  val_self i := by fin_cases i <;> rfl

/-- **Strict Inclusion `IS ⊂ CIS`:** on `isVsCisASHG`, `grandPartition` is Contractually
Individually Stable yet NOT Individually Stable (nor even Individually Rational). -/
theorem is_strictSubset_cis :
    IsCIS isVsCisASHG.toHedonicGame (grandPartition (by omega : 0 < 2)) ∧
    ¬ IsIndividuallyStable isVsCisASHG.toHedonicGame (grandPartition (by omega : 0 < 2)) := by
  constructor
  · intro i T _ hst
    rw [grandPartition_part, isVsCisASHG.strictPref_iff] at hst
    fin_cases i
    · right
      refine ⟨1, by decide, ?_⟩
      rw [grandPartition_part, isVsCisASHG.strictPref_iff]
      decide
    · change isVsCisASHG.util 1 Finset.univ < isVsCisASHG.util 1 (insert 1 T) at hst
      have hle : isVsCisASHG.util 1 (insert 1 T) ≤ isVsCisASHG.util 1 Finset.univ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => by
          fin_cases j <;> decide
      omega
  · intro hIS
    have hIR := isIndividuallyStable_imp_isIR hIS 0
    rw [grandPartition_part, isVsCisASHG.weakPref_iff, isVsCisASHG.util_singleton] at hIR
    have hv : isVsCisASHG.util 0 Finset.univ = -1 := by decide
    omega

/-! ### 3-Player Asymmetric ASHG Nash-Improvement Cycle (`Bogomolnaia–Jackson 2002`) -/

/-- Explicit 3-player asymmetric ASHG with `v(i, i + 1 mod 3) = +1` and `v(i, i - 1 mod 3) = -2`:
admits a 3-step Nash-improvement cycle and **zero** Nash-stable partitions. -/
def asymCycle3ASHG : ASHG 3 where
  val i j :=
    if (i.1 + 1) % 3 = j.1 then 1
    else if (j.1 + 1) % 3 = i.1 then -2
    else 0
  val_self i := by fin_cases i <;> rfl

/-- Helper partition of `Fin 3` pairing `a, b` and leaving `c` as singleton (`f(c) = true`, else `false`). -/
def pairSing3 (c : Fin 3) : CoalitionPartition 3 :=
  partitionOfFn (fun x : Fin 3 => decide (x = c))

/-- **Bogomolnaia–Jackson (2002) Asymmetric Counterexample
(`bj02_asymmetric_3player_nash_cycle_and_no_ns`):**
1. `asymCycle3ASHG` exhibits an explicit 3-step cyclic Nash-improvement loop
   `{{0, 1}, {2}} → {{0}, {1, 2}} → {{0, 2}, {1}} → {{0, 1}, {2}}`;
2. `asymCycle3ASHG` admits **no** Nash-stable partition at all, proving symmetry is essential for
   Bogomolnaia–Jackson's potential theorem. -/
theorem bj02_asymmetric_3player_nash_cycle_and_no_ns :
    (NashStep asymCycle3ASHG.toHedonicGame (pairSing3 2) (pairSing3 0) ∧
     NashStep asymCycle3ASHG.toHedonicGame (pairSing3 0) (pairSing3 1) ∧
     NashStep asymCycle3ASHG.toHedonicGame (pairSing3 1) (pairSing3 2)) ∧
    ¬ ∃ P : CoalitionPartition 3, IsNashStable asymCycle3ASHG.toHedonicGame P := by
  have hpart : ∀ c x : Fin 3, (pairSing3 c).part x = if x = c then {c} else Finset.univ.erase c := by
    intro c x; ext y
    simp only [pairSing3, mem_part_partitionOfFn]
    fin_cases c <;> fin_cases x <;> fin_cases y <;> decide
  have hstep_cyc : ∀ (c i next : Fin 3),
      (c = 2 ∧ i = 1 ∧ next = 0) ∨ (c = 0 ∧ i = 2 ∧ next = 1) ∨ (c = 1 ∧ i = 0 ∧ next = 2) →
      NashStep asymCycle3ASHG.toHedonicGame (pairSing3 c) (pairSing3 next) := by
    intro c i next hcase
    refine ⟨i, {c}, Or.inl ?_, ?_, ?_, ?_⟩
    · have hpm := part_mem_parts (pairSing3 c) c
      rw [hpart c c] at hpm; simpa using hpm
    · rw [hpart c i]
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    · rw [hpart c i, asymCycle3ASHG.strictPref_iff]
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    · ext S
      have hmove : ∀ k : Fin 3, (movePlayer (pairSing3 c) i {c}).part k = (pairSing3 next).part k := by
        intro k
        rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        · ext y
          simp only [movePlayer, mem_part_partitionOfFn, moveKey, pairSing3]
          fin_cases k <;> fin_cases y <;> decide
      constructor
      · intro hS
        obtain ⟨k, hk⟩ := (pairSing3 next).nonempty_of_mem_parts hS
        have hEq := part_eq_of_mem_parts (pairSing3 next) hS hk
        rw [← hEq, ← hmove k]
        exact part_mem_parts _ k
      · intro hS
        obtain ⟨k, hk⟩ := (movePlayer (pairSing3 c) i {c}).nonempty_of_mem_parts hS
        have hEq := part_eq_of_mem_parts (movePlayer (pairSing3 c) i {c}) hS hk
        rw [← hEq, hmove k]
        exact part_mem_parts _ k
  refine ⟨⟨hstep_cyc 2 1 0 (Or.inl ⟨rfl, rfl, rfl⟩),
           hstep_cyc 0 2 1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
           hstep_cyc 1 0 2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩, ?_⟩
  rintro ⟨P, hNS⟩
  -- Every player's part has utility ≥ 0 (by IR)
  have hIR : ∀ i : Fin 3, 0 ≤ asymCycle3ASHG.util i (P.part i) := fun i => by
    have h := isNashStable_imp_isIR hNS i
    rwa [asymCycle3ASHG.weakPref_iff, asymCycle3ASHG.util_singleton] at h
  -- Check `P.part 0`: cannot contain `2` (since `v(0,2) = -2`, so `u_0 ≤ 1 - 2 = -1 < 0`)
  have h2not0 : (2 : Fin 3) ∉ P.part 0 := by
    intro h2
    have h0 := hIR 0
    have hle : asymCycle3ASHG.util 0 (P.part 0) ≤ -1 := by
      have h0in : (0 : Fin 3) ∈ P.part 0 := mem_part_self P 0
      by_cases h1 : (1 : Fin 3) ∈ P.part 0
      · have hEq : P.part 0 = Finset.univ := by
          ext x; fin_cases x <;> simp [h0in, h1, h2]
        rw [hEq]; decide
      · have hEq : P.part 0 = {0, 2} := by
          ext x; fin_cases x <;> simp [h0in, h1, h2]
        rw [hEq]; decide
    omega
  -- Similarly `0 ∉ P.part 1` (since `v(1,0) = -2`, so `u_1 ≤ -1 < 0`)
  have h0not1 : (0 : Fin 3) ∉ P.part 1 := by
    intro h0
    have h1 := hIR 1
    have hle : asymCycle3ASHG.util 1 (P.part 1) ≤ -1 := by
      have h1in : (1 : Fin 3) ∈ P.part 1 := mem_part_self P 1
      by_cases h2 : (2 : Fin 3) ∈ P.part 1
      · have hEq : P.part 1 = Finset.univ := by
          ext x; fin_cases x <;> simp [h0, h1in, h2]
        rw [hEq]; decide
      · have hEq : P.part 1 = {0, 1} := by
          ext x; fin_cases x <;> simp [h0, h1in, h2]
        rw [hEq]; decide
    omega
  -- Similarly `1 ∉ P.part 2` (since `v(2,1) = -2`, so `u_2 ≤ -1 < 0`)
  have h1not2 : (1 : Fin 3) ∉ P.part 2 := by
    intro h1
    have h2 := hIR 2
    have hle : asymCycle3ASHG.util 2 (P.part 2) ≤ -1 := by
      have h2in : (2 : Fin 3) ∈ P.part 2 := mem_part_self P 2
      by_cases h0 : (0 : Fin 3) ∈ P.part 2
      · have hEq : P.part 2 = Finset.univ := by
          ext x; fin_cases x <;> simp [h0, h1, h2in]
        rw [hEq]; decide
      · have hEq : P.part 2 = {1, 2} := by
          ext x; fin_cases x <;> simp [h0, h1, h2in]
        rw [hEq]; decide
    omega
  -- Hence `P.part 0 = {0}` and `P.part 1 = {1}`!
  have hP0 : P.part 0 = {0} := by
    ext x
    fin_cases x
    · exact iff_of_true (mem_part_self P 0) (by decide)
    · refine iff_of_false ?_ (by decide)
      intro h1in
      exact h0not1 ((part_eq_iff_mem_part P 1 0).mpr h1in ▸ mem_part_self P 0)
    · exact iff_of_false h2not0 (by decide)
  have hP1 : P.part 1 = {1} := by
    ext x
    fin_cases x
    · exact iff_of_false h0not1 (by decide)
    · exact iff_of_true (mem_part_self P 1) (by decide)
    · refine iff_of_false ?_ (by decide)
      intro h2in
      exact h1not2 ((part_eq_iff_mem_part P 2 1).mpr h2in ▸ mem_part_self P 1)
  -- Then player `0` strictly improves by joining `P.part 1 = {1}` (`u_0({0,1}) = 1 > 0 = u_0({0})`)!
  refine hNS 0 (P.part 1) (Or.inl (part_mem_parts P 1)) ?_
  rw [hP0, hP1, asymCycle3ASHG.strictPref_iff]
  decide

/-! ### Core-vs.-Nash Incomparability on Symmetric ASHGs -/

/-- Symmetric 3-player ASHG witnessing `(Core ∧ ¬NS)`:
`v(0,1) = 10`, `v(0,2) = 2`, `v(1,2) = -1` (symmetric). Partition `{{0, 1}, {2}}` is in the
Strict Core (and Core) yet NOT Nash-stable (`2` wants to join `{0, 1}`, yielding `2 - 1 = 1 > 0`,
while `1` loses `1`). -/
def symCoreNotNs3ASHG : ASHG 3 where
  val i j :=
    match i.1, j.1 with
    | 0, 1 | 1, 0 => 10
    | 0, 2 | 2, 0 => 2
    | 1, 2 | 2, 1 => -1
    | _, _ => 0
  val_self i := by fin_cases i <;> rfl

/-- `symCoreNotNs3ASHG` is symmetric. -/
theorem symCoreNotNs3ASHG_symmetric : symCoreNotNs3ASHG.IsSymmetric := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- **Symmetric ASHG `(Core ∧ ¬NS)` Witness on 3 Players (`symmetric_ashg_core_and_not_ns_3p`):**
`pairSing3 2 = {{0, 1}, {2}}` is Strict-Core-stable (and Core-stable and Individually Stable) yet
NOT Nash-stable on the symmetric 3-player ASHG `symCoreNotNs3ASHG`. -/
theorem symmetric_ashg_core_and_not_ns_3p :
    symCoreNotNs3ASHG.IsSymmetric ∧
    IsStrictCoreStable symCoreNotNs3ASHG.toHedonicGame (pairSing3 2) ∧
    IsCoreStable symCoreNotNs3ASHG.toHedonicGame (pairSing3 2) ∧
    ¬ IsNashStable symCoreNotNs3ASHG.toHedonicGame (pairSing3 2) := by
  have hpart0 : (pairSing3 2).part 0 = {0, 1} := by
    ext x; simp only [pairSing3, mem_part_partitionOfFn]; fin_cases x <;> decide
  have hpart1 : (pairSing3 2).part 1 = {0, 1} := by
    ext x; simp only [pairSing3, mem_part_partitionOfFn]; fin_cases x <;> decide
  have hpart2 : (pairSing3 2).part 2 = {2} := by
    ext x; simp only [pairSing3, mem_part_partitionOfFn]; fin_cases x <;> decide
  have hSC : IsStrictCoreStable symCoreNotNs3ASHG.toHedonicGame (pairSing3 2) := by
    rintro S ⟨hSne, hSw, ⟨i, hiS, hSst⟩⟩
    -- Case split over all 8 subsets `S : Finset (Fin 3)` via memberships of `0, 1, 2`
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · -- S = {0, 1, 2}: player 1 strictly loses (`9 < 10`)
      have hEq : S = Finset.univ := by ext x; fin_cases x <;> simp [h0, h1, h2]
      have hw1 := hSw 1 h1
      rw [hEq, hpart1, symCoreNotNs3ASHG.weakPref_iff] at hw1
      exact absurd hw1 (by decide)
    · -- S = {0, 1}: nobody strictly improves
      have hEq : S = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      fin_cases i
      · change symCoreNotNs3ASHG.toHedonicGame.strictPref 0 S ((pairSing3 2).part 0) at hSst
        rw [hEq, hpart0, symCoreNotNs3ASHG.strictPref_iff] at hSst; exact absurd hSst (by decide)
      · change symCoreNotNs3ASHG.toHedonicGame.strictPref 1 S ((pairSing3 2).part 1) at hSst
        rw [hEq, hpart1, symCoreNotNs3ASHG.strictPref_iff] at hSst; exact absurd hSst (by decide)
      · exact absurd hiS h2
    · -- S = {0, 2}: player 0 strictly loses (`2 < 10`)
      have hEq : S = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      have hw0 := hSw 0 h0
      rw [hEq, hpart0, symCoreNotNs3ASHG.weakPref_iff] at hw0
      exact absurd hw0 (by decide)
    · -- S = {0}: player 0 strictly loses (`0 < 10`)
      have hEq : S = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      have hw0 := hSw 0 h0
      rw [hEq, hpart0, symCoreNotNs3ASHG.weakPref_iff] at hw0
      exact absurd hw0 (by decide)
    · -- S = {1, 2}: player 1 strictly loses (`-1 < 10`)
      have hEq : S = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      have hw1 := hSw 1 h1
      rw [hEq, hpart1, symCoreNotNs3ASHG.weakPref_iff] at hw1
      exact absurd hw1 (by decide)
    · -- S = {1}: player 1 strictly loses (`0 < 10`)
      have hEq : S = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      have hw1 := hSw 1 h1
      rw [hEq, hpart1, symCoreNotNs3ASHG.weakPref_iff] at hw1
      exact absurd hw1 (by decide)
    · -- S = {2}: player 2 does not strictly improve
      have hEq : S = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      fin_cases i
      · exact absurd hiS h0
      · exact absurd hiS h1
      · change symCoreNotNs3ASHG.toHedonicGame.strictPref 2 S ((pairSing3 2).part 2) at hSst
        rw [hEq, hpart2, symCoreNotNs3ASHG.strictPref_iff] at hSst; exact absurd hSst (by decide)
    · -- S = ∅: impossible
      fin_cases i
      · exact absurd hiS h0
      · exact absurd hiS h1
      · exact absurd hiS h2
  refine ⟨symCoreNotNs3ASHG_symmetric, hSC, isStrictCoreStable_imp_isCoreStable hSC, ?_⟩
  intro hNS
  have h01mem : ({(0 : Fin 3), 1} : Finset (Fin 3)) ∈ (pairSing3 2).parts := by
    rw [← hpart0]; exact part_mem_parts _ 0
  refine hNS 2 {0, 1} (Or.inl h01mem) ?_
  rw [hpart2, symCoreNotNs3ASHG.strictPref_iff]
  decide

/-- Symmetric 4-player ASHG witnessing `(NS ∧ ¬Core)`:
`v(0,1) = v(2,3) = 2`, `v(0,2) = 3`, `v(0,3) = v(1,2) = -2`, `v(1,3) = 0` (symmetric).
Partition `{{0, 1}, {2, 3}}` is Nash-stable yet strictly blocked by `{0, 2}`. -/
def symNsNotCore4ASHG : ASHG 4 where
  val i j :=
    match i.1, j.1 with
    | 0, 1 | 1, 0 => 2
    | 2, 3 | 3, 2 => 2
    | 0, 2 | 2, 0 => 3
    | 0, 3 | 3, 0 => -2
    | 1, 2 | 2, 1 => -2
    | _, _ => 0
  val_self i := by fin_cases i <;> rfl

/-- `symNsNotCore4ASHG` is symmetric. -/
theorem symNsNotCore4ASHG_symmetric : symNsNotCore4ASHG.IsSymmetric := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- Partition `{{0, 1}, {2, 3}}` of `Fin 4`. -/
def twoPairs4 : CoalitionPartition 4 :=
  partitionOfFn (fun x : Fin 4 => decide (x.1 < 2))

/-- **Symmetric ASHG `(NS ∧ ¬Core)` Witness on 4 Players (`symmetric_ashg_ns_and_not_core_4p`):**
`twoPairs4 = {{0, 1}, {2, 3}}` is Nash-stable yet NOT Core-stable (blocked by `{0, 2}`) on the
symmetric 4-player ASHG `symNsNotCore4ASHG`. -/
theorem symmetric_ashg_ns_and_not_core_4p :
    symNsNotCore4ASHG.IsSymmetric ∧
    IsNashStable symNsNotCore4ASHG.toHedonicGame twoPairs4 ∧
    ¬ IsCoreStable symNsNotCore4ASHG.toHedonicGame twoPairs4 := by
  have hp0 : twoPairs4.part 0 = {0, 1} := by
    ext x; simp only [twoPairs4, mem_part_partitionOfFn]; fin_cases x <;> decide
  have hp1 : twoPairs4.part 1 = {0, 1} := by
    ext x; simp only [twoPairs4, mem_part_partitionOfFn]; fin_cases x <;> decide
  have hp2 : twoPairs4.part 2 = {2, 3} := by
    ext x; simp only [twoPairs4, mem_part_partitionOfFn]; fin_cases x <;> decide
  have hp3 : twoPairs4.part 3 = {2, 3} := by
    ext x; simp only [twoPairs4, mem_part_partitionOfFn]; fin_cases x <;> decide
  have hparts : ∀ T : Finset (Fin 4), T ∈ twoPairs4.parts → T = {0, 1} ∨ T = {2, 3} := by
    intro T hT
    obtain ⟨k, hk⟩ := twoPairs4.nonempty_of_mem_parts hT
    have hEq := (part_eq_of_mem_parts twoPairs4 hT hk).symm
    fin_cases k
    · exact Or.inl (hEq.trans hp0)
    · exact Or.inl (hEq.trans hp1)
    · exact Or.inr (hEq.trans hp2)
    · exact Or.inr (hEq.trans hp3)
  refine ⟨symNsNotCore4ASHG_symmetric, ?_, ?_⟩
  · intro i T hT hst
    have hTcases : T = {0, 1} ∨ T = {2, 3} ∨ T = ∅ := by
      rcases hT with hTp | rfl
      · rcases hparts T hTp with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rw [symNsNotCore4ASHG.strictPref_iff] at hst
    rcases hTcases with rfl | rfl | rfl <;> fin_cases i
    · change symNsNotCore4ASHG.util 0 (twoPairs4.part 0) < symNsNotCore4ASHG.util 0 (insert 0 {0, 1}) at hst
      rw [hp0] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 1 (twoPairs4.part 1) < symNsNotCore4ASHG.util 1 (insert 1 {0, 1}) at hst
      rw [hp1] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 2 (twoPairs4.part 2) < symNsNotCore4ASHG.util 2 (insert 2 {0, 1}) at hst
      rw [hp2] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 3 (twoPairs4.part 3) < symNsNotCore4ASHG.util 3 (insert 3 {0, 1}) at hst
      rw [hp3] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 0 (twoPairs4.part 0) < symNsNotCore4ASHG.util 0 (insert 0 {2, 3}) at hst
      rw [hp0] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 1 (twoPairs4.part 1) < symNsNotCore4ASHG.util 1 (insert 1 {2, 3}) at hst
      rw [hp1] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 2 (twoPairs4.part 2) < symNsNotCore4ASHG.util 2 (insert 2 {2, 3}) at hst
      rw [hp2] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 3 (twoPairs4.part 3) < symNsNotCore4ASHG.util 3 (insert 3 {2, 3}) at hst
      rw [hp3] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 0 (twoPairs4.part 0) < symNsNotCore4ASHG.util 0 (insert 0 ∅) at hst
      rw [hp0] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 1 (twoPairs4.part 1) < symNsNotCore4ASHG.util 1 (insert 1 ∅) at hst
      rw [hp1] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 2 (twoPairs4.part 2) < symNsNotCore4ASHG.util 2 (insert 2 ∅) at hst
      rw [hp2] at hst; exact absurd hst (by decide)
    · change symNsNotCore4ASHG.util 3 (twoPairs4.part 3) < symNsNotCore4ASHG.util 3 (insert 3 ∅) at hst
      rw [hp3] at hst; exact absurd hst (by decide)
  · intro hCore
    refine hCore {0, 2} ⟨⟨0, by decide⟩, fun i hi => ?_⟩
    rw [symNsNotCore4ASHG.strictPref_iff]
    rcases Finset.mem_insert.mp hi with rfl | hi2
    · rw [hp0]; decide
    · rw [Finset.mem_singleton.mp hi2, hp2]; decide

/-- **Core-vs.-Nash Incomparability Synthesis on Symmetric ASHGs
(`symmetric_ashg_core_vs_nash_incomparable`):**
Even when restricted to symmetric ASHGs (where Nash-stable partitions always exist), Core
stability and Nash stability are logically incomparable: neither implies the other. -/
theorem symmetric_ashg_core_vs_nash_incomparable :
    (∃ (G : ASHG 3) (P : CoalitionPartition 3),
      G.IsSymmetric ∧ IsCoreStable G.toHedonicGame P ∧ ¬ IsNashStable G.toHedonicGame P) ∧
    (∃ (G : ASHG 4) (P : CoalitionPartition 4),
      G.IsSymmetric ∧ IsNashStable G.toHedonicGame P ∧ ¬ IsCoreStable G.toHedonicGame P) :=
  ⟨⟨symCoreNotNs3ASHG, pairSing3 2,
    symmetric_ashg_core_and_not_ns_3p.1,
    symmetric_ashg_core_and_not_ns_3p.2.2.1,
    symmetric_ashg_core_and_not_ns_3p.2.2.2⟩,
   ⟨symNsNotCore4ASHG, twoPairs4,
    symmetric_ashg_ns_and_not_core_4p.1,
    symmetric_ashg_ns_and_not_core_4p.2.1,
    symmetric_ashg_ns_and_not_core_4p.2.2⟩⟩

/-! ### 5-Player Asymmetric Empty-Core Cycle `C₅` (Building Block for `Σ₂ᵖ` Reduction) -/

/-- 5-player asymmetric cycle `C₅` ASHG: `v(i, i + 1 mod 5) = +3`, `v(i, i - 1 mod 5) = +1`, and
all non-adjacent pairs have `v(i, j) = -10`. Has **empty core**. -/
def c5EmptyCoreASHG : ASHG 5 where
  val i j :=
    if i = j then 0
    else if (i.1 + 1) % 5 = j.1 then 3
    else if (j.1 + 1) % 5 = i.1 then 1
    else -10
  val_self i := by simp

/-- Cyclic successor `i + 1 mod 5` on `Fin 5`. -/
def next5 (i : Fin 5) : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor `i - 1 mod 5` on `Fin 5`. -/
def prev5 (i : Fin 5) : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩

/-- `next5 (prev5 i) = i`. -/
theorem next5_prev5 (i : Fin 5) : next5 (prev5 i) = i := by fin_cases i <;> decide

/-- `prev5 (next5 i) = i`. -/
theorem prev5_next5 (i : Fin 5) : prev5 (next5 i) = i := by fin_cases i <;> decide

/-- Value along forward `C₅` edge `(i, next5 i)` is `3`. -/
theorem c5EmptyCoreASHG_val_next (i : Fin 5) : c5EmptyCoreASHG.val i (next5 i) = 3 := by
  fin_cases i <;> decide

/-- Value along backward `C₅` edge `(i, prev5 i)` is `1`. -/
theorem c5EmptyCoreASHG_val_prev (i : Fin 5) : c5EmptyCoreASHG.val i (prev5 i) = 1 := by
  fin_cases i <;> decide

/-- Non-adjacent distinct vertices in `c5EmptyCoreASHG` have weight `-10`. -/
private theorem c5EmptyCoreASHG_val_nonadj :
    ∀ i j : Fin 5, j ≠ i → j ≠ next5 i → j ≠ prev5 i → c5EmptyCoreASHG.val i j = -10 := by
  decide

/-- Every vertex not in `{next5 i, prev5 i}` contributes `≤ 0` to `i` in `c5EmptyCoreASHG`. -/
private theorem c5EmptyCoreASHG_val_nonpos :
    ∀ i k : Fin 5, k ≠ next5 i → k ≠ prev5 i → c5EmptyCoreASHG.val i k ≤ 0 := by
  decide

/-- Every neighbor `k ∈ {next5 i, prev5 i}` contributes `≥ 0` to `i` in `c5EmptyCoreASHG`. -/
private theorem c5EmptyCoreASHG_val_adj_nonneg :
    ∀ i k : Fin 5, k = next5 i ∨ k = prev5 i → 0 ≤ c5EmptyCoreASHG.val i k := by
  decide

/-- `C₅` is triangle-free: no three distinct vertices are pairwise adjacent. -/
private theorem c5_triangle_free :
    ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      (b = a ∨ b = next5 a ∨ b = prev5 a) →
      (c = a ∨ c = next5 a ∨ c = prev5 a) →
      (c = b ∨ c = next5 b ∨ c = prev5 b) → False := by
  decide

/-- Every player `i` in an IR coalition `S` of `c5EmptyCoreASHG` has `S ⊆ {i, next5 i}` or
`S ⊆ {i, prev5 i}` — in particular, any IR coalition of `c5EmptyCoreASHG` has `S.card ≤ 2` and
cannot contain non-adjacent vertices! -/
theorem c5EmptyCoreASHG_ir_pair_or_singleton (S : Finset (Fin 5))
    (hIR : ∀ i ∈ S, 0 ≤ c5EmptyCoreASHG.util i S) :
    ∀ i ∈ S, ∀ j ∈ S, j = i ∨ j = next5 i ∨ j = prev5 i := by
  intro i hi j hj
  by_contra hnot
  push Not at hnot
  obtain ⟨hne, hneN, hneP⟩ := hnot
  have hval : c5EmptyCoreASHG.val i j = -10 := c5EmptyCoreASHG_val_nonadj i j hne hneN hneP
  have hsum_le : c5EmptyCoreASHG.util i S ≤ -6 := by
    unfold ASHG.util
    have hsplit := Finset.add_sum_erase S (fun k => c5EmptyCoreASHG.val i k) hj
    rw [hval] at hsplit
    have hrest : ∑ k ∈ S.erase j, c5EmptyCoreASHG.val i k ≤
        ∑ k ∈ ({next5 i, prev5 i} : Finset (Fin 5)), c5EmptyCoreASHG.val i k := by
      have h1 : ∑ k ∈ S.erase j, c5EmptyCoreASHG.val i k ≤
          ∑ k ∈ (S.erase j) ∩ {next5 i, prev5 i}, c5EmptyCoreASHG.val i k := by
        have hdecomp :
            ∑ k ∈ (S.erase j) \ ((S.erase j) ∩ {next5 i, prev5 i}), c5EmptyCoreASHG.val i k +
            ∑ k ∈ (S.erase j) ∩ {next5 i, prev5 i}, c5EmptyCoreASHG.val i k =
            ∑ k ∈ S.erase j, c5EmptyCoreASHG.val i k :=
          Finset.sum_sdiff Finset.inter_subset_left
        have hnonpos :
            ∑ k ∈ (S.erase j) \ ((S.erase j) ∩ {next5 i, prev5 i}), c5EmptyCoreASHG.val i k ≤ 0 := by
          apply Finset.sum_nonpos
          intro k hk
          have hkS : k ∈ S.erase j := (Finset.mem_sdiff.mp hk).1
          have hkNot : k ∉ ({next5 i, prev5 i} : Finset (Fin 5)) := fun h =>
            (Finset.mem_sdiff.mp hk).2 (Finset.mem_inter.mpr ⟨hkS, h⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkNot
          exact c5EmptyCoreASHG_val_nonpos i k hkNot.1 hkNot.2
        linarith
      have h2 : ∑ k ∈ (S.erase j) ∩ {next5 i, prev5 i}, c5EmptyCoreASHG.val i k ≤
          ∑ k ∈ ({next5 i, prev5 i} : Finset (Fin 5)), c5EmptyCoreASHG.val i k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        intro k hk _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        exact c5EmptyCoreASHG_val_adj_nonneg i k hk
      exact le_trans h1 h2
    have hpair : ∑ k ∈ ({next5 i, prev5 i} : Finset (Fin 5)), c5EmptyCoreASHG.val i k = 4 := by
      fin_cases i <;> decide
    linarith
  have hi0 := hIR i hi
  omega

/-- Every IR coalition `S` in `c5EmptyCoreASHG` has `S.card ≤ 2` (since `C₅` is triangle-free). -/
theorem c5EmptyCoreASHG_ir_card_le_two (S : Finset (Fin 5))
    (hIR : ∀ i ∈ S, 0 ≤ c5EmptyCoreASHG.util i S) : S.card ≤ 2 := by
  have hadj := c5EmptyCoreASHG_ir_pair_or_singleton S hIR
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  exact c5_triangle_free a b c hab hac hbc (hadj a ha b hb) (hadj a ha c hc) (hadj b hb c hc)

/-- **5-Player Asymmetric ASHG Empty-Core Theorem (`c5_asymmetric_ashg_empty_core`):**
`c5EmptyCoreASHG` has **zero** core-stable partitions. -/
theorem c5_asymmetric_ashg_empty_core :
    ¬ ∃ P : CoalitionPartition 5, IsCoreStable c5EmptyCoreASHG.toHedonicGame P := by
  rintro ⟨P, hCore⟩
  have hIR : ∀ i : Fin 5, 0 ≤ c5EmptyCoreASHG.util i (P.part i) := fun i => by
    have h := isCoreStable_imp_isIR hCore i
    rwa [c5EmptyCoreASHG.weakPref_iff, c5EmptyCoreASHG.util_singleton] at h
  -- Every part of `P` has cardinality `1` or `2`
  have hcard : ∀ A ∈ P.parts, A.card ≤ 2 := fun A hA =>
    c5EmptyCoreASHG_ir_card_le_two A fun j hj => by
      rw [← part_eq_of_mem_parts P hA hj]; exact hIR j
  -- Since `∑ A ∈ P.parts, A.card = 5` is odd, some part has card `1` (some vertex `v` is a singleton!)
  have hexSing : ∃ v : Fin 5, P.part v = {v} := by
    by_contra hno
    push Not at hno
    have hall2 : ∀ A ∈ P.parts, A.card = 2 := by
      intro A hA
      have hle := hcard A hA
      obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hA
      have hne1 : A.card ≠ 1 := by
        intro h1
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hv)
        subst hvw
        exact hno v ((part_eq_of_mem_parts P hA hv).trans hw)
      have hpos : 0 < A.card := (P.nonempty_of_mem_parts hA).card_pos
      omega
    have hsum : ∑ A ∈ P.parts, A.card = 5 := by
      have h := P.sum_card_parts
      simpa using h
    rw [Finset.sum_congr rfl hall2, Finset.sum_const] at hsum
    change P.parts.card * 2 = 5 at hsum
    omega
  obtain ⟨v, hvSing⟩ := hexSing
  -- Consider `u = prev5 v`: since `P.part v = {v}`, `v ∉ P.part u`, so `P.part u ⊆ {u, prev5 u}`!
  let u := prev5 v
  have hv_not_u : v ∉ P.part u := by
    intro hvu
    have heq : P.part u = {v} := (part_eq_iff_mem_part P u v).mpr
      ((part_eq_iff_mem_part P v u).mpr hvu ▸ mem_part_self P u) |> (·.trans hvSing)
    have hu_in : u ∈ ({v} : Finset (Fin 5)) := heq ▸ mem_part_self P u
    have huv : u = v := Finset.mem_singleton.mp hu_in
    fin_cases v <;> simp [u, prev5] at huv
  have hu_le1 : c5EmptyCoreASHG.util u (P.part u) ≤ 1 := by
    have hadj := c5EmptyCoreASHG_ir_pair_or_singleton (P.part u)
      (fun j hj => by rw [← (part_eq_iff_mem_part P j u).mpr hj]; exact hIR j) u (mem_part_self P u)
    have hsub : P.part u ⊆ {u, prev5 u} := by
      intro j hj
      rcases hadj j hj with rfl | rfl | rfl
      · simp
      · exfalso; rw [next5_prev5] at hj; exact hv_not_u hj
      · simp
    have hsum_le : c5EmptyCoreASHG.util u (P.part u) ≤ c5EmptyCoreASHG.util u {u, prev5 u} := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro k hk _
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · simp [c5EmptyCoreASHG.val_self]
      · rw [Finset.mem_singleton.mp hk2, c5EmptyCoreASHG_val_prev]; omega
    have hpair : c5EmptyCoreASHG.util u {u, prev5 u} = 1 := by
      fin_cases v <;> decide
    omega
  -- Then `{u, v}` strictly blocks `P`: `u_u({u, v}) = 3 > 1 ≥ u_u(P.part u)` and `u_v({u, v}) = 1 > 0 = u_v({v})`!
  refine hCore {u, v} ⟨⟨u, by simp⟩, fun w hw => ?_⟩
  rw [c5EmptyCoreASHG.strictPref_iff]
  rcases Finset.mem_insert.mp hw with rfl | hw2
  · have huv_u : c5EmptyCoreASHG.util u {u, v} = 3 := by fin_cases v <;> decide
    omega
  · rw [Finset.mem_singleton.mp hw2, hvSing, c5EmptyCoreASHG.util_singleton]
    have huv_v : c5EmptyCoreASHG.util v {u, v} = 1 := by fin_cases v <;> decide
    omega

/-! ## Section 6: Module 1 Synthesis -/

/-- **Module 1 Synthesis (`hedonic_stability_lattice_and_potential_synthesis`):**
unifies the complete Bogomolnaia–Jackson stability inclusion lattice and strict separations,
Banerjee–Konishi–Sönmez top-coalition and strict top-coalition core existence/uniqueness,
Bogomolnaia–Jackson symmetric ASHG exact potential `Φ(π) = ½∑ u_i` and Nash-stability existence,
nonnegative-weight triviality, the 3-player asymmetric Nash cycle, Core-vs.-Nash incomparability
on symmetric ASHGs, and the 5-player empty-core `C₅` cycle. -/
theorem hedonic_stability_lattice_and_potential_synthesis :
    (∀ {n : ℕ} (G : HedonicGame n) (P : CoalitionPartition n),
      (IsStrictCoreStable G P → IsCoreStable G P) ∧
      (IsCoreStable G P → IsIR G P) ∧
      (IsNashStable G P → IsIndividuallyStable G P) ∧
      (IsIndividuallyStable G P → IsCIS G P) ∧
      (IsIndividuallyStable G P → IsIR G P)) ∧
    (∀ {n : ℕ} (G : HedonicGame n), SatisfiesTopCoalition G →
      ∃ P : CoalitionPartition n, IsCoreStable G P) ∧
    (∀ {n : ℕ} (G : HedonicGame n), SatisfiesStrictTopCoalition G →
      ∃ P : CoalitionPartition n, IsStrictCoreStable G P ∧
        ∀ P' : CoalitionPartition n, IsCoreStable G P' → P' = P) ∧
    (∀ {n : ℕ} (G : ASHG n), G.IsSymmetric →
      ∃ P : CoalitionPartition n,
        IsNashStable G.toHedonicGame P ∧
        IsIndividuallyStable G.toHedonicGame P ∧
        IsCIS G.toHedonicGame P) ∧
    (type_of% bj02_asymmetric_3player_nash_cycle_and_no_ns) ∧
    (type_of% symmetric_ashg_core_vs_nash_incomparable) ∧
    (type_of% c5_asymmetric_ashg_empty_core) :=
  ⟨fun _ _ =>
    ⟨isStrictCoreStable_imp_isCoreStable,
     isCoreStable_imp_isIR,
     isNashStable_imp_isIndividuallyStable,
     isIndividuallyStable_imp_isCIS,
     isIndividuallyStable_imp_isIR⟩,
   fun G h => bks01_topCoalition_implies_nonempty_core G h,
   fun G h => bks01_strictTopCoalition_implies_unique_strictCore G h,
   fun G h => ASHG.bj02_symmetric_ashg_has_nash_stable G h,
   bj02_asymmetric_3player_nash_cycle_and_no_ns,
   symmetric_ashg_core_vs_nash_incomparable,
   c5_asymmetric_ashg_empty_core⟩

end PNP.HedonicStabilityLatticeAndPotentialCore
