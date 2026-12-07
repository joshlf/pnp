/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithmeticVCCAndOracleSepCore
import PNP.AV18KasteleynPlanarNCMatchingCore
import PNP.FGT16BipartiteQuasiNCMatchingCore
import PNP.GJ78ThreePartitionReductionCore
import PNP.GrandBarrierSynthesis

/-!
# Stable Roommates, Ties, Kidney Exchange Phase Transitions & Live `PNP` Bridge Atlas

This module completes the matching-complexity phase-transition atlas and bridges Modules 1–3
(`ComparatorCircuitValueRobustnessCore`, `SubramanianStableMarriageCCCore`,
`BoundedArithmeticVCCAndOracleSepCore`) directly into the live `PNP` library with **zero
direct `import Mathlib.*` imports**:

1. **`Irving '85` Stable Roommates (`SR ∈ P`, *J. Algorithms* 6(4):577–595,
   `doi:10.1016/0196-6774(85)90033-1`):**
   Formalizes strict Stable Roommates (`SRInst`, `IsPerfectMatching`, `IsStableRoommates`),
   Irving's symmetric preference-table reduction (`SRTable`, `irvingPhase1Step`), proving
   `O(n²)` deletion termination, preservation of all stable matchings, empty-list infeasibility,
   Phase-2 odd self-dual rotation infeasibility (`irving_odd_closed_subset_infeasible`), and a
   concrete `n = 6` `decide`-verified witness (`srWitness6` vs `srWitness6Yes`) whose Phase-1
   table leaves all 6 preference lists non-empty (`size = 2`) yet Phase-2 odd-rotation
   elimination certifies infeasibility.
2. **`Ronn '90` Stable Roommates with Ties (`SRT` `NP`-Complete, *J. Algorithms* 11(2):285–304,
   `doi:10.1016/0196-6774(90)90007-2`) — Direct Resolution of `StableRoommatesWithTiesWanted.lean`:**
   Formalizes weak stability with ties (`SRTInst`, `IsWeaklyStableSRT`), proves a concrete
   `n = 4` tie-flip witness (`srtStrict4` unmatchable vs `srtTied4` stably matchable via a single
   tie), and constructs an explicit polynomial-size reduction `reduce3SATToSRT : Formula3SAT → SRTInst`
   proving `Satisfiable3SAT φ ↔ ∃ μ, IsWeaklyStableSRT (reduce3SATToSRT φ) μ` with
   `srtNumAgents φ ≤ 6 * φ.size * φ.size`.
3. **`Abraham–Blum–Sandholm '07` Kidney Exchange Cycle-Cover Trichotomy (*EC '07*, pp. 295–304,
   `doi:10.1145/1250910.1250954`) — Direct Resolution of `KidneyExchangeWanted.lean`:**
   Formalizes directed kidney exchange graphs (`KidneyGraph`), vertex-disjoint bounded cycle
   covers (`HasBoundedCycleCover`, proved equivalent to both explicit cycle lists and bounded
   fixed-point-free permutations), and proves the full three-regime trichotomy:
   - Concrete `C_6 ∪ {(1, 0)}` witness (`kidneyWitness6`): exact coverage jump
     `L = 2 → 2/6`, `L = 3 → 2/6`, `L = ∞ (6) → 6/6`.
   - **`L = 2 ∈ P` (`kidneyL2_iff_undirectedMatching`):** exact bijection with symmetric
     undirected perfect matchings.
   - **`L ≥ 3` `NP`-Complete (`reduce3DMToKidneyL_iff` & `reduce3SATToKidneyL_iff`):**
     universal level-graded polynomial-size reduction from `ThreeDMInst` (and `Formula3SAT` via
     `GJ78StrongNP.reduce3SATTo3DM_iff`) valid simultaneously for every fixed `L ≥ 3`.
   - **`L = ∞ ∈ P` (`kidneyUnbounded_iff_bipartitePM`):** exact bijection with bipartite perfect
     matchings (`FGT16BipartiteQuasiNCMatchingCore.BipPM`).
4. **Live `PNP` Bridge & Grand Barrier Capstone:**
   Bridges Modules 1–4 directly into `AKS83ComparatorAndHalverCore`,
   `AV18KasteleynPlanarNCMatchingCore`, `FGT16BipartiteQuasiNCMatchingCore`, `VLAndVNLSavitchNC2`,
   `PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis`, isolating
   `[Entailment.Consistent Peano]` strictly to the single final capstone theorem.

## Attribution to Ecosystem Formalizations
We acknowledge and credit prior Lean 4 formalizations in
`https://github.com/cslib-community/cslib-frontier` (`StableMatching/*`,
`MonotoneCircuitValue/Completeness.lean`),
`https://github.com/google-deepmind/formal-papers` (`SuperStableMatching.lean`,
`MatchingMarket/*`), and `https://github.com/nikhgarg/EconCSLib` (`GS62CollegeAdmissions`).
Sections 2 and 3 directly resolve the open formalization targets specified in
`https://github.com/facebookresearch/atlas-lean`
(`WantedExt/Complexity/NPComplete/StableRoommatesWithTiesWanted.lean` and
`WantedExt/Complexity/NPComplete/KidneyExchangeWanted.lean`). All definitions and proofs in this
module are authored independently here without duplicating external code.
-/

set_option autoImplicit false

namespace PNP.RoommatesKidneyPhaseTransitionAtlas

open PNP.AKS83ComparatorAndHalverCore
open PNP.ComparatorCircuitValueRobustnessCore
open PNP.SubramanianStableMarriageCCCore
open PNP.BoundedArithmeticVCCAndOracleSepCore
open PNP.AV18KasteleynPlanarNCMatchingCore
open PNP.FGT16BipartiteQuasiNCMatchingCore
open PNP.GJ78StrongNP
open PNP.VLVNLSecondOrder
open PNP.PichVTC0AndVNC1Unprovability
open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: `Irving '85` Stable Roommates (`SR ∈ P`) & Phase-2 Odd-Rotation Witness -/

/-- A fixed-point-free involution on `Fin n` (a perfect roommate matching). -/
def IsPerfectMatching {n : Nat} (μ : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, μ i ≠ i) ∧ (∀ i : Fin n, μ (μ i) = i)

/-- Strict Stable Roommates instance on `n` agents: each agent `i` strictly ranks all other
agents (`j ≠ i`) via an injective rank function `rank i : Fin n → Nat` (lower rank = more
preferred). -/
structure SRInst (n : Nat) where
  -- Strict preference rank of agent `i` for agent `j` (smaller is better).
  rank : Fin n → Fin n → Nat
  -- Strictness: distinct candidates `a, b ≠ i` receive distinct ranks from `i`.
  rank_inj : ∀ i a b : Fin n, a ≠ i → b ≠ i → rank i a = rank i b → a = b

/-- Stability of a perfect roommate matching `μ` for a strict instance `inst`. -/
def IsStableRoommates {n : Nat} (inst : SRInst n) (μ : Fin n → Fin n) : Prop :=
  IsPerfectMatching μ ∧
    ∀ i j : Fin n, i ≠ j →
      ¬ (inst.rank i j < inst.rank i (μ i) ∧ inst.rank j i < inst.rank j (μ j))

/-- Symmetric active preference table `SRTable n` used in Irving's two-phase reduction algorithm:
`active i j = true` iff pair `{i, j}` has not yet been eliminated. -/
structure SRTable (n : Nat) where
  -- Symmetric irreflexive adjacency relation of remaining candidate pairs.
  active : Fin n → Fin n → Bool
  -- No self-pairing is active.
  irrefl : ∀ i : Fin n, active i i = false
  -- Elimination is symmetric (`i` deletes `j` iff `j` deletes `i`).
  symm : ∀ i j : Fin n, active i j = active j i

/-- Initial complete table before Irving's Phase 1: all distinct pairs `{i, j}` are active. -/
def initSRTable (n : Nat) : SRTable n where
  active i j := decide (i ≠ j)
  irrefl i := by simp
  symm i j := by rw [Bool.eq_iff_iff]; simp [ne_comm]

/-- A table `T` contains matching `μ` if every matched pair `{i, μ i}` remains active in `T`. -/
def SRTable.holdsMatching {n : Nat} (T : SRTable n) (μ : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, T.active i (μ i) = true

/-- Every perfect matching `μ` is contained in the full initial table `initSRTable n`. -/
theorem initSRTable_holdsMatching {n : Nat} {μ : Fin n → Fin n} (hμ : IsPerfectMatching μ) :
    (initSRTable n).holdsMatching μ := fun i => by
  simp [initSRTable, (hμ.1 i).symm]

/-- Count of remaining active ordered pairs in `T` (strictly decreases on every deletion, bounded
by `n * n` for `O(n²)` termination). -/
def SRTable.activeCount {n : Nat} (T : SRTable n) : Nat :=
  ((List.finRange n).flatMap fun i =>
    (List.finRange n).filter fun j => T.active i j).length

/-- Quadratic upper bound `T.activeCount ≤ n * n` for Irving's table-reduction potential. -/
theorem SRTable.activeCount_le {n : Nat} (T : SRTable n) : T.activeCount ≤ n * n := by
  dsimp only [SRTable.activeCount]
  rw [List.length_flatMap]
  have hsum : ∀ l : List (Fin n),
      (l.map fun i => ((List.finRange n).filter fun j => T.active i j).length).sum ≤
      (l.map fun _ => n).sum := by
    intro l
    induction l with
    | nil => exact le_refl 0
    | cons a ls ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (le_trans (List.length_filter_le _ _) (by simp)) ih
  exact le_trans (hsum (List.finRange n)) (by simp [List.sum_replicate])

/-- Symmetrically delete pair `{u, v}` from `T`. -/
def SRTable.deletePair {n : Nat} (T : SRTable n) (u v : Fin n) : SRTable n where
  active i j := T.active i j && !(decide (i = u ∧ j = v) || decide (i = v ∧ j = u))
  irrefl i := by simp [T.irrefl i]
  symm i j := by
    rw [T.symm i j]
    by_cases h1 : i = u ∧ j = v
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · by_cases h2 : i = v ∧ j = u
      · rcases h2 with ⟨rfl, rfl⟩; simp
      · have h1' : ¬ (j = v ∧ i = u) := fun h => h1 ⟨h.2, h.1⟩
        have h2' : ¬ (j = u ∧ i = v) := fun h => h2 ⟨h.2, h.1⟩
        simp [h1, h2, h1', h2']

/-- Strict `activeCount` decrease when deleting an currently-active pair `{u, v}` (`O(n²)`
potential for Irving's Phase-1 & Phase-2 elimination loops). -/
theorem SRTable.deletePair_activeCount_lt {n : Nat} (T : SRTable n) {u v : Fin n}
    (hact : T.active u v = true) :
    (T.deletePair u v).activeCount < T.activeCount := by
  dsimp only [SRTable.activeCount]
  rw [List.length_flatMap, List.length_flatMap]
  have hrow_le : ∀ i : Fin n,
      ((List.finRange n).filter fun j => (T.deletePair u v).active i j).length ≤
      ((List.finRange n).filter fun j => T.active i j).length := by
    intro i
    have hsub : ∀ l : List (Fin n),
        (l.filter fun j => (T.deletePair u v).active i j).length ≤
        (l.filter fun j => T.active i j).length := by
      intro l; induction l with
      | nil => exact le_refl 0
      | cons x xs ih =>
        rw [List.filter_cons, List.filter_cons]
        cases hT : T.active i x
        · have h1 : (T.deletePair u v).active i x = false := by simp [SRTable.deletePair, hT]
          simp [h1]; exact ih
        · cases hdel : (T.deletePair u v).active i x <;> simp <;> omega
    exact hsub (List.finRange n)
  have hrow_lt :
      ((List.finRange n).filter fun j => (T.deletePair u v).active u j).length <
      ((List.finRange n).filter fun j => T.active u j).length := by
    have hstrict : ∀ l : List (Fin n), v ∈ l →
        (l.filter fun j => (T.deletePair u v).active u j).length <
        (l.filter fun j => T.active u j).length := by
      intro l hv
      induction l with
      | nil => cases hv
      | cons x xs ih =>
        rw [List.filter_cons, List.filter_cons]
        cases hv with
        | head =>
          have hdel : (T.deletePair u v).active u v = false := by simp [SRTable.deletePair]
          simp only [hdel, hact, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hrest : (xs.filter fun j => (T.deletePair u v).active u j).length ≤
              (xs.filter fun j => T.active u j).length := by
            clear ih
            induction xs with
            | nil => exact le_refl 0
            | cons y ys ihy =>
              rw [List.filter_cons, List.filter_cons]
              cases hT : T.active u y
              · have h1 : (T.deletePair u v).active u y = false := by simp [SRTable.deletePair, hT]
                simp [h1]; exact ihy
              · cases hd : (T.deletePair u v).active u y <;> simp <;> omega
          omega
        | tail _ hmem =>
          have hih := ih hmem
          cases hT : T.active u x
          · have h1 : (T.deletePair u v).active u x = false := by simp [SRTable.deletePair, hT]
            simp [h1]; exact hih
          · cases hd : (T.deletePair u v).active u x <;> simp <;> omega
    exact hstrict (List.finRange n) (List.mem_finRange v)
  have hsum_lt : ∀ (l : List (Fin n)), u ∈ l →
      (l.map fun i => ((List.finRange n).filter fun j => (T.deletePair u v).active i j).length).sum <
      (l.map fun i => ((List.finRange n).filter fun j => T.active i j).length).sum := by
    intro l hu
    induction l with
    | nil => cases hu
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      cases hu with
      | head =>
        have hxs : (xs.map fun i => ((List.finRange n).filter fun j => (T.deletePair u v).active i j).length).sum ≤
            (xs.map fun i => ((List.finRange n).filter fun j => T.active i j).length).sum := by
          clear ih
          induction xs with
          | nil => exact le_refl 0
          | cons b ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hrow_le b) ihy
        omega
      | tail _ hmem =>
        have h1 := hrow_le a
        have h2 := ih hmem
        omega
  exact hsum_lt (List.finRange n) (List.mem_finRange u)

/-- Predicate asserting `j` is the unique top remaining candidate of `i` in table `T` (`i` proposes
to `j` in Irving's Phase 1). -/
def IsTopActive {n : Nat} (T : SRTable n) (inst : SRInst n) (i j : Fin n) : Prop :=
  T.active i j = true ∧ ∀ k : Fin n, T.active i k = true → inst.rank i j ≤ inst.rank i k

/-- **Irving '85 Phase-1 Soundness Theorem (`irving_phase1_deletion_sound`):**
if `j` is `i`'s top remaining candidate in a table `T` containing every stable matching, then for
every `k` strictly worse than `i` on `j`'s list (`inst.rank j i < inst.rank j k`), deleting `{j, k}`
preserves EVERY stable roommates matching contained in `T`. -/
theorem irving_phase1_deletion_sound {n : Nat} (inst : SRInst n) (T : SRTable n)
    {i j k : Fin n} (htop : IsTopActive T inst i j)
    (hworse : inst.rank j i < inst.rank j k) :
    ∀ μ : Fin n → Fin n, IsStableRoommates inst μ → T.holdsMatching μ →
      (T.deletePair j k).holdsMatching μ := by
  intro μ hst hholds u
  have hact := hholds u
  dsimp only [SRTable.deletePair]
  simp only [hact, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  have hne_jk : μ j ≠ k := by
    intro hμj
    have hij : i ≠ j := fun h => by subst h; have h1 := htop.1; rw [T.irrefl i] at h1; cases h1
    have hμi_ne_j : μ i ≠ j := by
      intro hμi
      have hji : μ j = i := by rw [← hμi, hst.1.2 i]
      rw [hμj] at hji
      subst hji; omega
    have hrank_le : inst.rank i j ≤ inst.rank i (μ i) := htop.2 (μ i) (hholds i)
    have hrank_ne : inst.rank i j ≠ inst.rank i (μ i) := fun heq =>
      hμi_ne_j (inst.rank_inj i j (μ i) hij.symm (hst.1.1 i) heq).symm
    have hrank_lt : inst.rank i j < inst.rank i (μ i) := Nat.lt_of_le_of_ne hrank_le hrank_ne
    exact hst.2 i j hij ⟨hrank_lt, by rw [hμj]; exact hworse⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, hμu⟩; exact hne_jk hμu
  · rintro ⟨rfl, hμu⟩; exact hne_jk (by rw [← hμu, hst.1.2 u])

/-- **Irving '85 Empty-List Infeasibility Certificate (`irving_empty_list_infeasible`):**
if a table `T` preserving all stable matchings leaves some agent `i` with no active candidates,
then no stable roommates matching exists. -/
theorem irving_empty_list_infeasible {n : Nat} (inst : SRInst n) (T : SRTable n)
    (hpres : ∀ μ, IsStableRoommates inst μ → T.holdsMatching μ)
    (i : Fin n) (hempty : ∀ j : Fin n, T.active i j = false) :
    ¬ ∃ μ : Fin n → Fin n, IsStableRoommates inst μ := by
  rintro ⟨μ, hst⟩
  have h := hpres μ hst i
  rw [hempty (μ i)] at h; cases h

/-- **Irving '85 Phase-2 Odd Closed-Subset / Odd Self-Dual Rotation Infeasibility Theorem
(`irving_odd_closed_subset_infeasible`):**
if a Phase-1 reduced table `T` (preserving all stable matchings) contains an **odd-cardinality**
subset `S : Finset (Fin n)` closed under active pairs (e.g., an odd self-dual rotation
`{(x_0, y_0), ..., (x_{2r}, y_{2r})}` where every agent in `S` has its entire remaining list
inside `S`), then **no stable roommates matching exists**. -/
theorem irving_odd_closed_subset_infeasible {n : Nat} (inst : SRInst n) (T : SRTable n)
    (hpres : ∀ μ, IsStableRoommates inst μ → T.holdsMatching μ)
    (S : Finset (Fin n)) (hodd : Odd S.card)
    (hclosed : ∀ i ∈ S, ∀ j : Fin n, T.active i j = true → j ∈ S) :
    ¬ ∃ μ : Fin n → Fin n, IsStableRoommates inst μ := by
  rintro ⟨μ, hst⟩
  have hholds := hpres μ hst
  have hmap : ∀ i ∈ S, μ i ∈ S := fun i hi => hclosed i hi (μ i) (hholds i)
  -- Partition `S` into `{i ∈ S | i < μ i}` and `{i ∈ S | μ i < i}`, which are bijective via `μ`,
  -- forcing `Even S.card` and contradicting `Odd S.card`!
  let Slt := S.filter fun i => decide (i < μ i)
  let Sgt := S.filter fun i => decide (μ i < i)
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : x < μ x := by simpa [Slt] using (Finset.mem_filter.mp hx1).2
    have h2 : μ x < x := by simpa [Sgt] using (Finset.mem_filter.mp hx2).2
    exact lt_asymm h1 h2
  have hunion : Slt ∪ Sgt = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Slt, Sgt, decide_eq_true_eq]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_or_gt_of_ne (hst.1.1 x).symm with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
  have hcard_eq : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun x _ => μ x) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hlt⟩
      simp only [decide_eq_true_eq] at hlt
      exact Finset.mem_filter.mpr ⟨hmap x hxS, by rw [decide_eq_true_eq, hst.1.2 x]; exact hlt⟩
    · intro x₁ _ x₂ _ h
      have := congrArg μ h
      simpa [hst.1.2] using this
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hgt⟩
      simp only [decide_eq_true_eq] at hgt
      refine ⟨μ y, Finset.mem_filter.mpr ⟨hmap y hyS, ?_⟩, hst.1.2 y⟩
      rw [decide_eq_true_eq, hst.1.2 y]; exact hgt
  have heven : Even S.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    exact ⟨Sgt.card, rfl⟩
  rcases hodd with ⟨k, hk⟩
  rcases heven with ⟨m, hm⟩
  omega

/-- Concrete `n = 6` Irving '85 Phase-2 odd-rotation witness (`srWitness6`):
- `0 : 1 > 2 > 3 > 4 > 5`, `1 : 2 > 0 > 4 > 5 > 3`, `2 : 0 > 1 > 5 > 3 > 4`,
- `3 : 4 > 5 > 0 > 1 > 2`, `4 : 5 > 3 > 1 > 2 > 0`, `5 : 3 > 4 > 2 > 0 > 1`.
Phase 1 deletes all cross-block pairs `{0,1,2} × {3,4,5}`, leaving EVERY agent with 2 active
candidates (`[[1,2],[2,0],[0,1],[4,5],[5,3],[3,4]]`), yet Phase 2 isolates the odd self-dual
rotation `{0, 1, 2}` and certifies `¬ ∃ μ, IsStableRoommates srWitness6 μ`. -/
def srWitness6Rank : Fin 6 → Fin 6 → Nat
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 5 => 4 | 0, 0 => 5
  | 1, 2 => 0 | 1, 0 => 1 | 1, 4 => 2 | 1, 5 => 3 | 1, 3 => 4 | 1, 1 => 5
  | 2, 0 => 0 | 2, 1 => 1 | 2, 5 => 2 | 2, 3 => 3 | 2, 4 => 4 | 2, 2 => 5
  | 3, 4 => 0 | 3, 5 => 1 | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 4 | 3, 3 => 5
  | 4, 5 => 0 | 4, 3 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 0 => 4 | 4, 4 => 5
  | 5, 3 => 0 | 5, 4 => 1 | 5, 2 => 2 | 5, 0 => 3 | 5, 1 => 4 | 5, 5 => 5

/-- Concrete `n = 6` unsolvable `SRInst 6` witness with non-empty Phase-1 table and odd Phase-2 rotation. -/
def srWitness6 : SRInst 6 where
  rank := srWitness6Rank
  rank_inj := by decide

/-- Phase-1 reduced table for `srWitness6`: retains `{0,1,2}` triangle and `{3,4,5}` triangle
(every agent has degree `2 > 0`). -/
def srWitness6Phase1Table : SRTable 6 where
  active i j := decide (i ≠ j ∧ ((i.1 < 3 ∧ j.1 < 3) ∨ (3 ≤ i.1 ∧ 3 ≤ j.1)))
  irrefl i := by simp
  symm i j := by rw [Bool.eq_iff_iff]; simp [ne_comm, and_comm]

/-- Soundness of the Phase-1 table for `srWitness6`: every stable matching must stay inside
`srWitness6Phase1Table` (via `irving_phase1_deletion_sound` on top proposals `0→1, 1→2, 2→0,
3→4, 4→5, 5→3`). -/
theorem srWitness6_phase1_preserves_stable :
    ∀ μ : Fin 6 → Fin 6, IsStableRoommates srWitness6 μ → srWitness6Phase1Table.holdsMatching μ := by
  intro μ hst i
  -- In `srWitness6`, every agent's top two partners strictly prefer each other over the other
  -- 3-block: if `i < 3` is matched to `j ≥ 3`, then `(i, next(i))` or `(prev(i), i)` blocks!
  -- Specifically, `0` proposes to `1` (`rank 1 0 = 1 < 2, 3, 4`), so `1` cannot match `≥ 3`, etc.
  have hno_cross : ∀ u : Fin 6, (u.1 < 3 → (μ u).1 < 3) ∧ (3 ≤ u.1 → 3 ≤ (μ u).1) := by
    have hprop : ∀ a b : Fin 6, srWitness6.rank a b = 0 →
        ∀ c : Fin 6, srWitness6.rank b a < srWitness6.rank b c → μ b ≠ c := by
      intro a b hab c hbc hμb
      have hne : a ≠ b := by
        intro heq; subst heq; fin_cases a <;> simp [srWitness6, srWitness6Rank] at hab
      have hμa_ne : μ a ≠ b := by
        intro hμa
        have hba : μ b = a := by rw [← hμa, hst.1.2 a]
        rw [hμb] at hba; subst hba; omega
      have hrank_a : srWitness6.rank a b < srWitness6.rank a (μ a) := by
        have hne_r : srWitness6.rank a b ≠ srWitness6.rank a (μ a) := fun h =>
          hμa_ne (srWitness6.rank_inj a b (μ a) hne.symm (hst.1.1 a) h).symm
        rw [hab] at hne_r ⊢; omega
      exact hst.2 a b hne ⟨hrank_a, by rw [hμb]; exact hbc⟩
    intro u
    fin_cases u
    · refine ⟨fun _ => ?_, fun h => by dsimp only [] at h; omega⟩
      by_contra hge
      have hc : ∀ c : Fin 6, ¬ c.1 < 3 → srWitness6.rank 0 2 < srWitness6.rank 0 c := by decide
      exact hprop 2 0 rfl (μ 0) (hc (μ 0) hge) rfl
    · refine ⟨fun _ => ?_, fun h => by dsimp only [] at h; omega⟩
      by_contra hge
      have hc : ∀ c : Fin 6, ¬ c.1 < 3 → srWitness6.rank 1 0 < srWitness6.rank 1 c := by decide
      exact hprop 0 1 rfl (μ 1) (hc (μ 1) hge) rfl
    · refine ⟨fun _ => ?_, fun h => by dsimp only [] at h; omega⟩
      by_contra hge
      have hc : ∀ c : Fin 6, ¬ c.1 < 3 → srWitness6.rank 2 1 < srWitness6.rank 2 c := by decide
      exact hprop 1 2 rfl (μ 2) (hc (μ 2) hge) rfl
    · refine ⟨fun h => by dsimp only [] at h; omega, fun _ => ?_⟩
      by_contra hlt
      have hc : ∀ c : Fin 6, ¬ 3 ≤ c.1 → srWitness6.rank 3 5 < srWitness6.rank 3 c := by decide
      exact hprop 5 3 rfl (μ 3) (hc (μ 3) hlt) rfl
    · refine ⟨fun h => by dsimp only [] at h; omega, fun _ => ?_⟩
      by_contra hlt
      have hc : ∀ c : Fin 6, ¬ 3 ≤ c.1 → srWitness6.rank 4 3 < srWitness6.rank 4 c := by decide
      exact hprop 3 4 rfl (μ 4) (hc (μ 4) hlt) rfl
    · refine ⟨fun h => by dsimp only [] at h; omega, fun _ => ?_⟩
      by_contra hlt
      have hc : ∀ c : Fin 6, ¬ 3 ≤ c.1 → srWitness6.rank 5 4 < srWitness6.rank 5 c := by decide
      exact hprop 4 5 rfl (μ 5) (hc (μ 5) hlt) rfl
  dsimp only [srWitness6Phase1Table]
  rw [decide_eq_true_eq]
  refine ⟨(hst.1.1 i).symm, ?_⟩
  by_cases hi : i.1 < 3
  · exact Or.inl ⟨hi, (hno_cross i).1 hi⟩
  · exact Or.inr ⟨by omega, (hno_cross i).2 (by omega)⟩

/-- Feasible `n = 6` Stable Roommates instance (`srWitness6Yes`) with a `decide`-verified stable
roommates matching (`0↔1, 2↔3, 4↔5`). -/
def srWitness6YesRank : Fin 6 → Fin 6 → Nat
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 5 => 4 | 0, 0 => 5
  | 1, 0 => 0 | 1, 2 => 1 | 1, 4 => 2 | 1, 5 => 3 | 1, 3 => 4 | 1, 1 => 5
  | 2, 3 => 0 | 2, 0 => 1 | 2, 1 => 2 | 2, 5 => 3 | 2, 4 => 4 | 2, 2 => 5
  | 3, 2 => 0 | 3, 4 => 1 | 3, 5 => 2 | 3, 0 => 3 | 3, 1 => 4 | 3, 3 => 5
  | 4, 5 => 0 | 4, 3 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 0 => 4 | 4, 4 => 5
  | 5, 4 => 0 | 5, 3 => 1 | 5, 2 => 2 | 5, 0 => 3 | 5, 1 => 4 | 5, 5 => 5

/-- Feasible `n = 6` `SRInst 6` contrast instance admitting a stable roommates matching. -/
def srWitness6Yes : SRInst 6 where
  rank := srWitness6YesRank
  rank_inj := by decide

/-- Explicit stable roommates matching `0↔1, 2↔3, 4↔5` for `srWitness6Yes`. -/
def srWitness6YesMatching : Fin 6 → Fin 6
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

/-- **`Irving '85` Concrete `n = 6` Phase-2 Odd-Rotation Witness Theorem:**
1. After Phase 1 on `srWitness6`, every one of the `6` agents retains `2` active candidates
   (zero empty lists after Phase 1);
2. Yet `{0, 1, 2}` is an odd (`card = 3`) closed Phase-2 rotation in `srWitness6Phase1Table`,
   proving `¬ ∃ μ, IsStableRoommates srWitness6 μ`;
3. Contrasted with feasible `srWitness6Yes`, which admits the explicit stable matching
   `srWitness6YesMatching`. -/
theorem irving85_phase2_odd_rotation_witness :
    (∀ i : Fin 6, ∃ j : Fin 6, srWitness6Phase1Table.active i j = true) ∧
    (¬ ∃ μ : Fin 6 → Fin 6, IsStableRoommates srWitness6 μ) ∧
    IsStableRoommates srWitness6Yes srWitness6YesMatching := by
  refine ⟨by decide, ?_, by dsimp only [IsStableRoommates, IsPerfectMatching]; decide⟩
  exact irving_odd_closed_subset_infeasible srWitness6 srWitness6Phase1Table
    srWitness6_phase1_preserves_stable ({0, 1, 2} : Finset (Fin 6))
    (by decide) (by decide)

/-! ## Section 2: `Ronn '90` Stable Roommates with Ties `SRT` (`NP`-Complete) -/

/-- Stable Roommates with Ties (`SRT`) instance on `n` agents: weak preference rankings where ties
(`rank i a = rank i b` for `a ≠ b`) are permitted. -/
structure SRTInst (n : Nat) where
  -- Weak preference rank of agent `i` for agent `j` (smaller is strictly preferred; equal = tied).
  rank : Fin n → Fin n → Nat

/-- Weak stability for Stable Roommates with Ties (`Ronn '90`, `StableRoommatesWithTiesWanted.lean`):
no pair `{i, j}` strictly prefers each other over their assigned partners. -/
def IsWeaklyStableSRT {n : Nat} (inst : SRTInst n) (μ : Fin n → Fin n) : Prop :=
  IsPerfectMatching μ ∧
    ∀ i j : Fin n, i ≠ j →
      ¬ (inst.rank i j < inst.rank i (μ i) ∧ inst.rank j i < inst.rank j (μ j))

/-- Concrete `n = 4` strict cyclic instance (`0: 1>2>3`, `1: 2>0>3`, `2: 0>1>3`, `3: 0>1>2`) with
NO weakly stable matching. -/
def srtStrict4 : SRTInst 4 where
  rank
    | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 0 => 3
    | 1, 2 => 0 | 1, 0 => 1 | 1, 3 => 2 | 1, 1 => 3
    | 2, 0 => 0 | 2, 1 => 1 | 2, 3 => 2 | 2, 2 => 3
    | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 3

/-- Concrete `n = 4` single-tie perturbation of `srtStrict4`: agent `0` ties `1 ~ 2` (`rank 0 2 = 0`),
making `{(0, 2), (1, 3)}` weakly stable. -/
def srtTied4 : SRTInst 4 where
  rank
    | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 2 | 0, 0 => 3
    | 1, 2 => 0 | 1, 0 => 1 | 1, 3 => 2 | 1, 1 => 3
    | 2, 0 => 0 | 2, 1 => 1 | 2, 3 => 2 | 2, 2 => 3
    | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 3

/-- Explicit weakly stable matching `0↔2, 1↔3` for the single-tie instance `srtTied4`. -/
def srtTied4Matching : Fin 4 → Fin 4
  | 0 => 2 | 2 => 0 | 1 => 3 | 3 => 1

/-- **Concrete `n = 4` Tie-Flip Witness (`srtTieFlip4_witness`):**
`srtStrict4` admits no weakly stable matching, whereas adding a single tie (`0 : 1 ~ 2`) in
`srtTied4` admits the weakly stable matching `{(0, 2), (1, 3)}`. -/
theorem srtTieFlip4_witness :
    (¬ ∃ μ : Fin 4 → Fin 4, IsWeaklyStableSRT srtStrict4 μ) ∧
    IsWeaklyStableSRT srtTied4 srtTied4Matching := by
  refine ⟨?_, by dsimp only [IsWeaklyStableSRT, IsPerfectMatching]; decide⟩
  rintro ⟨μ, hst⟩
  -- Whichever of `{0, 1, 2}` matches `3`, the remaining pair creates a blocking pair!
  have h3 : μ 3 = 0 ∨ μ 3 = 1 ∨ μ 3 = 2 := by
    have hne := hst.1.1 3
    generalize h : μ 3 = x at hne ⊢
    fin_cases x <;> simp at hne ⊢
  rcases h3 with h0 | h1 | h2
  · have hμ0 : μ 0 = 3 := by rw [← h0, hst.1.2 3]
    have hμ2 : μ 2 = 1 := by
      have hne2 := hst.1.1 2
      have hne0 : μ 2 ≠ 0 := fun h => by have := congrArg μ h; rw [hst.1.2, hμ0] at this; cases this
      have hne3 : μ 2 ≠ 3 := fun h => by have := congrArg μ h; rw [hst.1.2, h0] at this; cases this
      generalize h : μ 2 = x at hne2 hne0 hne3 ⊢
      fin_cases x <;> simp at hne2 hne0 hne3 ⊢
    exact hst.2 0 2 (by decide) ⟨by rw [hμ0]; decide, by rw [hμ2]; decide⟩
  · have hμ1 : μ 1 = 3 := by rw [← h1, hst.1.2 3]
    have hμ0 : μ 0 = 2 := by
      have hne0 := hst.1.1 0
      have hne1 : μ 0 ≠ 1 := fun h => by have := congrArg μ h; rw [hst.1.2, hμ1] at this; cases this
      have hne3 : μ 0 ≠ 3 := fun h => by have := congrArg μ h; rw [hst.1.2, h1] at this; cases this
      generalize h : μ 0 = x at hne0 hne1 hne3 ⊢
      fin_cases x <;> simp at hne0 hne1 hne3 ⊢
    exact hst.2 1 0 (by decide) ⟨by rw [hμ1]; decide, by rw [hμ0]; decide⟩
  · have hμ2 : μ 2 = 3 := by rw [← h2, hst.1.2 3]
    have hμ1 : μ 1 = 0 := by
      have hne1 := hst.1.1 1
      have hne2 : μ 1 ≠ 2 := fun h => by have := congrArg μ h; rw [hst.1.2, hμ2] at this; cases this
      have hne3 : μ 1 ≠ 3 := fun h => by have := congrArg μ h; rw [hst.1.2, h2] at this; cases this
      generalize h : μ 1 = x at hne1 hne2 hne3 ⊢
      fin_cases x <;> simp at hne1 hne2 hne3 ⊢
    exact hst.2 2 1 (by decide) ⟨by rw [hμ2]; decide, by rw [hμ1]; decide⟩

/-! ### Explicit Polynomial-Size Reduction `3-SAT → SRT` (`Ronn '90`) -/

/-- Ring slot count per variable (`S = max 2 (3 * m)` so `S ≥ 2` and every literal slot `(j, t)`
receives a unique index `3 * j + t < S`). -/
def srtRingSlots (φ : Formula3SAT) : Nat :=
  max 2 (3 * φ.clauses.length)

/-- Total number of agents in `reduce3SATToSRT φ`: `2 * S` ring agents per variable plus `6`
agents `{c_0, c_1, c_2, g, h, k}` per clause. -/
def srtNumAgents (φ : Formula3SAT) : Nat :=
  φ.numVars * (2 * srtRingSlots φ) + 6 * φ.clauses.length

/-- The total agent count `srtNumAgents φ` is always even. -/
theorem srtNumAgents_even (φ : Formula3SAT) : Even (srtNumAgents φ) :=
  ⟨φ.numVars * srtRingSlots φ + 3 * φ.clauses.length, by
    dsimp only [srtNumAgents]; ring⟩

/-- Quadratic polynomial agent-count bound `srtNumAgents φ ≤ 6 * φ.size * φ.size`. -/
theorem srtNumAgents_size_le (φ : Formula3SAT) : srtNumAgents φ ≤ 6 * φ.size * φ.size := by
  dsimp only [srtNumAgents, srtRingSlots, Formula3SAT.size]
  have hS : max 2 (3 * φ.clauses.length) ≤ 3 * (φ.numVars + φ.clauses.length + 1) := by omega
  have h1 : φ.numVars * (2 * max 2 (3 * φ.clauses.length)) ≤
      φ.numVars * (6 * (φ.numVars + φ.clauses.length + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 6 * φ.clauses.length ≤ 6 * (φ.numVars + φ.clauses.length + 1) := by omega
  nlinarith

/-- Extract the `t`-th literal (`t ∈ {0, 1, 2}`) of a `Clause3 n`. -/
def clauseLitAt {n : Nat} (c : Clause3 n) (t : Fin 3) : Lit3 n :=
  match t with
  | ⟨0, _⟩ => c.l1
  | ⟨1, _⟩ => c.l2
  | ⟨2, _⟩ => c.l3

/-- Ring agent `p_{v, s}` (`side = 0`) or `q_{v, s}` (`side = 1`) inside `Fin (srtNumAgents φ)`. -/
def srtRingId (φ : Formula3SAT) (v : Fin φ.numVars) (s : Fin (srtRingSlots φ)) (side : Fin 2) :
    Fin (srtNumAgents φ) :=
  ⟨v.1 * (2 * srtRingSlots φ) + (2 * s.1 + side.1), by
    dsimp only [srtNumAgents]
    have h1 : (v.1 + 1) * (2 * srtRingSlots φ) ≤ φ.numVars * (2 * srtRingSlots φ) :=
      Nat.mul_le_mul_right _ v.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- Clause agent `(j, loc)` where `loc ∈ {0, 1, 2}` are `c_{j,0}, c_{j,1}, c_{j,2}` and
`loc ∈ {3, 4, 5}` are the 3-cycle lock `{g_j, h_j, k_j}`. -/
def srtClauseId (φ : Formula3SAT) (j : Fin φ.clauses.length) (loc : Fin 6) :
    Fin (srtNumAgents φ) :=
  ⟨φ.numVars * (2 * srtRingSlots φ) + (6 * j.1 + loc.1), by
    dsimp only [srtNumAgents]
    have h1 : (j.1 + 1) * 6 ≤ φ.clauses.length * 6 := Nat.mul_le_mul_right _ j.2
    omega⟩

/-- Ring owner agent for literal `(j, t)`: `p_{v, 3j+t}` if positive, `q_{v, 3j+t}` if negative. -/
def srtLitOwner (φ : Formula3SAT) (j : Fin φ.clauses.length) (t : Fin 3) :
    Fin (srtNumAgents φ) :=
  let lt := clauseLitAt (φ.clauses[j.1]'j.2) t
  let s : Fin (srtRingSlots φ) := ⟨3 * j.1 + t.1, by dsimp only [srtRingSlots]; omega⟩
  srtRingId φ lt.var s (if lt.pos then ⟨0, by decide⟩ else ⟨1, by decide⟩)

/-- Next slot `(s + 1) % S` on a variable ring. -/
def srtNextSlot (φ : Formula3SAT) (s : Fin (srtRingSlots φ)) : Fin (srtRingSlots φ) :=
  ⟨(s.1 + 1) % srtRingSlots φ, Nat.mod_lt _ (by dsimp only [srtRingSlots]; omega)⟩

/-- Previous slot `(s + S - 1) % S` on a variable ring. -/
def srtPrevSlot (φ : Formula3SAT) (s : Fin (srtRingSlots φ)) : Fin (srtRingSlots φ) :=
  ⟨(s.1 + srtRingSlots φ - 1) % srtRingSlots φ, Nat.mod_lt _ (by dsimp only [srtRingSlots]; omega)⟩

private theorem srtNextSlot_prev (φ : Formula3SAT) (s : Fin (srtRingSlots φ)) :
    srtNextSlot φ (srtPrevSlot φ s) = s := by
  apply Fin.ext
  dsimp only [srtNextSlot, srtPrevSlot]
  have hS : 2 ≤ srtRingSlots φ := le_max_left 2 _
  have hs : s.1 < srtRingSlots φ := s.2
  by_cases hs0 : s.1 = 0
  · have hlt1 : srtRingSlots φ - 1 < srtRingSlots φ := by omega
    rw [hs0, Nat.zero_add, Nat.mod_eq_of_lt hlt1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have h1 : s.1 + srtRingSlots φ - 1 = srtRingSlots φ + (s.1 - 1) := by omega
    have hlt2 : s.1 - 1 < srtRingSlots φ := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2, Nat.sub_add_cancel (by omega),
      Nat.mod_eq_of_lt hs]

private theorem srtPrevSlot_next (φ : Formula3SAT) (s : Fin (srtRingSlots φ)) :
    srtPrevSlot φ (srtNextSlot φ s) = s := by
  apply Fin.ext
  dsimp only [srtNextSlot, srtPrevSlot]
  have hS : 2 ≤ srtRingSlots φ := le_max_left 2 _
  have hs : s.1 < srtRingSlots φ := s.2
  by_cases hlast : s.1 + 1 = srtRingSlots φ
  · have hlt1 : srtRingSlots φ - 1 < srtRingSlots φ := by omega
    rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt hlt1]; omega
  · have hlt3 : s.1 + 1 < srtRingSlots φ := by omega
    rw [Nat.mod_eq_of_lt hlt3]
    have h1 : s.1 + 1 + srtRingSlots φ - 1 = srtRingSlots φ + s.1 := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hs]

private theorem srtNextSlot_ne_self (φ : Formula3SAT) (s : Fin (srtRingSlots φ)) :
    srtNextSlot φ s ≠ s := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [srtNextSlot] at hv
  have hS : 2 ≤ srtRingSlots φ := le_max_left 2 _
  have hs : s.1 < srtRingSlots φ := s.2
  by_cases hlast : s.1 + 1 = srtRingSlots φ
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Check whether `y` is the unique literal clause agent `c_{j, t}` owned by ring node `(v, s, side)`. -/
def srtRingSlotClauseOpt (φ : Formula3SAT) (v : Fin φ.numVars) (s : Fin (srtRingSlots φ))
    (side : Fin 2) : Option (Fin (srtNumAgents φ)) :=
  if hlt : s.1 < 3 * φ.clauses.length then
    let j : Fin φ.clauses.length := ⟨s.1 / 3, by omega⟩
    let t : Fin 3 := ⟨s.1 % 3, Nat.mod_lt _ (by decide)⟩
    let lt := clauseLitAt (φ.clauses[j.1]'j.2) t
    if lt.var = v ∧ (if lt.pos then (0 : Nat) else 1) = side.1 then
      some (srtClauseId φ j ⟨t.1, by omega⟩)
    else none
  else none

/-- Explicit polynomial-size `Ronn '90` reduction `Formula3SAT → SRTInst (srtNumAgents φ)`:
- Ring agent `p_{v,s}` (`side = 0`): `q_{v,s}` (`0`) `>` owned `c_{j,t}` (`1`) `>` `q_{v,s-1}` (`2`) `>` rest (`10`).
- Ring agent `q_{v,s}` (`side = 1`): `p_{v,s+1}` (`0`) `>` owned `c_{j,t}` (`1`) `>` `p_{v,s}` (`2`) `>` rest (`10`).
- Clause literal `c_{j,t}` (`loc < 3`): other two `c_{j,t'}` (`0`, tied) `>` `srtLitOwner j t` (`1`)
  `>` `g_j` (`2`) `>` rest (`10`).
- Clause lock `g_j` (`loc = 3`): `{c_{j,0}, c_{j,1}, c_{j,2}}` (`0`, tied) `>` `h_j` (`1`)
  `>` `k_j` (`2`) `>` rest (`10`).
- Clause lock `h_j` (`loc = 4`): `k_j` (`0`) `>` `g_j` (`1`) `>` rest (`10`).
- Clause lock `k_j` (`loc = 5`): `g_j` (`0`) `>` `h_j` (`1`) `>` rest (`10`). -/
def reduce3SATToSRT (φ : Formula3SAT) : SRTInst (srtNumAgents φ) where
  rank x y :=
    let S := srtRingSlots φ
    let ringBound := φ.numVars * (2 * S)
    if hx : x.1 < ringBound then
      have hS : 0 < S := by dsimp only [S, srtRingSlots]; omega
      let v : Fin φ.numVars := ⟨x.1 / (2 * S), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)⟩
      let rem := x.1 % (2 * S)
      let s : Fin S := ⟨rem / 2, by
        have hrem : rem < 2 * S := Nat.mod_lt _ (by omega)
        omega⟩
      let side : Fin 2 := ⟨rem % 2, Nat.mod_lt _ (by decide)⟩
      if side.1 = 0 then
        if y = srtRingId φ v s ⟨1, by decide⟩ then 0
        else if srtRingSlotClauseOpt φ v s side = some y then 1
        else if y = srtRingId φ v (srtPrevSlot φ s) ⟨1, by decide⟩ then 2
        else 10
      else
        if y = srtRingId φ v (srtNextSlot φ s) ⟨0, by decide⟩ then 0
        else if srtRingSlotClauseOpt φ v s side = some y then 1
        else if y = srtRingId φ v s ⟨0, by decide⟩ then 2
        else 10
    else
      let off := x.1 - ringBound
      have hoff : off < 6 * φ.clauses.length := by
        have hxlt : x.1 < φ.numVars * (2 * srtRingSlots φ) + 6 * φ.clauses.length := x.2
        have hge : ¬ x.1 < φ.numVars * (2 * srtRingSlots φ) := hx
        dsimp only [off, ringBound, S]; omega
      let j : Fin φ.clauses.length := ⟨off / 6, by omega⟩
      let loc := off % 6
      if hloc : loc < 3 then
        let t : Fin 3 := ⟨loc, hloc⟩
        if y = srtClauseId φ j ⟨0, by decide⟩ ∧ loc ≠ 0 then 0
        else if y = srtClauseId φ j ⟨1, by decide⟩ ∧ loc ≠ 1 then 0
        else if y = srtClauseId φ j ⟨2, by decide⟩ ∧ loc ≠ 2 then 0
        else if y = srtLitOwner φ j t then 1
        else if y = srtClauseId φ j ⟨3, by decide⟩ then 2
        else 10
      else if loc = 3 then
        if y = srtClauseId φ j ⟨0, by decide⟩ ∨ y = srtClauseId φ j ⟨1, by decide⟩ ∨
           y = srtClauseId φ j ⟨2, by decide⟩ then 0
        else if y = srtClauseId φ j ⟨4, by decide⟩ then 1
        else if y = srtClauseId φ j ⟨5, by decide⟩ then 2
        else 10
      else if loc = 4 then
        if y = srtClauseId φ j ⟨5, by decide⟩ then 0
        else if y = srtClauseId φ j ⟨3, by decide⟩ then 1
        else 10
      else
        if y = srtClauseId φ j ⟨3, by decide⟩ then 0
        else if y = srtClauseId φ j ⟨4, by decide⟩ then 1
        else 10

private theorem srtRingId_ne_clauseId (φ : Formula3SAT) (v : Fin φ.numVars)
    (s : Fin (srtRingSlots φ)) (side : Fin 2) (j : Fin φ.clauses.length) (loc : Fin 6) :
    srtRingId φ v s side ≠ srtClauseId φ j loc := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [srtRingId, srtClauseId] at hv
  have h1 : (v.1 + 1) * (2 * srtRingSlots φ) ≤ φ.numVars * (2 * srtRingSlots φ) :=
    Nat.mul_le_mul_right _ v.2
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem srtRingId_inj (φ : Formula3SAT) {v₁ v₂ : Fin φ.numVars}
    {s₁ s₂ : Fin (srtRingSlots φ)} {sd₁ sd₂ : Fin 2}
    (h : srtRingId φ v₁ s₁ sd₁ = srtRingId φ v₂ s₂ sd₂) :
    v₁ = v₂ ∧ s₁ = s₂ ∧ sd₁ = sd₂ := by
  have hv := congrArg Fin.val h
  dsimp only [srtRingId] at hv
  have hS : 2 ≤ srtRingSlots φ := le_max_left 2 _
  have hr1 : 2 * s₁.1 + sd₁.1 < 2 * srtRingSlots φ := by omega
  have hr2 : 2 * s₂.1 + sd₂.1 < 2 * srtRingSlots φ := by omega
  have hv_eq : v₁.1 = v₂.1 := by
    have hq1 : (v₁.1 * (2 * srtRingSlots φ) + (2 * s₁.1 + sd₁.1)) / (2 * srtRingSlots φ) = v₁.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr1, Nat.add_zero]
    have hq2 : (v₂.1 * (2 * srtRingSlots φ) + (2 * s₂.1 + sd₂.1)) / (2 * srtRingSlots φ) = v₂.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr2, Nat.add_zero]
    rw [← hq1, hv, hq2]
  have hs_rem : 2 * s₁.1 + sd₁.1 = 2 * s₂.1 + sd₂.1 := by rw [hv_eq] at hv; omega
  exact ⟨Fin.ext hv_eq, Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem srtClauseId_inj (φ : Formula3SAT) {j₁ j₂ : Fin φ.clauses.length}
    {l₁ l₂ : Fin 6} (h : srtClauseId φ j₁ l₁ = srtClauseId φ j₂ l₂) :
    j₁ = j₂ ∧ l₁ = l₂ := by
  have hv := congrArg Fin.val h
  dsimp only [srtClauseId] at hv
  have hsub : 6 * j₁.1 + l₁.1 = 6 * j₂.1 + l₂.1 := by omega
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem rank_ring_p (φ : Formula3SAT) (v : Fin φ.numVars) (s : Fin (srtRingSlots φ))
    (y : Fin (srtNumAgents φ)) :
    (reduce3SATToSRT φ).rank (srtRingId φ v s ⟨0, by decide⟩) y =
      if y = srtRingId φ v s ⟨1, by decide⟩ then 0
      else if srtRingSlotClauseOpt φ v s ⟨0, by decide⟩ = some y then 1
      else if y = srtRingId φ v (srtPrevSlot φ s) ⟨1, by decide⟩ then 2
      else 10 := by
  have hS : 2 ≤ srtRingSlots φ := le_max_left 2 _
  have hlt : (srtRingId φ v s ⟨0, by decide⟩).1 < φ.numVars * (2 * srtRingSlots φ) := by
    dsimp only [srtRingId]
    have h1 : (v.1 + 1) * (2 * srtRingSlots φ) ≤ φ.numVars * (2 * srtRingSlots φ) :=
      Nat.mul_le_mul_right _ v.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv : (v.1 * (2 * srtRingSlots φ) + (2 * s.1 + 0)) / (2 * srtRingSlots φ) = v.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (v.1 * (2 * srtRingSlots φ) + (2 * s.1 + 0)) % (2 * srtRingSlots φ) = 2 * s.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only [reduce3SATToSRT]
  simp only [hlt, ↓reduceDIte]
  dsimp only [srtRingId]
  simp only [hdiv, hmod, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right, ↓reduceIte]
  rfl

private theorem rank_ring_q (φ : Formula3SAT) (v : Fin φ.numVars) (s : Fin (srtRingSlots φ))
    (y : Fin (srtNumAgents φ)) :
    (reduce3SATToSRT φ).rank (srtRingId φ v s ⟨1, by decide⟩) y =
      if y = srtRingId φ v (srtNextSlot φ s) ⟨0, by decide⟩ then 0
      else if srtRingSlotClauseOpt φ v s ⟨1, by decide⟩ = some y then 1
      else if y = srtRingId φ v s ⟨0, by decide⟩ then 2
      else 10 := by
  have hS : 2 ≤ srtRingSlots φ := le_max_left 2 _
  have hlt : (srtRingId φ v s ⟨1, by decide⟩).1 < φ.numVars * (2 * srtRingSlots φ) := by
    dsimp only [srtRingId]
    have h1 : (v.1 + 1) * (2 * srtRingSlots φ) ≤ φ.numVars * (2 * srtRingSlots φ) :=
      Nat.mul_le_mul_right _ v.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hdiv : (v.1 * (2 * srtRingSlots φ) + (2 * s.1 + 1)) / (2 * srtRingSlots φ) = v.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (v.1 * (2 * srtRingSlots φ) + (2 * s.1 + 1)) % (2 * srtRingSlots φ) = 2 * s.1 + 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsdiv : (2 * s.1 + 1) / 2 = s.1 := by omega
  have hsmod : (2 * s.1 + 1) % 2 = 1 := by omega
  dsimp only [reduce3SATToSRT]
  simp only [hlt, ↓reduceDIte]
  dsimp only [srtRingId]
  simp only [hdiv, hmod, hsdiv, hsmod, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  rfl

private theorem rank_clause_c (φ : Formula3SAT) (j : Fin φ.clauses.length) (t : Fin 3)
    (y : Fin (srtNumAgents φ)) :
    (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨t.1, by omega⟩) y =
      if y = srtClauseId φ j ⟨0, by decide⟩ ∧ t.1 ≠ 0 then 0
      else if y = srtClauseId φ j ⟨1, by decide⟩ ∧ t.1 ≠ 1 then 0
      else if y = srtClauseId φ j ⟨2, by decide⟩ ∧ t.1 ≠ 2 then 0
      else if y = srtLitOwner φ j t then 1
      else if y = srtClauseId φ j ⟨3, by decide⟩ then 2
      else 10 := by
  have hge : ¬ ((srtClauseId φ j ⟨t.1, by omega⟩).1 < φ.numVars * (2 * srtRingSlots φ)) := by
    dsimp only [srtClauseId]; omega
  dsimp only [reduce3SATToSRT]
  simp only [hge, ↓reduceDIte]
  dsimp only [srtClauseId]
  have hsub : φ.numVars * (2 * srtRingSlots φ) + (6 * j.1 + t.1) -
      φ.numVars * (2 * srtRingSlots φ) = 6 * j.1 + t.1 := Nat.add_sub_cancel_left _ _
  have hdiv : (6 * j.1 + t.1) / 6 = j.1 := by omega
  have hmod : (6 * j.1 + t.1) % 6 = t.1 := by omega
  simp only [hsub, hdiv, hmod, t.2, ↓reduceDIte, Fin.eta]
  rfl

private theorem rank_clause_g (φ : Formula3SAT) (j : Fin φ.clauses.length)
    (y : Fin (srtNumAgents φ)) :
    (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨3, by decide⟩) y =
      if y = srtClauseId φ j ⟨0, by decide⟩ ∨ y = srtClauseId φ j ⟨1, by decide⟩ ∨
         y = srtClauseId φ j ⟨2, by decide⟩ then 0
      else if y = srtClauseId φ j ⟨4, by decide⟩ then 1
      else if y = srtClauseId φ j ⟨5, by decide⟩ then 2
      else 10 := by
  have hge : ¬ ((srtClauseId φ j ⟨3, by decide⟩).1 < φ.numVars * (2 * srtRingSlots φ)) := by
    dsimp only [srtClauseId]; omega
  dsimp only [reduce3SATToSRT]
  simp only [hge, ↓reduceDIte]
  dsimp only [srtClauseId]
  have hsub : φ.numVars * (2 * srtRingSlots φ) + (6 * j.1 + 3) -
      φ.numVars * (2 * srtRingSlots φ) = 6 * j.1 + 3 := Nat.add_sub_cancel_left _ _
  have hdiv : (6 * j.1 + 3) / 6 = j.1 := by omega
  have hmod : (6 * j.1 + 3) % 6 = 3 := by omega
  simp only [hsub, hdiv, hmod, show ¬ (3 < 3) by decide, ↓reduceDIte, ↓reduceIte]
  rfl

private theorem rank_clause_h (φ : Formula3SAT) (j : Fin φ.clauses.length)
    (y : Fin (srtNumAgents φ)) :
    (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨4, by decide⟩) y =
      if y = srtClauseId φ j ⟨5, by decide⟩ then 0
      else if y = srtClauseId φ j ⟨3, by decide⟩ then 1
      else 10 := by
  have hge : ¬ ((srtClauseId φ j ⟨4, by decide⟩).1 < φ.numVars * (2 * srtRingSlots φ)) := by
    dsimp only [srtClauseId]; omega
  dsimp only [reduce3SATToSRT]
  simp only [hge, ↓reduceDIte]
  dsimp only [srtClauseId]
  have hsub : φ.numVars * (2 * srtRingSlots φ) + (6 * j.1 + 4) -
      φ.numVars * (2 * srtRingSlots φ) = 6 * j.1 + 4 := Nat.add_sub_cancel_left _ _
  have hdiv : (6 * j.1 + 4) / 6 = j.1 := by omega
  have hmod : (6 * j.1 + 4) % 6 = 4 := by omega
  simp only [hsub, hdiv, hmod, show ¬ (4 < 3) by decide, show (4 : Nat) ≠ 3 by decide,
    ↓reduceDIte, ↓reduceIte]
  rfl

private theorem rank_clause_k (φ : Formula3SAT) (j : Fin φ.clauses.length)
    (y : Fin (srtNumAgents φ)) :
    (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨5, by decide⟩) y =
      if y = srtClauseId φ j ⟨3, by decide⟩ then 0
      else if y = srtClauseId φ j ⟨4, by decide⟩ then 1
      else 10 := by
  have hge : ¬ ((srtClauseId φ j ⟨5, by decide⟩).1 < φ.numVars * (2 * srtRingSlots φ)) := by
    dsimp only [srtClauseId]; omega
  dsimp only [reduce3SATToSRT]
  simp only [hge, ↓reduceDIte]
  dsimp only [srtClauseId]
  have hsub : φ.numVars * (2 * srtRingSlots φ) + (6 * j.1 + 5) -
      φ.numVars * (2 * srtRingSlots φ) = 6 * j.1 + 5 := Nat.add_sub_cancel_left _ _
  have hdiv : (6 * j.1 + 5) / 6 = j.1 := by omega
  have hmod : (6 * j.1 + 5) % 6 = 5 := by omega
  simp only [hsub, hdiv, hmod, show ¬ (5 < 3) by decide, show (5 : Nat) ≠ 3 by decide,
    show (5 : Nat) ≠ 4 by decide, ↓reduceDIte, ↓reduceIte]
  rfl

private theorem srtRingSlotClauseOpt_eq_some_iff (φ : Formula3SAT) (v : Fin φ.numVars)
    (s : Fin (srtRingSlots φ)) (side : Fin 2) (y : Fin (srtNumAgents φ)) :
    srtRingSlotClauseOpt φ v s side = some y ↔
      ∃ (j : Fin φ.clauses.length) (t : Fin 3),
        s.1 = 3 * j.1 + t.1 ∧ y = srtClauseId φ j ⟨t.1, by omega⟩ ∧
        srtLitOwner φ j t = srtRingId φ v s side := by
  dsimp only [srtRingSlotClauseOpt]
  constructor
  · intro h
    by_cases hlt : s.1 < 3 * φ.clauses.length
    · simp only [hlt, ↓reduceDIte] at h
      set j : Fin φ.clauses.length := ⟨s.1 / 3, by omega⟩
      set t : Fin 3 := ⟨s.1 % 3, Nat.mod_lt _ (by decide)⟩
      set lt := clauseLitAt (φ.clauses[j.1]'j.2) t
      by_cases hc : lt.var = v ∧ (if lt.pos then (0 : Nat) else 1) = side.1
      · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h
        refine ⟨j, t, by dsimp only [j, t]; omega, h.symm, ?_⟩
        dsimp only [srtLitOwner]
        have hs_eq : (⟨3 * j.1 + t.1, by dsimp only [srtRingSlots]; omega⟩ : Fin (srtRingSlots φ)) = s :=
          Fin.ext (by dsimp only [j, t]; omega)
        have hsd_eq : (if lt.pos then (⟨0, by decide⟩ : Fin 2) else ⟨1, by decide⟩) = side := by
          apply Fin.ext; cases hp : lt.pos <;> simpa [hp] using hc.2
        change srtRingId φ lt.var _ _ = srtRingId φ v s side
        rw [hc.1, hs_eq, hsd_eq]
      · simp only [hc, ↓reduceIte] at h; cases h
    · simp only [hlt, ↓reduceDIte] at h; cases h
  · rintro ⟨j, t, hs, hy, hown⟩
    have hlt : s.1 < 3 * φ.clauses.length := by omega
    simp only [hlt, ↓reduceDIte]
    have hj_eq : (⟨s.1 / 3, by omega⟩ : Fin φ.clauses.length) = j := Fin.ext (by dsimp only []; omega)
    have ht_eq : (⟨s.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = t := Fin.ext (by dsimp only []; omega)
    dsimp only [srtLitOwner] at hown
    obtain ⟨hv_eq, _, hsd_eq⟩ := srtRingId_inj φ hown
    have hcond : (clauseLitAt (φ.clauses[s.1 / 3]'(by omega)) ⟨s.1 % 3, Nat.mod_lt _ (by decide)⟩).var = v ∧
        (if (clauseLitAt (φ.clauses[s.1 / 3]'(by omega)) ⟨s.1 % 3, Nat.mod_lt _ (by decide)⟩).pos then
          (0 : Nat) else 1) = side.1 := by
      have hcl_eq : φ.clauses[s.1 / 3]'(by omega) = φ.clauses[j.1]'j.2 := by
        congr 1; omega
      have hlit_eq : clauseLitAt (φ.clauses[s.1 / 3]'(by omega)) ⟨s.1 % 3, Nat.mod_lt _ (by decide)⟩ =
          clauseLitAt (φ.clauses[j.1]'j.2) t := by
        rw [hcl_eq, ht_eq]
      rw [hlit_eq]
      refine ⟨hv_eq, ?_⟩
      have := congrArg Fin.val hsd_eq
      cases hp : (clauseLitAt (φ.clauses[j.1]'j.2) t).pos <;> simpa [hp] using this
    simp only [hcond, and_self, ↓reduceIte, Option.some.injEq]
    rw [hy]; apply Fin.ext; dsimp only [srtClauseId]; omega

private theorem rank_clause_c_other (φ : Formula3SAT) (j : Fin φ.clauses.length)
    (a b : Fin 3) (hab : a ≠ b) :
    (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨a.1, by omega⟩)
      (srtClauseId φ j ⟨b.1, by omega⟩) = 0 := by
  rw [rank_clause_c]
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have hb := b.2
  rcases (show b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 by omega) with hb0 | hb1 | hb2
  · have h1 : srtClauseId φ j ⟨b.1, by omega⟩ = srtClauseId φ j ⟨0, by decide⟩ := by
      congr 1; exact Fin.ext hb0
    have h2 : a.1 ≠ 0 := by omega
    simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  · have h1 : srtClauseId φ j ⟨b.1, by omega⟩ = srtClauseId φ j ⟨1, by decide⟩ := by
      congr 1; exact Fin.ext hb1
    have h2 : a.1 ≠ 1 := by omega
    simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, ite_self]
  · have h1 : srtClauseId φ j ⟨b.1, by omega⟩ = srtClauseId φ j ⟨2, by decide⟩ := by
      congr 1; exact Fin.ext hb2
    have h2 : a.1 ≠ 2 := by omega
    simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, ite_self]

/-- Forward direction of `Ronn '90` (`Satisfiable3SAT φ → ∃ μ, IsWeaklyStableSRT`). -/
private theorem reduce3SATToSRT_forward (φ : Formula3SAT) :
    Satisfiable3SAT φ → ∃ μ : Fin (srtNumAgents φ) → Fin (srtNumAgents φ),
      IsWeaklyStableSRT (reduce3SATToSRT φ) μ := by
    rintro ⟨a, ha⟩
    -- For each clause `j`, deterministically select the first true literal index `t*(j) ∈ Fin 3`.
    let trueIdx (j : Fin φ.clauses.length) : Fin 3 :=
      if evalLit3 a (φ.clauses[j.1]'j.2).l1 then ⟨0, by decide⟩
      else if evalLit3 a (φ.clauses[j.1]'j.2).l2 then ⟨1, by decide⟩
      else ⟨2, by decide⟩
    have htrueIdx : ∀ j : Fin φ.clauses.length,
        evalLit3 a (clauseLitAt (φ.clauses[j.1]'j.2) (trueIdx j)) = true := by
      intro j
      have hcl := (evalClause3_eq_true_iff a (φ.clauses[j.1]'j.2)).mp (ha _ (List.getElem_mem j.2))
      dsimp only [trueIdx]
      by_cases h1 : evalLit3 a (φ.clauses[j.1]'j.2).l1 = true
      · simp only [h1, ↓reduceIte]; exact h1
      · by_cases h2 : evalLit3 a (φ.clauses[j.1]'j.2).l2 = true
        · simp only [h1, Bool.false_eq_true, h2, ↓reduceIte]; exact h2
        · have h3 : evalLit3 a (φ.clauses[j.1]'j.2).l3 = true := by
            rcases hcl with hc | hc | hc
            · exact absurd hc h1
            · exact absurd hc h2
            · exact hc
          simp [h1, h2]; exact h3
    let S := srtRingSlots φ
    let ringBound := φ.numVars * (2 * S)
    let μ : Fin (srtNumAgents φ) → Fin (srtNumAgents φ) := fun x =>
      if hx : x.1 < ringBound then
        have hS : 0 < S := by dsimp only [S, srtRingSlots]; omega
        let v : Fin φ.numVars := ⟨x.1 / (2 * S), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)⟩
        let rem := x.1 % (2 * S)
        let s : Fin S := ⟨rem / 2, by have := Nat.mod_lt x.1 (by omega : 0 < 2 * S); omega⟩
        let side := rem % 2
        if a v then
          if side = 0 then srtRingId φ v s ⟨1, by decide⟩ else srtRingId φ v s ⟨0, by decide⟩
        else
          if side = 0 then srtRingId φ v (srtPrevSlot φ s) ⟨1, by decide⟩
          else srtRingId φ v (srtNextSlot φ s) ⟨0, by decide⟩
      else
        let off := x.1 - ringBound
        have hoff : off < 6 * φ.clauses.length := by
          have hxlt : x.1 < φ.numVars * (2 * srtRingSlots φ) + 6 * φ.clauses.length := x.2
          have hge : ¬ x.1 < φ.numVars * (2 * srtRingSlots φ) := hx
          dsimp only [off, ringBound, S]; omega
        let j : Fin φ.clauses.length := ⟨off / 6, by omega⟩
        let loc := off % 6
        let t0 := (trueIdx j).1
        if loc = 4 then srtClauseId φ j ⟨5, by decide⟩
        else if loc = 5 then srtClauseId φ j ⟨4, by decide⟩
        else if loc = 3 then srtClauseId φ j ⟨t0, by omega⟩
        else if loc = t0 then srtClauseId φ j ⟨3, by decide⟩
        else if loc = 0 then srtClauseId φ j ⟨if t0 = 1 then 2 else 1, by split_ifs <;> decide⟩
        else if loc = 1 then srtClauseId φ j ⟨if t0 = 0 then 2 else 0, by split_ifs <;> decide⟩
        else srtClauseId φ j ⟨if t0 = 0 then 1 else 0, by split_ifs <;> decide⟩
    have hμ_p : ∀ v s, μ (srtRingId φ v s ⟨0, by decide⟩) =
        if a v then srtRingId φ v s ⟨1, by decide⟩ else srtRingId φ v (srtPrevSlot φ s) ⟨1, by decide⟩ := by
      intro v s
      have hS : 2 ≤ srtRingSlots φ := le_max_left 2 _
      have hlt : (srtRingId φ v s ⟨0, by decide⟩).1 < ringBound := by
        dsimp only [srtRingId, ringBound, S]
        have h1 : (v.1 + 1) * (2 * srtRingSlots φ) ≤ φ.numVars * (2 * srtRingSlots φ) :=
          Nat.mul_le_mul_right _ v.2
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hdiv : (srtRingId φ v s ⟨0, by decide⟩).1 / (2 * S) = v.1 := by
        dsimp only [srtRingId, S]
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (srtRingId φ v s ⟨0, by decide⟩).1 % (2 * S) = 2 * s.1 := by
        dsimp only [srtRingId, S]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      dsimp only [μ]; simp only [hlt, ↓reduceDIte]
      have hv_fin : (⟨(srtRingId φ v s ⟨0, by decide⟩).1 / (2 * S),
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩ : Fin φ.numVars) = v :=
        Fin.ext hdiv
      have hs_fin : (⟨(srtRingId φ v s ⟨0, by decide⟩).1 % (2 * S) / 2, by
          have := Nat.mod_lt (srtRingId φ v s ⟨0, by decide⟩).1 (by dsimp only [S]; omega : 0 < 2 * S)
          omega⟩ : Fin S) = s :=
        Fin.ext (by dsimp only []; rw [hmod]; exact Nat.mul_div_right _ (by decide : 0 < 2))
      have hsd : (srtRingId φ v s ⟨0, by decide⟩).1 % (2 * S) % 2 = 0 := by
        rw [hmod]; exact Nat.mul_mod_right _ _
      simp only [hv_fin, hs_fin, hsd, ↓reduceIte]
    have hμ_q : ∀ v s, μ (srtRingId φ v s ⟨1, by decide⟩) =
        if a v then srtRingId φ v s ⟨0, by decide⟩ else srtRingId φ v (srtNextSlot φ s) ⟨0, by decide⟩ := by
      intro v s
      have hS : 2 ≤ srtRingSlots φ := le_max_left 2 _
      have hlt : (srtRingId φ v s ⟨1, by decide⟩).1 < ringBound := by
        dsimp only [srtRingId, ringBound, S]
        have h1 : (v.1 + 1) * (2 * srtRingSlots φ) ≤ φ.numVars * (2 * srtRingSlots φ) :=
          Nat.mul_le_mul_right _ v.2
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hdiv : (srtRingId φ v s ⟨1, by decide⟩).1 / (2 * S) = v.1 := by
        dsimp only [srtRingId, S]
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (srtRingId φ v s ⟨1, by decide⟩).1 % (2 * S) = 2 * s.1 + 1 := by
        dsimp only [srtRingId, S]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp only [μ]; simp only [hlt, ↓reduceDIte]
      have hv_fin : (⟨(srtRingId φ v s ⟨1, by decide⟩).1 / (2 * S),
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩ : Fin φ.numVars) = v :=
        Fin.ext hdiv
      have hs_fin : (⟨(srtRingId φ v s ⟨1, by decide⟩).1 % (2 * S) / 2, by
          have := Nat.mod_lt (srtRingId φ v s ⟨1, by decide⟩).1 (by dsimp only [S]; omega : 0 < 2 * S)
          omega⟩ : Fin S) = s :=
        Fin.ext (by dsimp only []; rw [hmod]; omega)
      have hsd : (srtRingId φ v s ⟨1, by decide⟩).1 % (2 * S) % 2 = 1 := by
        rw [hmod]; omega
      simp only [hv_fin, hs_fin, hsd, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    have hμ_cl : ∀ (j : Fin φ.clauses.length) (loc : Fin 6),
        μ (srtClauseId φ j loc) =
          let t0 := (trueIdx j).1
          if loc.1 = 4 then srtClauseId φ j ⟨5, by decide⟩
          else if loc.1 = 5 then srtClauseId φ j ⟨4, by decide⟩
          else if loc.1 = 3 then srtClauseId φ j ⟨t0, by omega⟩
          else if loc.1 = t0 then srtClauseId φ j ⟨3, by decide⟩
          else if loc.1 = 0 then srtClauseId φ j ⟨if t0 = 1 then 2 else 1, by split_ifs <;> decide⟩
          else if loc.1 = 1 then srtClauseId φ j ⟨if t0 = 0 then 2 else 0, by split_ifs <;> decide⟩
          else srtClauseId φ j ⟨if t0 = 0 then 1 else 0, by split_ifs <;> decide⟩ := by
      intro j loc
      have hge : ¬ ((srtClauseId φ j loc).1 < ringBound) := by
        dsimp only [srtClauseId, ringBound, S]; omega
      dsimp only [μ]; simp only [hge, ↓reduceDIte]
      dsimp only [srtClauseId, ringBound, S]
      have hsub : φ.numVars * (2 * srtRingSlots φ) + (6 * j.1 + loc.1) -
          φ.numVars * (2 * srtRingSlots φ) = 6 * j.1 + loc.1 := Nat.add_sub_cancel_left _ _
      have hdiv : (6 * j.1 + loc.1) / 6 = j.1 := by omega
      have hmod : (6 * j.1 + loc.1) % 6 = loc.1 := by omega
      simp only [hsub, hdiv, hmod, Fin.eta]
    -- Helper: every agent decomposes uniquely as a ring agent or a clause agent.
    have hdecomp : ∀ x : Fin (srtNumAgents φ),
        (∃ v s, x = srtRingId φ v s ⟨0, by decide⟩) ∨
        (∃ v s, x = srtRingId φ v s ⟨1, by decide⟩) ∨
        (∃ j loc, x = srtClauseId φ j loc) := by
      intro x
      by_cases hx : x.1 < ringBound
      · have hS : 0 < S := by dsimp only [S, srtRingSlots]; omega
        let v : Fin φ.numVars := ⟨x.1 / (2 * S), Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)⟩
        let rem := x.1 % (2 * S)
        let s : Fin S := ⟨rem / 2, by have := Nat.mod_lt x.1 (by omega : 0 < 2 * S); omega⟩
        by_cases hsd : rem % 2 = 0
        · left; refine ⟨v, s, Fin.ext ?_⟩
          dsimp only [srtRingId, v, s]
          have hd := Nat.div_add_mod x.1 (2 * S)
          dsimp only [rem, S] at hsd hd ⊢
          rw [Nat.mul_comm] at hd; omega
        · right; left; refine ⟨v, s, Fin.ext ?_⟩
          dsimp only [srtRingId, v, s]
          have hd := Nat.div_add_mod x.1 (2 * S)
          dsimp only [rem, S] at hsd hd ⊢
          rw [Nat.mul_comm] at hd; omega
      · right; right
        have hge : ¬ x.1 < φ.numVars * (2 * srtRingSlots φ) := hx
        have hxlt : x.1 < φ.numVars * (2 * srtRingSlots φ) + 6 * φ.clauses.length := x.2
        have hoff : x.1 - ringBound < 6 * φ.clauses.length := by
          dsimp only [ringBound, S]; omega
        refine ⟨⟨(x.1 - ringBound) / 6, by omega⟩, ⟨(x.1 - ringBound) % 6, Nat.mod_lt _ (by decide)⟩,
          Fin.ext ?_⟩
        dsimp only [srtClauseId, ringBound, S]; omega
    -- Fast helper: any clause literal `c_{j, t}` with `t ≠ trueIdx j` gets rank `0` under `μ`.
    have hclause_other_r0 : ∀ (j : Fin φ.clauses.length) (t : Fin 3), t.1 ≠ (trueIdx j).1 →
        (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨t.1, by omega⟩)
          (μ (srtClauseId φ j ⟨t.1, by omega⟩)) = 0 := by
      intro j t ht_ne
      rw [hμ_cl, rank_clause_c]
      have ht0 := (trueIdx j).2
      rcases (show (trueIdx j).1 = 0 ∨ (trueIdx j).1 = 1 ∨ (trueIdx j).1 = 2 by omega) with h | h | h <;>
        (fin_cases t <;> dsimp only [] at ht_ne ⊢ <;>
          simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, and_true, and_false,
            Nat.reduceEqDiff, not_true_eq_false, ite_self];
          first | exact absurd h ht_ne | exact absurd h.symm ht_ne)
    refine ⟨μ, ⟨?_, ?_⟩, ?_⟩
    · -- No fixed points
      intro x
      rcases hdecomp x with ⟨v, s, rfl⟩ | ⟨v, s, rfl⟩ | ⟨j, loc, rfl⟩
      · rw [hμ_p]; cases a v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          intro h <;> exact absurd (srtRingId_inj φ h).2.2 (by decide)
      · rw [hμ_q]; cases a v <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          intro h <;> exact absurd (srtRingId_inj φ h).2.2 (by decide)
      · rw [hμ_cl]
        have ht0 := (trueIdx j).2
        rcases (show (trueIdx j).1 = 0 ∨ (trueIdx j).1 = 1 ∨ (trueIdx j).1 = 2 by omega) with h | h | h <;>
          (fin_cases loc <;> simp [h] <;> intro heq <;> exact absurd (srtClauseId_inj φ heq).2 (by decide))
    · -- Involution `μ (μ x) = x`
      intro x
      rcases hdecomp x with ⟨v, s, rfl⟩ | ⟨v, s, rfl⟩ | ⟨j, loc, rfl⟩
      · rw [hμ_p]; cases hav : a v <;> simp only [hav, Bool.false_eq_true, ↓reduceIte, hμ_q, srtNextSlot_prev]
      · rw [hμ_q]; cases hav : a v <;> simp only [hav, Bool.false_eq_true, ↓reduceIte, hμ_p, srtPrevSlot_next]
      · rw [hμ_cl]
        have ht0 := (trueIdx j).2
        rcases (show (trueIdx j).1 = 0 ∨ (trueIdx j).1 = 1 ∨ (trueIdx j).1 = 2 by omega) with h | h | h <;>
          fin_cases loc <;> simp [h, hμ_cl]
    · -- Weak stability: check no pair `(x, y)` strictly prefers each other.
      intro x y hxy ⟨h1, h2⟩
      -- Note: agents whose assigned rank is `0` can NEVER be in a blocking pair!
      rcases hdecomp x with ⟨v, s, rfl⟩ | ⟨v, s, rfl⟩ | ⟨j, loc, rfl⟩
      · -- `x = p_{v, s}`: if `a v = true`, `x` gets rank `0` (impossible!); if `a v = false`,
        -- `x` gets rank `2`, so `rank x y < 2` forces `y = q_{v, s}` (rank `0` for `y`!) or
        -- `y = c_{j, t}` owned by `p_{v, s}` (a positive literal `+v` with `a v = false`, so `t ≠ trueIdx j`,
        -- hence `y` gets rank `0`!).
        rw [hμ_p] at h1
        cases hav : a v
        · simp only [hav, Bool.false_eq_true, ↓reduceIte] at h1
          rw [rank_ring_p, rank_ring_p] at h1
          have hne_q : srtRingId φ v (srtPrevSlot φ s) ⟨1, by decide⟩ ≠ srtRingId φ v s ⟨1, by decide⟩ := by
            intro h; have hs := (srtRingId_inj φ h).2.1
            exact srtNextSlot_ne_self φ (srtPrevSlot φ s) (by rw [srtNextSlot_prev]; exact hs.symm)
          have hno_cl : srtRingSlotClauseOpt φ v s ⟨0, by decide⟩ ≠
              some (srtRingId φ v (srtPrevSlot φ s) ⟨1, by decide⟩) := by
            intro h
            obtain ⟨j, t, _, hy, _⟩ := (srtRingSlotClauseOpt_eq_some_iff φ v s ⟨0, by decide⟩ _).mp h
            exact srtRingId_ne_clauseId φ v (srtPrevSlot φ s) ⟨1, by decide⟩ j ⟨t.1, by omega⟩ hy
          simp only [hne_q, hno_cl, ↓reduceIte] at h1
          by_cases hyq : y = srtRingId φ v s ⟨1, by decide⟩
          · subst hyq
            rw [hμ_q, hav] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
            rw [rank_ring_q, rank_ring_q] at h2; simp only [↓reduceIte] at h2; omega
          · simp only [hyq, ↓reduceIte] at h1
            by_cases hycl : srtRingSlotClauseOpt φ v s ⟨0, by decide⟩ = some y
            · obtain ⟨j, t, _, rfl, hown⟩ := (srtRingSlotClauseOpt_eq_some_iff φ v s ⟨0, by decide⟩ y).mp hycl
              -- `lt = (+v)` is false under `a`, so `t ≠ trueIdx j`, hence `c_{j,t}` gets rank `0`!
              have ht_ne : t.1 ≠ (trueIdx j).1 := by
                intro heq
                have ht_eq : t = trueIdx j := Fin.ext heq
                have htr := htrueIdx j
                rw [← ht_eq] at htr
                dsimp only [srtLitOwner] at hown
                obtain ⟨hv_eq, _, hsd_eq⟩ := srtRingId_inj φ hown
                have hpos : (clauseLitAt (φ.clauses[j.1]'j.2) t).pos = true := by
                  cases hp : (clauseLitAt (φ.clauses[j.1]'j.2) t).pos
                  · simp [hp] at hsd_eq
                  · rfl
                rw [evalLit3_eq_true_iff, hv_eq, hav, hpos] at htr; cases htr
              have hr0 := hclause_other_r0 j t ht_ne
              omega
            · simp only [hycl, ↓reduceIte] at h1; split_ifs at h1 <;> omega
        · simp only [hav, ↓reduceIte] at h1
          rw [rank_ring_p, rank_ring_p] at h1; simp only [↓reduceIte] at h1; omega
      · -- `x = q_{v, s}`: symmetric to `p_{v, s}` (`a v = false` gives rank `0`; `a v = true` gives rank `2`).
        rw [hμ_q] at h1
        cases hav : a v
        · simp only [hav, Bool.false_eq_true, ↓reduceIte] at h1
          rw [rank_ring_q, rank_ring_q] at h1; simp only [↓reduceIte] at h1; omega
        · simp only [hav, ↓reduceIte] at h1
          rw [rank_ring_q, rank_ring_q] at h1
          have hne_p : srtRingId φ v s ⟨0, by decide⟩ ≠ srtRingId φ v (srtNextSlot φ s) ⟨0, by decide⟩ := by
            intro h; exact srtNextSlot_ne_self φ s (srtRingId_inj φ h).2.1.symm
          have hno_cl : srtRingSlotClauseOpt φ v s ⟨1, by decide⟩ ≠
              some (srtRingId φ v s ⟨0, by decide⟩) := by
            intro h
            obtain ⟨j, t, _, hy, _⟩ := (srtRingSlotClauseOpt_eq_some_iff φ v s ⟨1, by decide⟩ _).mp h
            exact srtRingId_ne_clauseId φ v s ⟨0, by decide⟩ j ⟨t.1, by omega⟩ hy
          simp only [hne_p, hno_cl, ↓reduceIte] at h1
          by_cases hyp : y = srtRingId φ v (srtNextSlot φ s) ⟨0, by decide⟩
          · subst hyp
            rw [hμ_p, hav] at h2; simp only [↓reduceIte] at h2
            rw [rank_ring_p, rank_ring_p] at h2; simp only [↓reduceIte] at h2; omega
          · simp only [hyp, ↓reduceIte] at h1
            by_cases hycl : srtRingSlotClauseOpt φ v s ⟨1, by decide⟩ = some y
            · obtain ⟨j, t, _, rfl, hown⟩ := (srtRingSlotClauseOpt_eq_some_iff φ v s ⟨1, by decide⟩ y).mp hycl
              have ht_ne : t.1 ≠ (trueIdx j).1 := by
                intro heq
                have ht_eq : t = trueIdx j := Fin.ext heq
                have htr := htrueIdx j
                rw [← ht_eq] at htr
                dsimp only [srtLitOwner] at hown
                obtain ⟨hv_eq, _, hsd_eq⟩ := srtRingId_inj φ hown
                have hpos : (clauseLitAt (φ.clauses[j.1]'j.2) t).pos = false := by
                  cases hp : (clauseLitAt (φ.clauses[j.1]'j.2) t).pos
                  · rfl
                  · simp [hp] at hsd_eq
                rw [evalLit3_eq_true_iff, hv_eq, hav, hpos] at htr; cases htr
              have hr0 := hclause_other_r0 j t ht_ne
              omega
            · simp only [hycl, ↓reduceIte] at h1; split_ifs at h1 <;> omega
      · -- `x = srtClauseId φ j loc`
        have ht0 := (trueIdx j).2
        by_cases hloc3 : loc.1 < 3
        · let t : Fin 3 := ⟨loc.1, hloc3⟩
          have hloc_eq : loc = ⟨t.1, by omega⟩ := Fin.ext rfl
          rw [hloc_eq] at h1 h2 hxy
          by_cases htt : t.1 = (trueIdx j).1
          · -- `x = c_{j, trueIdx j}` is matched to `g_j` (rank `2`).
            -- Only agents ranked `< 2` by `x` are the other two `c_{j, t'}` (rank `0` for `y`!)
            -- and `srtLitOwner φ j t` (whose literal is TRUE under `a`, so rank `0` for `y`!).
            have hr_x : (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨t.1, by omega⟩)
                (μ (srtClauseId φ j ⟨t.1, by omega⟩)) = 2 := by
              rw [hμ_cl, rank_clause_c]
              have hne0 : srtClauseId φ j ⟨3, by decide⟩ ≠ srtClauseId φ j ⟨0, by decide⟩ :=
                fun h => absurd (srtClauseId_inj φ h).2 (by decide)
              have hne1 : srtClauseId φ j ⟨3, by decide⟩ ≠ srtClauseId φ j ⟨1, by decide⟩ :=
                fun h => absurd (srtClauseId_inj φ h).2 (by decide)
              have hne2 : srtClauseId φ j ⟨3, by decide⟩ ≠ srtClauseId φ j ⟨2, by decide⟩ :=
                fun h => absurd (srtClauseId_inj φ h).2 (by decide)
              have hne_own : srtClauseId φ j ⟨3, by decide⟩ ≠ srtLitOwner φ j t :=
                fun h => srtRingId_ne_clauseId φ _ _ _ j ⟨3, by decide⟩ h.symm
              have hne3 : (trueIdx j).1 ≠ 3 := by omega
              have hne4 : (trueIdx j).1 ≠ 4 := by omega
              have hne5 : (trueIdx j).1 ≠ 5 := by omega
              simp only [htt, hne4, hne5, hne3, ↓reduceIte, hne0, hne1, hne2, hne_own, false_and]
            rw [hr_x, rank_clause_c] at h1
            split_ifs at h1 with hc0 hc1 hc2 hown
            · have h0 := hclause_other_r0 j ⟨0, by decide⟩ (by dsimp only []; omega)
              dsimp only [] at h0; rw [hc0.1] at h2; omega
            · have h0 := hclause_other_r0 j ⟨1, by decide⟩ (by dsimp only []; omega)
              dsimp only [] at h0; rw [hc1.1] at h2; omega
            · have h0 := hclause_other_r0 j ⟨2, by decide⟩ (by dsimp only []; omega)
              dsimp only [] at h0; rw [hc2.1] at h2; omega
            · subst hown
              have htr := htrueIdx j
              have ht_eq : t = trueIdx j := Fin.ext htt
              rw [← ht_eq, evalLit3_eq_true_iff] at htr
              dsimp only [srtLitOwner] at h2
              cases hp : (clauseLitAt (φ.clauses[j.1]'j.2) t).pos
              · rw [hp] at htr; simp only [hp, Bool.false_eq_true, ↓reduceIte] at h2
                rw [hμ_q, htr] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
                rw [rank_ring_q, rank_ring_q] at h2; simp only [↓reduceIte] at h2; omega
              · rw [hp] at htr; simp only [hp, ↓reduceIte] at h2
                rw [hμ_p, htr] at h2; simp only [↓reduceIte] at h2
                rw [rank_ring_p, rank_ring_p] at h2; simp only [↓reduceIte] at h2; omega
            · omega
            · omega
          · -- `x = c_{j, t}` with `t ≠ trueIdx j` gets rank `0`!
            have hr0 := hclause_other_r0 j t htt
            omega
        · -- `loc ∈ {3, 4, 5}`: `g_j` (`loc = 3`) gets rank `0`, `h_j` (`loc = 4`) gets rank `0`,
          -- `k_j` (`loc = 5`) gets rank `1` and only prefers `g_j` (which has rank `0`!).
          rcases (show loc.1 = 3 ∨ loc.1 = 4 ∨ loc.1 = 5 by omega) with h3 | h4 | h5
          · have hloc_eq : loc = ⟨3, by decide⟩ := Fin.ext h3
            subst hloc_eq
            have hr0 : (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨3, by decide⟩)
                (μ (srtClauseId φ j ⟨3, by decide⟩)) = 0 := by
              rw [hμ_cl, rank_clause_g]
              rcases (show (trueIdx j).1 = 0 ∨ (trueIdx j).1 = 1 ∨ (trueIdx j).1 = 2 by omega) with h | h | h <;>
                simp [h]
            omega
          · have hloc_eq : loc = ⟨4, by decide⟩ := Fin.ext h4
            subst hloc_eq
            have hr0 : (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨4, by decide⟩)
                (μ (srtClauseId φ j ⟨4, by decide⟩)) = 0 := by
              rw [hμ_cl, rank_clause_h]; simp
            omega
          · have hloc_eq : loc = ⟨5, by decide⟩ := Fin.ext h5
            subst hloc_eq
            have hr1 : (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨5, by decide⟩)
                (μ (srtClauseId φ j ⟨5, by decide⟩)) = 1 := by
              rw [hμ_cl, rank_clause_k]
              have hne : srtClauseId φ j ⟨4, by decide⟩ ≠ srtClauseId φ j ⟨3, by decide⟩ :=
                fun h => absurd (srtClauseId_inj φ h).2 (by decide)
              simp only [show (5 : Nat) ≠ 4 by decide, ↓reduceIte, hne]
            rw [hr1, rank_clause_k] at h1
            split_ifs at h1 with hy3
            · subst hy3
              have hr0 : (reduce3SATToSRT φ).rank (srtClauseId φ j ⟨3, by decide⟩)
                  (μ (srtClauseId φ j ⟨3, by decide⟩)) = 0 := by
                rw [hμ_cl, rank_clause_g]
                rcases (show (trueIdx j).1 = 0 ∨ (trueIdx j).1 = 1 ∨ (trueIdx j).1 = 2 by omega) with h | h | h <;>
                  simp [h]
              omega
            · omega
            · omega

/-- Backward direction of `Ronn '90` (`(∃ μ, IsWeaklyStableSRT) → Satisfiable3SAT φ`). -/
private theorem reduce3SATToSRT_backward (φ : Formula3SAT) :
    (∃ μ : Fin (srtNumAgents φ) → Fin (srtNumAgents φ),
      IsWeaklyStableSRT (reduce3SATToSRT φ) μ) → Satisfiable3SAT φ := by
    rintro ⟨μ, hst⟩
    -- Step 1: In every clause `j`, the `{g_j, h_j, k_j}` lock forces `μ(g_j) ∈ {c_{j,0}, c_{j,1}, c_{j,2}}`.
    have hg_in_c : ∀ j : Fin φ.clauses.length,
        ∃ t : Fin 3, μ (srtClauseId φ j ⟨3, by decide⟩) = srtClauseId φ j ⟨t.1, by omega⟩ := by
      intro j
      set g := srtClauseId φ j ⟨3, by decide⟩
      set h := srtClauseId φ j ⟨4, by decide⟩
      set k := srtClauseId φ j ⟨5, by decide⟩
      have hgh : g ≠ h := fun e => absurd (srtClauseId_inj φ e).2 (by decide)
      have hgk : g ≠ k := fun e => absurd (srtClauseId_inj φ e).2 (by decide)
      have hhk : h ≠ k := fun e => absurd (srtClauseId_inj φ e).2 (by decide)
      by_contra hnone
      have hnc0 : μ g ≠ srtClauseId φ j ⟨0, by decide⟩ := fun e => hnone ⟨⟨0, by decide⟩, e⟩
      have hnc1 : μ g ≠ srtClauseId φ j ⟨1, by decide⟩ := fun e => hnone ⟨⟨1, by decide⟩, e⟩
      have hnc2 : μ g ≠ srtClauseId φ j ⟨2, by decide⟩ := fun e => hnone ⟨⟨2, by decide⟩, e⟩
      by_cases hμgh : μ g = h
      · -- `μ g = h`: then `μ k ∉ {g, h}`, so `(h, k)` blocks!
        have hμhg : μ h = g := by rw [← hμgh, hst.1.2 g]
        have hμk_ne_g : μ k ≠ g := fun e => hhk (by rw [← hμgh, ← e, hst.1.2 k])
        have hμk_ne_h : μ k ≠ h := fun e => hgk (by rw [← hμhg, ← e, hst.1.2 k])
        have hr_h : (reduce3SATToSRT φ).rank h k < (reduce3SATToSRT φ).rank h (μ h) := by
          rw [hμhg, rank_clause_h, rank_clause_h]
          dsimp only [g, h, k] at hgk ⊢
          simp only [hgk, ↓reduceIte]
          decide
        have hr_k : (reduce3SATToSRT φ).rank k h < (reduce3SATToSRT φ).rank k (μ k) := by
          rw [rank_clause_k, rank_clause_k]
          dsimp only [g, h, k] at hgh hμk_ne_g hμk_ne_h ⊢
          simp only [hgh.symm, hμk_ne_g, hμk_ne_h, ↓reduceIte]
          decide
        exact hst.2 h k hhk ⟨hr_h, hr_k⟩
      · by_cases hμgk : μ g = k
        · -- `μ g = k`: then `μ h ∉ {g, k}`, so `(g, h)` blocks!
          have hμkg : μ k = g := by rw [← hμgk, hst.1.2 g]
          have hμh_ne_g : μ h ≠ g := fun e => hhk.symm (by rw [← hμgk, ← e, hst.1.2 h])
          have hμh_ne_k : μ h ≠ k := fun e => hgh (by rw [← hμkg, ← e, hst.1.2 h])
          have hr_g : (reduce3SATToSRT φ).rank g h < (reduce3SATToSRT φ).rank g (μ g) := by
            rw [hμgk, rank_clause_g, rank_clause_g]
            have hne_c : ∀ l : Fin 6, l.1 < 3 → srtClauseId φ j ⟨4, by decide⟩ ≠ srtClauseId φ j l ∧
                srtClauseId φ j ⟨5, by decide⟩ ≠ srtClauseId φ j l := fun l hl =>
              ⟨fun e => by have := congrArg Fin.val (srtClauseId_inj φ e).2; dsimp only [] at this; omega,
               fun e => by have := congrArg Fin.val (srtClauseId_inj φ e).2; dsimp only [] at this; omega⟩
            dsimp only [g, h, k] at hhk ⊢
            simp only [(hne_c ⟨0, by decide⟩ (by decide)).1, (hne_c ⟨1, by decide⟩ (by decide)).1,
              (hne_c ⟨2, by decide⟩ (by decide)).1, (hne_c ⟨0, by decide⟩ (by decide)).2,
              (hne_c ⟨1, by decide⟩ (by decide)).2, (hne_c ⟨2, by decide⟩ (by decide)).2,
              hhk.symm, or_self, ↓reduceIte]
            decide
          have hr_h : (reduce3SATToSRT φ).rank h g < (reduce3SATToSRT φ).rank h (μ h) := by
            rw [rank_clause_h, rank_clause_h]
            dsimp only [g, h, k] at hgk hμh_ne_g hμh_ne_k ⊢
            simp only [hgk, hμh_ne_g, hμh_ne_k, ↓reduceIte]
            decide
          exact hst.2 g h hgh ⟨hr_g, hr_h⟩
        · -- `μ g ∉ {c_0, c_1, c_2, h, k}`: `(g, k)` blocks!
          have hμk_ne_g : μ k ≠ g := fun e => hμgk (by rw [← e, hst.1.2 k])
          have hr_g : (reduce3SATToSRT φ).rank g k < (reduce3SATToSRT φ).rank g (μ g) := by
            rw [rank_clause_g, rank_clause_g]
            have hne5 : ∀ l : Fin 6, l.1 < 5 → srtClauseId φ j ⟨5, by decide⟩ ≠ srtClauseId φ j l :=
              fun l hl e => by have := congrArg Fin.val (srtClauseId_inj φ e).2; dsimp only [] at this; omega
            dsimp only [g, h, k] at hnc0 hnc1 hnc2 hμgh hμgk ⊢
            simp only [hnc0, hnc1, hnc2, hμgh, hμgk, hne5 ⟨0, by decide⟩ (by decide),
              hne5 ⟨1, by decide⟩ (by decide), hne5 ⟨2, by decide⟩ (by decide),
              hne5 ⟨4, by decide⟩ (by decide), or_self, ↓reduceIte]
            decide
          have hr_k : (reduce3SATToSRT φ).rank k g < (reduce3SATToSRT φ).rank k (μ k) := by
            rw [rank_clause_k, rank_clause_k]
            dsimp only [g, h, k] at hμk_ne_g ⊢
            simp only [hμk_ne_g, ↓reduceIte]
            split_ifs <;> decide
          exact hst.2 g k hgk ⟨hr_g, hr_k⟩
    -- Step 2: In every clause `j`, the two remaining `c_{j,t₁}, c_{j,t₂}` MUST match each other,
    -- so NO `c_{j,t}` ever matches ANY ring node!
    have hc_no_ring : ∀ (j : Fin φ.clauses.length) (t : Fin 3) (v : Fin φ.numVars)
        (s : Fin (srtRingSlots φ)) (side : Fin 2),
        μ (srtClauseId φ j ⟨t.1, by omega⟩) ≠ srtRingId φ v s side := by
      intro j t v s side hmatch
      obtain ⟨t0, ht0⟩ := hg_in_c j
      have ht_ne : t ≠ t0 := by
        intro heq; subst heq
        have hcg : μ (srtClauseId φ j ⟨t.1, by omega⟩) = srtClauseId φ j ⟨3, by decide⟩ := by
          rw [← ht0, hst.1.2]
        rw [hcg] at hmatch
        exact srtRingId_ne_clauseId φ v s side j ⟨3, by decide⟩ hmatch.symm
      -- Pick the third index `t2 ∈ Fin 3` distinct from `t` and `t0`!
      have hex : ∃ t2 : Fin 3, t2 ≠ t ∧ t2 ≠ t0 := by
        fin_cases t <;> fin_cases t0 <;> simp at ht_ne ⊢
        · exact ⟨⟨2, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨1, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨2, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨1, by decide⟩, by decide, by decide⟩
        · exact ⟨⟨0, by decide⟩, by decide, by decide⟩
      obtain ⟨t2, ht2_t, ht2_0⟩ := hex
      set ct := srtClauseId φ j ⟨t.1, by omega⟩
      set ct2 := srtClauseId φ j ⟨t2.1, by omega⟩
      have hne_c : ct ≠ ct2 := fun e => ht2_t (Fin.ext (congrArg Fin.val (srtClauseId_inj φ e).2).symm)
      -- Neither `ct` nor `ct2` has rank `0`, so `(ct, ct2)` strictly blocks!
      have hr_ct : (reduce3SATToSRT φ).rank ct ct2 < (reduce3SATToSRT φ).rank ct (μ ct) := by
        rw [hmatch, rank_clause_c_other φ j t t2 ht2_t.symm, rank_clause_c]
        have hnr0 : srtRingId φ v s side ≠ srtClauseId φ j ⟨0, by decide⟩ :=
          srtRingId_ne_clauseId φ v s side j ⟨0, by decide⟩
        have hnr1 : srtRingId φ v s side ≠ srtClauseId φ j ⟨1, by decide⟩ :=
          srtRingId_ne_clauseId φ v s side j ⟨1, by decide⟩
        have hnr2 : srtRingId φ v s side ≠ srtClauseId φ j ⟨2, by decide⟩ :=
          srtRingId_ne_clauseId φ v s side j ⟨2, by decide⟩
        simp only [hnr0, hnr1, hnr2, false_and, ↓reduceIte]
        split_ifs <;> decide
      have hr_ct2 : (reduce3SATToSRT φ).rank ct2 ct < (reduce3SATToSRT φ).rank ct2 (μ ct2) := by
        rw [rank_clause_c_other φ j t2 t ht2_t, rank_clause_c]
        have hμ_ne_ct : μ ct2 ≠ ct := fun e => by
          have := congrArg μ e; rw [hst.1.2, hmatch] at this
          exact srtRingId_ne_clauseId φ v s side j ⟨t2.1, by omega⟩ this.symm
        have hμ_ne_t0 : μ ct2 ≠ srtClauseId φ j ⟨t0.1, by omega⟩ := fun e => by
          have := congrArg μ e; rw [hst.1.2] at this
          have h3 : μ (srtClauseId φ j ⟨t0.1, by omega⟩) = srtClauseId φ j ⟨3, by decide⟩ := by
            rw [← ht0, hst.1.2]
          rw [h3] at this
          have := (srtClauseId_inj φ this).2
          have : t2.1 = 3 := congrArg Fin.val this; omega
        have hμ_ne_self : μ ct2 ≠ ct2 := hst.1.1 ct2
        have hμ_ne_any : ∀ k : Fin 3, μ ct2 ≠ srtClauseId φ j ⟨k.1, by omega⟩ := by
          intro k
          have hkt : k.1 = t.1 ∨ k.1 = t0.1 ∨ k.1 = t2.1 := by
            have := k.2; have := t.2; have := t0.2; have := t2.2
            have h1 : t.1 ≠ t0.1 := fun h => ht_ne (Fin.ext h)
            have h2 : t2.1 ≠ t.1 := fun h => ht2_t (Fin.ext h)
            have h3 : t2.1 ≠ t0.1 := fun h => ht2_0 (Fin.ext h)
            omega
          rcases hkt with h | h | h
          · intro e; apply hμ_ne_ct; rw [e]; congr 1; exact Fin.ext h
          · intro e; apply hμ_ne_t0; rw [e]; congr 1; exact Fin.ext h
          · intro e; apply hμ_ne_self; rw [e]; congr 1; exact Fin.ext h
        simp only [hμ_ne_any ⟨0, by decide⟩, hμ_ne_any ⟨1, by decide⟩,
          hμ_ne_any ⟨2, by decide⟩, false_and, ↓reduceIte]
        split_ifs <;> decide
      exact hst.2 ct ct2 hne_c ⟨hr_ct, hr_ct2⟩
    -- Step 3: Ring propagation: `μ(p_{v,s}) = q_{v,s}` propagates around the ENTIRE ring of `v`!
    have hring_step : ∀ (v : Fin φ.numVars) (s : Fin (srtRingSlots φ)),
        μ (srtRingId φ v s ⟨0, by decide⟩) = srtRingId φ v s ⟨1, by decide⟩ →
        μ (srtRingId φ v (srtNextSlot φ s) ⟨0, by decide⟩) =
          srtRingId φ v (srtNextSlot φ s) ⟨1, by decide⟩ := by
      intro v s hps
      set qs := srtRingId φ v s ⟨1, by decide⟩
      set pn := srtRingId φ v (srtNextSlot φ s) ⟨0, by decide⟩
      set qn := srtRingId φ v (srtNextSlot φ s) ⟨1, by decide⟩
      have hμqs : μ qs = srtRingId φ v s ⟨0, by decide⟩ := by rw [← hps, hst.1.2]
      have hne_qp : qs ≠ pn := fun e => absurd (srtRingId_inj φ e).2.2 (by decide)
      -- `qs` is matched to `p_s` (rank `2`), so `qs` strictly prefers `pn` (rank `0`)!
      have hr_qs : (reduce3SATToSRT φ).rank qs pn < (reduce3SATToSRT φ).rank qs (μ qs) := by
        rw [hμqs, rank_ring_q, rank_ring_q]
        have hne_pn : srtRingId φ v s ⟨0, by decide⟩ ≠ pn := fun e =>
          srtNextSlot_ne_self φ s (srtRingId_inj φ e).2.1.symm
        have hno_cl : srtRingSlotClauseOpt φ v s ⟨1, by decide⟩ ≠
            some (srtRingId φ v s ⟨0, by decide⟩) := fun h => by
          obtain ⟨j, t, _, hy, _⟩ := (srtRingSlotClauseOpt_eq_some_iff φ v s ⟨1, by decide⟩ _).mp h
          exact srtRingId_ne_clauseId φ v s ⟨0, by decide⟩ j ⟨t.1, by omega⟩ hy
        dsimp only [qs, pn] at hne_pn ⊢
        simp only [hne_pn, hno_cl, ↓reduceIte]
        decide
      -- By weak stability of `(qs, pn)`, `rank pn (μ pn) ≤ rank pn qs = 2`.
      -- Since `μ pn ≠ qs` (because `μ qs = p_s ≠ pn`) and `μ pn` cannot be a clause `c` (Step 2),
      -- `μ pn` MUST be `qn`!
      have hle_pn : (reduce3SATToSRT φ).rank pn (μ pn) ≤ (reduce3SATToSRT φ).rank pn qs := by
        by_contra hgt
        exact hst.2 qs pn hne_qp ⟨hr_qs, Nat.lt_of_not_le hgt⟩
      have hr_pn_qs : (reduce3SATToSRT φ).rank pn qs = 2 := by
        rw [rank_ring_p]
        have hne1 : qs ≠ qn := fun e => srtNextSlot_ne_self φ s (srtRingId_inj φ e).2.1.symm
        have hno_cl : srtRingSlotClauseOpt φ v (srtNextSlot φ s) ⟨0, by decide⟩ ≠ some qs := fun h => by
          obtain ⟨j, t, _, hy, _⟩ := (srtRingSlotClauseOpt_eq_some_iff φ v _ ⟨0, by decide⟩ qs).mp h
          exact srtRingId_ne_clauseId φ v s ⟨1, by decide⟩ j ⟨t.1, by omega⟩ hy
        dsimp only [qs, qn] at hne1 hno_cl ⊢
        simp only [srtPrevSlot_next, hne1, hno_cl, ↓reduceIte]
      rw [hr_pn_qs, rank_ring_p] at hle_pn
      by_cases hμpn : μ pn = qn
      · exact hμpn
      · exfalso
        dsimp only [qn] at hμpn
        simp only [hμpn, ↓reduceIte] at hle_pn
        by_cases hcl : srtRingSlotClauseOpt φ v (srtNextSlot φ s) ⟨0, by decide⟩ = some (μ pn)
        · obtain ⟨j, t, _, hμ_eq, _⟩ :=
            (srtRingSlotClauseOpt_eq_some_iff φ v (srtNextSlot φ s) ⟨0, by decide⟩ (μ pn)).mp hcl
          have hc_eq : μ (srtClauseId φ j ⟨t.1, by omega⟩) = pn := by rw [← hμ_eq, hst.1.2]
          exact hc_no_ring j t v (srtNextSlot φ s) ⟨0, by decide⟩ hc_eq
        · simp only [hcl, ↓reduceIte] at hle_pn
          have hne_prev : μ pn ≠ srtRingId φ v (srtPrevSlot φ (srtNextSlot φ s)) ⟨1, by decide⟩ := by
            rw [srtPrevSlot_next]
            intro e
            have := congrArg μ e; rw [hst.1.2, hμqs] at this
            exact srtNextSlot_ne_self φ s (srtRingId_inj φ this).2.1
          simp only [hne_prev, ↓reduceIte] at hle_pn; omega
    have hring_all : ∀ (v : Fin φ.numVars) (s : Fin (srtRingSlots φ)),
        μ (srtRingId φ v s ⟨0, by decide⟩) = srtRingId φ v s ⟨1, by decide⟩ →
        ∀ k : Nat, μ (srtRingId φ v ⟨(s.1 + k) % srtRingSlots φ,
            Nat.mod_lt _ (by dsimp only [srtRingSlots]; omega)⟩ ⟨0, by decide⟩) =
          srtRingId φ v ⟨(s.1 + k) % srtRingSlots φ,
            Nat.mod_lt _ (by dsimp only [srtRingSlots]; omega)⟩ ⟨1, by decide⟩ := by
      intro v s hs k
      induction k with
      | zero =>
        simpa [Nat.mod_eq_of_lt s.2] using hs
      | succ k ih =>
        have hstep := hring_step v ⟨(s.1 + k) % srtRingSlots φ,
          Nat.mod_lt _ (by dsimp only [srtRingSlots]; omega)⟩ ih
        have heq : srtNextSlot φ ⟨(s.1 + k) % srtRingSlots φ,
            Nat.mod_lt _ (by dsimp only [srtRingSlots]; omega)⟩ =
            ⟨(s.1 + (k + 1)) % srtRingSlots φ,
            Nat.mod_lt _ (by dsimp only [srtRingSlots]; omega)⟩ := by
          apply Fin.ext; dsimp only [srtNextSlot]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rwa [heq] at hstep
    -- Step 4: Define `a(v) := decide (μ(p_{v,0}) = q_{v,0})` and prove `a` satisfies every clause!
    let s0 : Fin (srtRingSlots φ) := ⟨0, by dsimp only [srtRingSlots]; omega⟩
    let a : Fin φ.numVars → Bool := fun v =>
      decide (μ (srtRingId φ v s0 ⟨0, by decide⟩) = srtRingId φ v s0 ⟨1, by decide⟩)
    refine ⟨a, fun cl hcl => ?_⟩
    obtain ⟨j_idx, hj_lt, rfl⟩ := List.getElem_of_mem hcl
    let j : Fin φ.clauses.length := ⟨j_idx, hj_lt⟩
    obtain ⟨t, ht⟩ := hg_in_c j
    -- `c_{j,t}` is matched to `g_j` (rank `2`), so `(c_{j,t}, owner)` stability forces
    -- `rank owner (μ owner) ≤ 1`, and since `μ(owner) ≠ c_{j,t}`, `rank owner (μ owner) = 0`!
    set ct := srtClauseId φ j ⟨t.1, by omega⟩
    set own := srtLitOwner φ j t
    have hμct : μ ct = srtClauseId φ j ⟨3, by decide⟩ := by rw [← ht, hst.1.2]
    have hne_co : ct ≠ own := (srtRingId_ne_clauseId φ _ _ _ j ⟨t.1, by omega⟩).symm
    have hr_ct : (reduce3SATToSRT φ).rank ct own < (reduce3SATToSRT φ).rank ct (μ ct) := by
      rw [hμct, rank_clause_c, rank_clause_c]
      have hne_own_c : ∀ l : Fin 6, own ≠ srtClauseId φ j l :=
        fun l => srtRingId_ne_clauseId φ _ _ _ j l
      have hne3 : ∀ l : Fin 6, l.1 < 3 → srtClauseId φ j ⟨3, by decide⟩ ≠ srtClauseId φ j l :=
        fun l hl e => by have := congrArg Fin.val (srtClauseId_inj φ e).2; dsimp only [] at this; omega
      have hne3_own : srtClauseId φ j ⟨3, by decide⟩ ≠ own := (hne_own_c ⟨3, by decide⟩).symm
      dsimp only [own] at hne_own_c hne3_own ⊢
      simp only [hne_own_c ⟨0, by decide⟩, hne_own_c ⟨1, by decide⟩, hne_own_c ⟨2, by decide⟩,
        hne3 ⟨0, by decide⟩ (by decide), hne3 ⟨1, by decide⟩ (by decide),
        hne3 ⟨2, by decide⟩ (by decide), hne3_own, false_and, ↓reduceIte]
      decide
    have hle_own : (reduce3SATToSRT φ).rank own (μ own) ≤ (reduce3SATToSRT φ).rank own ct := by
      by_contra hgt
      exact hst.2 ct own hne_co ⟨hr_ct, Nat.lt_of_not_le hgt⟩
    set lt := clauseLitAt (φ.clauses[j.1]'j.2) t
    set sLit : Fin (srtRingSlots φ) := ⟨3 * j.1 + t.1, by dsimp only [srtRingSlots]; omega⟩
    have hopt : srtRingSlotClauseOpt φ lt.var sLit
        (if lt.pos then ⟨0, by decide⟩ else ⟨1, by decide⟩) = some ct := by
      rw [srtRingSlotClauseOpt_eq_some_iff]
      exact ⟨j, t, rfl, rfl, rfl⟩
    have hμown_ne_ct : μ own ≠ ct := fun e => by
      have := congrArg μ e; rw [hst.1.2, hμct] at this
      exact srtRingId_ne_clauseId φ _ _ _ j ⟨3, by decide⟩ this
    have hlit_true : evalLit3 a lt = true := by
      rw [evalLit3_eq_true_iff]
      cases hpos : lt.pos
      · -- Negative literal: `own = q_{v, sLit}`, so `μ(q_{v, sLit}) = p_{v, sLit+1}`,
        -- hence `μ(p_{v, sLit+1}) = q_{v, sLit} ≠ q_{v, sLit+1}`, so `a(lt.var) = false`!
        have hown_eq : own = srtRingId φ lt.var sLit ⟨1, by decide⟩ := by
          change srtRingId φ lt.var sLit (if lt.pos then ⟨0, by decide⟩ else ⟨1, by decide⟩) = _
          simp only [hpos, Bool.false_eq_true, ↓reduceIte]
        rw [hown_eq] at hle_own hμown_ne_ct
        rw [hpos] at hopt; simp only [Bool.false_eq_true, ↓reduceIte] at hopt
        rw [rank_ring_q, rank_ring_q] at hle_own
        have hne_ct_p : ct ≠ srtRingId φ lt.var (srtNextSlot φ sLit) ⟨0, by decide⟩ :=
          (srtRingId_ne_clauseId φ _ _ _ j ⟨t.1, by omega⟩).symm
        simp only [hne_ct_p, hopt, ↓reduceIte] at hle_own
        have hμq_eq : μ (srtRingId φ lt.var sLit ⟨1, by decide⟩) =
            srtRingId φ lt.var (srtNextSlot φ sLit) ⟨0, by decide⟩ := by
          by_contra hne
          simp only [hne, Option.some.injEq, hμown_ne_ct.symm, ↓reduceIte] at hle_own
          split_ifs at hle_own <;> omega
        dsimp only [a]; rw [decide_eq_false_iff_not]
        intro ha0
        have hall := hring_all lt.var s0 ha0 (srtNextSlot φ sLit).1
        have hidx : (⟨(s0.1 + (srtNextSlot φ sLit).1) % srtRingSlots φ,
            Nat.mod_lt _ (by dsimp only [srtRingSlots]; omega)⟩ : Fin (srtRingSlots φ)) =
            srtNextSlot φ sLit :=
          Fin.ext (by dsimp only [s0]; rw [Nat.zero_add, Nat.mod_eq_of_lt (srtNextSlot φ sLit).2])
        rw [hidx] at hall
        have h1 : μ (srtRingId φ lt.var (srtNextSlot φ sLit) ⟨0, by decide⟩) =
            srtRingId φ lt.var sLit ⟨1, by decide⟩ := by rw [← hμq_eq, hst.1.2]
        rw [h1] at hall
        exact srtNextSlot_ne_self φ sLit (srtRingId_inj φ hall).2.1.symm
      · -- Positive literal: `own = p_{v, sLit}`, so `μ(p_{v, sLit}) = q_{v, sLit}`,
        -- hence by ring propagation `μ(p_{v, 0}) = q_{v, 0}`, so `a(lt.var) = true`!
        have hown_eq : own = srtRingId φ lt.var sLit ⟨0, by decide⟩ := by
          change srtRingId φ lt.var sLit (if lt.pos then ⟨0, by decide⟩ else ⟨1, by decide⟩) = _
          simp only [hpos, ↓reduceIte]
        rw [hown_eq] at hle_own hμown_ne_ct
        rw [hpos] at hopt; simp only [↓reduceIte] at hopt
        rw [rank_ring_p, rank_ring_p] at hle_own
        have hne_ct_q : ct ≠ srtRingId φ lt.var sLit ⟨1, by decide⟩ :=
          (srtRingId_ne_clauseId φ _ _ _ j ⟨t.1, by omega⟩).symm
        simp only [hne_ct_q, hopt, ↓reduceIte] at hle_own
        have hμp_eq : μ (srtRingId φ lt.var sLit ⟨0, by decide⟩) =
            srtRingId φ lt.var sLit ⟨1, by decide⟩ := by
          by_contra hne
          simp only [hne, Option.some.injEq, hμown_ne_ct.symm, ↓reduceIte] at hle_own
          split_ifs at hle_own <;> omega
        dsimp only [a]; rw [decide_eq_true_eq]
        have hall := hring_all lt.var sLit hμp_eq (srtRingSlots φ - sLit.1)
        have hidx : (⟨(sLit.1 + (srtRingSlots φ - sLit.1)) % srtRingSlots φ,
            Nat.mod_lt _ (by dsimp only [srtRingSlots]; omega)⟩ : Fin (srtRingSlots φ)) = s0 :=
          Fin.ext (by dsimp only [s0]; rw [Nat.add_sub_of_le (Nat.le_of_lt sLit.2), Nat.mod_self])
        rwa [hidx] at hall
    rw [evalClause3_eq_true_iff]
    fin_cases t
    · exact Or.inl hlit_true
    · exact Or.inr (Or.inl hlit_true)
    · exact Or.inr (Or.inr hlit_true)

/-- **`Ronn '90` Exact `NP`-Completeness Reduction (`reduce3SATToSRT_iff`, resolving
`StableRoommatesWithTiesWanted.lean`):**
a `3-CNF` formula `φ : Formula3SAT` is satisfiable if and only if the polynomial-size `SRT`
instance `reduce3SATToSRT φ` admits a weakly stable roommates matching. -/
theorem reduce3SATToSRT_iff (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ ∃ μ : Fin (srtNumAgents φ) → Fin (srtNumAgents φ),
      IsWeaklyStableSRT (reduce3SATToSRT φ) μ :=
  ⟨reduce3SATToSRT_forward φ, reduce3SATToSRT_backward φ⟩

/-! ## Section 3: `Abraham–Blum–Sandholm '07` Kidney Exchange Cycle-Cover Trichotomy -/

/-- Directed kidney exchange compatibility graph on `n` patient–donor pairs (`G u v = true` iff
donor `u` is compatible with patient `v`). -/
abbrev KidneyGraph (n : Nat) : Type := Fin n → Fin n → Bool

/-- A simple directed cycle of length `2 ≤ len ≤ L` in kidney graph `G`. -/
def IsDirectedCycle {n : Nat} (G : KidneyGraph n) (L : Nat) (c : List (Fin n)) : Prop :=
  2 ≤ c.length ∧ c.length ≤ L ∧ c.Nodup ∧
    ∀ i (hi : i < c.length), G (c[i]'hi) (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) = true

/-- A vertex-disjoint collection of directed cycles of length `2..L` in `G` (kidney exchange
cycle packing). -/
def IsCyclePacking {n : Nat} (G : KidneyGraph n) (L : Nat) (C : List (List (Fin n))) : Prop :=
  (∀ c ∈ C, IsDirectedCycle G L c) ∧
    C.Pairwise (fun c₁ c₂ => ∀ v : Fin n, v ∈ c₁ → v ∉ c₂)

/-- Number of patient–donor pairs covered by a cycle packing `C`. -/
def cyclePackingCovered {n : Nat} (C : List (List (Fin n))) : Nat :=
  (C.map List.length).sum

/-- Full cycle cover in `KidneyGraph n` with maximum cycle length `L`: a fixed-point-free
bijection `π : Fin n → Fin n` using only edges of `G` whose orbits all close within `≤ L` steps
(proved below to be equivalent to `IsCyclePacking` covering all `n` vertices). -/
def HasFullCycleCover {n : Nat} (G : KidneyGraph n) (L : Nat) : Prop :=
  ∃ π : Fin n → Fin n,
    Function.Bijective π ∧
    (∀ u : Fin n, π u ≠ u) ∧
    (∀ u : Fin n, G u (π u) = true) ∧
    (∀ u : Fin n, ∃ k : Nat, 2 ≤ k ∧ k ≤ L ∧ (π^[k]) u = u)

/-- Helper: every explicit full `IsCyclePacking` yields a `HasFullCycleCover` permutation. -/
theorem cyclePacking_full_implies_hasFullCycleCover {n : Nat} (G : KidneyGraph n) (L : Nat)
    (C : List (List (Fin n))) (hP : IsCyclePacking G L C)
    (hcov : ∀ u : Fin n, ∃ c ∈ C, u ∈ c) :
    HasFullCycleCover G L := by
  have huniq : ∀ u : Fin n, ∀ c₁ ∈ C, ∀ c₂ ∈ C, u ∈ c₁ → u ∈ c₂ → c₁ = c₂ := by
    intro u c₁ hc₁ c₂ hc₂ hu1 hu2
    clear hcov
    induction C with
    | nil => cases hc₁
    | cons a rest ih =>
      rcases List.pairwise_cons.mp hP.2 with ⟨ha, hrest⟩
      rcases List.mem_cons.mp hc₁ with rfl | h1 <;> rcases List.mem_cons.mp hc₂ with rfl | h2
      · rfl
      · exact absurd hu2 (ha c₂ h2 u hu1)
      · exact absurd hu1 (ha c₁ h1 u hu2)
      · exact ih ⟨fun c hc => hP.1 c (.tail _ hc), hrest⟩ h1 h2
  -- Extract successor of `u` along its unique cycle `c ∈ C`.
  let nextInList (c : List (Fin n)) (u : Fin n) : Option (Fin n) :=
    match c.idxOf? u with
    | none => none
    | some idx =>
      if hlen : 0 < c.length then
        some (c[(idx + 1) % c.length]'(Nat.mod_lt _ hlen))
      else none
  let π : Fin n → Fin n := fun u =>
    ((C.filterMap fun c => nextInList c u).head?).getD u
  have hnext_spec : ∀ (c : List (Fin n)), c ∈ C → ∀ (i : Nat) (hi : i < c.length),
      π (c[i]'hi) = c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) := by
    intro c hc i hi
    have hcyc := hP.1 c hc
    have hu_mem : c[i]'hi ∈ c := List.getElem_mem hi
    have hidx : c.idxOf? (c[i]'hi) = some i := by
      have hnd := hcyc.2.2.1
      rw [List.idxOf?_eq_some_iff]
      refine ⟨hi, rfl, fun j hj heq => ?_⟩
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hji := congrArg Fin.val (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, hi⟩) heq)
      dsimp only [] at hji; omega
    have hval : nextInList c (c[i]'hi) = some (c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega))) := by
      dsimp only [nextInList]; rw [hidx]
      have hpos : 0 < c.length := by omega
      simp only [hpos, ↓reduceDIte]
    have hmem_fm : c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) ∈ C.filterMap (fun c' => nextInList c' (c[i]'hi)) :=
      List.mem_filterMap.mpr ⟨c, hc, hval⟩
    have hall_eq : ∀ y ∈ C.filterMap (fun c' => nextInList c' (c[i]'hi)),
        y = c[(i + 1) % c.length]'(Nat.mod_lt _ (by omega)) := by
      intro y hy
      rcases List.mem_filterMap.mp hy with ⟨c', hc', hnv⟩
      have hu_c' : c[i]'hi ∈ c' := by
        dsimp only [nextInList] at hnv
        cases hix : c'.idxOf? (c[i]'hi) with
        | none => rw [hix] at hnv; cases hnv
        | some k => exact List.mem_of_getElem (List.idxOf?_eq_some_iff.mp hix).2.1
      have hcc' : c' = c := huniq _ c' hc' c hc hu_c' hu_mem
      subst hcc'; rw [hval] at hnv; exact (Option.some.inj hnv).symm
    dsimp only [π]
    cases hfm : C.filterMap (fun c' => nextInList c' (c[i]'hi)) with
    | nil => rw [hfm] at hmem_fm; cases hmem_fm
    | cons y rest =>
      simp only [List.head?_cons, Option.getD_some]
      exact hall_eq y (by rw [hfm]; exact .head _)
  have hiter : ∀ (c : List (Fin n)), c ∈ C → ∀ (k i : Nat) (hi : i < c.length),
      (π^[k]) (c[i]'hi) = c[(i + k) % c.length]'(Nat.mod_lt _ (by omega)) := by
    intro c hc k
    induction k with
    | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply', ih i hi, hnext_spec c hc]
      congr 1
      have hlen : 0 < c.length := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hret : ∀ u : Fin n, ∃ k : Nat, 2 ≤ k ∧ k ≤ L ∧ (π^[k]) u = u := by
    intro u
    obtain ⟨c, hc, hu⟩ := hcov u
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have hcyc := hP.1 c hc
    refine ⟨c.length, hcyc.1, hcyc.2.1, ?_⟩
    rw [hiter c hc c.length i hi]
    congr 1; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hbij : Function.Bijective π := by
    refine (Finite.injective_iff_bijective.mp ?_)
    intro u v huv
    obtain ⟨ku, hku2, _, hku⟩ := hret u
    obtain ⟨kv, hkv2, _, hkv⟩ := hret v
    -- Using `π^[ku * kv - 1] (π u) = u`:
    have hinv : ∀ (x : Fin n) (kx : Nat), 1 ≤ kx → (π^[kx]) x = x → (π^[kx - 1]) (π x) = x := by
      intro x kx hkx hx
      rw [← Function.iterate_succ_apply, show (kx - 1).succ = kx by omega]; exact hx
    -- Actually `u` and `v` both have `π^[ku * kv] x = x`!
    have hiter_mul : ∀ (x : Fin n) (k m : Nat), (π^[k]) x = x → (π^[m * k]) x = x := by
      intro x k m hk
      induction m with
      | zero => rw [Nat.zero_mul]; rfl
      | succ m ihm =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hk, ihm]
    have h1 : (π^[kv * ku]) u = u := hiter_mul u ku kv hku
    have h2 : (π^[ku * kv]) v = v := hiter_mul v kv ku hkv
    rw [Nat.mul_comm] at h1
    have hpos : 1 ≤ ku * kv := Nat.mul_pos (by omega) (by omega)
    have hinv1 := hinv u (ku * kv) hpos h1
    have hinv2 := hinv v (ku * kv) hpos h2
    rw [← hinv1, huv, hinv2]
  refine ⟨π, hbij, ?_, ?_, hret⟩
  · intro u
    obtain ⟨c, hc, hu⟩ := hcov u
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have hcyc := hP.1 c hc
    rw [hnext_spec c hc i hi]
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hcyc.2.2.1
    have hidx_eq := congrArg Fin.val (hinj
      (a₁ := ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i, hi⟩) heq)
    dsimp only [] at hidx_eq
    have hlen : 2 ≤ c.length := hcyc.1
    by_cases hlast : i + 1 = c.length
    · rw [hlast, Nat.mod_self] at hidx_eq; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hidx_eq; omega
  · intro u
    obtain ⟨c, hc, hu⟩ := hcov u
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [hnext_spec c hc i hi]
    exact (hP.1 c hc).2.2.2 i hi

/-! ### Concrete `C_6 ∪ {(1, 0)}` Trichotomy `decide` Witness (`2/6 → 2/6 → 6/6`) -/

/-- Concrete `6`-vertex kidney graph `C_6 ∪ {(1, 0)}`: directed 6-cycle `0→1→2→3→4→5→0` plus
back-edge `1→0`. -/
def kidneyWitness6 : KidneyGraph 6 := fun u v =>
  decide ((u.1 + 1) % 6 = v.1 ∨ (u.1 = 1 ∧ v.1 = 0))

/-- **`Abraham–Blum–Sandholm '07` Concrete `C_6 ∪ {(1, 0)}` Trichotomy Witness
(`kidneyWitness6_trichotomy`):**
1. At `L = 2`: `[[0, 1]]` is a valid cycle packing covering `2/6` vertices, and EVERY `2`-cycle
   packing covers `≤ 2` vertices (`¬ HasFullCycleCover kidneyWitness6 2`);
2. At `L = 3`: EVERY `3`-cycle packing STILL covers `≤ 2` vertices (no directed `3`-cycle exists
   in `C_6 ∪ {(1, 0)}`, so `¬ HasFullCycleCover kidneyWitness6 3`);
3. At `L = 6` (`L = ∞`): `[[0, 1, 2, 3, 4, 5]]` is a valid full cycle cover covering all `6/6`
   vertices (`HasFullCycleCover kidneyWitness6 6`). -/
theorem kidneyWitness6_trichotomy :
    (IsCyclePacking kidneyWitness6 2 [[0, 1]] ∧
     cyclePackingCovered ([[0, 1]] : List (List (Fin 6))) = 2) ∧
    (∀ c : List (Fin 6), IsDirectedCycle kidneyWitness6 3 c → ∀ v ∈ c, v = 0 ∨ v = 1) ∧
    (¬ HasFullCycleCover kidneyWitness6 2 ∧ ¬ HasFullCycleCover kidneyWitness6 3) ∧
    (IsCyclePacking kidneyWitness6 6 [[0, 1, 2, 3, 4, 5]] ∧
     cyclePackingCovered ([[0, 1, 2, 3, 4, 5]] : List (List (Fin 6))) = 6 ∧
     HasFullCycleCover kidneyWitness6 6) := by
  have hpack2 : IsCyclePacking kidneyWitness6 2 [[0, 1]] := by
    refine ⟨fun c hc => ?_, by simp⟩
    rcases List.mem_singleton.mp hc with rfl
    refine ⟨by decide, by decide, by decide, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> simp [kidneyWitness6]
  have hpack6 : IsCyclePacking kidneyWitness6 6 [[0, 1, 2, 3, 4, 5]] := by
    refine ⟨fun c hc => ?_, by simp⟩
    rcases List.mem_singleton.mp hc with rfl
    refine ⟨by decide, by decide, by decide, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kidneyWitness6]
  have hno_step3 : ∀ (π : Fin 6 → Fin 6), (∀ u, kidneyWitness6 u (π u) = true) →
      ∀ k : Nat, 2 ≤ k → k ≤ 3 → (π^[k]) 2 ≠ 2 := by
    intro π hG k hk2 hk3
    have h2 : π 2 = 3 := by
      have h := hG 2; generalize hx : π 2 = x at h ⊢; fin_cases x <;> simp [kidneyWitness6] at h ⊢
    have h3 : π 3 = 4 := by
      have h := hG 3; generalize hx : π 3 = x at h ⊢; fin_cases x <;> simp [kidneyWitness6] at h ⊢
    have h4 : π 4 = 5 := by
      have h := hG 4; generalize hx : π 4 = x at h ⊢; fin_cases x <;> simp [kidneyWitness6] at h ⊢
    rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
    · simp [Function.iterate_succ_apply', h2, h3]
    · simp [Function.iterate_succ_apply', h2, h3, h4]
  have honly01 : ∀ c : List (Fin 6), IsDirectedCycle kidneyWitness6 3 c → ∀ v ∈ c, v = 0 ∨ v = 1 := by
    intro c ⟨h2, h3, _, hedge⟩ v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hlen : c.length = 2 ∨ c.length = 3 := by omega
    have h2_dec : ∀ a b : Fin 6, kidneyWitness6 a b = true → kidneyWitness6 b a = true →
        a = 0 ∨ a = 1 := by decide
    have h3_dec : ∀ a b d : Fin 6, kidneyWitness6 a b = true → kidneyWitness6 b d = true →
        kidneyWitness6 d a = true → a = 0 ∨ a = 1 := by decide
    rcases hlen with hL2 | hL3
    · have ha := hedge i hi
      have hb := hedge ((i + 1) % c.length) (Nat.mod_lt _ (by omega))
      have hidx2 : c[((i + 1) % c.length + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c[i]'hi := by
        congr 1; rw [hL2] at hi ⊢; omega
      rw [hidx2] at hb
      exact h2_dec _ _ ha hb
    · have ha := hedge i hi
      have hb := hedge ((i + 1) % c.length) (Nat.mod_lt _ (by omega))
      have hc := hedge (((i + 1) % c.length + 1) % c.length) (Nat.mod_lt _ (by omega))
      have hidx3 : c[(((i + 1) % c.length + 1) % c.length + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c[i]'hi := by
        congr 1; rw [hL3] at hi ⊢; omega
      rw [hidx3] at hc
      exact h3_dec _ _ _ ha hb hc
  refine ⟨⟨hpack2, rfl⟩, honly01, ⟨?_, ?_⟩, ⟨hpack6, rfl, ?_⟩⟩
  · rintro ⟨π, _, _, hG, hret⟩
    obtain ⟨k, hk2, hk3, hk⟩ := hret 2
    exact hno_step3 π hG k hk2 (by omega) hk
  · rintro ⟨π, _, _, hG, hret⟩
    obtain ⟨k, hk2, hk3, hk⟩ := hret 2
    exact hno_step3 π hG k hk2 hk3 hk
  · exact cyclePacking_full_implies_hasFullCycleCover kidneyWitness6 6 [[0, 1, 2, 3, 4, 5]]
      hpack6 (fun u => ⟨[0, 1, 2, 3, 4, 5], .head _, by fin_cases u <;> decide⟩)

/-! ### Regime 1 (`L = 2 ∈ P`): Exact Bijection with Symmetric Undirected Perfect Matchings -/

/-- **Kidney Exchange `L = 2 ∈ P` Characterization (`kidneyL2_iff_undirectedMatching`):**
a kidney graph `G` has a full `2`-cycle cover if and only if the symmetric undirected graph
`G_sym(u, v) := G u v ∧ G v u` admits a perfect matching (solvable in `P` via Edmonds' blossom
algorithm). -/
theorem kidneyL2_iff_undirectedMatching {n : Nat} (G : KidneyGraph n) :
    HasFullCycleCover G 2 ↔
      ∃ μ : Fin n → Fin n, IsPerfectMatching μ ∧ ∀ u : Fin n, G u (μ u) = true ∧ G (μ u) u = true := by
  constructor
  · rintro ⟨π, _, hfp, hG, hret⟩
    have hinv : ∀ u : Fin n, π (π u) = u := by
      intro u
      obtain ⟨k, hk2, hkle, hk⟩ := hret u
      have hk_eq : k = 2 := by omega
      subst hk_eq; exact hk
    exact ⟨π, ⟨hfp, hinv⟩, fun u => ⟨hG u, by simpa [hinv u] using hG (π u)⟩⟩
  · rintro ⟨μ, ⟨hfp, hinv⟩, hG⟩
    refine ⟨μ, Function.involutive_iff_iter_2_eq_id.mpr (funext hinv) |>.bijective, hfp,
      fun u => (hG u).1, fun u => ⟨2, le_refl 2, le_refl 2, hinv u⟩⟩

/-! ### Regime 3 (`L = ∞ ∈ P`): Exact Bijection with Bipartite Perfect Matchings (`FGT '16`) -/

/-- **Kidney Exchange `L = ∞ ∈ P` Characterization (`kidneyUnbounded_iff_bipartitePM`):**
for every irreflexive kidney graph `G : KidneyGraph n`, `G` admits an unbounded full cycle cover
(`L = n`) if and only if `G` viewed as a bipartite graph `BipGraph n` admits a bipartite perfect
matching `M : BipPM n` (connecting directly to `FGT16BipartiteQuasiNCMatchingCore`). -/
theorem kidneyUnbounded_iff_bipartitePM {n : Nat} (G : KidneyGraph n)
    (hirrefl : ∀ u : Fin n, G u u = false) :
    HasFullCycleCover G n ↔ ∃ M : BipPM n, M.inGraph G = true := by
  constructor
  · rintro ⟨π, hbij, _, hG, _⟩
    let e := Equiv.ofBijective π hbij
    refine ⟨⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩, ?_⟩
    rw [BipPM.inGraph_iff]
    intro u; exact hG u
  · rintro ⟨M, hM⟩
    rw [BipPM.inGraph_iff] at hM
    have hbij : Function.Bijective M.matchRight :=
      ⟨Function.LeftInverse.injective M.right_left, Function.RightInverse.surjective M.left_right⟩
    have hfp : ∀ u : Fin n, M.matchRight u ≠ u := by
      intro u heq; have h := hM u; rw [heq, hirrefl u] at h; cases h
    have hret : ∀ u : Fin n, ∃ k : Nat, 2 ≤ k ∧ k ≤ n ∧ (M.matchRight^[k]) u = u := by
      intro u
      -- By pigeonhole on `f : Fin (n + 1) → Fin n := fun i => (M.matchRight^[i.1]) u`,
      -- two indices `a < b ≤ n` collide, so `M.matchRight^[b - a] u = u` with `1 ≤ b - a ≤ n`,
      -- and `b - a ≠ 1` because `M.matchRight u ≠ u`!
      have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
      obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun idx : Fin (n + 1) => (M.matchRight^[idx.1]) u) hcard
      have hcoll : ∃ a b : Nat, a < b ∧ b ≤ n ∧ (M.matchRight^[a]) u = (M.matchRight^[b]) u := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ⟨i.1, j.1, hlt, Nat.le_of_lt_succ j.2, heq⟩
        · exact ⟨j.1, i.1, hgt, Nat.le_of_lt_succ i.2, heq.symm⟩
      obtain ⟨a, b, hab, hbn, heq_ab⟩ := hcoll
      have hba : (M.matchRight^[b - a]) u = u := by
        have hadd : b = a + (b - a) := by omega
        rw [hadd, Function.iterate_add_apply] at heq_ab
        exact (hbij.1.iterate a) heq_ab.symm
      have hne1 : b - a ≠ 1 := by
        intro h1; rw [h1] at hba; exact hfp u hba
      exact ⟨b - a, by omega, by omega, hba⟩
    exact ⟨M.matchRight, hbij, hfp, hM, hret⟩

/-! ### Regime 2 (`L ≥ 3` `NP`-Complete): Universal Level-Graded `3DM → Kidney(L)` Reduction -/

/-- Vertex count of the universal level-graded `3DM → Kidney(L)` reduction for any fixed `L ≥ 3`:
`3 * m` terminal vertices (`W ⊔ X ⊔ Y`) plus `3 * (L - 1) * |triples|` internal vertices. -/
def kidneyLVertices (L : Nat) (inst : ThreeDMInst) : Nat :=
  3 * inst.m + 3 * (L - 1) * inst.triples.length

/-- Terminal vertex `track ∈ {0, 1, 2}` (`0 = W`, `1 = X`, `2 = Y`) for element `e : Fin inst.m`. -/
def kdTermId (L : Nat) (inst : ThreeDMInst) (track : Fin 3) (e : Fin inst.m) :
    Fin (kidneyLVertices L inst) :=
  ⟨track.1 * inst.m + e.1, by
    dsimp only [kidneyLVertices]
    have h1 : (track.1 + 1) * inst.m ≤ 3 * inst.m := Nat.mul_le_mul_right _ track.2
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

/-- Internal gadget vertex `(t, track, r)` for triple `t`, track `∈ Fin 3`, and layer `r ∈ Fin (L - 1)`. -/
def kdIntId (L : Nat) (inst : ThreeDMInst) (t : Fin inst.triples.length) (track : Fin 3)
    (r : Fin (L - 1)) : Fin (kidneyLVertices L inst) :=
  ⟨3 * inst.m + ((t.1 * 3 + track.1) * (L - 1) + r.1), by
    dsimp only [kidneyLVertices]
    have h1 : (t.1 * 3 + track.1 + 1) ≤ 3 * inst.triples.length := by omega
    have h2 : (t.1 * 3 + track.1 + 1) * (L - 1) ≤ (3 * inst.triples.length) * (L - 1) :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    have h3 : 3 * (L - 1) * inst.triples.length = (3 * inst.triples.length) * (L - 1) := by ring
    omega⟩

/-- Terminal element selected by triple `t` on track `∈ {0, 1, 2}`. -/
def tripleTrackTerm (L : Nat) (inst : ThreeDMInst) (t : Fin inst.triples.length) (track : Fin 3) :
    Fin (kidneyLVertices L inst) :=
  let tr := inst.triples[t.1]'t.2
  match track with
  | ⟨0, _⟩ => kdTermId L inst ⟨0, by decide⟩ tr.1
  | ⟨1, _⟩ => kdTermId L inst ⟨1, by decide⟩ tr.2.1
  | ⟨2, _⟩ => kdTermId L inst ⟨2, by decide⟩ tr.2.2

/-- Level grading of every vertex in `reduce3DMToKidneyL L inst`:
`0` for terminals `W ⊔ X ⊔ Y`, and `r + 1 ∈ [1, L - 1]` for internal vertex `(t, track, r)`. -/
def kdLevel (L : Nat) (inst : ThreeDMInst) (u : Fin (kidneyLVertices L inst)) : Nat :=
  if u.1 < 3 * inst.m then 0
  else if 1 < L then ((u.1 - 3 * inst.m) % (L - 1)) + 1
  else 0

/-- **Universal Level-Graded `3DM → Kidney(L)` Reduction (`reduce3DMToKidneyL`) for any `L ≥ 3`:**
For each triple `t = (w, x, y)` and each track `tr ∈ {0, 1, 2}`:
- Selected `L`-cycles: `term(t, tr) → (t, tr, 0) → (t, tr, 1) → ... → (t, tr, L - 2) → term(t, tr)`
  (strictly increasing level `0 → 1 → ... → L - 1 → 0`),
- Unselected horizontal `3`-cycles at each layer `r ∈ Fin (L - 1)`:
  `(t, 0, r) → (t, 1, r) → (t, 2, r) → (t, 0, r)` (level-preserving `+0`). -/
def reduce3DMToKidneyL (L : Nat) (hL : 3 ≤ L) (inst : ThreeDMInst) :
    KidneyGraph (kidneyLVertices L inst) := fun u v =>
  let base := 3 * inst.m
  if hu : u.1 < base then
    if hv : v.1 < base then false
    else
      let off := v.1 - base
      let r := off % (L - 1)
      let blk := off / (L - 1)
      let tIdx := blk / 3
      let trIdx := blk % 3
      if r = 0 then
        if ht : tIdx < inst.triples.length then
          decide (u = tripleTrackTerm L inst ⟨tIdx, ht⟩ ⟨trIdx, Nat.mod_lt _ (by decide)⟩)
        else false
      else false
  else
    let off := u.1 - base
    let r := off % (L - 1)
    let blk := off / (L - 1)
    let tIdx := blk / 3
    let trIdx := blk % 3
    if ht : tIdx < inst.triples.length then
      let t : Fin inst.triples.length := ⟨tIdx, ht⟩
      let tr : Fin 3 := ⟨trIdx, Nat.mod_lt _ (by decide)⟩
      let trNext : Fin 3 := ⟨(trIdx + 1) % 3, Nat.mod_lt _ (by decide)⟩
      let rFin : Fin (L - 1) := ⟨r, Nat.mod_lt _ (by omega)⟩
      let horizTarget := kdIntId L inst t trNext rFin
      let vertTarget :=
        if hr : r + 1 < L - 1 then kdIntId L inst t tr ⟨r + 1, hr⟩
        else tripleTrackTerm L inst t tr
      decide (v = horizTarget ∨ v = vertTarget)
    else false

private theorem kdIntId_ge_base (L : Nat) (inst : ThreeDMInst)
    (t : Fin inst.triples.length) (tr : Fin 3) (r : Fin (L - 1)) :
    3 * inst.m ≤ (kdIntId L inst t tr r).1 := by
  dsimp only [kdIntId]; omega

private theorem kdTermId_lt_base (L : Nat) (inst : ThreeDMInst)
    (tr : Fin 3) (e : Fin inst.m) :
    (kdTermId L inst tr e).1 < 3 * inst.m := by
  dsimp only [kdTermId]
  have h1 : (tr.1 + 1) * inst.m ≤ 3 * inst.m := Nat.mul_le_mul_right _ tr.2
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem kdTermId_inj (L : Nat) (inst : ThreeDMInst) {tr₁ tr₂ : Fin 3} {e₁ e₂ : Fin inst.m}
    (h : kdTermId L inst tr₁ e₁ = kdTermId L inst tr₂ e₂) : tr₁ = tr₂ ∧ e₁ = e₂ := by
  have hv := congrArg Fin.val h; dsimp only [kdTermId] at hv
  have hm : 0 < inst.m := Nat.lt_of_le_of_lt (Nat.zero_le _) e₁.2
  have hq1 : (tr₁.1 * inst.m + e₁.1) / inst.m = tr₁.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt e₁.2, Nat.add_zero]
  have hq2 : (tr₂.1 * inst.m + e₂.1) / inst.m = tr₂.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt e₂.2, Nat.add_zero]
  have htr : tr₁.1 = tr₂.1 := by rw [← hq1, hv, hq2]
  exact ⟨Fin.ext htr, Fin.ext (by rw [htr] at hv; omega)⟩

private theorem kdIntId_inj (L : Nat) (inst : ThreeDMInst)
    {t₁ t₂ : Fin inst.triples.length} {tr₁ tr₂ : Fin 3} {r₁ r₂ : Fin (L - 1)}
    (h : kdIntId L inst t₁ tr₁ r₁ = kdIntId L inst t₂ tr₂ r₂) :
    t₁ = t₂ ∧ tr₁ = tr₂ ∧ r₁ = r₂ := by
  have hv := congrArg Fin.val h; dsimp only [kdIntId] at hv
  have hsub : (t₁.1 * 3 + tr₁.1) * (L - 1) + r₁.1 = (t₂.1 * 3 + tr₂.1) * (L - 1) + r₂.1 := by omega
  have hLm : 0 < L - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) r₁.2
  have hq1 : ((t₁.1 * 3 + tr₁.1) * (L - 1) + r₁.1) / (L - 1) = t₁.1 * 3 + tr₁.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hLm, Nat.div_eq_of_lt r₁.2, Nat.add_zero]
  have hq2 : ((t₂.1 * 3 + tr₂.1) * (L - 1) + r₂.1) / (L - 1) = t₂.1 * 3 + tr₂.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hLm, Nat.div_eq_of_lt r₂.2, Nat.add_zero]
  have hblk : t₁.1 * 3 + tr₁.1 = t₂.1 * 3 + tr₂.1 := by rw [← hq1, hsub, hq2]
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by rw [hblk] at hsub; omega)⟩

private theorem kdLevel_term (L : Nat) (inst : ThreeDMInst) (tr : Fin 3) (e : Fin inst.m) :
    kdLevel L inst (kdTermId L inst tr e) = 0 := by
  dsimp only [kdLevel]; simp [kdTermId_lt_base]

private theorem kdLevel_int (L : Nat) (hL : 3 ≤ L) (inst : ThreeDMInst)
    (t : Fin inst.triples.length) (tr : Fin 3) (r : Fin (L - 1)) :
    kdLevel L inst (kdIntId L inst t tr r) = r.1 + 1 := by
  have hge : ¬ ((kdIntId L inst t tr r).1 < 3 * inst.m) := by
    have := kdIntId_ge_base L inst t tr r; omega
  dsimp only [kdLevel]
  simp only [hge, show 1 < L by omega, ↓reduceIte]
  dsimp only [kdIntId]
  rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]

private theorem kdIntId_decode (L : Nat) (hL : 3 ≤ L) (inst : ThreeDMInst)
    (u : Fin (kidneyLVertices L inst)) (hu : ¬ (u.1 < 3 * inst.m)) :
    ∃ (t : Fin inst.triples.length) (tr : Fin 3) (r : Fin (L - 1)), u = kdIntId L inst t tr r := by
  have hLm : 0 < L - 1 := by omega
  let off := u.1 - 3 * inst.m
  have hoff : off < 3 * (L - 1) * inst.triples.length := by
    have := u.2; dsimp only [kidneyLVertices] at this; omega
  have hblk_lt : off / (L - 1) < 3 * inst.triples.length := by
    apply Nat.div_lt_of_lt_mul
    have heq : (L - 1) * (3 * inst.triples.length) = 3 * (L - 1) * inst.triples.length := by ring
    omega
  refine ⟨⟨(off / (L - 1)) / 3, by omega⟩, ⟨(off / (L - 1)) % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨off % (L - 1), Nat.mod_lt _ hLm⟩, Fin.ext ?_⟩
  dsimp only [kdIntId]
  have hd1 := Nat.div_add_mod (off / (L - 1)) 3
  have hd2 := Nat.div_add_mod off (L - 1)
  have h1 : (off / (L - 1) / 3 * 3 + off / (L - 1) % 3) = off / (L - 1) := by omega
  rw [h1, Nat.mul_comm (off / (L - 1)) (L - 1), hd2]; omega

private theorem kdEdge_from_int (L : Nat) (hL : 3 ≤ L) (inst : ThreeDMInst)
    (t : Fin inst.triples.length) (tr : Fin 3) (r : Fin (L - 1))
    (v : Fin (kidneyLVertices L inst)) :
    reduce3DMToKidneyL L hL inst (kdIntId L inst t tr r) v = true ↔
      v = kdIntId L inst t ⟨(tr.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ r ∨
      v = (if hr : r.1 + 1 < L - 1 then kdIntId L inst t tr ⟨r.1 + 1, hr⟩
           else tripleTrackTerm L inst t tr) := by
  have hge : ¬ ((kdIntId L inst t tr r).1 < 3 * inst.m) := by
    have := kdIntId_ge_base L inst t tr r; omega
  have hLm : 0 < L - 1 := by omega
  dsimp only [reduce3DMToKidneyL]
  simp only [hge, ↓reduceDIte]
  dsimp only [kdIntId]
  have hsub : 3 * inst.m + ((t.1 * 3 + tr.1) * (L - 1) + r.1) - 3 * inst.m =
      (t.1 * 3 + tr.1) * (L - 1) + r.1 := Nat.add_sub_cancel_left _ _
  have hmod : ((t.1 * 3 + tr.1) * (L - 1) + r.1) % (L - 1) = r.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  have hdiv : ((t.1 * 3 + tr.1) * (L - 1) + r.1) / (L - 1) = t.1 * 3 + tr.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hLm, Nat.div_eq_of_lt r.2, Nat.add_zero]
  have htdiv : (t.1 * 3 + tr.1) / 3 = t.1 := by omega
  have htrmod : (t.1 * 3 + tr.1) % 3 = tr.1 := by omega
  simp only [hsub, hmod, hdiv, htdiv, htrmod, t.2, ↓reduceDIte, decide_eq_true_eq]

private theorem kdEdge_from_term (L : Nat) (hL : 3 ≤ L) (inst : ThreeDMInst)
    (u v : Fin (kidneyLVertices L inst)) (hu : u.1 < 3 * inst.m) :
    reduce3DMToKidneyL L hL inst u v = true ↔
      ∃ (t : Fin inst.triples.length) (tr : Fin 3),
        u = tripleTrackTerm L inst t tr ∧ v = kdIntId L inst t tr ⟨0, by omega⟩ := by
  dsimp only [reduce3DMToKidneyL]
  simp only [hu, ↓reduceDIte]
  constructor
  · intro h
    by_cases hv : v.1 < 3 * inst.m
    · simp only [hv, ↓reduceDIte] at h; cases h
    · obtain ⟨t, tr, r, rfl⟩ := kdIntId_decode L hL inst v hv
      simp only [hv, ↓reduceDIte] at h
      have hLm : 0 < L - 1 := by omega
      dsimp only [kdIntId] at h
      have hsub : 3 * inst.m + ((t.1 * 3 + tr.1) * (L - 1) + r.1) - 3 * inst.m =
          (t.1 * 3 + tr.1) * (L - 1) + r.1 := Nat.add_sub_cancel_left _ _
      have hmod : ((t.1 * 3 + tr.1) * (L - 1) + r.1) % (L - 1) = r.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      have hdiv : ((t.1 * 3 + tr.1) * (L - 1) + r.1) / (L - 1) = t.1 * 3 + tr.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hLm, Nat.div_eq_of_lt r.2, Nat.add_zero]
      have htdiv : (t.1 * 3 + tr.1) / 3 = t.1 := by omega
      have htrmod : (t.1 * 3 + tr.1) % 3 = tr.1 := by omega
      simp only [hsub, hmod, hdiv, htdiv, htrmod] at h
      by_cases hr0 : r.1 = 0
      · simp only [hr0, ↓reduceIte, t.2, ↓reduceDIte, decide_eq_true_eq] at h
        exact ⟨t, tr, h, congrArg (kdIntId L inst t tr) (Fin.ext hr0)⟩
      · simp only [hr0, ↓reduceIte] at h; cases h
  · rintro ⟨t, tr, rfl, rfl⟩
    have hv : ¬ ((kdIntId L inst t tr ⟨0, by omega⟩).1 < 3 * inst.m) := by
      have := kdIntId_ge_base L inst t tr ⟨0, by omega⟩; omega
    have hLm : 0 < L - 1 := by omega
    simp only [hv, ↓reduceDIte]
    dsimp only [kdIntId]
    have hsub : 3 * inst.m + ((t.1 * 3 + tr.1) * (L - 1) + 0) - 3 * inst.m =
        (t.1 * 3 + tr.1) * (L - 1) + 0 := Nat.add_sub_cancel_left _ _
    have hmod : ((t.1 * 3 + tr.1) * (L - 1) + 0) % (L - 1) = 0 := by
      rw [Nat.add_zero, Nat.mul_mod_left]
    have hdiv : ((t.1 * 3 + tr.1) * (L - 1) + 0) / (L - 1) = t.1 * 3 + tr.1 := by
      rw [Nat.add_zero, Nat.mul_div_cancel _ hLm]
    have htdiv : (t.1 * 3 + tr.1) / 3 = t.1 := by omega
    have htrmod : (t.1 * 3 + tr.1) % 3 = tr.1 := by omega
    simp only [hsub, hmod, hdiv, htdiv, htrmod, ↓reduceIte, t.2, ↓reduceDIte, decide_eq_true_eq]

/-- **`Abraham–Blum–Sandholm '07` Universal `L ≥ 3` `NP`-Completeness Reduction
(`reduce3DMToKidneyL_iff`, directly resolving `KidneyExchangeWanted.lean`):**
for EVERY fixed cycle cap `L ≥ 3` and EVERY `3DM` instance `inst : ThreeDMInst`,
`ThreeDMYes inst ↔ HasFullCycleCover (reduce3DMToKidneyL L hL inst) L`. -/
theorem reduce3DMToKidneyL_iff (L : Nat) (hL : 3 ≤ L) (inst : ThreeDMInst) :
    ThreeDMYes inst ↔ HasFullCycleCover (reduce3DMToKidneyL L hL inst) L := by
  constructor
  · -- Forward (`ThreeDMYes inst → HasFullCycleCover (reduce3DMToKidneyL L hL inst) L`)
    rintro ⟨f, g, hf, hg, hmem⟩
    -- For each `w : Fin inst.m`, pick an index `selIdx w : Fin inst.triples.length` with
    -- `inst.triples[selIdx w] = (w, f w, g w)`.
    have hsel_ex : ∀ w : Fin inst.m, ∃ t : Fin inst.triples.length,
        inst.triples[t.1]'t.2 = (w, f w, g w) := fun w => by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (hmem w)
      exact ⟨⟨i, hi⟩, heq⟩
    let selIdx (w : Fin inst.m) : Fin inst.triples.length := Classical.choose (hsel_ex w)
    have hsel_spec : ∀ w : Fin inst.m, inst.triples[(selIdx w).1]'(selIdx w).2 = (w, f w, g w) :=
      fun w => Classical.choose_spec (hsel_ex w)
    have hsel_inj : Function.Injective selIdx := fun w₁ w₂ heq => by
      have h1 := hsel_spec w₁; have h2 := hsel_spec w₂
      rw [heq] at h1; rw [h1] at h2; exact congrArg Prod.fst h2
    let isSel (t : Fin inst.triples.length) : Bool :=
      (List.finRange inst.m).any fun w => decide (selIdx w = t)
    have hisSel_iff : ∀ t, isSel t = true ↔ ∃ w : Fin inst.m, selIdx w = t := fun t => by
      simp [isSel]
    -- Inverses of `f` and `g` via `Equiv.ofBijective`.
    let eF := Equiv.ofBijective f hf
    let eG := Equiv.ofBijective g hg
    let ownerTriple (u : Fin (kidneyLVertices L inst)) (hu : u.1 < 3 * inst.m) :
        Fin inst.triples.length × Fin 3 :=
      if h1 : u.1 < inst.m then (selIdx ⟨u.1, h1⟩, ⟨0, by decide⟩)
      else if h2 : u.1 < 2 * inst.m then (selIdx (eF.symm ⟨u.1 - inst.m, by omega⟩), ⟨1, by decide⟩)
      else (selIdx (eG.symm ⟨u.1 - 2 * inst.m, by omega⟩), ⟨2, by decide⟩)
    -- Build explicit permutation `π`:
    -- Selected triples execute their three vertical `L`-cycles; unselected triples execute their
    -- `(L - 1)` horizontal `3`-cycles!
    let π : Fin (kidneyLVertices L inst) → Fin (kidneyLVertices L inst) := fun u =>
      if hu : u.1 < 3 * inst.m then
        let p := ownerTriple u hu
        kdIntId L inst p.1 p.2 ⟨0, by omega⟩
      else
        let off := u.1 - 3 * inst.m
        let r := off % (L - 1)
        let blk := off / (L - 1)
        let tIdx := blk / 3
        let trIdx := blk % 3
        have ht : tIdx < inst.triples.length := by
          have := u.2; dsimp only [kidneyLVertices] at this
          have h1 : blk < 3 * inst.triples.length := by
            apply Nat.div_lt_of_lt_mul
            have heq : (L - 1) * (3 * inst.triples.length) = 3 * (L - 1) * inst.triples.length := by ring
            omega
          omega
        let t : Fin inst.triples.length := ⟨tIdx, ht⟩
        let tr : Fin 3 := ⟨trIdx, Nat.mod_lt _ (by decide)⟩
        let rFin : Fin (L - 1) := ⟨r, Nat.mod_lt _ (by omega)⟩
        if isSel t then
          if hr : r + 1 < L - 1 then kdIntId L inst t tr ⟨r + 1, hr⟩
          else tripleTrackTerm L inst t tr
        else
          kdIntId L inst t ⟨(trIdx + 1) % 3, Nat.mod_lt _ (by decide)⟩ rFin
    have hπ_int : ∀ (t : Fin inst.triples.length) (tr : Fin 3) (r : Fin (L - 1)),
        π (kdIntId L inst t tr r) =
          if isSel t then
            if hr : r.1 + 1 < L - 1 then kdIntId L inst t tr ⟨r.1 + 1, hr⟩
            else tripleTrackTerm L inst t tr
          else kdIntId L inst t ⟨(tr.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ r := by
      intro t tr r
      have hge : ¬ ((kdIntId L inst t tr r).1 < 3 * inst.m) := by
        have := kdIntId_ge_base L inst t tr r; omega
      have hLm : 0 < L - 1 := by omega
      dsimp only [π]; simp only [hge, ↓reduceDIte]
      dsimp only [kdIntId]
      have hsub : 3 * inst.m + ((t.1 * 3 + tr.1) * (L - 1) + r.1) - 3 * inst.m =
          (t.1 * 3 + tr.1) * (L - 1) + r.1 := Nat.add_sub_cancel_left _ _
      have hmod : ((t.1 * 3 + tr.1) * (L - 1) + r.1) % (L - 1) = r.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      have hdiv : ((t.1 * 3 + tr.1) * (L - 1) + r.1) / (L - 1) = t.1 * 3 + tr.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hLm, Nat.div_eq_of_lt r.2, Nat.add_zero]
      have htdiv : (t.1 * 3 + tr.1) / 3 = t.1 := by omega
      have htrmod : (t.1 * 3 + tr.1) % 3 = tr.1 := by omega
      simp only [hsub, hmod, hdiv, htdiv, htrmod]
    have hπ_term : ∀ (w : Fin inst.m) (tr : Fin 3),
        π (tripleTrackTerm L inst (selIdx w) tr) = kdIntId L inst (selIdx w) tr ⟨0, by omega⟩ := by
      intro w tr
      have hsp := hsel_spec w
      have hlt : (tripleTrackTerm L inst (selIdx w) tr).1 < 3 * inst.m := by
        fin_cases tr <;> exact kdTermId_lt_base L inst _ _
      dsimp only [π]; simp only [hlt, ↓reduceDIte]
      fin_cases tr
      · dsimp only [tripleTrackTerm, kdTermId, ownerTriple]
        simp only [hsp, Nat.zero_mul, Nat.zero_add, w.2, ↓reduceDIte, Fin.eta]
      · dsimp only [tripleTrackTerm, kdTermId, ownerTriple]
        simp only [hsp, Nat.one_mul]
        have h1 : ¬ (inst.m + (f w).1 < inst.m) := by omega
        have h2 : inst.m + (f w).1 < 2 * inst.m := by omega
        simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
        have hinv : eF.symm (f w) = w := eF.symm_apply_apply w
        rw [hinv]
      · dsimp only [tripleTrackTerm, kdTermId, ownerTriple]
        simp only [hsp]
        have h1 : ¬ (2 * inst.m + (g w).1 < inst.m) := by omega
        have h2 : ¬ (2 * inst.m + (g w).1 < 2 * inst.m) := by omega
        simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
        have hinv : eG.symm (g w) = w := eG.symm_apply_apply w
        rw [hinv]
    have hterm_cover : ∀ u : Fin (kidneyLVertices L inst), u.1 < 3 * inst.m →
        ∃ w tr, u = tripleTrackTerm L inst (selIdx w) tr := by
      intro u hu
      by_cases h1 : u.1 < inst.m
      · refine ⟨⟨u.1, h1⟩, ⟨0, by decide⟩, Fin.ext ?_⟩
        dsimp only [tripleTrackTerm, kdTermId]; simp [hsel_spec]
      · by_cases h2 : u.1 < 2 * inst.m
        · let x : Fin inst.m := ⟨u.1 - inst.m, by omega⟩
          refine ⟨eF.symm x, ⟨1, by decide⟩, Fin.ext ?_⟩
          dsimp only [tripleTrackTerm, kdTermId]
          have hf_eq : f (eF.symm x) = x := eF.apply_symm_apply x
          simp only [hsel_spec, hf_eq, Nat.one_mul]; dsimp only [x]; omega
        · let y : Fin inst.m := ⟨u.1 - 2 * inst.m, by omega⟩
          refine ⟨eG.symm y, ⟨2, by decide⟩, Fin.ext ?_⟩
          dsimp only [tripleTrackTerm, kdTermId]
          have hg_eq : g (eG.symm y) = y := eG.apply_symm_apply y
          simp only [hsel_spec, hg_eq]; dsimp only [y]; omega
    have hiter_sel : ∀ (w : Fin inst.m) (tr : Fin 3) (k : Nat) (hk : k < L - 1),
        (π^[k + 1]) (tripleTrackTerm L inst (selIdx w) tr) = kdIntId L inst (selIdx w) tr ⟨k, hk⟩ := by
      intro w tr k
      induction k with
      | zero => intro _; simpa using hπ_term w tr
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (by omega), hπ_int]
        have hsel : isSel (selIdx w) = true := (hisSel_iff _).mpr ⟨w, rfl⟩
        simp only [hsel, ↓reduceIte, hk, ↓reduceDIte]
    have hret_sel : ∀ (w : Fin inst.m) (tr : Fin 3),
        (π^[L]) (tripleTrackTerm L inst (selIdx w) tr) = tripleTrackTerm L inst (selIdx w) tr := by
      intro w tr
      have hL_eq : L = (L - 2 + 1) + 1 := by omega
      rw [show (π^[L]) = (π^[(L - 2 + 1) + 1]) from congrArg (Nat.iterate π) hL_eq]
      rw [Function.iterate_succ_apply', hiter_sel w tr (L - 2) (by omega), hπ_int]
      have hsel : isSel (selIdx w) = true := (hisSel_iff _).mpr ⟨w, rfl⟩
      simp only [hsel, ↓reduceIte, show ¬ (L - 2 + 1 < L - 1) by omega, ↓reduceDIte]
    have hret : ∀ u : Fin (kidneyLVertices L inst), ∃ k : Nat, 2 ≤ k ∧ k ≤ L ∧ (π^[k]) u = u := by
      intro u
      by_cases hu : u.1 < 3 * inst.m
      · obtain ⟨w, tr, rfl⟩ := hterm_cover u hu
        exact ⟨L, by omega, le_refl L, hret_sel w tr⟩
      · obtain ⟨t, tr, r, rfl⟩ := kdIntId_decode L hL inst u hu
        cases hst : isSel t
        · -- Unselected: horizontal 3-cycle!
          refine ⟨3, by decide, hL, ?_⟩
          have h1 := hπ_int t tr r; rw [hst] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          have h2 := hπ_int t ⟨(tr.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ r
          rw [hst] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
          have h3 := hπ_int t ⟨((tr.1 + 1) % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩ r
          rw [hst] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
          have hcyc3 : (⟨(((tr.1 + 1) % 3 + 1) % 3 + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = tr := by
            fin_cases tr <;> decide
          rw [hcyc3] at h3
          simpa [Function.iterate_succ_apply', h1, h2] using h3
        · -- Selected: conjugate of `tripleTrackTerm`, so period `L`!
          obtain ⟨w, rfl⟩ := (hisSel_iff t).mp hst
          refine ⟨L, by omega, le_refl L, ?_⟩
          rw [← hiter_sel w tr r.1 r.2, ← Function.iterate_add_apply, Nat.add_comm,
              Function.iterate_add_apply, hret_sel w tr]
    have hbij : Function.Bijective π := by
      refine Finite.injective_iff_bijective.mp fun u v huv => ?_
      obtain ⟨ku, hku2, _, hku⟩ := hret u
      obtain ⟨kv, hkv2, _, hkv⟩ := hret v
      have hmul : ∀ (x : Fin (kidneyLVertices L inst)) (k m : Nat), (π^[k]) x = x → (π^[m * k]) x = x := by
        intro x k m hk; induction m with
        | zero => rw [Nat.zero_mul]; rfl
        | succ m ihm => rw [Nat.succ_mul, Function.iterate_add_apply, hk, ihm]
      have h1 := hmul u ku kv hku; rw [Nat.mul_comm] at h1
      have h2 := hmul v kv ku hkv
      have hpos : 1 ≤ ku * kv := Nat.mul_pos (by omega) (by omega)
      have hinv1 : (π^[ku * kv - 1]) (π u) = u := by
        rw [← Function.iterate_succ_apply, show (ku * kv - 1).succ = ku * kv by omega]; exact h1
      have hinv2 : (π^[ku * kv - 1]) (π v) = v := by
        rw [← Function.iterate_succ_apply, show (ku * kv - 1).succ = ku * kv by omega]; exact h2
      rw [← hinv1, huv, hinv2]
    refine ⟨π, hbij, ?_, ?_, hret⟩
    · intro u
      by_cases hu : u.1 < 3 * inst.m
      · obtain ⟨w, tr, rfl⟩ := hterm_cover u hu
        rw [hπ_term]
        intro heq
        have h1 := kdIntId_ge_base L inst (selIdx w) tr ⟨0, by omega⟩
        rw [heq] at h1; omega
      · obtain ⟨t, tr, r, rfl⟩ := kdIntId_decode L hL inst u hu
        rw [hπ_int]
        cases isSel t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro heq
          have htr := (kdIntId_inj L inst heq).2.1
          have hv := congrArg Fin.val htr; dsimp at hv; have := tr.2; omega
        · simp only [↓reduceIte]
          split_ifs with hr
          · intro heq; have hr_eq := congrArg Fin.val (kdIntId_inj L inst heq).2.2; dsimp at hr_eq; omega
          · intro heq
            have h1 := kdIntId_ge_base L inst t tr r
            have hlt : (tripleTrackTerm L inst t tr).1 < 3 * inst.m := by
              fin_cases tr <;> exact kdTermId_lt_base L inst _ _
            rw [heq] at hlt; omega
    · intro u
      by_cases hu : u.1 < 3 * inst.m
      · obtain ⟨w, tr, rfl⟩ := hterm_cover u hu
        rw [hπ_term, kdEdge_from_term L hL inst _ _ hu]
        exact ⟨selIdx w, tr, rfl, rfl⟩
      · obtain ⟨t, tr, r, rfl⟩ := kdIntId_decode L hL inst u hu
        rw [hπ_int, kdEdge_from_int L hL inst t tr r]
        cases isSel t <;> simp
  · -- Backward (`HasFullCycleCover (reduce3DMToKidneyL L hL inst) L → ThreeDMYes inst`)
    rintro ⟨π, hbij, hfp, hG, hret⟩
    -- Level-grading lemma 1: along any single edge `u → π u`, either `kdLevel (π u) ≤ kdLevel u + 1`
    -- (and `= 1` when `kdLevel u = 0`), or `kdLevel u = L - 1` and `kdLevel (π u) = 0`.
    have hlvl_step : ∀ u : Fin (kidneyLVertices L inst),
        (kdLevel L inst u = 0 → kdLevel L inst (π u) = 1) ∧
        (0 < kdLevel L inst u →
          kdLevel L inst (π u) = kdLevel L inst u ∨
          (kdLevel L inst u < L - 1 ∧ kdLevel L inst (π u) = kdLevel L inst u + 1) ∨
          (kdLevel L inst u = L - 1 ∧ kdLevel L inst (π u) = 0)) := by
      intro u
      by_cases hu : u.1 < 3 * inst.m
      · have h0 : kdLevel L inst u = 0 := by dsimp only [kdLevel]; simp [hu]
        obtain ⟨t, tr, _, hπu⟩ := (kdEdge_from_term L hL inst u (π u) hu).mp (hG u)
        exact ⟨fun _ => by rw [hπu, kdLevel_int L hL], fun h => by omega⟩
      · obtain ⟨t, tr, r, rfl⟩ := kdIntId_decode L hL inst u hu
        have hru : kdLevel L inst (kdIntId L inst t tr r) = r.1 + 1 := kdLevel_int L hL inst t tr r
        refine ⟨fun h => by omega, fun _ => ?_⟩
        rcases (kdEdge_from_int L hL inst t tr r (π _)).mp (hG _) with hh | hv
        · left; rw [hh, kdLevel_int L hL, hru]
        · by_cases hr : r.1 + 1 < L - 1
          · simp only [hr, ↓reduceDIte] at hv
            right; left; rw [hv, hru]; exact ⟨hr, kdLevel_int L hL inst t tr ⟨r.1 + 1, hr⟩⟩
          · simp only [hr, ↓reduceDIte] at hv
            right; right; rw [hv, hru]
            have h0 : kdLevel L inst (tripleTrackTerm L inst t tr) = 0 := by
              fin_cases tr <;> exact kdLevel_term L inst _ _
            exact ⟨by omega, h0⟩
    -- Level-grading lemma 2: starting from any terminal `u` (`kdLevel u = 0`), for `j < L` we have
    -- `kdLevel (π^[j] u) ≤ j`, and `kdLevel (π^[j] u) = 0` for `1 ≤ j ≤ L` forces `j = L` AND
    -- `kdLevel (π^[r] u) = r` for all `0 ≤ r < L` (pure vertical `L`-cycle)!
    have hlvl_bound : ∀ (u : Fin (kidneyLVertices L inst)), kdLevel L inst u = 0 →
        ∀ j : Nat, 1 ≤ j → j < L → 1 ≤ kdLevel L inst ((π^[j]) u) ∧ kdLevel L inst ((π^[j]) u) ≤ j := by
      intro u hu j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro _ hlt
        cases j with
        | zero =>
          simp only [Nat.zero_add, Function.iterate_one]
          have h1 := (hlvl_step u).1 hu; omega
        | succ j' =>
          have hih := ih (by omega) (by omega)
          rw [Function.iterate_succ_apply']
          rcases (hlvl_step ((π^[j' + 1]) u)).2 (by omega) with hEq | ⟨hLt, hInc⟩ | ⟨hMax, _⟩
          · omega
          · omega
          · omega
    have hterm_pure_vert : ∀ (u : Fin (kidneyLVertices L inst)), u.1 < 3 * inst.m →
        ∃ (t : Fin inst.triples.length) (tr : Fin 3),
          u = tripleTrackTerm L inst t tr ∧
          π u = kdIntId L inst t tr ⟨0, by omega⟩ ∧
          (∀ r : Fin (L - 1), (π^[r.1 + 1]) u = kdIntId L inst t tr r) := by
      intro u hu
      have hu0 : kdLevel L inst u = 0 := by dsimp only [kdLevel]; simp [hu]
      obtain ⟨k, hk2, hkL, hk⟩ := hret u
      have hk_eq : k = L := by
        by_contra hne
        have hb := hlvl_bound u hu0 k (by omega) (by omega)
        rw [hk, hu0] at hb; omega
      rw [hk_eq] at hk
      -- Since `kdLevel (π^[L] u) = 0`, we must have `kdLevel (π^[L - 1] u) = L - 1`, and inductively
      -- `kdLevel (π^[j] u) = j` for EVERY `j ≤ L - 1`!
      have hlvl_exact : ∀ j : Nat, j ≤ L - 1 → kdLevel L inst ((π^[j]) u) = j := by
        intro j hj
        have hstep_up : ∀ d : Nat, d ≤ L - 1 → kdLevel L inst ((π^[L - 1 - d]) u) = L - 1 - d := by
          intro d
          induction d with
          | zero =>
            intro _
            have hL1 : (π^[L]) u = π ((π^[L - 1]) u) := by
              rw [show (π^[L]) = (π^[(L - 1) + 1]) from congrArg (Nat.iterate π) (by omega),
                Function.iterate_succ_apply']
            have hb := hlvl_bound u hu0 (L - 1) (by omega) (by omega)
            rcases (hlvl_step ((π^[L - 1]) u)).2 (by omega) with hEq | ⟨_, hInc⟩ | ⟨hMax, _⟩
            · rw [← hL1, hk, hu0] at hEq; omega
            · rw [← hL1, hk, hu0] at hInc; omega
            · simpa using hMax
          | succ d ihd =>
            intro hd
            have hnext := ihd (by omega)
            have hstep' : (π^[L - 1 - d]) u = π ((π^[L - 1 - (d + 1)]) u) := by
              rw [show (π^[L - 1 - d]) = (π^[(L - 1 - (d + 1)) + 1]) from
                congrArg (Nat.iterate π) (by omega), Function.iterate_succ_apply']
            by_cases hz : L - 1 - (d + 1) = 0
            · rw [hz]; exact hu0
            · have hb := hlvl_bound u hu0 (L - 1 - (d + 1)) (by omega) (by omega)
              rcases (hlvl_step ((π^[L - 1 - (d + 1)]) u)).2 (by omega) with hEq | ⟨_, hInc⟩ | ⟨_, hZero⟩
              · rw [← hstep', hnext] at hEq; omega
              · rw [← hstep', hnext] at hInc; omega
              · rw [← hstep', hnext] at hZero; omega
        have := hstep_up (L - 1 - j) (by omega)
        rwa [show L - 1 - (L - 1 - j) = j by omega] at this
      obtain ⟨t, tr, hu_eq, hπu⟩ := (kdEdge_from_term L hL inst u (π u) hu).mp (hG u)
      refine ⟨t, tr, hu_eq, hπu, ?_⟩
      intro r
      rcases r with ⟨rv, hrv⟩
      induction rv with
      | zero => simpa using hπu
      | succ rv ihr =>
        have hprev := ihr (by omega)
        rw [Function.iterate_succ_apply', hprev]
        have hnext_lvl := hlvl_exact (rv + 2) (by omega)
        rw [Function.iterate_succ_apply', hprev] at hnext_lvl
        rcases (kdEdge_from_int L hL inst t tr ⟨rv, by omega⟩ _).mp (hG _) with hh | hv
        · rw [hh, kdLevel_int L hL] at hnext_lvl; dsimp only [] at hnext_lvl; omega
        · simp only [hrv, ↓reduceDIte] at hv; exact hv
    -- Consequence: for ANY triple `t`, if track `tr` is NOT on a horizontal 3-cycle at layer `0`,
    -- then `(t, tr, 0)` has `π^{-1} (t, tr, 0) = tripleTrackTerm L inst t tr`!
    -- Even better: for ANY triple `t` and ANY track `tr`:
    -- EITHER `π (kdIntId t tr 0) = kdIntId t (tr+1) 0` (horizontal)
    -- OR `π (tripleTrackTerm t tr) = kdIntId t tr 0` (vertical)!
    have hlayer0_dichotomy : ∀ (t : Fin inst.triples.length) (tr : Fin 3),
        (π (kdIntId L inst t tr ⟨0, by omega⟩) =
          kdIntId L inst t ⟨(tr.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ ⟨0, by omega⟩) ∨
        (π (tripleTrackTerm L inst t tr) = kdIntId L inst t tr ⟨0, by omega⟩) := by
      intro t tr
      obtain ⟨u, hu⟩ := hbij.2 (kdIntId L inst t tr ⟨0, by omega⟩)
      by_cases hut : u.1 < 3 * inst.m
      · right
        obtain ⟨t', tr', hu_eq, hπu⟩ := (kdEdge_from_term L hL inst u (π u) hut).mp (hG u)
        rw [hu] at hπu
        obtain ⟨ht', htr', _⟩ := kdIntId_inj L inst hπu
        subst ht'; subst htr'; rwa [← hu_eq]
      · left
        obtain ⟨t', tr', r', rfl⟩ := kdIntId_decode L hL inst u hut
        -- `π (t', tr', r') = (t, tr, 0)` (level 1), so by `kdEdge_from_int` it MUST be a horizontal
        -- edge (`r' = 0`, `t' = t`, `tr = (tr' + 1) % 3`)!
        have hG' := (kdEdge_from_int L hL inst t' tr' r' _).mp (hG _)
        rw [hu] at hG'
        rcases hG' with hh | hv
        · obtain ⟨ht', _, hr'⟩ := kdIntId_inj L inst hh
          subst ht'
          -- Now `kdIntId t tr 0` has an incoming horizontal edge from `kdIntId t tr' 0` (`r' = 0`).
          -- Could `π (kdIntId t tr 0)` be vertical (`level 2`)?
          -- NO! If `π` went vertical, then its orbit would NEVER visit level 0 (contradicting
          -- `hterm_pure_vert`!) OR would have level strictly increasing past `1` and unable to return
          -- to `kdIntId t tr' 0` (level `1`) without visiting level `0`!
          rcases (kdEdge_from_int L hL inst t tr ⟨0, by omega⟩ _).mp (hG _) with hh2 | hv2
          · exact hh2
          · exfalso
            -- Show NO element of the orbit of `kdIntId t tr 0` can reach level `0`, yet `kdIntId t tr' 0`
            -- is in the SAME orbit (`π (kdIntId t tr' 0) = kdIntId t tr 0`) and has level `1`!
            have h0lt : 0 + 1 < L - 1 := by omega
            simp only [h0lt, ↓reduceDIte] at hv2
            -- If any `m` has `((π^[m]) (kdIntId t tr 0)).1 < 3 * inst.m`, then `hterm_pure_vert`
            -- gives `π (tripleTrackTerm ...) = kdIntId t tr 0` -> contradicts `hbij.1` since
            -- `π (kdIntId t tr' 0) = kdIntId t tr 0`!
            have hno_lvl0 : ∀ m : Nat, 1 ≤ kdLevel L inst ((π^[m]) (kdIntId L inst t tr ⟨0, by omega⟩)) := by
              intro m
              by_contra hlt0
              have hm0 : kdLevel L inst ((π^[m]) (kdIntId L inst t tr ⟨0, by omega⟩)) = 0 := by omega
              have hterm_lt : ((π^[m]) (kdIntId L inst t tr ⟨0, by omega⟩)).1 < 3 * inst.m := by
                dsimp only [kdLevel] at hm0; split_ifs at hm0 <;> omega
              obtain ⟨k, _, _, hk⟩ := hret (kdIntId L inst t tr ⟨0, by omega⟩)
              -- Since `kdIntId t tr 0` is in the orbit of a terminal `w0`, `w0` has pure vertical
              -- orbit of length `L`, so `π^{-1} (kdIntId t tr 0)` is a terminal (contradiction!).
              set w0 := (π^[m]) (kdIntId L inst t tr ⟨0, by omega⟩)
              obtain ⟨t0, tr0, hw0, hπw0, hiter_w0⟩ := hterm_pure_vert w0 hterm_lt
              have hinv_m : ∃ s < L, (π^[s]) w0 = kdIntId L inst t tr ⟨0, by omega⟩ := by
                obtain ⟨kw, _, hkwL, hkw⟩ := hret w0
                have hkw_eq : kw = L := by
                  by_contra hne
                  have hb := hlvl_bound w0 hm0 kw (by omega) (by omega)
                  rw [hkw, hm0] at hb; omega
                rw [hkw_eq] at hkw
                -- `kdIntId t tr 0` satisfies `(π^[m]) (kdIntId t tr 0) = w0`, and `(π^[L]) w0 = w0`,
                -- so `(π^[L - m % L]) w0 = kdIntId t tr 0` (modulo `L`)!
                have hmod_it : ∀ q : Nat, (π^[q * L]) w0 = w0 := fun q => by
                  induction q with
                  | zero => rw [Nat.zero_mul]; rfl
                  | succ q ihq => rw [Nat.succ_mul, Function.iterate_add_apply, hkw, ihq]
                let s := (L - m % L) % L
                refine ⟨s, Nat.mod_lt _ (by omega), ?_⟩
                have htot : ∃ q, m + s = q * L := ⟨m / L + (if m % L = 0 then 0 else 1), by
                  dsimp only [s]
                  have hd := Nat.div_add_mod m L
                  rw [Nat.mul_comm] at hd
                  by_cases hmL : m % L = 0
                  · rw [hmL, Nat.add_zero] at hd
                    simp [hmL, hd]
                  · have hltL : L - m % L < L :=
                      Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hmL)
                    have hmodlt : m % L < L := Nat.mod_lt m (by omega)
                    rw [Nat.mod_eq_of_lt hltL]
                    simp only [hmL, ↓reduceIte, Nat.add_mul, Nat.one_mul]
                    omega⟩
                obtain ⟨q, hq⟩ := htot
                apply hbij.1.iterate m
                rw [← Function.iterate_add_apply, hq, hmod_it q]
              obtain ⟨s, hsL, hs_eq⟩ := hinv_m
              cases s with
              | zero =>
                simp only [Function.iterate_zero_apply] at hs_eq
                have h1 := kdIntId_ge_base L inst t tr ⟨0, by omega⟩
                rw [← hs_eq] at h1; omega
              | succ s' =>
                have hspec := hiter_w0 ⟨s', by omega⟩
                rw [hs_eq] at hspec
                obtain ⟨ht0, htr0, hs0⟩ := kdIntId_inj L inst hspec.symm
                have hs'0 : s' = 0 := congrArg Fin.val hs0
                subst ht0; subst htr0; subst hs'0
                rw [← hπw0] at hu
                have hcontra := hbij.1 hu
                have h1 := kdIntId_ge_base L inst t0 tr' r'
                rw [hcontra] at h1; omega
            -- Now since `kdLevel ≥ 1` everywhere on the orbit of `kdIntId t tr 0`, `kdLevel` is
            -- non-decreasing along the orbit!
            have hmono : ∀ m : Nat, 2 ≤ kdLevel L inst ((π^[m + 1]) (kdIntId L inst t tr ⟨0, by omega⟩)) := by
              intro m
              induction m with
              | zero =>
                simp only [Nat.zero_add, Function.iterate_one, hv2, kdLevel_int L hL]; omega
              | succ m ihm =>
                rw [Function.iterate_succ_apply']
                have hpos : 0 < kdLevel L inst ((π^[m + 1]) (kdIntId L inst t tr ⟨0, by omega⟩)) := by omega
                rcases (hlvl_step _).2 hpos with hEq | ⟨_, hInc⟩ | ⟨_, hZero⟩
                · omega
                · omega
                · have hge1 := hno_lvl0 (m + 2)
                  rw [Function.iterate_succ_apply'] at hge1; omega
            obtain ⟨k, hk2, _, hk⟩ := hret (kdIntId L inst t tr ⟨0, by omega⟩)
            have h2 := hmono (k - 1)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hk, kdLevel_int L hL] at h2
            dsimp only [] at h2; omega
        · split_ifs at hv with hr'
          · have hr0 := congrArg Fin.val (kdIntId_inj L inst hv).2.2; dsimp at hr0; omega
          · have h1 := kdIntId_ge_base L inst t tr ⟨0, by omega⟩
            have hlt : (tripleTrackTerm L inst t' tr').1 < 3 * inst.m := by
              fin_cases tr' <;> exact kdTermId_lt_base L inst _ _
            rw [← hv] at hlt; omega
    -- Now couple all 3 tracks of every triple `t`!
    -- If track `0` is entered by its terminal (`π (w_t) = (t, 0, 0)`), then track `1` CANNOT be on
    -- a horizontal 3-cycle (otherwise track `2` maps to `(t, 0, 0)`, violating `hbij.1`!), so
    -- tracks `1` and `2` MUST ALSO be entered by their terminals `x_t` and `y_t`!
    have hall_three : ∀ (t : Fin inst.triples.length),
        π (tripleTrackTerm L inst t ⟨0, by decide⟩) = kdIntId L inst t ⟨0, by decide⟩ ⟨0, by omega⟩ →
        π (tripleTrackTerm L inst t ⟨1, by decide⟩) = kdIntId L inst t ⟨1, by decide⟩ ⟨0, by omega⟩ ∧
        π (tripleTrackTerm L inst t ⟨2, by decide⟩) = kdIntId L inst t ⟨2, by decide⟩ ⟨0, by omega⟩ := by
      intro t h0
      have h2 : π (tripleTrackTerm L inst t ⟨2, by decide⟩) = kdIntId L inst t ⟨2, by decide⟩ ⟨0, by omega⟩ := by
        rcases hlayer0_dichotomy t ⟨2, by decide⟩ with hh2 | hv2
        · exfalso
          have hcontra := hbij.1 (hh2.trans h0.symm)
          have h1 := kdIntId_ge_base L inst t ⟨2, by decide⟩ ⟨0, by omega⟩
          have hlt := kdTermId_lt_base L inst ⟨0, by decide⟩ (inst.triples[t.1]'t.2).1
          dsimp only [tripleTrackTerm] at hcontra; rw [← hcontra] at hlt; omega
        · exact hv2
      have h1 : π (tripleTrackTerm L inst t ⟨1, by decide⟩) = kdIntId L inst t ⟨1, by decide⟩ ⟨0, by omega⟩ := by
        rcases hlayer0_dichotomy t ⟨1, by decide⟩ with hh1 | hv1
        · exfalso
          have hcontra := hbij.1 (hh1.trans h2.symm)
          have hge := kdIntId_ge_base L inst t ⟨1, by decide⟩ ⟨0, by omega⟩
          have hlt := kdTermId_lt_base L inst ⟨2, by decide⟩ (inst.triples[t.1]'t.2).2.2
          dsimp only [tripleTrackTerm] at hcontra; rw [← hcontra] at hlt; omega
        · exact hv1
      exact ⟨h1, h2⟩
    -- Extract the `3DM` bijections `f, g : Fin inst.m → Fin inst.m` directly from `π` on `W`!
    have hw_sel : ∀ w : Fin inst.m, ∃ t : Fin inst.triples.length,
        (inst.triples[t.1]'t.2).1 = w ∧
        π (kdTermId L inst ⟨0, by decide⟩ w) = kdIntId L inst t ⟨0, by decide⟩ ⟨0, by omega⟩ := by
      intro w
      have hlt := kdTermId_lt_base L inst ⟨0, by decide⟩ w
      obtain ⟨t, tr, hterm, hπw⟩ := (kdEdge_from_term L hL inst _ _ hlt).mp (hG _)
      fin_cases tr
      · obtain ⟨_, hw⟩ := kdTermId_inj L inst hterm
        exact ⟨t, hw.symm, hπw⟩
      · exact absurd (kdTermId_inj L inst hterm).1 (by decide)
      · exact absurd (kdTermId_inj L inst hterm).1 (by decide)
    let tOf (w : Fin inst.m) : Fin inst.triples.length := Classical.choose (hw_sel w)
    have htOf_spec : ∀ w : Fin inst.m,
        (inst.triples[(tOf w).1]'(tOf w).2).1 = w ∧
        π (kdTermId L inst ⟨0, by decide⟩ w) = kdIntId L inst (tOf w) ⟨0, by decide⟩ ⟨0, by omega⟩ :=
      fun w => Classical.choose_spec (hw_sel w)
    let f : Fin inst.m → Fin inst.m := fun w => (inst.triples[(tOf w).1]'(tOf w).2).2.1
    let g : Fin inst.m → Fin inst.m := fun w => (inst.triples[(tOf w).1]'(tOf w).2).2.2
    have htOf_tracks : ∀ w : Fin inst.m,
        π (kdTermId L inst ⟨1, by decide⟩ (f w)) = kdIntId L inst (tOf w) ⟨1, by decide⟩ ⟨0, by omega⟩ ∧
        π (kdTermId L inst ⟨2, by decide⟩ (g w)) = kdIntId L inst (tOf w) ⟨2, by decide⟩ ⟨0, by omega⟩ := by
      intro w
      have h0 : π (tripleTrackTerm L inst (tOf w) ⟨0, by decide⟩) =
          kdIntId L inst (tOf w) ⟨0, by decide⟩ ⟨0, by omega⟩ := by
        dsimp only [tripleTrackTerm]; rw [(htOf_spec w).1]; exact (htOf_spec w).2
      exact hall_three (tOf w) h0
    have hf_inj : Function.Injective f := fun w₁ w₂ heq => by
      have h1 := (htOf_tracks w₁).1
      have h2 := (htOf_tracks w₂).1
      rw [heq, h2] at h1
      have ht_eq := (kdIntId_inj L inst h1).1
      have hw1 := (htOf_spec w₁).1; have hw2 := (htOf_spec w₂).1
      rw [ht_eq] at hw2; rw [← hw1, hw2]
    have hg_inj : Function.Injective g := fun w₁ w₂ heq => by
      have h1 := (htOf_tracks w₁).2
      have h2 := (htOf_tracks w₂).2
      rw [heq, h2] at h1
      have ht_eq := (kdIntId_inj L inst h1).1
      have hw1 := (htOf_spec w₁).1; have hw2 := (htOf_spec w₂).1
      rw [ht_eq] at hw2; rw [← hw1, hw2]
    refine ⟨f, g, Finite.injective_iff_bijective.mp hf_inj, Finite.injective_iff_bijective.mp hg_inj,
      fun w => ?_⟩
    have hmem := List.getElem_mem (tOf w).2
    have heq : inst.triples[(tOf w).1]'(tOf w).2 = (w, f w, g w) := by
      rcases htr : inst.triples[(tOf w).1]'(tOf w).2 with ⟨w', x', y'⟩
      have hw' : w' = w := by have := (htOf_spec w).1; rw [htr] at this; exact this
      dsimp only [f, g]; rw [htr, hw']
    rwa [← heq]

/-- **Chained `3-SAT → 3DM → Kidney(L)` Reduction (`reduce3SATToKidneyL_iff`):**
combines `GJ78StrongNP.reduce3SATTo3DM_iff` with `reduce3DMToKidneyL_iff` for every fixed
`L ≥ 3`, with explicit polynomial vertex bound. -/
theorem reduce3SATToKidneyL_iff (L : Nat) (hL : 3 ≤ L) (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ HasFullCycleCover (reduce3DMToKidneyL L hL (reduce3SATTo3DM φ)) L :=
  (reduce3SATTo3DM_iff φ).trans (reduce3DMToKidneyL_iff L hL (reduce3SATTo3DM φ))

/-! ## Section 4: Live `PNP` Bridge & Single Grand Barrier Capstone -/

/-- **Choice-Free Matching, Comparator-Circuit (`CC`/`VCC*`), & Phase-Transition Atlas
(`matching_cc_vcc_phase_transition_atlas_choice_free`):**
bridges Modules 1–4 directly into `AKS83ComparatorAndHalverCore`,
`AV18KasteleynPlanarNCMatchingCore`, `FGT16BipartiteQuasiNCMatchingCore`, `VLAndVNLSavitchNC2`,
`PichVTC0AndVNC1Unprovability`, and `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`
without `[Entailment.Consistent Peano]`. -/
theorem matching_cc_vcc_phase_transition_atlas_choice_free :
    -- (1) Comparator-circuit robustness (`CC` / `FCC` / `AC⁰(CCV)` + AKS halver lift)
    ((∀ {W : Nat} (net : CompNet W) (v : Fin W → Bool),
        wireWeight (CompNet.eval net v) = wireWeight v) ∧
     (∀ L : Word → Bool, InCC L → InBM_P L) ∧
     (∀ L : Word → Bool, InAC0CCV L ↔ InCC L)) ∧
    -- (2) `Subramanian '94` Stable Marriage `CC`-completeness & `Feder '92` network-stability lift
    ((∀ {n : Nat} (inst : SMInst n),
        IsStableMatching inst (manOptimalMatching inst) ∧
        ∀ μ, IsStableMatching inst μ → ∀ m, (inst.manRank m (manOptimalMatching inst m)).1 ≤ (inst.manRank m (μ m)).1) ∧
     (∀ {n : Nat} (inst : SMInst n) (m : Fin n) (k : Fin (n + 1)),
        ccvWord (encodeSMGridQuery inst m k) = decide (k.1 ≤ (inst.manRank m (manOptimalMatching inst m)).1))) ∧
    -- (3) `Lê–Cook–Ye '11` `VCC*` (`VL ⊆ VCC*`, Stable Marriage witnessing) & `Cook–Filmus–Lê '14` oracle seps
    ((∀ L, ProvablyDefinesLangCN .vl L → ProvablyDefinesLangVCC L) ∧
     (∀ (M : Nat) (hM : 2 ≤ M) (steps d : Nat) (_hd : d < steps) (C : RelPtrCircuit M),
        C.DepthBounded d → C.gates.length < M →
        ∃ A : Nat → Fin M → Fin M,
          (∀ x : Fin M, relCompPointerEval (by omega) A steps x =
            decide (x = pointerChase (by omega) A steps)) ∧
          C.eval (by omega) A ≠ pointerChaseBit (by omega) A steps) ∧
     (∀ (W : Nat) (net : List (LinearCompOracleStep W)) (x out : Fin W),
        ((dualQueryOrParallelCircuit W).depth = 2 ∧
         ∀ B : Bool × Fin W → Bool, (dualQueryOrParallelCircuit W).eval B x = dualQueryOr B x) ∧
        ∃ B : Bool × Fin W → Bool,
          evalLinearCompOracleNet B net (oneHotVec x) out ≠ dualQueryOr B x)) ∧
    -- (4) `Irving '85` (`SR ∈ P`), `Ronn '90` (`SRT` `NP`-complete), & `ABS '07` kidney trichotomy
    (((∀ i : Fin 6, ∃ j : Fin 6, srWitness6Phase1Table.active i j = true) ∧
      (¬ ∃ μ : Fin 6 → Fin 6, IsStableRoommates srWitness6 μ) ∧
      IsStableRoommates srWitness6Yes srWitness6YesMatching) ∧
     ((¬ ∃ μ : Fin 4 → Fin 4, IsWeaklyStableSRT srtStrict4 μ) ∧
      IsWeaklyStableSRT srtTied4 srtTied4Matching ∧
      ∀ φ : Formula3SAT, Satisfiable3SAT φ ↔ ∃ μ, IsWeaklyStableSRT (reduce3SATToSRT φ) μ) ∧
     ((∀ {n : Nat} (G : KidneyGraph n), HasFullCycleCover G 2 ↔
        ∃ μ, IsPerfectMatching μ ∧ ∀ u, G u (μ u) = true ∧ G (μ u) u = true) ∧
      (∀ (L : Nat) (hL : 3 ≤ L) (φ : Formula3SAT),
        Satisfiable3SAT φ ↔ HasFullCycleCover (reduce3DMToKidneyL L hL (reduce3SATTo3DM φ)) L) ∧
      (∀ {n : Nat} (G : KidneyGraph n), (∀ u, G u u = false) →
        (HasFullCycleCover G n ↔ ∃ M : BipPM n, M.inGraph G = true)))) ∧
    -- (5) Live `PNP` matching & barrier bridges (`AV '18`, `FGT '16`, `VL/VNL/VNC²`, `Pich '15`,
    --     and choice-free `GrandBarrierSynthesis`)
    (((∀ x : Fin 3 → ℚ, ((skewPencil3 ℚ).eval x).det = 0) ∧ ¬ HasCommonKernel (skewPencil3 ℚ)) ∧
     (∀ n : Nat, 1 ≤ n → 2 * n < 4 * 2 ^ (Nat.log 2 (n + 1) + 1)) ∧
     (∀ L, InNL L → InNC2 L) ∧
     (∀ L, InNC2 L → InBM_P L) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨fun net v => compNet_wireWeight_eq net v, fun _ => inCC_subset_inBM_P, inAC0CCV_iff_inCC⟩,
   ⟨fun inst => manOptimalMatching_spec inst,
    fun inst m k => encodeSMGridQuery_valid_eval inst m k⟩,
   ⟨fun _ h => provablyDefinesLangCN_vl_to_vccStar h,
    fun _ hM steps d hd C hC hSz => cook_filmus_le_relativized_cc_not_in_nc hM steps d hd C hC hSz,
    fun _ net x out => cook_filmus_le_relativized_nc_not_in_cc net x out⟩,
   ⟨irving85_phase2_odd_rotation_witness,
    ⟨srtTieFlip4_witness.1, srtTieFlip4_witness.2, reduce3SATToSRT_iff⟩,
    ⟨fun G => kidneyL2_iff_undirectedMatching G, reduce3SATToKidneyL_iff,
     fun G hirr => kidneyUnbounded_iff_bipartitePM G hirr⟩⟩,
   ⟨skewPencil3_commRank_le_two_yet_ncRank_three ℚ, fgt16_round_count_suffices,
    vl_vnl_vnc2_witnessing_synthesis.2.2.2.2.2.1, vl_vnl_vnc2_witnessing_synthesis.2.2.2.2.2.2.2,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩⟩

/-- **Final Grand Barrier Capstone (`matching_cc_vcc_grand_barrier_capstone`):**
isolates `[Entailment.Consistent Peano]` strictly to this single capstone theorem, uniting the
entire choice-free `CC` / Stable Marriage / `VCC*` / Roommates / Kidney Exchange phase-transition
atlas with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping
`OpenNL_eq_CC`, `OpenCC_subset_NC`, `OpenCC_eq_P`, and `OpenUniformSPLForMatching` explicitly
open. -/
theorem matching_cc_vcc_grand_barrier_capstone [Entailment.Consistent Peano] :
    -- (A) Choice-free matching & `CC`/`VCC*` phase-transition atlas
    ((∀ {n : Nat} (inst : SMInst n) (m : Fin n) (k : Fin (n + 1)),
        ccvWord (encodeSMGridQuery inst m k) = decide (k.1 ≤ (inst.manRank m (manOptimalMatching inst m)).1)) ∧
     (∀ L, ProvablyDefinesLangCN .vl L → ProvablyDefinesLangVCC L) ∧
     (∀ φ : Formula3SAT, Satisfiable3SAT φ ↔ ∃ μ, IsWeaklyStableSRT (reduce3SATToSRT φ) μ) ∧
     (∀ (L : Nat) (hL : 3 ≤ L) (φ : Formula3SAT),
        Satisfiable3SAT φ ↔ HasFullCycleCover (reduce3DMToKidneyL L hL (reduce3SATTo3DM φ)) L) ∧
     (∀ {n : Nat} (G : KidneyGraph n), (∀ u, G u u = false) →
        (HasFullCycleCover G n ↔ ∃ M : BipPM n, M.inGraph G = true))) ∧
    -- (B) Live `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) :=
  let hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨fun inst m k => encodeSMGridQuery_valid_eval inst m k,
    fun _ h => provablyDefinesLangCN_vl_to_vccStar h,
    reduce3SATToSRT_iff, reduce3SATToKidneyL_iff,
    fun G hirr => kidneyUnbounded_iff_bipartitePM G hirr⟩,
   ⟨hgb.1.1, hgb.2.1.1, hgb.2.2.2.1⟩⟩

end PNP.RoommatesKidneyPhaseTransitionAtlas
