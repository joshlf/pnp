/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import PNP.CH86BooleanHierarchyCore
import PNP.CH86HardwareAndHausdorffCore

/-!
# Cai–Hemachandra (1986) Upward Collapse, Adaptive vs. Parallel Query Equivalence, and Strictness Witnesses

This module proves Flagship Theorems 2 and 3 for the Boolean hierarchy following Jin-yi Cai and
Lane Hemachandra, *"The boolean hierarchy: Hardware over NP"*, *Structure in Complexity Theory*,
LNCS 223, pp. 105–124 (1986), `doi:10.1007/3-540-16486-3_93` (and the expanded treatment by
Cai, Gundermann, Hartmanis, Hemachandra, Sewelson, Wagner, and Wechsung, *SIAM J. Comput.* 1988).

## Main Contents

1. **Exact Upward Collapse (`bh_upward_collapse`, `bh_collapse_four_way_iff`):**
   Proves unconditionally for every closed set ring `IsClosedClass 𝒞` and every `k ≥ 1` that
   if `BH_k(𝒞) = co-BH_k(𝒞)` (equivalently `BH_k(𝒞) = BH_{k+1}(𝒞)`), then
   `BH_m(𝒞) = co-BH_m(𝒞) = BH_k(𝒞)` for ALL `m ≥ k`, collapsing the entire Boolean hierarchy
   and Boolean closure to level `k` (`BH(𝒞) = BC(𝒞) = BH_k(𝒞)`). Instantiates this directly on
   concrete clocked `BinaryMachine` `NP` (`ConcreteNP`).
2. **Binary-Search Adaptive vs. Parallel Query Equivalence (`adaptive_vs_parallel_bh_queries`):**
   Defines concrete executable `r`-round adaptive oracle decision trees `AdaptiveOracleTree α β r`,
   proves exact tree-to-parallel simulation into `2^r - 1` non-adaptive queries (`treeQueries`,
   `treeGate`), constructs the executable Hausdorff-chain binary search tree `binarySearchTree`,
   and proves over concrete `ConcreteNP` and `BinarySATCodecBridge.satWordBin`:
   - `PolyAdaptiveSATZero r = BH_{2^r - 1}(ConcreteNP)` (exact equality),
   - `PolyAdaptiveSAT r = BH_{2^r - 1}(ConcreteNP) ∪ co-BH_{2^r - 1}(ConcreteNP) ⊆ BH_{2^r}(ConcreteNP)`,
   - Every `L ∈ BH_k(ConcreteNP)` is decided by `Nat.clog 2 (k + 1)` (`⌈log₂(k + 1)⌉`) adaptive
     `CorePolyTimeFn` queries to `satWordBin`.
3. **Unconditional Strict Separations & Kernel-Checked Witnesses (`bh_strict_hierarchy_witness`):**
   - Over the concrete finite monotone set ring `Mon(n)` on `{0, 1}^n` (closed under `∪` and `∩`,
     not under `ᶜ`), proves unconditionally via the Markov–Fischer alternating-chain lower bound
     that `BH_k(Mon n) ⊂ BH_{k+1}(Mon n)` for all `k ≤ n`, with exact saturation
     `BH_{n+1}(Mon n) = Set.univ`, and lifts this to an unconditionally infinite strict hierarchy
     `BH_k(MonInf) ⊂ BH_{k+1}(MonInf)` for all `k : ℕ`.
   - Provides kernel-checked `rfl`/`decide` witnesses on `{0, 1}^3` verifying the descending
     symmetric-threshold chain `S₀ ⊇ S₁ ⊇ S₂`, exact equality with 3-input parity, and exact
     2-query adaptive binary-search recovery vs. 3 parallel queries across all 8 inputs.
-/

set_option autoImplicit false

namespace PNP.CH86

open PNP.SATCertificate (Word)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_const)
open PNP.BinarySATCodecBridge (satWordBin)

/-! ## Section 1: Exact Upward Collapse of the Boolean Hierarchy -/

/-- One-step upward collapse: for any closed class `𝒞` and `k ≥ 1`, symmetry `BH_k(𝒞) = co-BH_k(𝒞)`
implies `BH_{k + 1}(𝒞) = BH_k(𝒞)` and `co-BH_{k + 1}(𝒞) = BH_k(𝒞)`. -/
theorem bh_collapse_one_step {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} (hk : 1 ≤ k) (hsym : BHClass 𝒞 k = coBHClass 𝒞 k) :
    BHClass 𝒞 (k + 1) = BHClass 𝒞 k ∧ coBHClass 𝒞 (k + 1) = BHClass 𝒞 k := by
  have hsub : BHClass 𝒞 (k + 1) ⊆ BHClass 𝒞 k := by
    intro L hL
    rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd
    · have hk1_odd : (k + 1) % 2 = 1 := by omega
      rw [mem_bh_succ_odd hk1_odd] at hL
      rcases hL with ⟨A, hA, B, hB, rfl⟩
      have hAc : Aᶜ ∈ BHClass 𝒞 k := by
        rw [hsym] at hA
        exact hA
      have hdiff : Aᶜ \ B ∈ BHClass 𝒞 k := bh_diff_closed_even h𝒞 hk hk_even hAc hB
      have hcompl : (A ∪ B)ᶜ = Aᶜ \ B := by
        ext x
        simp [Set.sdiff_eq]
      have hco : A ∪ B ∈ coBHClass 𝒞 k := by
        rw [mem_coBH_iff, hcompl]
        exact hdiff
      rwa [← hsym] at hco
    · have hk1_even : (k + 1) % 2 = 0 := by omega
      rw [mem_bh_succ_even hk1_even] at hL
      rcases hL with ⟨A, hA, B, hB, rfl⟩
      have hAc : Aᶜ ∈ BHClass 𝒞 k := by
        rw [hsym] at hA
        exact hA
      have hunion : Aᶜ ∪ B ∈ BHClass 𝒞 k := bh_union_closed_odd h𝒞 hk_odd hAc hB
      have hcompl : (A \ B)ᶜ = Aᶜ ∪ B := by
        ext x
        simp [Set.mem_sdiff]
        tauto
      have hco : A \ B ∈ coBHClass 𝒞 k := by
        rw [mem_coBH_iff, hcompl]
        exact hunion
      rwa [← hsym] at hco
  have hbh : BHClass 𝒞 (k + 1) = BHClass 𝒞 k := Set.Subset.antisymm hsub (bh_mono_succ h𝒞 k)
  have hco : coBHClass 𝒞 (k + 1) = BHClass 𝒞 k := by
    rw [← compl_image_bh_eq_coBH, hbh, compl_image_bh_eq_coBH, ← hsym]
  exact ⟨hbh, hco⟩

/-- **Flagship Theorem 2A — Exact Upward Collapse (`bh_upward_collapse`):**
For every closed class `IsClosedClass 𝒞` and every `k ≥ 1`, if `BH_k(𝒞) = co-BH_k(𝒞)`, then:
1. `BH_m(𝒞) = BH_k(𝒞)` and `co-BH_m(𝒞) = BH_k(𝒞)` for ALL `m ≥ k`,
2. `BH(𝒞) = BH_k(𝒞)`, and
3. `BC(𝒞) = BH_k(𝒞)`. -/
theorem bh_upward_collapse {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} (hk : 1 ≤ k) (hsym : BHClass 𝒞 k = coBHClass 𝒞 k) :
    (∀ m : ℕ, k ≤ m → BHClass 𝒞 m = BHClass 𝒞 k ∧ coBHClass 𝒞 m = BHClass 𝒞 k) ∧
    BHUnion 𝒞 = BHClass 𝒞 k ∧
    BooleanClosureSet 𝒞 = BHClass 𝒞 k := by
  have hall : ∀ d : ℕ, BHClass 𝒞 (k + d) = BHClass 𝒞 k ∧ coBHClass 𝒞 (k + d) = BHClass 𝒞 k := by
    intro d
    induction d with
    | zero =>
        exact ⟨rfl, hsym.symm⟩
    | succ d ih =>
        have hstep := bh_collapse_one_step h𝒞 (by omega : 1 ≤ k + d) (ih.1.trans ih.2.symm)
        rw [show k + (d + 1) = (k + d) + 1 by omega]
        exact ⟨hstep.1.trans ih.1, hstep.2.trans ih.1⟩
  have hge : ∀ m : ℕ, k ≤ m → BHClass 𝒞 m = BHClass 𝒞 k ∧ coBHClass 𝒞 m = BHClass 𝒞 k := by
    intro m hm
    have hEq : k + (m - k) = m := Nat.add_sub_of_le hm
    rw [← hEq]
    exact hall (m - k)
  have hunion : BHUnion 𝒞 = BHClass 𝒞 k := by
    ext L
    simp only [BHUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      by_cases hkm : k ≤ m
      · rwa [(hge m hkm).1] at hm
      · exact bh_mono h𝒞 (Nat.le_of_not_ge hkm) hm
    · intro hL
      exact ⟨k, hL⟩
  refine ⟨hge, hunion, ?_⟩
  rw [← bhUnion_eq_booleanClosure h𝒞]
  exact hunion

/-- Four-way equivalence for Boolean hierarchy collapse at any level `k ≥ 1`:
symmetry `BH_k = co-BH_k`, one-step stagnation `BH_k = BH_{k+1}`, upward stabilization
`∀ m ≥ k, BH_m = BH_k`, and full collapse `BH(𝒞) = BH_k(𝒞)` are all equivalent. -/
theorem bh_collapse_four_way_iff {α : Type*} {𝒞 : Set (Set α)} (h𝒞 : IsClosedClass 𝒞)
    {k : ℕ} (hk : 1 ≤ k) :
    (BHClass 𝒞 k = coBHClass 𝒞 k ↔ BHClass 𝒞 k = BHClass 𝒞 (k + 1)) ∧
    (BHClass 𝒞 k = BHClass 𝒞 (k + 1) ↔ ∀ m : ℕ, k ≤ m → BHClass 𝒞 m = BHClass 𝒞 k) ∧
    ((∀ m : ℕ, k ≤ m → BHClass 𝒞 m = BHClass 𝒞 k) ↔ BHUnion 𝒞 = BHClass 𝒞 k) := by
  have h12 : BHClass 𝒞 k = coBHClass 𝒞 k → BHClass 𝒞 k = BHClass 𝒞 (k + 1) :=
    fun h => (bh_collapse_one_step h𝒞 hk h).1.symm
  have h21 : BHClass 𝒞 k = BHClass 𝒞 (k + 1) → BHClass 𝒞 k = coBHClass 𝒞 k := by
    intro hEq
    have hco_sub : coBHClass 𝒞 k ⊆ BHClass 𝒞 k := by
      rw [hEq]
      exact coBH_subset_bh_succ h𝒞 k
    have hbh_sub : BHClass 𝒞 k ⊆ coBHClass 𝒞 k := by
      intro L hL
      rw [mem_coBH_iff]
      exact hco_sub (by simpa [coBHClass] using hL)
    exact Set.Subset.antisymm hbh_sub hco_sub
  have h23 : BHClass 𝒞 k = BHClass 𝒞 (k + 1) → ∀ m : ℕ, k ≤ m → BHClass 𝒞 m = BHClass 𝒞 k :=
    fun h m hm => ((bh_upward_collapse h𝒞 hk (h21 h)).1 m hm).1
  have h32 : (∀ m : ℕ, k ≤ m → BHClass 𝒞 m = BHClass 𝒞 k) → BHClass 𝒞 k = BHClass 𝒞 (k + 1) :=
    fun h => (h (k + 1) (Nat.le_succ k)).symm
  have h34 : (∀ m : ℕ, k ≤ m → BHClass 𝒞 m = BHClass 𝒞 k) → BHUnion 𝒞 = BHClass 𝒞 k :=
    fun h => (bh_upward_collapse h𝒞 hk (h21 (h32 h))).2.1
  have h43 : BHUnion 𝒞 = BHClass 𝒞 k → ∀ m : ℕ, k ≤ m → BHClass 𝒞 m = BHClass 𝒞 k := by
    intro hU m hm
    refine Set.Subset.antisymm ?_ (bh_mono h𝒞 hm)
    intro L hL
    have hmem : L ∈ BHUnion 𝒞 := Set.mem_iUnion.mpr ⟨m, hL⟩
    rwa [hU] at hmem
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩, ⟨h34, h43⟩⟩

/-- Concrete instantiation on clocked `BinaryMachine` `NP` (`ConcreteNP`):
if `BH_k(ConcreteNP) = co-BH_k(ConcreteNP)` for some `k ≥ 1`, then the entire Boolean hierarchy
over `ConcreteNP` collapses to level `k`. -/
theorem bh_concreteNP_upward_collapse {k : ℕ} (hk : 1 ≤ k)
    (hsym : BHClass ConcreteNP k = coBHClass ConcreteNP k) :
    (∀ m : ℕ, k ≤ m →
      BHClass ConcreteNP m = BHClass ConcreteNP k ∧
      coBHClass ConcreteNP m = BHClass ConcreteNP k) ∧
    BHUnion ConcreteNP = BHClass ConcreteNP k := by
  have h := bh_upward_collapse concreteNP_isClosedClass hk hsym
  exact ⟨h.1, h.2.1⟩

/-- Concrete level-1 collapse corollary: `ConcreteNP = co-ConcreteNP` collapses the entire Boolean
hierarchy `BH(ConcreteNP)` to `ConcreteNP`. -/
theorem concreteNP_eq_coNP_implies_bh_collapse
    (hsym : ConcreteNP = coBHClass ConcreteNP 1) :
    BHUnion ConcreteNP = ConcreteNP := by
  have h1 : BHClass ConcreteNP 1 = coBHClass ConcreteNP 1 := by
    rwa [bh_one_eq]
  have h := (bh_concreteNP_upward_collapse (k := 1) le_rfl h1).2
  rwa [bh_one_eq] at h

/-! ## Section 2: Binary-Search Adaptive vs. Parallel Query Equivalence -/

/-- A concrete executable `r`-round adaptive oracle decision tree over input space `α` and query
space `β`: each internal node computes a query `q : α → β` and branches on the Boolean oracle
answer, while leaves return a Boolean verdict. -/
inductive AdaptiveOracleTree (α β : Type*) : ℕ → Type _ where
  -- Zero-query leaf returning a fixed Boolean verdict.
  | leaf : Bool → AdaptiveOracleTree α β 0
  -- Adaptive oracle query node branching on `O (q x)`.
  | query : {r : ℕ} → (α → β) → AdaptiveOracleTree α β r → AdaptiveOracleTree α β r →
      AdaptiveOracleTree α β (r + 1)

/-- Executable evaluator for `AdaptiveOracleTree α β r` against a Boolean oracle `O : β → Bool`. -/
def AdaptiveOracleTree.eval {α β : Type*} (O : β → Bool) :
    {r : ℕ} → AdaptiveOracleTree α β r → α → Bool
  | 0, .leaf b, _ => b
  | _ + 1, .query q yes no, x => if O (q x) then yes.eval O x else no.eval O x

/-- The leaf output along the all-`false` oracle path (every query answered `false`). -/
def AdaptiveOracleTree.allFalseLeaf {α β : Type*} :
    {r : ℕ} → AdaptiveOracleTree α β r → Bool
  | 0, .leaf b => b
  | _ + 1, .query _ _ no => no.allFalseLeaf

/-- Predicate asserting that every query function occurring in the adaptive tree belongs to a
given reduction family `ℱ : Set (α → β)`. -/
def AdaptiveOracleTree.AllQueriesIn {α β : Type*} (ℱ : Set (α → β)) :
    {r : ℕ} → AdaptiveOracleTree α β r → Prop
  | 0, .leaf _ => True
  | _ + 1, .query q yes no => q ∈ ℱ ∧ yes.AllQueriesIn ℱ ∧ no.AllQueriesIn ℱ

/-- Number of internal query nodes in a complete binary decision tree of depth `r`
(structurally recursive form of `2^r - 1`). -/
def treeNodes : ℕ → ℕ
  | 0 => 0
  | r + 1 => (treeNodes r + treeNodes r) + 1

/-- Exact closed form: `treeNodes r = 2 ^ r - 1` for every `r : ℕ`. -/
theorem treeNodes_eq (r : ℕ) : treeNodes r = 2 ^ r - 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [treeNodes, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      omega

/-- Flattens all `treeNodes r = 2^r - 1` internal query functions of an `r`-round adaptive tree
into a single non-adaptive parallel query vector. -/
def AdaptiveOracleTree.treeQueries {α β : Type*} :
    {r : ℕ} → AdaptiveOracleTree α β r → Fin (treeNodes r) → α → β
  | 0, .leaf _ => Fin.elim0
  | _ + 1, .query q yes no =>
      Fin.cons (α := fun _ => α → β) q
        (Fin.addCases (motive := fun _ => α → β) yes.treeQueries no.treeQueries)

/-- Fixed `(2^r - 1)`-input Boolean truth-table gate simulating an `r`-round adaptive tree from
the parallel vector of all `2^r - 1` oracle answers. -/
def AdaptiveOracleTree.treeGate {α β : Type*} :
    {r : ℕ} → AdaptiveOracleTree α β r → (Fin (treeNodes r) → Bool) → Bool
  | 0, .leaf b => fun _ => b
  | r + 1, .query _ yes no => fun v =>
      if v (0 : Fin ((treeNodes r + treeNodes r) + 1)) then
        yes.treeGate fun i => v (Fin.castAdd (treeNodes r) i).succ
      else
        no.treeGate fun j => v (Fin.natAdd (treeNodes r) j).succ

/-- Definitional unfolding of `treeQueries` on a `.query` node. -/
@[simp] theorem AdaptiveOracleTree.treeQueries_query {α β : Type*} {r : ℕ}
    (q : α → β) (yes no : AdaptiveOracleTree α β r) :
    (AdaptiveOracleTree.query q yes no).treeQueries =
      Fin.cons (α := fun _ => α → β) q
        (Fin.addCases (motive := fun _ => α → β) yes.treeQueries no.treeQueries) := rfl

/-- Definitional unfolding of `treeGate` on a `.query` node. -/
@[simp] theorem AdaptiveOracleTree.treeGate_query {α β : Type*} {r : ℕ}
    (q : α → β) (yes no : AdaptiveOracleTree α β r) (v : Fin (treeNodes (r + 1)) → Bool) :
    (AdaptiveOracleTree.query q yes no).treeGate v =
      if v (0 : Fin ((treeNodes r + treeNodes r) + 1)) then
        yes.treeGate fun i => v (Fin.castAdd (treeNodes r) i).succ
      else
        no.treeGate fun j => v (Fin.natAdd (treeNodes r) j).succ := rfl

/-- Exact parallel-simulation theorem: evaluating `T.treeGate` on the `2^r - 1` parallel answers
`O (T.treeQueries i x)` equals `T.eval O x` on every input `x`. -/
theorem AdaptiveOracleTree.treeGate_eval {α β : Type*} (O : β → Bool) :
    ∀ {r : ℕ} (T : AdaptiveOracleTree α β r) (x : α),
      T.treeGate (fun i => O (T.treeQueries i x)) = T.eval O x
  | 0, .leaf _, _ => rfl
  | r + 1, .query q yes no, x => by
      rw [treeGate_query, treeQueries_query]
      simp only [eval, Fin.cons_zero]
      cases hq : O (q x) with
      | true =>
          simp only [↓reduceIte]
          have hsub : (fun i : Fin (treeNodes r) =>
              O (Fin.cons (α := fun _ => α → β) q
                (Fin.addCases (motive := fun _ => α → β) yes.treeQueries no.treeQueries)
                (Fin.castAdd (treeNodes r) i).succ x)) =
              fun i => O (yes.treeQueries i x) := by
            funext i
            simp only [Fin.cons_succ, Fin.addCases_left]
          rw [hsub]
          exact yes.treeGate_eval O x
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hsub : (fun j : Fin (treeNodes r) =>
              O (Fin.cons (α := fun _ => α → β) q
                (Fin.addCases (motive := fun _ => α → β) yes.treeQueries no.treeQueries)
                (Fin.natAdd (treeNodes r) j).succ x)) =
              fun j => O (no.treeQueries j x) := by
            funext j
            simp only [Fin.cons_succ, Fin.addCases_right]
          rw [hsub]
          exact no.treeGate_eval O x

/-- On the all-`false` input vector, `T.treeGate` returns `T.allFalseLeaf`. -/
theorem AdaptiveOracleTree.treeGate_allFalse {α β : Type*} :
    ∀ {r : ℕ} (T : AdaptiveOracleTree α β r), T.treeGate (fun _ => false) = T.allFalseLeaf
  | 0, .leaf _ => rfl
  | _ + 1, .query _ _ no => by
      rw [treeGate_query]
      simpa [allFalseLeaf] using no.treeGate_allFalse

/-- Every flattened query in `T.treeQueries` belongs to `ℱ` whenever `T.AllQueriesIn ℱ`. -/
theorem AdaptiveOracleTree.treeQueries_mem {α β : Type*} {ℱ : Set (α → β)} :
    ∀ {r : ℕ} {T : AdaptiveOracleTree α β r},
      T.AllQueriesIn ℱ → ∀ i : Fin (treeNodes r), T.treeQueries i ∈ ℱ
  | 0, .leaf _, _, i => i.elim0
  | _ + 1, .query q yes no, h, i => by
      rcases h with ⟨hq, hyes, hno⟩
      rw [treeQueries_query]
      cases i using Fin.cases with
      | zero =>
          simpa only [Fin.cons_zero] using hq
      | succ j =>
          simp only [Fin.cons_succ]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · simp only [Fin.addCases_left]
            exact yes.treeQueries_mem hyes a
          · simp only [Fin.addCases_right]
            exact no.treeQueries_mem hno b

/-- Executable binary-search adaptive oracle tree of depth `r` recovering the parity of a
descending chain `q 0, ..., q (k - 1)` whose true prefix length lies in `[lo, lo + 2^r)`. -/
def binarySearchTree {α β : Type*} (k : ℕ) (q : Fin k → α → β) (dummy : β) :
    (lo r : ℕ) → AdaptiveOracleTree α β r
  | lo, 0 => .leaf (lo % 2 == 1)
  | lo, r + 1 =>
      let mid := lo + 2 ^ r - 1
      if h : mid < k then
        .query (q ⟨mid, h⟩)
          (binarySearchTree k q dummy (lo + 2 ^ r) r)
          (binarySearchTree k q dummy lo r)
      else
        .query (fun _ => dummy)
          (binarySearchTree k q dummy lo r)
          (binarySearchTree k q dummy lo r)

/-- Exact correctness of `binarySearchTree`: whenever `c ≤ k`, `lo ≤ c < lo + 2^r`, and the
oracle answers `O (q i x) = true ↔ i.1 < c`, `binarySearchTree` outputs `decide (Odd c)` in
exactly `r` adaptive oracle queries. -/
theorem binarySearchTree_eval {α β : Type*} (k : ℕ) (q : Fin k → α → β) (dummy : β)
    (O : β → Bool) (x : α) (c : ℕ) (hc_le : c ≤ k)
    (hchain : ∀ i : Fin k, O (q i x) = true ↔ i.1 < c) :
    ∀ (r lo : ℕ), lo ≤ c → c < lo + 2 ^ r →
      (binarySearchTree k q dummy lo r).eval O x = decide (Odd c)
  | 0, lo, hlo, hhi => by
      have hEq : c = lo := by omega
      subst hEq
      simp only [binarySearchTree, AdaptiveOracleTree.eval, Nat.odd_iff]
      cases hmod : c % 2 with
      | zero => simp
      | succ m =>
          have h1 : m = 0 := by omega
          subst h1
          simp
  | r + 1, lo, hlo, hhi => by
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
        rw [Nat.pow_succ, Nat.mul_two]
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      dsimp only [binarySearchTree]
      by_cases hmid : lo + 2 ^ r - 1 < k
      · simp only [hmid, ↓reduceDIte, AdaptiveOracleTree.eval]
        cases hq : O (q ⟨lo + 2 ^ r - 1, hmid⟩ x) with
        | true =>
            simp only [↓reduceIte]
            have hlt : lo + 2 ^ r - 1 < c := (hchain ⟨lo + 2 ^ r - 1, hmid⟩).mp hq
            exact binarySearchTree_eval k q dummy O x c hc_le hchain r (lo + 2 ^ r)
              (by omega) (by omega)
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hge : ¬ (lo + 2 ^ r - 1 < c) := by
              intro hlt
              have ht := (hchain ⟨lo + 2 ^ r - 1, hmid⟩).mpr hlt
              rw [hq] at ht
              cases ht
            exact binarySearchTree_eval k q dummy O x c hc_le hchain r lo hlo (by omega)
      · simp only [hmid, ↓reduceDIte, AdaptiveOracleTree.eval]
        have hlt_lo : c < lo + 2 ^ r := by omega
        cases O dummy <;>
          exact binarySearchTree_eval k q dummy O x c hc_le hchain r lo hlo hlt_lo

/-- The all-`false` leaf of `binarySearchTree k q dummy lo r` is `lo % 2 == 1` (in particular
`false` when `lo = 0`). -/
theorem binarySearchTree_allFalseLeaf {α β : Type*} (k : ℕ) (q : Fin k → α → β) (dummy : β) :
    ∀ (r lo : ℕ), (binarySearchTree k q dummy lo r).allFalseLeaf = (lo % 2 == 1)
  | 0, _ => rfl
  | r + 1, lo => by
      dsimp only [binarySearchTree]
      split_ifs <;> simpa [AdaptiveOracleTree.allFalseLeaf] using
        binarySearchTree_allFalseLeaf k q dummy r lo

/-- If every `q i ∈ ℱ` and `(fun _ => dummy) ∈ ℱ`, then every query node in `binarySearchTree`
belongs to `ℱ`. -/
theorem binarySearchTree_allQueriesIn {α β : Type*} {ℱ : Set (α → β)}
    (k : ℕ) (q : Fin k → α → β) (dummy : β)
    (hq : ∀ i, q i ∈ ℱ) (hdummy : (fun _ => dummy) ∈ ℱ) :
    ∀ (r lo : ℕ), (binarySearchTree k q dummy lo r).AllQueriesIn ℱ
  | 0, _ => trivial
  | r + 1, lo => by
      dsimp only [binarySearchTree]
      split_ifs with hmid
      · exact ⟨hq ⟨lo + 2 ^ r - 1, hmid⟩,
          binarySearchTree_allQueriesIn k q dummy hq hdummy r (lo + 2 ^ r),
          binarySearchTree_allQueriesIn k q dummy hq hdummy r lo⟩
      · exact ⟨hdummy,
          binarySearchTree_allQueriesIn k q dummy hq hdummy r lo,
          binarySearchTree_allQueriesIn k q dummy hq hdummy r lo⟩

/-- Languages decided by `r` adaptive polynomial-time (`CorePolyTimeFn`) queries to `CNF-SAT`
(`satWordBin`). -/
def PolyAdaptiveSAT (r : ℕ) : Set (Set Word) :=
  { L | ∃ T : AdaptiveOracleTree Word Word r,
      T.AllQueriesIn CorePolyTimeFn ∧ L = { x | T.eval satWordBin x = true } }

/-- Languages decided by `r` adaptive polynomial-time (`CorePolyTimeFn`) queries to `CNF-SAT`
whose all-`false` leaf outputs `false`. -/
def PolyAdaptiveSATZero (r : ℕ) : Set (Set Word) :=
  { L | ∃ T : AdaptiveOracleTree Word Word r,
      T.AllQueriesIn CorePolyTimeFn ∧ T.allFalseLeaf = false ∧
        L = { x | T.eval satWordBin x = true } }

/-- Every language in `PolyAdaptiveSAT r` belongs to `TTQueryClass (2^r - 1) ConcreteNP`. -/
theorem polyAdaptiveSAT_subset_ttQuery (r : ℕ) :
    PolyAdaptiveSAT r ⊆ TTQueryClass (2 ^ r - 1) ConcreteNP := by
  rintro L ⟨T, hT, rfl⟩
  have hEq : treeNodes r = 2 ^ r - 1 := treeNodes_eq r
  let g : (Fin (2 ^ r - 1) → Bool) → Bool := fun v => T.treeGate fun i => v (Fin.cast hEq i)
  let A : Fin (2 ^ r - 1) → Set Word := fun i =>
    { x | satWordBin (T.treeQueries (Fin.cast hEq.symm i) x) = true }
  have hA : ∀ i, A i ∈ ConcreteNP := fun i =>
    concreteNP_closed_polyManyOneRed
      ⟨T.treeQueries (Fin.cast hEq.symm i), T.treeQueries_mem hT _, fun _ => Iff.rfl⟩
      cnfSatSet_mem_concreteNP
  refine ⟨g, A, hA, ?_⟩
  ext x
  simp only [evalGate, g, Set.mem_ofPred_eq]
  have hvec : (fun i : Fin (treeNodes r) =>
      letI := Classical.dec (x ∈ A (Fin.cast hEq i))
      decide (x ∈ A (Fin.cast hEq i))) =
      fun i : Fin (treeNodes r) => satWordBin (T.treeQueries i x) := by
    funext i
    have hcast : Fin.cast hEq.symm (Fin.cast hEq i) = i := Fin.ext rfl
    simp only [A, Set.mem_ofPred_eq, hcast]
    cases satWordBin (T.treeQueries i x) <;> simp
  rw [hvec, T.treeGate_eval satWordBin x]

/-- Every language in `PolyAdaptiveSATZero r` belongs to `BH_{2^r - 1}(ConcreteNP)`. -/
theorem polyAdaptiveSATZero_subset_bh (r : ℕ) :
    PolyAdaptiveSATZero r ⊆ BHClass ConcreteNP (2 ^ r - 1) := by
  rintro L ⟨T, hT, hfalse, rfl⟩
  have hEq : treeNodes r = 2 ^ r - 1 := treeNodes_eq r
  let g : (Fin (2 ^ r - 1) → Bool) → Bool := fun v => T.treeGate fun i => v (Fin.cast hEq i)
  let A : Fin (2 ^ r - 1) → Set Word := fun i =>
    { x | satWordBin (T.treeQueries (Fin.cast hEq.symm i) x) = true }
  have hA : ∀ i, A i ∈ ConcreteNP := fun i =>
    concreteNP_closed_polyManyOneRed
      ⟨T.treeQueries (Fin.cast hEq.symm i), T.treeQueries_mem hT _, fun _ => Iff.rfl⟩
      cnfSatSet_mem_concreteNP
  have hg0 : g (fun _ => false) = false := by
    simpa [g] using T.treeGate_allFalse.trans hfalse
  have hmem := boolean_eval_mem_bh_of_false_zero concreteNP_isClosedClass g hg0 A hA
  convert hmem using 1
  ext x
  simp only [g, Set.mem_ofPred_eq]
  have hvec : (fun i : Fin (treeNodes r) =>
      letI := Classical.dec (x ∈ A (Fin.cast hEq i))
      decide (x ∈ A (Fin.cast hEq i))) =
      fun i : Fin (treeNodes r) => satWordBin (T.treeQueries i x) := by
    funext i
    have hcast : Fin.cast hEq.symm (Fin.cast hEq i) = i := Fin.ext rfl
    simp only [A, Set.mem_ofPred_eq, hcast]
    cases satWordBin (T.treeQueries i x) <;> simp
  rw [hvec, T.treeGate_eval satWordBin x]

/-- Any `L ∈ BH_k(ConcreteNP)` with `k < 2^r` is decided by `binarySearchTree` in `r` adaptive
`CorePolyTimeFn` queries to `satWordBin` (with all-`false` leaf `false`). -/
theorem bh_subset_polyAdaptiveSATZero {k r : ℕ} (hkr : k < 2 ^ r) :
    BHClass ConcreteNP k ⊆ PolyAdaptiveSATZero r := by
  intro L hL
  rw [bh_iff_hausdorff_chain concreteNP_isClosedClass] at hL
  rcases hL with ⟨A, hA, hdesc, rfl⟩
  have hred : ∀ i : Fin k, ∃ q : Word → Word, CorePolyTimeFn q ∧
      ∀ x : Word, x ∈ A i ↔ satWordBin (q x) = true := fun i =>
    cnfSatSet_concreteNP_complete (hA i)
  choose q hqCore hqCorr using hred
  let T : AdaptiveOracleTree Word Word r := binarySearchTree k q [] 0 r
  have hTall : T.AllQueriesIn CorePolyTimeFn :=
    binarySearchTree_allQueriesIn k q [] hqCore (core_const []) r 0
  have hTfalse : T.allFalseLeaf = false := by
    simpa [T] using binarySearchTree_allFalseLeaf k q [] r 0
  refine ⟨T, hTall, hTfalse, ?_⟩
  ext x
  simp only [HausdorffChain, Set.mem_ofPred_eq]
  have hchain : ∀ i : Fin k, satWordBin (q i x) = true ↔ i.1 < chainCount A x := fun i =>
    (hqCorr i x).symm.trans (mem_descending_iff_lt_chainCount hdesc x i)
  have hev := binarySearchTree_eval k q [] satWordBin x (chainCount A x) (chainCount_le A x)
    hchain r 0 (Nat.zero_le _) (by have := chainCount_le A x; omega)
  simp only [T, hev, decide_eq_true_eq]

/-- Flipping every leaf of an `AdaptiveOracleTree` negates its output without changing queries. -/
def AdaptiveOracleTree.negLeaves {α β : Type*} :
    {r : ℕ} → AdaptiveOracleTree α β r → AdaptiveOracleTree α β r
  | 0, .leaf b => .leaf (!b)
  | _ + 1, .query q yes no => .query q yes.negLeaves no.negLeaves

/-- `T.negLeaves` evaluates to `!T.eval O x`. -/
theorem AdaptiveOracleTree.eval_negLeaves {α β : Type*} (O : β → Bool) :
    ∀ {r : ℕ} (T : AdaptiveOracleTree α β r) (x : α),
      T.negLeaves.eval O x = !T.eval O x
  | 0, .leaf _, _ => rfl
  | _ + 1, .query q yes no, x => by
      simp only [negLeaves, eval]
      cases O (q x)
      · exact no.eval_negLeaves O x
      · exact yes.eval_negLeaves O x

/-- `T.negLeaves` preserves `AllQueriesIn ℱ`. -/
theorem AdaptiveOracleTree.allQueriesIn_negLeaves {α β : Type*} {ℱ : Set (α → β)} :
    ∀ {r : ℕ} {T : AdaptiveOracleTree α β r},
      T.AllQueriesIn ℱ → T.negLeaves.AllQueriesIn ℱ
  | 0, .leaf _, _ => trivial
  | _ + 1, .query _ yes no, h => by
      rcases h with ⟨hq, hyes, hno⟩
      exact ⟨hq, yes.allQueriesIn_negLeaves hyes, no.allQueriesIn_negLeaves hno⟩

/-- **Flagship Theorem 2B — Binary-Search Adaptive vs. Parallel Query Equivalence
(`adaptive_vs_parallel_bh_queries`):**
Over concrete step-bounded `NP` (`ConcreteNP`) with `CNF-SAT` oracle `satWordBin`:
1. Exact zero-preserving characterization: `PolyAdaptiveSATZero r = BH_{2^r - 1}(ConcreteNP)`;
2. Exact unrestricted adaptive characterization:
   `PolyAdaptiveSAT r = TTQueryClass (2^r - 1) ConcreteNP = BH_{2^r - 1}(ConcreteNP) ∪ co-BH_{2^r - 1}(ConcreteNP)`
   and `PolyAdaptiveSAT r ⊆ BH_{2^r}(ConcreteNP)`;
3. Logarithmic adaptive query upper bound: for every `k : ℕ`, every `L ∈ BH_k(ConcreteNP)` is
   decided by `Nat.clog 2 (k + 1)` (`⌈log₂(k + 1)⌉`) adaptive `CorePolyTimeFn` queries to
   `satWordBin` via binary search on the Hausdorff descending chain. -/
theorem adaptive_vs_parallel_bh_queries :
    (∀ r : ℕ, PolyAdaptiveSATZero r = BHClass ConcreteNP (2 ^ r - 1)) ∧
    (∀ r : ℕ, PolyAdaptiveSAT r = TTQueryClass (2 ^ r - 1) ConcreteNP ∧
      PolyAdaptiveSAT r = BHClass ConcreteNP (2 ^ r - 1) ∪ coBHClass ConcreteNP (2 ^ r - 1) ∧
      PolyAdaptiveSAT r ⊆ BHClass ConcreteNP (2 ^ r)) ∧
    (∀ k : ℕ, BHClass ConcreteNP k ⊆ PolyAdaptiveSATZero (Nat.clog 2 (k + 1))) := by
  have h1 : ∀ r : ℕ, PolyAdaptiveSATZero r = BHClass ConcreteNP (2 ^ r - 1) := by
    intro r
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    exact Set.Subset.antisymm (polyAdaptiveSATZero_subset_bh r)
      (bh_subset_polyAdaptiveSATZero (by omega))
  have h2 : ∀ r : ℕ,
      PolyAdaptiveSAT r = TTQueryClass (2 ^ r - 1) ConcreteNP ∧
      PolyAdaptiveSAT r = BHClass ConcreteNP (2 ^ r - 1) ∪ coBHClass ConcreteNP (2 ^ r - 1) ∧
      PolyAdaptiveSAT r ⊆ BHClass ConcreteNP (2 ^ r) := by
    intro r
    have hEqTT : PolyAdaptiveSAT r = TTQueryClass (2 ^ r - 1) ConcreteNP := by
      refine Set.Subset.antisymm (polyAdaptiveSAT_subset_ttQuery r) ?_
      rw [tt_hardware_eq_bh_union_coBH concreteNP_isClosedClass]
      rintro L (hL | hL)
      · rw [← h1 r] at hL
        rcases hL with ⟨T, hT, _, rfl⟩
        exact ⟨T, hT, rfl⟩
      · rw [mem_coBH_iff, ← h1 r] at hL
        rcases hL with ⟨T, hT, _, hEq⟩
        refine ⟨T.negLeaves, T.allQueriesIn_negLeaves hT, ?_⟩
        ext x
        have hx : x ∈ Lᶜ ↔ T.eval satWordBin x = true := by
          rw [hEq]
          rfl
        simp only [Set.mem_compl_iff] at hx
        simp only [Set.mem_ofPred_eq, T.eval_negLeaves satWordBin x, Bool.not_eq_true']
        cases hTval : T.eval satWordBin x <;> simp [hTval] at hx ⊢ <;> exact hx
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hsub : PolyAdaptiveSAT r ⊆ BHClass ConcreteNP (2 ^ r) := by
      rw [hEqTT]
      have hsub1 := tt_hardware_subset_bh_succ concreteNP_isClosedClass (2 ^ r - 1)
      rwa [Nat.sub_add_cancel hpos] at hsub1
    exact ⟨hEqTT, hEqTT.trans (tt_hardware_eq_bh_union_coBH concreteNP_isClosedClass _), hsub⟩
  have h3 : ∀ k : ℕ, BHClass ConcreteNP k ⊆ PolyAdaptiveSATZero (Nat.clog 2 (k + 1)) := by
    intro k
    have hle : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by decide) (k + 1)
    exact bh_subset_polyAdaptiveSATZero (by omega)
  exact ⟨h1, h2, h3⟩

/-! ## Section 3: Unconditional Strict Separations on Concrete Monotone Set Rings -/

/-- The `n`-dimensional Boolean hypercube `{0, 1}^n`. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Pointwise partial order on `Cube n`: `x ≤_c y` iff every `true` coordinate of `x` is also
`true` in `y`. -/
def CubeLe {n : ℕ} (x y : Cube n) : Prop :=
  ∀ i : Fin n, x i = true → y i = true

/-- The concrete set ring `Mon(n)` of monotone Boolean languages on `{0, 1}^n`: closed under `∅`,
`Set.univ`, `∪`, and `∩`, and NOT closed under complement for `n ≥ 1`. -/
def Mon (n : ℕ) : Set (Set (Cube n)) :=
  { S | ∀ ⦃x y : Cube n⦄, CubeLe x y → x ∈ S → y ∈ S }

/-- `Mon(n)` is an `IsClosedClass` (closed under `∅`, `Set.univ`, `∪`, `∩`). -/
theorem mon_isClosedClass (n : ℕ) : IsClosedClass (Mon n) where
  empty_mem := fun _ _ _ hx => hx
  univ_mem := fun _ _ _ _ => Set.mem_univ _
  union_mem := fun _ _ hA hB _ _ hxy hx =>
    hx.elim (fun h => Or.inl (hA hxy h)) (fun h => Or.inr (hB hxy h))
  inter_mem := fun _ _ hA hB _ _ hxy hx => ⟨hA hxy hx.1, hB hxy hx.2⟩

/-- For every `n ≥ 1`, `Mon(n)` is NOT closed under complement (witnessed by the coordinate
dictator `{ x | x 0 = true }`). -/
theorem mon_not_closed_compl {n : ℕ} (hn : 1 ≤ n) :
    ∃ A ∈ Mon n, Aᶜ ∉ Mon n := by
  let A : Set (Cube n) := { x | x ⟨0, hn⟩ = true }
  refine ⟨A, fun _ _ hxy hx => hxy ⟨0, hn⟩ hx, fun hAc => ?_⟩
  have hle : CubeLe (fun _ : Fin n => false) (fun _ : Fin n => true) := fun _ h => by cases h
  have h0 : (fun _ : Fin n => false) ∈ Aᶜ := by simp [A]
  have h1 : (fun _ : Fin n => true) ∈ Aᶜ := hAc hle h0
  simp [A] at h1

/-- Hamming weight of `x : Cube n`: number of `true` coordinates. -/
def hammingWeight {n : ℕ} (x : Cube n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Hamming weight is monotone under `CubeLe`. -/
theorem hammingWeight_mono {n : ℕ} {x y : Cube n} (hxy : CubeLe x y) :
    hammingWeight x ≤ hammingWeight y := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hxy i hi

/-- Hamming weight never exceeds dimension `n`. -/
theorem hammingWeight_le {n : ℕ} (x : Cube n) : hammingWeight x ≤ n := by
  unfold hammingWeight
  calc
    (Finset.univ.filter fun i : Fin n => x i = true).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_le _ _
    _ = n := by simp

/-- The canonical ascending chain `0^n < 10^{n-1} < 110^{n-2} < ... < 1^n` in `{0, 1}^n`. -/
def prefixVec (n m : ℕ) : Cube n :=
  fun i => decide (i.1 < m)

/-- `prefixVec n` is monotone in `m` under `CubeLe`. -/
theorem prefixVec_mono (n : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    CubeLe (prefixVec n m₁) (prefixVec n m₂) := by
  intro i hi
  simp only [prefixVec, decide_eq_true_eq] at hi ⊢
  omega

/-- For `m ≤ n`, `prefixVec n m` has Hamming weight exactly `m`. -/
theorem hammingWeight_prefixVec {n m : ℕ} (hmn : m ≤ n) :
    hammingWeight (prefixVec n m) = m := by
  unfold hammingWeight prefixVec
  have hinj : (Finset.univ.filter fun i : Fin n => decide (i.1 < m) = true).card =
      (Finset.range m).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨⟨r, by omega⟩, ?_, rfl⟩
      simp [hr]
  simpa using hinj

/-- The truncated alternating-weight language on `Cube n`: `x` belongs iff `min (hammingWeight x) m`
is odd. When `m = n`, this is exact `n`-bit parity `{ x | Odd (hammingWeight x) }`. -/
def alternatingWeight (n m : ℕ) : Set (Cube n) :=
  { x | Odd (min (hammingWeight x) m) }

/-- The even-weight (inverted parity) language on `Cube n`: `{ x | Even (hammingWeight x) }`. -/
def evenWeight (n : ℕ) : Set (Cube n) :=
  { x | Even (hammingWeight x) }

/-- Upper bound: for every `m : ℕ`, `alternatingWeight n m ∈ BH_m(Mon n)`. -/
theorem alternatingWeight_mem_bh (n m : ℕ) :
    alternatingWeight n m ∈ BHClass (Mon n) m := by
  rw [bh_iff_hausdorff_chain (mon_isClosedClass n)]
  let A : Fin m → Set (Cube n) := fun j => { x | j.1 + 1 ≤ hammingWeight x }
  refine ⟨A, ?_, ?_, ?_⟩
  · intro j x y hxy hx
    exact hx.trans (hammingWeight_mono hxy)
  · intro i j hij x hx
    simp only [A, Set.mem_ofPred_eq] at hx ⊢
    omega
  · ext x
    simp only [alternatingWeight, HausdorffChain, Set.mem_ofPred_eq]
    have hcnt : chainCount A x = min (hammingWeight x) m := by
      classical
      unfold chainCount
      rw [← Finset.card_range (min (hammingWeight x) m)]
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Set.mem_ofPred_eq] at hj
        simp only [Finset.mem_range]
        omega
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro r hr
        simp only [Finset.mem_range] at hr
        refine ⟨⟨r, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Set.mem_ofPred_eq]
        omega
    rw [hcnt]

/-- **Markov–Fischer Alternating-Chain Lower Bound (`alternatingWeight_not_mem_bh`):**
For every `k < n`, `alternatingWeight n (k + 1) ∉ BH_k(Mon n)`: any monotone Hausdorff chain of
length `k` can change parity at most `k` times along `prefixVec n 0 < ... < prefixVec n (k + 1)`,
whereas `alternatingWeight n (k + 1)` alternates `k + 1` times. -/
theorem alternatingWeight_not_mem_bh {n k : ℕ} (hkn : k < n) :
    alternatingWeight n (k + 1) ∉ BHClass (Mon n) k := by
  intro hmem
  rw [bh_iff_hausdorff_chain (mon_isClosedClass n)] at hmem
  rcases hmem with ⟨A, hA, _, hEq⟩
  let c : ℕ → ℕ := fun m => chainCount A (prefixVec n m)
  have hc_mono : ∀ m : ℕ, c m ≤ c (m + 1) := by
    intro m
    classical
    unfold c chainCount
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hA i (prefixVec_mono n (Nat.le_succ m)) hi
  have hc_odd : ∀ m : ℕ, m ≤ k + 1 → (Odd (c m) ↔ Odd m) := by
    intro m hm
    have hx : prefixVec n m ∈ alternatingWeight n (k + 1) ↔ prefixVec n m ∈ HausdorffChain A := by
      rw [hEq]
    simp only [alternatingWeight, HausdorffChain, Set.mem_ofPred_eq] at hx
    rw [hammingWeight_prefixVec (by omega), Nat.min_eq_left hm] at hx
    exact hx.symm
  have hc_ge : ∀ m : ℕ, m ≤ k + 1 → m ≤ c m := by
    intro m
    induction m with
    | zero =>
        intro _
        exact Nat.zero_le _
    | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hle := hc_mono m
        have hne : c m ≠ c (m + 1) := by
          intro heq
          have h1 := hc_odd m (by omega)
          have h2 := hc_odd (m + 1) hm
          rw [heq] at h1
          have hpar : Odd m ↔ Odd (m + 1) := h1.symm.trans h2
          rw [Nat.odd_add_one] at hpar
          exact iff_not_self hpar
        omega
  have hbad : k + 1 ≤ c (k + 1) := hc_ge (k + 1) le_rfl
  have htop : c (k + 1) ≤ k := chainCount_le A (prefixVec n (k + 1))
  omega

/-- `evenWeight n` belongs to `BH_{n + 1}(Mon n)`. -/
theorem evenWeight_mem_bh_succ (n : ℕ) :
    evenWeight n ∈ BHClass (Mon n) (n + 1) := by
  apply coBH_subset_bh_succ (mon_isClosedClass n) n
  rw [mem_coBH_iff]
  have hcompl : (evenWeight n)ᶜ = alternatingWeight n n := by
    ext x
    simp only [Set.mem_compl_iff, evenWeight, alternatingWeight, Set.mem_ofPred_eq,
      Nat.min_eq_left (hammingWeight_le x), Nat.not_even_iff_odd]
  rw [hcompl]
  exact alternatingWeight_mem_bh n n

/-- `evenWeight n ∉ BH_n(Mon n)`: starting from `Even 0` at `0^n` forces `1 ≤ c 0` and strict
growth along `prefixVec n 0 < ... < prefixVec n n`, requiring `n + 1 ≤ c n ≤ n`. -/
theorem evenWeight_not_mem_bh (n : ℕ) :
    evenWeight n ∉ BHClass (Mon n) n := by
  intro hmem
  rw [bh_iff_hausdorff_chain (mon_isClosedClass n)] at hmem
  rcases hmem with ⟨A, hA, _, hEq⟩
  let c : ℕ → ℕ := fun m => chainCount A (prefixVec n m)
  have hc_mono : ∀ m : ℕ, c m ≤ c (m + 1) := by
    intro m
    classical
    unfold c chainCount
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hA i (prefixVec_mono n (Nat.le_succ m)) hi
  have hc_odd : ∀ m : ℕ, m ≤ n → (Odd (c m) ↔ Even m) := by
    intro m hm
    have hx : prefixVec n m ∈ evenWeight n ↔ prefixVec n m ∈ HausdorffChain A := by
      rw [hEq]
    simp only [evenWeight, HausdorffChain, Set.mem_ofPred_eq] at hx
    rw [hammingWeight_prefixVec hm] at hx
    exact hx.symm
  have hc_ge : ∀ m : ℕ, m ≤ n → m + 1 ≤ c m := by
    intro m
    induction m with
    | zero =>
        intro _
        have hodd0 : Odd (c 0) := (hc_odd 0 (Nat.zero_le n)).mpr ⟨0, rfl⟩
        rcases hodd0 with ⟨r, hr⟩
        omega
    | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hle := hc_mono m
        have hne : c m ≠ c (m + 1) := by
          intro heq
          have h1 := hc_odd m (by omega)
          have h2 := hc_odd (m + 1) hm
          rw [heq] at h1
          have hpar : Even m ↔ Even (m + 1) := h1.symm.trans h2
          rw [Nat.even_add_one] at hpar
          exact iff_not_self hpar
        omega
  have hbad : n + 1 ≤ c n := hc_ge n le_rfl
  have htop : c n ≤ n := chainCount_le A (prefixVec n n)
  omega

/-- Exact saturation on `{0, 1}^n`: `BH_{n + 1}(Mon n)` contains every subset of `Cube n`. -/
theorem bh_mon_saturates (n : ℕ) : BHClass (Mon n) (n + 1) = Set.univ := by
  ext L
  simp only [Set.mem_univ, iff_true]
  classical
  let g : (Fin n → Bool) → Bool := fun v => decide (v ∈ L)
  let coord : Fin n → Set (Cube n) := fun i => { x | x i = true }
  have hcoord : ∀ i, coord i ∈ Mon n := fun i _ _ hxy hx => hxy i hx
  have hmem := boolean_eval_mem_bh_succ (mon_isClosedClass n) g coord hcoord
  convert hmem using 1
  ext x
  simp only [g, coord, Set.mem_ofPred_eq, decide_eq_true_eq]
  have hfun : (fun i : Fin n =>
      letI := Classical.dec (x i = true)
      decide (x i = true)) = x := by
    funext i
    cases x i <;> simp
  rw [hfun]

/-- **Flagship Theorem 3A — Strict Boolean Hierarchy Separation on `Mon(n)`
(`bh_strict_hierarchy_witness`):**
Unconditionally over the concrete finite monotone set ring `Mon(n)`:
1. For every `k < n`, `BH_k(Mon n) ⊂ BH_{k + 1}(Mon n)` (witnessed by `alternatingWeight n (k + 1)`);
2. `BH_n(Mon n) ⊂ BH_{n + 1}(Mon n)` (witnessed by `evenWeight n`);
3. `BH_{n + 1}(Mon n) = Set.univ` (exact height `n + 1`). -/
theorem bh_strict_hierarchy_witness (n : ℕ) :
    (∀ k : ℕ, k < n → BHClass (Mon n) k ⊂ BHClass (Mon n) (k + 1)) ∧
    BHClass (Mon n) n ⊂ BHClass (Mon n) (n + 1) ∧
    BHClass (Mon n) (n + 1) = Set.univ := by
  refine ⟨fun k hkn => ?_, ?_, bh_mon_saturates n⟩
  · refine Set.ssubset_iff_subset_ne.mpr ⟨bh_mono_succ (mon_isClosedClass n) k, fun hEq => ?_⟩
    have hmem : alternatingWeight n (k + 1) ∈ BHClass (Mon n) k := by
      rw [hEq]
      exact alternatingWeight_mem_bh n (k + 1)
    exact alternatingWeight_not_mem_bh hkn hmem
  · refine Set.ssubset_iff_subset_ne.mpr ⟨bh_mono_succ (mon_isClosedClass n) n, fun hEq => ?_⟩
    have hmem : evenWeight n ∈ BHClass (Mon n) n := by
      rw [hEq]
      exact evenWeight_mem_bh_succ n
    exact evenWeight_not_mem_bh n hmem

/-- Slicewise monotone languages over the graded union `Σ n : ℕ, Cube n` of all finite Boolean
hypercubes. -/
def MonInf : Set (Set (Σ n : ℕ, Cube n)) :=
  { S | ∀ n : ℕ, { x : Cube n | ⟨n, x⟩ ∈ S } ∈ Mon n }

/-- `MonInf` is a closed set ring (`IsClosedClass MonInf`). -/
theorem monInf_isClosedClass : IsClosedClass MonInf where
  empty_mem := fun n => (mon_isClosedClass n).empty_mem
  univ_mem := fun n => (mon_isClosedClass n).univ_mem
  union_mem := fun _ _ hA hB n => (mon_isClosedClass n).union_mem (hA n) (hB n)
  inter_mem := fun _ _ hA hB n => (mon_isClosedClass n).inter_mem (hA n) (hB n)

/-- **Unconditional Infinite Strict Boolean Hierarchy (`bh_monInf_strict_infinite`):**
Over `MonInf`, every level separates strictly: `BH_k(MonInf) ⊂ BH_{k + 1}(MonInf)` for ALL
`k : ℕ`. -/
theorem bh_monInf_strict_infinite (k : ℕ) :
    BHClass MonInf k ⊂ BHClass MonInf (k + 1) := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨bh_mono_succ monInf_isClosedClass k, fun hEq => ?_⟩
  let W : Set (Σ n : ℕ, Cube n) := { p | p.1 = k + 1 ∧ Odd (hammingWeight p.2) }
  have hW_in : W ∈ BHClass MonInf (k + 1) := by
    rw [bh_iff_hausdorff_chain monInf_isClosedClass]
    let A : Fin (k + 1) → Set (Σ n : ℕ, Cube n) := fun j =>
      { p | p.1 = k + 1 ∧ j.1 + 1 ≤ hammingWeight p.2 }
    refine ⟨A, ?_, ?_, ?_⟩
    · intro j n x y hxy hx
      exact ⟨hx.1, hx.2.trans (hammingWeight_mono hxy)⟩
    · intro i j hij p hp
      have hp2 : j.1 + 1 ≤ hammingWeight p.2 := hp.2
      exact ⟨hp.1, by omega⟩
    · ext ⟨n, x⟩
      simp only [W, HausdorffChain, Set.mem_ofPred_eq]
      by_cases hn : n = k + 1
      · subst hn
        have hcnt : chainCount A ⟨k + 1, x⟩ = hammingWeight x := by
          classical
          unfold chainCount
          have hle : hammingWeight x ≤ k + 1 := hammingWeight_le x
          rw [← Finset.card_range (hammingWeight x)]
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Set.mem_ofPred_eq] at hj
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ _ j₂ _ h
            exact Fin.ext h
          · intro r hr
            simp only [Finset.mem_range] at hr
            refine ⟨⟨r, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Set.mem_ofPred_eq]
            omega
        simp [hcnt]
      · have h0 : chainCount A ⟨n, x⟩ = 0 := by
          classical
          unfold chainCount
          apply Finset.card_eq_zero.mpr
          ext j
          simp [A, hn]
        simp [hn, h0]
  have hW_k : W ∈ BHClass MonInf k := by rwa [hEq]
  rw [bh_iff_hausdorff_chain monInf_isClosedClass] at hW_k
  rcases hW_k with ⟨B, hB, hdesc, hWB⟩
  have hslice : alternatingWeight (k + 1) (k + 1) ∈ BHClass (Mon (k + 1)) k := by
    rw [bh_iff_hausdorff_chain (mon_isClosedClass (k + 1))]
    refine ⟨fun i => { x : Cube (k + 1) | ⟨k + 1, x⟩ ∈ B i }, fun i => hB i (k + 1),
      fun i j hij x hx => hdesc i j hij hx, ?_⟩
    ext x
    have hx : (⟨k + 1, x⟩ : Σ n, Cube n) ∈ W ↔ (⟨k + 1, x⟩ : Σ n, Cube n) ∈ HausdorffChain B := by
      rw [hWB]
    simp only [W, alternatingWeight, HausdorffChain, Set.mem_ofPred_eq, true_and,
      Nat.min_eq_left (hammingWeight_le x)] at hx ⊢
    exact hx
  exact alternatingWeight_not_mem_bh (Nat.lt_succ_self k) hslice

/-! ## Section 4: Kernel-Checked `rfl` / `decide` Concrete Witnesses -/

/-- Executable elementary symmetric threshold chain `S₀ ⊇ S₁ ⊇ S₂` on 3 Boolean predicates
(`k = 3`). -/
def symThreshold3 (b : Fin 3 → Bool) : Fin 3 → Bool
  | ⟨0, _⟩ => b 0 || b 1 || b 2
  | ⟨1, _⟩ => (b 0 && b 1) || (b 0 && b 2) || (b 1 && b 2)
  | ⟨2, _⟩ => b 0 && b 1 && b 2

/-- Kernel-checked witness: `symThreshold3` forms a descending chain `S₀ ⊇ S₁ ⊇ S₂` on all 8
inputs in `{0, 1}^3`. -/
theorem witness_symThreshold3_descending :
    ∀ b : Fin 3 → Bool,
      (symThreshold3 b 2 = true → symThreshold3 b 1 = true) ∧
      (symThreshold3 b 1 = true → symThreshold3 b 0 = true) := by
  decide

/-- Kernel-checked witness: the Hausdorff alternating difference `(S₀ ∧ ¬S₁) ∨ S₂` of the
symmetric-threshold chain equals 3-input odd parity on all 8 inputs in `{0, 1}^3`
(`ParityQuery 3 = BH_3`). -/
theorem witness_symThreshold3_eq_parity :
    ∀ b : Fin 3 → Bool,
      ((symThreshold3 b 0 && !symThreshold3 b 1) || symThreshold3 b 2) =
        xor (xor (b 0) (b 1)) (b 2) := by
  decide

/-- Kernel-checked witness: `binarySearchTree` recovers `BH_3` (`(S₀ ∧ ¬S₁) ∨ S₂`) in exactly 2
adaptive queries across all 8 inputs in `{0, 1}^3` (compared with 3 parallel queries). -/
theorem witness_binarySearch3_exact :
    ∀ b : Fin 3 → Bool,
      (binarySearchTree 3 (fun i x => symThreshold3 x i) false 0 2).eval id b =
        ((symThreshold3 b 0 && !symThreshold3 b 1) || symThreshold3 b 2) := by
  decide

/-- Kernel-checked witness: the 2-query adaptive binary search tree over `symThreshold3` computes
exact 3-input parity across all 8 inputs in `{0, 1}^3`. -/
theorem witness_binarySearch3_eq_parity :
    ∀ b : Fin 3 → Bool,
      (binarySearchTree 3 (fun i x => symThreshold3 x i) false 0 2).eval id b =
        xor (xor (b 0) (b 1)) (b 2) := by
  decide

/-- Kernel-checked witness: `⌈log₂(3 + 1)⌉ = 2` adaptive queries suffice for `BH_3`, and a depth-2
decision tree spans `treeNodes 2 = 2^2 - 1 = 3` parallel queries. -/
theorem witness_query_counts_bh3 :
    Nat.clog 2 (3 + 1) = 2 ∧ treeNodes 2 = 3 :=
  ⟨by decide, rfl⟩

end PNP.CH86
