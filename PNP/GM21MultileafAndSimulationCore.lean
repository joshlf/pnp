/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.GM21HardSideAndLeafLemmaCore
import PNP.BGKW20WAPPOrGapOrSep

/-!
# Multileaf Lemma, `GapOr` Conical-Junta Simulation, `WAPP` Hookup, & Theorem 3 (`GM21` §3, §5)

This module formalizes Section 3.2 and Section 5 of Mika Göös and Gilbert Maystre, *A Majority
Lemma for Randomised Query Complexity* (*36th CCC*, LIPIcs Vol. 200, pp. 18:1–18:15, 2021,
`https://doi.org/10.4230/LIPIcs.CCC.2021.18`):

1. **Product Distributions, Block-Projected Cubes, & Coordinate-Restricted Subtrees (`Section 1`):**
   - Defines product distributions `prodBalancedDist hm μ y` (`μ^y = μ^{y_1} × ··· × μ^{y_n}`),
     block-projected cubes `cubeBlock hm c i`, coordinate query counts `blockQueries`, and
     coordinate-restricted subtrees `restrictToBlock hm t x i` (`t_{x, i}`).
   - Proves exact product factorization `cubeMass c μ^y = ∏_i cubeMass c_i μ^{y_i}`, single-block
     resampling invariance, and exact leaf-block agreement between `reachedLeaf t x` and
     `reachedLeaf (restrictToBlock hm t x i) (blockSlice x i)`.
2. **Claim 13, Multileaf Lemma (`c_ML = 42`), & Negation Symmetry (`Section 2`):**
   - Proves **Claim 13** (`E_x[S] ≥ 1 - δ̇`) and the **Multileaf Lemma** (`c_ML = 42`, `δ̇ = δ^3`,
     `0 < δ ≤ 1/2`, `0 < ε ≤ δ^{288}`): any tree of depth `≤ δ^{42} · n · R̄_ε(g)` reaches a
     `(δ, ε, μ, b)`-noisy leaf with probability at least `1 - δ` under every `μ^y`.
   - Proves `negBalancedDist` symmetry flipping `(g, b)` to `(negPromise g, !b)` while preserving
     `R̄_ε(g)` and `(δ, ε, μ, b)`-noisiness identically.
3. **Conical-Junta Algebra, `q₁, q₂, q₃`, & Simulation Lemma (`Section 3`, `[GM21-E5]`):**
   - Constructs conical junta scaling, addition, multiplication (`conicalMul`), and block product
     (`conicalBlockProd`) combinators, together with the three `GapOr_{m_gap}` conical juntas
     `gapOrQ1` (degree `1`), `gapOrQ2` (degree `m_gap`), and `gapOrQ3` (degree `k`, evaluating to
     `2^{-k}` on `1`-inputs via `k`-fold product of `(1/m_gap) ∑ x̄_j`).
   - Proves the **Simulation Lemma** for **both** hard sides `b = false` (`gapOr m_gap`) and
     `b = true` (`negPromise (gapOr m_gap)`), for any even `m_gap > 0` and `1 ≤ k` with `2^{-k} ≤ ε`.
4. **`WAPP` Renormalization Bridge & Theorem 3 (`Section 4`, `[GM21-E1]`):**
   - Proves `conicalJunta_to_hasWAPPDepth`: any nonnegative conical junta bounded in `[1 - η, 1]` on
     `1`-inputs and `[0, η]` on `0`-inputs compiles verbatim into `BGKW20NoisyQueryCore.HasWAPPDepth`
     via total-weight renormalization `t = 1 / W`.
   - Proves `randDT_simulate_to_hasWAPPDepth` and **Theorem 3** in **both** the repaired asymptotic
     `γ^{-1/4}` form (together with the exact algebraic contrast `gm21_e1_exponent_repair`) and the
     explicit non-asymptotic form (`δ = 1/72`, exact `r = 41`, `k_0 = ⌊(log₂ n)/32⌋`, `k' = 64`,
     `N_0 = 2^{65000}`).

## References

- Mika Göös and Gilbert Maystre (2021), *A Majority Lemma for Randomised Query Complexity*,
  *36th Computational Complexity Conference (CCC 2021)*, LIPIcs Vol. 200, pp. 18:1–18:15,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.18`.
- Shalev Ben-David, Mika Göös, Robin Kothari, and Thomas Watson (2020), *When Is Amplification
  Necessary for Composition in Randomized Query Complexity?*, *APPROX/RANDOM 2020*, LIPIcs Vol.
  176, pp. 28:1–28:16, `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.28`.
-/

set_option autoImplicit false

namespace PNP.GM21MultileafAndSimulationCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.DeterministicQueryLiftingCore (dtDepth Subcube)
open PNP.RandomizedQueryAndCommCore (FinDist InputDist RandDT majorityDT majorityDT_depth_le)
open PNP.BB19ResilientPtrSeparationCore (genQueries dtQueries dtQueries_le_dtDepth
  finDist_expect_add iidList_entry_length iidList_entry_mem)
open PNP.BGKW20NoisyQueryCore (PromiseBool hammingWt blockIdx unblockFst unblockSnd
  unblockFst_blockIdx unblockSnd_blockIdx blockIdx_unblock blockSlice joinBlocks
  blockSlice_joinBlocks joinBlocks_blockSlice gapOr gapOr_val_iff HasPromiseRandDTDepth
  hasPromiseRandDTDepth_iff HasPromiseExpRandDT HasWAPPDepth randExpCost)
open PNP.BGKW20WAPPOrGapOrSep (negPromise)
open PNP.ConicalJuntaAndNonnegRankCore (Cube ConicalTerm ConicalJunta listSum listSum_nil
  listSum_cons listSum_append listSum_map listSum_congr listSum_add listSum_mul_left
  listSum_mul_right listSum_nonneg)
open PNP.GM21PromiseAbortMinimaxCore (NonConstant promiseExpQueryCost promiseExpQueryCost_nonneg
  promiseExpQueryCost_antitone promiseExpQueryCost_ge_of_nonConstant
  promiseExpQueryCost_eq_zero_of_not_nonConstant claim7_promiseExpQueryCost
  iidList_fail_tail_bound_sharp promise_majority_amplify_41_seventy_second
  dtPathCost_eq_dtQueries randExpCost_eq_avgQueries)
open PNP.GM21HardSideAndLeafLemmaCore (BalancedDist cubeMass subcubeMass cubeMass_bounds
  cubeMass_congr IsNoisyCube noisyInd isNoisyCube_congr noisyInd_congr reachedLeafAux reachedLeaf
  reachedLeaf_val leafList leafList_sum_fun leafList_width_le leafList_expect_eq leaf_lemma)

/-! ## Section 1: Product Distributions, Block-Projected Cubes, & Restricted Subtrees -/

/-- Canonical equivalence between flattened `Assignment (n * m)` and block tuple
`Fin n → Assignment m` for `0 < m`. -/
def blockEquiv {n m : Nat} (hm : 0 < m) : Assignment (n * m) ≃ (Fin n → Assignment m) where
  toFun := blockSlice
  invFun := joinBlocks hm
  left_inv := joinBlocks_blockSlice hm
  right_inv xs := funext fun i => blockSlice_joinBlocks hm xs i

/-- Product balanced input distribution `μ^y = μ^{y_0} × ··· × μ^{y_{n-1}}` on `Assignment (n * m)`. -/
noncomputable def prodBalancedDist {n m : Nat} (hm : 0 < m) {g : PromiseBool m}
    (μ : BalancedDist g) (y : Assignment n) : InputDist (Assignment (n * m)) where
  prob x := ∏ i : Fin n, (μ.side (y i)).prob (blockSlice x i)
  nonneg x := Finset.prod_nonneg fun i _ => (μ.side (y i)).nonneg _
  sum_one := by
    have heq : ∑ x : Assignment (n * m), ∏ i : Fin n, (μ.side (y i)).prob (blockSlice x i) =
        ∑ xs : Fin n → Assignment m, ∏ i : Fin n, (μ.side (y i)).prob (xs i) :=
      Fintype.sum_equiv (blockEquiv hm) _ _ fun _ => rfl
    rw [heq, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (μ.side (y i)).sum_one

/-- Every assignment in the support of `prodBalancedDist hm μ y` satisfies `g.dom` and `g.val = y i`
on every block `i : Fin n`. -/
theorem prodBalancedDist_mem_dom {n m : Nat} (hm : 0 < m) {g : PromiseBool m}
    (μ : BalancedDist g) (y : Assignment n) {x : Assignment (n * m)}
    (hpos : 0 < (prodBalancedDist hm μ y).prob x) (i : Fin n) :
    g.dom (blockSlice x i) ∧ g.val (blockSlice x i) = y i := by
  have hpi : 0 < (μ.side (y i)).prob (blockSlice x i) := by
    by_contra hle
    have h0 : (μ.side (y i)).prob (blockSlice x i) = 0 :=
      le_antisymm (le_of_not_gt hle) ((μ.side (y i)).nonneg _)
    have hprod0 : (prodBalancedDist hm μ y).prob x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith
  exact μ.side_mem_of_pos (y i) hpi

/-- Replace block `i` of `x : Assignment (n * m)` with `z : Assignment m`. -/
def updateBlock {n m : Nat} (hm : 0 < m) (x : Assignment (n * m)) (i : Fin n)
    (z : Assignment m) : Assignment (n * m) :=
  joinBlocks hm (Function.update (blockSlice x) i z)

/-- Slicing `updateBlock hm x i z` at block `j` returns `z` if `j = i` and `blockSlice x j`
otherwise. -/
@[simp] theorem blockSlice_updateBlock {n m : Nat} (hm : 0 < m) (x : Assignment (n * m))
    (i j : Fin n) (z : Assignment m) :
    blockSlice (updateBlock hm x i z) j = if j = i then z else blockSlice x j := by
  dsimp only [updateBlock]
  rw [blockSlice_joinBlocks hm]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- `updateBlock hm x i z` agrees with `x` on every coordinate outside block `i`. -/
theorem updateBlock_eq_of_unblockFst_ne {n m : Nat} (hm : 0 < m) (x : Assignment (n * m))
    (i : Fin n) (z : Assignment m) {k : Fin (n * m)} (hne : unblockFst hm k ≠ i) :
    updateBlock hm x i z k = x k := by
  dsimp only [updateBlock, joinBlocks]
  rw [Function.update_of_ne hne]
  dsimp only [blockSlice]
  rw [blockIdx_unblock hm k]

/-- `updateBlock hm x i z` returns `z (unblockSnd hm k)` on every coordinate in block `i`. -/
theorem updateBlock_eq_of_unblockFst_eq {n m : Nat} (hm : 0 < m) (x : Assignment (n * m))
    (i : Fin n) (z : Assignment m) {k : Fin (n * m)} (heq : unblockFst hm k = i) :
    updateBlock hm x i z k = z (unblockSnd hm k) := by
  dsimp only [updateBlock, joinBlocks]
  rw [heq, Function.update_self]

private def splitCoordEquiv {n m : Nat} (i : Fin n) :
    (Fin n → Assignment m) ≃ Assignment m × ({ j : Fin n // j ≠ i } → Assignment m) where
  toFun xs := (xs i, fun j => xs j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv xs := by funext j; by_cases h : j = i <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun j => by simp [j.2])

private theorem prod_split_coord {n m : Nat} (i : Fin n) (P : Fin n → Assignment m → ℝ)
    (xs : Fin n → Assignment m) :
    (∏ j : Fin n, P j (xs j)) =
      P i (xs i) * ∏ j : { j : Fin n // j ≠ i }, P j.1 (xs j.1) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => P j (xs j)) (Finset.mem_univ i)]
  congr 1
  refine Finset.prod_bij (fun j _ => j.1) (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ h => Subtype.ext h)
    (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl) |>.symm

/-- **Single-Block Resampling Invariance (`GM21` §5):**
Sampling `x ∼ μ^y` and independently resampling block `i` from `z ∼ μ^{y_i}` has the exact same
distribution as `x ∼ μ^y`. -/
theorem prodBalancedDist_resample_expect {n m : Nat} (hm : 0 < m) {g : PromiseBool m}
    (μ : BalancedDist g) (y : Assignment n) (i : Fin n) (F : Assignment (n * m) → ℝ) :
    (prodBalancedDist hm μ y).expect (fun x =>
      (μ.side (y i)).expect fun z => F (updateBlock hm x i z)) =
    (prodBalancedDist hm μ y).expect F := by
  let P : Fin n → Assignment m → ℝ := fun j w => (μ.side (y j)).prob w
  let G : (Fin n → Assignment m) → ℝ := fun xs => F (joinBlocks hm xs)
  have hL : (prodBalancedDist hm μ y).expect (fun x =>
        (μ.side (y i)).expect fun z => F (updateBlock hm x i z)) =
      ∑ xs : Fin n → Assignment m, (∏ j : Fin n, P j (xs j)) *
        ∑ z : Assignment m, P i z * G (Function.update xs i z) :=
    Fintype.sum_equiv (blockEquiv hm) _ _ fun x => rfl
  have hR : (prodBalancedDist hm μ y).expect F =
      ∑ xs : Fin n → Assignment m, (∏ j : Fin n, P j (xs j)) * G xs :=
    Fintype.sum_equiv (blockEquiv hm) _ _ fun x => by
      dsimp only [blockEquiv, Equiv.coe_fn_mk, G]; rw [joinBlocks_blockSlice hm]; rfl
  rw [hL, hR]
  let e := splitCoordEquiv (m := m) i
  have hsplitL : ∑ xs : Fin n → Assignment m, (∏ j : Fin n, P j (xs j)) *
        ∑ z : Assignment m, P i z * G (Function.update xs i z) =
      ∑ p : Assignment m × ({ j : Fin n // j ≠ i } → Assignment m),
        (P i p.1 * ∏ j : { j : Fin n // j ≠ i }, P j.1 (p.2 j)) *
          ∑ z : Assignment m, P i z * G (e.symm (z, p.2)) :=
    Fintype.sum_equiv e _ _ fun xs => by
      rw [prod_split_coord i P xs]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 2
      funext j
      dsimp only [e, splitCoordEquiv]
      by_cases hj : j = i <;> simp [hj]
  have hsplitR : ∑ xs : Fin n → Assignment m, (∏ j : Fin n, P j (xs j)) * G xs =
      ∑ p : Assignment m × ({ j : Fin n // j ≠ i } → Assignment m),
        (P i p.1 * ∏ j : { j : Fin n // j ≠ i }, P j.1 (p.2 j)) * G (e.symm p) :=
    Fintype.sum_equiv e _ _ fun xs => by
      rw [prod_split_coord i P xs, e.symm_apply_apply]; rfl
  rw [hsplitL, hsplitR, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hfact : ∑ a : Assignment m, ∑ rest : { j : Fin n // j ≠ i } → Assignment m,
        (P i a * ∏ j : { j : Fin n // j ≠ i }, P j.1 (rest j)) *
          ∑ z : Assignment m, P i z * G (e.symm (z, rest)) =
      (∑ a : Assignment m, P i a) *
        ∑ rest : { j : Fin n // j ≠ i } → Assignment m,
          (∏ j : { j : Fin n // j ≠ i }, P j.1 (rest j)) *
            ∑ z : Assignment m, P i z * G (e.symm (z, rest)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun rest _ => by ring
  rw [hfact, (μ.side (y i)).sum_one, one_mul]
  calc ∑ rest : { j : Fin n // j ≠ i } → Assignment m,
          (∏ j : { j : Fin n // j ≠ i }, P j.1 (rest j)) *
            ∑ z : Assignment m, P i z * G (e.symm (z, rest))
      = ∑ rest : { j : Fin n // j ≠ i } → Assignment m, ∑ z : Assignment m,
          (P i z * ∏ j : { j : Fin n // j ≠ i }, P j.1 (rest j)) * G (e.symm (z, rest)) :=
        Finset.sum_congr rfl fun rest _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ z : Assignment m, ∑ rest : { j : Fin n // j ≠ i } → Assignment m,
          (P i z * ∏ j : { j : Fin n // j ≠ i }, P j.1 (rest j)) * G (e.symm (z, rest)) :=
        Finset.sum_comm

private theorem block_filter_map_nodup {n m : Nat} (hm : 0 < m) (i : Fin n)
    {l : List (Fin (n * m))} (hnd : l.Nodup) :
    ((l.filter fun k => unblockFst hm k == i).map (unblockSnd hm)).Nodup := by
  induction l with
  | nil => simp
  | cons k ks ih =>
      obtain ⟨hk_not, hks_nd⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons]
      by_cases hki : (unblockFst hm k == i) = true
      · simp only [hki, ↓reduceIte, List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, ih hks_nd⟩
        intro hmem
        obtain ⟨k', hk'f, hk'eq⟩ := List.mem_map.mp hmem
        obtain ⟨hk'ks, hk'i⟩ := List.mem_filter.mp hk'f
        have h1 : unblockFst hm k = i := eq_of_beq hki
        have h2 : unblockFst hm k' = i := eq_of_beq hk'i
        have hkk' : k = k' := by
          rw [← blockIdx_unblock hm k, ← blockIdx_unblock hm k', h1, h2, hk'eq]
        exact hk_not (hkk' ▸ hk'ks)
      · simp only [hki, Bool.false_eq_true, ↓reduceIte]
        exact ih hks_nd

/-- Project a product conjunction `c : Cube (n * m)` onto its `i`-th `m`-bit block. -/
def cubeBlock {n m : Nat} (hm : 0 < m) (c : Cube (n * m)) (i : Fin n) : Cube m where
  fixed := (c.fixed.filter fun k => unblockFst hm k == i).map (unblockSnd hm)
  fixed_nodup := block_filter_map_nodup hm i c.fixed_nodup
  assign j := c.assign (blockIdx i j)

/-- A product assignment `x` satisfies `c` if and only if every block `blockSlice x i` satisfies
`cubeBlock hm c i`. -/
theorem cubeBlock_mem_iff {n m : Nat} (hm : 0 < m) (c : Cube (n * m)) (x : Assignment (n * m)) :
    c.mem x = true ↔ ∀ i : Fin n, (cubeBlock hm c i).mem (blockSlice x i) = true := by
  dsimp only [Cube.mem, cubeBlock]
  simp only [List.all_eq_true, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · intro hc i j ⟨k, ⟨hk, hki⟩, hkj⟩
    have hblk : blockIdx i j = k := by rw [← hki, ← hkj, blockIdx_unblock hm k]
    dsimp only [blockSlice]
    rw [hblk]
    exact hc k hk
  · intro hall k hk
    have hspec := hall (unblockFst hm k) (unblockSnd hm k) ⟨k, ⟨hk, rfl⟩, rfl⟩
    dsimp only [blockSlice] at hspec
    rwa [blockIdx_unblock hm k] at hspec

/-- Exact product factorization of cube mass under `prodBalancedDist hm μ y`:
`c(μ^y) = ∏_i (cubeBlock hm c i)(μ^{y_i})`. -/
theorem cubeMass_prodBalancedDist {n m : Nat} (hm : 0 < m) {g : PromiseBool m}
    (μ : BalancedDist g) (y : Assignment n) (c : Cube (n * m)) :
    cubeMass c (prodBalancedDist hm μ y) =
      ∏ i : Fin n, cubeMass (cubeBlock hm c i) (μ.side (y i)) := by
  classical
  dsimp only [cubeMass, InputDist.expect, prodBalancedDist]
  have hL : ∑ x : Assignment (n * m),
        (∏ i : Fin n, (μ.side (y i)).prob (blockSlice x i)) * (if c.mem x = true then (1 : ℝ) else 0) =
      ∑ xs : Fin n → Assignment m,
        ∏ i : Fin n, (μ.side (y i)).prob (xs i) *
          (if (cubeBlock hm c i).mem (xs i) = true then (1 : ℝ) else 0) :=
    Fintype.sum_equiv (blockEquiv hm) _ _ fun x => by
      rw [Finset.prod_mul_distrib]
      congr 1
      have hind : (if c.mem x = true then (1 : ℝ) else 0) =
          ∏ i : Fin n, if (cubeBlock hm c i).mem (blockSlice x i) = true then (1 : ℝ) else 0 := by
        by_cases h : c.mem x = true
        · have hall := (cubeBlock_mem_iff hm c x).mp h
          simp only [h, ↓reduceIte]
          exact (Finset.prod_eq_one fun i _ => by simp [hall i]).symm
        · simp [h]
          have hnot : ¬ ∀ i : Fin n, (cubeBlock hm c i).mem (blockSlice x i) = true :=
            fun hall => h ((cubeBlock_mem_iff hm c x).mpr hall)
          push Not at hnot
          obtain ⟨i, hi⟩ := hnot
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
      exact hind
  rw [hL]
  exact (Fintype.prod_sum fun i w =>
    (μ.side (y i)).prob w * if (cubeBlock hm c i).mem w = true then (1 : ℝ) else 0).symm

/-- Number of queries made by `t : QueryDT (Fin (n * m)) Bool α` inside block `i` on input `x`. -/
def blockQueries {n m : Nat} {α : Type} (hm : 0 < m) :
    QueryDT (Fin (n * m)) Bool α → Assignment (n * m) → Fin n → Nat
  | .leaf _, _, _ => 0
  | .branch k cont, x, i =>
      (if unblockFst hm k = i then 1 else 0) + blockQueries hm (cont (x k)) x i

/-- Summing `blockQueries hm t x i` across all blocks `i : Fin n` recovers `dtQueries t x`. -/
theorem sum_blockQueries_eq_dtQueries {n m : Nat} {α : Type} (hm : 0 < m) :
    ∀ (t : QueryDT (Fin (n * m)) Bool α) (x : Assignment (n * m)),
      ∑ i : Fin n, blockQueries hm t x i = dtQueries t x
  | .leaf _, _ => by simp [blockQueries, dtQueries, genQueries]
  | .branch k cont, x => by
      dsimp only [blockQueries, dtQueries, genQueries]
      rw [Finset.sum_add_distrib, sum_blockQueries_eq_dtQueries hm (cont (x k)) x]
      have h1 : ∑ i : Fin n, (if unblockFst hm k = i then (1 : Nat) else 0) = 1 := by
        simp
      rw [h1]

/-- Coordinate-restricted subtree `t_{x, i}` obtained from `t` by substituting `x` outside block
`i` and keeping block `i` as free variables. -/
def restrictToBlock {n m : Nat} {α : Type} (hm : 0 < m) :
    QueryDT (Fin (n * m)) Bool α → Assignment (n * m) → Fin n → QueryDT (Fin m) Bool α
  | .leaf a, _, _ => .leaf a
  | .branch k cont, x, i =>
      if unblockFst hm k = i then
        .branch (unblockSnd hm k) fun b => restrictToBlock hm (cont b) x i
      else
        restrictToBlock hm (cont (x k)) x i

/-- `restrictToBlock hm t x i` does not depend on the `i`-th block of `x`. -/
theorem restrictToBlock_updateBlock {n m : Nat} {α : Type} (hm : 0 < m) :
    ∀ (t : QueryDT (Fin (n * m)) Bool α) (x : Assignment (n * m)) (i : Fin n) (z : Assignment m),
      restrictToBlock hm t (updateBlock hm x i z) i = restrictToBlock hm t x i
  | .leaf _, _, _, _ => rfl
  | .branch k cont, x, i, z => by
      dsimp only [restrictToBlock]
      split_ifs with h
      · congr 1; funext b; exact restrictToBlock_updateBlock hm (cont b) x i z
      · rw [updateBlock_eq_of_unblockFst_ne hm x i z h]
        exact restrictToBlock_updateBlock hm (cont (x k)) x i z

/-- Query count of `restrictToBlock hm t x i` on `z` equals `blockQueries hm t (updateBlock hm x i z) i`. -/
theorem dtQueries_restrictToBlock {n m : Nat} {α : Type} (hm : 0 < m) :
    ∀ (t : QueryDT (Fin (n * m)) Bool α) (x : Assignment (n * m)) (i : Fin n) (z : Assignment m),
      dtQueries (restrictToBlock hm t x i) z = blockQueries hm t (updateBlock hm x i z) i
  | .leaf _, _, _, _ => rfl
  | .branch k cont, x, i, z => by
      dsimp only [restrictToBlock, blockQueries]
      split_ifs with h
      · dsimp only [dtQueries, genQueries]
        rw [updateBlock_eq_of_unblockFst_eq hm x i z h]
        have ih := dtQueries_restrictToBlock hm (cont (z (unblockSnd hm k))) x i z
        dsimp only [dtQueries] at ih
        omega
      · rw [updateBlock_eq_of_unblockFst_ne hm x i z h, Nat.zero_add]
        exact dtQueries_restrictToBlock hm (cont (x k)) x i z

private theorem cubeBlock_reachedLeafAux_mem_eq {n m : Nat} {α : Type} (hm : 0 < m) :
    ∀ (t : QueryDT (Fin (n * m)) Bool α) (x : Assignment (n * m)) (i : Fin n)
      (fixed : List (Fin (n * m))) (hnd : fixed.Nodup) (assign : Fin (n * m) → Bool)
      (fixed_i : List (Fin m)) (hnd_i : fixed_i.Nodup) (assign_i : Fin m → Bool),
      (∀ u ∈ fixed, x u = assign u) →
      (∀ j : Fin m, blockIdx i j ∈ fixed ↔ j ∈ fixed_i) →
      (∀ j ∈ fixed_i, assign (blockIdx i j) = assign_i j) →
      ∀ z : Assignment m,
        (cubeBlock hm (Cube.ofSubcube (reachedLeafAux t fixed hnd assign x)) i).mem z =
        (Cube.ofSubcube (reachedLeafAux (restrictToBlock hm t x i) fixed_i hnd_i assign_i
          (blockSlice x i))).mem z
  | .leaf out, _, i, fixed, hnd, assign, fixed_i, hnd_i, assign_i, _, hiff, hval, z => by
      dsimp only [restrictToBlock, reachedLeafAux, Cube.ofSubcube, Cube.mem, cubeBlock]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_map, List.mem_filter, beq_iff_eq]
      constructor
      · intro h j hj
        have hmem : blockIdx i j ∈ fixed := (hiff j).mpr hj
        have hk := h j ⟨blockIdx i j, ⟨hmem, unblockFst_blockIdx hm i j⟩,
          unblockSnd_blockIdx hm i j⟩
        rwa [hval j hj] at hk
      · rintro h j ⟨k, ⟨hk, hki⟩, rfl⟩
        have hblk : blockIdx i (unblockSnd hm k) = k := by rw [← hki, blockIdx_unblock hm k]
        have hj : unblockSnd hm k ∈ fixed_i := (hiff (unblockSnd hm k)).mp (by rwa [hblk])
        rw [hval (unblockSnd hm k) hj]
        exact h (unblockSnd hm k) hj
  | .branch k cont, x, i, fixed, hnd, assign, fixed_i, hnd_i, assign_i, hag, hiff, hval, z => by
      dsimp only [restrictToBlock, reachedLeafAux]
      by_cases hki : unblockFst hm k = i
      · simp only [hki, ↓reduceIte, reachedLeafAux]
        have hblk : blockIdx i (unblockSnd hm k) = k := by rw [← hki, blockIdx_unblock hm k]
        by_cases hk : k ∈ fixed
        · have hj : unblockSnd hm k ∈ fixed_i := (hiff (unblockSnd hm k)).mp (by rwa [hblk])
          simp only [hk, hj, ↓reduceDIte]
          have ha : assign_i (unblockSnd hm k) = assign k := by
            rw [← hval (unblockSnd hm k) hj, hblk]
          rw [ha]
          exact cubeBlock_reachedLeafAux_mem_eq hm (cont (assign k)) x i fixed hnd assign
            fixed_i hnd_i assign_i hag hiff hval z
        · have hj : unblockSnd hm k ∉ fixed_i := fun h => hk (hblk ▸ (hiff (unblockSnd hm k)).mpr h)
          simp only [hk, hj, ↓reduceDIte]
          have hxk : blockSlice x i (unblockSnd hm k) = x k := by dsimp only [blockSlice]; rw [hblk]
          rw [hxk]
          exact cubeBlock_reachedLeafAux_mem_eq hm (cont (x k)) x i (k :: fixed)
            (List.nodup_cons.mpr ⟨hk, hnd⟩) (fun w => if w = k then x k else assign w)
            (unblockSnd hm k :: fixed_i) (List.nodup_cons.mpr ⟨hj, hnd_i⟩)
            (fun w => if w = unblockSnd hm k then x k else assign_i w)
            (fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hus
              · simp
              · have huk : u ≠ k := fun h => hk (h ▸ hus)
                simp only [huk, ↓reduceIte]; exact hag u hus)
            (fun j' => by
              simp only [List.mem_cons]
              constructor
              · rintro (heq | hm')
                · left
                  have := congrArg (unblockSnd hm) heq
                  rwa [unblockSnd_blockIdx hm i j'] at this
                · right; exact (hiff j').mp hm'
              · rintro (rfl | hm')
                · left; exact hblk
                · right; exact (hiff j').mpr hm')
            (fun j' hj' => by
              rcases List.mem_cons.mp hj' with rfl | hj's
              · simp [hblk]
              · have hne : j' ≠ unblockSnd hm k := fun h => hj (h ▸ hj's)
                have hne_k : blockIdx i j' ≠ k := fun h => by
                  have := congrArg (unblockSnd hm) h
                  rw [unblockSnd_blockIdx hm i j'] at this
                  exact hne this
                simp only [hne, hne_k, ↓reduceIte]
                exact hval j' hj's)
            z
      · simp only [hki, ↓reduceIte]
        by_cases hk : k ∈ fixed
        · simp only [hk, ↓reduceDIte]
          rw [hag k hk]
          exact cubeBlock_reachedLeafAux_mem_eq hm (cont (assign k)) x i fixed hnd assign
            fixed_i hnd_i assign_i hag hiff hval z
        · simp only [hk, ↓reduceDIte]
          exact cubeBlock_reachedLeafAux_mem_eq hm (cont (x k)) x i (k :: fixed)
            (List.nodup_cons.mpr ⟨hk, hnd⟩) (fun w => if w = k then x k else assign w)
            fixed_i hnd_i assign_i
            (fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hus
              · simp
              · have huk : u ≠ k := fun h => hk (h ▸ hus)
                simp only [huk, ↓reduceIte]; exact hag u hus)
            (fun j' => by
              have hne : blockIdx i j' ≠ k := fun h => by
                have := congrArg (unblockFst hm) h
                rw [unblockFst_blockIdx hm i j'] at this
                exact hki this.symm
              simp [List.mem_cons, hne, hiff j'])
            (fun j' hj' => by
              have hne : blockIdx i j' ≠ k := fun h => by
                have := congrArg (unblockFst hm) h
                rw [unblockFst_blockIdx hm i j'] at this
                exact hki this.symm
              simp only [hne, ↓reduceIte]; exact hval j' hj')
            z

/-- **Exact Leaf-Block Agreement (`GM21` §5):**
The `i`-th block projection of `reachedLeaf t x` has the exact same indicator function as
`reachedLeaf (restrictToBlock hm t x i) (blockSlice x i)`. -/
theorem cubeBlock_reachedLeaf_mem_eq {n m : Nat} {α : Type} (hm : 0 < m)
    (t : QueryDT (Fin (n * m)) Bool α) (x : Assignment (n * m)) (i : Fin n) (z : Assignment m) :
    (cubeBlock hm (Cube.ofSubcube (reachedLeaf t x)) i).mem z =
      (Cube.ofSubcube (reachedLeaf (restrictToBlock hm t x i) (blockSlice x i))).mem z :=
  cubeBlock_reachedLeafAux_mem_eq hm t x i [] List.nodup_nil (fun _ => false)
    [] List.nodup_nil (fun _ => false)
    (fun _ h => False.elim (List.not_mem_nil h)) (fun _ => by simp)
    (fun _ h => False.elim (List.not_mem_nil h)) z

/-! ## Section 2: Claim 13, Multileaf Lemma (`c_ML = 42`), & Negation Symmetry -/

/-- A product cube `c : Cube (n * m)` is `(δ, ε, μ, b)`-noisy if at least `(1 - δ) n` of its block
projections `cubeBlock hm c i` are `(ε, μ, b)`-noisy. -/
def IsMultiNoisy {n m : Nat} (hm : 0 < m) {g : PromiseBool m} (δ ε : ℝ)
    (μ : BalancedDist g) (b : Bool) (c : Cube (n * m)) : Prop := by
  classical
  exact (1 - δ) * (n : ℝ) ≤
    ((Finset.univ.filter fun i : Fin n => IsNoisyCube ε μ b (cubeBlock hm c i)).card : ℝ)

/-- `{0, 1}`-valued real indicator of `IsMultiNoisy`. -/
noncomputable def multiNoisyInd {n m : Nat} (hm : 0 < m) {g : PromiseBool m} (δ ε : ℝ)
    (μ : BalancedDist g) (b : Bool) (c : Cube (n * m)) : ℝ := by
  classical
  exact if IsMultiNoisy hm δ ε μ b c then 1 else 0

/-- **Claim 13 (`GM21` §5):**
For a tree `t` with depth at most `δ̇^{14} · n · R` (`0 < δ̇ ≤ 1/2`, `0 < R`), the expected
fraction of coordinates `i ∈ Fin n` whose restricted tree `t_{x, i}` has expected query cost at
most `δ̇^{10} · R` under `z ∼ μ^{y_i}` is at least `1 - δ̇`. -/
theorem claim13_shallow_block_fraction {n m : Nat} (hm : 0 < m) (hn : 0 < n) {g : PromiseBool m}
    (μ : BalancedDist g) (y : Assignment n) {δ' R : ℝ}
    (hδ'0 : 0 < δ') (hδ'half : δ' ≤ 1 / 2) (hR0 : 0 < R)
    (t : QueryDT (Fin (n * m)) Bool Bool) (hdep : (dtDepth t : ℝ) ≤ δ' ^ 14 * (n : ℝ) * R) :
    1 - δ' ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
      (prodBalancedDist hm μ y).expect (fun x =>
        if (μ.side (y i)).expect (fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)) ≤
            δ' ^ 10 * R then (1 : ℝ) else 0) := by
  classical
  let ν := prodBalancedDist hm μ y
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_q : ∑ i : Fin n, ν.expect (fun x => (blockQueries hm t x i : ℝ)) ≤
      δ' ^ 14 * (n : ℝ) * R := by
    have hswap : ∑ i : Fin n, ν.expect (fun x => (blockQueries hm t x i : ℝ)) =
        ν.expect (fun x => (dtQueries t x : ℝ)) := by
      dsimp only [InputDist.expect]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      have hnat := sum_blockQueries_eq_dtQueries hm t x
      exact_mod_cast hnat
    rw [hswap]
    calc ν.expect (fun x => (dtQueries t x : ℝ))
        ≤ ν.expect (fun _ => (dtDepth t : ℝ)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (dtQueries_le_dtDepth t x)) (ν.nonneg x)
      _ = (dtDepth t : ℝ) := by dsimp only [InputDist.expect]; rw [← Finset.sum_mul, ν.sum_one, one_mul]
      _ ≤ δ' ^ 14 * (n : ℝ) * R := hdep
  let I : Finset (Fin n) := Finset.univ.filter fun i =>
    ν.expect (fun x => (blockQueries hm t x i : ℝ)) ≤ δ' ^ 12 * R
  let Ic : Finset (Fin n) := Finset.univ.filter fun i =>
    ¬ (ν.expect (fun x => (blockQueries hm t x i : ℝ)) ≤ δ' ^ 12 * R)
  have hI_card : (1 - δ' ^ 2) * (n : ℝ) ≤ (I.card : ℝ) := by
    have hIc_le : (Ic.card : ℝ) * (δ' ^ 12 * R) ≤ δ' ^ 14 * (n : ℝ) * R := by
      have h1 : (Ic.card : ℝ) * (δ' ^ 12 * R) ≤
          ∑ i ∈ Ic, ν.expect (fun x => (blockQueries hm t x i : ℝ)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun i hi => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
      have h2 : ∑ i ∈ Ic, ν.expect (fun x => (blockQueries hm t x i : ℝ)) ≤
          ∑ i : Fin n, ν.expect (fun x => (blockQueries hm t x i : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          Finset.sum_nonneg fun x _ => mul_nonneg (ν.nonneg x) (Nat.cast_nonneg _)
      exact le_trans h1 (le_trans h2 hsum_q)
    have h12_pos : 0 < δ' ^ 12 * R := mul_pos (pow_pos hδ'0 12) hR0
    have hIc_bound : (Ic.card : ℝ) ≤ δ' ^ 2 * (n : ℝ) := by
      have hrew : δ' ^ 14 * (n : ℝ) * R = (δ' ^ 2 * (n : ℝ)) * (δ' ^ 12 * R) := by ring
      rw [hrew] at hIc_le
      exact le_of_mul_le_mul_right hIc_le h12_pos
    have hpart : I.card + Ic.card = n := by
      have hdisj : Disjoint I Ic :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hun : I ∪ Ic = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, I, Ic]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_fin]
    have hpart_r : (I.card : ℝ) + (Ic.card : ℝ) = (n : ℝ) := by exact_mod_cast hpart
    linarith
  have hgood : ∀ i ∈ I, 1 - δ' ^ 2 ≤ ν.expect (fun x =>
      if (μ.side (y i)).expect (fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)) ≤
          δ' ^ 10 * R then (1 : ℝ) else 0) := fun i hi => by
    have hqi : ν.expect (fun x => (blockQueries hm t x i : ℝ)) ≤ δ' ^ 12 * R :=
      (Finset.mem_filter.mp hi).2
    let qiFun : Assignment (n * m) → ℝ := fun x =>
      (μ.side (y i)).expect fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)
    have hresamp : ν.expect qiFun = ν.expect (fun x => (blockQueries hm t x i : ℝ)) := by
      have heq : ν.expect qiFun = ν.expect (fun x =>
          (μ.side (y i)).expect fun z => (blockQueries hm t (updateBlock hm x i z) i : ℝ)) :=
        Finset.sum_congr rfl fun x _ => by
          dsimp only [qiFun]; congr 1
          exact Finset.sum_congr rfl fun z _ => by
            dsimp only; rw [dtQueries_restrictToBlock hm t x i z]
      rw [heq]
      exact prodBalancedDist_resample_expect hm μ y i (fun x => (blockQueries hm t x i : ℝ))
    have hbad_le : ν.expect (fun x => if qiFun x ≤ δ' ^ 10 * R then (0 : ℝ) else 1) ≤ δ' ^ 2 := by
      have h10_pos : 0 < δ' ^ 10 * R := mul_pos (pow_pos hδ'0 10) hR0
      have hmarkov : (δ' ^ 10 * R) *
            ν.expect (fun x => if qiFun x ≤ δ' ^ 10 * R then (0 : ℝ) else 1) ≤
          ν.expect qiFun := by
        dsimp only [InputDist.expect]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have hpt : (δ' ^ 10 * R) * (if qiFun x ≤ δ' ^ 10 * R then (0 : ℝ) else 1) ≤ qiFun x := by
          split_ifs with h
          · rw [mul_zero]
            exact Finset.sum_nonneg fun z _ => mul_nonneg ((μ.side (y i)).nonneg z) (Nat.cast_nonneg _)
          · rw [mul_one]; exact le_of_lt (lt_of_not_ge h)
        have hm' := mul_le_mul_of_nonneg_left hpt (ν.nonneg x)
        linarith
      have hrew : δ' ^ 12 * R = (δ' ^ 10 * R) * δ' ^ 2 := by ring
      exact le_of_mul_le_mul_left (le_trans hmarkov (by linarith)) h10_pos
    have hcomp : ν.expect (fun x => if qiFun x ≤ δ' ^ 10 * R then (1 : ℝ) else 0) +
        ν.expect (fun x => if qiFun x ≤ δ' ^ 10 * R then (0 : ℝ) else 1) = 1 := by
      dsimp only [InputDist.expect]
      calc (∑ x : Assignment (n * m), ν.prob x * if qiFun x ≤ δ' ^ 10 * R then (1 : ℝ) else 0) +
            (∑ x : Assignment (n * m), ν.prob x * if qiFun x ≤ δ' ^ 10 * R then (0 : ℝ) else 1)
          = ∑ x : Assignment (n * m), ν.prob x := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        _ = 1 := ν.sum_one
    linarith
  have hsum_I : (I.card : ℝ) * (1 - δ' ^ 2) ≤ ∑ i : Fin n,
      ν.expect (fun x =>
        if (μ.side (y i)).expect (fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)) ≤
            δ' ^ 10 * R then (1 : ℝ) else 0) := by
    have h1 : (I.card : ℝ) * (1 - δ' ^ 2) ≤ ∑ i ∈ I,
        ν.expect (fun x =>
          if (μ.side (y i)).expect (fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)) ≤
              δ' ^ 10 * R then (1 : ℝ) else 0) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hgood
    have h2 : ∑ i ∈ I, ν.expect (fun x =>
          if (μ.side (y i)).expect (fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)) ≤
              δ' ^ 10 * R then (1 : ℝ) else 0) ≤
        ∑ i : Fin n, ν.expect (fun x =>
          if (μ.side (y i)).expect (fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)) ≤
              δ' ^ 10 * R then (1 : ℝ) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
        Finset.sum_nonneg fun x _ => mul_nonneg (ν.nonneg x) (by dsimp only; split_ifs <;> norm_num)
    exact le_trans h1 h2
  have h1m_nn : 0 ≤ 1 - δ' ^ 2 := by nlinarith
  have hsq_ge : 1 - δ' ≤ (1 - δ' ^ 2) ^ 2 := by
    have h1 : 2 * δ' ^ 2 ≤ δ' := by nlinarith
    nlinarith [pow_nonneg (le_of_lt hδ'0) 4]
  have hprod : (1 - δ') * (n : ℝ) ≤ (I.card : ℝ) * (1 - δ' ^ 2) := by
    calc (1 - δ') * (n : ℝ)
        ≤ (1 - δ' ^ 2) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_right hsq_ge (le_of_lt hn_pos)
      _ = ((1 - δ' ^ 2) * (n : ℝ)) * (1 - δ' ^ 2) := by ring
      _ ≤ (I.card : ℝ) * (1 - δ' ^ 2) := mul_le_mul_of_nonneg_right hI_card h1m_nn
  have hdiv : (1 - δ') * (n : ℝ) ≤ ∑ i : Fin n,
      ν.expect (fun x =>
        if (μ.side (y i)).expect (fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)) ≤
            δ' ^ 10 * R then (1 : ℝ) else 0) := le_trans hprod hsum_I
  calc 1 - δ' = (1 / (n : ℝ)) * ((1 - δ') * (n : ℝ)) := by
        have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos; field_simp [hne]
    _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
          ν.expect (fun x =>
            if (μ.side (y i)).expect (fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)) ≤
                δ' ^ 10 * R then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- **Multileaf Lemma (`GM21` §3.1 & §5, `[GM21-E3]`, `c_ML = 42`):**
For every non-constant partial function `g : PromiseBool m`, `0 < n`, `0 < δ ≤ 1/2`, and
`0 < ε ≤ δ^{288}`, there exist a balanced distribution `μ` over `g.dom` and a hard side
`b ∈ {false, true}` such that every deterministic tree `t` on `{0, 1}^{n * m}` of depth at most
`δ^{42} · n · R̄_ε(g)` reaches a `(δ, ε, μ, b)`-noisy leaf with probability at least `1 - δ` under
`prodBalancedDist hnc.pos_dim μ y` for every `y : Assignment n`. -/
theorem multileaf_lemma {n m : Nat} (hn : 0 < n) {g : PromiseBool m} (hnc : NonConstant g)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2) (hε0 : 0 < ε) (hεδ : ε ≤ δ ^ 288) :
    ∃ (μ : BalancedDist g) (b : Bool),
      ∀ (t : QueryDT (Fin (n * m)) Bool Bool),
        (dtDepth t : ℝ) ≤ δ ^ 42 * (n : ℝ) * promiseExpQueryCost g ε →
        ∀ y : Assignment n,
          1 - δ ≤ (prodBalancedDist hnc.pos_dim μ y).expect (fun x =>
            multiNoisyInd hnc.pos_dim δ ε μ b (Cube.ofSubcube (reachedLeaf t x))) := by
  classical
  let hm := hnc.pos_dim
  let δ' : ℝ := δ ^ 3
  have hδ'0 : 0 < δ' := pow_pos hδ0 3
  have hδ'6 : δ' ≤ 1 / 6 := by
    have h1 : δ ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hδ0) hδhalf 3
    dsimp only [δ']; linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
  have hε_δ'96 : ε ≤ δ' ^ 96 := by
    have hpow : δ' ^ 96 = δ ^ 288 := by dsimp only [δ']; rw [← pow_mul]
    linarith
  obtain ⟨μ, b, hLeaf⟩ := leaf_lemma hnc hδ'0 hδ'6 hε0 hε_δ'96
  refine ⟨μ, b, fun t hdep y => ?_⟩
  let ν := prodBalancedDist hm μ y
  let R := promiseExpQueryCost g ε
  have hε_half : ε < 1 / 2 := by
    calc ε ≤ δ ^ 288 := hεδ
      _ ≤ (1 / 2 : ℝ) ^ 288 := pow_le_pow_left₀ (le_of_lt hδ0) hδhalf 288
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
      _ < 1 / 2 := by norm_num
  have hR_pos : 0 < R := by
    have hge := promiseExpQueryCost_ge_of_nonConstant hnc (le_of_lt hε0)
    linarith
  have hdep' : (dtDepth t : ℝ) ≤ δ' ^ 14 * (n : ℝ) * R := by
    have hpow : δ' ^ 14 = δ ^ 42 := by dsimp only [δ']; rw [← pow_mul]
    simpa [hpow, R] using hdep
  have hC13 := claim13_shallow_block_fraction hm hn μ y hδ'0 (by linarith) hR_pos t hdep'
  let S_ind : Fin n → Assignment (n * m) → ℝ := fun i x =>
    if (μ.side (y i)).expect (fun z => (dtQueries (restrictToBlock hm t x i) z : ℝ)) ≤
        δ' ^ 10 * R then (1 : ℝ) else 0
  let N_ind : Fin n → Assignment (n * m) → ℝ := fun i x =>
    noisyInd ε μ b (cubeBlock hm (Cube.ofSubcube (reachedLeaf t x)) i)
  -- For each coordinate `i`, Leaf Lemma gives `E[N_i] ≥ (1 - δ') E[S_i]`.
  have hNi_ge : ∀ i : Fin n, (1 - δ') * ν.expect (S_ind i) ≤ ν.expect (N_ind i) := fun i => by
    have h1 : ν.expect (fun x => S_ind i x * N_ind i x) ≤ ν.expect (N_ind i) := by
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg x)
      have hN_nn : 0 ≤ N_ind i x := by dsimp only [N_ind, noisyInd]; split_ifs <;> norm_num
      have hS_le : S_ind i x ≤ 1 := by dsimp only [S_ind]; split_ifs <;> norm_num
      nlinarith
    have h2 : (1 - δ') * ν.expect (S_ind i) ≤ ν.expect (fun x => S_ind i x * N_ind i x) := by
      rw [← prodBalancedDist_resample_expect hm μ y i (fun x => S_ind i x * N_ind i x)]
      dsimp only [InputDist.expect]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hpt : (1 - δ') * S_ind i x ≤
          (μ.side (y i)).expect (fun z => S_ind i (updateBlock hm x i z) * N_ind i (updateBlock hm x i z)) := by
        have hS_inv : ∀ z : Assignment m, S_ind i (updateBlock hm x i z) = S_ind i x := fun z => by
          dsimp only [S_ind]
          rw [restrictToBlock_updateBlock hm t x i z]
        have hN_eq : ∀ z : Assignment m, N_ind i (updateBlock hm x i z) =
            noisyInd ε μ b (Cube.ofSubcube (reachedLeaf (restrictToBlock hm t x i) z)) := fun z => by
          dsimp only [N_ind]
          refine noisyInd_congr fun w => ?_
          rw [cubeBlock_reachedLeaf_mem_eq hm t (updateBlock hm x i z) i w,
            restrictToBlock_updateBlock hm t x i z, blockSlice_updateBlock hm x i i z]
          simp
        have hrew : (μ.side (y i)).expect (fun z =>
              S_ind i (updateBlock hm x i z) * N_ind i (updateBlock hm x i z)) =
            S_ind i x * (μ.side (y i)).expect (fun z =>
              noisyInd ε μ b (Cube.ofSubcube (reachedLeaf (restrictToBlock hm t x i) z))) := by
          dsimp only [InputDist.expect]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => by rw [hS_inv z, hN_eq z]; ring
        rw [hrew]
        dsimp only [S_ind]
        split_ifs with hsh
        · rw [mul_one, one_mul]
          exact hLeaf (restrictToBlock hm t x i) (y i) hsh
        · rw [mul_zero, zero_mul]
      have hm' := mul_le_mul_of_nonneg_left hpt (ν.nonneg x)
      have hcomm : (1 - δ') * (ν.prob x * S_ind i x) = ν.prob x * ((1 - δ') * S_ind i x) := by ring
      exact le_trans (le_of_eq hcomm) hm'
    exact le_trans h2 h1
  -- Average over `i : Fin n`: `E[N] ≥ (1 - δ')^2 ≥ 1 - δ^2`.
  let N_frac : Assignment (n * m) → ℝ := fun x => (1 / (n : ℝ)) * ∑ i : Fin n, N_ind i x
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEN : 1 - δ ^ 2 ≤ ν.expect N_frac := by
    have hEN_eq : ν.expect N_frac = (1 / (n : ℝ)) * ∑ i : Fin n, ν.expect (N_ind i) := by
      dsimp only [InputDist.expect, N_frac]
      calc ∑ x : Assignment (n * m), ν.prob x * (1 / (n : ℝ) * ∑ i : Fin n, N_ind i x)
          = ∑ x : Assignment (n * m), ∑ i : Fin n, (1 / (n : ℝ)) * (ν.prob x * N_ind i x) :=
            Finset.sum_congr rfl fun x _ => by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin n, ∑ x : Assignment (n * m), (1 / (n : ℝ)) * (ν.prob x * N_ind i x) :=
            Finset.sum_comm
        _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ x : Assignment (n * m), ν.prob x * N_ind i x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    rw [hEN_eq]
    have hsum_le : (1 - δ') * ((1 / (n : ℝ)) * ∑ i : Fin n, ν.expect (S_ind i)) ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, ν.expect (N_ind i) := by
      have h1 : (1 - δ') * ∑ i : Fin n, ν.expect (S_ind i) ≤ ∑ i : Fin n, ν.expect (N_ind i) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hNi_ge i
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      linarith
    have h1m_nn : 0 ≤ 1 - δ' := by linarith
    have hsq : (1 - δ') * (1 - δ') ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ν.expect (N_ind i) :=
      le_trans (mul_le_mul_of_nonneg_left hC13 h1m_nn) hsum_le
    have hδ2_le : 1 - δ ^ 2 ≤ (1 - δ') * (1 - δ') := by
      dsimp only [δ']
      have h2δ : 2 * δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
      nlinarith [pow_nonneg (le_of_lt hδ0) 6]
    linarith
  -- Markov on `1 - N_frac ≥ 0`: `P[1 - N_frac > δ] ≤ δ`, i.e., `P[N_frac ≥ 1 - δ] ≥ 1 - δ`.
  have hN_card_eq : ∀ x : Assignment (n * m),
      ∑ i : Fin n, N_ind i x =
        ((Finset.univ.filter fun i : Fin n =>
          IsNoisyCube ε μ b (cubeBlock hm (Cube.ofSubcube (reachedLeaf t x)) i)).card : ℝ) := fun x => by
    dsimp only [N_ind, noisyInd]
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hN_le1 : ∀ x : Assignment (n * m), N_frac x ≤ 1 := fun x => by
    dsimp only [N_frac]
    rw [hN_card_eq x]
    have hcard : ((Finset.univ.filter fun i : Fin n =>
        IsNoisyCube ε μ b (cubeBlock hm (Cube.ofSubcube (reachedLeaf t x)) i)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    have h1 := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    simpa [one_div, inv_mul_cancel₀ hne] using h1
  have hbad_le : ν.expect (fun x =>
      1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x))) ≤ δ := by
    have hmarkov : δ * ν.expect (fun x =>
          1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x))) ≤
        ν.expect (fun x => 1 - N_frac x) := by
      dsimp only [InputDist.expect]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hpt : δ * (1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x))) ≤
          1 - N_frac x := by
        dsimp only [multiNoisyInd]
        by_cases hmn : IsMultiNoisy hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x))
        · simp only [hmn, ↓reduceIte, sub_self, mul_zero]; linarith [hN_le1 x]
        · simp only [hmn, ↓reduceIte, sub_zero, mul_one]
          dsimp only [IsMultiNoisy] at hmn
          have hlt := lt_of_not_ge hmn
          have hNf_lt : N_frac x < 1 - δ := by
            dsimp only [N_frac]; rw [hN_card_eq x]
            have h1 := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 1 / (n : ℝ))
            have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
            have h2 : (1 / (n : ℝ)) * ((1 - δ) * (n : ℝ)) = 1 - δ := by field_simp [hne]
            linarith
          linarith
      have hm' := mul_le_mul_of_nonneg_left hpt (ν.nonneg x)
      have hcomm : δ * (ν.prob x * (1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x)))) =
          ν.prob x * (δ * (1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x)))) := by ring
      exact le_trans (le_of_eq hcomm) hm'
    have h1mN : ν.expect (fun x => 1 - N_frac x) = 1 - ν.expect N_frac := by
      dsimp only [InputDist.expect]
      calc ∑ x : Assignment (n * m), ν.prob x * (1 - N_frac x)
          = (∑ x : Assignment (n * m), ν.prob x) -
            (∑ x : Assignment (n * m), ν.prob x * N_frac x) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = 1 - ν.expect N_frac := by rw [ν.sum_one]; rfl
    have hprod : δ * ν.expect (fun x =>
          1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x))) ≤ δ * δ := by
      linarith [show δ * δ = δ ^ 2 by ring]
    exact le_of_mul_le_mul_left hprod hδ0
  have hcomp : ν.expect (fun x => multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x))) +
      ν.expect (fun x => 1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x))) = 1 := by
    dsimp only [InputDist.expect]
    calc (∑ x, ν.prob x * multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x))) +
          (∑ x, ν.prob x * (1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x))))
        = ∑ x, ν.prob x := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = 1 := ν.sum_one
  linarith

/-- Flip a balanced distribution `μ` for `g` into a balanced distribution for `negPromise g` by
swapping `μ⁰` and `μ¹`. -/
def negBalancedDist {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) :
    BalancedDist (negPromise g) where
  μ0 := μ.μ1
  μ1 := μ.μ0
  supp0 x hx := μ.supp1 x fun ⟨hd, hv⟩ => hx ⟨hd, by simp [negPromise, hv]⟩
  supp1 x hx := μ.supp0 x fun ⟨hd, hv⟩ => hx ⟨hd, by simp [negPromise, hv]⟩

/-- Side selection under `negBalancedDist μ` flips the side bit. -/
@[simp] theorem negBalancedDist_side {m : Nat} {g : PromiseBool m} (μ : BalancedDist g) (b : Bool) :
    (negBalancedDist μ).side b = μ.side (!b) := by
  cases b <;> rfl

/-- Product distribution under `negBalancedDist μ` equals `prodBalancedDist μ` on complemented `y`. -/
theorem prodBalancedDist_negBalancedDist {n m : Nat} (hm : 0 < m) {g : PromiseBool m}
    (μ : BalancedDist g) (y : Assignment n) (x : Assignment (n * m)) :
    (prodBalancedDist hm (negBalancedDist μ) y).prob x =
      (prodBalancedDist hm μ (fun i => !y i)).prob x := by
  dsimp only [prodBalancedDist]
  exact Finset.prod_congr rfl fun i _ => by rw [negBalancedDist_side]

/-- `(δ, ε, μ, b)`-noisiness is preserved under `negBalancedDist` with flipped hard side `!b`. -/
theorem multiNoisyInd_negBalancedDist {n m : Nat} (hm : 0 < m) {g : PromiseBool m}
    (δ ε : ℝ) (μ : BalancedDist g) (b : Bool) (c : Cube (n * m)) :
    multiNoisyInd hm δ ε (negBalancedDist μ) (!b) c = multiNoisyInd hm δ ε μ b c := by
  classical
  have hiff : ∀ i : Fin n,
      IsNoisyCube ε (negBalancedDist μ) (!b) (cubeBlock hm c i) ↔
      IsNoisyCube ε μ b (cubeBlock hm c i) := fun i => by
    dsimp only [IsNoisyCube]
    rw [negBalancedDist_side, negBalancedDist_side, Bool.not_not]
  have hmn_iff : IsMultiNoisy hm δ ε (negBalancedDist μ) (!b) c ↔ IsMultiNoisy hm δ ε μ b c := by
    dsimp only [IsMultiNoisy]
    have hfilt : (Finset.univ.filter fun i : Fin n =>
          IsNoisyCube ε (negBalancedDist μ) (!b) (cubeBlock hm c i)) =
        Finset.univ.filter fun i : Fin n => IsNoisyCube ε μ b (cubeBlock hm c i) := by
      ext i; simp [hiff i]
    rw [hfilt]
  dsimp only [multiNoisyInd]
  by_cases h : IsMultiNoisy hm δ ε μ b c <;> simp [h, hmn_iff]

private def dtNot {m : Nat} : QueryDT (Fin m) Bool Bool → QueryDT (Fin m) Bool Bool
  | .leaf b => .leaf (!b)
  | .branch v k => .branch v fun b => dtNot (k b)

private theorem dtNot_eval {m : Nat} (x : Assignment m) :
    ∀ t : QueryDT (Fin m) Bool Bool, (dtNot t).eval x = !(t.eval x)
  | .leaf _ => rfl
  | .branch v k => dtNot_eval x (k (x v))

private theorem dtNot_queries {m : Nat} (x : Assignment m) :
    ∀ t : QueryDT (Fin m) Bool Bool, dtQueries (dtNot t) x = dtQueries t x
  | .leaf _ => rfl
  | .branch v k => by
      dsimp only [dtNot, dtQueries, genQueries]
      have h := dtNot_queries x (k (x v)); dsimp only [dtQueries] at h; omega

/-- Expected query complexity `R̄_ε(g)` is invariant under Boolean negation `negPromise g`. -/
theorem promiseExpQueryCost_negPromise {m : Nat} (g : PromiseBool m) (ε : ℝ) :
    promiseExpQueryCost (negPromise g) ε = promiseExpQueryCost g ε := by
  classical
  have hiff : ∀ c : ℝ, HasPromiseExpRandDT (negPromise g) ε c ↔ HasPromiseExpRandDT g ε c := by
    intro c
    have hone : ∀ (f : PromiseBool m), HasPromiseExpRandDT f ε c →
        HasPromiseExpRandDT (negPromise f) ε c := fun f ⟨T, hexp, herr⟩ => by
      refine ⟨T.map dtNot, fun z hz => ?_, fun z hz => ?_⟩
      · dsimp only [randExpCost]
        rw [FinDist.expect_map]
        have hcon : T.expect (fun t => (PNP.BGKW20NoisyQueryCore.dtPathCost (dtNot t) z : ℝ)) =
            randExpCost T z :=
          T.expect_congr fun e _ => by
            rw [dtPathCost_eq_dtQueries, dtPathCost_eq_dtQueries, dtNot_queries]
        rw [hcon]; exact hexp z hz
      · dsimp only [RandDT.relErrProb]
        rw [FinDist.expect_map]
        have hcon : T.expect (fun t =>
              if (negPromise f).promiseRel z ((dtNot t).eval z) then (0 : ℝ) else 1) =
            T.relErrProb f.promiseRel z := by
          dsimp only [RandDT.relErrProb]
          exact T.expect_congr fun e _ => by
            by_cases h1 : f.promiseRel z (e.2.eval z)
            · have h2 : (negPromise f).promiseRel z ((dtNot e.2).eval z) := fun hd => by
                rw [dtNot_eval]; exact congrArg Bool.not (h1 hd)
              simp only [h1, h2, ↓reduceIte]
            · have h2 : ¬ (negPromise f).promiseRel z ((dtNot e.2).eval z) := fun hc => h1 fun hd => by
                have hne := hc hd
                rw [dtNot_eval] at hne
                cases he : e.2.eval z <;> cases hf : f.val z <;> simp_all [negPromise]
              simp only [h1, h2, ↓reduceIte]
        rw [hcon]; exact herr z hz
    constructor
    · intro h
      have h2 := hone (negPromise g) h
      have hnn : negPromise (negPromise g) = g := by
        cases g; simp [negPromise]
      rwa [hnn] at h2
    · exact hone g
  dsimp only [promiseExpQueryCost]
  congr 1; ext c; simp [hiff c]

/-! ## Section 3: Conical-Junta Combinators, `q₁, q₂, q₃`, & Simulation Lemma (`[GM21-E5]`) -/

/-- Constant `0` conical junta of width `0`. -/
def conicalZero (M : Nat) : ConicalJunta M ℝ :=
  ⟨[], fun _ h => False.elim (List.not_mem_nil h)⟩

/-- Constant `1` conical junta of width `0`. -/
def conicalOne (M : Nat) : ConicalJunta M ℝ :=
  ⟨[⟨1, ⟨[], List.nodup_nil, fun _ => false⟩⟩], fun t ht => by
    rcases List.mem_singleton.mp ht with rfl; norm_num⟩

/-- Nonnegative scalar multiple `c · J` of a conical junta `J`. -/
def conicalScale {M : Nat} (c : ℝ) (hc : 0 ≤ c) (J : ConicalJunta M ℝ) : ConicalJunta M ℝ where
  terms := J.terms.map fun tm => ⟨c * tm.weight, tm.cube⟩
  nonneg tm htm := by
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp htm
    exact mul_nonneg hc (J.nonneg t₀ ht₀)

/-- Sum `J₁ + J₂` of two conical juntas. -/
def conicalAdd {M : Nat} (J₁ J₂ : ConicalJunta M ℝ) : ConicalJunta M ℝ where
  terms := J₁.terms ++ J₂.terms
  nonneg tm htm := by
    rcases List.mem_append.mp htm with h1 | h2
    · exact J₁.nonneg tm h1
    · exact J₂.nonneg tm h2

/-- Finite sum of a list of conical juntas. -/
def conicalListSum {M : Nat} : List (ConicalJunta M ℝ) → ConicalJunta M ℝ
  | [] => conicalZero M
  | J :: Js => conicalAdd J (conicalListSum Js)

/-- Check whether two cubes `c₁, c₂ : Cube M` agree on all shared fixed coordinates. -/
def cubesCompatible {M : Nat} (c₁ c₂ : Cube M) : Bool :=
  c₁.fixed.all fun v => !(v ∈ c₂.fixed) || (c₁.assign v == c₂.assign v)

/-- Intersection of two compatible cubes `c₁, c₂ : Cube M`. -/
def cubeInter {M : Nat} (c₁ c₂ : Cube M) : Cube M where
  fixed := c₁.fixed ++ c₂.fixed.filter fun v => !(v ∈ c₁.fixed)
  fixed_nodup := by
    rw [List.nodup_append]
    refine ⟨c₁.fixed_nodup, c₂.fixed_nodup.filter _, fun a ha b hb hab => ?_⟩
    subst hab
    have h2 := (List.mem_filter.mp hb).2
    simp [ha] at h2
  assign v := if v ∈ c₁.fixed then c₁.assign v else c₂.assign v

private theorem cubeInter_width_le {M : Nat} (c₁ c₂ : Cube M) :
    (cubeInter c₁ c₂).width ≤ c₁.width + c₂.width := by
  dsimp only [Cube.width, cubeInter]
  rw [List.length_append]
  have h := List.length_filter_le (fun v => !(v ∈ c₁.fixed)) c₂.fixed
  omega

private theorem cubeInter_mem_of_compat {M : Nat} {c₁ c₂ : Cube M}
    (hc : cubesCompatible c₁ c₂ = true) (x : Assignment M) :
    (cubeInter c₁ c₂).mem x = (c₁.mem x && c₂.mem x) := by
  dsimp only [cubesCompatible] at hc
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_iff_eq] at hc
  dsimp only [Cube.mem, cubeInter]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_append, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
  constructor
  · intro hall
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have h := hall v (Or.inl hv); simpa [hv] using h
    · by_cases hv1 : v ∈ c₁.fixed
      · have h := hall v (Or.inl hv1)
        rcases hc v hv1 with hnot | heq
        · exact absurd hv hnot
        · simp only [hv1, ↓reduceIte] at h; rw [← heq]; exact h
      · have h := hall v (Or.inr ⟨hv, hv1⟩); simpa [hv1] using h
  · rintro ⟨h1, h2⟩ v (hv1 | ⟨hv2, hv1⟩)
    · simp only [hv1, ↓reduceIte]; exact h1 v hv1
    · simp only [hv1, ↓reduceIte]; exact h2 v hv2

private theorem cube_mem_false_of_not_compat {M : Nat} {c₁ c₂ : Cube M}
    (hc : cubesCompatible c₁ c₂ = false) (x : Assignment M) :
    c₁.mem x = false ∨ c₂.mem x = false := by
  by_contra h
  push Not at h
  have h1 : c₁.mem x = true := Bool.eq_true_of_not_eq_false h.1
  have h2 : c₂.mem x = true := Bool.eq_true_of_not_eq_false h.2
  dsimp only [Cube.mem] at h1 h2
  simp only [List.all_eq_true, beq_iff_eq] at h1 h2
  have hcompat : cubesCompatible c₁ c₂ = true := by
    dsimp only [cubesCompatible]
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_iff_eq]
    intro v hv1
    by_cases hv2 : v ∈ c₂.fixed
    · right; rw [← h1 v hv1, ← h2 v hv2]
    · left; exact hv2
  rw [hcompat] at hc; cases hc

/-- Product `J₁ · J₂` of two conical juntas via pairwise compatible cube intersection. -/
def conicalMul {M : Nat} (J₁ J₂ : ConicalJunta M ℝ) : ConicalJunta M ℝ where
  terms := J₁.terms.flatMap fun t₁ =>
    J₂.terms.flatMap fun t₂ =>
      if cubesCompatible t₁.cube t₂.cube then
        [⟨t₁.weight * t₂.weight, cubeInter t₁.cube t₂.cube⟩]
      else []
  nonneg tm htm := by
    obtain ⟨t₁, ht₁, h1⟩ := List.mem_flatMap.mp htm
    obtain ⟨t₂, ht₂, h2⟩ := List.mem_flatMap.mp h1
    split_ifs at h2
    · rcases List.mem_singleton.mp h2 with rfl
      exact mul_nonneg (J₁.nonneg t₁ ht₁) (J₂.nonneg t₂ ht₂)
    · cases h2

/-- Evaluation and width laws for `conicalZero`, `conicalOne`, `conicalScale`, `conicalAdd`,
`conicalListSum`, and `conicalMul`. -/
theorem conical_ops_spec {M : Nat} (x : Assignment M) :
    (conicalZero M).eval x = 0 ∧ (conicalZero M).width = 0 ∧
    (conicalOne M).eval x = 1 ∧ (conicalOne M).width = 0 ∧
    (∀ (c : ℝ) (hc : 0 ≤ c) (J : ConicalJunta M ℝ),
      (conicalScale c hc J).eval x = c * J.eval x ∧ (conicalScale c hc J).width ≤ J.width) ∧
    (∀ (J₁ J₂ : ConicalJunta M ℝ),
      (conicalAdd J₁ J₂).eval x = J₁.eval x + J₂.eval x ∧
      (conicalAdd J₁ J₂).width ≤ max J₁.width J₂.width) ∧
    (∀ (J₁ J₂ : ConicalJunta M ℝ),
      (conicalMul J₁ J₂).eval x = J₁.eval x * J₂.eval x ∧
      (conicalMul J₁ J₂).width ≤ J₁.width + J₂.width) := by
  refine ⟨rfl, rfl, by simp [conicalOne, ConicalJunta.eval, Cube.ind, Cube.mem], rfl, ?_, ?_, ?_⟩
  · intro c hc J
    refine ⟨?_, ConicalJunta.width_le_of_all _ J.width fun tm htm => ?_⟩
    · dsimp only [ConicalJunta.eval, conicalScale]
      rw [listSum_map, ← listSum_mul_left]
      exact listSum_congr fun t _ => by ring
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp htm
      simpa using J.term_width_le ht₀
  · intro J₁ J₂
    refine ⟨by dsimp only [ConicalJunta.eval, conicalAdd]; exact listSum_append _ _ _,
      ConicalJunta.width_le_of_all _ _ fun tm htm => ?_⟩
    rcases List.mem_append.mp htm with h1 | h2
    · exact Nat.le_trans (J₁.term_width_le h1) (Nat.le_max_left _ _)
    · exact Nat.le_trans (J₂.term_width_le h2) (Nat.le_max_right _ _)
  · intro J₁ J₂
    refine ⟨?_, ConicalJunta.width_le_of_all _ _ fun tm htm => ?_⟩
    · dsimp only [ConicalJunta.eval, conicalMul]
      have hflat : ∀ (L₁ : List (ConicalTerm M ℝ)),
          listSum (L₁.flatMap fun t₁ => J₂.terms.flatMap fun t₂ =>
              if cubesCompatible t₁.cube t₂.cube then
                [ConicalTerm.mk (t₁.weight * t₂.weight) (cubeInter t₁.cube t₂.cube)]
              else []) (fun t => t.weight * t.cube.ind ℝ x) =
          listSum L₁ (fun t₁ => t₁.weight * t₁.cube.ind ℝ x) *
            listSum J₂.terms (fun t₂ => t₂.weight * t₂.cube.ind ℝ x) := fun L₁ => by
        induction L₁ with
        | nil => simp
        | cons t₁ ts ih =>
            rw [List.flatMap_cons, listSum_append, ih, listSum_cons, add_mul]
            congr 1
            have hinner : ∀ (L₂ : List (ConicalTerm M ℝ)),
                listSum (L₂.flatMap fun t₂ =>
                    if cubesCompatible t₁.cube t₂.cube then
                      [ConicalTerm.mk (t₁.weight * t₂.weight) (cubeInter t₁.cube t₂.cube)]
                    else []) (fun t => t.weight * t.cube.ind ℝ x) =
                (t₁.weight * t₁.cube.ind ℝ x) *
                  listSum L₂ (fun t₂ => t₂.weight * t₂.cube.ind ℝ x) := fun L₂ => by
              induction L₂ with
              | nil => simp
              | cons t₂ ts₂ ih₂ =>
                  rw [List.flatMap_cons, listSum_append, ih₂, listSum_cons, mul_add]
                  congr 1
                  cases hcomp : cubesCompatible t₁.cube t₂.cube with
                  | true =>
                      simp only [↓reduceIte, listSum_cons, listSum_nil, add_zero, Cube.ind,
                        cubeInter_mem_of_compat hcomp x]
                      cases t₁.cube.mem x <;> cases t₂.cube.mem x <;> simp
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte, listSum_nil, Cube.ind]
                      rcases cube_mem_false_of_not_compat hcomp x with h1 | h2
                      · simp [h1]
                      · simp [h2]
            exact hinner J₂.terms
      exact hflat J₁.terms
    · obtain ⟨t₁, ht₁, h1⟩ := List.mem_flatMap.mp htm
      obtain ⟨t₂, ht₂, h2⟩ := List.mem_flatMap.mp h1
      split_ifs at h2
      · rcases List.mem_singleton.mp h2 with rfl
        exact Nat.le_trans (cubeInter_width_le t₁.cube t₂.cube)
          (Nat.add_le_add (J₁.term_width_le ht₁) (J₂.term_width_le ht₂))
      · cases h2

/-- Evaluation and width laws for `conicalListSum`. -/
theorem conicalListSum_spec {M : Nat} (Js : List (ConicalJunta M ℝ)) (D : Nat)
    (hD : ∀ J ∈ Js, J.width ≤ D) (x : Assignment M) :
    (conicalListSum Js).eval x = (Js.map fun J => J.eval x).sum ∧
    (conicalListSum Js).width ≤ D := by
  induction Js with
  | nil => simp [conicalListSum, conicalZero, ConicalJunta.eval, ConicalJunta.width]
  | cons J rest ih =>
      obtain ⟨hev, hwid⟩ := ih fun K hK => hD K (List.mem_cons_of_mem J hK)
      have hadd := (conical_ops_spec x).2.2.2.2.2.1 J (conicalListSum rest)
      refine ⟨by dsimp only [conicalListSum]; rw [hadd.1, hev, List.map_cons, List.sum_cons],
        Nat.le_trans hadd.2 (max_le (hD J List.mem_cons_self) hwid)⟩

/-- Lift a block cube `c : Cube m_gap` to block `i : Fin n` inside `Cube (n * m_gap)`. -/
def liftBlockCube {n m_gap : Nat} (hm : 0 < m_gap) (i : Fin n) (c : Cube m_gap) :
    Cube (n * m_gap) where
  fixed := c.fixed.map (blockIdx i)
  fixed_nodup := c.fixed_nodup.map fun j₁ j₂ h => by
    have := congrArg (unblockSnd hm) h
    rwa [unblockSnd_blockIdx hm i j₁, unblockSnd_blockIdx hm i j₂] at this
  assign k := c.assign (unblockSnd hm k)

/-- `liftBlockCube` preserves width and evaluates via `blockSlice x i`. -/
theorem liftBlockCube_spec {n m_gap : Nat} (hm : 0 < m_gap) (i : Fin n) (c : Cube m_gap)
    (x : Assignment (n * m_gap)) :
    (liftBlockCube hm i c).width = c.width ∧
    (liftBlockCube hm i c).mem x = c.mem (blockSlice x i) := by
  refine ⟨by simp [Cube.width, liftBlockCube], ?_⟩
  dsimp only [Cube.mem, liftBlockCube, blockSlice]
  rw [List.all_map]
  have hfn : ((fun v => x v == c.assign (unblockSnd hm v)) ∘ blockIdx i) =
      fun j => x (blockIdx i j) == c.assign j := by
    funext j; simp [unblockSnd_blockIdx hm i j]
  rw [hfn]

/-- Lift a block conical junta `J : ConicalJunta m_gap ℝ` onto block `i : Fin n`. -/
def conicalLiftBlock {n m_gap : Nat} (hm : 0 < m_gap) (i : Fin n)
    (J : ConicalJunta m_gap ℝ) : ConicalJunta (n * m_gap) ℝ where
  terms := J.terms.map fun tm => ⟨tm.weight, liftBlockCube hm i tm.cube⟩
  nonneg tm htm := by
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp htm; exact J.nonneg t₀ ht₀

/-- Product across all `n` blocks of block conical juntas `Js : Fin n → ConicalJunta m_gap ℝ`. -/
def conicalBlockProd {n m_gap : Nat} (hm : 0 < m_gap)
    (Js : Fin n → ConicalJunta m_gap ℝ) : ConicalJunta (n * m_gap) ℝ :=
  (List.finRange n).foldr (fun i acc => conicalMul (conicalLiftBlock hm i (Js i)) acc)
    (conicalOne (n * m_gap))

/-- Evaluation and width laws for `conicalBlockProd`. -/
theorem conicalBlockProd_spec {n m_gap : Nat} (hm : 0 < m_gap)
    (Js : Fin n → ConicalJunta m_gap ℝ) (x : Assignment (n * m_gap)) :
    (conicalBlockProd hm Js).eval x = ∏ i : Fin n, (Js i).eval (blockSlice x i) ∧
    (conicalBlockProd hm Js).width ≤ ∑ i : Fin n, (Js i).width := by
  have hlift : ∀ i : Fin n,
      (conicalLiftBlock hm i (Js i)).eval x = (Js i).eval (blockSlice x i) ∧
      (conicalLiftBlock hm i (Js i)).width ≤ (Js i).width := fun i => by
    refine ⟨?_, ConicalJunta.width_le_of_all _ _ fun tm htm => ?_⟩
    · dsimp only [ConicalJunta.eval, conicalLiftBlock]
      rw [listSum_map]
      exact listSum_congr fun t _ => by
        dsimp only [Cube.ind]; rw [(liftBlockCube_spec hm i t.cube x).2]
    · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp htm
      rw [(liftBlockCube_spec hm i t₀.cube x).1]; exact (Js i).term_width_le ht₀
  have hfold : ∀ (l : List (Fin n)),
      (l.foldr (fun i acc => conicalMul (conicalLiftBlock hm i (Js i)) acc)
          (conicalOne (n * m_gap))).eval x =
        (l.map fun i => (Js i).eval (blockSlice x i)).prod ∧
      (l.foldr (fun i acc => conicalMul (conicalLiftBlock hm i (Js i)) acc)
          (conicalOne (n * m_gap))).width ≤
        (l.map fun i => (Js i).width).sum := fun l => by
    induction l with
    | nil =>
        refine ⟨by simp [conicalOne, ConicalJunta.eval, Cube.ind, Cube.mem], ?_⟩
        simp [conicalOne, ConicalJunta.width, Cube.width]
    | cons i is ih =>
        simp only [List.foldr_cons, List.map_cons, List.prod_cons, List.sum_cons]
        have hmul := (conical_ops_spec x).2.2.2.2.2.2 (conicalLiftBlock hm i (Js i))
          (is.foldr (fun j acc => conicalMul (conicalLiftBlock hm j (Js j)) acc)
            (conicalOne (n * m_gap)))
        exact ⟨by rw [hmul.1, (hlift i).1, ih.1],
          Nat.le_trans hmul.2 (Nat.add_le_add (hlift i).2 ih.2)⟩
  obtain ⟨hev, hwid⟩ := hfold (List.finRange n)
  refine ⟨?_, ?_⟩
  · rw [conicalBlockProd, hev]
    have hprod_fin : ((List.finRange n).map fun i => (Js i).eval (blockSlice x i)).prod =
        ∏ i : Fin n, (Js i).eval (blockSlice x i) := by
      rw [← List.prod_toFinset _ (List.nodup_finRange n)]
      have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
      rw [hto]
    exact hprod_fin
  · refine Nat.le_trans hwid (le_of_eq ?_)
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    have hto : (List.finRange n).toFinset = Finset.univ := by ext i; simp
    rw [hto]

/-- Single-literal cube fixing coordinate `j` to `b`. -/
def singleLitCube {m_gap : Nat} (j : Fin m_gap) (b : Bool) : Cube m_gap where
  fixed := [j]
  fixed_nodup := List.nodup_singleton j
  assign _ := b

/-- All-zero conjunction cube fixing every coordinate `j : Fin m_gap` to `false`. -/
def allZeroCube (m_gap : Nat) : Cube m_gap where
  fixed := List.finRange m_gap
  fixed_nodup := List.nodup_finRange m_gap
  assign _ := false

/-- `GapOr` conical junta `q₁(x) := (2 / m_gap) ∑_j x_j` of degree `1`. -/
noncomputable def gapOrQ1 (m_gap : Nat) : ConicalJunta m_gap ℝ where
  terms := (List.finRange m_gap).map fun j => ⟨2 / (m_gap : ℝ), singleLitCube j true⟩
  nonneg tm htm := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp htm; positivity

/-- `GapOr` conical junta `q₂(x) := ∏_j x̄_j` of degree `m_gap`. -/
def gapOrQ2 (m_gap : Nat) : ConicalJunta m_gap ℝ where
  terms := [⟨1, allZeroCube m_gap⟩]
  nonneg tm htm := by rcases List.mem_singleton.mp htm with rfl; norm_num

/-- Degree-1 average zero-literal junta `q₃^{(1)}(x) := (1 / m_gap) ∑_j x̄_j`. -/
noncomputable def gapOrQ3Step (m_gap : Nat) : ConicalJunta m_gap ℝ where
  terms := (List.finRange m_gap).map fun j => ⟨(m_gap : ℝ)⁻¹, singleLitCube j false⟩
  nonneg tm htm := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp htm; positivity

/-- `GapOr` conical junta `q₃(x) := (q₃^{(1)}(x))^k = E_{S ∼ S_m^k}[∏_{j ∈ S} x̄_j]` of degree `k`. -/
noncomputable def gapOrQ3 (m_gap : Nat) : Nat → ConicalJunta m_gap ℝ
  | 0 => conicalOne m_gap
  | k + 1 => conicalMul (gapOrQ3Step m_gap) (gapOrQ3 m_gap k)

/-- Exact evaluations and width bounds for `gapOrQ1`, `gapOrQ2`, and `gapOrQ3` on `(gapOr m_gap).dom`. -/
theorem gapOrQ_spec {m_gap : Nat} (k : Nat) {z : Assignment m_gap} (hz : (gapOr m_gap).dom z) :
    (gapOrQ1 m_gap).width ≤ 1 ∧
    (gapOrQ2 m_gap).width ≤ m_gap ∧
    (gapOrQ3 m_gap k).width ≤ k ∧
    ((gapOr m_gap).val z = false →
      (gapOrQ1 m_gap).eval z = 0 ∧ (gapOrQ2 m_gap).eval z = 1 ∧ (gapOrQ3 m_gap k).eval z = 1) ∧
    ((gapOr m_gap).val z = true →
      (gapOrQ1 m_gap).eval z = 1 ∧ (gapOrQ2 m_gap).eval z = 0 ∧
      (gapOrQ3 m_gap k).eval z = (1 / 2 : ℝ) ^ k) := by
  have ⟨hm_pos, hdiv, _⟩ := hz
  have hm_ne : (m_gap : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hq1_w : (gapOrQ1 m_gap).width ≤ 1 := ConicalJunta.width_le_of_all _ 1 fun tm htm => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp htm; simp [Cube.width, singleLitCube]
  have hq2_w : (gapOrQ2 m_gap).width ≤ m_gap := ConicalJunta.width_le_of_all _ m_gap fun tm htm => by
    rcases List.mem_singleton.mp htm with rfl; simp [Cube.width, allZeroCube]
  have hq3s_w : (gapOrQ3Step m_gap).width ≤ 1 := ConicalJunta.width_le_of_all _ 1 fun tm htm => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp htm; simp [Cube.width, singleLitCube]
  have hq3_pow : ∀ r : Nat, (gapOrQ3 m_gap r).width ≤ r ∧
      (gapOrQ3 m_gap r).eval z = ((gapOrQ3Step m_gap).eval z) ^ r := fun r => by
    induction r with
    | zero => exact ⟨le_rfl, by simp [gapOrQ3, conicalOne, ConicalJunta.eval, Cube.ind, Cube.mem]⟩
    | succ r ih =>
        have hmul := (conical_ops_spec z).2.2.2.2.2.2 (gapOrQ3Step m_gap) (gapOrQ3 m_gap r)
        refine ⟨Nat.le_trans hmul.2 (by omega), ?_⟩
        dsimp only [gapOrQ3]; rw [hmul.1, ih.2, pow_succ']
  have hq1_eval : (gapOrQ1 m_gap).eval z = (2 / (m_gap : ℝ)) * (hammingWt z : ℝ) := by
    dsimp only [ConicalJunta.eval, gapOrQ1]
    rw [listSum_map]
    dsimp only
    rw [listSum_mul_left]
    congr 1
    have hsum : listSum (List.finRange m_gap) (fun j => (singleLitCube j true).ind ℝ z) =
        ∑ j : Fin m_gap, if z j = true then (1 : ℝ) else 0 := by
      have h1 : listSum (List.finRange m_gap) (fun j => (singleLitCube j true).ind ℝ z) =
          ((List.finRange m_gap).map fun j => if z j = true then (1 : ℝ) else 0).sum := by
        have haux : ∀ l : List (Fin m_gap),
            listSum l (fun j => (singleLitCube j true).ind ℝ z) =
            (l.map fun j => if z j = true then (1 : ℝ) else 0).sum := fun l => by
          induction l with
          | nil => rfl
          | cons a as ih =>
              rw [listSum_cons, List.map_cons, List.sum_cons, ih]
              congr 1
              simp [Cube.ind, Cube.mem, singleLitCube]
        exact haux (List.finRange m_gap)
      rw [h1, ← List.sum_toFinset _ (List.nodup_finRange m_gap)]
      have hto : (List.finRange m_gap).toFinset = Finset.univ := by ext j; simp
      rw [hto]
    rw [hsum]
    dsimp only [hammingWt]
    rw [Finset.card_filter]; push_cast; rfl
  have hq3s_eval : (gapOrQ3Step m_gap).eval z = (1 : ℝ) - (hammingWt z : ℝ) / (m_gap : ℝ) := by
    dsimp only [ConicalJunta.eval, gapOrQ3Step]
    rw [listSum_map]
    dsimp only
    rw [listSum_mul_left]
    have hsum : listSum (List.finRange m_gap) (fun j => (singleLitCube j false).ind ℝ z) =
        ((m_gap : ℝ) - (hammingWt z : ℝ)) := by
      have h1 : listSum (List.finRange m_gap) (fun j => (singleLitCube j false).ind ℝ z) =
          ∑ j : Fin m_gap, (1 - if z j = true then (1 : ℝ) else 0) := by
        have haux : ∀ l : List (Fin m_gap),
            listSum l (fun j => (singleLitCube j false).ind ℝ z) =
            (l.map fun j => (1 : ℝ) - if z j = true then 1 else 0).sum := fun l => by
          induction l with
          | nil => rfl
          | cons a as ih =>
              rw [listSum_cons, List.map_cons, List.sum_cons, ih]
              congr 1
              simp only [Cube.ind, Cube.mem, singleLitCube, List.all_cons, List.all_nil, Bool.and_true]
              cases z a <;> simp
        rw [haux, ← List.sum_toFinset _ (List.nodup_finRange m_gap)]
        have hto : (List.finRange m_gap).toFinset = Finset.univ := by ext j; simp
        rw [hto]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      congr 1
      dsimp only [hammingWt]; rw [Finset.card_filter]; push_cast; rfl
    rw [hsum]; field_simp [hm_ne]
  have hq2_eval : (gapOrQ2 m_gap).eval z = if hammingWt z = 0 then (1 : ℝ) else 0 := by
    dsimp only [ConicalJunta.eval, gapOrQ2, listSum_cons, listSum_nil, Cube.ind]
    rw [add_zero, one_mul]
    have hall : (allZeroCube m_gap).mem z = true ↔ hammingWt z = 0 := by
      dsimp only [Cube.mem, allZeroCube, hammingWt]
      rw [List.all_eq_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h j _; have := eq_of_beq (h j (List.mem_finRange j)); simp [this]
      · intro h j _; have := h (Finset.mem_univ j); cases hj : z j <;> simp_all
    by_cases h0 : hammingWt z = 0
    · simp [hall.mpr h0, h0]
    · have hnf : (allZeroCube m_gap).mem z ≠ true := fun ht => h0 (hall.mp ht)
      simp [hnf, h0]
  refine ⟨hq1_w, hq2_w, (hq3_pow k).1, fun hf => ?_, fun ht => ?_⟩
  · have hwt0 : hammingWt z = 0 := (gapOr_val_iff hz).1.mp hf
    rw [hq1_eval, hq2_eval, (hq3_pow k).2, hq3s_eval, hwt0]
    simp
  · have hwth : hammingWt z = m_gap / 2 := (gapOr_val_iff hz).2.mp ht
    obtain ⟨h_half, rfl⟩ := hdiv
    have hdiv_eq : (2 * h_half) / 2 = h_half := by omega
    rw [hdiv_eq] at hwth
    have hh_ne : (h_half : ℝ) ≠ 0 := by
      have : 0 < h_half := by omega
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
    have hq1_1 : (gapOrQ1 (2 * h_half)).eval z = 1 := by
      rw [hq1_eval, hwth]; push_cast; field_simp [hh_ne]
    have hq2_0 : (gapOrQ2 (2 * h_half)).eval z = 0 := by
      have hh0 : h_half ≠ 0 := by omega
      rw [hq2_eval, hwth]
      simp [hh0]
    have hq3s_half : (gapOrQ3Step (2 * h_half)).eval z = 1 / 2 := by
      rw [hq3s_eval, hwth]; push_cast; field_simp [hh_ne]; ring
    rw [(hq3_pow k).2, hq3s_half]
    exact ⟨hq1_1, hq2_0, rfl⟩

/-- **Simulation Lemma (`GM21` §3.2, `[GM21-E5]`, Both Hard Sides `b = false, true`):**
For any even `m_gap > 0`, `1 ≤ k` with `(1/2)^k ≤ ε`, `0 ≤ δ`, and `(δ, ε, μ, b)`-noisy cube
`c : Cube (n * m)`, there exists a conical junta `p_c : ConicalJunta (n * m_gap) ℝ` of width at
most `⌊δ · n⌋ · m_gap + n · k` such that for every `x` whose blocks all lie in `(gapOr m_gap).dom`,
`p_c.eval x = c(μ^{h^n(x)})`, where `h = if b then negPromise (gapOr m_gap) else gapOr m_gap`. -/
theorem simulation_lemma {n m m_gap k : Nat} (hm : 0 < m) (hm_gap_pos : 0 < m_gap)
    (hm_gap_even : Even m_gap) (hk : 1 ≤ k) {g : PromiseBool m} (μ : BalancedDist g)
    (b : Bool) {δ ε : ℝ} (_hδ0 : 0 ≤ δ) (h2k : (1 / 2 : ℝ) ^ k ≤ ε)
    (c : Cube (n * m)) (hnoisy : IsMultiNoisy hm δ ε μ b c) :
    let h_gap : PromiseBool m_gap := if b then negPromise (gapOr m_gap) else gapOr m_gap
    ∃ J : ConicalJunta (n * m_gap) ℝ,
      J.width ≤ Nat.floor (δ * (n : ℝ)) * m_gap + n * k ∧
      ∀ x : Assignment (n * m_gap),
        (∀ i : Fin n, (gapOr m_gap).dom (blockSlice x i)) →
        J.eval x = cubeMass c (prodBalancedDist hm μ (fun i => h_gap.val (blockSlice x i))) := by
  classical
  dsimp only
  let h_gap : PromiseBool m_gap := if b then negPromise (gapOr m_gap) else gapOr m_gap
  have hm_ge2 : 2 ≤ m_gap := by obtain ⟨r, rfl⟩ := hm_gap_even; omega
  let pBlock : Fin n → ConicalJunta m_gap ℝ := fun i =>
    let aHard : ℝ := cubeMass (cubeBlock hm c i) (μ.side b)
    let aEasy : ℝ := cubeMass (cubeBlock hm c i) (μ.side (!b))
    if h : IsNoisyCube ε μ b (cubeBlock hm c i) then
      have hdiff : 0 ≤ aEasy - (1 / 2 : ℝ) ^ k * aHard := by
        dsimp only [IsNoisyCube] at h
        have haH := (cubeMass_bounds (cubeBlock hm c i) (μ.side b)).1
        have hmul := mul_le_mul_of_nonneg_right h2k haH
        linarith
      conicalAdd
        (conicalScale (aEasy - (1 / 2 : ℝ) ^ k * aHard) hdiff (gapOrQ1 m_gap))
        (conicalScale aHard (cubeMass_bounds _ _).1 (gapOrQ3 m_gap k))
    else
      conicalAdd
        (conicalScale aEasy (cubeMass_bounds _ _).1 (gapOrQ1 m_gap))
        (conicalScale aHard (cubeMass_bounds _ _).1 (gapOrQ2 m_gap))
  let J : ConicalJunta (n * m_gap) ℝ := conicalBlockProd hm_gap_pos pBlock
  have hwid_i : ∀ i : Fin n,
      (pBlock i).width ≤ if IsNoisyCube ε μ b (cubeBlock hm c i) then k else m_gap := fun i => by
    -- Pick a dummy `(gapOr m_gap).dom` input (`fun _ => false`) to invoke `gapOrQ_spec`.
    have h0dom : (gapOr m_gap).dom (fun _ => false) := by
      refine ⟨hm_gap_pos, hm_gap_even.two_dvd, Or.inl ?_⟩
      simp [hammingWt]
    obtain ⟨hw1, hw2, hw3, _, _⟩ := gapOrQ_spec k h0dom
    dsimp only [pBlock]
    by_cases hn : IsNoisyCube ε μ b (cubeBlock hm c i)
    · simp only [hn, ↓reduceDIte, ↓reduceIte]
      have hadd := (conical_ops_spec (M := m_gap) (fun _ => false)).2.2.2.2.2.1
      have hsc := (conical_ops_spec (M := m_gap) (fun _ => false)).2.2.2.2.1
      exact Nat.le_trans (hadd _ _).2
        (max_le (Nat.le_trans (hsc _ _ (gapOrQ1 m_gap)).2 (by omega))
          (Nat.le_trans (hsc _ _ (gapOrQ3 m_gap k)).2 hw3))
    · simp only [hn, ↓reduceDIte, ↓reduceIte]
      have hadd := (conical_ops_spec (M := m_gap) (fun _ => false)).2.2.2.2.2.1
      have hsc := (conical_ops_spec (M := m_gap) (fun _ => false)).2.2.2.2.1
      exact Nat.le_trans (hadd _ _).2
        (max_le (Nat.le_trans (hsc _ _ (gapOrQ1 m_gap)).2 (by omega))
          (Nat.le_trans (hsc _ _ (gapOrQ2 m_gap)).2 hw2))
  refine ⟨J, ?_, fun x hx => ?_⟩
  · have hprod_w := (conicalBlockProd_spec hm_gap_pos pBlock (fun _ => false)).2
    have hbad_card : (Finset.univ.filter fun i : Fin n =>
        ¬ IsNoisyCube ε μ b (cubeBlock hm c i)).card ≤ Nat.floor (δ * (n : ℝ)) := by
      have hpart : (Finset.univ.filter fun i : Fin n =>
            IsNoisyCube ε μ b (cubeBlock hm c i)).card +
          (Finset.univ.filter fun i : Fin n =>
            ¬ IsNoisyCube ε μ b (cubeBlock hm c i)).card = n := by
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin n => IsNoisyCube ε μ b (cubeBlock hm c i))
            (Finset.univ.filter fun i : Fin n => ¬ IsNoisyCube ε μ b (cubeBlock hm c i)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hun : (Finset.univ.filter fun i : Fin n => IsNoisyCube ε μ b (cubeBlock hm c i)) ∪
            (Finset.univ.filter fun i : Fin n => ¬ IsNoisyCube ε μ b (cubeBlock hm c i)) =
            Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_fin]
      have hpart_r : ((Finset.univ.filter fun i : Fin n =>
            IsNoisyCube ε μ b (cubeBlock hm c i)).card : ℝ) +
          ((Finset.univ.filter fun i : Fin n =>
            ¬ IsNoisyCube ε μ b (cubeBlock hm c i)).card : ℝ) = (n : ℝ) := by exact_mod_cast hpart
      dsimp only [IsMultiNoisy] at hnoisy
      have hle_r : ((Finset.univ.filter fun i : Fin n =>
            ¬ IsNoisyCube ε μ b (cubeBlock hm c i)).card : ℝ) ≤ δ * (n : ℝ) := by linarith
      exact Nat.le_floor hle_r
    have hsum_w : ∑ i : Fin n, (pBlock i).width ≤
        (Finset.univ.filter fun i : Fin n =>
          ¬ IsNoisyCube ε μ b (cubeBlock hm c i)).card * m_gap + n * k := by
      calc ∑ i : Fin n, (pBlock i).width
          ≤ ∑ i : Fin n, (if IsNoisyCube ε μ b (cubeBlock hm c i) then k else m_gap) :=
            Finset.sum_le_sum fun i _ => hwid_i i
        _ ≤ ∑ i : Fin n, ((if ¬ IsNoisyCube ε μ b (cubeBlock hm c i) then m_gap else 0) + k) :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> omega
        _ = (∑ i : Fin n, if ¬ IsNoisyCube ε μ b (cubeBlock hm c i) then m_gap else 0) +
            ∑ _i : Fin n, k := Finset.sum_add_distrib
        _ = (Finset.univ.filter fun i : Fin n =>
              ¬ IsNoisyCube ε μ b (cubeBlock hm c i)).card * m_gap + n * k := by
            rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_fin,
              smul_eq_mul, smul_eq_mul]
    exact Nat.le_trans hprod_w (Nat.le_trans hsum_w
      (Nat.add_le_add_right (Nat.mul_le_mul_right m_gap hbad_card) (n * k)))
  · rw [(conicalBlockProd_spec hm_gap_pos pBlock x).1, cubeMass_prodBalancedDist hm μ]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨_, _, _, hval0, hval1⟩ := gapOrQ_spec k (hx i)
    have hside_eq : (gapOr m_gap).val (blockSlice x i) = false ∧ h_gap.val (blockSlice x i) = b ∨
        (gapOr m_gap).val (blockSlice x i) = true ∧ h_gap.val (blockSlice x i) = !b := by
      dsimp only [h_gap, negPromise]
      cases b <;> cases hgv : (gapOr m_gap).val (blockSlice x i) <;> simp [hgv]
    have hadd_ev := (conical_ops_spec (blockSlice x i)).2.2.2.2.2.1
    have hsc_ev := (conical_ops_spec (blockSlice x i)).2.2.2.2.1
    dsimp only [pBlock]
    by_cases hn : IsNoisyCube ε μ b (cubeBlock hm c i)
    · simp only [hn, ↓reduceDIte]
      rw [(hadd_ev _ _).1, (hsc_ev _ _ _).1, (hsc_ev _ _ _).1]
      rcases hside_eq with ⟨hg0, hhb⟩ | ⟨hg1, hhb⟩
      · obtain ⟨hq1, _, hq3⟩ := hval0 hg0
        rw [hq1, hq3, hhb]; ring
      · obtain ⟨hq1, _, hq3⟩ := hval1 hg1
        rw [hq1, hq3, hhb]; ring
    · simp only [hn, ↓reduceDIte]
      rw [(hadd_ev _ _).1, (hsc_ev _ _ _).1, (hsc_ev _ _ _).1]
      rcases hside_eq with ⟨hg0, hhb⟩ | ⟨hg1, hhb⟩
      · obtain ⟨hq1, hq2, _⟩ := hval0 hg0
        rw [hq1, hq2, hhb]; ring
      · obtain ⟨hq1, hq2, _⟩ := hval1 hg1
        rw [hq1, hq2, hhb]; ring

/-! ## Section 4: `WAPP` Renormalization Bridge & Theorem 3 (`[GM21-E1]`) -/

private def cubeToDTAux {M : Nat} : List (Fin M) → (Fin M → Bool) → QueryDT (Fin M) Bool Bool
  | [], _ => .leaf true
  | v :: vs, assign =>
      .branch v fun b => if b == assign v then cubeToDTAux vs assign else .leaf false

/-- Compile a conjunction cube `c : Cube M` into an exact deterministic decision tree of depth
`≤ c.width`. -/
def cubeToDT {M : Nat} (c : Cube M) : QueryDT (Fin M) Bool Bool :=
  cubeToDTAux c.fixed c.assign

private theorem cubeToDTAux_depth_le {M : Nat} :
    ∀ (vs : List (Fin M)) (assign : Fin M → Bool), dtDepth (cubeToDTAux vs assign) ≤ vs.length
  | [], _ => Nat.le_refl 0
  | v :: vs, assign => by
      dsimp only [cubeToDTAux, dtDepth, List.length_cons]
      have ih := cubeToDTAux_depth_le vs assign
      cases ha : assign v <;> simp [dtDepth] <;> omega

private theorem cubeToDTAux_eval {M : Nat} (x : Assignment M) :
    ∀ (vs : List (Fin M)) (assign : Fin M → Bool),
      (cubeToDTAux vs assign).eval x = vs.all fun v => x v == assign v
  | [], _ => rfl
  | v :: vs, assign => by
      dsimp only [cubeToDTAux, QueryDT.eval, List.all_cons]
      cases x v <;> cases assign v <;> simp [QueryDT.eval, cubeToDTAux_eval x vs assign]

/-- **`WAPP` Renormalization Bridge (`conicalJunta_to_hasWAPPDepth`):**
Any nonnegative conical junta `J` of width `≤ D` satisfying `1 - η ≤ J.eval z ≤ 1` on `1`-inputs
and `J.eval z ≤ η` on `0`-inputs of `f : PromiseBool M` compiles verbatim into `HasWAPPDepth f η D`
via total-weight renormalization `t = 1 / W` (with a trivial depth-`0` fallback when `W = 0`). -/
theorem conicalJunta_to_hasWAPPDepth {M D : Nat} {f : PromiseBool M} {η : ℝ} (hη : 0 ≤ η)
    (J : ConicalJunta M ℝ) (hwid : J.width ≤ D)
    (hspec : ∀ z : Assignment M, f.dom z →
      (f.val z = true → 1 - η ≤ J.eval z ∧ J.eval z ≤ 1) ∧
      (f.val z = false → J.eval z ≤ η)) :
    HasWAPPDepth f η D := by
  let W : ℝ := listSum J.terms fun tm => tm.weight
  have hW_nn : 0 ≤ W := listSum_nonneg fun tm htm => J.nonneg tm htm
  rcases eq_or_lt_of_le hW_nn with hW0 | hWpos
  · -- Total weight `W = 0`: `J.eval z = 0` everywhere.
    have hJ0 : ∀ z : Assignment M, J.eval z = 0 := fun z => by
      have hle : J.eval z ≤ W := by
        dsimp only [ConicalJunta.eval, W]
        have haux : ∀ L : List (ConicalTerm M ℝ), (∀ tm ∈ L, 0 ≤ tm.weight) →
            listSum L (fun tm => tm.weight * tm.cube.ind ℝ z) ≤ listSum L (fun tm => tm.weight) := by
          intro L hL
          induction L with
          | nil => exact le_rfl
          | cons tm ts ih =>
              simp only [listSum_cons]
              have h1 : tm.weight * tm.cube.ind ℝ z ≤ tm.weight := by
                have hw := hL tm List.mem_cons_self
                dsimp only [Cube.ind]; split_ifs <;> linarith
              linarith [ih fun s hs => hL s (List.mem_cons_of_mem tm hs)]
        exact haux J.terms J.nonneg
      exact le_antisymm (by linarith) (J.eval_nonneg z)
    refine ⟨FinDist.pure (.leaf false), 1, RandDT.depth_le_of_all _ D (fun e he => by
      simp only [FinDist.pure, List.mem_singleton] at he; rw [he]; simp [dtDepth]),
      zero_lt_one, fun z hz => ?_⟩
    have hev : RandDT.eventProb (FinDist.pure (.leaf false) : RandDT M Bool) id z = 0 := by
      dsimp only [RandDT.eventProb, FinDist.prob, FinDist.expect, FinDist.pure]
      simp [QueryDT.eval]
    rw [hev]
    refine ⟨fun ht => ?_, fun _ => by linarith⟩
    have hlo := (hspec z hz).1 ht |>.1
    rw [hJ0 z] at hlo
    exact ⟨by linarith, by norm_num⟩
  · -- Positive total weight `W > 0`: normalize `J` into a `RandDT` with threshold `t = W⁻¹`.
    have hW_ne : W ≠ 0 := ne_of_gt hWpos
    let T : RandDT M Bool :=
      { entries := J.terms.map fun tm => (tm.weight / W, cubeToDT tm.cube)
        nonneg := fun e he => by
          obtain ⟨tm, htm, rfl⟩ := List.mem_map.mp he
          exact div_nonneg (J.nonneg tm htm) (le_of_lt hWpos)
        sum_one := by
          rw [List.map_map]
          have hsum : ∀ L : List (ConicalTerm M ℝ),
              (L.map (Prod.fst ∘ fun tm => (tm.weight / W, cubeToDT tm.cube))).sum =
              listSum L (fun tm => tm.weight) / W := fun L => by
            induction L with
            | nil => simp
            | cons tm ts ih =>
                simp only [List.map_cons, Function.comp_apply, List.sum_cons, listSum_cons, ih]
                ring
          rw [hsum J.terms]; exact div_self hW_ne }
    refine ⟨T, W⁻¹, RandDT.depth_le_of_all T D fun e he => ?_, inv_pos.mpr hWpos, fun z hz => ?_⟩
    · obtain ⟨tm, htm, rfl⟩ := List.mem_map.mp he
      exact Nat.le_trans (cubeToDTAux_depth_le tm.cube.fixed tm.cube.assign)
        (Nat.le_trans (J.term_width_le htm) hwid)
    · have hev : T.eventProb id z = J.eval z * W⁻¹ := by
        dsimp only [RandDT.eventProb, FinDist.prob, FinDist.expect, T, ConicalJunta.eval]
        rw [List.map_map, ← listSum_mul_right]
        have haux : ∀ L : List (ConicalTerm M ℝ),
            (L.map ((fun e : ℝ × QueryDT (Fin M) Bool Bool =>
                e.1 * if id (e.2.eval z) then (1 : ℝ) else 0) ∘
              fun tm => (tm.weight / W, cubeToDT tm.cube))).sum =
            listSum L (fun tm => tm.weight * tm.cube.ind ℝ z * W⁻¹) := fun L => by
          induction L with
          | nil => simp
          | cons tm ts ih =>
              rw [List.map_cons, Function.comp_apply, List.sum_cons, listSum_cons, ih]
              dsimp only [id_eq, cubeToDT, Cube.ind, Cube.mem]
              have hev := cubeToDTAux_eval z tm.cube.fixed tm.cube.assign
              by_cases hall : (tm.cube.fixed.all fun v => z v == tm.cube.assign v) = true
              · simp only [hev, hall, ↓reduceIte]; ring
              · simp only [hev, hall]; ring
        exact haux J.terms
      rw [hev]
      have hWinv_nn : 0 ≤ W⁻¹ := inv_nonneg.mpr (le_of_lt hWpos)
      refine ⟨fun ht => ?_, fun hf => ?_⟩
      · obtain ⟨hlo, hhi⟩ := (hspec z hz).1 ht
        exact ⟨mul_le_mul_of_nonneg_right hlo hWinv_nn,
          by simpa [one_mul] using mul_le_mul_of_nonneg_right hhi hWinv_nn⟩
      · exact mul_le_mul_of_nonneg_right ((hspec z hz).2 hf) hWinv_nn

/-- **Core Randomized-Tree to `WAPP` Simulation Engine (`GM21` §3.2):**
Given any randomized decision tree `T` solving `f ◦ g^n` with error `≤ ε_T` and a balanced
distribution `(μ, b)` satisfying the Multileaf guarantee for every deterministic tree in
`T.entries`, simulating the accepting `(δ, ε, μ, b)`-noisy leaves compiles directly into
`HasWAPPDepth (f.compose h_gap) (ε_T + δ) (⌊δ · n⌋ · m_gap + n · k)`. -/
theorem randDT_simulate_to_hasWAPPDepth {n m m_gap k : Nat} (hm : 0 < m)
    (hm_gap_pos : 0 < m_gap) (hm_gap_even : Even m_gap) (hk : 1 ≤ k)
    {f : PromiseBool n} {g : PromiseBool m} (μ : BalancedDist g) (b : Bool)
    {δ ε ε_T : ℝ} (hδ0 : 0 ≤ δ) (hεT0 : 0 ≤ ε_T) (h2k : (1 / 2 : ℝ) ^ k ≤ ε)
    (T : RandDT (n * m) Bool)
    (hTerr : ∀ z : Assignment (n * m), (f.compose g).dom z →
      T.eventProb (fun v => v != (f.compose g).val z) z ≤ ε_T)
    (hML : ∀ e ∈ T.entries, ∀ y : Assignment n,
      1 - δ ≤ (prodBalancedDist hm μ y).expect (fun x =>
        multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf e.2 x)))) :
    let h_gap : PromiseBool m_gap := if b then negPromise (gapOr m_gap) else gapOr m_gap
    HasWAPPDepth (f.compose h_gap) (ε_T + δ) (Nat.floor (δ * (n : ℝ)) * m_gap + n * k) := by
  classical
  dsimp only
  let h_gap : PromiseBool m_gap := if b then negPromise (gapOr m_gap) else gapOr m_gap
  let D : Nat := Nat.floor (δ * (n : ℝ)) * m_gap + n * k
  -- For each leaf `ℓ`, if it is accepting (`ℓ.val = true`) and multi-noisy, pick its `Simulation Lemma` junta.
  let leafJunta : Subcube (n * m) Bool → ConicalJunta (n * m_gap) ℝ := fun ℓ =>
    if h : ℓ.val = true ∧ IsMultiNoisy hm δ ε μ b (Cube.ofSubcube ℓ) then
      Classical.choose (simulation_lemma hm hm_gap_pos hm_gap_even hk μ b hδ0 h2k
        (Cube.ofSubcube ℓ) h.2)
    else conicalZero (n * m_gap)
  have hleafJunta_spec : ∀ ℓ : Subcube (n * m) Bool,
      (leafJunta ℓ).width ≤ D ∧
      ∀ x : Assignment (n * m_gap), (∀ i : Fin n, (gapOr m_gap).dom (blockSlice x i)) →
        (leafJunta ℓ).eval x =
          if ℓ.val = true ∧ IsMultiNoisy hm δ ε μ b (Cube.ofSubcube ℓ) then
            subcubeMass ℓ (prodBalancedDist hm μ (fun i => h_gap.val (blockSlice x i)))
          else 0 := fun ℓ => by
    dsimp only [leafJunta]
    by_cases h : ℓ.val = true ∧ IsMultiNoisy hm δ ε μ b (Cube.ofSubcube ℓ)
    · have hs := Classical.choose_spec (simulation_lemma hm hm_gap_pos hm_gap_even hk μ b hδ0 h2k
        (Cube.ofSubcube ℓ) h.2)
      refine ⟨?_, fun x hx => ?_⟩
      · simp [h]; exact hs.1
      · simp [h]; exact hs.2 x hx
    · refine ⟨?_, fun _ _ => ?_⟩
      · simp [h, conicalZero, ConicalJunta.width]
      · simp [h, conicalZero, ConicalJunta.eval]
  let treeJunta : QueryDT (Fin (n * m)) Bool Bool → ConicalJunta (n * m_gap) ℝ := fun t =>
    conicalListSum ((leafList t).map leafJunta)
  have htreeJunta_spec : ∀ t : QueryDT (Fin (n * m)) Bool Bool,
      (treeJunta t).width ≤ D ∧
      ∀ x : Assignment (n * m_gap), (∀ i : Fin n, (gapOr m_gap).dom (blockSlice x i)) →
        let y : Assignment n := fun i => h_gap.val (blockSlice x i)
        (treeJunta t).eval x = (prodBalancedDist hm μ y).expect (fun x' =>
          if (reachedLeaf t x').val = true ∧
              IsMultiNoisy hm δ ε μ b (Cube.ofSubcube (reachedLeaf t x')) then (1 : ℝ) else 0) :=
    fun t => by
      refine ⟨?_, fun x hx => ?_⟩
      · exact (conicalListSum_spec ((leafList t).map leafJunta) D (fun K hK => by
          obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hK; exact (hleafJunta_spec ℓ).1) (fun _ => false)).2
      · dsimp only
        rw [(conicalListSum_spec ((leafList t).map leafJunta) D (fun K hK => by
          obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hK; exact (hleafJunta_spec ℓ).1) x).1,
          leafList_expect_eq t (prodBalancedDist hm μ fun i => h_gap.val (blockSlice x i)) (fun ℓ =>
            if ℓ.val = true ∧ IsMultiNoisy hm δ ε μ b (Cube.ofSubcube ℓ) then (1 : ℝ) else 0),
          List.map_map]
        congr 1
        refine List.map_congr_left fun ℓ _ => ?_
        dsimp only [Function.comp_apply]
        rw [(hleafJunta_spec ℓ).2 x hx]
        split_ifs <;> ring
  let J : ConicalJunta (n * m_gap) ℝ :=
    conicalListSum (T.entries.attach.map fun ⟨e, he⟩ =>
      conicalScale e.1 (T.nonneg e he) (treeJunta e.2))
  have hJ_wid : J.width ≤ D :=
    (conicalListSum_spec _ D (fun K hK => by
      obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp hK
      have hs := (conical_ops_spec (fun _ => false)).2.2.2.2.1 e.1 (T.nonneg e he) (treeJunta e.2)
      exact Nat.le_trans hs.2 (htreeJunta_spec e.2).1) (fun _ => false)).2
  have hJ_eval : ∀ x : Assignment (n * m_gap),
      J.eval x = T.expect fun t => (treeJunta t).eval x := fun x => by
    dsimp only [J]
    rw [(conicalListSum_spec _ D (fun K hK => by
      obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp hK
      have hs := (conical_ops_spec (fun _ => false)).2.2.2.2.1 e.1 (T.nonneg e he) (treeJunta e.2)
      exact Nat.le_trans hs.2 (htreeJunta_spec e.2).1) x).1]
    dsimp only [FinDist.expect]
    rw [List.map_map]
    have haux : ∀ (L : List (ℝ × QueryDT (Fin (n * m)) Bool Bool))
        (hL : ∀ e ∈ L, 0 ≤ e.1),
        (L.attach.map ((fun K : ConicalJunta (n * m_gap) ℝ => K.eval x) ∘
          fun ⟨e, he⟩ => conicalScale e.1 (hL e he) (treeJunta e.2))).sum =
        (L.map fun e => e.1 * (treeJunta e.2).eval x).sum := fun L hL => by
      induction L with
      | nil => simp
      | cons e rest ih =>
          rw [List.attach_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          congr 1
          · exact ((conical_ops_spec x).2.2.2.2.1 e.1 (hL e List.mem_cons_self) (treeJunta e.2)).1
          · rw [List.map_map]
            exact ih fun e' he' => hL e' (List.mem_cons_of_mem e he')
    exact haux T.entries T.nonneg
  refine conicalJunta_to_hasWAPPDepth (add_nonneg hεT0 hδ0) J hJ_wid fun x hx => ?_
  obtain ⟨hxg_raw, hxf⟩ := hx
  have hxg : ∀ i : Fin n, (gapOr m_gap).dom (blockSlice x i) := fun i => by
    have hi := hxg_raw i; cases b <;> simpa [h_gap, negPromise] using hi
  let y : Assignment n := fun i => h_gap.val (blockSlice x i)
  let ν := prodBalancedDist hm μ y
  have htree_bounds : ∀ e ∈ T.entries,
      ν.expect (fun x' => if e.2.eval x' = true then (1 : ℝ) else 0) - δ ≤ (treeJunta e.2).eval x ∧
      (treeJunta e.2).eval x ≤ ν.expect (fun x' => if e.2.eval x' = true then (1 : ℝ) else 0) :=
    fun e he => by
      rw [(htreeJunta_spec e.2).2 x hxg]
      constructor
      · have hml := hML e he y
        have hdiff : ν.expect (fun x' => if e.2.eval x' = true then (1 : ℝ) else 0) -
            ν.expect (fun x' => if (reachedLeaf e.2 x').val = true ∧
                IsMultiNoisy hm δ ε μ b (Cube.ofSubcube (reachedLeaf e.2 x')) then (1 : ℝ) else 0) ≤
            ν.expect (fun x' =>
              1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf e.2 x'))) := by
          dsimp only [InputDist.expect]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun x' _ => ?_
          rw [← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ (ν.nonneg x')
          rw [reachedLeaf_val e.2 x']
          dsimp only [multiNoisyInd]
          by_cases hv : e.2.eval x' = true <;>
            by_cases hmn : IsMultiNoisy hm δ ε μ b (Cube.ofSubcube (reachedLeaf e.2 x')) <;>
            simp [hv, hmn]
        have h1m : ν.expect (fun x' =>
            1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf e.2 x'))) ≤ δ := by
          have hsum1 : ν.expect (fun x' =>
                1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf e.2 x'))) =
              1 - ν.expect (fun x' =>
                multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf e.2 x'))) := by
            dsimp only [InputDist.expect]
            calc ∑ x', ν.prob x' * (1 - multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf e.2 x')))
                = (∑ x', ν.prob x') -
                  (∑ x', ν.prob x' * multiNoisyInd hm δ ε μ b (Cube.ofSubcube (reachedLeaf e.2 x'))) := by
                  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ = 1 - _ := by rw [ν.sum_one]
          linarith
        linarith
      · refine Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left ?_ (ν.nonneg x')
        dsimp only
        rw [reachedLeaf_val e.2 x']
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 h1.1)
        · norm_num
        · exact le_rfl
  have hswap : T.expect (fun t => ν.expect fun x' => if t.eval x' = true then (1 : ℝ) else 0) =
      ν.expect (fun x' => T.eventProb id x') := by
    dsimp only [InputDist.expect, RandDT.eventProb, FinDist.prob]
    rw [T.expect_finset_sum]
    exact Finset.sum_congr rfl fun x' _ => by
      rw [T.expect_const_mul]; rfl
  have hJ_lo : ν.expect (fun x' => T.eventProb id x') - δ ≤ J.eval x := by
    rw [hJ_eval x, ← hswap]
    have h1 : T.expect (fun t => (ν.expect fun x' => if t.eval x' = true then (1 : ℝ) else 0) - δ) ≤
        T.expect (fun t => (treeJunta t).eval x) :=
      T.expect_le_expect fun e he => (htree_bounds e he).1
    have h2 : T.expect (fun t => (ν.expect fun x' => if t.eval x' = true then (1 : ℝ) else 0) - δ) =
        T.expect (fun t => ν.expect fun x' => if t.eval x' = true then (1 : ℝ) else 0) - δ := by
      rw [PNP.BB19ResilientPtrSeparationCore.finDist_expect_sub, T.expect_const]
    linarith
  have hJ_hi : J.eval x ≤ ν.expect (fun x' => T.eventProb id x') := by
    rw [hJ_eval x, ← hswap]
    exact T.expect_le_expect fun e he => (htree_bounds e he).2
  have hdom_supp : ∀ x' : Assignment (n * m), 0 < ν.prob x' →
      (f.compose g).dom x' ∧ (f.compose g).val x' = f.val y := fun x' hpos => by
    have hall := prodBalancedDist_mem_dom hm μ y hpos
    have hval_eq : (fun i : Fin n => g.val (blockSlice x' i)) = y := funext fun i => (hall i).2
    refine ⟨⟨fun i => (hall i).1, ?_⟩, ?_⟩
    · rw [hval_eq]; exact hxf
    · dsimp only [PromiseBool.compose]; rw [hval_eq]
  refine ⟨fun ht => ?_, fun hf => ?_⟩
  · have hT1 : 1 - ε_T ≤ ν.expect (fun x' => T.eventProb id x') := by
      calc 1 - ε_T = ν.expect (fun _ => 1 - ε_T) := by
            dsimp only [InputDist.expect]; rw [← Finset.sum_mul, ν.sum_one, one_mul]
        _ ≤ ν.expect (fun x' => T.eventProb id x') := by
            refine Finset.sum_le_sum fun x' _ => ?_
            rcases eq_or_lt_of_le (ν.nonneg x') with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · obtain ⟨hdom', hval'⟩ := hdom_supp x' hpos
              have herr' := hTerr x' hdom'
              have hcomp : T.eventProb id x' +
                  T.eventProb (fun v => v != (f.compose g).val x') x' = 1 := by
                dsimp only [RandDT.eventProb, FinDist.prob]
                rw [← finDist_expect_add]
                refine Eq.trans (T.expect_congr fun e _ => ?_) (T.expect_const 1)
                rw [hval']
                have hfy : f.val y = true := ht
                rw [hfy]; dsimp only [id_eq]
                by_cases hv : e.2.eval x' = true <;> simp [hv]
              exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hpos)
    have hT_le1 : ν.expect (fun x' => T.eventProb id x') ≤ 1 := by
      calc ν.expect (fun x' => T.eventProb id x')
          ≤ ν.expect (fun _ => 1) :=
            Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (T.prob_bounds _).2 (ν.nonneg x')
        _ = 1 := by dsimp only [InputDist.expect]; simp [ν.sum_one]
    exact ⟨by linarith, le_trans hJ_hi hT_le1⟩
  · have hT0 : ν.expect (fun x' => T.eventProb id x') ≤ ε_T := by
      calc ν.expect (fun x' => T.eventProb id x')
          ≤ ν.expect (fun _ => ε_T) := by
            refine Finset.sum_le_sum fun x' _ => ?_
            rcases eq_or_lt_of_le (ν.nonneg x') with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · obtain ⟨hdom', hval'⟩ := hdom_supp x' hpos
              have herr' := hTerr x' hdom'
              have heq : T.eventProb id x' =
                  T.eventProb (fun v => v != (f.compose g).val x') x' := by
                dsimp only [RandDT.eventProb, FinDist.prob]
                refine T.expect_congr fun e _ => ?_
                rw [hval']
                have hfy : f.val y = false := hf
                rw [hfy]; dsimp only [id_eq]
                by_cases hv : e.2.eval x' = true <;> simp [hv]
              dsimp only
              rw [heq]; exact mul_le_mul_of_nonneg_left herr' (le_of_lt hpos)
        _ = ε_T := by dsimp only [InputDist.expect]; rw [← Finset.sum_mul, ν.sum_one, one_mul]
    linarith

/-- Canonical even `GapOr` inner size `m_gap(n) := 2 * ((Nat.clog 2 n + 1) / 2)`. -/
def evenGapOrDim (n : Nat) : Nat :=
  2 * ((Nat.clog 2 n + 1) / 2)

/-- Properties of `evenGapOrDim n` for `2 ≤ n`: positive, even, `Nat.clog 2 n ≤ m_gap`, and
`m_gap ≤ Nat.log 2 n + 2`. -/
theorem evenGapOrDim_spec {n : Nat} (hn : 2 ≤ n) :
    0 < evenGapOrDim n ∧ Even (evenGapOrDim n) ∧
    Nat.clog 2 n ≤ evenGapOrDim n ∧ evenGapOrDim n ≤ Nat.log 2 n + 2 := by
  have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hclog_le : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    exact Nat.clog_le_iff_le_pow (by decide) |>.mpr (Nat.le_of_lt hlt)
  refine ⟨by dsimp only [evenGapOrDim]; omega, ⟨(Nat.clog 2 n + 1) / 2, by dsimp only [evenGapOrDim]; omega⟩,
    by dsimp only [evenGapOrDim]; omega, by dsimp only [evenGapOrDim]; omega⟩

/-- **`[GM21-E1]` Exponent Slip & `γ^{-1/4}` Repair Contrast:**
1. GM21's original scaling `r = γ^{-1/2}` and `k = (1/4) γ^{-1/2}` yields product
   `γ · r · (4k) = 1` (not `o(1)`!).
2. Repaired scaling `r = γ^{-1/4}` and `k = γ^{-1/4}` yields product
   `γ · (2r + 1) · (4k) ≤ 24 · √γ` for all `0 < γ ≤ 1`. -/
theorem gm21_e1_exponent_repair {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (γ * (γ ^ (-(1 / 2 : ℝ))) * (4 * ((1 / 4 : ℝ) * γ ^ (-(1 / 2 : ℝ)))) = 1) ∧
    (γ * (2 * γ ^ (-(1 / 4 : ℝ)) + 1) * (4 * γ ^ (-(1 / 4 : ℝ))) ≤ 12 * Real.sqrt γ) := by
  constructor
  · have h1 : γ ^ (-(1 / 2 : ℝ)) * γ ^ (-(1 / 2 : ℝ)) = γ ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hγ0]; norm_num
    have h2 : γ * γ ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hγ0)]
    calc γ * γ ^ (-(1 / 2 : ℝ)) * (4 * ((1 / 4 : ℝ) * γ ^ (-(1 / 2 : ℝ))))
        = γ * (γ ^ (-(1 / 2 : ℝ)) * γ ^ (-(1 / 2 : ℝ))) := by ring
      _ = γ * γ ^ (-1 : ℝ) := by rw [h1]
      _ = 1 := h2
  · have hge1 : 1 ≤ γ ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hγ0), one_le_inv₀ (Real.rpow_pos_of_pos hγ0 _)]
      exact Real.rpow_le_one (le_of_lt hγ0) hγ1 (by norm_num)
    have hsq : γ ^ (-(1 / 4 : ℝ)) * γ ^ (-(1 / 4 : ℝ)) = γ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hγ0]; norm_num
    have hsqrt : γ * γ ^ (-(1 / 2 : ℝ)) = Real.sqrt γ := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one γ]
      rw [← Real.rpow_add hγ0]; norm_num
    have hpos : 0 ≤ γ * (4 * γ ^ (-(1 / 4 : ℝ))) :=
      mul_nonneg (le_of_lt hγ0) (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hγ0) _))
    calc γ * (2 * γ ^ (-(1 / 4 : ℝ)) + 1) * (4 * γ ^ (-(1 / 4 : ℝ)))
        = (2 * γ ^ (-(1 / 4 : ℝ)) + 1) * (γ * (4 * γ ^ (-(1 / 4 : ℝ)))) := by ring
      _ ≤ (3 * γ ^ (-(1 / 4 : ℝ))) * (γ * (4 * γ ^ (-(1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = 12 * (γ * (γ ^ (-(1 / 4 : ℝ)) * γ ^ (-(1 / 4 : ℝ)))) := by ring
      _ = 12 * Real.sqrt γ := by rw [hsq, hsqrt]

/-- **Theorem 3 (Explicit Non-Asymptotic Reduction to `GapOr` / `¬GapOr`, `[GM21-E1]`):**
For any `n ≥ 2 ^ 65000`, `f : PromiseBool n`, non-constant `g : PromiseBool m`, and `d : Nat` with
`HasPromiseRandDTDepth (f.compose g) (1/3) d`, if
`(d : ℝ) ≤ ((1 / 72 : ℝ) ^ 42 / (4 * 64 * 41)) * (n : ℝ) * R̄_{1/n}(g)`,
then there exists `b : Bool` such that `HasWAPPDepth (f.compose h_gap) (1/36) D` holds with
`16 * (D : ℝ) < (n : ℝ) * Real.logb 2 (n : ℝ)`. -/
theorem theorem3_explicit_gapOr_reduction {n m d : Nat} (hn : 2 ^ 65000 ≤ n)
    (f : PromiseBool n) {g : PromiseBool m} (hnc : NonConstant g)
    (hdt : HasPromiseRandDTDepth (f.compose g) (1 / 3) d)
    (hd_le : (d : ℝ) ≤ ((1 / 72 : ℝ) ^ 42 / (4 * 64 * 41)) * (n : ℝ) *
      promiseExpQueryCost g (1 / (n : ℝ))) :
    ∃ (b : Bool) (D : Nat),
      let h_gap : PromiseBool (evenGapOrDim n) :=
        if b then negPromise (gapOr (evenGapOrDim n)) else gapOr (evenGapOrDim n)
      HasWAPPDepth (f.compose h_gap) (1 / 36) D ∧
      16 * (D : ℝ) < (n : ℝ) * Real.logb 2 (n : ℝ) := by
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  have hn_ge2 : 2 ≤ n := by
    have hpow : ∀ e : Nat, 1 ≤ e → 2 ≤ 2 ^ e := fun e he => by
      have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) he
      rwa [Nat.pow_one] at h1
    exact le_trans (hpow 65000 (by decide)) hn
  let L : Nat := Nat.log 2 n
  have hL_ge : 65000 ≤ L := by
    have haux : ∀ e : Nat, 2 ^ e ≤ n → e ≤ Nat.log 2 n := fun e he => by
      have hlog := Nat.log_mono_right (b := 2) he
      rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
    exact haux 65000 hn
  let k0 : Nat := L / 32
  have hk0_ge : 2031 ≤ k0 := by dsimp only [k0]; omega
  let ε : ℝ := (1 / 2 : ℝ) ^ k0
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε16 : ε ≤ 1 / 16 := by
    dsimp only [ε]
    calc (1 / 2 : ℝ) ^ k0 ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have hε_δ288 : ε ≤ (1 / 72 : ℝ) ^ 288 := by
    dsimp only [ε]
    have h72 : (72 : ℝ) ^ 288 ≤ (2 : ℝ) ^ k0 := by
      calc (72 : ℝ) ^ 288 ≤ ((2 : ℝ) ^ 7) ^ 288 :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) 288
        _ = (2 : ℝ) ^ 2016 := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ k0 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div_pow, one_div_pow, one_div, one_div]
    exact inv_anti₀ (by positivity) h72
  have hε64_le : ε ^ 64 ≤ 1 / (n : ℝ) := by
    dsimp only [ε]
    rw [← pow_mul, one_div_pow]
    have hexp : L + 1 ≤ k0 * 64 := by dsimp only [k0]; omega
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (k0 * 64) := by
      have h1 : n ≤ 2 ^ (k0 * 64) := le_trans (Nat.le_of_lt hn_lt)
        (Nat.pow_le_pow_right (by decide) hexp)
      exact_mod_cast h1
    rw [one_div, one_div]
    exact inv_anti₀ (Nat.cast_pos.mpr hn_pos) hn_le
  have hR_le : promiseExpQueryCost g (1 / (n : ℝ)) ≤ (4 * 64 : ℝ) * promiseExpQueryCost g ε := by
    have h1 := promiseExpQueryCost_antitone g (pow_nonneg (le_of_lt hε0) 64) hε64_le
    have h2 := (claim7_promiseExpQueryCost g (k := 64) (by decide) (le_of_lt hε0) hε16).2
    push_cast at h2
    exact le_trans h1 h2
  -- Amplify `T` `41` times (`err ≤ 1/72`).
  have h41 := promise_majority_amplify_41_seventy_second hdt
  obtain ⟨T41, hT41_dep, hT41_err⟩ := (hasPromiseRandDTDepth_iff (f.compose g) (1 / 72) (41 * d)
    (by norm_num)).mp h41
  obtain ⟨μ, b, hML⟩ := multileaf_lemma hn_pos hnc (by norm_num : (0 : ℝ) < 1 / 72)
    (by norm_num : (1 / 72 : ℝ) ≤ 1 / 2) hε0 hε_δ288
  have h41_depth_le : ((41 * d : Nat) : ℝ) ≤ (1 / 72 : ℝ) ^ 42 * (n : ℝ) * promiseExpQueryCost g ε := by
    have h1 : ((41 * d : Nat) : ℝ) = 41 * (d : ℝ) := by push_cast; ring
    rw [h1]
    have hmul : 41 * (d : ℝ) ≤
        ((1 / 72 : ℝ) ^ 42 / (4 * 64)) * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 41)
      linarith
    have h2 : ((1 / 72 : ℝ) ^ 42 / (4 * 64)) * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ)) ≤
        (1 / 72 : ℝ) ^ 42 * (n : ℝ) * promiseExpQueryCost g ε := by
      have hc_nn : 0 ≤ ((1 / 72 : ℝ) ^ 42 / (4 * 64)) * (n : ℝ) := by positivity
      have hm := mul_le_mul_of_nonneg_left hR_le hc_nn
      linarith
    exact le_trans hmul h2
  obtain ⟨hmg_pos, hmg_even, _, hmg_le⟩ := evenGapOrDim_spec hn_ge2
  have hwapp := randDT_simulate_to_hasWAPPDepth hnc.pos_dim hmg_pos hmg_even (by omega : 1 ≤ k0)
    μ b (by norm_num : (0 : ℝ) ≤ 1 / 72) (by norm_num : (0 : ℝ) ≤ 1 / 72) le_rfl
    T41 hT41_err fun e he y =>
      hML e.2 (le_trans (Nat.cast_le.mpr (Nat.le_trans (T41.dtDepth_le_depth e he) hT41_dep))
        h41_depth_le) y
  have hsum_err : (1 / 72 : ℝ) + 1 / 72 = 1 / 36 := by norm_num
  rw [hsum_err] at hwapp
  refine ⟨b, Nat.floor ((1 / 72 : ℝ) * (n : ℝ)) * evenGapOrDim n + n * k0, hwapp, ?_⟩
  have hD_le : ((Nat.floor ((1 / 72 : ℝ) * (n : ℝ)) * evenGapOrDim n + n * k0 : Nat) : ℝ) ≤
      (n : ℝ) * ((1 / 72 : ℝ) * ((L : ℝ) + 2) + (L : ℝ) / 32) := by
    push_cast
    have hfl : (Nat.floor ((1 / 72 : ℝ) * (n : ℝ)) : ℝ) ≤ (1 / 72 : ℝ) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hmg_r : (evenGapOrDim n : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast hmg_le
    have hk0_r : (k0 : ℝ) ≤ (L : ℝ) / 32 := by
      have : 32 * k0 ≤ L := Nat.mul_div_le L 32
      have hcast : 32 * (k0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    have h1 : (Nat.floor ((1 / 72 : ℝ) * (n : ℝ)) : ℝ) * (evenGapOrDim n : ℝ) ≤
        ((1 / 72 : ℝ) * (n : ℝ)) * ((L : ℝ) + 2) :=
      mul_le_mul hfl hmg_r (Nat.cast_nonneg _) (by positivity)
    have h2 : (n : ℝ) * (k0 : ℝ) ≤ (n : ℝ) * ((L : ℝ) / 32) :=
      mul_le_mul_of_nonneg_left hk0_r (Nat.cast_nonneg _)
    linarith
  have hL_le_logb : (L : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h2pow : (2 : ℝ) ^ L ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have h16_lt : 16 * ((1 / 72 : ℝ) * ((L : ℝ) + 2) + (L : ℝ) / 32) < (L : ℝ) := by
    have hLr : (65000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    linarith
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1 : 16 * ((Nat.floor ((1 / 72 : ℝ) * (n : ℝ)) * evenGapOrDim n + n * k0 : Nat) : ℝ) <
      (n : ℝ) * (L : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left h16_lt hn_pos_r
    linarith
  have h2 : (n : ℝ) * (L : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) :=
    mul_le_mul_of_nonneg_left hL_le_logb (le_of_lt hn_pos_r)
  linarith

/-- **Theorem 3 (Repaired Asymptotic `γ^{-1/4}` Reduction to `GapOr`, `[GM21-E1]`):**
For any target `WAPP` error `ε₀ > 0` and degree slope `c_lb > 0`, there exist an explicit constant
`c₀ > 0` and threshold `N₀ : Nat` such that for every `n ≥ N₀`, every `f : PromiseBool n` whose
compositions `f ◦ h^n` require `WAPP_{ε₀}` depth `≥ c_lb · n · log₂ n` for both
`h ∈ {gapOr (evenGapOrDim n), negPromise (gapOr (evenGapOrDim n))}`, and every partial function
`g : PromiseBool m`, every `1/3`-error randomized decision tree computing `f ◦ g^n` has depth
`d ≥ c₀ · n · R̄_{1/n}(g)`. -/
theorem theorem3_asymptotic_gapOr_reduction {ε₀ c_lb : ℝ} (hε₀ : 0 < ε₀) (hc_lb : 0 < c_lb) :
    ∃ (c₀ : ℝ) (N₀ : Nat), 0 < c₀ ∧
      ∀ {n m d : Nat} (_hn : N₀ ≤ n) (f : PromiseBool n) (g : PromiseBool m),
        (∀ (b : Bool) (D : Nat),
          let h_gap : PromiseBool (evenGapOrDim n) :=
            if b then negPromise (gapOr (evenGapOrDim n)) else gapOr (evenGapOrDim n)
          HasWAPPDepth (f.compose h_gap) ε₀ D → c_lb * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (D : ℝ)) →
        HasPromiseRandDTDepth (f.compose g) (1 / 3) d →
        c₀ * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ)) ≤ (d : ℝ) := by
  -- Choose `δ = min(1/2, ε₀/2, c_lb/4)`, `r_half` via `(8/9)^r_half ≤ ε₀/2`, and `k_amp` with
  -- `4 / k_amp ≤ c_lb / 2` (equivalently `γ^{-1/4}` scaling when `c_lb, ε₀` shrink with `γ`).
  let δ : ℝ := min (1 / 2) (min (ε₀ / 2) (c_lb / 4))
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_ε : δ ≤ ε₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_c : δ ≤ c_lb / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨r_half, hr_half⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < ε₀ / 2)
    (by norm_num : (8 / 9 : ℝ) < 1)
  let k_div : Nat := Nat.ceil (4 / c_lb) + 1
  have hk_div_pos : 0 < k_div := Nat.succ_pos _
  let k_amp : Nat := 2 * k_div
  have hk_amp_ge1 : 1 ≤ k_amp := by dsimp only [k_amp]; omega
  -- Choose `K_min` large enough that `2^{-K_min} ≤ min(1/16, δ^{288})`.
  obtain ⟨K_min, hK_min⟩ := exists_pow_lt_of_lt_one
    (lt_min (by norm_num : (0 : ℝ) < 1 / 16) (pow_pos hδ0 288))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let L_min : Nat := max (max (k_div * (K_min + 1)) (2 * k_div)) (Nat.ceil (8 / c_lb) + 4)
  let N₀ : Nat := 2 ^ L_min
  let c₀ : ℝ := δ ^ 42 / ((4 * (k_amp : ℝ)) * ((2 * r_half + 1 : Nat) : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨c₀, N₀, hc₀_pos, fun {n m d} hn f g hWappLB hdt => ?_⟩
  by_cases hnc : NonConstant g
  · by_contra hlt
    have hd_lt : (d : ℝ) < c₀ * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ)) := lt_of_not_ge hlt
    have hL_min_ge4 : 4 ≤ L_min := le_trans (by omega) (le_max_right _ _)
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
    have hn_ge2 : 2 ≤ n := by
      have h2 : 2 ^ 1 ≤ 2 ^ L_min := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let L : Nat := Nat.log 2 n
    have hL_ge : L_min ≤ L := by
      have hlog := Nat.log_mono_right (b := 2) hn
      rw [Nat.log_pow (by decide : 1 < 2)] at hlog
      exact hlog
    let k0 : Nat := L / k_div
    have hk0_ge : K_min + 1 ≤ k0 := by
      have h1 : k_div * (K_min + 1) ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
      exact (Nat.le_div_iff_mul_le hk_div_pos).mpr (by rw [Nat.mul_comm]; exact h1)
    let ε : ℝ := (1 / 2 : ℝ) ^ k0
    have hε0 : 0 < ε := by dsimp only [ε]; positivity
    have hε_le_K : ε ≤ (1 / 2 : ℝ) ^ K_min :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hε16 : ε ≤ 1 / 16 := le_trans hε_le_K (le_of_lt (lt_of_lt_of_le hK_min (min_le_left _ _)))
    have hε_δ288 : ε ≤ δ ^ 288 :=
      le_trans hε_le_K (le_of_lt (lt_of_lt_of_le hK_min (min_le_right _ _)))
    have hε_amp : ε ^ k_amp ≤ 1 / (n : ℝ) := by
      dsimp only [ε]
      rw [← pow_mul, one_div_pow]
      have hrem : L < k0 * k_div + k_div := by
        have hdiv := Nat.div_add_mod L k_div
        have hmod := Nat.mod_lt L hk_div_pos
        have hcomm : k0 * k_div = k_div * k0 := Nat.mul_comm k0 k_div
        dsimp only [k0] at hcomm ⊢; omega
      have h2k : 2 * k_div ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
      have hk0_ge1 : 1 ≤ k0 := (Nat.le_div_iff_mul_le hk_div_pos).mpr (by omega)
      have hkdiv_le : k_div ≤ k0 * k_div := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right k_div hk0_ge1
      have hexp : L + 1 ≤ k0 * k_amp := by
        have hmul : k0 * k_amp = k0 * k_div + k0 * k_div := by
          dsimp only [k_amp]; ring
        omega
      have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (k0 * k_amp) := by
        exact_mod_cast le_trans (Nat.le_of_lt hn_lt) (Nat.pow_le_pow_right (by decide) hexp)
      rw [one_div, one_div]; exact inv_anti₀ (Nat.cast_pos.mpr hn_pos) hn_le
    have hR_le : promiseExpQueryCost g (1 / (n : ℝ)) ≤
        (4 * (k_amp : ℝ)) * promiseExpQueryCost g ε :=
      le_trans (promiseExpQueryCost_antitone g (pow_nonneg (le_of_lt hε0) k_amp) hε_amp)
        (claim7_promiseExpQueryCost g hk_amp_ge1 (le_of_lt hε0) hε16).2
    -- Amplify `T` `(2 * r_half + 1)` times via `BGKW20NoisyQueryCore.randDT_rel_promise_majority_amplify`.
    have hamp := PNP.BGKW20NoisyQueryCore.randDT_rel_promise_majority_amplify
      (f.compose g).promiseRel_dichotomy (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1 / 2) hdt r_half
    have hbase : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r_half ≤ ε₀ / 2 := by
      have : 4 * (1 / 3 : ℝ) * (1 - 1 / 3) = 8 / 9 := by norm_num
      rw [this]; exact le_of_lt hr_half
    obtain ⟨Tamp, hTamp_dep, hTamp_err⟩ := (hasPromiseRandDTDepth_iff (f.compose g)
      ((4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r_half) ((2 * r_half + 1) * d) (by positivity)).mp hamp
    obtain ⟨μ, b, hML⟩ := multileaf_lemma hn_pos hnc hδ0 hδ_half hε0 hε_δ288
    have hamp_dep_le : (((2 * r_half + 1) * d : Nat) : ℝ) ≤
        δ ^ 42 * (n : ℝ) * promiseExpQueryCost g ε := by
      have hcast : (((2 * r_half + 1) * d : Nat) : ℝ) = ((2 * r_half + 1 : Nat) : ℝ) * (d : ℝ) := by
        push_cast; ring
      rw [hcast]
      have h2r_pos : (0 : ℝ) < ((2 * r_half + 1 : Nat) : ℝ) := by positivity
      have h1 : ((2 * r_half + 1 : Nat) : ℝ) * (d : ℝ) ≤
          (δ ^ 42 / (4 * (k_amp : ℝ))) * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left (le_of_lt hd_lt) (le_of_lt h2r_pos)
        have hcancel : ((2 * r_half + 1 : Nat) : ℝ) *
            (c₀ * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ))) =
            (δ ^ 42 / (4 * (k_amp : ℝ))) * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ)) := by
          dsimp only [c₀]
          have hne1 : ((2 * r_half + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt h2r_pos
          have hne2 : (4 * (k_amp : ℝ)) ≠ 0 := by positivity
          field_simp [hne1, hne2]
        linarith
      have h2 : (δ ^ 42 / (4 * (k_amp : ℝ))) * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ)) ≤
          δ ^ 42 * (n : ℝ) * promiseExpQueryCost g ε := by
        have hm := mul_le_mul_of_nonneg_left hR_le
          (by positivity : 0 ≤ (δ ^ 42 / (4 * (k_amp : ℝ))) * (n : ℝ))
        have hcancel : (δ ^ 42 / (4 * (k_amp : ℝ))) * (n : ℝ) *
            ((4 * (k_amp : ℝ)) * promiseExpQueryCost g ε) =
            δ ^ 42 * (n : ℝ) * promiseExpQueryCost g ε := by
          have hne2 : (4 * (k_amp : ℝ)) ≠ 0 := by positivity
          field_simp [hne2]
        linarith
      exact le_trans h1 h2
    obtain ⟨hmg_pos, hmg_even, _, hmg_le⟩ := evenGapOrDim_spec hn_ge2
    have hwapp_raw := randDT_simulate_to_hasWAPPDepth hnc.pos_dim hmg_pos hmg_even
      (by omega : 1 ≤ k0) μ b (le_of_lt hδ0) (by positivity) le_rfl Tamp hTamp_err fun e he y =>
        hML e.2 (le_trans (Nat.cast_le.mpr (Nat.le_trans (Tamp.dtDepth_le_depth e he) hTamp_dep))
          hamp_dep_le) y
    -- Relax WAPP error `(8/9)^r_half + δ ≤ ε₀`.
    have hwapp : HasWAPPDepth
        (f.compose (if b then negPromise (gapOr (evenGapOrDim n)) else gapOr (evenGapOrDim n)))
        ε₀ (Nat.floor (δ * (n : ℝ)) * evenGapOrDim n + n * k0) := by
      obtain ⟨Tw, tw, hTd, htw, hTspec⟩ := hwapp_raw
      refine ⟨Tw, tw, hTd, htw, fun z hz => ?_⟩
      obtain ⟨h1, h0⟩ := hTspec z hz
      have herr_le : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r_half + δ ≤ ε₀ := by linarith
      refine ⟨fun ht => ⟨?_, (h1 ht).2⟩, fun hf => ?_⟩
      · have hlo := (h1 ht).1
        have := mul_le_mul_of_nonneg_right (by linarith : 1 - ε₀ ≤
          1 - ((4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r_half + δ)) (le_of_lt htw)
        linarith
      · exact le_trans (h0 hf) (mul_le_mul_of_nonneg_right herr_le (le_of_lt htw))
    have hlb := hWappLB b (Nat.floor (δ * (n : ℝ)) * evenGapOrDim n + n * k0) hwapp
    have hL_le_logb : (L : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h2pow : (2 : ℝ) ^ L ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hD_lt : ((Nat.floor (δ * (n : ℝ)) * evenGapOrDim n + n * k0 : Nat) : ℝ) <
        c_lb * (n : ℝ) * (L : ℝ) := by
      push_cast
      have hfl : (Nat.floor (δ * (n : ℝ)) : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
      have hmg_r : (evenGapOrDim n : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast hmg_le
      have hk_div_r : 4 / c_lb < (k_div : ℝ) := by
        dsimp only [k_div]; push_cast; linarith [Nat.le_ceil (4 / c_lb)]
      have hk0_r : (k0 : ℝ) ≤ (L : ℝ) / (k_div : ℝ) := by
        have h1 : k0 * k_div ≤ L := Nat.div_mul_le_self L k_div
        have h2 : (k0 : ℝ) * (k_div : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
        exact (le_div_iff₀ (Nat.cast_pos.mpr hk_div_pos)).mpr h2
      have hk0_lt : (k0 : ℝ) ≤ (c_lb / 4) * (L : ℝ) := by
        have h1 : 1 / (k_div : ℝ) ≤ c_lb / 4 := by
          have hpos_kd : (0 : ℝ) < (k_div : ℝ) := Nat.cast_pos.mpr hk_div_pos
          rw [div_le_div_iff₀ hpos_kd (by norm_num : (0 : ℝ) < 4), one_mul]
          have := (div_lt_iff₀ hc_lb).mp hk_div_r
          linarith
        calc (k0 : ℝ) ≤ (L : ℝ) * (1 / (k_div : ℝ)) := by simpa [div_eq_mul_inv] using hk0_r
          _ ≤ (L : ℝ) * (c_lb / 4) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)
          _ = (c_lb / 4) * (L : ℝ) := by ring
      have h8c : 8 / c_lb < (L : ℝ) := by
        have h1 : Nat.ceil (8 / c_lb) + 4 ≤ L := le_trans (le_max_right _ _) hL_ge
        have h2 : (Nat.ceil (8 / c_lb) : ℝ) + 4 ≤ (L : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil (8 / c_lb)]
      have h2δ : 2 * δ < (c_lb / 4) * (L : ℝ) := by
        have h1 : 8 < (L : ℝ) * c_lb := (div_lt_iff₀ hc_lb).mp h8c
        have h2 : 2 * δ ≤ c_lb / 2 := by linarith
        have hL_ge4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_trans hL_min_ge4 hL_ge
        nlinarith
      have hslope : δ * ((L : ℝ) + 2) + (k0 : ℝ) < c_lb * (L : ℝ) := by
        have hδL : δ * (L : ℝ) ≤ (c_lb / 4) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hδ_c (Nat.cast_nonneg L)
        linarith
      have h1 : (Nat.floor (δ * (n : ℝ)) : ℝ) * (evenGapOrDim n : ℝ) ≤
          (δ * (n : ℝ)) * ((L : ℝ) + 2) :=
        mul_le_mul hfl hmg_r (Nat.cast_nonneg _) (by positivity)
      have hmul := mul_lt_mul_of_pos_left hslope (Nat.cast_pos.mpr hn_pos)
      linarith
    have hlb2 : c_lb * (n : ℝ) * (L : ℝ) ≤ c_lb * (n : ℝ) * Real.logb 2 (n : ℝ) :=
      mul_le_mul_of_nonneg_left hL_le_logb (by positivity)
    linarith
  · -- Constant `g`: `R̄_{1/n}(g) = 0`, so the lower bound `0 ≤ d` holds trivially!
    have hR0 : promiseExpQueryCost g (1 / (n : ℝ)) = 0 :=
      promiseExpQueryCost_eq_zero_of_not_nonConstant (by positivity) hnc
    rw [hR0, mul_zero]
    exact Nat.cast_nonneg d

end PNP.GM21MultileafAndSimulationCore
