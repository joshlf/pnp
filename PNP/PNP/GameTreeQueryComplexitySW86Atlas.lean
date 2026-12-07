/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SW86GameTreeLowerBoundTheorem
import PNP.DeterministicQueryLiftingCore
import PNP.CriticalBlockSensitivityCore
import PNP.GPWQueryToCommLiftingTheorem

/-!
# Saks–Wigderson (1986) Game-Tree Query Complexity: Four-Pillar Capstone Atlas

This capstone unites the formalization of Michael Saks and Avi Wigderson, *Probabilistic Boolean
decision trees and the complexity of evaluating game trees* (*27th IEEE FOCS*, 1986, pp. 29–38,
`doi:10.1109/SFCS.1986.44`), Marc Snir (*Theor. Comput. Sci.* 37:107–126, 1985), and Miklos Santha
(*SIAM J. Comput.* 24(1):165–173, 1995, `doi:10.1002/rsa.3240060108`) developed across
`PNP.SW86GameTreeDecisionCore`, `PNP.SW86RandomizedAlphaBetaUBCore`, and
`PNP.SW86GameTreeLowerBoundTheorem`, and bridges it directly to published query-complexity and
query-to-communication lifting modules in this repository:

1. **Pillar 1 (`GameTreeAndYaoMinimax`):** Uniform binary `NAND_h`, alternating `AND`–`OR`
   De Morgan equivalence (`andOrEval d = nandEval (2 * d)`), general `k`-ary `NAND`
   specialization (`k = 2`), unconditional adversary proof of deterministic optimality
   `D(NAND_h) = 2 ^ h`, and Yao's minimax principle (zero-error, lossless paired-distribution
   bounded-error, and Markov bounded-error forms).
2. **Pillar 2 (`RandomizedAlphaBetaUB`):** The Saks–Wigderson branching constant
   `α = (1 + √33) / 4`, Snir's depth-2 factor `α ^ 2 = (17 + √33) / 8`, exact Binet closed forms
   for the coupled recurrence `(A_h, B_h)`, the randomized alpha–beta algorithm `randEval h`, its
   exact zero-error upper bound `R_0(NAND_h) ≤ A_h ≤ (2 / α) α^h`, and the unconditional
   polynomial separation `R_0(NAND_h) ≪ D(NAND_h)`.
3. **Pillar 3 (`MatchingZeroAndBoundedErrorLB`):** Saks–Wigderson's reluctant distributions
   `D_h^0, D_h^1`, the bottom-up pointwise coupling lemma, exact matching zero-error optimality
   `(randEval h).worstExpCost = swCost0 h` (zero constant gap for every `h`), and Santha's
   bounded-error lower bound `R_ε(NAND_h) ≥ (1 - 2 * ε) * swCost0 h ≥ (1 - 2 * ε) * α^h`.
4. **Pillar 4 (`PublishedQueryLiftingBridges`):**
   - Exact round-trip translation `detTreeToQueryDT` / `queryDTToDetTree` with
     `PNP.DeterministicQueryLiftingCore.QueryDT`, proving `HasDTDepth (nandEval h) d ↔ 2 ^ h ≤ d`.
   - Critical block sensitivity bridge to `PNP.CriticalBlockSensitivityCore`, constructing explicit
     disjoint sensitive-block witnesses proving `CbsGe (nandRel h) (2 ^ ((h + 1) / 2))` and
     `2 ^ ((h + 1) / 2) ≤ cbs (nandRel h)` (giving the three-way scale hierarchy
     `2 ^ d ≤ cbs(NAND_{2d})`, `R_0(NAND_{2d}) = Θ(((17 + √33)/8)^d)`, `D(NAND_{2d}) = 4 ^ d`).
   - Deterministic query-to-communication lifting bridge to
     `PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_bool_fn_tight`, proving
     `D^{cc}(NAND_h ∘ Ind_{M^5}^{2^h}) = Θ(2 ^ h · log M)` unconditionally.

## Scope Notes

- All randomized algorithms are modeled as finitely supported probability distributions over finite
  deterministic Boolean decision trees (`RandTree n`).
- The exact matching lower bound and Santha bounded-error extension are proved for uniform binary
  `NAND` trees (equivalently uniform binary alternating `AND`–`OR` trees at even depth `2d`).
  General `k`-ary `NAND` trees are defined in `PNP.SW86GameTreeDecisionCore`, while the `k ≥ 3`
  branching-factor recurrence is not generalized beyond `k = 2`.

## References

- Michael Saks and Avi Wigderson (1986), *Probabilistic Boolean decision trees and the complexity
  of evaluating game trees*, 27th IEEE FOCS, pp. 29–38, `doi:10.1109/SFCS.1986.44`.
- Marc Snir (1985), *Lower bounds on probabilistic linear decision trees*, Theor. Comput. Sci.
  37:107–126.
- Miklos Santha (1995), *On the Monte Carlo Boolean decision tree complexity of read-once
  formulae*, Random Struct. Alg. 6(1):75–87, `doi:10.1002/rsa.3240060108`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, 56th IEEE FOCS, pp. 1077–1088; SIAM J. Comput. 47(6):2435–2459.
-/

namespace PNP.GameTreeQueryComplexitySW86Atlas

open Finset
open PNP.SW86GameTreeDecisionCore
open PNP.SW86RandomizedAlphaBetaUBCore
open PNP.SW86GameTreeLowerBoundTheorem
open PNP.DeterministicQueryLiftingCore
open PNP.CriticalBlockSensitivityCore
open PNP.GPWQueryToCommLiftingTheorem

/-! ## Section 1: Exact Bridge to `PNP.DeterministicQueryLiftingCore.QueryDT` -/

/-- Translate a `DetTree n` into the published `PNP.DeterministicQueryLiftingCore.QueryDT n Bool`. -/
def detTreeToQueryDT {n : ℕ} : DetTree n → QueryDT n Bool
  | .leaf v => .leaf v
  | .query i lo hi => .branch i (fun b => if b then detTreeToQueryDT hi else detTreeToQueryDT lo)

/-- Translate a published `QueryDT n Bool` back into `DetTree n`. -/
def queryDTToDetTree {n : ℕ} : QueryDT n Bool → DetTree n
  | .leaf v => .leaf v
  | .branch i k => .query i (queryDTToDetTree (k false)) (queryDTToDetTree (k true))

/-- `detTreeToQueryDT` preserves evaluation on every Boolean assignment. -/
theorem detTreeToQueryDT_eval {n : ℕ} :
    ∀ (t : DetTree n) (x : Assignment n), (detTreeToQueryDT t).eval x = t.eval x
  | .leaf _, _ => rfl
  | .query i lo hi, x => by
    simp only [detTreeToQueryDT, PNP.QueryTFNP.QueryDT.eval, DetTree.eval]
    cases hx : x i
    · simp [detTreeToQueryDT_eval lo x]
    · simp [detTreeToQueryDT_eval hi x]

/-- `queryDTToDetTree` preserves evaluation on every Boolean assignment. -/
theorem queryDTToDetTree_eval {n : ℕ} :
    ∀ (t : QueryDT n Bool) (x : Assignment n), (queryDTToDetTree t).eval x = t.eval x
  | .leaf _, _ => rfl
  | .branch i k, x => by
    simp only [queryDTToDetTree, PNP.QueryTFNP.QueryDT.eval, DetTree.eval]
    cases hx : x i
    · simp [queryDTToDetTree_eval (k false) x]
    · simp [queryDTToDetTree_eval (k true) x]

/-- `detTreeToQueryDT` preserves exact syntactic depth (`dtDepth (detTreeToQueryDT t) = t.depth`). -/
theorem detTreeToQueryDT_depth {n : ℕ} :
    ∀ t : DetTree n, dtDepth (detTreeToQueryDT t) = t.depth
  | .leaf _ => rfl
  | .query _ lo hi => by
    simp only [detTreeToQueryDT, dtDepth, DetTree.depth, Bool.false_eq_true, ↓reduceIte,
      detTreeToQueryDT_depth lo, detTreeToQueryDT_depth hi]
    omega

/-- `queryDTToDetTree` preserves exact syntactic depth (`(queryDTToDetTree t).depth = dtDepth t`). -/
theorem queryDTToDetTree_depth {n : ℕ} :
    ∀ t : QueryDT n Bool, (queryDTToDetTree t).depth = dtDepth t
  | .leaf _ => rfl
  | .branch _ k => by
    simp only [queryDTToDetTree, dtDepth, DetTree.depth,
      queryDTToDetTree_depth (k false), queryDTToDetTree_depth (k true)]
    omega

/-- **Published Deterministic Query Depth Characterization (`D^{dt}(NAND_h) = 2 ^ h`):**
In the published `PNP.DeterministicQueryLiftingCore.HasDTDepth` model, `nandEval h` has a
deterministic decision tree of depth at most `d` if and only if `2 ^ h ≤ d`. -/
theorem hasDTDepth_nandEval_iff (h d : ℕ) :
    HasDTDepth (nandEval h) d ↔ 2 ^ h ≤ d := by
  constructor
  · rintro ⟨t, htdepth, hcomp⟩
    have hdet : (queryDTToDetTree t).Computes (nandEval h) := fun x => by
      rw [queryDTToDetTree_eval, hcomp x]
    have hlb := ((det_nand_tree_eq_leaves h).1 (queryDTToDetTree t) hdet).2.2
    rw [queryDTToDetTree_depth] at hlb
    exact hlb.trans htdepth
  · intro hle
    refine ⟨detTreeToQueryDT (DetTree.fullDetTree (nandEval h)), ?_, ?_⟩
    · rw [detTreeToQueryDT_depth, DetTree.fullDetTree_depth]
      exact hle
    · intro x
      rw [detTreeToQueryDT_eval, DetTree.fullDetTree_computes]

/-! ## Section 2: Critical Block Sensitivity Bridge (`PNP.CriticalBlockSensitivityCore`) -/

/-- Functional search relation associated with `nandEval h`. -/
def nandRel (h : ℕ) : Assignment (2 ^ h) → Bool → Prop :=
  fun x out => out = nandEval h x

/-- Every input `x` is critical for the functional search problem `nandRel h`. -/
theorem nandRel_isCritical (h : ℕ) (x : Assignment (2 ^ h)) :
    IsCritical (nandRel h) x :=
  ⟨nandEval h x, rfl, fun _ h' => h'⟩

/-- `nandRel h` is total. -/
theorem nandRel_isTotal (h : ℕ) : IsTotal (nandRel h) :=
  fun x => ⟨nandEval h x, rfl⟩

/-- Map a leaf block on `2 ^ h` variables into the left half of `2 ^ (h + 1)` variables. -/
def mapLeftBlock {h : ℕ} (B : Finset (Fin (2 ^ h))) : Finset (Fin (2 ^ (h + 1))) :=
  B.image leftIdx

/-- Map a leaf block on `2 ^ h` variables into the right half of `2 ^ (h + 1)` variables. -/
def mapRightBlock {h : ℕ} (B : Finset (Fin (2 ^ h))) : Finset (Fin (2 ^ (h + 1))) :=
  B.image rightIdx

/-- Pointwise value of `combineHalves` at a left index. -/
@[simp] theorem combineHalves_leftIdx {h : ℕ} (xL xR : Assignment (2 ^ h)) (i : Fin (2 ^ h)) :
    combineHalves xL xR (leftIdx i) = xL i :=
  congrFun (leftHalf_combineHalves xL xR) i

/-- Pointwise value of `combineHalves` at a right index. -/
@[simp] theorem combineHalves_rightIdx {h : ℕ} (xL xR : Assignment (2 ^ h)) (i : Fin (2 ^ h)) :
    combineHalves xL xR (rightIdx i) = xR i :=
  congrFun (rightHalf_combineHalves xL xR) i

/-- Left-half projection of `flipBlock` on a left-mapped block equals `flipBlock` on the left half. -/
theorem leftHalf_flipBlock_mapLeft {h : ℕ} (xL xR : Assignment (2 ^ h))
    (B : Finset (Fin (2 ^ h))) :
    leftHalf (flipBlock (combineHalves xL xR) (mapLeftBlock B)) = flipBlock xL B := by
  funext i
  by_cases hi : i ∈ B
  · have hmem : leftIdx i ∈ mapLeftBlock B := Finset.mem_image_of_mem leftIdx hi
    simp [leftHalf, flipBlock, hi, hmem]
  · have hnot : leftIdx i ∉ mapLeftBlock B := by
      simp only [mapLeftBlock, Finset.mem_image, not_exists, not_and]
      intro j hj heq
      exact hi (leftIdx_injective heq ▸ hj)
    simp [leftHalf, flipBlock, hi, hnot]

/-- Right-half projection of `flipBlock` on a left-mapped block is unchanged. -/
theorem rightHalf_flipBlock_mapLeft {h : ℕ} (xL xR : Assignment (2 ^ h))
    (B : Finset (Fin (2 ^ h))) :
    rightHalf (flipBlock (combineHalves xL xR) (mapLeftBlock B)) = xR := by
  funext i
  have hnot : rightIdx i ∉ mapLeftBlock B := by
    simp only [mapLeftBlock, Finset.mem_image, not_exists, not_and]
    intro j _ heq
    exact leftIdx_ne_rightIdx j i heq
  simp [rightHalf, flipBlock, hnot]

/-- Left-half projection of `flipBlock` on a right-mapped block is unchanged. -/
theorem leftHalf_flipBlock_mapRight {h : ℕ} (xL xR : Assignment (2 ^ h))
    (B : Finset (Fin (2 ^ h))) :
    leftHalf (flipBlock (combineHalves xL xR) (mapRightBlock B)) = xL := by
  funext i
  have hnot : leftIdx i ∉ mapRightBlock B := by
    simp only [mapRightBlock, Finset.mem_image, not_exists, not_and]
    intro j _ heq
    exact leftIdx_ne_rightIdx i j heq.symm
  simp [leftHalf, flipBlock, hnot]

/-- Right-half projection of `flipBlock` on a right-mapped block equals `flipBlock` on the right. -/
theorem rightHalf_flipBlock_mapRight {h : ℕ} (xL xR : Assignment (2 ^ h))
    (B : Finset (Fin (2 ^ h))) :
    rightHalf (flipBlock (combineHalves xL xR) (mapRightBlock B)) = flipBlock xR B := by
  funext i
  by_cases hi : i ∈ B
  · have hmem : rightIdx i ∈ mapRightBlock B := Finset.mem_image_of_mem rightIdx hi
    simp [rightHalf, flipBlock, hi, hmem]
  · have hnot : rightIdx i ∉ mapRightBlock B := by
      simp only [mapRightBlock, Finset.mem_image, not_exists, not_and]
      intro j hj heq
      exact hi (rightIdx_injective heq ▸ hj)
    simp [rightHalf, flipBlock, hi, hnot]

/-- Flipping the union of a left-mapped block `BL` and right-mapped block `BR` flips both halves
independently. -/
theorem halves_flipBlock_union {h : ℕ} (xL xR : Assignment (2 ^ h))
    (BL BR : Finset (Fin (2 ^ h))) :
    leftHalf (flipBlock (combineHalves xL xR) (mapLeftBlock BL ∪ mapRightBlock BR)) =
      flipBlock xL BL ∧
    rightHalf (flipBlock (combineHalves xL xR) (mapLeftBlock BL ∪ mapRightBlock BR)) =
      flipBlock xR BR := by
  constructor
  · funext i
    have hnotR : leftIdx i ∉ mapRightBlock BR := by
      simp only [mapRightBlock, Finset.mem_image, not_exists, not_and]
      intro j _ heq; exact leftIdx_ne_rightIdx i j heq.symm
    by_cases hi : i ∈ BL
    · have hmem : leftIdx i ∈ mapLeftBlock BL ∪ mapRightBlock BR :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem leftIdx hi)
      simp [leftHalf, flipBlock, hi, hmem]
    · have hnotL : leftIdx i ∉ mapLeftBlock BL := by
        simp only [mapLeftBlock, Finset.mem_image, not_exists, not_and]
        intro j hj heq; exact hi (leftIdx_injective heq ▸ hj)
      have hnot : leftIdx i ∉ mapLeftBlock BL ∪ mapRightBlock BR :=
        fun hm => (Finset.mem_union.mp hm).elim hnotL hnotR
      simp [leftHalf, flipBlock, hi, hnot]
  · funext i
    have hnotL : rightIdx i ∉ mapLeftBlock BL := by
      simp only [mapLeftBlock, Finset.mem_image, not_exists, not_and]
      intro j _ heq; exact leftIdx_ne_rightIdx j i heq
    by_cases hi : i ∈ BR
    · have hmem : rightIdx i ∈ mapLeftBlock BL ∪ mapRightBlock BR :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem rightIdx hi)
      simp [rightHalf, flipBlock, hi, hmem]
    · have hnotR : rightIdx i ∉ mapRightBlock BR := by
        simp only [mapRightBlock, Finset.mem_image, not_exists, not_and]
        intro j hj heq; exact hi (rightIdx_injective heq ▸ hj)
      have hnot : rightIdx i ∉ mapLeftBlock BL ∪ mapRightBlock BR :=
        fun hm => (Finset.mem_union.mp hm).elim hnotL hnotR
      simp [rightHalf, flipBlock, hi, hnot]

/-- Recursive block-sensitivity witnesses for `NAND_h`:
there exist a `0`-input with `2 ^ ((h + 1) / 2)` disjoint sensitive blocks and a `1`-input with
`2 ^ (h / 2)` disjoint sensitive blocks. -/
theorem nandEval_sensitive_blocks :
    ∀ h : ℕ,
      (∃ x₀ : Assignment (2 ^ h),
        nandEval h x₀ = false ∧ HasSensitiveBlocks (nandEval h) x₀ (2 ^ ((h + 1) / 2))) ∧
      (∃ x₁ : Assignment (2 ^ h),
        nandEval h x₁ = true ∧ HasSensitiveBlocks (nandEval h) x₁ (2 ^ (h / 2)))
  | 0 => by
    constructor
    · refine ⟨fun _ => false, rfl, fun _ => {⟨0, by decide⟩}, ?_, ?_⟩
      · intro i j hij
        exfalso; exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
      · intro _; simp [nandEval_zero, flipBlock]
    · refine ⟨fun _ => true, rfl, fun _ => {⟨0, by decide⟩}, ?_, ?_⟩
      · intro i j hij
        exfalso; exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
      · intro _; simp [nandEval_zero, flipBlock]
  | h + 1 => by
    obtain ⟨⟨x₀, hv₀, B₀, hdisj₀, hsens₀⟩, ⟨x₁, hv₁, B₁, hdisj₁, hsens₁⟩⟩ :=
      nandEval_sensitive_blocks h
    constructor
    · -- `0`-input `(x₁, x₁)` with `2 * 2 ^ (h / 2) = 2 ^ ((h + 2) / 2)` disjoint sensitive blocks
      have hexp : 2 ^ ((h + 1 + 1) / 2) = 2 ^ (h / 2) + 2 ^ (h / 2) := by
        have hd : (h + 1 + 1) / 2 = h / 2 + 1 := by omega
        rw [hd, Nat.pow_succ]; omega
      let B : Fin (2 ^ ((h + 1 + 1) / 2)) → Finset (Fin (2 ^ (h + 1))) := fun idx =>
        if hlt : idx.val < 2 ^ (h / 2) then
          mapLeftBlock (B₁ ⟨idx.val, hlt⟩)
        else
          mapRightBlock (B₁ ⟨idx.val - 2 ^ (h / 2), by have := idx.isLt; omega⟩)
      refine ⟨combineHalves x₁ x₁, by simp [hv₁], B, ?_, ?_⟩
      · intro i j hij
        rw [Finset.disjoint_left]
        intro a ha hb
        by_cases hi : i.val < 2 ^ (h / 2) <;> by_cases hj : j.val < 2 ^ (h / 2)
        · simp only [B, hi, hj, ↓reduceDIte, mapLeftBlock, Finset.mem_image] at ha hb
          rcases ha with ⟨u, hu, rfl⟩
          rcases hb with ⟨v, hv, heq⟩
          have huv : v = u := leftIdx_injective heq
          subst huv
          have hne : (⟨i.val, hi⟩ : Fin (2 ^ (h / 2))) ≠ ⟨j.val, hj⟩ := by
            intro h'
            have hval : i.val = j.val := congrArg (Fin.val : Fin (2 ^ (h / 2)) → ℕ) h'
            exact hij (Fin.ext hval)
          exact Finset.disjoint_left.mp (hdisj₁ _ _ hne) hu hv
        · simp only [B, hi, hj, ↓reduceDIte, mapLeftBlock, mapRightBlock, Finset.mem_image]
            at ha hb
          rcases ha with ⟨u, _, rfl⟩
          rcases hb with ⟨v, _, heq⟩
          exact leftIdx_ne_rightIdx u v heq.symm
        · simp only [B, hi, hj, ↓reduceDIte, mapLeftBlock, mapRightBlock, Finset.mem_image]
            at ha hb
          rcases ha with ⟨u, _, rfl⟩
          rcases hb with ⟨v, _, heq⟩
          exact leftIdx_ne_rightIdx v u heq
        · simp only [B, hi, hj, ↓reduceDIte, mapRightBlock, Finset.mem_image] at ha hb
          rcases ha with ⟨u, hu, rfl⟩
          rcases hb with ⟨v, hv, heq⟩
          have huv : v = u := rightIdx_injective heq
          subst huv
          have hne : (⟨i.val - 2 ^ (h / 2), by have := i.isLt; omega⟩ : Fin (2 ^ (h / 2))) ≠
              ⟨j.val - 2 ^ (h / 2), by have := j.isLt; omega⟩ := by
            intro h'
            have hval : i.val - 2 ^ (h / 2) = j.val - 2 ^ (h / 2) := congrArg Fin.val h'
            exact hij (Fin.ext (by omega))
          exact Finset.disjoint_left.mp (hdisj₁ _ _ hne) hu hv
      · intro idx
        by_cases hlt : idx.val < 2 ^ (h / 2)
        · simp only [B, hlt, ↓reduceDIte, nandEval, leftHalf_flipBlock_mapLeft,
            rightHalf_flipBlock_mapLeft, leftHalf_combineHalves, rightHalf_combineHalves, hv₁]
          have hs := hsens₁ ⟨idx.val, hlt⟩
          rw [hv₁] at hs
          have hf : nandEval h (flipBlock x₁ (B₁ ⟨idx.val, hlt⟩)) = false :=
            Bool.eq_false_iff.mpr hs
          simp [hf]
        · simp only [B, hlt, ↓reduceDIte, nandEval, leftHalf_flipBlock_mapRight,
            rightHalf_flipBlock_mapRight, leftHalf_combineHalves, rightHalf_combineHalves, hv₁]
          have hs := hsens₁ ⟨idx.val - 2 ^ (h / 2), by have := idx.isLt; omega⟩
          rw [hv₁] at hs
          have hf : nandEval h (flipBlock x₁ (B₁ ⟨idx.val - 2 ^ (h / 2), by
              have := idx.isLt; omega⟩)) = false := Bool.eq_false_iff.mpr hs
          simp [hf]
    · -- `1`-input `(x₀, x₀)` with `2 ^ ((h + 1) / 2)` disjoint sensitive blocks `BL_i ∪ BR_i`
      let B : Fin (2 ^ ((h + 1) / 2)) → Finset (Fin (2 ^ (h + 1))) := fun idx =>
        mapLeftBlock (B₀ idx) ∪ mapRightBlock (B₀ idx)
      refine ⟨combineHalves x₀ x₀, by simp [hv₀], B, ?_, ?_⟩
      · intro i j hij
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [B, Finset.mem_union, mapLeftBlock, mapRightBlock, Finset.mem_image] at ha hb
        rcases ha with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> rcases hb with ⟨v, hv, heq⟩ | ⟨v, hv, heq⟩
        · have huv : v = u := leftIdx_injective heq
          subst huv
          exact Finset.disjoint_left.mp (hdisj₀ i j hij) hu hv
        · exact leftIdx_ne_rightIdx u v heq.symm
        · exact leftIdx_ne_rightIdx v u heq
        · have huv : v = u := rightIdx_injective heq
          subst huv
          exact Finset.disjoint_left.mp (hdisj₀ i j hij) hu hv
      · intro idx
        have ⟨hL, hR⟩ := halves_flipBlock_union x₀ x₀ (B₀ idx) (B₀ idx)
        simp only [B, nandEval, hL, hR, leftHalf_combineHalves, rightHalf_combineHalves, hv₀]
        have hs := hsens₀ idx
        rw [hv₀] at hs
        have ht : nandEval h (flipBlock x₀ (B₀ idx)) = true :=
          Bool.eq_true_of_not_eq_false hs
        simp [ht]

/-- **Critical Block Sensitivity Lower Bound (`cbs(NAND_h) ≥ 2 ^ ((h + 1) / 2)`):**
Connects `nandEval h` directly to `PNP.CriticalBlockSensitivityCore.{CbsGe, cbs}`. -/
theorem nandRel_cbsGe (h : ℕ) :
    CbsGe (nandRel h) (2 ^ ((h + 1) / 2)) ∧ 2 ^ ((h + 1) / 2) ≤ cbs (nandRel h) := by
  have hcbs : CbsGe (nandRel h) (2 ^ ((h + 1) / 2)) := by
    intro f hf
    have heq : f = nandEval h := funext fun x => hf x
    subst heq
    obtain ⟨⟨x₀, _, hsb⟩, _⟩ := nandEval_sensitive_blocks h
    exact ⟨x₀, nandRel_isCritical h x₀, hsb⟩
  exact ⟨hcbs, le_cbs (nandRel_isTotal h) hcbs⟩

/-! ## Section 3: GPW Query-to-Communication Lifting Bridge -/

/-- **Lifted Deterministic Communication Complexity of `NAND_h` (`Θ(2 ^ h · log M)`):**
Combines `hasDTDepth_nandEval_iff` with the published Göös–Pitassi–Watson lifting theorem
`PNP.GPWQueryToCommLiftingTheorem.gpw_lifting_bool_fn_tight`:
for every `h` and `M ≥ 256 * 2 ^ h`,
1. `liftedFn (nandEval h) (M ^ 5)` has a deterministic communication protocol of cost
   `2 ^ h * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (2 ^ h * Nat.log 2 (M ^ 5))`, and
2. every `c`-bit deterministic communication protocol computing `liftedFn (nandEval h) (M ^ 5)`
   satisfies `2 ^ h * Nat.log 2 (M ^ 5) ≤ 12 * c`. -/
theorem nandEval_gpw_comm_lifting_tight (h M : ℕ) (hM : 256 * 2 ^ h ≤ M) :
    (HasCCCost (liftedFn (nandEval h) (M ^ 5)) (2 ^ h * (Nat.log 2 (M ^ 5) + 2)) ∧
     2 ^ h * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (2 ^ h * Nat.log 2 (M ^ 5))) ∧
    (∀ c : ℕ, HasCCCost (liftedFn (nandEval h) (M ^ 5)) c →
      2 ^ h * Nat.log 2 (M ^ 5) ≤ 12 * c) := by
  have hn : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  obtain ⟨hUB, hLB⟩ := gpw_lifting_bool_fn_tight hn hM (nandEval h)
  constructor
  · exact hUB (2 ^ h) ((hasDTDepth_nandEval_iff h (2 ^ h)).mpr (le_refl _))
  · intro c hcc
    obtain ⟨d, hdt, hmul⟩ := hLB c hcc
    have hd : 2 ^ h ≤ d := (hasDTDepth_nandEval_iff h d).mp hdt
    exact (Nat.mul_le_mul_right (Nat.log 2 (M ^ 5)) hd).trans hmul

/-! ## Section 4: Four-Pillar Capstone Atlas (`game_tree_query_complexity_sw86_atlas`) -/

/-- **Pillar 1:** Uniform game-tree equivalences, exact deterministic optimality `D(NAND_h) = 2^h`,
and Yao's minimax principles (Las Vegas and Monte Carlo). -/
def GameTreeAndYaoMinimax : Prop :=
  (∀ d x, andOrEval d x = nandEval (2 * d) x) ∧
  (∀ h x, kNandEval 2 (by decide) h x = nandEval h x) ∧
  (∀ h,
    (∀ t : DetTree (2 ^ h), t.Computes (nandEval h) → 2 ^ h ≤ t.worstCost ∧ 2 ^ h ≤ t.depth) ∧
    (∃ t : DetTree (2 ^ h), t.Computes (nandEval h) ∧ t.depth = 2 ^ h)) ∧
  (∀ {n} (f : Assignment n → Bool) (μ : InputDist n) (C : ℝ),
    (∀ t : DetTree n, t.Computes f → C ≤ t.expCost μ) →
    ∀ R : RandTree n, R.IsZeroError f → C ≤ R.worstExpCost) ∧
  (∀ {n} (f : Assignment n → Bool) (μ : InputDist n) (C ε : ℝ),
    0 ≤ C → 0 ≤ ε →
    (∀ t : DetTree n, t.errProb μ f ≤ 2 * ε → C ≤ t.expCost μ) →
    ∀ R : RandTree n, R.HasErrorAtMost f ε → C / 2 ≤ R.worstExpCost)

/-- **Pillar 2:** Randomized alpha–beta upper bound `R_0(NAND_h) ≤ swCost0 h ≤ (2 / α) α^h`,
Snir's exact depth-2 alternating `AND`–`OR` bound `((17 + √33) / 8)^d`, and unconditional
polynomial separation from `D(NAND_h) = 2 ^ h`. -/
def RandomizedAlphaBetaUB : Prop :=
  swAlpha ^ 2 = (1 / 2) * swAlpha + 2 ∧
  swAlpha ^ 2 = (17 + Real.sqrt 33) / 8 ∧
  (3 : ℝ) / 2 < swAlpha ∧ swAlpha < (17 : ℝ) / 10 ∧
  (∀ h, swCost1 h = binetC1 * swAlpha ^ h + binetC2 * swBeta ^ h) ∧
  (∀ h, (randEval h).IsZeroError (nandEval h) ∧
    (randEval h).worstExpCost ≤ swCost0 h ∧
    (randEval h).worstExpCost ≤ (2 / swAlpha) * swAlpha ^ h) ∧
  (∀ d, (randEval (2 * d)).IsZeroError (andOrEval d) ∧
    (randEval (2 * d)).worstExpCost ≤ 2 * ((17 + Real.sqrt 33) / 8) ^ d) ∧
  (∀ h, 2 ≤ h → (randEval h).worstExpCost < (2 ^ h : ℝ))

/-- **Pillar 3:** Saks–Wigderson exact matching zero-error lower bound (`R_0(NAND_h) = swCost0 h`,
zero constant gap) and Santha's bounded-error lower bound (`R_ε(NAND_h) ≥ (1 - 2ε) · swCost0 h`). -/
def MatchingZeroAndBoundedErrorLB : Prop :=
  (∀ h, (randEval h).worstExpCost = swCost0 h ∧
    ∀ R : RandTree (2 ^ h), R.IsZeroError (nandEval h) →
      swCost0 h ≤ R.worstExpCost ∧ swAlpha ^ h ≤ R.worstExpCost) ∧
  (∀ h ε, ∀ R : RandTree (2 ^ h), R.HasErrorAtMost (nandEval h) ε →
    (1 - 2 * ε) * swCost0 h ≤ R.worstExpCost ∧
    (ε ≤ 1 / 2 → (1 - 2 * ε) * swAlpha ^ h ≤ R.worstExpCost)) ∧
  (∀ h, ∀ R : RandTree (2 ^ h), R.HasErrorAtMost (nandEval h) (1 / 3) →
    (1 / 3 : ℝ) * swAlpha ^ h ≤ R.worstExpCost)

/-- **Pillar 4:** Live bridges to published `PNP.DeterministicQueryLiftingCore`,
`PNP.CriticalBlockSensitivityCore`, and `PNP.GPWQueryToCommLiftingTheorem`. -/
def PublishedQueryLiftingBridges : Prop :=
  (∀ h d, HasDTDepth (nandEval h) d ↔ 2 ^ h ≤ d) ∧
  (∀ h, CbsGe (nandRel h) (2 ^ ((h + 1) / 2)) ∧ 2 ^ ((h + 1) / 2) ≤ cbs (nandRel h)) ∧
  (∀ h M, 256 * 2 ^ h ≤ M →
    HasCCCost (liftedFn (nandEval h) (M ^ 5)) (2 ^ h * (Nat.log 2 (M ^ 5) + 2)) ∧
    (∀ c, HasCCCost (liftedFn (nandEval h) (M ^ 5)) c →
      2 ^ h * Nat.log 2 (M ^ 5) ≤ 12 * c))

/-- **Saks–Wigderson (1986) Four-Pillar Capstone Atlas:**
Unites all four pillars into a single verified theorem. -/
theorem game_tree_query_complexity_sw86_atlas :
    GameTreeAndYaoMinimax ∧
    RandomizedAlphaBetaUB ∧
    MatchingZeroAndBoundedErrorLB ∧
    PublishedQueryLiftingBridges := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨andOrEval_eq_nandEval, kNandEval_two_eq_nandEval, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨hlb, ⟨t, ht, hd, _⟩⟩ := det_nand_tree_eq_leaves h
      exact ⟨fun u hu => ⟨(hlb u hu).2.1, (hlb u hu).2.2⟩, ⟨t, ht, hd⟩⟩
    · intro n f μ C hdet R hR
      exact RandTree.yao_minimax_zero_error f μ C hdet R hR
    · intro n f μ C ε hC hε hdet R hR
      exact RandTree.yao_minimax_bounded_error_markov f μ C ε hC hε hdet R hR
  · refine ⟨swAlpha_sq, swAlpha_sq_snir, swAlpha_gt_three_halves, swAlpha_lt_17_div_10,
      swCost1_binet, ?_, snir_andOr_upper_bound, ?_⟩
    · intro h
      exact ⟨randEval_isZeroError h, (randEval_worstExpCost_le h).1,
        (randEval_worstExpCost_le h).2.1⟩
    · intro h hh
      exact (sw86_rand_vs_det_separation h).2.2.2.2 hh
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      refine ⟨(sw86_exact_zero_error_optimality h).2.1, fun R hR =>
        sw86_zero_error_nand_lower_bound h R hR⟩
    · intro h ε R hR
      exact sw86_bounded_error_nand_lb h ε R hR
    · intro h R hR
      exact (sw86_one_third_error_nand_lb h R hR).1
  · refine ⟨hasDTDepth_nandEval_iff, nandRel_cbsGe, ?_⟩
    · intro h M hM
      obtain ⟨⟨hcc, _⟩, hlb⟩ := nandEval_gpw_comm_lifting_tight h M hM
      exact ⟨hcc, hlb⟩

end PNP.GameTreeQueryComplexitySW86Atlas
