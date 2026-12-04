/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFPRT73ComparisonModelCore
import PNP.BFPRT73MedianOfMediansCore
import PNP.BFPRT73SelectionLowerBoundsTheorem
import PNP.BatcherMonotoneThresholdProofs
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.BasisFormulaBalancing
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Linear-Time Selection (`BFPRT 1973`) Grand Complexity Atlas (`LinearSelectionBFPRT73Atlas`)

This capstone module integrates our self-contained Lean 4 formalization of Manuel Blum, Robert W.
Floyd, Vaughan Pratt, Ronald L. Rivest, and Robert E. Tarjan, *"Time bounds for selection"*,
*Journal of Computer and System Sciences* **7**(4):448–461 (August 1973),
`doi:10.1016/s0022-0000(73)80033-9`, with five live modules of the `PNP` complexity library.

## Scope, Quantitative Constants, and Prior Art

- **Prior mechanizations credited:** Linear-time selection and comparison-query machinery have
  important prior formalizations, including the Isabelle/HOL Archive of Formal Proofs (AFP) entry
  `Median_Of_Medians_Selection`, `cslib-frontier`'s `Query/Select/*` development (14 files), and
  Mathlib's sorting and order-statistic utilities.
- **Contribution of this four-module development:** Within `PNP`, this development provides a
  self-contained comparison decision-tree formalization (`DecisionTree` / `CompTree`) unifying:
  1. Unconditional `O(n)` worst-case selection (`bfprtSelect` and compiled comparison tree
     `bfprtTree`) over every `[LinearOrder α]` with an explicit `≤ 22 * n` comparison bound from
     the canonical 5-element grouping algorithm;
  2. Exact adversary comparison lower bounds: `n - 1` for minimum/maximum (`min_max_comp_lb`),
     tight `⌈3n / 2⌉ - 2` for simultaneous min-and-max (`minmax_exact_3n_div_2_sub_2`), and
     `n - 1 + min(k, n - 1 - k)` (hence `≥ 3n / 2 - 2` for medians) via the BFPRT crucial-edge
     adversary (`selection_adversary_lb`, `median_adversary_lb`);
  3. Strict asymptotic `Θ(n)` selection vs. `Ω(n log n)` comparison-sorting separation
     (`selection_strictly_beats_sorting`) and six kernel-verified concrete witnesses (zero
     `native_decide`);
  4. Five live cross-module bridges below.
- **Sharper constants in the literature:** Our `≤ 22 * n` upper bound reflects the classical
  5-group recurrence with 6-comparison `median5Part` and 3-comparison group partitioning. Blum et
  al. (`1973`) further improve the upper constant to `5.4305 n` via the `PICK` algorithm, and Dor
  and Zwick (`1999`/`2001`) tighten the median bounds to `(2 + ε) n ≤ C(n) ≤ 2.95 n`.
- **Bridge honesty:** Bridges 1 and 2 are genuine semantic and quantitative bridges proving exact
  Boolean threshold equivalence and comparison-count separation between `bfprtSelect`/`bfprtTree`
  and `PNP.BatcherMonotoneThreshold` / `PNP.ThresholdAndNaturalProofsFrontier.LTFGate`. Bridges 3,
  4, and 5 are complexity-landscape co-statements contrasting our unconditional comparison-model
  bounds with balanced formula depth (`PNP.BasisFormulaBalancing`), time-space indirect
  diagonalization barriers (`PNP.SATTimeSpaceTradeoff`), and constructive circuit separations
  (`PNP.GrandBarrierSynthesis`).
-/

namespace PNP.LinearSelectionBFPRT73Atlas

open scoped List
open PNP.BFPRT73ComparisonModelCore
open PNP.BFPRT73MedianOfMediansCore
open PNP.BFPRT73SelectionLowerBoundsTheorem
open PNP.BatcherMonotoneThreshold
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.AC0ParityLowerBound (parityWord)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.GeneralFregeRobustness (ConnectiveSig BasisForm)
open PNP.BasisFormulaBalancing
open PNP.SATTimeSpaceTradeoff
open PNP.GrandBarrierSynthesis

/-! ### Bridge 1: Semantic Equivalence & Complexity Separation with Batcher Monotone Networks -/

/-- For any Boolean list `xs`, `countTrue xs ≤ xs.length`. -/
theorem countTrue_le_length (xs : List Bool) : countTrue xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
      simp only [countTrue, List.length_cons]
      cases b <;> simp <;> omega

/-- `countTrue` is invariant under list permutations. -/
theorem countTrue_perm {xs ys : List Bool} (h : xs ~ ys) : countTrue xs = countTrue ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [countTrue, ih]
  | swap x y l => simp only [countTrue]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Ascending-sorted Boolean lists decompose uniquely as `false^(len - countTrue) ++ true^countTrue`. -/
theorem sortedList_bool_eq_replicates (xs : List Bool) :
    sortedList xs =
      List.replicate (xs.length - countTrue xs) false ++ List.replicate (countTrue xs) true := by
  have hperm : sortedList xs ~ xs := sortedList_perm xs
  have hsort : List.Pairwise (· ≤ ·) (sortedList xs) := sortedList_pairwise xs
  have hlen : (sortedList xs).length = xs.length := hperm.length_eq
  have hcnt : countTrue (sortedList xs) = countTrue xs := countTrue_perm hperm
  have haux : ∀ ys : List Bool, List.Pairwise (· ≤ ·) ys →
      ys = List.replicate (ys.length - countTrue ys) false ++ List.replicate (countTrue ys) true := by
    intro ys hys
    induction ys with
    | nil => rfl
    | cons b bs ih =>
        rw [List.pairwise_cons] at hys
        have ih' := ih hys.2
        cases b with
        | false =>
            have hle := countTrue_le_length bs
            have hsub : (false :: bs).length - countTrue (false :: bs) =
                (bs.length - countTrue bs) + 1 := by
              simp only [List.length_cons, countTrue, Bool.false_eq_true, ↓reduceIte]; omega
            have hcnt0 : countTrue (false :: bs) = countTrue bs := by
              simp [countTrue]
            rw [hsub, hcnt0, List.replicate_succ, List.cons_append]
            exact congrArg (false :: ·) ih'
        | true =>
            have hall : ∀ y ∈ bs, y = true := by
              intro y hy
              have hle := hys.1 y hy
              cases y with
              | true => rfl
              | false => exact hle rfl
            have hcnt_bs : countTrue bs = bs.length := by
              clear ih ih' hys
              induction bs with
              | nil => rfl
              | cons c cs ihc =>
                  have hc := hall c List.mem_cons_self
                  subst hc
                  have hrest := ihc (fun y hy => hall y (List.mem_cons_of_mem _ hy))
                  simp only [countTrue, List.length_cons, ↓reduceIte]; omega
            have hcnt_all : countTrue (true :: bs) = bs.length + 1 := by
              simp only [countTrue, ↓reduceIte, hcnt_bs]; omega
            have hsub : (true :: bs).length - countTrue (true :: bs) = 0 := by
              simp only [List.length_cons, hcnt_all]; omega
            rw [hsub, List.replicate_zero, List.nil_append, hcnt_all, List.replicate_succ]
            rw [hcnt_bs, Nat.sub_self, List.replicate_zero, List.nil_append] at ih'
            exact congrArg (true :: ·) ih'
  rw [← hlen, ← hcnt]
  exact haux (sortedList xs) hsort

/-- Exact threshold characterization of the `k`-th order statistic of a Boolean list `xs`:
`(sortedList xs)[k] = true ↔ xs.length - k ≤ countTrue xs`. -/
theorem sortedList_bool_getElem_iff {xs : List Bool} {k : ℕ} (hk : k < xs.length) :
    GetElem.getElem (sortedList xs) k (by simp [hk]) = true ↔ xs.length - k ≤ countTrue xs := by
  have heq := sortedList_bool_eq_replicates xs
  have hle := countTrue_le_length xs
  let rep := List.replicate (xs.length - countTrue xs) false ++ List.replicate (countTrue xs) true
  have hrep_len : rep.length = xs.length := by simp [rep]; omega
  have hget : GetElem.getElem (sortedList xs) k (by simp [hk]) =
      GetElem.getElem rep k (by omega) := by
    congr 1
  rw [hget]
  dsimp only [rep]
  by_cases hlt : k < xs.length - countTrue xs
  · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_replicate]
    constructor
    · intro h; cases h
    · intro h; omega
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    constructor
    · intro _; omega
    · intro _; rfl

/-- Exact closed form for Batcher's bitonic sorting-network comparator count:
`4 * batcherSortComparators r = r * (r + 1) * 2 ^ r` for every `r : ℕ`. -/
theorem four_mul_batcherSortComparators (r : ℕ) :
    4 * batcherSortComparators r = r * (r + 1) * 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [batcherSortComparators]
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 4 2, Nat.mul_assoc, ih, hpow]
      ring

/-- **Bridge 1 (`bfprt73_batcher_threshold_bridge` — Genuine Semantic & Complexity Bridge):**
1. **Exact Threshold Equivalence:** For every `r : ℕ`, every Boolean list `xs` of length `2 ^ r`,
   and every `k < 2 ^ r`, `bfprtSelect xs (2 ^ r - 1 - k)` computes the exact same Boolean
   threshold function `Th_{k+1}^{2^r}` as the `k`-th output wire of Batcher's monotone bitonic
   sorting network `batcherBitonicSort r xs` (`true ↔ k + 1 ≤ countTrue xs`).
2. **Quantitative Adaptive vs. Oblivious Separation:** For every `r ≥ 10` (`n = 2 ^ r ≥ 1024`),
   every `k < 2 ^ r`, and every Boolean list `xs` of length `2 ^ r`, both `bfprtSelect` and
   `bfprtTree` use strictly fewer comparisons (`≤ 22 * 2 ^ r`) than Batcher's sorting network
   (`batcherSortComparators r = r * (r + 1) * 2 ^ r / 4`). -/
theorem bfprt73_batcher_threshold_bridge :
    (∀ (r : ℕ) (xs : List Bool) (hlen : xs.length = 2 ^ r) (k : ℕ) (hk : k < 2 ^ r),
      let idx := 2 ^ r - 1 - k
      let hidx : idx < xs.length := by omega
      (bfprtSelect xs idx hidx).val = (batcherBitonicSort r xs).getD k false ∧
      ((bfprtSelect xs idx hidx).val = true ↔ k + 1 ≤ countTrue xs)) ∧
    (∀ (r : ℕ), 10 ≤ r → ∀ (k : ℕ) (hk : k < 2 ^ r),
      (bfprtTree (2 ^ r) k hk).depth < batcherSortComparators r ∧
      ∀ (xs : List Bool) (hlen : xs.length = 2 ^ r),
        (bfprtSelect xs k (hlen ▸ hk)).comps < batcherSortComparators r) := by
  constructor
  · intro r xs hlen k hk
    dsimp only
    have hidx : 2 ^ r - 1 - k < xs.length := by omega
    have hval := bfprtSelect_eq_sort_get xs (2 ^ r - 1 - k) hidx
    have hbf : (bfprtSelect xs (2 ^ r - 1 - k) hidx).val = true ↔ k + 1 ≤ countTrue xs := by
      rw [hval, sortedList_bool_getElem_iff hidx]
      have hsub : xs.length - (2 ^ r - 1 - k) = k + 1 := by omega
      rw [hsub]
    have hbat := batcherSort_out_iff_card_ge hlen hk
    refine ⟨?_, hbf⟩
    cases hb1 : (bfprtSelect xs (2 ^ r - 1 - k) hidx).val <;>
    cases hb2 : (batcherBitonicSort r xs).getD k false
    · rfl
    · exfalso; have h1 := hbat.mp hb2; have h2 := hbf.mpr h1; rw [hb1] at h2; cases h2
    · exfalso; have h1 := hbf.mp hb1; have h2 := hbat.mpr h1; rw [hb2] at h2; cases h2
    · rfl
  · intro r hr k hk
    have h4 := four_mul_batcherSortComparators r
    have hgt : 22 * 2 ^ r < batcherSortComparators r := by
      have hrr : 88 < r * (r + 1) := by
        have h1 : 10 * 11 ≤ r * (r + 1) := Nat.mul_le_mul hr (by omega)
        omega
      have hpos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
      have hmul : 88 * 2 ^ r < r * (r + 1) * 2 ^ r := Nat.mul_lt_mul_of_pos_right hrr hpos
      omega
    refine ⟨lt_of_le_of_lt (bfprtTree_depth_le (2 ^ r) k hk) hgt, fun xs hlen => ?_⟩
    have hcomp := bfprtSelect_comps_le_22 xs k (hlen ▸ hk)
    omega

/-! ### Bridge 2: Semantic Equivalence with `TC^0` Linear Threshold Gates (`LTFGate`) -/

/-- Unit-weight linear threshold gate `Th_t^n` (`weights ≡ 1`, `threshold = t`) in the `LTFGate`
model of `PNP.ThresholdAndNaturalProofsFrontier`. -/
def unitThresholdLTF (n t : ℕ) : LTFGate n where
  weights := fun _ => 1
  threshold := (t : ℤ)

/-- `intSum` over any index list with indicator `if f a then 1 else 0` equals `countTrue (l.map f)`. -/
theorem intSum_indicator_eq_countTrue {α : Type} (l : List α) (f : α → Bool) :
    intSum l (fun a => if f a then (1 : ℤ) else 0) = (countTrue (l.map f) : ℤ) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [intSum_cons, List.map_cons, countTrue, ih]
      cases f a <;> simp

/-- The `L¹` weight sum of `unitThresholdLTF n t` is exactly `n`, and its weighted sum on
`v : Fin n → Bool` is the Hamming weight `countTrue ((List.finRange n).map v)`. -/
theorem unitThresholdLTF_spec (n t : ℕ) (v : Fin n → Bool) :
    (unitThresholdLTF n t).weightSum = n ∧
    (unitThresholdLTF n t).weightedSum v = (countTrue ((List.finRange n).map v) : ℤ) := by
  constructor
  · unfold LTFGate.weightSum unitThresholdLTF
    simp [natSum_const, List.length_finRange]
  · unfold LTFGate.weightedSum unitThresholdLTF
    exact intSum_indicator_eq_countTrue (List.finRange n) v

/-- **Bridge 2 (`bfprt73_tc0_ltf_bridge` — Genuine Semantic Bridge to `LTFGate` & `TC^0`):**
1. **Exact `k`-th Order Statistic = `LTFGate` Threshold Identity:** For every `n ≥ 1`, every
   `k < n`, and every Boolean input vector `v : Fin n → Bool`, evaluating our compiled BFPRT
   comparison tree `bfprtTree n k hk` on `v` produces the exact same Boolean output as the
   unit-weight threshold gate `unitThresholdLTF n (n - k)` (`weightSum = n`).
2. **Exact Majority Instance:** Setting `k = (n - 1) / 2` identifies lower-median selection over
   `Bool` with the exact majority threshold `unitThresholdLTF n (n - (n - 1) / 2)`.
3. **Constant-Depth `TC^0` Context:** Co-stated with `parity_in_TC0_depth2` and
   `ip2_depth2_tc0_exp_lower_bound` from `PNP.ThresholdAndNaturalProofsFrontier`, contrasting
   single-gate `LTFGate` threshold evaluation (`depth 1`, weight `n`) and depth-2 `TC^0` parity
   against adaptive `Θ(n)` comparison-tree depth (`(3 * n) / 2 - 2 ≤ depth ≤ 22 * n`). -/
theorem bfprt73_tc0_ltf_bridge :
    (∀ (n k : ℕ) (hk : k < n) (v : Fin n → Bool),
      v ((bfprtTree n k hk).eval v) = (unitThresholdLTF n (n - k)).eval v ∧
      (unitThresholdLTF n (n - k)).weightSum = n) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (v : Fin n → Bool),
      v ((bfprtTree n ((n - 1) / 2) (by omega)).eval v) =
        (unitThresholdLTF n (n - (n - 1) / 2)).eval v) ∧
    (InTC0 parityWord ∧
      ∀ (n W : ℕ) (C : Depth2MAJLTFCircuit (2 * n)),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = ip2 x y) →
        2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) := by
  have hmain : ∀ (n k : ℕ) (hk : k < n) (v : Fin n → Bool),
      v ((bfprtTree n k hk).eval v) = (unitThresholdLTF n (n - k)).eval v := by
    intro n k hk v
    have hsel := bfprtTree_selectsKth n k hk Bool v
    have hlen : (List.ofFn v).length = n := List.length_ofFn
    have hofFn : List.ofFn v = (List.finRange n).map v := List.ofFn_eq_map
    have hiff : v ((bfprtTree n k hk).eval v) = true ↔
        n - k ≤ countTrue ((List.finRange n).map v) := by
      rw [hsel, sortedList_bool_getElem_iff (by rw [hlen]; exact hk), hlen, hofFn]
    have hltf : (unitThresholdLTF n (n - k)).eval v = true ↔
        n - k ≤ countTrue ((List.finRange n).map v) := by
      unfold LTFGate.eval
      rw [decide_eq_true_eq, (unitThresholdLTF_spec n (n - k) v).2]
      exact Int.ofNat_le
    cases hb1 : v ((bfprtTree n k hk).eval v) <;>
    cases hb2 : (unitThresholdLTF n (n - k)).eval v
    · rfl
    · exfalso; have h1 := hltf.mp hb2; have h2 := hiff.mpr h1; rw [hb1] at h2; cases h2
    · exfalso; have h1 := hiff.mp hb1; have h2 := hltf.mpr h1; rw [hb2] at h2; cases h2
    · rfl
  refine ⟨fun n k hk v => ⟨hmain n k hk v, (unitThresholdLTF_spec n (n - k) v).1⟩,
    fun n hn v => hmain n ((n - 1) / 2) (by omega) v,
    parity_in_TC0, fun n W C hW hcomp => (ip2_depth2_tc0_exp_lower_bound n W C hW hcomp).2⟩

/-! ### Bridge 3: Depth-Complexity Contrast with Balanced Boolean Formulas (Co-Statement) -/

/-- **Bridge 3 (`bfprt73_formula_balancing_contrast` — Co-Statement):**
Juxtaposes our exact linear `Θ(n)` adaptive comparison-tree depth bounds for median selection
(`(3 * n) / 2 - 2 ≤ T.depth`, achievable at `≤ 22 * n` via `bfprtTree`) against the logarithmic
`O(log |φ|)` parallel depth achieved by Spira/Buss/Brent-style Boolean formula balancing
(`dyadicToBForm_bounds` from `PNP.BasisFormulaBalancing`). This is an explicit model-contrast
co-statement rather than a reduction between the two models. -/
theorem bfprt73_formula_balancing_contrast :
    (∀ (n : ℕ) (hn : 1 ≤ n),
      (bfprtTree n ((n - 1) / 2) (by omega)).depth ≤ 22 * n ∧
      ∀ T : CompTree n, SelectsKth T ((n - 1) / 2) (by omega) → (3 * n) / 2 - 2 ≤ T.depth) ∧
    (∀ {B : ConnectiveSig} (φ : BasisForm B),
      (dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize ∧
      (dyadicToBForm φ).bSize ≤ 40 * 3 ^ B.maxArity * φ.formSize ^ (8 + 2 * B.maxArity)) :=
  ⟨fun n hn => ⟨bfprtTree_depth_le n ((n - 1) / 2) (by omega),
      fun T hT => ((median_adversary_lb n hn).1 T hT.toIntInj).1⟩,
   fun φ => dyadicToBForm_bounds φ⟩

/-! ### Bridge 4: Unconditional Comparison Lower Bounds vs. Time-Space Barriers (Co-Statement) -/

/-- **Bridge 4 (`bfprt73_time_space_barrier_contrast` — Co-Statement):**
Co-states our unconditional comparison-model lower bounds (adversary `n - 1 + min(k, n - 1 - k)`
selection lower bound and information-theoretic `n! ≤ 2 ^ S.depth` sorting lower bound) alongside
`indirect_diag_barrier_model` (`SATInDTIMESpace barrierModel 2 0` from `PNP.SATTimeSpaceTradeoff`),
contrasting structured comparison models—where exact adversary lower bounds succeed
unconditionally—against abstract time-space indirect-diagonalization barriers. -/
theorem bfprt73_time_space_barrier_contrast :
    (∀ (n k : ℕ) (hk : k < n) (T : CompTree n),
      SelectsKth T k hk → n - 1 + min k (n - 1 - k) ≤ T.depth) ∧
    (∀ (n : ℕ) (S : DecisionTree n (Equiv.Perm (Fin n))),
      SortsAll S → Nat.factorial n ≤ 2 ^ S.depth ∧ Nat.log 2 (Nat.factorial n) ≤ S.depth) ∧
    SATInDTIMESpace barrierModel 2 0 :=
  ⟨fun n k hk T hT => selection_adversary_lb n k hk T hT.toIntInj,
   sorting_compTree_depth_lb,
   indirect_diag_barrier_model⟩

/-! ### Bridge 5: Master Grand Atlas Capstone (`linear_selection_bfprt73_grand_atlas`) -/

/-- **Master Capstone Theorem (`linear_selection_bfprt73_grand_atlas`):**
Packages the entire Blum–Floyd–Pratt–Rivest–Tarjan (`1973`) linear-selection formalization into a
single master theorem:
1. **Flagship Theorem 1 (`bfprt73_linear_worst_case_selection`):** Unconditional `O(n)` worst-case
   selection (`≤ 22 * n`) over every `[LinearOrder α]` and explicit `CompTree n` compilation.
2. **Flagship Theorem 2 (`bfprt73_adversary_selection_lower_bounds`):** Exact `n - 1` min/max
   lower bounds, tight `⌈3n / 2⌉ - 2` simultaneous min-and-max bound, and exact
   `n - 1 + min(k, n - 1 - k)` / `(3 * n) / 2 - 2` selection & median adversary lower bounds.
3. **Flagship Theorem 3 (`bfprt73_selection_vs_sorting_separation`):** Strict `Θ(n)` selection vs.
   `Ω(n log n)` comparison-sorting separation (`n! ≤ 2 ^ S.depth`).
4. **Six Kernel-Verified Concrete Witnesses:** `median5` (`6` comps), `sort5` (`7` comps),
   `bfprtSelect` at `n = 11` and `n = 15`, exact tight `n = 4` min-and-max (`4` comps), and exact
   tight `n = 5` median (`6` comps) — all kernel-checked with zero `native_decide`.
5. **Five Live `PNP` Atlas Bridges:**
   - Bridge 1: Exact Boolean threshold equivalence & adaptive-vs.-oblivious separation against
     `PNP.BatcherMonotoneThresholdProofs` (`bfprt73_batcher_threshold_bridge`),
   - Bridge 2: Exact `LTFGate` threshold identity & `TC^0` context in
     `PNP.ThresholdAndNaturalProofsFrontier` (`bfprt73_tc0_ltf_bridge`),
   - Bridge 3: Depth-complexity contrast with `PNP.BasisFormulaBalancing`
     (`bfprt73_formula_balancing_contrast`),
   - Bridge 4: Comparison lower bounds vs. `PNP.SATTimeSpaceTradeoff` barrier model
     (`bfprt73_time_space_barrier_contrast`),
   - Bridge 5: Co-statement with the constructive choice-free non-uniform separation
     `¬ InPPoly diagonalHardLang` from `PNP.GrandBarrierSynthesis`. -/
theorem linear_selection_bfprt73_grand_atlas :
    -- (1) Flagship Theorem 1: Unconditional O(n) worst-case selection & tree compilation
    (∀ (n k : ℕ) (hk : k < n),
      (∀ (α : Type) [LinearOrder α] (xs : List α) (hlen : xs.length = n),
        let hk' : k < xs.length := hlen ▸ hk
        (bfprtSelect xs k hk').val = GetElem.getElem (sortedList xs) k (by simp [hk']) ∧
        (bfprtSelect xs k hk').comps ≤ 22 * n) ∧
      (∃ T : CompTree n, SelectsKth T k hk ∧ T.depth ≤ 22 * n)) ∧
    -- (2) Flagship Theorem 2: Exact adversary lower bounds (min/max, tight minmax, selection/median)
    (∀ (n : ℕ) (hn : 1 ≤ n),
      (∀ T : CompTree n, SelectsKth T 0 (by omega) → n - 1 ≤ T.depth) ∧
      (∀ T : CompTree n, SelectsKth T (n - 1) (by omega) → n - 1 ≤ T.depth) ∧
      (∀ T : DecisionTree n (Fin n × Fin n), SelectsMinMax T →
        (3 * n + 1) / 2 - 2 ≤ T.depth) ∧
      (∃ T : DecisionTree n (Fin n × Fin n), SelectsMinMax T ∧
        T.depth ≤ (3 * n + 1) / 2 - 2) ∧
      (∀ (k : ℕ) (hk : k < n) (T : CompTree n), SelectsKth T k hk →
        n - 1 + min k (n - 1 - k) ≤ T.depth) ∧
      (∀ T : CompTree n, SelectsKth T ((n - 1) / 2) (by omega) →
        (3 * n) / 2 - 2 ≤ T.depth)) ∧
    -- (3) Flagship Theorem 3: Strict Θ(n) selection vs. Ω(n log n) sorting separation
    (∀ (n k : ℕ) (hk : k < n), 2 ^ 46 ≤ n → ∀ (S : DecisionTree n (Equiv.Perm (Fin n))),
      SortsAll S → (bfprtTree n k hk).depth < S.depth) ∧
    -- (4) Concrete kernel-verified witnesses (zero native_decide)
    (median5 sample5 (by decide) = ⟨19, 6⟩ ∧
      sort5 sample5 = ⟨[3, 7, 19, 25, 42], 7⟩ ∧
      (bfprtSelect sample11 5 (by decide)).val = 23 ∧
      (bfprtSelect sample15 7 (by decide)).val = 7 ∧
      (minMaxTree 4 (by omega)).depth = 4 ∧
      (∀ T : CompTree 5, SelectsKth T 2 (by omega) → 6 ≤ T.depth)) ∧
    -- (5a) Bridge 1: Batcher monotone threshold equivalence & comparator separation (r ≥ 10)
    ((∀ (r : ℕ) (xs : List Bool) (hlen : xs.length = 2 ^ r) (k : ℕ) (hk : k < 2 ^ r),
        (bfprtSelect xs (2 ^ r - 1 - k) (by omega)).val =
          (batcherBitonicSort r xs).getD k false) ∧
      (∀ (r : ℕ), 10 ≤ r → ∀ (k : ℕ) (hk : k < 2 ^ r),
        (bfprtTree (2 ^ r) k hk).depth < batcherSortComparators r)) ∧
    -- (5b) Bridge 2: Exact TC^0 LTFGate threshold equivalence
    (∀ (n k : ℕ) (hk : k < n) (v : Fin n → Bool),
      v ((bfprtTree n k hk).eval v) = (unitThresholdLTF n (n - k)).eval v) ∧
    -- (5c) Bridge 3: Balanced Boolean formula O(log |φ|) depth contrast
    (∀ {B : ConnectiveSig} (φ : BasisForm B),
      (dyadicToBForm φ).bDepth ≤ (12 + 3 * B.maxArity) * Nat.log2 φ.formSize) ∧
    -- (5d) Bridge 4: Time-space indirect-diagonalization barrier model co-statement
    SATInDTIMESpace barrierModel 2 0 ∧
    -- (5e) Bridge 5: GrandBarrierSynthesis constructive non-uniform separation co-statement
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨bfprt73_linear_worst_case_selection,
   bfprt73_adversary_selection_lower_bounds,
   bfprt73_selection_vs_sorting_separation.2.2.2,
   ⟨witness_median5, witness_sort5, witness_bfprt_n11.1, witness_bfprt_n15.1,
     witness_minmax_n4_exact.1, witness_median5_exact_tight.2⟩,
   ⟨fun r xs hlen k hk => (bfprt73_batcher_threshold_bridge.1 r xs hlen k hk).1,
    fun r hr k hk => (bfprt73_batcher_threshold_bridge.2 r hr k hk).1⟩,
   fun n k hk v => (bfprt73_tc0_ltf_bridge.1 n k hk v).1,
   fun φ => (bfprt73_formula_balancing_contrast.2 φ).1,
   bfprt73_time_space_barrier_contrast.2.2,
   unconditional_constructive_separations_choice_free.2.1⟩

end PNP.LinearSelectionBFPRT73Atlas
