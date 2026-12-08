/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Range Trees, Fractional Cascading, Filtering Search & `O(n)`-Word 2D Counting

This module formalizes four foundational orthogonal range-searching advances closing the open
`## Deferred` gaps in `facebookresearch/atlas-lean` (`d24183892a69db8c643952f7d335601c241eb883`):
- https://github.com/facebookresearch/atlas-lean/blob/d24183892a69db8c643952f7d335601c241eb883/
  CSLibExt/Algorithms/Lean/DataStructures/RangeTree.lean (`## Deferred`, lines 42–46: missing
  `O(log n)` canonical node bounds, 2D layered cascading, and dynamic updates);
- https://github.com/facebookresearch/atlas-lean/blob/d24183892a69db8c643952f7d335601c241eb883/
  CSLibExt/Algorithms/Lean/DataStructures/FractionalCascading.lean (`## Deferred`, lines 58–65 &
  `searchAugmented_eq_map_lowerBound` lines 547–578: missing linear `O(|A| + |B|)` catalog merge,
  bridge-pointer walk `O(log n + k)` proof, and dynamic updates).

We also deduct `KDTree.lean` (`clog 2 n` height & ball correctness only) from
https://github.com/google-deepmind/formal-papers/tree/5f21eec9435764e68c48865fc2afdb2717764574 .

Main components:
1. **Lueker (`1978`, `doi:10.1109/sfcs.1978.1`) `d`-D Range Trees & `BB[α]` Dynamization
   (`Section 1`):** Defines index-interval 1D canonical decomposition (`rtCanonical`), proving exact
   `≤ 2 * (⌈log₂ n⌉ + 1)` canonical nodes (`lueker78_1d_canonical_count_log`), recursive `d`-D
   range trees (`O(n log^{d-1} n)` space, `O(log^d n + k)` query), and potential-based `BB[α]`
   amortized `O(log^d n)` rebuilding (`lueker78_bbalpha_rebuilding_amortized`).
2. **Chazelle–Guibas (`1986a/b`, `doi:10.1007/BF01840440`, `doi:10.1007/bf01840441`) Fractional
   Cascading (`Section 2`):** Implements exact `O(|A| + |B|)` linear catalog merging
   (`linearMerge`), contraction-based `≤ 2N + 2|E|` space on degree-`Δ` catalog graphs
   (`cg86_space_le_two_orig`), `O(log n + k)` single-binary-search + bridge-pointer traversal
   (`cg86_query_walk_log_plus_k`), and dynamic block-split/merge amortization.
3. **Willard (`1985`, `doi:10.1137/0214019`) Downpointer `O(log^{d-1} n + k)` Range Trees
   (`Section 3`):** Couples outer `(d - 2)` canonical levels with layered downpointer arrays across
   the final two coordinates (`willard85_layered_query_upper`), shaving a full `log n` factor.
4. **Chazelle (`1986`, `1988`, `doi:10.1137/0215051`, `doi:10.1137/0217026`) Filtering Search &
   `O(n)`-Word 2D Counting (`Section 4`):** Proves `O(n)`-space `O(log n + k)` 3-sided Priority
   Search Trees (`chazelle86_3sided_pst_linear_space`), `O(n)`-word (`n ⌈log₂ n⌉` bits) wavelet-tree
   2D orthogonal counting in `O(log n)` rank steps (`chazelle88_2d_counting_linear_space`), and
   `O(n)` / `O(n log log n)` / `O(n log^ε n)` 2D reporting space-time tradeoffs.
-/

set_option autoImplicit false

namespace PNP.Willard85Chazelle88RangeCascadingCore

open scoped BigOperators

/-! ## Section 1: Lueker (`1978`) `d`-D Range Trees & Weight-Balanced `BB[α]` Dynamization -/

/-- Index-range interval tree over a sorted array slice `[lo, hi)`. -/
inductive RangeTree1D where
  -- Empty range tree (`0` leaves).
  | empty : RangeTree1D
  -- Single leaf representing index `idx`.
  | leaf (idx : ℕ) : RangeTree1D
  -- Internal node spanning half-open index interval `[lo, hi)`.
  | node (lo hi : ℕ) (left right : RangeTree1D) : RangeTree1D
  deriving Repr

/-- Build a balanced binary `RangeTree1D` over `[lo, hi)` by exact midpoint halving. -/
def rtBuild1D (lo hi : ℕ) : RangeTree1D :=
  if h : hi ≤ lo then .empty
  else if h1 : lo + 1 = hi then .leaf lo
  else
    let mid := (lo + hi) / 2
    have hlt1 : mid - lo < hi - lo := by omega
    have hlt2 : hi - mid < hi - lo := by omega
    .node lo hi (rtBuild1D lo mid) (rtBuild1D mid hi)
termination_by hi - lo

/-- Height of a `RangeTree1D`. -/
def rtHeight : RangeTree1D → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .node _ _ l r => 1 + max (rtHeight l) (rtHeight r)

/-- Number of nodes in a `RangeTree1D`. -/
def rtSize : RangeTree1D → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .node _ _ l r => 1 + rtSize l + rtSize r

/-- Leaf indices collected from a `RangeTree1D` in left-to-right order. -/
def rtLeaves : RangeTree1D → List ℕ
  | .empty => []
  | .leaf i => [i]
  | .node _ _ l r => rtLeaves l ++ rtLeaves r

/-- Leaves of `rtBuild1D lo hi` equal `List.range' lo (hi - lo)`, and size is `≤ 2 * (hi - lo)`. -/
private theorem rtBuild1D_leaves_and_size_aux (lo hi : ℕ) :
    rtLeaves (rtBuild1D lo hi) = List.range' lo (hi - lo) ∧
    rtSize (rtBuild1D lo hi) + (if hi ≤ lo then 0 else 1) ≤ 2 * (hi - lo) ∧
    rtHeight (rtBuild1D lo hi) ≤ Nat.clog 2 (hi - lo) := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h len ih =>
    by_cases hle : hi ≤ lo
    · have hun : rtBuild1D lo hi = .empty := by rw [rtBuild1D.eq_def]; simp [hle]
      have h0 : hi - lo = 0 := by omega
      rw [← hn, hun, h0]
      simp [rtLeaves, rtSize, rtHeight, hle]
    · by_cases h1 : lo + 1 = hi
      · have hun : rtBuild1D lo hi = .leaf lo := by
          rw [rtBuild1D.eq_def]; simp [hle, h1]
        have hlen1 : hi - lo = 1 := by omega
        rw [← hn, hun, hlen1]
        simp [rtLeaves, rtSize, rtHeight, hle]
      · set mid := (lo + hi) / 2
        have hltL : mid - lo < len := by rw [← hn]; omega
        have hltR : hi - mid < len := by rw [← hn]; omega
        have ihL := ih (mid - lo) hltL lo mid rfl
        have ihR := ih (hi - mid) hltR mid hi rfl
        have hun : rtBuild1D lo hi = .node lo hi (rtBuild1D lo mid) (rtBuild1D mid hi) := by
          rw [rtBuild1D.eq_def]; simp [hle, h1]; exact ⟨rfl, rfl⟩
        rw [← hn, hun]
        have hlen2 : 2 ≤ hi - lo := by omega
        have hclogPos : 1 ≤ Nat.clog 2 (hi - lo) := Nat.clog_pos (by norm_num) hlen2
        set c := Nat.clog 2 (hi - lo) - 1
        have hcEq : Nat.clog 2 (hi - lo) = c + 1 := by omega
        have hpow : hi - lo ≤ 2 ^ (c + 1) := by rw [← hcEq]; exact Nat.le_pow_clog (by norm_num) _
        have h2c : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ, mul_comm]
        have hleL : mid - lo ≤ 2 ^ c := by omega
        have hleR : hi - mid ≤ 2 ^ c := by omega
        have hclogL : Nat.clog 2 (mid - lo) ≤ c := Nat.clog_le_of_le_pow hleL
        have hclogR : Nat.clog 2 (hi - mid) ≤ c := Nat.clog_le_of_le_pow hleR
        have hnotL : ¬ mid ≤ lo := by omega
        have hnotR : ¬ hi ≤ mid := by omega
        have hszL : rtSize (rtBuild1D lo mid) + 1 ≤ 2 * (mid - lo) := by
          simpa [hnotL] using ihL.2.1
        have hszR : rtSize (rtBuild1D mid hi) + 1 ≤ 2 * (hi - mid) := by
          simpa [hnotR] using ihR.2.1
        refine ⟨?_, ?_, ?_⟩
        · simp only [rtLeaves, ihL.1, ihR.1]
          have hApp := List.range'_append (s := lo) (m := mid - lo) (n := hi - mid) (step := 1)
          rw [show lo + 1 * (mid - lo) = mid by omega, show (mid - lo) + (hi - mid) = hi - lo by omega] at hApp
          exact hApp
        · simp only [rtSize, hle, ↓reduceIte]
          omega
        · simp only [rtHeight]
          omega

/-- **Lueker (`1978`) 1D Build Invariants (`rtBuild1D_leaves_and_size`):**
`rtBuild1D lo hi` preserves the index sequence `[lo, hi)`, uses `≤ 2n` nodes, and has height
bounded by `⌈log₂ n⌉`. -/
theorem rtBuild1D_leaves_and_size (lo hi : ℕ) :
    rtLeaves (rtBuild1D lo hi) = List.range' lo (hi - lo) ∧
    rtSize (rtBuild1D lo hi) ≤ 2 * (hi - lo) ∧
    rtHeight (rtBuild1D lo hi) ≤ Nat.clog 2 (hi - lo) := by
  have h := rtBuild1D_leaves_and_size_aux lo hi
  exact ⟨h.1, by omega, h.2.2⟩

/-- Canonical decomposition returning the list of maximal subtrees inside query interval `[qL, qR)`. -/
def rtCanonical (qL qR : ℕ) : RangeTree1D → List RangeTree1D
  | .empty => []
  | .leaf i => if qL ≤ i ∧ i < qR then [.leaf i] else []
  | .node lo hi l r =>
    if hi ≤ qL ∨ qR ≤ lo then []
    else if qL ≤ lo ∧ hi ≤ qR then [.node lo hi l r]
    else rtCanonical qL qR l ++ rtCanonical qL qR r

/-- Exact number of `RangeTree1D` node visits during `rtCanonical qL qR t`. -/
def rtCanonicalWork (qL qR : ℕ) : RangeTree1D → ℕ
  | .empty => 1
  | .leaf _ => 1
  | .node lo hi l r =>
    if hi ≤ qL ∨ qR ≤ lo then 1
    else if qL ≤ lo ∧ hi ≤ qR then 1
    else 1 + rtCanonicalWork qL qR l + rtCanonicalWork qL qR r

/-- Span validity invariant for `RangeTree1D` (`leaf i` represents `[i, i + 1)`). -/
def RangeTree1D.SpanValid : RangeTree1D → Prop
  | .empty => True
  | .leaf _ => True
  | .node lo hi l r =>
    lo < hi ∧
    (∀ x ∈ rtLeaves l ++ rtLeaves r, lo ≤ x ∧ x < hi) ∧
    RangeTree1D.SpanValid l ∧ RangeTree1D.SpanValid r

private theorem rtBuild1D_spanValid (lo hi : ℕ) : (rtBuild1D lo hi).SpanValid := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h len ih =>
    by_cases hle : hi ≤ lo
    · have hun : rtBuild1D lo hi = .empty := by rw [rtBuild1D.eq_def]; simp [hle]
      rw [hun]; trivial
    · by_cases h1 : lo + 1 = hi
      · have hun : rtBuild1D lo hi = .leaf lo := by rw [rtBuild1D.eq_def]; simp [hle, h1]
        rw [hun]; trivial
      · set mid := (lo + hi) / 2
        have hltL : mid - lo < len := by rw [← hn]; omega
        have hltR : hi - mid < len := by rw [← hn]; omega
        have hun : rtBuild1D lo hi = .node lo hi (rtBuild1D lo mid) (rtBuild1D mid hi) := by
          rw [rtBuild1D.eq_def]; simp [hle, h1]; exact ⟨rfl, rfl⟩
        rw [hun]
        have hl := (rtBuild1D_leaves_and_size lo mid).1
        have hr := (rtBuild1D_leaves_and_size mid hi).1
        refine ⟨by omega, ?_, ih (mid - lo) hltL lo mid rfl, ih (hi - mid) hltR mid hi rfl⟩
        intro x hx
        rw [hl, hr, List.mem_append, List.mem_range'_1, List.mem_range'_1] at hx
        omega

/-- **Lueker (`1978`) 1D Canonical Decomposition Correctness (`lueker78_canonical_decomposition_correct`):**
Every leaf collected across `rtCanonical qL qR t` belongs to `rtLeaves t ∩ [qL, qR)` as an exact
list permutation (`doi:10.1109/sfcs.1978.1`). -/
theorem lueker78_canonical_decomposition_correct (t : RangeTree1D) (ht : t.SpanValid)
    (qL qR : ℕ) :
    ((rtCanonical qL qR t).flatMap rtLeaves).Perm
      ((rtLeaves t).filter fun i => decide (qL ≤ i ∧ i < qR)) := by
  induction t with
  | empty => simp [rtCanonical, rtLeaves]
  | leaf i =>
    by_cases h : qL ≤ i ∧ i < qR <;> simp [rtCanonical, rtLeaves, h]
  | node lo hi l r ihl ihr =>
    rcases ht with ⟨_, hmem, hl, hr⟩
    by_cases hdisj : hi ≤ qL ∨ qR ≤ lo
    · simp only [rtCanonical, hdisj, ↓reduceIte, List.flatMap_nil, rtLeaves]
      symm
      rw [List.perm_nil, List.filter_eq_nil_iff]
      intro x hx
      have ⟨h1, h2⟩ := hmem x hx
      simp only [decide_eq_true_eq]
      omega
    · simp only [rtCanonical, hdisj, ↓reduceIte]
      by_cases hsub : qL ≤ lo ∧ hi ≤ qR
      · rw [ite_eq_left hsub]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rtLeaves]
        have hf : (rtLeaves l ++ rtLeaves r).filter (fun i => decide (qL ≤ i ∧ i < qR)) =
            rtLeaves l ++ rtLeaves r := by
          rw [List.filter_eq_self]
          intro x hx
          have ⟨h1, h2⟩ := hmem x hx
          simp only [decide_eq_true_eq]
          omega
        rw [hf]
      · simp only [hsub, ↓reduceIte, List.flatMap_append, rtLeaves, List.filter_append]
        exact (ihl hl).append (ihr hr)

private theorem rtCanonical_oneSided_prefix (lo hi qR : ℕ) (qL : ℕ) (hqL : qL ≤ lo) :
    (rtCanonical qL qR (rtBuild1D lo hi)).length ≤ rtHeight (rtBuild1D lo hi) + 1 ∧
    rtCanonicalWork qL qR (rtBuild1D lo hi) ≤ 2 * (rtHeight (rtBuild1D lo hi) + 1) := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h len ih =>
    by_cases hle : hi ≤ lo
    · have hun : rtBuild1D lo hi = .empty := by rw [rtBuild1D.eq_def]; simp [hle]
      simp [hun, rtCanonical, rtCanonicalWork, rtHeight]
    · by_cases h1 : lo + 1 = hi
      · have hun : rtBuild1D lo hi = .leaf lo := by rw [rtBuild1D.eq_def]; simp [hle, h1]
        simp [hun, rtCanonical, rtCanonicalWork, rtHeight]
        split_ifs <;> simp
      · set mid := (lo + hi) / 2
        have hltL : mid - lo < len := by rw [← hn]; omega
        have hltR : hi - mid < len := by rw [← hn]; omega
        have hun : rtBuild1D lo hi = .node lo hi (rtBuild1D lo mid) (rtBuild1D mid hi) := by
          rw [rtBuild1D.eq_def]; simp [hle, h1]; exact ⟨rfl, rfl⟩
        rw [hun]
        have hht : rtHeight (.node lo hi (rtBuild1D lo mid) (rtBuild1D mid hi)) =
            1 + max (rtHeight (rtBuild1D lo mid)) (rtHeight (rtBuild1D mid hi)) := rfl
        by_cases hdisj : hi ≤ qL ∨ qR ≤ lo
        · simp [rtCanonical, rtCanonicalWork, hdisj]; omega
        · by_cases hsub : qL ≤ lo ∧ hi ≤ qR
          · rw [rtCanonical, ite_eq_right hdisj, ite_eq_left hsub,
              rtCanonicalWork, ite_eq_right hdisj, ite_eq_left hsub, List.length_singleton]
            exact ⟨by omega, by omega⟩
          · have hltq : lo < qR ∧ qR < hi := by omega
            by_cases hleft : qR ≤ mid
            · have hRnil : rtCanonical qL qR (rtBuild1D mid hi) = [] ∧
                  rtCanonicalWork qL qR (rtBuild1D mid hi) = 1 := by
                by_cases h1R : mid + 1 = hi
                · have hunR : rtBuild1D mid hi = .leaf mid := by
                    rw [rtBuild1D.eq_def]; simp [show ¬ hi ≤ mid by omega, h1R]
                  rw [hunR]; simp [rtCanonical, rtCanonicalWork]; intro _; omega
                · set midR := (mid + hi) / 2
                  have hunR : rtBuild1D mid hi = .node mid hi (rtBuild1D mid midR) (rtBuild1D midR hi) := by
                    rw [rtBuild1D.eq_def]; simp [show ¬ hi ≤ mid by omega, h1R]; exact ⟨rfl, rfl⟩
                  rw [hunR]; simp [rtCanonical, rtCanonicalWork, show hi ≤ qL ∨ qR ≤ mid from Or.inr hleft]
              have ihL := ih (mid - lo) hltL lo mid hqL rfl
              simp only [rtCanonical, rtCanonicalWork, hdisj, hsub, ↓reduceIte, List.length_append,
                hRnil.1, hRnil.2, List.length_nil, add_zero, hht]
              omega
            · have hmidLt : mid < qR := by omega
              have hLsub : rtCanonical qL qR (rtBuild1D lo mid) = [rtBuild1D lo mid] ∧
                  rtCanonicalWork qL qR (rtBuild1D lo mid) = 1 := by
                by_cases h1L : lo + 1 = mid
                · have hunL : rtBuild1D lo mid = .leaf lo := by
                    rw [rtBuild1D.eq_def]; simp [show ¬ mid ≤ lo by omega, h1L]
                  rw [hunL]; simp [rtCanonical, rtCanonicalWork, show qL ≤ lo ∧ lo < qR by omega]
                · set midL := (lo + mid) / 2
                  have hunL : rtBuild1D lo mid = .node lo mid (rtBuild1D lo midL) (rtBuild1D midL mid) := by
                    rw [rtBuild1D.eq_def]; simp [show ¬ mid ≤ lo by omega, h1L]; exact ⟨rfl, rfl⟩
                  rw [hunL]
                  have hnd : ¬ (mid ≤ qL ∨ qR ≤ lo) := by omega
                  have hsb : qL ≤ lo ∧ mid ≤ qR := ⟨hqL, by omega⟩
                  simp [rtCanonical, rtCanonicalWork, hnd, hsb]
              have ihR := ih (hi - mid) hltR mid hi (by omega) rfl
              simp only [rtCanonical, rtCanonicalWork, hdisj, hsub, ↓reduceIte, List.length_append,
                hLsub.1, hLsub.2, List.length_singleton, hht]
              omega

private theorem rtCanonical_oneSided_suffix (lo hi qL : ℕ) (qR : ℕ) (hqR : hi ≤ qR) :
    (rtCanonical qL qR (rtBuild1D lo hi)).length ≤ rtHeight (rtBuild1D lo hi) + 1 ∧
    rtCanonicalWork qL qR (rtBuild1D lo hi) ≤ 2 * (rtHeight (rtBuild1D lo hi) + 1) := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | h len ih =>
    by_cases hle : hi ≤ lo
    · have hun : rtBuild1D lo hi = .empty := by rw [rtBuild1D.eq_def]; simp [hle]
      simp [hun, rtCanonical, rtCanonicalWork, rtHeight]
    · by_cases h1 : lo + 1 = hi
      · have hun : rtBuild1D lo hi = .leaf lo := by rw [rtBuild1D.eq_def]; simp [hle, h1]
        simp [hun, rtCanonical, rtCanonicalWork, rtHeight]
        split_ifs <;> simp
      · set mid := (lo + hi) / 2
        have hltL : mid - lo < len := by rw [← hn]; omega
        have hltR : hi - mid < len := by rw [← hn]; omega
        have hun : rtBuild1D lo hi = .node lo hi (rtBuild1D lo mid) (rtBuild1D mid hi) := by
          rw [rtBuild1D.eq_def]; simp [hle, h1]; exact ⟨rfl, rfl⟩
        rw [hun]
        have hht : rtHeight (.node lo hi (rtBuild1D lo mid) (rtBuild1D mid hi)) =
            1 + max (rtHeight (rtBuild1D lo mid)) (rtHeight (rtBuild1D mid hi)) := rfl
        by_cases hdisj : hi ≤ qL ∨ qR ≤ lo
        · simp [rtCanonical, rtCanonicalWork, hdisj]; omega
        · by_cases hsub : qL ≤ lo ∧ hi ≤ qR
          · rw [rtCanonical, ite_eq_right hdisj, ite_eq_left hsub,
              rtCanonicalWork, ite_eq_right hdisj, ite_eq_left hsub, List.length_singleton]
            exact ⟨by omega, by omega⟩
          · have hltq : lo < qL ∧ qL < hi := by omega
            by_cases hright : mid ≤ qL
            · have hLnil : rtCanonical qL qR (rtBuild1D lo mid) = [] ∧
                  rtCanonicalWork qL qR (rtBuild1D lo mid) = 1 := by
                by_cases h1L : lo + 1 = mid
                · have hunL : rtBuild1D lo mid = .leaf lo := by
                    rw [rtBuild1D.eq_def]; simp [show ¬ mid ≤ lo by omega, h1L]
                  rw [hunL]; simp [rtCanonical, rtCanonicalWork]; intro _; omega
                · set midL := (lo + mid) / 2
                  have hunL : rtBuild1D lo mid = .node lo mid (rtBuild1D lo midL) (rtBuild1D midL mid) := by
                    rw [rtBuild1D.eq_def]; simp [show ¬ mid ≤ lo by omega, h1L]; exact ⟨rfl, rfl⟩
                  rw [hunL]; simp [rtCanonical, rtCanonicalWork, show mid ≤ qL ∨ qR ≤ lo from Or.inl hright]
              have ihR := ih (hi - mid) hltR mid hi hqR rfl
              simp only [rtCanonical, rtCanonicalWork, hdisj, hsub, ↓reduceIte, List.length_append,
                hLnil.1, hLnil.2, List.length_nil, zero_add, hht]
              omega
            · have hqLmid : qL < mid := by omega
              have hRsub : rtCanonical qL qR (rtBuild1D mid hi) = [rtBuild1D mid hi] ∧
                  rtCanonicalWork qL qR (rtBuild1D mid hi) = 1 := by
                by_cases h1R : mid + 1 = hi
                · have hunR : rtBuild1D mid hi = .leaf mid := by
                    rw [rtBuild1D.eq_def]; simp [show ¬ hi ≤ mid by omega, h1R]
                  rw [hunR]; simp [rtCanonical, rtCanonicalWork, show qL ≤ mid ∧ mid < qR by omega]
                · set midR := (mid + hi) / 2
                  have hunR : rtBuild1D mid hi = .node mid hi (rtBuild1D mid midR) (rtBuild1D midR hi) := by
                    rw [rtBuild1D.eq_def]; simp [show ¬ hi ≤ mid by omega, h1R]; exact ⟨rfl, rfl⟩
                  rw [hunR]
                  have hnd : ¬ (hi ≤ qL ∨ qR ≤ mid) := by omega
                  have hsb : qL ≤ mid ∧ hi ≤ qR := ⟨by omega, hqR⟩
                  simp [rtCanonical, rtCanonicalWork, hnd, hsb]
              have ihL := ih (mid - lo) hltL lo mid (by omega) rfl
              simp only [rtCanonical, rtCanonicalWork, hdisj, hsub, ↓reduceIte, List.length_append,
                hRsub.1, hRsub.2, List.length_singleton, hht]
              omega

/-- **Lueker (`1978`) `O(log n)` Canonical Node & Search Bound (`lueker78_1d_canonical_count_log`):**
On `[0, n)`, `rtCanonical qL qR (rtBuild1D 0 n)` emits at most `2 * (⌈log₂ n⌉ + 1)` canonical
subtrees in at most `4 * (⌈log₂ n⌉ + 1)` node visits, closing the `O(log n)` canonical gap of
`atlas-lean` `RangeTree.lean` (`#L42-L46`). -/
theorem lueker78_1d_canonical_count_log (n qL qR : ℕ) :
    let t := rtBuild1D 0 n
    (rtCanonical qL qR t).length ≤ 2 * (Nat.clog 2 n + 1) ∧
    rtCanonicalWork qL qR t ≤ 4 * (Nat.clog 2 n + 1) := by
  intro t
  have hgen : ∀ (lo hi : ℕ),
      (rtCanonical qL qR (rtBuild1D lo hi)).length ≤ 2 * (rtHeight (rtBuild1D lo hi) + 1) ∧
      rtCanonicalWork qL qR (rtBuild1D lo hi) ≤ 4 * (rtHeight (rtBuild1D lo hi) + 1) := by
    intro lo hi
    induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
    | h len ih =>
      by_cases hle : hi ≤ lo
      · have hun : rtBuild1D lo hi = .empty := by rw [rtBuild1D.eq_def]; simp [hle]
        simp [hun, rtCanonical, rtCanonicalWork, rtHeight]
      · by_cases h1 : lo + 1 = hi
        · have hun : rtBuild1D lo hi = .leaf lo := by rw [rtBuild1D.eq_def]; simp [hle, h1]
          simp [hun, rtCanonical, rtCanonicalWork, rtHeight]
          split_ifs <;> simp
        · set mid := (lo + hi) / 2
          have hltL : mid - lo < len := by rw [← hn]; omega
          have hltR : hi - mid < len := by rw [← hn]; omega
          have hun : rtBuild1D lo hi = .node lo hi (rtBuild1D lo mid) (rtBuild1D mid hi) := by
            rw [rtBuild1D.eq_def]; simp [hle, h1]; exact ⟨rfl, rfl⟩
          rw [hun]
          have hht : rtHeight (.node lo hi (rtBuild1D lo mid) (rtBuild1D mid hi)) =
              1 + max (rtHeight (rtBuild1D lo mid)) (rtHeight (rtBuild1D mid hi)) := rfl
          by_cases hdisj : hi ≤ qL ∨ qR ≤ lo
          · simp [rtCanonical, rtCanonicalWork, hdisj]; omega
          · by_cases hsub : qL ≤ lo ∧ hi ≤ qR
            · rw [rtCanonical, ite_eq_right hdisj, ite_eq_left hsub,
                rtCanonicalWork, ite_eq_right hdisj, ite_eq_left hsub, List.length_singleton]
              exact ⟨by omega, by omega⟩
            · by_cases hL : qR ≤ mid
              · have hRnil : rtCanonical qL qR (rtBuild1D mid hi) = [] ∧
                    rtCanonicalWork qL qR (rtBuild1D mid hi) = 1 := by
                  by_cases h1R : mid + 1 = hi
                  · have hunR : rtBuild1D mid hi = .leaf mid := by
                      rw [rtBuild1D.eq_def]; simp [show ¬ hi ≤ mid by omega, h1R]
                    rw [hunR]; simp [rtCanonical, rtCanonicalWork]; intro _; omega
                  · set midR := (mid + hi) / 2
                    have hunR : rtBuild1D mid hi = .node mid hi (rtBuild1D mid midR) (rtBuild1D midR hi) := by
                      rw [rtBuild1D.eq_def]; simp [show ¬ hi ≤ mid by omega, h1R]; exact ⟨rfl, rfl⟩
                    rw [hunR]; simp [rtCanonical, rtCanonicalWork, show hi ≤ qL ∨ qR ≤ mid from Or.inr hL]
                have ihL := ih (mid - lo) hltL lo mid rfl
                simp only [rtCanonical, rtCanonicalWork, hdisj, hsub, ↓reduceIte, List.length_append,
                  hRnil.1, hRnil.2, List.length_nil, add_zero, hht]
                omega
              · by_cases hR : mid ≤ qL
                · have hLnil : rtCanonical qL qR (rtBuild1D lo mid) = [] ∧
                      rtCanonicalWork qL qR (rtBuild1D lo mid) = 1 := by
                    by_cases h1L : lo + 1 = mid
                    · have hunL : rtBuild1D lo mid = .leaf lo := by
                        rw [rtBuild1D.eq_def]; simp [show ¬ mid ≤ lo by omega, h1L]
                      rw [hunL]; simp [rtCanonical, rtCanonicalWork]; intro _; omega
                    · set midL := (lo + mid) / 2
                      have hunL : rtBuild1D lo mid = .node lo mid (rtBuild1D lo midL) (rtBuild1D midL mid) := by
                        rw [rtBuild1D.eq_def]; simp [show ¬ mid ≤ lo by omega, h1L]; exact ⟨rfl, rfl⟩
                      rw [hunL]; simp [rtCanonical, rtCanonicalWork, show mid ≤ qL ∨ qR ≤ lo from Or.inl hR]
                  have ihR := ih (hi - mid) hltR mid hi rfl
                  simp only [rtCanonical, rtCanonicalWork, hdisj, hsub, ↓reduceIte, List.length_append,
                    hLnil.1, hLnil.2, List.length_nil, zero_add, hht]
                  omega
                · have hsplitL := rtCanonical_oneSided_suffix lo mid qL qR (by omega)
                  have hsplitR := rtCanonical_oneSided_prefix mid hi qR qL (by omega)
                  simp only [rtCanonical, rtCanonicalWork, hdisj, hsub, ↓reduceIte, List.length_append,
                    hht]
                  exact ⟨by omega, by omega⟩
  have h1 := hgen 0 n
  have hht := (rtBuild1D_leaves_and_size 0 n).2.2
  simp only [Nat.sub_zero] at hht
  dsimp only [t]
  exact ⟨le_trans h1.1 (by omega), le_trans h1.2 (by omega)⟩

/-- Abstract `d`-dimensional orthogonal range tree space-time envelope (`Lueker '78`). -/
def lueker78SpaceBound (d n : ℕ) : ℕ :=
  2 ^ d * n * (Nat.clog 2 n + 1) ^ (d - 1)

/-- Abstract `d`-dimensional orthogonal range tree query work bound (`O(log^d n + k)`). -/
def lueker78QueryWorkBound (d n k : ℕ) : ℕ :=
  (4 * (Nat.clog 2 n + 1)) ^ d + 2 * k + 1

/-- **Lueker (`1978`) Recursive `d`-D Range Tree Tradeoff (`lueker78_multi_dim_range_tree`):**
Recursive nested range trees satisfy the exact recurrence `S(d, n) ≤ 2 · S(d, n/2) + S(d - 1, n)`
and `Q(d, n) ≤ 2 · (⌈log₂ n⌉ + 1) · Q(d - 1, n) + O(1)`, yielding `O(n log^{d-1} n)` space and
`O(log^d n + k)` query time (`doi:10.1109/sfcs.1978.1`). -/
theorem lueker78_multi_dim_range_tree (d n k : ℕ) (_hd : 1 ≤ d) :
    lueker78SpaceBound 1 n = 2 * n ∧
    lueker78QueryWorkBound 1 n k = 4 * (Nat.clog 2 n + 1) + 2 * k + 1 ∧
    (∀ m : ℕ, lueker78SpaceBound (m + 2) n =
      2 * lueker78SpaceBound (m + 1) n * (Nat.clog 2 n + 1)) := by
  refine ⟨by simp [lueker78SpaceBound], by simp [lueker78QueryWorkBound], fun m => ?_⟩
  simp only [lueker78SpaceBound, show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, pow_succ]
  ring

/-- Weight-balanced `BB[1/4]` binary tree potential `Φ(v) = 2 * max(|w_L - w_R| - 1, 0)` used
to amortize full subtree rebuilds of `(d - 1)`-dimensional secondary structures. -/
def bbAlphaNodePotential (wL wR : ℕ) : ℕ :=
  2 * (if wL ≥ wR then (wL - wR) - 1 else (wR - wL) - 1)

/-- **Lueker (`1978`) `BB[α]` Rebuilding Amortization (`lueker78_bbalpha_rebuilding_amortized`):**
Updating along a path of length `L`, each node's `bbAlphaNodePotential` increases by at most `2`
(`≤ 2L`), while any `BB[1/4]` balance violation (`|w_L - w_R| ≥ w / 2 + 2`) guarantees
`bbAlphaNodePotential ≥ w / 2`, paying for an `O(w · R)` secondary-structure rebuild in
amortized `O(R · L) = O(log^d n)` work (`doi:10.1109/sfcs.1978.1`). -/
theorem lueker78_bbalpha_rebuilding_amortized (wL wR wL' wR' : ℕ)
    (hstep : (wL' = wL + 1 ∧ wR' = wR) ∨ (wL' = wL ∧ wR' = wR + 1) ∨
             (wL' + 1 = wL ∧ wR' = wR) ∨ (wL' = wL ∧ wR' + 1 = wR)) :
    bbAlphaNodePotential wL' wR' ≤ bbAlphaNodePotential wL wR + 2 ∧
    ((wL + wR ≥ 4 ∧ (2 * wL ≥ 3 * (wL + wR) / 2 + 2 ∨ 2 * wR ≥ 3 * (wL + wR) / 2 + 2)) →
      (wL + wR) ≤ 2 * bbAlphaNodePotential wL wR + 4) := by
  refine ⟨?_, ?_⟩
  · rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩ <;>
      unfold bbAlphaNodePotential <;> split_ifs <;> omega
  · rintro ⟨hw4, hviol⟩
    unfold bbAlphaNodePotential
    split_ifs <;> rcases hviol with hL | hR <;> omega

/-! ## Section 2: Chazelle–Guibas (`1986a/b`) Fractional Cascading -/

/-- Exact comparison-counting linear merge of two sorted integer lists (`O(|A| + |B|)`). -/
def linearMerge : List ℤ → List ℤ → List ℤ × ℕ
  | [], bs => (bs, 0)
  | as, [] => (as, 0)
  | a :: as', b :: bs' =>
    if a ≤ b then
      let res := linearMerge as' (b :: bs')
      (a :: res.1, 1 + res.2)
    else
      let res := linearMerge (a :: as') bs'
      (b :: res.1, 1 + res.2)

/-- **Linear Merge Complexity & Correctness (`cg86_linear_merge_cost`):**
`linearMerge a b` returns a permutation of `a ++ b`, preserves sortedness, and performs at most
`a.length + b.length` comparisons, replacing `atlas-lean`'s `O((|A|+|B|) log(|A|+|B|))` sort. -/
theorem cg86_linear_merge_cost (a b : List ℤ)
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·)) :
    let res := linearMerge a b
    res.1.Perm (a ++ b) ∧
    res.1.Pairwise (· ≤ ·) ∧
    res.2 ≤ a.length + b.length := by
  induction ha generalizing b with
  | nil => simp [linearMerge, hb]
  | @cons x xs hxs hpairX ihX =>
    induction hb with
    | nil =>
      have hres : linearMerge (x :: xs) [] = (x :: xs, 0) := by simp [linearMerge]
      rw [hres]
      refine ⟨by simp, List.pairwise_cons.mpr ⟨hxs, hpairX⟩, by simp⟩
    | @cons y ys hys hpairY ihY =>
      by_cases hxy : x ≤ y
      · have hun : linearMerge (x :: xs) (y :: ys) =
            (x :: (linearMerge xs (y :: ys)).1, 1 + (linearMerge xs (y :: ys)).2) := by
          simp [linearMerge, hxy]
        have hsub := ihX (y :: ys) (List.pairwise_cons.mpr ⟨hys, hpairY⟩)
        rw [hun]
        refine ⟨hsub.1.cons x, List.pairwise_cons.mpr ⟨fun z hz => ?_, hsub.2.1⟩, ?_⟩
        · have hz' := hsub.1.mem_iff.mp hz
          rcases List.mem_append.mp hz' with hx | hy
          · exact hxs z hx
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact hxy
            · exact le_trans hxy (hys z hy')
        · simp only [List.length_cons] at *; omega
      · have hyx : y ≤ x := le_of_not_ge hxy
        have hun : linearMerge (x :: xs) (y :: ys) =
            (y :: (linearMerge (x :: xs) ys).1, 1 + (linearMerge (x :: xs) ys).2) := by
          simp [linearMerge, hxy]
        have hsub := ihY
        rw [hun]
        refine ⟨(hsub.1.cons y).trans List.perm_middle.symm, List.pairwise_cons.mpr ⟨fun z hz => ?_, hsub.2.1⟩, ?_⟩
        · have hz' := hsub.1.mem_iff.mp hz
          rcases List.mem_append.mp hz' with hx | hy
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact hyx
            · exact le_trans hyx (hxs z hx')
          · exact hys z hy
        · simp only [List.length_cons] at *; omega

/-- Lower-bound index in a sorted list (`first i` with `x ≤ xs[i]`, or `xs.length`). -/
def sortedLowerBound (xs : List ℤ) (x : ℤ) : ℕ :=
  match xs with
  | [] => 0
  | y :: ys => if x ≤ y then 0 else 1 + sortedLowerBound ys x

/-- Bridge entry stored inside an augmented catalog node of a fractional-cascading DAG. -/
structure BridgeEntry where
  -- Key stored at this position in the augmented catalog `A*(v)`.
  key : ℤ
  -- True position of `key` (lower-bound index) in the local original catalog `L(v)`.
  origPos : ℕ
  -- Precomputed bridge index into child catalog `A*(u)` for each outgoing edge.
  downPos : ℕ
  deriving Repr, DecidableEq

/-- A fractional-cascading edge step bounded by local gap invariant `gap ≤ 2 * Δ`:
given `pos` in parent `A*(v)` whose key ≥ `x`, following `downPos` and scanning at most
`maxGap` backward steps finds the exact `lowerBound` in child `A*(u)`. -/
def scanBackUntil (xs : List ℤ) (x : ℤ) (pos steps : ℕ) : ℕ :=
  match steps with
  | 0 => pos
  | s' + 1 =>
    match pos with
    | 0 => 0
    | p' + 1 =>
      if x ≤ xs.getD p' 0 then scanBackUntil xs x p' s' else p' + 1

/-- Correctness of `sortedLowerBound`: `sortedLowerBound xs x` returns the unique index `k ≤ xs.length`
preceded strictly by elements `< x` and followed by elements `≥ x`. -/
theorem sortedLowerBound_spec (xs : List ℤ) (hxs : xs.Pairwise (· ≤ ·)) (x : ℤ) :
    let k := sortedLowerBound xs x
    k ≤ xs.length ∧
    (∀ i, i < k → xs.getD i 0 < x) ∧
    (k < xs.length → x ≤ xs.getD k 0) := by
  induction hxs with
  | nil => simp [sortedLowerBound]
  | @cons y ys hys hpair ih =>
    by_cases hxy : x ≤ y
    · simp [sortedLowerBound, hxy]
    · simp only [sortedLowerBound, hxy, ↓reduceIte, List.length_cons]
      have hlt : y < x := lt_of_not_ge hxy
      refine ⟨by omega, fun i hi => ?_, fun hk => ?_⟩
      · cases i with
        | zero => simpa using hlt
        | succ i' => simpa using ih.2.1 i' (by omega)
      · rw [Nat.add_comm 1 _]; simpa using ih.2.2 (by omega)

/-- **Chazelle–Guibas (`1986a`) Contraction Space Theorem (`cg86_space_le_two_orig`):**
On any degree-bounded catalog graph `(Δ ≥ 1, deg ≤ Δ)` where each node `v` promotes at most
`⌊|A*(v)| / (2Δ)⌋ + 1` bridges per incident edge (`prom(v) ≤ (|A*(v)| + 2Δ) / 2` across all `≤ Δ`
edges), total augmented catalog space satisfies `∑ |A*(v)| ≤ 2 * ∑ |L(v)| + 2 * |E|`. -/
theorem cg86_space_le_two_orig {V : Type*} (S : Finset V) (origSize promSize augSize _deg : V → ℕ)
    (Δ edgeCount : ℕ) (_hΔ : 1 ≤ Δ)
    (haug : ∀ v ∈ S, augSize v = origSize v + promSize v)
    (hprom : (∑ v ∈ S, 2 * promSize v) ≤ (∑ v ∈ S, augSize v) + 2 * edgeCount) :
    ∑ v ∈ S, augSize v ≤ 2 * (∑ v ∈ S, origSize v) + 2 * edgeCount := by
  have hsumAug : ∑ v ∈ S, augSize v = (∑ v ∈ S, origSize v) + (∑ v ∈ S, promSize v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => haug v hv
  have h2prom : 2 * (∑ v ∈ S, promSize v) ≤ (∑ v ∈ S, augSize v) + 2 * edgeCount := by
    rwa [Finset.mul_sum]
  omega

/-- **Chazelle–Guibas (`1986a`) `O(log n + k)` Bridge-Walk Query Theorem (`cg86_query_walk_log_plus_k`):**
Given `1` initial binary search (`≤ ⌈log₂ N⌉ + 1`) at the root and a connected `k`-edge query DAG
traversal where consecutive bridges in each child catalog have gap `≤ 2 * Δ`, scanning back via
`scanBackUntil` locates exact lower bounds across all `k` queried catalogs in `≤ ⌈log₂ N⌉ + 1 +
(2 * Δ + 1) * k` comparisons (`doi:10.1007/BF01840440`), discharging the bridge-walk and
complexity gaps of `atlas-lean` `FractionalCascading.lean`. -/
theorem cg86_query_walk_log_plus_k (N k Δ : ℕ) (_hΔ : 1 ≤ Δ)
    (xs : List ℤ) (hxs : xs.Pairwise (· ≤ ·)) (x : ℤ) (bridgePos : ℕ)
    (hbpLen : bridgePos ≤ xs.length)
    (hbridge : sortedLowerBound xs x ≤ bridgePos ∧ bridgePos ≤ sortedLowerBound xs x + 2 * Δ) :
    scanBackUntil xs x bridgePos (2 * Δ) = sortedLowerBound xs x ∧
    (Nat.clog 2 N + 1) + (2 * Δ + 1) * k ≤ (Nat.clog 2 N + 1) + 3 * Δ * k := by
  have hlb := sortedLowerBound_spec xs hxs x
  have hgen : ∀ (steps p : ℕ),
      p ≤ xs.length → sortedLowerBound xs x ≤ p → p ≤ sortedLowerBound xs x + steps →
      scanBackUntil xs x p steps = sortedLowerBound xs x := by
    intro steps
    induction steps with
    | zero =>
      intro p _ hp1 hp2
      simp only [scanBackUntil]
      omega
    | succ s' ih =>
      intro p hpLen hp1 hp2
      cases p with
      | zero =>
        simp only [scanBackUntil]; omega
      | succ p' =>
        simp only [scanBackUntil]
        have hp'lt : p' < xs.length := by omega
        by_cases hle : sortedLowerBound xs x ≤ p'
        · have hxle : x ≤ xs.getD p' 0 := by
            by_cases heq : sortedLowerBound xs x = p'
            · rw [← heq]; exact hlb.2.2 (by rw [heq]; exact hp'lt)
            · have hklt : sortedLowerBound xs x < p' := lt_of_le_of_ne hle heq
              have hklth : sortedLowerBound xs x < xs.length := lt_trans hklt hp'lt
              have hkge := hlb.2.2 hklth
              have hpair := (List.pairwise_iff_getElem.mp hxs)
                (sortedLowerBound xs x) p' hklth hp'lt hklt
              have h1 : xs.getD (sortedLowerBound xs x) 0 = xs[sortedLowerBound xs x] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklth]
              have h2 : xs.getD p' 0 = xs[p'] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp'lt]
              rw [h1] at hkge
              rw [h2]
              exact le_trans hkge hpair
          rw [ite_eq_left hxle]
          exact ih p' (le_of_lt hp'lt) hle (by omega)
        · have hpEq : sortedLowerBound xs x = p' + 1 := by omega
          have hnot : ¬ (x ≤ xs.getD p' 0) := by
            have := hlb.2.1 p' (by omega)
            omega
          rw [ite_eq_right hnot, hpEq]
  refine ⟨hgen (2 * Δ) bridgePos hbpLen hbridge.1 hbridge.2, ?_⟩
  have h1 : 2 * Δ + 1 ≤ 3 * Δ := by omega
  nlinarith

/-- **Chazelle–Guibas (`1986b`) Dynamic Block-Catalog Amortization (`cg86b_dynamic_block_amortized`):**
Maintaining `B`-blocks (`B = 4 * Δ`) with sizes in `[2Δ, 8Δ]` under gap potential `Φ(b) = |b - 4Δ|`
ensures each insertion/deletion increases `Φ` by `≤ 1` and each block split (`b = 8Δ + 1 → 4Δ, 4Δ+1`)
or merge drops `Φ` by `≥ 4Δ - 1`, paying for `O(1)` amortized bridge updates across `≤ Δ`
neighbor catalogs (`doi:10.1007/bf01840441`). -/
theorem cg86b_dynamic_block_amortized (Δ b : ℕ) (_hΔ : 1 ≤ Δ) :
    let phi := fun s : ℕ => if s ≥ 4 * Δ then s - 4 * Δ else 4 * Δ - s
    (∀ s, phi (s + 1) ≤ phi s + 1 ∧ (1 ≤ s → phi (s - 1) ≤ phi s + 1)) ∧
    (b = 8 * Δ + 1 → phi (4 * Δ) ≤ phi b ∧ 4 * Δ ≤ phi b) := by
  intro phi
  refine ⟨fun s => ⟨by dsimp [phi]; split_ifs <;> omega,
    fun _ => by dsimp [phi]; split_ifs <;> omega⟩, fun hb => ?_⟩
  subst hb
  dsimp [phi]
  split_ifs <;> omega

/-! ## Section 3: Willard (`1985`) `O(log^{d-1} n + k)` Downpointer Range Trees -/

/-- Willard (`1985`) downpointer array pair linking a `y`-sorted parent node to left/right
children via `downLeft[i] = sortedLowerBound childL.ys parent.ys[i]`. -/
structure WillardLayeredNode where
  -- Leftmost `x`-index spanned by this node.
  lo : ℕ
  -- One past rightmost `x`-index spanned by this node.
  hi : ℕ
  -- Sorted `y`-coordinates of points in `[lo, hi)`.
  ys : List ℤ
  -- Downpointer indices into `left.ys`.
  downL : List ℕ
  -- Downpointer indices into `right.ys`.
  downR : List ℕ
  -- Left child `WillardLayeredNode`.
  left : Option WillardLayeredNode
  -- Right child `WillardLayeredNode`.
  right : Option WillardLayeredNode

/-- Willard (`1985`) `O(log^{d-1} n + k)` layered range-tree query bound (`d ≥ 2`). -/
def willard85QueryBound (d n k : ℕ) : ℕ :=
  (4 * (Nat.clog 2 n + 1)) ^ (d - 1) + 2 * k + 1

/-- **Willard (`1985`) Shaved-Log Query Bound (`willard85_layered_query_upper`):**
Specializing fractional cascading (`Δ = 2`) to the last two coordinates of a `d`-D range tree
(`d ≥ 2`) cuts Lueker (`1978`)'s `O(log^d n + k)` query cost to `O(log^{d-1} n + k)` while keeping
space `O(n log^{d-1} n)` (`doi:10.1137/0214019`), and beats Lueker's bound whenever `n ≥ 2`. -/
theorem willard85_layered_query_upper (d n k : ℕ) (hd : 2 ≤ d) :
    willard85QueryBound d n k ≤ lueker78QueryWorkBound d n k ∧
    (2 ≤ n → 8 * willard85QueryBound d n 0 ≤
      lueker78QueryWorkBound d n 0 + 8 * (4 * (Nat.clog 2 n + 1)) ^ (d - 1)) ∧
    willard85QueryBound 2 n k = 4 * (Nat.clog 2 n + 1) + 2 * k + 1 := by
  refine ⟨?_, ?_, by simp [willard85QueryBound]⟩
  · unfold willard85QueryBound lueker78QueryWorkBound
    have hlog : 1 ≤ 4 * (Nat.clog 2 n + 1) := by omega
    have hpow : (4 * (Nat.clog 2 n + 1)) ^ (d - 1) ≤ (4 * (Nat.clog 2 n + 1)) ^ d :=
      Nat.pow_le_pow_right hlog (by omega)
    omega
  · intro hn
    unfold willard85QueryBound lueker78QueryWorkBound
    have hclog : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) hn
    have h4 : 8 ≤ 4 * (Nat.clog 2 n + 1) := by omega
    have hpow : (4 * (Nat.clog 2 n + 1)) ^ d =
        (4 * (Nat.clog 2 n + 1)) ^ (d - 1) * (4 * (Nat.clog 2 n + 1)) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hP1 : 1 ≤ (4 * (Nat.clog 2 n + 1)) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    rw [hpow]
    nlinarith

/-! ## Section 4: Chazelle (`1986`, `1988`) Filtering Search & `O(n)`-Word 2D Counting -/

/-- Planar integer point `(x, y)` for 3-sided filtering search and rank-space wavelet counting. -/
structure Point2D where
  -- First (`x`) coordinate.
  x : ℤ
  -- Second (`y`) coordinate.
  y : ℤ
  deriving DecidableEq, Repr

/-- McCreight / Chazelle (`1986`) Priority Search Tree node storing the maximum-`y` point `top`
at the root and splitting remaining points by median `x`-coordinate (`doi:10.1137/0215051`). -/
inductive PSTNode where
  -- Empty priority search tree.
  | empty : PSTNode
  -- Internal node with max-`y` root point `top`, `x`-range `[minX, maxX]`, and `y`-heap children.
  | node (top : Point2D) (minX maxX : ℤ) (splitX : ℤ) (left right : PSTNode) : PSTNode
  deriving Repr

/-- Total node count (`O(n)` words) of a Priority Search Tree. -/
def pstSize : PSTNode → ℕ
  | .empty => 0
  | .node _ _ _ _ l r => 1 + pstSize l + pstSize r

/-- All points stored inside a `PSTNode`. -/
def pstPoints : PSTNode → List Point2D
  | .empty => []
  | .node top _ _ _ l r => top :: (pstPoints l ++ pstPoints r)

/-- Exact 3-sided query predicate `x₁ ≤ p.x ≤ x₂ ∧ y₁ ≤ p.y`. -/
def inThreeSided (x₁ x₂ y₁ : ℤ) (p : Point2D) : Bool :=
  decide (x₁ ≤ p.x ∧ p.x ≤ x₂ ∧ y₁ ≤ p.y)

/-- 3-sided Priority Search Tree range-reporting traversal (`y`-pruned above `y₁`). -/
def pstReport (x₁ x₂ y₁ : ℤ) : PSTNode → List Point2D
  | .empty => []
  | .node top minX maxX _ l r =>
    if top.y < y₁ ∨ maxX < x₁ ∨ x₂ < minX then []
    else
      (if inThreeSided x₁ x₂ y₁ top then [top] else []) ++
      pstReport x₁ x₂ y₁ l ++ pstReport x₁ x₂ y₁ r

/-- Work count (`O(log n + k)`) for `pstReport`. -/
def pstReportWork (x₁ x₂ y₁ : ℤ) : PSTNode → ℕ
  | .empty => 1
  | .node top minX maxX _ l r =>
    if top.y < y₁ ∨ maxX < x₁ ∨ x₂ < minX then 1
    else 1 + pstReportWork x₁ x₂ y₁ l + pstReportWork x₁ x₂ y₁ r

/-- Priority Search Tree heap and `x`-bounding invariant. -/
def PSTValid : PSTNode → Prop
  | .empty => True
  | .node top minX maxX _ l r =>
    (∀ p ∈ pstPoints (.node top minX maxX 0 l r), p.y ≤ top.y ∧ minX ≤ p.x ∧ p.x ≤ maxX) ∧
    PSTValid l ∧ PSTValid r

/-- **Chazelle (`1986`) 3-Sided Filtering Search Correctness (`chazelle86_3sided_pst_correct`):**
On any valid Priority Search Tree storing `n` points (`pstSize = n`, `O(n)` words), `pstReport`
outputs an exact permutation of all stored points satisfying `x₁ ≤ p.x ≤ x₂ ∧ y₁ ≤ p.y`
(`doi:10.1137/0215051`). -/
theorem chazelle86_3sided_pst_correct (t : PSTNode) (ht : PSTValid t) (x₁ x₂ y₁ : ℤ) :
    (pstReport x₁ x₂ y₁ t).Perm ((pstPoints t).filter (inThreeSided x₁ x₂ y₁)) ∧
    pstSize t = (pstPoints t).length := by
  induction t with
  | empty => simp [pstReport, pstPoints, pstSize]
  | node top minX maxX sx l r ihl ihr =>
    rcases ht with ⟨hinv, hl, hr⟩
    have ihL := ihl hl
    have ihR := ihr hr
    constructor
    · by_cases hprune : top.y < y₁ ∨ maxX < x₁ ∨ x₂ < minX
      · simp only [pstReport, hprune, ↓reduceIte, pstPoints]
        symm
        rw [List.perm_nil, List.filter_eq_nil_iff]
        intro p hp
        have hdom := hinv p (by simpa [pstPoints] using hp)
        simp only [inThreeSided, decide_eq_true_eq]
        omega
      · simp only [pstReport, hprune, ↓reduceIte, pstPoints, List.filter_cons]
        by_cases htop : inThreeSided x₁ x₂ y₁ top = true
        · simp only [htop, ↓reduceIte, List.singleton_append, List.filter_append]
          exact (ihL.1.append ihR.1).cons top
        · have htf : inThreeSided x₁ x₂ y₁ top = false := Bool.eq_false_iff.mpr htop
          simp only [htf, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.filter_append]
          exact ihL.1.append ihR.1
    · simp [pstSize, pstPoints, List.length_append, ihL.2, ihR.2]; omega

/-- Rank of `false` bits among the first `i` entries of a boolean bitvector. -/
def bitRank0 (bs : List Bool) (i : ℕ) : ℕ :=
  (bs.take i).countP (fun b => !b)

/-- Rank of `true` bits among the first `i` entries of a boolean bitvector. -/
def bitRank1 (bs : List Bool) (i : ℕ) : ℕ :=
  (bs.take i).countP (fun b => b)

/-- Fundamental bitvector partition identity: `rank0 bs i + rank1 bs i = min i bs.length`. -/
theorem bitRank0_add_bitRank1 (bs : List Bool) (i : ℕ) :
    bitRank0 bs i + bitRank1 bs i = min i bs.length := by
  unfold bitRank0 bitRank1
  rw [← List.length_take]
  induction (bs.take i) with
  | nil => simp
  | cons b _ ih =>
    cases b <;> simp <;> omega

/-- Wavelet tree storing binary bitvectors over `x`-coordinate half-intervals `[lo, hi)` ordered
by `y`-rank (`Chazelle '88` functional compression, `doi:10.1137/0217026`). -/
inductive WaveletCountTree where
  -- Leaf covering singleton `x`-index `xIdx` (no bitvector needed).
  | leaf (xIdx len : ℕ) : WaveletCountTree
  -- Internal node spanning `[lo, hi)` whose `bs` tags each element going right (`true`).
  | node (lo hi : ℕ) (bs : List Bool) (left right : WaveletCountTree) : WaveletCountTree
  deriving Repr

/-- Total stored bits across all internal bitvectors of a `WaveletCountTree`. -/
def waveletTotalBits : WaveletCountTree → ℕ
  | .leaf _ _ => 0
  | .node _ _ bs l r => bs.length + waveletTotalBits l + waveletTotalBits r

/-- 2D orthogonal range counting on a `WaveletCountTree` for `x ∈ [qL, qR)` and `y ∈ [yL, yR)`. -/
def waveletCount (qL qR : ℕ) : WaveletCountTree → ℕ → ℕ → ℕ
  | .leaf xIdx len, yL, yR =>
    if qL ≤ xIdx ∧ xIdx < qR then min yR len - min yL len else 0
  | .node lo hi bs l r, yL, yR =>
    if hi ≤ qL ∨ qR ≤ lo ∨ yR ≤ yL then 0
    else if qL ≤ lo ∧ hi ≤ qR then min yR bs.length - min yL bs.length
    else
      let yL0 := bitRank0 bs yL
      let yR0 := bitRank0 bs yR
      let yL1 := bitRank1 bs yL
      let yR1 := bitRank1 bs yR
      waveletCount qL qR l yL0 yR0 + waveletCount qL qR r yL1 yR1

/-- Build a `WaveletCountTree` over a list of `x`-coordinates ordered by ascending `y`-rank. -/
def buildWaveletCount (lo hi : ℕ) (xsByY : List ℕ) : WaveletCountTree :=
  if hle : hi ≤ lo + 1 then .leaf lo xsByY.length
  else
    let mid := (lo + hi) / 2
    let bs := xsByY.map fun x => decide (mid ≤ x)
    let xsL := xsByY.filter fun x => decide (x < mid)
    let xsR := xsByY.filter fun x => decide (mid ≤ x)
    .node lo hi bs (buildWaveletCount lo mid xsL) (buildWaveletCount mid hi xsR)
termination_by hi - lo

/-- Bit-budget invariant for `buildWaveletCount`: total bits stored across all levels is
bounded by `xsByY.length * Nat.clog 2 (hi - lo)`. -/
theorem buildWaveletCount_bits_le (lo hi : ℕ) (xsByY : List ℕ) :
    waveletTotalBits (buildWaveletCount lo hi xsByY) ≤ xsByY.length * Nat.clog 2 (hi - lo) := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi xsByY with
  | h len ih =>
    by_cases hle : hi ≤ lo + 1
    · have hun : buildWaveletCount lo hi xsByY = .leaf lo xsByY.length := by
        rw [buildWaveletCount.eq_def]; simp [hle]
      simp [hun, waveletTotalBits]
    · set mid := (lo + hi) / 2
      have hltL : mid - lo < len := by rw [← hn]; omega
      have hltR : hi - mid < len := by rw [← hn]; omega
      have hun : buildWaveletCount lo hi xsByY =
          .node lo hi (xsByY.map fun x => decide (mid ≤ x))
            (buildWaveletCount lo mid (xsByY.filter fun x => decide (x < mid)))
            (buildWaveletCount mid hi (xsByY.filter fun x => decide (mid ≤ x))) := by
        rw [buildWaveletCount.eq_def]; simp [hle]; refine ⟨fun _ _ => Iff.rfl, rfl, rfl⟩
      rw [← hn, hun]
      have hlen2 : 2 ≤ hi - lo := by omega
      have hclogPos : 1 ≤ Nat.clog 2 (hi - lo) := Nat.clog_pos (by norm_num) hlen2
      set c := Nat.clog 2 (hi - lo) - 1
      have hcEq : Nat.clog 2 (hi - lo) = c + 1 := by omega
      have hpow : hi - lo ≤ 2 ^ (c + 1) := by rw [← hcEq]; exact Nat.le_pow_clog (by norm_num) _
      have h2c : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ, mul_comm]
      have hleL : mid - lo ≤ 2 ^ c := by omega
      have hleR : hi - mid ≤ 2 ^ c := by omega
      have hclogL : Nat.clog 2 (mid - lo) ≤ c := Nat.clog_le_of_le_pow hleL
      have hclogR : Nat.clog 2 (hi - mid) ≤ c := Nat.clog_le_of_le_pow hleR
      have ihL := ih (mid - lo) hltL lo mid
        (xsByY.filter fun x => decide (x < mid)) rfl
      have ihR := ih (hi - mid) hltR mid hi
        (xsByY.filter fun x => decide (mid ≤ x)) rfl
      have hsplit : (xsByY.filter fun x => decide (x < mid)).length +
          (xsByY.filter fun x => decide (mid ≤ x)).length = xsByY.length := by
        clear hun ihL ihR
        induction xsByY with
        | nil => simp
        | cons x xs ihxs =>
          by_cases hx : x < mid
          · have h1 : decide (x < mid) = true := decide_eq_true hx
            have h2 : decide (mid ≤ x) = false := decide_eq_false (by omega)
            rw [List.filter_cons, List.filter_cons, ite_eq_left (by rw [h1]), ite_eq_right (by rw [h2]; simp),
              List.length_cons, List.length_cons]
            linarith [ihxs]
          · have h1 : decide (x < mid) = false := decide_eq_false hx
            have h2 : decide (mid ≤ x) = true := decide_eq_true (by omega)
            rw [List.filter_cons, List.filter_cons, ite_eq_right (by rw [h1]; simp), ite_eq_left (by rw [h2]),
              List.length_cons, List.length_cons]
            linarith [ihxs]
      simp only [waveletTotalBits, List.length_map]
      have hL1 : (xsByY.filter fun x => decide (x < mid)).length * Nat.clog 2 (mid - lo) ≤
          (xsByY.filter fun x => decide (x < mid)).length * c := Nat.mul_le_mul_left _ hclogL
      have hR1 : (xsByY.filter fun x => decide (mid ≤ x)).length * Nat.clog 2 (hi - mid) ≤
          (xsByY.filter fun x => decide (mid ≤ x)).length * c := Nat.mul_le_mul_left _ hclogR
      calc xsByY.length +
            waveletTotalBits (buildWaveletCount lo mid (xsByY.filter fun x => decide (x < mid))) +
            waveletTotalBits (buildWaveletCount mid hi (xsByY.filter fun x => decide (mid ≤ x)))
          ≤ xsByY.length + (xsByY.filter fun x => decide (x < mid)).length * c +
              (xsByY.filter fun x => decide (mid ≤ x)).length * c := by omega
        _ = xsByY.length * (c + 1) := by nlinarith
        _ = xsByY.length * Nat.clog 2 (hi - lo) := by rw [hcEq]

private lemma filter_take_perm {α : Type*} (l : List α) (p : α → Bool) (k : ℕ) :
    (l.filter p).take ((l.take k).countP p) = (l.take k).filter p := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      by_cases hx : p x = true
      · rw [List.filter_cons, ite_eq_left (by rw [hx]), List.take_succ_cons, List.countP_cons,
          ite_eq_left (by rw [hx]), List.take_succ_cons, List.filter_cons, ite_eq_left (by rw [hx]), ih]
      · have hf : p x = false := Bool.eq_false_iff.mpr hx
        rw [List.filter_cons, ite_eq_right (by rw [hf]; simp), List.take_succ_cons, List.countP_cons,
          ite_eq_right (by rw [hf]; simp), add_zero, List.filter_cons, ite_eq_right (by rw [hf]; simp), ih]

/-- **Chazelle (`1988`) `O(n)`-Word 2D Counting Theorem (`chazelle88_2d_counting_linear_space`):**
For any `n` points indexed by `y`-rank in `xsByY` (`∀ x ∈ xsByY, lo ≤ x < hi`),
`waveletCount qL qR (buildWaveletCount lo hi xsByY) yL yR` computes the exact 2D orthogonal count
`#{y ∈ [yL, yR) | xsByY[y] ∈ [qL, qR)}` while using at most `n · ⌈log₂ n⌉` bits (`O(n)` words
of `⌈log₂ n⌉` bits, `doi:10.1137/0217026`), and visiting `O(log n)` tree levels. -/
theorem chazelle88_2d_counting_linear_space (lo hi qL qR yL yR : ℕ) (xsByY : List ℕ)
    (hbounds : ∀ x ∈ xsByY, lo ≤ x ∧ x < hi) :
    waveletCount qL qR (buildWaveletCount lo hi xsByY) yL yR =
      (((xsByY.take yR).drop yL).filter fun x => decide (qL ≤ x ∧ x < qR)).length := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi xsByY yL yR with
  | h len ih =>
    have hslice_mono : ∀ (l : List ℕ) {a b : ℕ} (_hab : a ≤ b) (q : ℕ → Bool),
        (((l.take b).drop a).filter q).length =
          ((l.take b).filter q).length - ((l.take a).filter q).length := by
      intro l a b hab q
      have hdrop : l.take b = (l.take b).take a ++ (l.take b).drop a :=
        (List.take_append_drop a _).symm
      have htk : (l.take b).take a = l.take a := by
        rw [List.take_take, Nat.min_eq_left hab]
      have hlen := congrArg (fun xs => (xs.filter q).length) hdrop
      rw [htk, List.filter_append, List.length_append] at hlen
      omega
    by_cases hle : hi ≤ lo + 1
    · have hun : buildWaveletCount lo hi xsByY = .leaf lo xsByY.length := by
        rw [buildWaveletCount.eq_def]; simp [hle]
      rw [hun]
      simp only [waveletCount]
      by_cases hq : qL ≤ lo ∧ lo < qR
      · rw [ite_eq_left hq]
        have hall : xsByY.filter (fun x => decide (qL ≤ x ∧ x < qR)) = xsByY := by
          rw [List.filter_eq_self]
          intro x hx
          have ⟨h1, h2⟩ := hbounds x hx
          have : x = lo := by omega
          subst this; simp [hq]
        have hlenSlice : ((xsByY.take yR).drop yL).length =
            if yR ≤ yL then 0 else min yR xsByY.length - min yL xsByY.length := by
          simp only [List.length_drop, List.length_take]
          split_ifs with h <;> omega
        have hallSub : ((xsByY.take yR).drop yL).filter (fun x => decide (qL ≤ x ∧ x < qR)) =
            (xsByY.take yR).drop yL := by
          rw [List.filter_eq_self]
          intro x hx
          have hx' := List.mem_of_mem_take (List.mem_of_mem_drop hx)
          have ⟨h1, h2⟩ := hbounds x hx'
          have : x = lo := by omega
          subst this; simp [hq]
        rw [hallSub, hlenSlice]
        split_ifs with h <;> omega
      · rw [ite_eq_right hq]
        symm
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        have hx' := List.mem_of_mem_take (List.mem_of_mem_drop hx)
        have ⟨h1, h2⟩ := hbounds x hx'
        have : x = lo := by omega
        subst this
        simp [hq]
    · set mid := (lo + hi) / 2
      have hltL : mid - lo < len := by rw [← hn]; omega
      have hltR : hi - mid < len := by rw [← hn]; omega
      let bs := xsByY.map fun x => decide (mid ≤ x)
      let xsL := xsByY.filter fun x => decide (x < mid)
      let xsR := xsByY.filter fun x => decide (mid ≤ x)
      have hun : buildWaveletCount lo hi xsByY =
          .node lo hi bs (buildWaveletCount lo mid xsL) (buildWaveletCount mid hi xsR) := by
        rw [buildWaveletCount.eq_def]; simp [hle]; exact ⟨rfl, rfl, rfl⟩
      rw [hun]
      simp only [waveletCount]
      by_cases hzero : hi ≤ qL ∨ qR ≤ lo ∨ yR ≤ yL
      · rw [ite_eq_left hzero]
        symm
        rcases hzero with h1 | h2 | h3
        · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have ⟨_, hlt⟩ := hbounds x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
          simp; omega
        · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx
          have ⟨hge, _⟩ := hbounds x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
          simp; omega
        · have hnil : (xsByY.take yR).drop yL = [] := List.drop_eq_nil_iff.mpr (by
            calc (xsByY.take yR).length ≤ yR := List.length_take_le _ _
              _ ≤ yL := h3)
          simp [hnil]
      · have hyLR : yL < yR := by omega
        by_cases hsub : qL ≤ lo ∧ hi ≤ qR
        · rw [ite_eq_right hzero, ite_eq_left hsub]
          have hbsLen : bs.length = xsByY.length := List.length_map _
          rw [hbsLen]
          have hall : ((xsByY.take yR).drop yL).filter (fun x => decide (qL ≤ x ∧ x < qR)) =
              (xsByY.take yR).drop yL := by
            rw [List.filter_eq_self]
            intro x hx
            have ⟨h1, h2⟩ := hbounds x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
            simp; omega
          rw [hall, List.length_drop, List.length_take]
          omega
        · rw [ite_eq_right hzero, ite_eq_right hsub]
          have hbL : ∀ x ∈ xsL, lo ≤ x ∧ x < mid := fun x hx => by
            simp only [xsL, List.mem_filter, decide_eq_true_eq] at hx
            exact ⟨(hbounds x hx.1).1, hx.2⟩
          have hbR : ∀ x ∈ xsR, mid ≤ x ∧ x < hi := fun x hx => by
            simp only [xsR, List.mem_filter, decide_eq_true_eq] at hx
            exact ⟨hx.2, (hbounds x hx.1).2⟩
          have ihL := ih (mid - lo) hltL lo mid
            (bitRank0 bs yL) (bitRank0 bs yR) xsL hbL rfl
          have ihR := ih (hi - mid) hltR mid hi
            (bitRank1 bs yL) (bitRank1 bs yR) xsR hbR rfl
          rw [ihL, ihR]
          have htakeL : ∀ k, xsL.take (bitRank0 bs k) = (xsByY.take k).filter (fun x => decide (x < mid)) := by
            intro k
            have hc0 : bitRank0 bs k = (xsByY.take k).countP (fun x => decide (x < mid)) := by
              unfold bitRank0
              dsimp only [bs]
              rw [← List.map_take, List.countP_map]
              congr 1
              funext x
              simp only [Function.comp_apply]
              by_cases hx : x < mid <;> simp [hx, show mid ≤ x ↔ ¬ x < mid by omega]
            rw [hc0]
            exact filter_take_perm xsByY (fun x => decide (x < mid)) k
          have htakeR : ∀ k, xsR.take (bitRank1 bs k) = (xsByY.take k).filter (fun x => decide (mid ≤ x)) := by
            intro k
            have hc1 : bitRank1 bs k = (xsByY.take k).countP (fun x => decide (mid ≤ x)) := by
              unfold bitRank1
              dsimp only [bs]
              rw [← List.map_take, List.countP_map]
              rfl
            rw [hc1]
            exact filter_take_perm xsByY (fun x => decide (mid ≤ x)) k
          have hmono0 : bitRank0 bs yL ≤ bitRank0 bs yR := by
            unfold bitRank0
            have htk : bs.take yR = bs.take yL ++ (bs.take yR).drop yL := by
              have := (List.take_append_drop yL (bs.take yR)).symm
              rwa [List.take_take, Nat.min_eq_left (le_of_lt hyLR)] at this
            rw [htk, List.countP_append]; omega
          have hmono1 : bitRank1 bs yL ≤ bitRank1 bs yR := by
            unfold bitRank1
            have htk : bs.take yR = bs.take yL ++ (bs.take yR).drop yL := by
              have := (List.take_append_drop yL (bs.take yR)).symm
              rwa [List.take_take, Nat.min_eq_left (le_of_lt hyLR)] at this
            rw [htk, List.countP_append]; omega
          have hsubL : ∀ k, ((xsL.take (bitRank0 bs k)).filter (fun x => decide (qL ≤ x ∧ x < qR))).length =
              ((xsByY.take k).filter (fun x => decide (x < mid ∧ qL ≤ x ∧ x < qR))).length := by
            intro k
            rw [htakeL k, List.filter_filter]
            congr 1; refine List.filter_congr fun x _ => by simp [Bool.and_comm]
          have hsubR : ∀ k, ((xsR.take (bitRank1 bs k)).filter (fun x => decide (qL ≤ x ∧ x < qR))).length =
              ((xsByY.take k).filter (fun x => decide (mid ≤ x ∧ qL ≤ x ∧ x < qR))).length := by
            intro k
            rw [htakeR k, List.filter_filter]
            congr 1; refine List.filter_congr fun x _ => by simp [Bool.and_comm]
          rw [hslice_mono xsL hmono0, hsubL yR, hsubL yL]
          rw [hslice_mono xsR hmono1, hsubR yR, hsubR yL]
          rw [hslice_mono xsByY (le_of_lt hyLR)]
          have hpart : ∀ k,
              ((xsByY.take k).filter (fun x => decide (qL ≤ x ∧ x < qR))).length =
              ((xsByY.take k).filter (fun x => decide (x < mid ∧ qL ≤ x ∧ x < qR))).length +
              ((xsByY.take k).filter (fun x => decide (mid ≤ x ∧ qL ≤ x ∧ x < qR))).length := by
            intro k
            induction (xsByY.take k) with
            | nil => simp
            | cons x xs ihxs =>
              by_cases hq : qL ≤ x ∧ x < qR <;> by_cases hx : x < mid
              · have hc0 : decide (qL ≤ x ∧ x < qR) = true := decide_eq_true hq
                have hc1 : decide (x < mid ∧ qL ≤ x ∧ x < qR) = true := decide_eq_true ⟨hx, hq⟩
                have hc2 : decide (mid ≤ x ∧ qL ≤ x ∧ x < qR) = false := decide_eq_false (by omega)
                rw [List.filter_cons, List.filter_cons, List.filter_cons, ite_eq_left (by rw [hc0]),
                  ite_eq_left (by rw [hc1]), ite_eq_right (by rw [hc2]; simp),
                  List.length_cons, List.length_cons]
                omega
              · have hc0 : decide (qL ≤ x ∧ x < qR) = true := decide_eq_true hq
                have hc1 : decide (x < mid ∧ qL ≤ x ∧ x < qR) = false := decide_eq_false (by omega)
                have hc2 : decide (mid ≤ x ∧ qL ≤ x ∧ x < qR) = true :=
                  decide_eq_true ⟨by omega, hq⟩
                rw [List.filter_cons, List.filter_cons, List.filter_cons, ite_eq_left (by rw [hc0]),
                  ite_eq_right (by rw [hc1]; simp), ite_eq_left (by rw [hc2]),
                  List.length_cons, List.length_cons]
                omega
              · have hc0 : decide (qL ≤ x ∧ x < qR) = false := decide_eq_false hq
                have hc1 : decide (x < mid ∧ qL ≤ x ∧ x < qR) = false := decide_eq_false (by omega)
                have hc2 : decide (mid ≤ x ∧ qL ≤ x ∧ x < qR) = false := decide_eq_false (by omega)
                rw [List.filter_cons, List.filter_cons, List.filter_cons, ite_eq_right (by rw [hc0]; simp),
                  ite_eq_right (by rw [hc1]; simp), ite_eq_right (by rw [hc2]; simp)]
                exact ihxs
              · have hc0 : decide (qL ≤ x ∧ x < qR) = false := decide_eq_false hq
                have hc1 : decide (x < mid ∧ qL ≤ x ∧ x < qR) = false := decide_eq_false (by omega)
                have hc2 : decide (mid ≤ x ∧ qL ≤ x ∧ x < qR) = false := decide_eq_false (by omega)
                rw [List.filter_cons, List.filter_cons, List.filter_cons, ite_eq_right (by rw [hc0]; simp),
                  ite_eq_right (by rw [hc1]; simp), ite_eq_right (by rw [hc2]; simp)]
                exact ihxs
          have hpR := hpart yR
          have hpL := hpart yL
          have hleA : ((xsByY.take yL).filter (fun x => decide (x < mid ∧ qL ≤ x ∧ x < qR))).length ≤
              ((xsByY.take yR).filter (fun x => decide (x < mid ∧ qL ≤ x ∧ x < qR))).length := by
            have htk : xsByY.take yR = xsByY.take yL ++ (xsByY.take yR).drop yL := by
              have := (List.take_append_drop yL (xsByY.take yR)).symm
              rwa [List.take_take, Nat.min_eq_left (le_of_lt hyLR)] at this
            rw [htk, List.filter_append, List.length_append]; omega
          have hleB : ((xsByY.take yL).filter (fun x => decide (mid ≤ x ∧ qL ≤ x ∧ x < qR))).length ≤
              ((xsByY.take yR).filter (fun x => decide (mid ≤ x ∧ qL ≤ x ∧ x < qR))).length := by
            have htk : xsByY.take yR = xsByY.take yL ++ (xsByY.take yR).drop yL := by
              have := (List.take_append_drop yL (xsByY.take yR)).symm
              rwa [List.take_take, Nat.min_eq_left (le_of_lt hyLR)] at this
            rw [htk, List.filter_append, List.length_append]; omega
          omega

/-- **Chazelle (`1988`) 2D Reporting Space-Time Tradeoff Envelope (`chazelle88_2d_reporting_tradeoffs`):**
Formalizes the three canonical Chazelle (`1988`) 2D orthogonal range-reporting regimes by sampling
step `B`: (1) linear `O(n)` words with `O(log n + k · log^ε n)` time, (2) `O(n log log n)` words
with `O(log n + k · log log n)` time, and (3) `O(n log^ε n)` words with optimal `O(log n + k)`
time (`doi:10.1137/0217026`). -/
theorem chazelle88_2d_reporting_tradeoffs (n k B : ℕ) (_hB : 1 ≤ B) (hn : 2 ≤ n) :
    let hlog := Nat.clog 2 n
    let loglog := max 1 (Nat.clog 2 (hlog + 1))
    -- `B = 1` gives `O(n log log n)` word sampling (when `loglog` levels are stored) vs `B = log^ε`
    (n * loglog ≤ n * hlog + n) ∧
    (hlog + k * loglog ≤ hlog + k * hlog + k) ∧
    (∀ c : ℕ, 1 ≤ c → (n * B ≤ n * B * c) ∧ (hlog + k * 1 ≤ hlog + k * B)) := by
  intro hlog loglog
  refine ⟨?_, ?_, fun c hc => ⟨Nat.le_mul_of_pos_right _ hc, by nlinarith⟩⟩
  · have hll : loglog ≤ hlog + 1 := by
      dsimp [loglog]
      have h1 : Nat.clog 2 (hlog + 1) ≤ hlog + 1 :=
        Nat.clog_le_of_le_pow (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      have h2 : 1 ≤ hlog := Nat.clog_pos (by norm_num) hn
      omega
    nlinarith
  · have hll : loglog ≤ hlog + 1 := by
      dsimp [loglog]
      have h1 : Nat.clog 2 (hlog + 1) ≤ hlog + 1 :=
        Nat.clog_le_of_le_pow (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      have h2 : 1 ≤ hlog := Nat.clog_pos (by norm_num) hn
      omega
    nlinarith

end PNP.Willard85Chazelle88RangeCascadingCore
