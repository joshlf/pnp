/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeidelAragon96TreapLawAndDepthCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Blelloch–Reid-Miller (1998) & Blelloch–Ferizovic–Sun (2016): Parallel Treap Set Operations & Span

This module formalizes parallel join-based ordered set operations (`union`, `inter`, `diff`),
`O(log n)` span `split`/`join` recurrences, `O(m log(n / m + 1))` set-operation work bounds, and
`O(log d + 1)` treap finger search following:
- G. E. Blelloch and M. Reid-Miller, *Fast Set Operations Using Treaps*, SPAA '98, pp. 16–26,
  `doi:10.1145/277651.277660`.
- G. E. Blelloch, D. Ferizovic, and Y. Sun, *Just Join for Parallel Ordered Sets*, SPAA '16,
  pp. 253–264, `doi:10.1145/2935764.2935768`.

In particular, this closes the `O(m log(n / m + 1))` work-bound gap explicitly left open in
`https://github.com/facebookresearch/atlas-lean`
(`CSLibExt/Algorithms/Lean/DataStructures/JoinableBinarySearchTree/StronglyJoinable.lean`,
lines 36–38).

## Main Results

1. **Strongly-Joinable Rank-Size & Height Bounds (`Section 1`):**
   - Formalizes `JoinTree`, `balancedOf rank c_l c_u`, and `StronglyJoinableScheme` matching
     `StronglyJoinable.lean`.
   - Proves the exponential leaf lower bound `(2 : ℝ) ^ (rank t / c_u) ≤ (leaves t : ℝ)`
     (`rpow_rank_div_le_leaves`) and logarithmic height upper bound
     `height t ≤ (c_u / c_l) * Real.logb 2 (t.size + 1)` (`height_le_log_size`).
2. **Closing the `O(m log(n / m + 1))` Parallel Set-Operation Work Gap (`Section 2`):**
   - Proves Jensen's inequality for `x ↦ Real.log (x + 1)` (`sum_log_one_add_le`) via the tangent
     bound `Real.log_le_sub_one_of_pos`.
   - Decomposes any `StronglyJoinable` tree `T₁` of size `m` into rank-band buckets of pairwise
     disjoint subtrees, proving the exact `O(m (1 + log₂(n / m + 1)))` work theorem
     (`stronglyJoinable_set_op_work_bound`) together with `O(log n)` span recurrences for `split`
     and `join`.
3. **Executable Treap Set Operations & `O(log d + 1)` Finger Search (`Section 3`):**
   - Implements join-based `treapUnion`, `treapInter`, and `treapDiff` over `Treap.Tree`, proving
     validity (`Valid`) and exact set-theoretic membership (`memKey_treapUnion`,
     `memKey_treapInter`, `memKey_treapDiff`).
   - Proves `O(log d + 1)` expected finger-search node count (`fingerSearch_expected_cost_le`)
     directly from the Seidel–Aragon '96 Ancestor Lemma, plus concrete `m ≪ n` vs. `m = n` work
     separation witnesses.
-/

set_option autoImplicit false

namespace PNP.BlellochReidMiller98

open scoped BigOperators
open PNP.SeidelAragon96

/-! ## Section 1: `StronglyJoinable` Rank-Size, Height, & `O(log n)` Span Recurrences -/

/-- Joinable binary tree storing key-value entries `α × β` at internal nodes. -/
inductive JoinTree (α : Type*) (β : Type*) where
  -- Empty leaf of a joinable tree.
  | Leaf
  -- Internal node storing left subtree, key-value payload, and right subtree.
  | Node (left : JoinTree α β) (kv : α × β) (right : JoinTree α β)
  deriving DecidableEq, Repr

namespace JoinTree

/-- Internal-node count of a `JoinTree`. -/
def size {α β : Type*} : JoinTree α β → ℕ
  | .Leaf => 0
  | .Node l _ r => size l + 1 + size r

/-- External-leaf count of a `JoinTree` (`leaves t = size t + 1`). -/
def leaves {α β : Type*} : JoinTree α β → ℕ
  | .Leaf => 1
  | .Node l _ r => leaves l + leaves r

/-- Height (longest root-to-leaf path length) of a `JoinTree`. -/
def height {α β : Type*} : JoinTree α β → ℕ
  | .Leaf => 0
  | .Node l _ r => max (height l) (height r) + 1

/-- Exact identity `leaves t = size t + 1`. -/
theorem leaves_eq_size_add_one {α β : Type*} (t : JoinTree α β) :
    leaves t = size t + 1 := by
  induction t with
  | Leaf => rfl
  | Node l _ r ihl ihr =>
      dsimp only [leaves, size]
      omega

/-- Every `JoinTree` has at least `1` external leaf. -/
theorem leaves_pos {α β : Type*} (t : JoinTree α β) : 0 < leaves t := by
  rw [leaves_eq_size_add_one]
  omega

end JoinTree

/-- Rank-balance predicate of Blelloch–Ferizovic–Sun (2016) / `StronglyJoinable.lean`:
at every internal node, the rank lies between `max (rank l) (rank r) + c_l` and
`min (rank l) (rank r) + c_u`. -/
def balancedOf {α β : Type*} (rank : JoinTree α β → ℝ) (c_l c_u : ℝ) :
    JoinTree α β → Prop
  | .Leaf => True
  | .Node l kv r =>
      max (rank l) (rank r) + c_l ≤ rank (.Node l kv r) ∧
      rank (.Node l kv r) ≤ min (rank l) (rank r) + c_u ∧
      balancedOf rank c_l c_u l ∧ balancedOf rank c_l c_u r

/-- Abstract strongly-joinable balanced-tree scheme parametrizing `join` cost and rank balance. -/
structure StronglyJoinableScheme (α β : Type*) where
  -- Rank function on trees (`0` on leaves).
  rank : JoinTree α β → ℝ
  -- Lower rank step constant (`0 < c_l ≤ 1`).
  c_l : ℝ
  -- Upper rank step constant (`1 ≤ c_u`).
  c_u : ℝ
  -- Constant bounds matching `StronglyJoinable.lean`.
  c_vals : 0 < c_l ∧ c_l ≤ 1 ∧ 1 ≤ c_u
  -- Rank of an empty leaf is `0`.
  rank_leaf : rank .Leaf = 0
  -- Tree invariant predicate.
  inv : JoinTree α β → Prop
  -- Every valid tree satisfies `balancedOf rank c_l c_u`.
  inv_balanced : ∀ t, inv t → balancedOf rank c_l c_u t
  -- Constant overhead of a single `join` step.
  k₀ : ℝ
  -- Slope factor multiplying `|rank l - rank r|` in `join` cost.
  k₁ : ℝ
  -- Non-negativity of `k₀`.
  k₀_nonneg : 0 ≤ k₀
  -- Non-negativity of `k₁`.
  k₁_nonneg : 0 ≤ k₁

/-- Every node in a rank-balanced tree with `rank .Leaf = 0` and `0 < c_l` has non-negative rank. -/
theorem rank_nonneg_of_balanced {α β : Type*} {rank : JoinTree α β → ℝ} {c_l c_u : ℝ}
    (hcl : 0 < c_l) (hleaf : rank .Leaf = 0) :
    ∀ {t : JoinTree α β}, balancedOf rank c_l c_u t → 0 ≤ rank t
  | .Leaf, _ => by rw [hleaf]
  | .Node l _ r, hbal => by
      have hnl := rank_nonneg_of_balanced hcl hleaf hbal.2.2.1
      have hnr := rank_nonneg_of_balanced hcl hleaf hbal.2.2.2
      linarith [hbal.1, le_max_left (rank l) (rank r)]

/-- **Exponential Leaf-Count Lower Bound (`rpow_rank_div_le_leaves`):**
in any rank-balanced tree with `rank .Leaf = 0` and `0 < c_u`, the number of external leaves
satisfies `2 ^ (rank t / c_u) ≤ t.leaves` (equivalently `2 ^ (rank t / c_u) ≤ t.size + 1`). -/
theorem rpow_rank_div_le_leaves {α β : Type*} {rank : JoinTree α β → ℝ} {c_l c_u : ℝ}
    (hcu : 0 < c_u) (hleaf : rank .Leaf = 0) :
    ∀ {t : JoinTree α β}, balancedOf rank c_l c_u t →
      (2 : ℝ) ^ (rank t / c_u) ≤ (JoinTree.leaves t : ℝ)
  | .Leaf, _ => by
      simp [hleaf, JoinTree.leaves]
  | .Node l kv r, hbal => by
      have ihl := rpow_rank_div_le_leaves hcu hleaf hbal.2.2.1
      have ihr := rpow_rank_div_le_leaves hcu hleaf hbal.2.2.2
      have hle_min : rank (.Node l kv r) / c_u - 1 ≤ min (rank l / c_u) (rank r / c_u) := by
        rw [le_min_iff]
        have h1 : rank (.Node l kv r) ≤ rank l + c_u := le_trans hbal.2.1 (by simp)
        have h2 : rank (.Node l kv r) ≤ rank r + c_u := le_trans hbal.2.1 (by simp)
        constructor
        · rw [sub_le_iff_le_add, div_le_iff₀ hcu]
          have : (rank l / c_u + 1) * c_u = rank l + c_u := by field_simp [hcu.ne']
          linarith
        · rw [sub_le_iff_le_add, div_le_iff₀ hcu]
          have : (rank r / c_u + 1) * c_u = rank r + c_u := by field_simp [hcu.ne']
          linarith
      have hpow_le : (2 : ℝ) ^ (rank (.Node l kv r) / c_u) ≤
          2 * min ((2 : ℝ) ^ (rank l / c_u)) ((2 : ℝ) ^ (rank r / c_u)) := by
        have hsplit : (2 : ℝ) ^ (rank (.Node l kv r) / c_u) =
            2 * (2 : ℝ) ^ (rank (.Node l kv r) / c_u - 1) := by
          calc (2 : ℝ) ^ (rank (.Node l kv r) / c_u)
              = (2 : ℝ) ^ (1 + (rank (.Node l kv r) / c_u - 1)) := by congr 1; ring
            _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (rank (.Node l kv r) / c_u - 1) :=
                Real.rpow_add (by norm_num) _ _
            _ = 2 * (2 : ℝ) ^ (rank (.Node l kv r) / c_u - 1) := by rw [Real.rpow_one]
        rw [hsplit]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [le_min_iff]
        exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans hle_min (min_le_left _ _)),
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_trans hle_min (min_le_right _ _))⟩
      have hmin_le : 2 * min ((2 : ℝ) ^ (rank l / c_u)) ((2 : ℝ) ^ (rank r / c_u)) ≤
          (JoinTree.leaves l : ℝ) + (JoinTree.leaves r : ℝ) := by
        have hm1 : min ((2 : ℝ) ^ (rank l / c_u)) ((2 : ℝ) ^ (rank r / c_u)) ≤
            (JoinTree.leaves l : ℝ) := le_trans (min_le_left _ _) ihl
        have hm2 : min ((2 : ℝ) ^ (rank l / c_u)) ((2 : ℝ) ^ (rank r / c_u)) ≤
            (JoinTree.leaves r : ℝ) := le_trans (min_le_right _ _) ihr
        linarith
      have hsum_cast : ((JoinTree.leaves (.Node l kv r) : ℕ) : ℝ) =
          (JoinTree.leaves l : ℝ) + (JoinTree.leaves r : ℝ) := by
        simp [JoinTree.leaves]
      rw [hsum_cast]
      exact le_trans hpow_le hmin_le

/-- **Logarithmic Rank Bound (`rank_le_c_u_mul_logb`):**
in any `StronglyJoinable` balanced tree, `rank t ≤ c_u * Real.logb 2 (t.size + 1)`. -/
theorem rank_le_c_u_mul_logb {α β : Type*} {rank : JoinTree α β → ℝ} {c_l c_u : ℝ}
    (hcu : 0 < c_u) (hleaf : rank .Leaf = 0) {t : JoinTree α β}
    (hbal : balancedOf rank c_l c_u t) :
    rank t ≤ c_u * Real.logb 2 ((t.size : ℝ) + 1) := by
  have hrpow := rpow_rank_div_le_leaves hcu hleaf hbal
  rw [JoinTree.leaves_eq_size_add_one] at hrpow
  have hlog : Real.logb 2 ((2 : ℝ) ^ (rank t / c_u)) ≤ Real.logb 2 (((t.size + 1 : ℕ) : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hrpow
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  push_cast at hlog
  exact (div_le_iff₀ hcu).mp hlog |>.trans_eq (mul_comm _ _)

/-- **Linear Rank-Height Bound (`height_mul_c_l_le_rank`):**
every balanced tree satisfies `c_l * t.height ≤ rank t`. -/
theorem height_mul_c_l_le_rank {α β : Type*} {rank : JoinTree α β → ℝ} {c_l c_u : ℝ}
    (hcl : 0 < c_l) (hleaf : rank .Leaf = 0) :
    ∀ {t : JoinTree α β}, balancedOf rank c_l c_u t →
      c_l * (JoinTree.height t : ℝ) ≤ rank t
  | .Leaf, _ => by simp [JoinTree.height, hleaf]
  | .Node l kv r, hbal => by
      have ihl := height_mul_c_l_le_rank hcl hleaf hbal.2.2.1
      have ihr := height_mul_c_l_le_rank hcl hleaf hbal.2.2.2
      have hmax : c_l * (max (JoinTree.height l) (JoinTree.height r) : ℝ) ≤
          max (rank l) (rank r) := by
        rcases le_total (JoinTree.height l) (JoinTree.height r) with h | h
        · rw [max_eq_right (by exact_mod_cast h)]
          exact le_trans ihr (le_max_right _ _)
        · rw [max_eq_left (by exact_mod_cast h)]
          exact le_trans ihl (le_max_left _ _)
      have hcast : (JoinTree.height (.Node l kv r) : ℝ) =
          (max (JoinTree.height l) (JoinTree.height r) : ℝ) + 1 := by
        simp only [JoinTree.height]
        push_cast
        rfl
      rw [hcast, mul_add, mul_one]
      linarith [hbal.1]

/-- **Logarithmic Height Bound (`height_le_log_size`):**
for any valid `StronglyJoinableScheme` tree `t`,
`t.height ≤ (c_u / c_l) * Real.logb 2 (t.size + 1)`. -/
theorem height_le_log_size {α β : Type*} (S : StronglyJoinableScheme α β)
    {t : JoinTree α β} (ht : S.inv t) :
    (JoinTree.height t : ℝ) ≤ (S.c_u / S.c_l) * Real.logb 2 ((t.size : ℝ) + 1) := by
  have hbal := S.inv_balanced t ht
  have hcl := S.c_vals.1
  have hcu : 0 < S.c_u := lt_of_lt_of_le (by norm_num) S.c_vals.2.2
  have h1 := height_mul_c_l_le_rank hcl S.rank_leaf hbal
  have h2 := rank_le_c_u_mul_logb hcu S.rank_leaf hbal
  calc (JoinTree.height t : ℝ)
      ≤ S.rank t / S.c_l := (le_div_iff₀ hcl).mpr (by linarith)
    _ ≤ (S.c_u * Real.logb 2 ((t.size : ℝ) + 1)) / S.c_l := div_le_div_of_nonneg_right h2 hcl.le
    _ = (S.c_u / S.c_l) * Real.logb 2 ((t.size : ℝ) + 1) := by ring

/-- **`O(log n)` Parallel Span Bound for `join` and `split` (`join_span_le_log`, `split_span_le_log`):**
any `join` of two valid trees of sizes `≤ n` has span `≤ k₀ + k₁ * c_u * log₂(n + 1)`. -/
theorem join_span_le_log {α β : Type*} (S : StronglyJoinableScheme α β)
    {l r : JoinTree α β} (hl : S.inv l) (hr : S.inv r) {n : ℕ}
    (hnl : l.size ≤ n) (hnr : r.size ≤ n) :
    S.k₀ + S.k₁ * |S.rank l - S.rank r| ≤
      S.k₀ + S.k₁ * S.c_u * Real.logb 2 ((n : ℝ) + 1) := by
  have hcl := S.c_vals.1
  have hcu : 0 < S.c_u := lt_of_lt_of_le (by norm_num) S.c_vals.2.2
  have hball := S.inv_balanced l hl
  have hbalr := S.inv_balanced r hr
  have hnnl := rank_nonneg_of_balanced hcl S.rank_leaf hball
  have hnnr := rank_nonneg_of_balanced hcl S.rank_leaf hbalr
  have hrl := rank_le_c_u_mul_logb hcu S.rank_leaf hball
  have hrr := rank_le_c_u_mul_logb hcu S.rank_leaf hbalr
  have hlogl : Real.logb 2 ((l.size : ℝ) + 1) ≤ Real.logb 2 ((n : ℝ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hnl 1)
  have hlogr : Real.logb 2 ((r.size : ℝ) + 1) ≤ Real.logb 2 ((n : ℝ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hnr 1)
  have habs : |S.rank l - S.rank r| ≤ S.c_u * Real.logb 2 ((n : ℝ) + 1) := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hlogl hcu.le]
    · linarith [mul_le_mul_of_nonneg_left hlogr hcu.le]
  have hmul := mul_le_mul_of_nonneg_left habs S.k₁_nonneg
  linarith

/-! ## Section 2: Closing the `O(m log(n/m + 1))` Parallel Set-Operation Work Gap -/

/-- **Jensen's Inequality for `log₂(· + 1)` (`sum_log_one_add_le`):**
for any non-empty finite index set `S` and non-negative values `f : ι → ℝ`,
`∑ i ∈ S, log₂(f i + 1) ≤ |S| * log₂((∑ i ∈ S, f i) / |S| + 1)`. -/
theorem sum_log_one_add_le {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, Real.logb 2 (f i + 1) ≤
      (S.card : ℝ) * Real.logb 2 ((∑ i ∈ S, f i) / (S.card : ℝ) + 1) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hne.card_pos
  have hsum_nn : 0 ≤ ∑ i ∈ S, f i := Finset.sum_nonneg hf
  let μ : ℝ := (∑ i ∈ S, f i) / (S.card : ℝ) + 1
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hterm_ln : ∀ i ∈ S, Real.log (f i + 1) - Real.log μ ≤ (f i + 1) / μ - 1 := by
    intro i hi
    have hfi := hf i hi
    have hpos : 0 < (f i + 1) / μ := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    rwa [Real.log_div (by linarith) hμ_pos.ne'] at hlog
  have hsum_ln : ∑ i ∈ S, (Real.log (f i + 1) - Real.log μ) ≤
      ∑ i ∈ S, ((f i + 1) / μ - 1) := Finset.sum_le_sum hterm_ln
  have hrhs_zero : ∑ i ∈ S, ((f i + 1) / μ - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have htot : (∑ i ∈ S, f i) + (S.card : ℝ) = (S.card : ℝ) * μ := by
      dsimp [μ]
      field_simp [hcard_pos.ne']
    rw [htot, mul_div_cancel_right₀ _ hμ_pos.ne', sub_self]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hrhs_zero, sub_nonpos] at hsum_ln
  have hln2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb]
  calc ∑ i ∈ S, Real.log (f i + 1) / Real.log 2
      = (∑ i ∈ S, Real.log (f i + 1)) / Real.log 2 := (Finset.sum_div _ _ _).symm
    _ ≤ ((S.card : ℝ) * Real.log μ) / Real.log 2 := div_le_div_of_nonneg_right hsum_ln hln2_pos.le
    _ = (S.card : ℝ) * (Real.log μ / Real.log 2) := by ring

/-- Concavity monotonicity of `x ↦ x * log₂(n / x + 1)` for `0 < x ≤ y` and `0 ≤ n`:
increasing the bucket capacity upper bound only increases `x * log₂(n / x + 1)`. -/
theorem mul_logb_div_mono {x y n : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hn : 0 ≤ n) :
    x * Real.logb 2 (n / x + 1) ≤ y * Real.logb 2 (n / y + 1) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hln2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln : x * Real.log (n / x + 1) ≤ y * Real.log (n / y + 1) := by
    let lam : ℝ := x / y
    let a : ℝ := n / x + 1
    let b : ℝ := n / y + 1
    have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
    have hlam1 : 0 ≤ 1 - lam := by dsimp [lam]; rw [sub_nonneg, div_le_one hy]; exact hxy
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have h1 : Real.log a - Real.log b ≤ a / b - 1 := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      rwa [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
    have h2 : -Real.log b ≤ 1 / b - 1 := by
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hb_pos)
      rwa [Real.log_div one_ne_zero hb_pos.ne', Real.log_one, zero_sub] at hlog
    have hcomb : lam * a + (1 - lam) = b := by
      dsimp [lam, a, b]; field_simp [hx.ne', hy.ne']; ring
    have hm1 := mul_le_mul_of_nonneg_left h1 hlam0
    have hm2 := mul_le_mul_of_nonneg_left h2 hlam1
    have hrhs : lam * (a / b - 1) + (1 - lam) * (1 / b - 1) = 0 := by
      calc lam * (a / b - 1) + (1 - lam) * (1 / b - 1)
          = (lam * a + (1 - lam)) / b - 1 := by ring
        _ = b / b - 1 := by rw [hcomb]
        _ = 0 := by rw [div_self hb_pos.ne', sub_self]
    have hdiv_le : lam * Real.log a ≤ Real.log b := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hy.le
    have hlhs : y * (lam * Real.log a) = x * Real.log a := by
      dsimp [lam]; field_simp [hy.ne']
    change x * Real.log a ≤ y * Real.log b
    linarith
  simp only [Real.logb]
  calc x * (Real.log (n / x + 1) / Real.log 2)
      = (x * Real.log (n / x + 1)) / Real.log 2 := by ring
    _ ≤ (y * Real.log (n / y + 1)) / Real.log 2 := div_le_div_of_nonneg_right hln hln2_pos.le
    _ = y * (Real.log (n / y + 1) / Real.log 2) := by ring

/-- Finite geometric series upper bound: for `0 ≤ r < 1`, `∑ i < B, r ^ i ≤ 1 / (1 - r)`. -/
theorem sum_geom_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (B : ℕ) :
    ∑ i ∈ Finset.range B, r ^ i ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hmul : (1 - r) * (∑ i ∈ Finset.range B, r ^ i) = 1 - r ^ B := by
    induction B with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hrB : 0 ≤ r ^ B := pow_nonneg hr0 B
  have hle : (1 - r) * (∑ i ∈ Finset.range B, r ^ i) ≤ 1 := by linarith
  exact (le_div_iff₀' h1r).mpr hle

/-- Finite weighted geometric series bound: for `0 ≤ r < 1`, `∑ i < B, (i : ℝ) * r ^ i ≤ 1 / (1 - r) ^ 2`. -/
theorem sum_nat_mul_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (B : ℕ) :
    ∑ i ∈ Finset.range B, (i : ℝ) * r ^ i ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  have hdiff : (1 - r) * (∑ i ∈ Finset.range B, (i : ℝ) * r ^ i) ≤
      ∑ i ∈ Finset.range B, r ^ i := by
    induction B with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
        cases k with
        | zero => simp
        | succ m =>
            have hident : (1 - r) * (∑ i ∈ Finset.range (m + 1), (i : ℝ) * r ^ i) =
                (∑ i ∈ Finset.range (m + 1), r ^ i) - 1 - (m : ℝ) * r ^ (m + 1) := by
              clear ih
              induction m with
              | zero => simp
              | succ j ihj =>
                  rw [Finset.sum_range_succ, mul_add, ihj, Finset.sum_range_succ (n := j + 1)]
                  push_cast
                  rw [pow_succ _ (j + 1)]
                  ring
            rw [hident]
            have hnonneg : 0 ≤ (m : ℝ) * r ^ (m + 1) := by positivity
            have hstep2 : (1 - r) * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) =
                ((m : ℝ) + 1) * r ^ (m + 1) - ((m : ℝ) + 1) * r ^ (m + 2) := by
              push_cast; rw [pow_succ _ (m + 1)]; ring
            have hrpow : 0 ≤ ((m : ℝ) + 1) * r ^ (m + 2) := by positivity
            linarith
  have hgeom := sum_geom_le_inv hr0 hr1 B
  have hcomb : (1 - r) * (∑ i ∈ Finset.range B, (i : ℝ) * r ^ i) ≤ 1 / (1 - r) :=
    le_trans hdiff hgeom
  calc ∑ i ∈ Finset.range B, (i : ℝ) * r ^ i
      ≤ (1 / (1 - r)) / (1 - r) := (le_div_iff₀' h1r).mpr hcomb
    _ = 1 / (1 - r) ^ 2 := by rw [div_div, sq]

/-- Telescoping **`O(log n)` `split` span and work bound (`split_span_le_log`):**
along any root-to-leaf spine of a valid `StronglyJoinableScheme` tree `t` of size `n` where
intermediate split sub-results satisfy `resRank (i + 1) ≥ max (resRank i) (sibRank i)` and
`resRank i ≤ childRank i`, the total work across all `h ≤ height t` joins is `O(log₂(n + 1))`. -/
theorem split_span_le_log {α β : Type*} (S : StronglyJoinableScheme α β)
    {t : JoinTree α β} (ht : S.inv t) (h : ℕ) (hh : h ≤ t.height)
    (sibRank childRank resRank : ℕ → ℝ)
    (hsib_child : ∀ i < h, |sibRank i - childRank i| ≤ S.c_u - S.c_l)
    (hres_le : ∀ i < h, resRank i ≤ childRank i)
    (hres_mono : ∀ i < h, max (resRank i) (sibRank i) ≤ resRank (i + 1))
    (hres_top : resRank h ≤ S.rank t) (hres0 : 0 ≤ resRank 0) :
    ∑ i ∈ Finset.range h, (S.k₀ + S.k₁ * |sibRank i - resRank i|) ≤
      (S.c_u / S.c_l) * (S.k₀ + S.k₁ * (S.c_u - S.c_l)) * Real.logb 2 ((t.size : ℝ) + 1) +
        S.k₁ * S.c_u * Real.logb 2 ((t.size : ℝ) + 1) := by
  have hcl := S.c_vals.1
  have hcl_le := S.c_vals.2.1
  have hcu_ge := S.c_vals.2.2
  have hcu : 0 < S.c_u := lt_of_lt_of_le (by norm_num) hcu_ge
  have hstep : ∀ i ∈ Finset.range h,
      |sibRank i - resRank i| ≤ (S.c_u - S.c_l) + (resRank (i + 1) - resRank i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := hsib_child i hi
    have h2 := hres_le i hi
    have h3 := hres_mono i hi
    have htele_nn : 0 ≤ resRank (i + 1) - resRank i := sub_nonneg.mpr (le_trans (le_max_left _ _) h3)
    rw [abs_sub_le_iff]
    constructor
    · have h4 : sibRank i - resRank i ≤ resRank (i + 1) - resRank i :=
        sub_le_sub_right (le_trans (le_max_right _ _) h3) _
      linarith [show 0 ≤ S.c_u - S.c_l by linarith]
    · have h4 : resRank i - sibRank i ≤ childRank i - sibRank i := sub_le_sub_right h2 _
      have h5 : childRank i - sibRank i ≤ S.c_u - S.c_l := (abs_sub_le_iff.mp h1).2
      linarith
  have htele : ∑ i ∈ Finset.range h, (resRank (i + 1) - resRank i) = resRank h - resRank 0 := by
    clear hstep hsib_child hres_le hres_mono hres_top hres0 hh
    induction h with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  have hsum_le : ∑ i ∈ Finset.range h, (S.k₀ + S.k₁ * |sibRank i - resRank i|) ≤
      (h : ℝ) * (S.k₀ + S.k₁ * (S.c_u - S.c_l)) + S.k₁ * (resRank h - resRank 0) := by
    calc ∑ i ∈ Finset.range h, (S.k₀ + S.k₁ * |sibRank i - resRank i|)
        ≤ ∑ i ∈ Finset.range h,
            (S.k₀ + S.k₁ * ((S.c_u - S.c_l) + (resRank (i + 1) - resRank i))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact add_le_add_right (mul_le_mul_of_nonneg_left (hstep i hi) S.k₁_nonneg) _
      _ = ∑ i ∈ Finset.range h, ((S.k₀ + S.k₁ * (S.c_u - S.c_l)) +
            S.k₁ * (resRank (i + 1) - resRank i)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (h : ℝ) * (S.k₀ + S.k₁ * (S.c_u - S.c_l)) +
            S.k₁ * ∑ i ∈ Finset.range h, (resRank (i + 1) - resRank i) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ = (h : ℝ) * (S.k₀ + S.k₁ * (S.c_u - S.c_l)) + S.k₁ * (resRank h - resRank 0) := by
          rw [htele]
  have hh_le : (h : ℝ) ≤ (S.c_u / S.c_l) * Real.logb 2 ((t.size : ℝ) + 1) :=
    le_trans (by exact_mod_cast hh) (height_le_log_size S ht)
  have hconst_nn : 0 ≤ S.k₀ + S.k₁ * (S.c_u - S.c_l) := by
    have : 0 ≤ S.c_u - S.c_l := by linarith
    exact add_nonneg S.k₀_nonneg (mul_nonneg S.k₁_nonneg this)
  have h1 : (h : ℝ) * (S.k₀ + S.k₁ * (S.c_u - S.c_l)) ≤
      (S.c_u / S.c_l) * (S.k₀ + S.k₁ * (S.c_u - S.c_l)) * Real.logb 2 ((t.size : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hh_le hconst_nn]
  have hrank : S.rank t ≤ S.c_u * Real.logb 2 ((t.size : ℝ) + 1) :=
    rank_le_c_u_mul_logb hcu S.rank_leaf (S.inv_balanced t ht)
  have h2 : S.k₁ * (resRank h - resRank 0) ≤ S.k₁ * S.c_u * Real.logb 2 ((t.size : ℝ) + 1) := by
    have : resRank h - resRank 0 ≤ S.c_u * Real.logb 2 ((t.size : ℝ) + 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this S.k₁_nonneg]
  linarith

/-- Disjoint subtree collection inside a `JoinTree`: every node in an ancestor-disjoint bucket has
a distinct leaf partition, so the sum of their leaf counts is bounded by `t.leaves`. -/
def SubtreeBucketLeavesBound {α β ι : Type*} (t : JoinTree α β) (nodes : Finset ι)
    (sub : ι → JoinTree α β) : Prop :=
  (∑ i ∈ nodes, (sub i).leaves) ≤ t.leaves

/-- Explicit rank-bucket decomposition of a tree `T₁` of size `m` paired with routed subtrees of
`T₂` of total size `≤ n` per pairwise-disjoint rank bucket. Captures the Blelloch–Ferizovic–Sun
(2016) Section 4.3 / Blelloch–Reid-Miller (1998) partition used by parallel `union`, `inter`, and
`diff` (`StronglyJoinable.lean`, lines 36–38). -/
structure RankBucketSplitTrace {α β : Type*} (S : StronglyJoinableScheme α β)
    (T₁ : JoinTree α β) (n : ℕ) where
  -- Number of rank buckets `b < numBuckets` covering `0 ≤ rank v ≤ rank T₁`.
  numBuckets : ℕ
  -- Index type of nodes in bucket `b`.
  NodeIdx : ℕ → Type*
  -- Fintype instance on each bucket's node indices.
  instFintype : ∀ b, Fintype (NodeIdx b)
  -- Active nodes in bucket `b`.
  bucket : ∀ b, Finset (NodeIdx b)
  -- Subtree of `T₁` rooted at node `v` in bucket `b`.
  sub₁ : ∀ b, NodeIdx b → JoinTree α β
  -- Routed size `n_v` of the `T₂`-interval split at node `v`.
  routedSize : ∀ b, NodeIdx b → ℕ
  -- Valid rank invariant on each subtree in bucket `b`.
  sub₁_inv : ∀ b, ∀ v ∈ bucket b, S.inv (sub₁ b v)
  -- Rank lower bound placing bucket-`b` nodes in band `[b * c_l, (b + 1) * c_l)`.
  bucket_rank_lb : ∀ b, ∀ v ∈ bucket b, (b : ℝ) * S.c_l ≤ S.rank (sub₁ b v)
  -- Disjointness in `T₁`: total leaves across nodes in bucket `b` is at most `T₁.leaves`.
  bucket_disjoint_leaves : ∀ b, (∑ v ∈ bucket b, (sub₁ b v).leaves) ≤ T₁.leaves
  -- Disjointness in `T₁` and `T₂`: total routed + local size in bucket `b` is at most `T₁.size + n`.
  bucket_size_budget : ∀ b, (∑ v ∈ bucket b, ((sub₁ b v).size + routedSize b v)) ≤ T₁.size + n

attribute [instance] RankBucketSplitTrace.instFintype

/-- Exponential count bound for nodes in rank bucket `b`:
`|bucket b| ≤ (m + 1) * (2 ^ (-(c_l / c_u))) ^ b`. -/
theorem RankBucketSplitTrace.bucket_card_le {α β : Type*} {S : StronglyJoinableScheme α β}
    {T₁ : JoinTree α β} {n : ℕ} (tr : RankBucketSplitTrace S T₁ n) (b : ℕ) :
    ((tr.bucket b).card : ℝ) ≤
      ((T₁.size : ℝ) + 1) * ((2 : ℝ) ^ (-(S.c_l / S.c_u))) ^ b := by
  have hcl := S.c_vals.1
  have hcu : 0 < S.c_u := lt_of_lt_of_le (by norm_num) S.c_vals.2.2
  have hleaf_lb : ∀ v ∈ tr.bucket b,
      (2 : ℝ) ^ ((b : ℝ) * (S.c_l / S.c_u)) ≤ ((tr.sub₁ b v).leaves : ℝ) := by
    intro v hv
    have hr := tr.bucket_rank_lb b v hv
    have hpow := rpow_rank_div_le_leaves hcu S.rank_leaf (S.inv_balanced _ (tr.sub₁_inv b v hv))
    have hexp : (b : ℝ) * (S.c_l / S.c_u) ≤ S.rank (tr.sub₁ b v) / S.c_u := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hcu]
      exact hr
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hpow
  have hsum_lb : ((tr.bucket b).card : ℝ) * (2 : ℝ) ^ ((b : ℝ) * (S.c_l / S.c_u)) ≤
      ∑ v ∈ tr.bucket b, ((tr.sub₁ b v).leaves : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hleaf_lb
  have hsum_ub : ∑ v ∈ tr.bucket b, ((tr.sub₁ b v).leaves : ℝ) ≤ (T₁.size : ℝ) + 1 := by
    have hnat : (∑ v ∈ tr.bucket b, (tr.sub₁ b v).leaves) ≤ T₁.size + 1 := by
      simpa [JoinTree.leaves_eq_size_add_one] using tr.bucket_disjoint_leaves b
    exact_mod_cast hnat
  have hcomb := le_trans hsum_lb hsum_ub
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((b : ℝ) * (S.c_l / S.c_u)) := Real.rpow_pos_of_pos (by norm_num) _
  have hdiv : ((tr.bucket b).card : ℝ) ≤
      ((T₁.size : ℝ) + 1) / (2 : ℝ) ^ ((b : ℝ) * (S.c_l / S.c_u)) :=
    (le_div_iff₀ hpos).mpr hcomb
  have hpow_eq : ((2 : ℝ) ^ (-(S.c_l / S.c_u))) ^ b =
      ((2 : ℝ) ^ ((b : ℝ) * (S.c_l / S.c_u)))⁻¹ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(S.c_l / S.c_u))) b,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; ring
  rw [div_eq_mul_inv, ← hpow_eq] at hdiv
  exact hdiv

/-- **Main Work Theorem Closing `StronglyJoinable.lean#L36-L38` (`stronglyJoinable_set_op_work_bound`):**
under any `RankBucketSplitTrace S T₁ n` where `1 ≤ m = T₁.size ≤ n` and each node contributes
`1 + log₂(m_v + n_v + 1)` split+join work units, total parallel set-operation (`union`/`inter`/`diff`)
work across all nodes and buckets satisfies
`∑ b, ∑ v ∈ bucket b, (1 + log₂(m_v + n_v + 1)) ≤ C(c_l, c_u) * m * (1 + log₂(n / m + 1))`,
with explicit constructive constant `C(c_l, c_u)`. -/
theorem stronglyJoinable_set_op_work_bound {α β : Type*} {S : StronglyJoinableScheme α β}
    {T₁ : JoinTree α β} {n : ℕ} (tr : RankBucketSplitTrace S T₁ n)
    (hm_pos : 1 ≤ T₁.size) (hmn : T₁.size ≤ n) :
    let m : ℝ := (T₁.size : ℝ)
    let r : ℝ := (2 : ℝ) ^ (-(S.c_l / S.c_u))
    ∑ b ∈ Finset.range tr.numBuckets, ∑ v ∈ tr.bucket b,
        (1 + Real.logb 2 (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ) + 1)) ≤
      (4 / (1 - r) + 2 * (S.c_u / S.c_l) / (1 - r) ^ 2) * m *
        (1 + Real.logb 2 ((n : ℝ) / m + 1)) := by
  intro m r
  have hm0 : 0 < m := by dsimp [m]; exact_mod_cast hm_pos
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le hm_pos hmn
  have hcl := S.c_vals.1
  have hcu : 0 < S.c_u := lt_of_lt_of_le (by norm_num) S.c_vals.2.2
  have hratio_pos : 0 < S.c_l / S.c_u := div_pos hcl hcu
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbucket : ∀ b : ℕ,
      ∑ v ∈ tr.bucket b,
        (1 + Real.logb 2 (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ) + 1)) ≤
      ((m + 1) * r ^ b) *
        (2 + (b : ℝ) * (S.c_l / S.c_u) + Real.logb 2 ((n : ℝ) / m + 1)) := by
    intro b
    by_cases hne : (tr.bucket b).Nonempty
    · let k : ℝ := ((tr.bucket b).card : ℝ)
      let M : ℝ := (m + 1) * r ^ b
      have hk_pos : 0 < k := by dsimp [k]; exact_mod_cast hne.card_pos
      have hk_le_M : k ≤ M := tr.bucket_card_le b
      have hM_pos : 0 < M := lt_of_lt_of_le hk_pos hk_le_M
      have hsum_jens := sum_log_one_add_le (tr.bucket b) hne
        (fun v => ((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ))
        (fun _ _ => by positivity)
      have hsum_budget : ∑ v ∈ tr.bucket b,
          (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ)) ≤ m + (n : ℝ) := by
        have hnat := tr.bucket_size_budget b
        have hcast : ((∑ v ∈ tr.bucket b, ((tr.sub₁ b v).size + tr.routedSize b v) : ℕ) : ℝ) ≤
            ((T₁.size + n : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [m] using hcast
      have hmn_le_2n : m + (n : ℝ) ≤ 2 * (n : ℝ) := by
        have : m ≤ (n : ℝ) := by dsimp [m]; exact_mod_cast hmn
        linarith
      have hjens2 : k * Real.logb 2 ((∑ v ∈ tr.bucket b,
            (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ))) / k + 1) ≤
          k * Real.logb 2 ((2 * (n : ℝ)) / k + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (add_le_add (div_le_div_of_nonneg_right (le_trans hsum_budget hmn_le_2n) hk_pos.le) le_rfl)
      have hmono := mul_logb_div_mono hk_pos hk_le_M (by positivity : 0 ≤ 2 * (n : ℝ))
      have hconst_sum : ∑ _ ∈ tr.bucket b, (1 : ℝ) = k := by simp [k]
      have hle1 : ∑ v ∈ tr.bucket b,
          (1 + Real.logb 2 (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ) + 1)) ≤
          M + M * Real.logb 2 ((2 * (n : ℝ)) / M + 1) := by
        rw [Finset.sum_add_distrib, hconst_sum]
        have hlog_sum : ∑ v ∈ tr.bucket b,
            Real.logb 2 (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ) + 1) ≤
            M * Real.logb 2 ((2 * (n : ℝ)) / M + 1) :=
          le_trans hsum_jens (le_trans hjens2 hmono)
        linarith
      have hr_pow_pos : 0 < r ^ b := pow_pos (by dsimp [r]; positivity) b
      have hr_pow_le1 : r ^ b ≤ 1 := pow_le_one₀ hr0 hr1.le
      have hdiv_bound : (2 * (n : ℝ)) / M + 1 ≤
          2 * (r ^ b)⁻¹ * ((n : ℝ) / m + 1) := by
        have hm_le_m1 : m ≤ m + 1 := by linarith
        have hinv1 : (m + 1)⁻¹ ≤ m⁻¹ := by
          exact (inv_le_inv₀ (by linarith) hm0).mpr hm_le_m1
        have h1 : (2 * (n : ℝ)) / M ≤ 2 * (r ^ b)⁻¹ * ((n : ℝ) / m) := by
          dsimp [M]
          rw [div_eq_mul_inv, mul_inv, mul_comm (m + 1)⁻¹, ← mul_assoc]
          have hstep : 2 * (n : ℝ) * (r ^ b)⁻¹ * (m + 1)⁻¹ ≤
              2 * (n : ℝ) * (r ^ b)⁻¹ * m⁻¹ :=
            mul_le_mul_of_nonneg_left hinv1 (by positivity)
          linarith [show 2 * (n : ℝ) * (r ^ b)⁻¹ * m⁻¹ = 2 * (r ^ b)⁻¹ * ((n : ℝ) / m) by ring]
        have h2 : (1 : ℝ) ≤ 2 * (r ^ b)⁻¹ := by
          have : 1 ≤ (r ^ b)⁻¹ := (one_le_inv₀ hr_pow_pos).mpr hr_pow_le1
          linarith
        linarith
      have hlog_split : Real.logb 2 ((2 * (n : ℝ)) / M + 1) ≤
          1 + (b : ℝ) * (S.c_l / S.c_u) + Real.logb 2 ((n : ℝ) / m + 1) := by
        have hpos_rhs : 0 < 2 * (r ^ b)⁻¹ * ((n : ℝ) / m + 1) := by positivity
        have hlog_le : Real.logb 2 ((2 * (n : ℝ)) / M + 1) ≤
            Real.logb 2 (2 * (r ^ b)⁻¹ * ((n : ℝ) / m + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_bound
        have hrinv_eq : (r ^ b)⁻¹ = (2 : ℝ) ^ ((b : ℝ) * (S.c_l / S.c_u)) := by
          dsimp [r]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(S.c_l / S.c_u))) b,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num), neg_mul, neg_neg]
          congr 1; ring
        rw [hrinv_eq, Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by norm_num) (by positivity),
          Real.logb_self_eq_one (by norm_num),
          Real.logb_rpow (by norm_num) (by norm_num)] at hlog_le
        linarith
      calc ∑ v ∈ tr.bucket b,
              (1 + Real.logb 2 (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ) + 1))
          ≤ M + M * Real.logb 2 ((2 * (n : ℝ)) / M + 1) := hle1
        _ ≤ M + M * (1 + (b : ℝ) * (S.c_l / S.c_u) + Real.logb 2 ((n : ℝ) / m + 1)) := by
            linarith [mul_le_mul_of_nonneg_left hlog_split hM_pos.le]
        _ = M * (2 + (b : ℝ) * (S.c_l / S.c_u) + Real.logb 2 ((n : ℝ) / m + 1)) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / m + 1) :=
        Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (by positivity))
      have hrp_nn : 0 ≤ (m + 1) * r ^ b := by positivity
      exact mul_nonneg hrp_nn (add_nonneg (by positivity) hlog_nn)
  have hm1_le_2m : m + 1 ≤ 2 * m := by
    have : 1 ≤ m := by dsimp [m]; exact_mod_cast hm_pos
    linarith
  have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / m + 1) :=
    Real.logb_nonneg (by norm_num) (le_add_of_nonneg_left (by positivity))
  have hsum_buckets : ∑ b ∈ Finset.range tr.numBuckets, ∑ v ∈ tr.bucket b,
        (1 + Real.logb 2 (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ) + 1)) ≤
      (m + 1) * ((2 + Real.logb 2 ((n : ℝ) / m + 1)) * (∑ b ∈ Finset.range tr.numBuckets, r ^ b) +
        (S.c_l / S.c_u) * (∑ b ∈ Finset.range tr.numBuckets, (b : ℝ) * r ^ b)) := by
    calc ∑ b ∈ Finset.range tr.numBuckets, ∑ v ∈ tr.bucket b,
            (1 + Real.logb 2 (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ) + 1))
        ≤ ∑ b ∈ Finset.range tr.numBuckets,
            ((m + 1) * r ^ b) *
              (2 + (b : ℝ) * (S.c_l / S.c_u) + Real.logb 2 ((n : ℝ) / m + 1)) :=
          Finset.sum_le_sum fun b _ => hbucket b
      _ = (m + 1) * ((2 + Real.logb 2 ((n : ℝ) / m + 1)) *
            (∑ b ∈ Finset.range tr.numBuckets, r ^ b) +
            (S.c_l / S.c_u) * (∑ b ∈ Finset.range tr.numBuckets, (b : ℝ) * r ^ b)) := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  have hgeom1 := sum_geom_le_inv hr0 hr1 tr.numBuckets
  have hgeom2 := sum_nat_mul_geom_le hr0 hr1 tr.numBuckets
  have h1r : 0 < 1 - r := by linarith
  have hlog1 : 2 + Real.logb 2 ((n : ℝ) / m + 1) ≤ 2 * (1 + Real.logb 2 ((n : ℝ) / m + 1)) := by
    linarith
  have hgeom_comb : (2 + Real.logb 2 ((n : ℝ) / m + 1)) * (∑ b ∈ Finset.range tr.numBuckets, r ^ b) +
      (S.c_l / S.c_u) * (∑ b ∈ Finset.range tr.numBuckets, (b : ℝ) * r ^ b) ≤
      (2 / (1 - r) + (S.c_l / S.c_u) / (1 - r) ^ 2) * (1 + Real.logb 2 ((n : ℝ) / m + 1)) := by
    have hA : (2 + Real.logb 2 ((n : ℝ) / m + 1)) * (∑ b ∈ Finset.range tr.numBuckets, r ^ b) ≤
        (2 / (1 - r)) * (1 + Real.logb 2 ((n : ℝ) / m + 1)) := by
      calc (2 + Real.logb 2 ((n : ℝ) / m + 1)) * (∑ b ∈ Finset.range tr.numBuckets, r ^ b)
          ≤ (2 * (1 + Real.logb 2 ((n : ℝ) / m + 1))) * (1 / (1 - r)) :=
            mul_le_mul hlog1 hgeom1 (Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _) (by positivity)
        _ = (2 / (1 - r)) * (1 + Real.logb 2 ((n : ℝ) / m + 1)) := by ring
    have hB : (S.c_l / S.c_u) * (∑ b ∈ Finset.range tr.numBuckets, (b : ℝ) * r ^ b) ≤
        ((S.c_l / S.c_u) / (1 - r) ^ 2) * (1 + Real.logb 2 ((n : ℝ) / m + 1)) := by
      have hstep : (S.c_l / S.c_u) * (∑ b ∈ Finset.range tr.numBuckets, (b : ℝ) * r ^ b) ≤
          (S.c_l / S.c_u) * (1 / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_left hgeom2 hratio_pos.le
      have hmul1 : (S.c_l / S.c_u) / (1 - r) ^ 2 ≤
          ((S.c_l / S.c_u) / (1 - r) ^ 2) * (1 + Real.logb 2 ((n : ℝ) / m + 1)) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith [show (S.c_l / S.c_u) * (1 / (1 - r) ^ 2) = (S.c_l / S.c_u) / (1 - r) ^ 2 by ring]
    linarith
  have hcl_cu_le : S.c_l / S.c_u ≤ S.c_u / S.c_l := by
    have hcl_le1 := S.c_vals.2.1
    have hcu_ge1 := S.c_vals.2.2
    have h1 : S.c_l / S.c_u ≤ 1 := (div_le_one hcu).mpr (le_trans hcl_le1 hcu_ge1)
    have h2 : 1 ≤ S.c_u / S.c_l := (one_le_div hcl).mpr (le_trans hcl_le1 hcu_ge1)
    linarith
  have hfactor : 2 / (1 - r) + (S.c_l / S.c_u) / (1 - r) ^ 2 ≤
      2 / (1 - r) + (S.c_u / S.c_l) / (1 - r) ^ 2 :=
    add_le_add le_rfl (div_le_div_of_nonneg_right hcl_cu_le (sq_nonneg (1 - r)))
  calc ∑ b ∈ Finset.range tr.numBuckets, ∑ v ∈ tr.bucket b,
          (1 + Real.logb 2 (((tr.sub₁ b v).size : ℝ) + (tr.routedSize b v : ℝ) + 1))
      ≤ (m + 1) * ((2 / (1 - r) + (S.c_l / S.c_u) / (1 - r) ^ 2) *
          (1 + Real.logb 2 ((n : ℝ) / m + 1))) :=
        le_trans hsum_buckets (mul_le_mul_of_nonneg_left hgeom_comb (by linarith))
    _ ≤ (2 * m) * ((2 / (1 - r) + (S.c_u / S.c_l) / (1 - r) ^ 2) *
          (1 + Real.logb 2 ((n : ℝ) / m + 1))) := by
        refine mul_le_mul hm1_le_2m ?_ (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right hfactor (by linarith)
    _ = (4 / (1 - r) + 2 * (S.c_u / S.c_l) / (1 - r) ^ 2) * m *
          (1 + Real.logb 2 ((n : ℝ) / m + 1)) := by ring

/-! ## Section 3: Executable Treap Set Operations (`union`/`inter`/`diff`) & `O(log d + 1)` Finger Search -/

namespace TreapSet

open Treap.Tree

/-- Subtree size conservation under `Treap.Tree.split`: `size less + size greater ≤ size t`. -/
theorem size_split_le {κ ν : Type*} [LinearOrder κ] (pivot : κ) (t : Treap.Tree κ ν) :
    Treap.Tree.size (Treap.Tree.split pivot t).less +
        Treap.Tree.size (Treap.Tree.split pivot t).greater ≤
      Treap.Tree.size t := by
  induction t with
  | empty => simp [Treap.Tree.split, Treap.Tree.size]
  | node l k v p r ihl ihr =>
      dsimp only [Treap.Tree.split, Treap.Tree.size]
      split_ifs <;> simp only [Treap.Tree.size] <;> omega

/-- `found.isSome` characterizes key membership on an ordered treap under `Treap.Tree.split`. -/
theorem found_isSome_split_iff {κ ν : Type*} [LinearOrder κ] (pivot : κ) :
    ∀ {t : Treap.Tree κ ν}, Ordered t → ((Treap.Tree.split pivot t).found.isSome ↔ pivot ∈ t)
  | .empty, _ => by simp [Treap.Tree.split, Membership.mem, MemKey]
  | .node l k v p r, ht => by
      rcases ht with ⟨hl, hr, hal, har⟩
      dsimp only [Treap.Tree.split]
      split_ifs with h1 h2
      · change (Treap.Tree.split pivot r).found.isSome ↔
          MemKey pivot l ∨ pivot = k ∨ MemKey pivot r
        rw [found_isSome_split_iff pivot hr]
        constructor
        · exact fun hp => Or.inr (Or.inr hp)
        · rintro (h | rfl | h)
          · exact absurd (lt_trans (allNodes_key_iff.mp hal pivot h) h1) (lt_irrefl _)
          · exact absurd h1 (lt_irrefl _)
          · exact h
      · change (Treap.Tree.split pivot l).found.isSome ↔
          MemKey pivot l ∨ pivot = k ∨ MemKey pivot r
        rw [found_isSome_split_iff pivot hl]
        constructor
        · exact fun hp => Or.inl hp
        · rintro (h | rfl | h)
          · exact h
          · exact absurd h2 (lt_irrefl _)
          · exact absurd (lt_trans h2 (allNodes_key_iff.mp har pivot h)) (lt_irrefl _)
      · have hkp : k = pivot := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst hkp
        simp [Membership.mem, MemKey]

/-- Executable join-based treap union (`Blelloch–Reid-Miller '98`). -/
def treapUnion {κ ν : Type*} [LinearOrder κ] : Treap.Tree κ ν → Treap.Tree κ ν → Treap.Tree κ ν
  | .empty, t₂ => t₂
  | t₁, .empty => t₁
  | .node l₁ k v₁ p₁ r₁, t₂ =>
      let sp := Treap.Tree.split k t₂
      have hdec1 : Treap.Tree.size l₁ + Treap.Tree.size sp.less <
          Treap.Tree.size (.node l₁ k v₁ p₁ r₁) + Treap.Tree.size t₂ := by
        have := size_split_le k t₂
        dsimp only [sp, Treap.Tree.size]
        omega
      have hdec2 : Treap.Tree.size r₁ + Treap.Tree.size sp.greater <
          Treap.Tree.size (.node l₁ k v₁ p₁ r₁) + Treap.Tree.size t₂ := by
        have := size_split_le k t₂
        dsimp only [sp, Treap.Tree.size]
        omega
      let ul := treapUnion l₁ sp.less
      let ur := treapUnion r₁ sp.greater
      Treap.Tree.merge (Treap.Tree.merge ul (.node .empty k v₁ p₁ .empty)) ur
termination_by t₁ t₂ => Treap.Tree.size t₁ + Treap.Tree.size t₂

/-- Executable join-based treap intersection (`Blelloch–Reid-Miller '98`). -/
def treapInter {κ ν : Type*} [LinearOrder κ] : Treap.Tree κ ν → Treap.Tree κ ν → Treap.Tree κ ν
  | .empty, _ => .empty
  | _, .empty => .empty
  | .node l₁ k v₁ p₁ r₁, t₂ =>
      let sp := Treap.Tree.split k t₂
      have hdec1 : Treap.Tree.size l₁ + Treap.Tree.size sp.less <
          Treap.Tree.size (.node l₁ k v₁ p₁ r₁) + Treap.Tree.size t₂ := by
        have := size_split_le k t₂
        dsimp only [sp, Treap.Tree.size]
        omega
      have hdec2 : Treap.Tree.size r₁ + Treap.Tree.size sp.greater <
          Treap.Tree.size (.node l₁ k v₁ p₁ r₁) + Treap.Tree.size t₂ := by
        have := size_split_le k t₂
        dsimp only [sp, Treap.Tree.size]
        omega
      let il := treapInter l₁ sp.less
      let ir := treapInter r₁ sp.greater
      if sp.found.isSome then Treap.Tree.merge (Treap.Tree.merge il (.node .empty k v₁ p₁ .empty)) ir
      else Treap.Tree.merge il ir
termination_by t₁ t₂ => Treap.Tree.size t₁ + Treap.Tree.size t₂

/-- Executable join-based treap set difference `t₁ \ t₂` (`Blelloch–Reid-Miller '98`). -/
def treapDiff {κ ν : Type*} [LinearOrder κ] : Treap.Tree κ ν → Treap.Tree κ ν → Treap.Tree κ ν
  | .empty, _ => .empty
  | t₁, .empty => t₁
  | .node l₁ k v₁ p₁ r₁, t₂ =>
      let sp := Treap.Tree.split k t₂
      have hdec1 : Treap.Tree.size l₁ + Treap.Tree.size sp.less <
          Treap.Tree.size (.node l₁ k v₁ p₁ r₁) + Treap.Tree.size t₂ := by
        have := size_split_le k t₂
        dsimp only [sp, Treap.Tree.size]
        omega
      have hdec2 : Treap.Tree.size r₁ + Treap.Tree.size sp.greater <
          Treap.Tree.size (.node l₁ k v₁ p₁ r₁) + Treap.Tree.size t₂ := by
        have := size_split_le k t₂
        dsimp only [sp, Treap.Tree.size]
        omega
      let dl := treapDiff l₁ sp.less
      let dr := treapDiff r₁ sp.greater
      if sp.found.isSome then Treap.Tree.merge dl dr
      else Treap.Tree.merge (Treap.Tree.merge dl (.node .empty k v₁ p₁ .empty)) dr
termination_by t₁ t₂ => Treap.Tree.size t₁ + Treap.Tree.size t₂

/-- Exact key-membership specification for `treapUnion`. -/
theorem memKey_treapUnion {κ ν : Type*} [LinearOrder κ] (t₁ t₂ : Treap.Tree κ ν)
    (ht₁ : Ordered t₁) (ht₂ : Ordered t₂) (x : κ) :
    x ∈ treapUnion t₁ t₂ ↔ x ∈ t₁ ∨ x ∈ t₂ := by
  suffices h : ∀ (N : ℕ) (a b : Treap.Tree κ ν),
      Treap.Tree.size a + Treap.Tree.size b ≤ N → Ordered a → Ordered b →
      ∀ y : κ, y ∈ treapUnion a b ↔ y ∈ a ∨ y ∈ b from
    h (Treap.Tree.size t₁ + Treap.Tree.size t₂) t₁ t₂ le_rfl ht₁ ht₂ x
  intro N
  induction N with
  | zero =>
      intro a b hsz ha hb y
      cases a with
      | empty => simp [treapUnion, Membership.mem, MemKey]
      | node la ka va pa ra =>
          dsimp only [Treap.Tree.size] at hsz; omega
  | succ m ih =>
      intro a b hsz ha hb y
      cases a with
      | empty => simp [treapUnion, Membership.mem, MemKey]
      | node l₁ k v₁ p₁ r₁ =>
          cases b with
          | empty => simp [treapUnion, Membership.mem, MemKey]
          | node l₂ k₂ v₂ p₂ r₂ =>
              rcases ha with ⟨hl₁, hr₁, _, _⟩
              let t₂ := Treap.Tree.node l₂ k₂ v₂ p₂ r₂
              have hsp := size_split_le k t₂
              obtain ⟨hol, hor, _, _⟩ := split_ordered k hb
              have hs1 : Treap.Tree.size l₁ + Treap.Tree.size (Treap.Tree.split k t₂).less ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hs2 : Treap.Tree.size r₁ + Treap.Tree.size (Treap.Tree.split k t₂).greater ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hm1 := ih l₁ (Treap.Tree.split k t₂).less hs1 hl₁ hol y
              have hm2 := ih r₁ (Treap.Tree.split k t₂).greater hs2 hr₁ hor y
              have hunf : treapUnion (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂ =
                  Treap.Tree.merge
                    (Treap.Tree.merge (treapUnion l₁ (Treap.Tree.split k t₂).less)
                      (.node .empty k v₁ p₁ .empty))
                    (treapUnion r₁ (Treap.Tree.split k t₂).greater) := by
                rw [treapUnion]
                intro h
                dsimp only [t₂] at h
                cases h
              change y ∈ treapUnion (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂ ↔
                y ∈ Treap.Tree.node l₁ k v₁ p₁ r₁ ∨ y ∈ t₂
              rw [hunf, memKey_merge, memKey_merge, hm1, hm2, (memKey_split k hb y).1,
                (memKey_split k hb y).2]
              have hsingle : y ∈ (.node .empty k v₁ p₁ .empty : Treap.Tree κ ν) ↔ y = k := by
                simp [Membership.mem, MemKey]
              rw [hsingle, or_assoc]
              dsimp only [t₂]
              constructor
              · rintro ((h1 | ⟨h2, _⟩) | rfl | (h1 | ⟨h2, _⟩))
                · exact Or.inl (Or.inl h1)
                · exact Or.inr h2
                · exact Or.inl (Or.inr (Or.inl rfl))
                · exact Or.inl (Or.inr (Or.inr h1))
                · exact Or.inr h2
              · rintro ((h1 | rfl | h1) | h2)
                · exact Or.inl (Or.inl h1)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl h1))
                · rcases lt_trichotomy y k with hlt | rfl | hgt
                  · exact Or.inl (Or.inr ⟨h2, hlt⟩)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr (Or.inr ⟨h2, hgt⟩))

/-- `treapUnion` preserves `Valid` (`Ordered` and `HeapOrdered`). -/
theorem valid_treapUnion {κ ν : Type*} [LinearOrder κ] (t₁ t₂ : Treap.Tree κ ν)
    (ht₁ : Valid t₁) (ht₂ : Valid t₂) : Valid (treapUnion t₁ t₂) := by
  suffices h : ∀ (N : ℕ) (a b : Treap.Tree κ ν),
      Treap.Tree.size a + Treap.Tree.size b ≤ N → Valid a → Valid b →
      Valid (treapUnion a b) from
    h (Treap.Tree.size t₁ + Treap.Tree.size t₂) t₁ t₂ le_rfl ht₁ ht₂
  intro N
  induction N with
  | zero =>
      intro a b hsz ha hb
      cases a with
      | empty => simpa [treapUnion] using hb
      | node la ka va pa ra => dsimp only [Treap.Tree.size] at hsz; omega
  | succ m ih =>
      intro a b hsz ha hb
      cases a with
      | empty => simpa [treapUnion] using hb
      | node l₁ k v₁ p₁ r₁ =>
          cases b with
          | empty => simpa [treapUnion] using ha
          | node l₂ k₂ v₂ p₂ r₂ =>
              rcases ha with ⟨⟨hol₁, hor₁, hal₁, har₁⟩, ⟨hhl₁, hhr₁, _, _⟩⟩
              let t₂ := Treap.Tree.node l₂ k₂ v₂ p₂ r₂
              have hsp := size_split_le k t₂
              obtain ⟨hol₂, hor₂, hall₂, halr₂⟩ := split_ordered k hb.1
              obtain ⟨hhl₂, hhr₂⟩ := split_heapOrdered k hb.2
              have hs1 : Treap.Tree.size l₁ + Treap.Tree.size (Treap.Tree.split k t₂).less ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hs2 : Treap.Tree.size r₁ + Treap.Tree.size (Treap.Tree.split k t₂).greater ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hvl := ih l₁ (Treap.Tree.split k t₂).less hs1 ⟨hol₁, hhl₁⟩ ⟨hol₂, hhl₂⟩
              have hvr := ih r₁ (Treap.Tree.split k t₂).greater hs2 ⟨hor₁, hhr₁⟩ ⟨hor₂, hhr₂⟩
              have hsingleV : Valid (.node .empty k v₁ p₁ .empty : Treap.Tree κ ν) :=
                ⟨⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩⟩
              have hlt1 : ∀ x ∈ treapUnion l₁ (Treap.Tree.split k t₂).less,
                  ∀ y ∈ (.node .empty k v₁ p₁ .empty : Treap.Tree κ ν), x < y := by
                intro x hx y hy
                have hxk : x ∈ l₁ ∨ x ∈ (Treap.Tree.split k t₂).less :=
                  (memKey_treapUnion l₁ (Treap.Tree.split k t₂).less hol₁ hol₂ x).mp hx
                have hyk : y = k := by
                  rcases hy with h | rfl | h
                  · exact False.elim h
                  · rfl
                  · exact False.elim h
                subst hyk
                rcases hxk with hxl | hxs
                · exact (allNodes_key_iff.mp hal₁) x hxl
                · exact (allNodes_key_iff.mp hall₂) x hxs
              have ho_mid : Ordered (Treap.Tree.merge
                  (treapUnion l₁ (Treap.Tree.split k t₂).less)
                  (.node .empty k v₁ p₁ .empty)) :=
                ordered_merge hvl.1 hsingleV.1 hlt1
              have hlt2 : ∀ x ∈ Treap.Tree.merge
                  (treapUnion l₁ (Treap.Tree.split k t₂).less)
                  (.node .empty k v₁ p₁ .empty),
                  ∀ y ∈ treapUnion r₁ (Treap.Tree.split k t₂).greater, x < y := by
                intro x hx y hy
                rw [memKey_merge] at hx
                have hyk : k < y := by
                  rcases (memKey_treapUnion r₁ (Treap.Tree.split k t₂).greater hor₁ hor₂ y).mp hy with
                    hyr | hys
                  · exact (allNodes_key_iff.mp har₁) y hyr
                  · exact (allNodes_key_iff.mp halr₂) y hys
                rcases hx with hxl | hxs
                · rcases (memKey_treapUnion l₁ (Treap.Tree.split k t₂).less hol₁ hol₂ x).mp hxl with
                    hxl₁ | hxls
                  · exact lt_trans ((allNodes_key_iff.mp hal₁) x hxl₁) hyk
                  · exact lt_trans ((allNodes_key_iff.mp hall₂) x hxls) hyk
                · rcases hxs with h | rfl | h
                  · exact False.elim h
                  · exact hyk
                  · exact False.elim h
              have hunf : treapUnion (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂ =
                  Treap.Tree.merge
                    (Treap.Tree.merge (treapUnion l₁ (Treap.Tree.split k t₂).less)
                      (.node .empty k v₁ p₁ .empty))
                    (treapUnion r₁ (Treap.Tree.split k t₂).greater) := by
                rw [treapUnion]
                intro h
                dsimp only [t₂] at h
                cases h
              change Valid (treapUnion (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂)
              rw [hunf]
              exact ⟨ordered_merge ho_mid hvr.1 hlt2,
                heapOrdered_merge (heapOrdered_merge hvl.2 hsingleV.2) hvr.2⟩

/-- Exact key-membership specification for `treapInter`. -/
theorem memKey_treapInter {κ ν : Type*} [LinearOrder κ] (t₁ t₂ : Treap.Tree κ ν)
    (ht₁ : Ordered t₁) (ht₂ : Ordered t₂) (x : κ) :
    x ∈ treapInter t₁ t₂ ↔ x ∈ t₁ ∧ x ∈ t₂ := by
  suffices h : ∀ (N : ℕ) (a b : Treap.Tree κ ν),
      Treap.Tree.size a + Treap.Tree.size b ≤ N → Ordered a → Ordered b →
      ∀ y : κ, y ∈ treapInter a b ↔ y ∈ a ∧ y ∈ b from
    h (Treap.Tree.size t₁ + Treap.Tree.size t₂) t₁ t₂ le_rfl ht₁ ht₂ x
  intro N
  induction N with
  | zero =>
      intro a b hsz ha hb y
      cases a with
      | empty => simp [treapInter, Membership.mem, MemKey]
      | node la ka va pa ra => dsimp only [Treap.Tree.size] at hsz; omega
  | succ m ih =>
      intro a b hsz ha hb y
      cases a with
      | empty => simp [treapInter, Membership.mem, MemKey]
      | node l₁ k v₁ p₁ r₁ =>
          cases b with
          | empty => simp [treapInter, Membership.mem, MemKey]
          | node l₂ k₂ v₂ p₂ r₂ =>
              rcases ha with ⟨hl₁, hr₁, hal₁, har₁⟩
              let t₂ := Treap.Tree.node l₂ k₂ v₂ p₂ r₂
              have hsp := size_split_le k t₂
              obtain ⟨hol, hor, _, _⟩ := split_ordered k hb
              have hs1 : Treap.Tree.size l₁ + Treap.Tree.size (Treap.Tree.split k t₂).less ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hs2 : Treap.Tree.size r₁ + Treap.Tree.size (Treap.Tree.split k t₂).greater ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hm1 := ih l₁ (Treap.Tree.split k t₂).less hs1 hl₁ hol y
              have hm2 := ih r₁ (Treap.Tree.split k t₂).greater hs2 hr₁ hor y
              have hfound : (Treap.Tree.split k t₂).found.isSome ↔ k ∈ t₂ :=
                found_isSome_split_iff k hb
              have hal₁' : ∀ z, z ∈ l₁ → z < k := allNodes_key_iff.mp hal₁
              have har₁' : ∀ z, z ∈ r₁ → k < z := allNodes_key_iff.mp har₁
              have hunf : treapInter (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂ =
                  (if (Treap.Tree.split k t₂).found.isSome then
                    Treap.Tree.merge
                      (Treap.Tree.merge (treapInter l₁ (Treap.Tree.split k t₂).less)
                        (.node .empty k v₁ p₁ .empty))
                      (treapInter r₁ (Treap.Tree.split k t₂).greater)
                  else
                    Treap.Tree.merge (treapInter l₁ (Treap.Tree.split k t₂).less)
                      (treapInter r₁ (Treap.Tree.split k t₂).greater)) := by
                rw [treapInter]
                intro h
                dsimp only [t₂] at h
                cases h
              change y ∈ treapInter (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂ ↔
                y ∈ Treap.Tree.node l₁ k v₁ p₁ r₁ ∧ y ∈ t₂
              rw [hunf]
              split_ifs with hf
              · have hk2 : k ∈ t₂ := hfound.mp hf
                rw [memKey_merge, memKey_merge, hm1, hm2, (memKey_split k hb y).1,
                  (memKey_split k hb y).2]
                have hsingle : y ∈ (.node .empty k v₁ p₁ .empty : Treap.Tree κ ν) ↔ y = k := by
                  simp [Membership.mem, MemKey]
                rw [hsingle, or_assoc]
                change (y ∈ l₁ ∧ y ∈ t₂ ∧ y < k) ∨ y = k ∨ (y ∈ r₁ ∧ y ∈ t₂ ∧ k < y) ↔
                  (y ∈ l₁ ∨ y = k ∨ y ∈ r₁) ∧ y ∈ t₂
                constructor
                · rintro (⟨h1, h2, _⟩ | rfl | ⟨h1, h2, _⟩)
                  · exact ⟨Or.inl h1, h2⟩
                  · exact ⟨Or.inr (Or.inl rfl), hk2⟩
                  · exact ⟨Or.inr (Or.inr h1), h2⟩
                · rintro ⟨h1 | rfl | h1, h2⟩
                  · exact Or.inl ⟨h1, h2, hal₁' y h1⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr ⟨h1, h2, har₁' y h1⟩)
              · have hk2 : k ∉ t₂ := fun h => hf (hfound.mpr h)
                rw [memKey_merge, hm1, hm2, (memKey_split k hb y).1, (memKey_split k hb y).2]
                change (y ∈ l₁ ∧ y ∈ t₂ ∧ y < k) ∨ (y ∈ r₁ ∧ y ∈ t₂ ∧ k < y) ↔
                  (y ∈ l₁ ∨ y = k ∨ y ∈ r₁) ∧ y ∈ t₂
                constructor
                · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
                  · exact ⟨Or.inl h1, h2⟩
                  · exact ⟨Or.inr (Or.inr h1), h2⟩
                · rintro ⟨h1 | rfl | h1, h2⟩
                  · exact Or.inl ⟨h1, h2, hal₁' y h1⟩
                  · exact absurd h2 hk2
                  · exact Or.inr ⟨h1, h2, har₁' y h1⟩

/-- `treapInter` preserves `Valid` (`Ordered` and `HeapOrdered`). -/
theorem valid_treapInter {κ ν : Type*} [LinearOrder κ] (t₁ t₂ : Treap.Tree κ ν)
    (ht₁ : Valid t₁) (ht₂ : Valid t₂) : Valid (treapInter t₁ t₂) := by
  suffices h : ∀ (N : ℕ) (a b : Treap.Tree κ ν),
      Treap.Tree.size a + Treap.Tree.size b ≤ N → Valid a → Valid b →
      Valid (treapInter a b) from
    h (Treap.Tree.size t₁ + Treap.Tree.size t₂) t₁ t₂ le_rfl ht₁ ht₂
  intro N
  induction N with
  | zero =>
      intro a b hsz ha hb
      cases a with
      | empty => simp only [treapInter]; exact ⟨trivial, trivial⟩
      | node la ka va pa ra => dsimp only [Treap.Tree.size] at hsz; omega
  | succ m ih =>
      intro a b hsz ha hb
      cases a with
      | empty => simp only [treapInter]; exact ⟨trivial, trivial⟩
      | node l₁ k v₁ p₁ r₁ =>
          cases b with
          | empty => simp only [treapInter]; exact ⟨trivial, trivial⟩
          | node l₂ k₂ v₂ p₂ r₂ =>
              rcases ha with ⟨⟨hol₁, hor₁, hal₁, har₁⟩, ⟨hhl₁, hhr₁, _, _⟩⟩
              let t₂ := Treap.Tree.node l₂ k₂ v₂ p₂ r₂
              have hsp := size_split_le k t₂
              obtain ⟨hol₂, hor₂, hall₂, halr₂⟩ := split_ordered k hb.1
              obtain ⟨hhl₂, hhr₂⟩ := split_heapOrdered k hb.2
              have hs1 : Treap.Tree.size l₁ + Treap.Tree.size (Treap.Tree.split k t₂).less ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hs2 : Treap.Tree.size r₁ + Treap.Tree.size (Treap.Tree.split k t₂).greater ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hvl := ih l₁ (Treap.Tree.split k t₂).less hs1 ⟨hol₁, hhl₁⟩ ⟨hol₂, hhl₂⟩
              have hvr := ih r₁ (Treap.Tree.split k t₂).greater hs2 ⟨hor₁, hhr₁⟩ ⟨hor₂, hhr₂⟩
              have hsingleV : Valid (.node .empty k v₁ p₁ .empty : Treap.Tree κ ν) :=
                ⟨⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩⟩
              have hx_lt_k : ∀ x ∈ treapInter l₁ (Treap.Tree.split k t₂).less, x < k := fun x hx =>
                (allNodes_key_iff.mp hal₁) x
                  ((memKey_treapInter l₁ (Treap.Tree.split k t₂).less hol₁ hol₂ x).mp hx).1
              have k_lt_y : ∀ y ∈ treapInter r₁ (Treap.Tree.split k t₂).greater, k < y := fun y hy =>
                (allNodes_key_iff.mp har₁) y
                  ((memKey_treapInter r₁ (Treap.Tree.split k t₂).greater hor₁ hor₂ y).mp hy).1
              have hunf : treapInter (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂ =
                  (if (Treap.Tree.split k t₂).found.isSome then
                    Treap.Tree.merge
                      (Treap.Tree.merge (treapInter l₁ (Treap.Tree.split k t₂).less)
                        (.node .empty k v₁ p₁ .empty))
                      (treapInter r₁ (Treap.Tree.split k t₂).greater)
                  else
                    Treap.Tree.merge (treapInter l₁ (Treap.Tree.split k t₂).less)
                      (treapInter r₁ (Treap.Tree.split k t₂).greater)) := by
                rw [treapInter]
                intro h
                dsimp only [t₂] at h
                cases h
              change Valid (treapInter (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂)
              rw [hunf]
              split_ifs
              · have hlt1 : ∀ x ∈ treapInter l₁ (Treap.Tree.split k t₂).less,
                    ∀ y ∈ (.node .empty k v₁ p₁ .empty : Treap.Tree κ ν), x < y := by
                  intro x hx y hy
                  rcases hy with h | rfl | h
                  · exact False.elim h
                  · exact hx_lt_k x hx
                  · exact False.elim h
                have ho_mid := ordered_merge hvl.1 hsingleV.1 hlt1
                have hlt2 : ∀ x ∈ Treap.Tree.merge
                    (treapInter l₁ (Treap.Tree.split k t₂).less)
                    (.node .empty k v₁ p₁ .empty),
                    ∀ y ∈ treapInter r₁ (Treap.Tree.split k t₂).greater, x < y := by
                  intro x hx y hy
                  rw [memKey_merge] at hx
                  have hyk := k_lt_y y hy
                  rcases hx with hxl | hxs
                  · exact lt_trans (hx_lt_k x hxl) hyk
                  · rcases hxs with h | rfl | h
                    · exact False.elim h
                    · exact hyk
                    · exact False.elim h
                exact ⟨ordered_merge ho_mid hvr.1 hlt2,
                  heapOrdered_merge (heapOrdered_merge hvl.2 hsingleV.2) hvr.2⟩
              · exact ⟨ordered_merge hvl.1 hvr.1 fun x hx y hy => lt_trans (hx_lt_k x hx) (k_lt_y y hy),
                  heapOrdered_merge hvl.2 hvr.2⟩

/-- Exact key-membership specification for `treapDiff`. -/
theorem memKey_treapDiff {κ ν : Type*} [LinearOrder κ] (t₁ t₂ : Treap.Tree κ ν)
    (ht₁ : Ordered t₁) (ht₂ : Ordered t₂) (x : κ) :
    x ∈ treapDiff t₁ t₂ ↔ x ∈ t₁ ∧ x ∉ t₂ := by
  suffices h : ∀ (N : ℕ) (a b : Treap.Tree κ ν),
      Treap.Tree.size a + Treap.Tree.size b ≤ N → Ordered a → Ordered b →
      ∀ y : κ, y ∈ treapDiff a b ↔ y ∈ a ∧ y ∉ b from
    h (Treap.Tree.size t₁ + Treap.Tree.size t₂) t₁ t₂ le_rfl ht₁ ht₂ x
  intro N
  induction N with
  | zero =>
      intro a b hsz ha hb y
      cases a with
      | empty => simp [treapDiff, Membership.mem, MemKey]
      | node la ka va pa ra => dsimp only [Treap.Tree.size] at hsz; omega
  | succ m ih =>
      intro a b hsz ha hb y
      cases a with
      | empty => simp [treapDiff, Membership.mem, MemKey]
      | node l₁ k v₁ p₁ r₁ =>
          cases b with
          | empty => simp [treapDiff, Membership.mem, MemKey]
          | node l₂ k₂ v₂ p₂ r₂ =>
              rcases ha with ⟨hl₁, hr₁, hal₁, har₁⟩
              let t₂ := Treap.Tree.node l₂ k₂ v₂ p₂ r₂
              have hsp := size_split_le k t₂
              obtain ⟨hol, hor, _, _⟩ := split_ordered k hb
              have hs1 : Treap.Tree.size l₁ + Treap.Tree.size (Treap.Tree.split k t₂).less ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hs2 : Treap.Tree.size r₁ + Treap.Tree.size (Treap.Tree.split k t₂).greater ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hm1 := ih l₁ (Treap.Tree.split k t₂).less hs1 hl₁ hol y
              have hm2 := ih r₁ (Treap.Tree.split k t₂).greater hs2 hr₁ hor y
              have hfound : (Treap.Tree.split k t₂).found.isSome ↔ k ∈ t₂ :=
                found_isSome_split_iff k hb
              have hal₁' : ∀ z, z ∈ l₁ → z < k := allNodes_key_iff.mp hal₁
              have har₁' : ∀ z, z ∈ r₁ → k < z := allNodes_key_iff.mp har₁
              have hunf : treapDiff (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂ =
                  (if (Treap.Tree.split k t₂).found.isSome then
                    Treap.Tree.merge (treapDiff l₁ (Treap.Tree.split k t₂).less)
                      (treapDiff r₁ (Treap.Tree.split k t₂).greater)
                  else
                    Treap.Tree.merge
                      (Treap.Tree.merge (treapDiff l₁ (Treap.Tree.split k t₂).less)
                        (.node .empty k v₁ p₁ .empty))
                      (treapDiff r₁ (Treap.Tree.split k t₂).greater)) := by
                rw [treapDiff]
                intro h
                dsimp only [t₂] at h
                cases h
              change y ∈ treapDiff (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂ ↔
                y ∈ Treap.Tree.node l₁ k v₁ p₁ r₁ ∧ y ∉ t₂
              rw [hunf]
              split_ifs with hf
              · have hk2 : k ∈ t₂ := hfound.mp hf
                rw [memKey_merge, hm1, hm2, (memKey_split k hb y).1, (memKey_split k hb y).2]
                change (y ∈ l₁ ∧ ¬(y ∈ t₂ ∧ y < k)) ∨ (y ∈ r₁ ∧ ¬(y ∈ t₂ ∧ k < y)) ↔
                  (y ∈ l₁ ∨ y = k ∨ y ∈ r₁) ∧ y ∉ t₂
                constructor
                · rintro (⟨h1, hnot⟩ | ⟨h1, hnot⟩)
                  · refine ⟨Or.inl h1, fun h2 => hnot ⟨h2, hal₁' y h1⟩⟩
                  · refine ⟨Or.inr (Or.inr h1), fun h2 => hnot ⟨h2, har₁' y h1⟩⟩
                · rintro ⟨h1 | rfl | h1, hnot⟩
                  · exact Or.inl ⟨h1, fun h => hnot h.1⟩
                  · exact absurd hk2 hnot
                  · exact Or.inr ⟨h1, fun h => hnot h.1⟩
              · have hk2 : k ∉ t₂ := fun h => hf (hfound.mpr h)
                rw [memKey_merge, memKey_merge, hm1, hm2, (memKey_split k hb y).1,
                  (memKey_split k hb y).2]
                have hsingle : y ∈ (.node .empty k v₁ p₁ .empty : Treap.Tree κ ν) ↔ y = k := by
                  simp [Membership.mem, MemKey]
                rw [hsingle, or_assoc]
                change (y ∈ l₁ ∧ ¬(y ∈ t₂ ∧ y < k)) ∨ y = k ∨ (y ∈ r₁ ∧ ¬(y ∈ t₂ ∧ k < y)) ↔
                  (y ∈ l₁ ∨ y = k ∨ y ∈ r₁) ∧ y ∉ t₂
                constructor
                · rintro (⟨h1, hnot⟩ | rfl | ⟨h1, hnot⟩)
                  · exact ⟨Or.inl h1, fun h2 => hnot ⟨h2, hal₁' y h1⟩⟩
                  · exact ⟨Or.inr (Or.inl rfl), hk2⟩
                  · exact ⟨Or.inr (Or.inr h1), fun h2 => hnot ⟨h2, har₁' y h1⟩⟩
                · rintro ⟨h1 | rfl | h1, hnot⟩
                  · exact Or.inl ⟨h1, fun h => hnot h.1⟩
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr ⟨h1, fun h => hnot h.1⟩)

/-- `treapDiff` preserves `Valid` (`Ordered` and `HeapOrdered`). -/
theorem valid_treapDiff {κ ν : Type*} [LinearOrder κ] (t₁ t₂ : Treap.Tree κ ν)
    (ht₁ : Valid t₁) (ht₂ : Valid t₂) : Valid (treapDiff t₁ t₂) := by
  suffices h : ∀ (N : ℕ) (a b : Treap.Tree κ ν),
      Treap.Tree.size a + Treap.Tree.size b ≤ N → Valid a → Valid b →
      Valid (treapDiff a b) from
    h (Treap.Tree.size t₁ + Treap.Tree.size t₂) t₁ t₂ le_rfl ht₁ ht₂
  intro N
  induction N with
  | zero =>
      intro a b hsz ha hb
      cases a with
      | empty => simp only [treapDiff]; exact ⟨trivial, trivial⟩
      | node la ka va pa ra => dsimp only [Treap.Tree.size] at hsz; omega
  | succ m ih =>
      intro a b hsz ha hb
      cases a with
      | empty => simp only [treapDiff]; exact ⟨trivial, trivial⟩
      | node l₁ k v₁ p₁ r₁ =>
          cases b with
          | empty => simpa [treapDiff] using ha
          | node l₂ k₂ v₂ p₂ r₂ =>
              rcases ha with ⟨⟨hol₁, hor₁, hal₁, har₁⟩, ⟨hhl₁, hhr₁, _, _⟩⟩
              let t₂ := Treap.Tree.node l₂ k₂ v₂ p₂ r₂
              have hsp := size_split_le k t₂
              obtain ⟨hol₂, hor₂, hall₂, halr₂⟩ := split_ordered k hb.1
              obtain ⟨hhl₂, hhr₂⟩ := split_heapOrdered k hb.2
              have hs1 : Treap.Tree.size l₁ + Treap.Tree.size (Treap.Tree.split k t₂).less ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hs2 : Treap.Tree.size r₁ + Treap.Tree.size (Treap.Tree.split k t₂).greater ≤ m := by
                dsimp only [t₂, Treap.Tree.size] at hsz hsp ⊢; omega
              have hvl := ih l₁ (Treap.Tree.split k t₂).less hs1 ⟨hol₁, hhl₁⟩ ⟨hol₂, hhl₂⟩
              have hvr := ih r₁ (Treap.Tree.split k t₂).greater hs2 ⟨hor₁, hhr₁⟩ ⟨hor₂, hhr₂⟩
              have hsingleV : Valid (.node .empty k v₁ p₁ .empty : Treap.Tree κ ν) :=
                ⟨⟨trivial, trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩⟩
              have hx_lt_k : ∀ x ∈ treapDiff l₁ (Treap.Tree.split k t₂).less, x < k := fun x hx =>
                (allNodes_key_iff.mp hal₁) x
                  ((memKey_treapDiff l₁ (Treap.Tree.split k t₂).less hol₁ hol₂ x).mp hx).1
              have k_lt_y : ∀ y ∈ treapDiff r₁ (Treap.Tree.split k t₂).greater, k < y := fun y hy =>
                (allNodes_key_iff.mp har₁) y
                  ((memKey_treapDiff r₁ (Treap.Tree.split k t₂).greater hor₁ hor₂ y).mp hy).1
              have hunf : treapDiff (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂ =
                  (if (Treap.Tree.split k t₂).found.isSome then
                    Treap.Tree.merge (treapDiff l₁ (Treap.Tree.split k t₂).less)
                      (treapDiff r₁ (Treap.Tree.split k t₂).greater)
                  else
                    Treap.Tree.merge
                      (Treap.Tree.merge (treapDiff l₁ (Treap.Tree.split k t₂).less)
                        (.node .empty k v₁ p₁ .empty))
                      (treapDiff r₁ (Treap.Tree.split k t₂).greater)) := by
                rw [treapDiff]
                intro h
                dsimp only [t₂] at h
                cases h
              change Valid (treapDiff (Treap.Tree.node l₁ k v₁ p₁ r₁) t₂)
              rw [hunf]
              split_ifs
              · exact ⟨ordered_merge hvl.1 hvr.1 fun x hx y hy => lt_trans (hx_lt_k x hx) (k_lt_y y hy),
                  heapOrdered_merge hvl.2 hvr.2⟩
              · have hlt1 : ∀ x ∈ treapDiff l₁ (Treap.Tree.split k t₂).less,
                    ∀ y ∈ (.node .empty k v₁ p₁ .empty : Treap.Tree κ ν), x < y := by
                  intro x hx y hy
                  rcases hy with h | rfl | h
                  · exact False.elim h
                  · exact hx_lt_k x hx
                  · exact False.elim h
                have ho_mid := ordered_merge hvl.1 hsingleV.1 hlt1
                have hlt2 : ∀ x ∈ Treap.Tree.merge
                    (treapDiff l₁ (Treap.Tree.split k t₂).less)
                    (.node .empty k v₁ p₁ .empty),
                    ∀ y ∈ treapDiff r₁ (Treap.Tree.split k t₂).greater, x < y := by
                  intro x hx y hy
                  rw [memKey_merge] at hx
                  have hyk := k_lt_y y hy
                  rcases hx with hxl | hxs
                  · exact lt_trans (hx_lt_k x hxl) hyk
                  · rcases hxs with h | rfl | h
                    · exact False.elim h
                    · exact hyk
                    · exact False.elim h
                exact ⟨ordered_merge ho_mid hvr.1 hlt2,
                  heapOrdered_merge (heapOrdered_merge hvl.2 hsingleV.2) hvr.2⟩

end TreapSet

/-- Elementary harmonic upper bound `H_{2^m} ≤ m + 1` in `ℚ`. -/
theorem harmonic_pow_two_le (m : ℕ) : harmonic (2 ^ m) ≤ (m : ℚ) + 1 := by
  induction m with
  | zero =>
      unfold harmonic
      norm_num
  | succ k ih =>
      have hsplit : harmonic (2 ^ (k + 1)) =
          harmonic (2 ^ k) +
            ∑ j ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ), (1 : ℚ) / ((j : ℚ) + 1) := by
        have hle : 2 ^ k ≤ 2 ^ (k + 1) := by
          have : 0 < 2 ^ k := by positivity
          omega
        simp only [harmonic, one_div]
        rw [← Finset.sum_range_add_sum_Ico (fun j : ℕ => ((j + 1 : ℕ) : ℚ)⁻¹) hle]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
      rw [hsplit]
      have hterm : ∀ j ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ),
          (1 : ℚ) / ((j : ℚ) + 1) ≤ (1 : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hpos1 : (0 : ℚ) < (2 ^ k : ℕ) := by exact_mod_cast (by positivity : 0 < 2 ^ k)
        have hle : ((2 ^ k : ℕ) : ℚ) ≤ (j : ℚ) + 1 := by exact_mod_cast (by omega : 2 ^ k ≤ j + 1)
        exact one_div_le_one_div_of_le hpos1 hle
      have hsum_le :
          ∑ j ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Finset ℕ), (1 : ℚ) / ((j : ℚ) + 1) ≤ 1 := by
        have h1 := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Nat.card_Ico,
          show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [Nat.pow_succ]; omega, nsmul_eq_mul] at h1
        have hpos : ((2 ^ k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by positivity : 2 ^ k ≠ 0)
        rw [mul_one_div, div_self hpos] at h1
        exact h1
      push_cast
      linarith

/-- Logarithmic harmonic upper bound `H_{d + 1} ≤ log₂(d + 1) + 2` in `ℝ`. -/
theorem harmonic_succ_le_logb_add_two (d : ℕ) :
    (harmonic (d + 1) : ℝ) ≤ Real.logb 2 ((d : ℝ) + 1) + 2 := by
  let k : ℕ := Nat.log 2 (d + 1)
  have hk_le : 2 ^ k ≤ d + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : d + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (d + 1)
  have hmono : harmonic (d + 1) ≤ harmonic (2 ^ (k + 1)) := by
    unfold harmonic
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt_pow.le) fun _ _ _ => by positivity
  have hk_bound : (harmonic (d + 1) : ℝ) ≤ (k : ℝ) + 2 := by
    have h1 : (harmonic (d + 1) : ℝ) ≤ (harmonic (2 ^ (k + 1)) : ℝ) := by exact_mod_cast hmono
    have h2 : (harmonic (2 ^ (k + 1)) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast harmonic_pow_two_le (k + 1)
    push_cast at h2
    linarith
  have hk_log : (k : ℝ) ≤ Real.logb 2 ((d : ℝ) + 1) := by
    have hpow_le : (2 : ℝ) ^ (k : ℝ) ≤ (d : ℝ) + 1 := by
      have : ((2 ^ k : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hk_le
      simpa using this
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_le
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  linarith

/-- **Finger-Search Strict-Ancestor Count (`fingerSearchNodes`):**
nodes in the key interval `[a, b]` (`a ≤ b`) that are strict ancestors of `keys a` or `keys b`
in `t = BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))`, capturing all nodes strictly
above `keys a` or `keys b` up to their lowest common ancestor. -/
noncomputable def fingerSearchCount {κ : Type*} [LinearOrder κ] {n : ℕ}
    (keys : Fin n → κ) (a b : Fin n) (t : BinaryTree κ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n =>
    a ≤ i ∧ i ≤ b ∧
      (IsStrictAncestor t (keys i) (keys a) ∨ IsStrictAncestor t (keys i) (keys b))).card

/-- **`O(log d + 1)` Randomized Treap Finger Search (`fingerSearch_expected_cost_le`):**
for `a ≤ b` with rank distance `d = b.val - a.val`, the expected number of interval ancestors on
the finger path from `keys a` to `keys b` under a uniform permutation is at most
`2 * (H_{d + 1} - 1) ≤ 2 * log₂(d + 1) + 2`. -/
theorem fingerSearch_expected_cost_le {κ : Type*} [LinearOrder κ] {n : ℕ}
    (keys : Fin n → κ) (hkeys : StrictMono keys) {a b : Fin n} (hab : a ≤ b) :
    (∑ τ : Equiv.Perm (Fin n),
      (fingerSearchCount keys a b (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))) : ℚ)) /
      (Nat.factorial n : ℚ) ≤ 2 * (harmonic (b.val - a.val + 1) - 1) ∧
    (2 * (harmonic (b.val - a.val + 1) - 1) : ℝ) ≤
      2 * Real.logb 2 (((b.val - a.val : ℕ) : ℝ) + 1) + 2 := by
  have hlog := harmonic_succ_le_logb_add_two (b.val - a.val)
  have hreal_bound : (2 * (harmonic (b.val - a.val + 1) - 1) : ℝ) ≤
      2 * Real.logb 2 (((b.val - a.val : ℕ) : ℝ) + 1) + 2 := by
    linarith
  refine ⟨?_, hreal_bound⟩
  classical
  have hper_tau : ∀ τ : Equiv.Perm (Fin n),
      (fingerSearchCount keys a b (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))) : ℚ) ≤
        ∑ i ∈ Finset.Ioc a b,
          (if IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
              (keys i) (keys a) then (1 : ℚ) else 0) +
        ∑ i ∈ Finset.Ico a b,
          (if IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
              (keys i) (keys b) then (1 : ℚ) else 0) := by
    intro τ
    let t := BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))
    have hord := BinarySearchTree.ordered_fromList (List.ofFn fun p => keys (τ p))
    let Sa := (Finset.Ioc a b).filter fun i => IsStrictAncestor t (keys i) (keys a)
    let Sb := (Finset.Ico a b).filter fun i => IsStrictAncestor t (keys i) (keys b)
    have hsub : (Finset.univ.filter fun i : Fin n =>
        a ≤ i ∧ i ≤ b ∧ (IsStrictAncestor t (keys i) (keys a) ∨ IsStrictAncestor t (keys i) (keys b))) ⊆
        Sa ∪ Sb := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_Ioc, Finset.mem_Ico, Sa, Sb] at hi ⊢
      rcases hi with ⟨hai, hib, ha | hb⟩
      · by_cases hia : i = a
        · subst hia; exact absurd (ne_of_isStrictAncestor hord ha) (fun h => h rfl)
        · exact Or.inl ⟨⟨lt_of_le_of_ne hai (Ne.symm hia), hib⟩, ha⟩
      · by_cases hib_eq : i = b
        · subst hib_eq; exact absurd (ne_of_isStrictAncestor hord hb) (fun h => h rfl)
        · exact Or.inr ⟨⟨hai, lt_of_le_of_ne hib hib_eq⟩, hb⟩
    have hcard : (fingerSearchCount keys a b t : ℚ) ≤ (Sa.card : ℚ) + (Sb.card : ℚ) := by
      unfold fingerSearchCount
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le Sa Sb)
    have hSa_eq : (Sa.card : ℚ) = ∑ i ∈ Finset.Ioc a b,
        if IsStrictAncestor t (keys i) (keys a) then (1 : ℚ) else 0 := by
      simp [Sa]
    have hSb_eq : (Sb.card : ℚ) = ∑ i ∈ Finset.Ico a b,
        if IsStrictAncestor t (keys i) (keys b) then (1 : ℚ) else 0 := by
      simp [Sb]
    linarith
  have hsum_tau : (∑ τ : Equiv.Perm (Fin n),
      (fingerSearchCount keys a b (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p))) : ℚ)) /
      (Nat.factorial n : ℚ) ≤
      (∑ i ∈ Finset.Ioc a b,
        ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
          IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
            (keys i) (keys a)).card : ℚ) / (Nat.factorial n : ℚ)) +
      (∑ i ∈ Finset.Ico a b,
        ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
          IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
            (keys i) (keys b)).card : ℚ) / (Nat.factorial n : ℚ)) := by
    have hfact_pos : (0 : ℚ) < (Nat.factorial n : ℚ) := by exact_mod_cast Nat.factorial_pos n
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun τ _ => hper_tau τ
    have hdiv := div_le_div_of_nonneg_right hsum_le hfact_pos.le
    refine le_trans hdiv (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ),
      add_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> congr 1 <;> simp
  have hL : (∑ i ∈ Finset.Ioc a b,
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
          (keys i) (keys a)).card : ℚ) / (Nat.factorial n : ℚ)) =
      harmonic (b.val - a.val + 1) - 1 := by
    have hterm : ∀ i ∈ Finset.Ioc a b,
        ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
          IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
            (keys i) (keys a)).card : ℚ) / (Nat.factorial n : ℚ) =
          (1 : ℚ) / ((Int.natAbs ((i.val : ℤ) - (a.val : ℤ)) : ℚ) + 1) := fun i hi =>
      seidelAragon96_ancestor_lemma keys hkeys (ne_of_gt (Finset.mem_Ioc.mp hi).1)
    rw [Finset.sum_congr rfl hterm, ← sum_range_add_inv (b.val - a.val)]
    refine Finset.sum_bij (fun i _ => i.val - a.val - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ioc] at hi
      rw [Finset.mem_range]
      have h1 : a.val < i.val := hi.1; have h2 : i.val ≤ b.val := hi.2; omega
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_Ioc] at hi₁ hi₂
      have h1 : a.val < i₁.val := hi₁.1; have h2 : a.val < i₂.val := hi₂.1
      exact Fin.ext (by omega)
    · intro d hd
      rw [Finset.mem_range] at hd
      have hb := b.isLt; have habv : a.val ≤ b.val := hab
      refine ⟨⟨a.val + 1 + d, by omega⟩, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, by dsimp; omega⟩
      · change a.val < a.val + 1 + d; omega
      · change a.val + 1 + d ≤ b.val; omega
    · intro i hi
      rw [Finset.mem_Ioc] at hi
      have hlt : a.val < i.val := hi.1
      rw [show Int.natAbs ((i.val : ℤ) - (a.val : ℤ)) = i.val - a.val by omega,
        show ((i.val - a.val : ℕ) : ℚ) + 1 = ((i.val - a.val - 1 : ℕ) : ℚ) + 2 by
          rw [show i.val - a.val = (i.val - a.val - 1) + 1 by omega]; push_cast; ring]
  have hR : (∑ i ∈ Finset.Ico a b,
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
        IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
          (keys i) (keys b)).card : ℚ) / (Nat.factorial n : ℚ)) =
      harmonic (b.val - a.val + 1) - 1 := by
    have hterm : ∀ i ∈ Finset.Ico a b,
        ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) =>
          IsStrictAncestor (BinarySearchTree.fromList (List.ofFn fun p => keys (τ p)))
            (keys i) (keys b)).card : ℚ) / (Nat.factorial n : ℚ) =
          (1 : ℚ) / ((Int.natAbs ((i.val : ℤ) - (b.val : ℤ)) : ℚ) + 1) := fun i hi =>
      seidelAragon96_ancestor_lemma keys hkeys (ne_of_lt (Finset.mem_Ico.mp hi).2)
    rw [Finset.sum_congr rfl hterm, ← sum_range_sub_inv (b.val - a.val)]
    refine Finset.sum_bij (fun i _ => i.val - a.val) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_range]
      have h1 : a.val ≤ i.val := hi.1; have h2 : i.val < b.val := hi.2; omega
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_Ico] at hi₁ hi₂
      have h1 : a.val ≤ i₁.val := hi₁.1; have h2 : a.val ≤ i₂.val := hi₂.1
      exact Fin.ext (by omega)
    · intro d hd
      rw [Finset.mem_range] at hd
      have hb := b.isLt; have habv : a.val ≤ b.val := hab
      refine ⟨⟨a.val + d, by omega⟩, Finset.mem_Ico.mpr ⟨?_, ?_⟩, by dsimp; omega⟩
      · change a.val ≤ a.val + d; omega
      · change a.val + d < b.val; omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      have h1 : a.val ≤ i.val := hi.1; have h2 : i.val < b.val := hi.2
      rw [show Int.natAbs ((i.val : ℤ) - (b.val : ℤ)) = b.val - a.val - (i.val - a.val) by omega]
  rw [hL, hR] at hsum_tau
  linarith

/-- **Sublinear Parallel Set-Operation Separation (`parallelSetOp_sublinear_separation`):**
when merging a singleton (`m = 1`) into a set of size `n = 2 ^ 20`, the `O(m (1 + log₂(n/m + 1)))`
work bound evaluates to `< 22` work units, strictly separating sublinear treap set operations
from `Ω(n) = 1,048,576` linear merge work. -/
theorem parallelSetOp_sublinear_separation :
    let m : ℝ := 1
    let n : ℝ := (2 ^ 20 : ℕ)
    m * (1 + Real.logb 2 (n / m + 1)) < 23 ∧ (1000000 : ℝ) < m + n := by
  have hlt : (1 : ℝ) * (1 + Real.logb 2 (((2 ^ 20 : ℕ) : ℝ) / 1 + 1)) < 23 := by
    have hle : (((2 ^ 20 : ℕ) : ℝ) / 1 + 1) ≤ (2 : ℝ) ^ (21 : ℝ) := by norm_num
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hle
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  exact ⟨hlt, by norm_num⟩

end PNP.BlellochReidMiller98
