/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raskin17BitprobeIncrementTheorem
import PNP.BMRS02BitprobeMembershipCore

/-!
# Atlas: Bit-Probe Lower Bound for Space-Optimal Integer Increment (`Raskin17`)

Zero-direct-`Mathlib` synthesis atlas integrating Mikhail Raskin, *"A Linear Lower Bound for
Incrementing a Space-Optimal Integer Representation in the Bit-Probe Model"*, *ICALP 2017*,
LIPIcs Vol. 80, pp. 88:1-88:12 (`https://doi.org/10.4230/LIPIcs.ICALP.2017.88`;
`https://arxiv.org/abs/1607.00242`), and bridging `DAT` directly to
`PNP.BMRS02BitprobeMembershipCore.BitprobeTree`:

1. **`BMRS02BitprobeMembershipCore` Bridge (`Section 1`):**
   - `bmrs02_dat_skeleton_bridge`: `DAT.toSkeleton` preserves `depth` and `support`, inheriting
     `BitprobeTree.card_support_le_pow_depth` (`T.support.card <= 2 ^ T.depth - 1`).
   - `bmrs02_bitprobe_embedding_and_projection`: embeds `BitprobeTree n` into `DAT n`
     (`DAT.ofBitprobeTree`) and projects any coordinate of `DAT n` into `BitprobeTree n`
     (`DAT.toBitprobeTree`), inheriting `BitprobeTree.eval_eq_of_agree_on_support`.
   - `bmrs02_incrementer_support_lower_bound`: pairs Raskin `Theorem 23` with the `BitprobeTree`
     skeleton bound (`(n + 1) / 2 <= T.toSkeleton.depth`).
2. **Full `0`-BB Scope Record (`Section 2`):**
   - `Raskin17ScopeRecord` recording `Obs 11`, `Lemmas 12-15`, `Defs 16-17`, `Lemmas 18-20`,
     `Note 21`, `Lemma 22`, `Theorem 23`, and `Theorem 24`.
3. **Constructive `n = 4, L = 3` Brodal Witness & Boundary Counterexamples (`Section 3`):**
   - Bundles `brodal_n4_L3_witness`, `lemma12_n0_even_counterexample`,
     `lemma20_tight_2L_ge_n_counterexample`, and `thm24_n1_L0_counterexample` in
     `raskin17_bitprobe_increment_atlas`.
-/

set_option autoImplicit false

namespace PNP.Raskin17BitprobeIncrementAtlas

open PNP.BMRS02BitprobeMembershipCore (BitprobeTree)
open PNP.Raskin17BitprobeIncrementTheorem

/-! ## Section 1: Bridge to `PNP.BMRS02BitprobeMembershipCore.BitprobeTree` -/

/-- Skeleton projection bridge: `T.toSkeleton : BitprobeTree n` preserves depth and support and
inherits `BitprobeTree.card_support_le_pow_depth`. -/
theorem bmrs02_dat_skeleton_bridge {n : Nat} (T : DAT n) :
    T.toSkeleton.depth = T.depth ∧
    T.toSkeleton.support = T.support ∧
    T.support.card ≤ 2 ^ T.toSkeleton.depth - 1 :=
  ⟨T.toSkeleton_depth, T.toSkeleton_support,
    by rw [T.toSkeleton_depth]; exact T.card_support_le_pow_depth⟩

/-- Embedding and coordinate-projection bridge between `BitprobeTree n` and `DAT n`. -/
theorem bmrs02_bitprobe_embedding_and_projection {n : Nat} (j : Fin n)
    (tr : BitprobeTree n) (T : DAT n) (x : Fin n -> Bool) :
    ((DAT.ofBitprobeTree j tr).depth = tr.depth ∧
     (DAT.ofBitprobeTree j tr).support = tr.support ∧
     ((DAT.ofBitprobeTree j tr).eval x) j = tr.eval x ∧
     ∀ k, k ≠ j -> ((DAT.ofBitprobeTree j tr).eval x) k = x k) ∧
    ((T.toBitprobeTree j).eval x = (T.eval x) j ∧
     (T.toBitprobeTree j).depth ≤ T.depth + 1) :=
  ⟨⟨DAT.ofBitprobeTree_depth j tr, DAT.ofBitprobeTree_support j tr,
    DAT.ofBitprobeTree_eval_eq j tr x, fun _ hk => DAT.ofBitprobeTree_eval_ne j tr x hk⟩,
   ⟨DAT.toBitprobeTree_eval T j x, DAT.toBitprobeTree_depth_le T j⟩⟩

/-- Support-agreement bridge via `BMRS02BitprobeMembershipCore.BitprobeTree.eval_eq_of_agree_on_support`:
if two inputs agree on `(T.toBitprobeTree j).support`, `T` produces the same `j`-th output bit. -/
theorem bmrs02_support_eval_invariance {n : Nat} (T : DAT n) (j : Fin n)
    {x₁ x₂ : Fin n -> Bool}
    (hagree : ∀ i ∈ (T.toBitprobeTree j).support, x₁ i = x₂ i) :
    (T.eval x₁) j = (T.eval x₂) j := by
  rw [← T.toBitprobeTree_eval j x₁, ← T.toBitprobeTree_eval j x₂]
  exact BitprobeTree.eval_eq_of_agree_on_support (T.toBitprobeTree j) hagree

/-- Incrementer `BitprobeTree`-skeleton lower bound: any `DAT n` incrementing a `2^n`-state
space-optimal counter (`1 <= n`) has `BitprobeTree` skeleton depth at least `(n + 1) / 2` and
support bounded by `2 ^ T.depth - 1`. -/
theorem bmrs02_incrementer_support_lower_bound {n : Nat} (hn : 1 ≤ n)
    (C : SpaceOptimalCounter n) (T : DAT n) (hinc : IsIncrementer C.enc T.eval) :
    (n + 1) / 2 ≤ T.toSkeleton.depth ∧
    n ≤ 2 * T.toSkeleton.depth ∧
    T.toSkeleton.support.card ≤ 2 ^ T.toSkeleton.depth - 1 := by
  obtain ⟨h1, h2⟩ := theorem23_space_optimal_increment_lb hn C T hinc
  rw [← T.toSkeleton_depth] at h1 h2
  exact ⟨h1, h2, T.toSkeleton.card_support_le_pow_depth⟩

/-! ## Section 2: Full `0`-BB Scope Record (`Obs 11` through `Theorem 24`) -/

/-- Complete scope record for Raskin (2017) `ICALP17-88` (`Obs 11`, `Lemmas 12-15`,
`Defs 16-17`, `Lemmas 18-20`, `Note 21`, `Lemma 22`, `Theorem 23`, and `Theorem 24`). -/
structure Raskin17ScopeRecord : Prop where
  -- Observation 11: redundant-read collapse and uniform-depth padding.
  obs11_collapse : type_of% @obs11_collapse_redundant
  obs11_uniform : type_of% @obs11_uniform_depth
  -- Lemma 12 (`n >= 1` guard): increment permutation is odd (`sign = -1`).
  lemma12_odd_cycle : type_of% @lemma12_incPerm_sign_odd
  -- Lemmas 13-15: face dimension, write-only-fixed, and parallel-translated image.
  lemma13_face_dim : type_of% @lemma13_leafList_fixed_card
  lemma14_write_fixed : type_of% @lemma14_write_only_fixed
  lemma15_translate : type_of% @lemma15_translate_face
  -- Defs 16-17 and Lemma 18: `Before` and `After` factorization `Inc = After * Before^-1`.
  lemma18_factorization : type_of% @lemma18_inc_eq_after_mul_before_inv
  -- Lemmas 19-20, Note 21, and Lemma 22: evenness of `facePartitionPerm` for `2 * L < n`.
  lemma19_same_face : type_of% @lemma19_no_same_face_inversions
  lemma20_disjoint_coords : type_of% @disjoint_faces_common_free
  lemma20_cross_even : type_of% @lemma20_even_cross_inversions
  note21_decreasing_block : type_of% @note21_no_decreasing_block_inversions
  lemma22_even_perm : type_of% @lemma22_facePartition_even
  -- Theorem 23: `ceil(n / 2)` worst-case bit-probe lower bound (`n >= 1`).
  theorem23_main_lb : type_of% @theorem23_space_optimal_increment_lb
  -- Theorem 24: parity impossibility forcing `Inc(Enc(2^n - 1)) = Enc(0)` (`n >= 2`, `L + 2 <= n`).
  theorem24_weak_wrap : type_of% @theorem24_weak_increment_wraps_to_zero

/-- Verified witness of `Raskin17ScopeRecord`. -/
theorem raskin17_scope_record : Raskin17ScopeRecord where
  obs11_collapse := @obs11_collapse_redundant
  obs11_uniform := @obs11_uniform_depth
  lemma12_odd_cycle := @lemma12_incPerm_sign_odd
  lemma13_face_dim := @lemma13_leafList_fixed_card
  lemma14_write_fixed := @lemma14_write_only_fixed
  lemma15_translate := @lemma15_translate_face
  lemma18_factorization := @lemma18_inc_eq_after_mul_before_inv
  lemma19_same_face := @lemma19_no_same_face_inversions
  lemma20_disjoint_coords := @disjoint_faces_common_free
  lemma20_cross_even := @lemma20_even_cross_inversions
  note21_decreasing_block := @note21_no_decreasing_block_inversions
  lemma22_even_perm := @lemma22_facePartition_even
  theorem23_main_lb := @theorem23_space_optimal_increment_lb
  theorem24_weak_wrap := @theorem24_weak_increment_wraps_to_zero

/-! ## Section 3: Witness Controls & Master Atlas Synthesis -/

/-- Bundled Brodal `n = 4, L = 3` witness and sharp boundary counterexamples for `Lemma 12`
(`n = 0`), `Lemma 20` (`n = 3, L = 2`), and `Theorem 24` (`n = 1, L = 0`). -/
theorem raskin17_witness_and_boundary_controls :
    (type_of% @brodal_n4_L3_witness) ∧
    (type_of% @lemma12_n0_even_counterexample) ∧
    (type_of% @lemma20_tight_2L_ge_n_counterexample) ∧
    (type_of% @thm24_n1_L0_counterexample) :=
  ⟨brodal_n4_L3_witness,
   lemma12_n0_even_counterexample,
   lemma20_tight_2L_ge_n_counterexample,
   thm24_n1_L0_counterexample⟩

/-- **Master Raskin '17 Atlas Theorem (`raskin17_bitprobe_increment_atlas`):**
unites the complete `0`-BB formalization (`Raskin17ScopeRecord`), the `BitprobeTree` bridge
to `PNP.BMRS02BitprobeMembershipCore`, and all concrete Brodal and boundary witnesses. -/
theorem raskin17_bitprobe_increment_atlas :
    Raskin17ScopeRecord ∧
    (type_of% @bmrs02_dat_skeleton_bridge) ∧
    (type_of% @bmrs02_bitprobe_embedding_and_projection) ∧
    (type_of% @bmrs02_support_eval_invariance) ∧
    (type_of% @bmrs02_incrementer_support_lower_bound) ∧
    (type_of% @raskin17_witness_and_boundary_controls) :=
  ⟨raskin17_scope_record,
   @bmrs02_dat_skeleton_bridge,
   @bmrs02_bitprobe_embedding_and_projection,
   @bmrs02_support_eval_invariance,
   @bmrs02_incrementer_support_lower_bound,
   raskin17_witness_and_boundary_controls⟩

end PNP.Raskin17BitprobeIncrementAtlas
