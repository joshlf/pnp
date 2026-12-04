/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KUW88DeterministicAndRandLBCore
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# KUW88 Parallel Search Upper Bound (`O(√n)`), Matroid Rank Collapse, & Separation Theorems

This module completes the formalization of Karp, Upfal, and Wigderson (*The complexity of
parallel search*, *J. Comput. System Sci.* 36(2):225-253, 1988,
`doi:10.1016/0022-0000(88)90027-x`; preliminary version FOCS '85, pp. 541-550,
`doi:10.1109/sfcs.1985.57`):

1. **`O(√n)` Randomized Parallel Search Algorithm (`kuwRandSearch`, `Section 1`):**
   - `permOrderList` extracts the relative ordering of a candidate subset `U` induced by a
     uniform permutation `π : Equiv.Perm (Fin n)`.
   - Each 2-round phase adds the longest independent prefix `permPrefixFinset π U k*` to `I`
     in round 1 (`≤ n` queries) and filters out all newly dependent candidates in round 2
     (`n` queries).
   - Via `Equiv.swap x x' * π` invariance, Cauchy-Schwarz (`sum_sq_le_card_mul_sum_sq`), and a
     pure-`ℚ` harmonic-square-root potential `kuwPotential m = ∑ j < m, 1 / max 1 (Nat.sqrt (j + 1))`,
     we prove `kuw_round_expected_progress` (`≥ max 1 (Nat.sqrt m / 2)`) and
     `kuwRandSearch_rounds_bound` (`kuwRandSearch n` runs in `2 * (18 * Nat.sqrt n + 1)` rounds
     with `n` queries per round and succeeds with exact `ℚ` probability `≥ 2 / 3` on EVERY
     independence system `sys : IndepSys n`).
2. **One-Round Matroid Rank-Oracle Algorithm (`kuw88_matroid_rank_one_round`, `Section 2`):**
   - Formalizes a canonical 1-round `n`-query rank-oracle solver (`MatroidRankAlg n`) wrapping
     `matroidPrefixBasis` from `KUW88IndependenceOracleCore`, contrasting directly against the
     `Ω((n / log(2 p n))^{1/3})` independence-oracle lower bound (`kuw88_rand_partition_matroid_lower_bound`).
3. **Full KUW88 Separation Package & Small Verified Witnesses (`Section 3`):**
   - `kuw88_parallel_search_separation` packages the deterministic `Ω(n / log(2p))` LFMIS
     lower bound, the randomized & deterministic `Ω((n / log(2 p n))^{1/3})` partition-matroid
     independence-oracle lower bounds, the `O(√n)` randomized basis-search upper bound, the
     1-round matroid rank-oracle upper bound, and both concrete counterexamples (`blindThresholdAlg`
     and `pairDistinguishAlg`).
   - Concrete `n = 4` and `n = 6` kernel-verified instances (`kuw88_small_witness_n4`,
     `kuw88_small_witness_n6`) checked purely by `decide` / equational proofs (zero `native_decide`).

Prior-art note: `cslib-frontier` contains separate matroid and matching query modules
(`Algorithms/Lean/Query/Matroid/IndepQuery.lean` and `Algorithms/Matching/MVV.lean`); all
results here target the `IndepSys` / `MatroidSys` / `ParQueryAlg` oracle hierarchy directly.
-/

namespace PNP.KUW88ParallelSearchTheorem

open PNP.NisanZuckermanExtractorCore
open PNP.KUW88IndependenceOracleCore
open PNP.KUW88DeterministicAndRandLBCore

/-! ## Section 1: `O(√n)` Randomized Parallel Search Algorithm (`kuwRandSearch`) -/

/-- Valid search invariant for `(I, U)` against `sys`: `I` is independent, `I` and `U` are
disjoint, and no element outside `I ∪ U` can be added independently to `I`. -/
def IsValidSearchState {n : ℕ} (sys : IndepSys n) (I U : Finset (Fin n)) : Prop :=
  sys.indep I = true ∧ Disjoint I U ∧ ∀ x : Fin n, x ∉ I → x ∉ U → sys.indep (insert x I) = false

/-- Initial state `(∅, Finset.univ)` is always a valid search state. -/
theorem isValidSearchState_init {n : ℕ} (sys : IndepSys n) :
    IsValidSearchState sys ∅ Finset.univ :=
  ⟨sys.empty_indep, Finset.disjoint_empty_left Finset.univ,
   fun x _ hxU => absurd (Finset.mem_univ x) hxU⟩

/-- Whenever a valid search state `(I, ∅)` has empty candidate pool, `I` is a basis of `sys`. -/
theorem IsValidSearchState.isBasis_of_empty {n : ℕ} {sys : IndepSys n} {I : Finset (Fin n)}
    (h : IsValidSearchState sys I ∅) : IsBasis sys I :=
  ⟨h.1, fun x hxI => h.2.2 x hxI (Finset.notMem_empty x)⟩

/-- Relative order of `U : Finset (Fin n)` induced by `π : Equiv.Perm (Fin n)`. -/
def permOrderList {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) : List (Fin n) :=
  ((List.finRange n).map π).filter (fun x => decide (x ∈ U))

/-- `permOrderList π U` has no duplicates. -/
theorem permOrderList_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    (permOrderList π U).Nodup := by
  unfold permOrderList
  exact ((List.nodup_finRange n).map π.injective).filter _

/-- Membership characterization for `permOrderList π U`. -/
@[simp] theorem mem_permOrderList {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    (x : Fin n) :
    x ∈ permOrderList π U ↔ x ∈ U := by
  unfold permOrderList
  simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨⟨π.symm x, by simp⟩, hx⟩⟩

/-- Length of `permOrderList π U` equals `U.card`. -/
@[simp] theorem permOrderList_length {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    (permOrderList π U).length = U.card := by
  have hto : (permOrderList π U).toFinset = U := by
    ext x
    simp
  rw [← List.toFinset_card_of_nodup (permOrderList_nodup π U), hto]

/-- Left-composing `π` with `Equiv.swap x x'` (`x, x' ∈ U`) maps `permOrderList π U` by
`Equiv.swap x x'` elementwise. -/
theorem permOrderList_swap_mul {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    {x x' : Fin n} (hx : x ∈ U) (hx' : x' ∈ U) :
    permOrderList (Equiv.swap x x' * π) U = (permOrderList π U).map (Equiv.swap x x') := by
  unfold permOrderList
  have hmap : (List.finRange n).map (Equiv.swap x x' * π) =
      ((List.finRange n).map π).map (Equiv.swap x x') := by
    rw [List.map_map]
    rfl
  rw [hmap, List.filter_map]
  congr 1
  refine List.filter_congr fun y _ => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, decide_eq_true_eq]
  by_cases hyx : y = x
  · subst hyx
    simp [Equiv.swap_apply_left, hx, hx']
  · by_cases hyx' : y = x'
    · subst hyx'
      simp [Equiv.swap_apply_right, hx, hx']
    · simp [Equiv.swap_apply_of_ne_of_ne hyx hyx']

/-- Prefix finset consisting of the first `k` elements of `permOrderList π U`. -/
def permPrefixFinset {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (k : ℕ) :
    Finset (Fin n) :=
  ((permOrderList π U).take k).toFinset

/-- Whenever `k ≤ U.card`, `(permPrefixFinset π U k).card = k`. -/
theorem permPrefixFinset_card {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    {k : ℕ} (hk : k ≤ U.card) :
    (permPrefixFinset π U k).card = k := by
  unfold permPrefixFinset
  have hnodup : ((permOrderList π U).take k).Nodup := (permOrderList_nodup π U).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take_of_le (by simpa using hk)]

/-- Every element of `permPrefixFinset π U k` lies in `U`. -/
theorem permPrefixFinset_subset {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n)) (k : ℕ) :
    permPrefixFinset π U k ⊆ U := by
  intro x hx
  unfold permPrefixFinset at hx
  rw [List.mem_toFinset] at hx
  exact (mem_permOrderList π U x).mp (List.mem_of_mem_take hx)

/-- Monotonicity of `permPrefixFinset π U` in prefix length `k`. -/
theorem permPrefixFinset_mono {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    permPrefixFinset π U j₁ ⊆ permPrefixFinset π U j₂ := by
  intro x hx
  unfold permPrefixFinset at hx ⊢
  rw [List.mem_toFinset] at hx ⊢
  exact (List.take_subset_take_left _ hj) hx

/-- At `k < U.card`, `permPrefixFinset π U (k + 1)` inserts `(permOrderList π U)[k]` into
`permPrefixFinset π U k`. -/
theorem permPrefixFinset_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    {k : ℕ} (hk : k < U.card) :
    let hlen : k < (permOrderList π U).length := by simpa using hk
    permPrefixFinset π U (k + 1) =
      insert ((permOrderList π U)[k]'hlen) (permPrefixFinset π U k) := by
  intro hlen
  unfold permPrefixFinset
  rw [List.take_add_one, List.getElem?_eq_getElem hlen]
  simp only [Option.toList_some]
  ext y
  rw [List.mem_toFinset, Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton]
  exact or_comm

/-- Element `(permOrderList π U)[k]` is not in `permPrefixFinset π U k`. -/
theorem getElem_notMem_permPrefixFinset {n : ℕ} (π : Equiv.Perm (Fin n)) (U : Finset (Fin n))
    {k : ℕ} (hk : k < U.card) :
    let hlen : k < (permOrderList π U).length := by simpa using hk
    ((permOrderList π U)[k]'hlen) ∉ permPrefixFinset π U k := by
  intro hlen hmem
  unfold permPrefixFinset at hmem
  rw [List.mem_toFinset] at hmem
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi_len, hi_eq⟩
  have hik : i < k := lt_of_lt_of_le hi_len (List.length_take_le _ _)
  have hi_eq' : (permOrderList π U)[i]'(lt_trans hik hlen) = (permOrderList π U)[k]'hlen := by
    simpa [List.getElem_take] using hi_eq
  have heq_idx := (List.Nodup.getElem_inj_iff (permOrderList_nodup π U)).mp hi_eq'
  omega

/-- Longest all-`true` prefix length among `{0, ..., len - 1}`. -/
def firstFalsePrefixLen : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b =>
      let prev := firstFalsePrefixLen k b
      if prev = k ∧ b k = true then k + 1 else prev

/-- `firstFalsePrefixLen len b ≤ len`. -/
theorem firstFalsePrefixLen_le (len : ℕ) (b : ℕ → Bool) :
    firstFalsePrefixLen len b ≤ len := by
  induction len with
  | zero => simp [firstFalsePrefixLen]
  | succ k ih =>
      simp only [firstFalsePrefixLen]
      split_ifs <;> omega

/-- Every index `< firstFalsePrefixLen len b` satisfies `b j = true`. -/
theorem firstFalsePrefixLen_true_lt (len : ℕ) (b : ℕ → Bool) {j : ℕ}
    (hj : j < firstFalsePrefixLen len b) : b j = true := by
  induction len with
  | zero => simp [firstFalsePrefixLen] at hj
  | succ k ih =>
      simp only [firstFalsePrefixLen] at hj
      split_ifs at hj with hcond
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact ih (hcond.1.symm ▸ hlt)
        · exact hcond.2
      · exact ih hj

/-- If `firstFalsePrefixLen len b < len` and `b` is antitone (`j₁ ≤ j₂ → b j₂ = true → b j₁ = true`),
then `b (firstFalsePrefixLen len b) = false`. -/
theorem firstFalsePrefixLen_false_at (len : ℕ) (b : ℕ → Bool)
    (_hanti : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → b j₂ = true → b j₁ = true)
    (hlt : firstFalsePrefixLen len b < len) :
    b (firstFalsePrefixLen len b) = false := by
  induction len with
  | zero => simp [firstFalsePrefixLen] at hlt
  | succ k ih =>
      simp only [firstFalsePrefixLen] at hlt ⊢
      by_cases hcond : firstFalsePrefixLen k b = k ∧ b k = true
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte] at hlt
        omega
      · simp only [hcond, ↓reduceIte] at hlt ⊢
        by_cases hp : firstFalsePrefixLen k b = k
        · rw [hp]
          have hne : b k ≠ true := fun ht => hcond ⟨hp, ht⟩
          exact Bool.eq_false_iff.mpr hne
        · have hlt_k : firstFalsePrefixLen k b < k :=
            lt_of_le_of_ne (firstFalsePrefixLen_le k b) hp
          exact ih hlt_k

/-- If `b` agrees with `b'` on `j < len`, `firstFalsePrefixLen len b = firstFalsePrefixLen len b'`. -/
theorem firstFalsePrefixLen_congr (len : ℕ) {b b' : ℕ → Bool}
    (h : ∀ j < len, b j = b' j) :
    firstFalsePrefixLen len b = firstFalsePrefixLen len b' := by
  induction len with
  | zero => rfl
  | succ k ih =>
      unfold firstFalsePrefixLen
      rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

/-- For antitone `b`, `k < len` equals `firstFalsePrefixLen len b` iff `k = 0 ∨ b (k - 1) = true`
and `b k = false`. -/
theorem firstFalsePrefixLen_eq_iff (len : ℕ) (b : ℕ → Bool)
    (hanti : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → b j₂ = true → b j₁ = true) {k : ℕ} (hk : k < len) :
    firstFalsePrefixLen len b = k ↔ (k = 0 ∨ b (k - 1) = true) ∧ b k = false := by
  constructor
  · intro heq
    subst heq
    refine ⟨?_, firstFalsePrefixLen_false_at len b hanti hk⟩
    rcases h0 : firstFalsePrefixLen len b with _ | p
    · exact Or.inl rfl
    · right
      exact firstFalsePrefixLen_true_lt len b (by omega)
  · rintro ⟨hprev, hfalse⟩
    have hle : firstFalsePrefixLen len b ≤ k := by
      by_contra hgt
      have hlt_b : k < firstFalsePrefixLen len b := not_le.mp hgt
      have ht := firstFalsePrefixLen_true_lt len b hlt_b
      exact Bool.false_ne_true (hfalse.symm.trans ht)
    have hge : k ≤ firstFalsePrefixLen len b := by
      rcases hprev with rfl | ht
      · exact Nat.zero_le _
      · by_contra hlt_k
        have hlt1 : firstFalsePrefixLen len b ≤ k - 1 := by omega
        have hlt_len : firstFalsePrefixLen len b < len := lt_of_le_of_lt (by omega) hk
        have hf := firstFalsePrefixLen_false_at len b hanti hlt_len
        have ht2 := hanti hlt1 ht
        exact Bool.false_ne_true (hf.symm.trans ht2)
    exact le_antisymm hle hge

/-- Pure 1-step state transition of `kuwRandSearch` on `(I, U)` with permutation `π`. -/
def kuwStepState {n : ℕ} (sys : IndepSys n) (π : Equiv.Perm (Fin n))
    (I U : Finset (Fin n)) : Finset (Fin n) × Finset (Fin n) :=
  let kStar := firstFalsePrefixLen U.card
    (fun j => sys.indep (I ∪ permPrefixFinset π U (j + 1)))
  let S := permPrefixFinset π U kStar
  let I' := I ∪ S
  let U' := (U \ S).filter (fun u => sys.indep (insert u I'))
  (I', U')

/-- `kuwStepState` preserves `IsValidSearchState` and strictly shrinks `U` when `U.Nonempty`. -/
theorem kuwStepState_spec {n : ℕ} (sys : IndepSys n) (π : Equiv.Perm (Fin n))
    {I U : Finset (Fin n)} (hval : IsValidSearchState sys I U) :
    let (I', U') := kuwStepState sys π I U
    IsValidSearchState sys I' U' ∧
    I ⊆ I' ∧
    U' ⊆ U ∧
    (U.Nonempty → U'.card < U.card) := by
  dsimp only [kuwStepState]
  set b : ℕ → Bool := fun j => sys.indep (I ∪ permPrefixFinset π U (j + 1))
  set kStar := firstFalsePrefixLen U.card b
  set S := permPrefixFinset π U kStar
  set I' := I ∪ S
  set U' := (U \ S).filter (fun u => sys.indep (insert u I'))
  have hS_sub : S ⊆ U := permPrefixFinset_subset π U kStar
  have hk_le : kStar ≤ U.card := firstFalsePrefixLen_le U.card b
  have hI'_ind : sys.indep I' = true := by
    rcases hks : kStar with _ | k'
    · have hS0 : S = ∅ := by simp [S, hks, permPrefixFinset]
      dsimp only [I']
      rw [hS0, Finset.union_empty]
      exact hval.1
    · have hlt_k : k' < kStar := by omega
      have ht : b k' = true := firstFalsePrefixLen_true_lt U.card b hlt_k
      dsimp only [b] at ht
      rwa [← hks] at ht
  have hdisj : Disjoint I' U' := by
    rw [Finset.disjoint_left]
    intro x hxI' hxU'
    have hxU : x ∈ U \ S := (Finset.mem_filter.mp hxU').1
    rw [Finset.mem_sdiff] at hxU
    rcases Finset.mem_union.mp hxI' with hxI | hxS
    · exact (Finset.disjoint_left.mp hval.2.1 hxI) hxU.1
    · exact hxU.2 hxS
  have hmax : ∀ x : Fin n, x ∉ I' → x ∉ U' → sys.indep (insert x I') = false := by
    intro x hxI' hxU'
    by_cases hxU : x ∈ U
    · have hxS : x ∉ S := fun h => hxI' (Finset.mem_union_right I h)
      have hx_diff : x ∈ U \ S := Finset.mem_sdiff.mpr ⟨hxU, hxS⟩
      by_contra hne
      have ht : sys.indep (insert x I') = true := Bool.eq_true_of_not_eq_false hne
      exact hxU' (Finset.mem_filter.mpr ⟨hx_diff, ht⟩)
    · have hxI : x ∉ I := fun h => hxI' (Finset.mem_union_left S h)
      have hf := hval.2.2 x hxI hxU
      by_contra hne
      have ht : sys.indep (insert x I') = true := Bool.eq_true_of_not_eq_false hne
      have hsub : insert x I ⊆ insert x I' :=
        Finset.insert_subset_insert x Finset.subset_union_left
      exact Bool.false_ne_true (hf.symm.trans (sys.down_closed hsub ht))
  have hU'_sub : U' ⊆ U := Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset
  refine ⟨⟨hI'_ind, hdisj, hmax⟩, Finset.subset_union_left, hU'_sub, fun hU_ne => ?_⟩
  have hU_pos : 0 < U.card := hU_ne.card_pos
  by_cases hk0 : kStar = 0
  · have hlt0 : 0 < U.card := hU_pos
    have hanti : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → b j₂ = true → b j₁ = true := by
      intro j₁ j₂ hj12 hb2
      dsimp only [b] at hb2 ⊢
      refine sys.down_closed ?_ hb2
      exact Finset.union_subset_union Finset.Subset.rfl
        (permPrefixFinset_mono π U (Nat.add_le_add_right hj12 1))
    have hfalse0 : b 0 = false := by
      have hf := firstFalsePrefixLen_false_at U.card b hanti (by omega)
      change b kStar = false at hf
      rw [hk0] at hf
      exact hf
    have hlen0 : 0 < (permOrderList π U).length := by simpa using hlt0
    let u₀ : Fin n := (permOrderList π U)[0]'hlen0
    have hu₀_mem : u₀ ∈ U := (mem_permOrderList π U u₀).mp (List.getElem_mem hlen0)
    have hu₀_pref : permPrefixFinset π U 1 = {u₀} := by
      have h0 : permPrefixFinset π U 0 = ∅ := by simp [permPrefixFinset]
      rw [permPrefixFinset_succ π U hlt0, h0]
      simp [u₀]
    have hI'_eq : I' = I := by
      have hS0 : S = ∅ := by simp [S, hk0, permPrefixFinset]
      dsimp only [I']
      rw [hS0, Finset.union_empty]
    have hu₀_fail : sys.indep (insert u₀ I') = false := by
      rw [hI'_eq, ← Finset.union_singleton, ← hu₀_pref]
      exact hfalse0
    have hu₀_notU' : u₀ ∉ U' := by
      intro hmem
      have ht := (Finset.mem_filter.mp hmem).2
      exact Bool.false_ne_true (hu₀_fail.symm.trans ht)
    have hss : U' ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hU'_sub, fun h => hu₀_notU' (h ▸ hu₀_mem)⟩
    exact Finset.card_lt_card hss
  · have hk_pos : 0 < kStar := Nat.pos_of_ne_zero hk0
    have h0_lt : 0 < U.card := lt_of_lt_of_le hk_pos hk_le
    have hlen0 : 0 < (permOrderList π U).length := by simpa using h0_lt
    let u₀ : Fin n := (permOrderList π U)[0]'hlen0
    have hu₀_mem : u₀ ∈ U := (mem_permOrderList π U u₀).mp (List.getElem_mem hlen0)
    have hu₀_S : u₀ ∈ S := by
      have hsub1 : permPrefixFinset π U 1 ⊆ S := permPrefixFinset_mono π U hk_pos
      refine hsub1 ?_
      have h0 : permPrefixFinset π U 0 = ∅ := by simp [permPrefixFinset]
      rw [permPrefixFinset_succ π U h0_lt, h0]
      simp [u₀]
    have hu₀_notU' : u₀ ∉ U' := by
      intro hmem
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 hu₀_S
    have hss : U' ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hU'_sub, fun h => hu₀_notU' (h ▸ hu₀_mem)⟩
    exact Finset.card_lt_card hss

/-- Multi-step execution of `kuwStepState` across `πs : Fin S → Equiv.Perm (Fin n)`. -/
def kuwRunStates {n : ℕ} (sys : IndepSys n) :
    ∀ S : ℕ, (Fin S → Equiv.Perm (Fin n)) → Finset (Fin n) → Finset (Fin n) →
      Finset (Fin n) × Finset (Fin n)
  | 0, _, I, U => (I, U)
  | S + 1, πs, I, U =>
      let st := kuwStepState sys (πs 0) I U
      kuwRunStates sys S (fun i => πs i.succ) st.1 st.2

/-- Step unfolding equation for `kuwRunStates` at `S + 1`. -/
theorem kuwRunStates_succ {n : ℕ} (sys : IndepSys n) (S : ℕ)
    (πs : Fin (S + 1) → Equiv.Perm (Fin n)) (I U : Finset (Fin n)) :
    kuwRunStates sys (S + 1) πs I U =
      kuwRunStates sys S (fun i => πs i.succ)
        (kuwStepState sys (πs 0) I U).1 (kuwStepState sys (πs 0) I U).2 := rfl

/-- Compiling 1 step of `kuwStepState` into 2 rounds of `ParQueryAlg n n`. -/
def kuwTwoRoundStep {n r : ℕ} (π : Equiv.Perm (Fin n)) (I U : Finset (Fin n))
    (nextStep : Finset (Fin n) → Finset (Fin n) → ParQueryAlg n n r) :
    ParQueryAlg n n (r + 2) :=
  ParQueryAlg.step
    (fun j : Fin n =>
      if j.val < U.card then I ∪ permPrefixFinset π U (j.val + 1) else ∅)
    (fun ans1 =>
      let b : ℕ → Bool := fun j =>
        if h : j < n then ans1 ⟨j, h⟩ else false
      let kStar := firstFalsePrefixLen U.card b
      let S := permPrefixFinset π U kStar
      let I' := I ∪ S
      let rem := U \ S
      ParQueryAlg.step
        (fun j : Fin n => insert j I')
        (fun ans2 =>
          let U' := rem.filter (fun u => ans2 u)
          nextStep I' U'))

/-- Evaluating `kuwTwoRoundStep` matches `kuwStepState` followed by `nextStep`. -/
theorem eval_kuwTwoRoundStep {n r : ℕ} (sys : IndepSys n) (π : Equiv.Perm (Fin n))
    (I U : Finset (Fin n))
    (nextStep : Finset (Fin n) → Finset (Fin n) → ParQueryAlg n n r) :
    (kuwTwoRoundStep π I U nextStep).eval sys =
      let st := kuwStepState sys π I U
      (nextStep st.1 st.2).eval sys := by
  dsimp only [kuwTwoRoundStep, kuwStepState]
  simp only [ParQueryAlg.eval]
  have hUn : U.card ≤ n := by simpa using Finset.card_le_univ U
  have hk_congr :
      firstFalsePrefixLen U.card (fun j =>
        if h : j < n then
          sys.indep (if j < U.card then I ∪ permPrefixFinset π U (j + 1) else ∅)
        else false) =
      firstFalsePrefixLen U.card (fun j => sys.indep (I ∪ permPrefixFinset π U (j + 1))) := by
    refine firstFalsePrefixLen_congr U.card fun j hj => ?_
    have hj_n : j < n := lt_of_lt_of_le hj hUn
    simp [hj, hj_n]
  rw [hk_congr]

/-- Compiling `S` steps of `kuwRandSearch` into a `ParQueryAlg n n (2 * S)`. -/
def kuwSearchAlg (n : ℕ) :
    ∀ S : ℕ, (Fin S → Equiv.Perm (Fin n)) → Finset (Fin n) → Finset (Fin n) →
      ParQueryAlg n n (2 * S)
  | 0, _, I, _ => ParQueryAlg.done I
  | S + 1, πs, I, U =>
      kuwTwoRoundStep (πs 0) I U (fun I' U' => kuwSearchAlg n S (fun i => πs i.succ) I' U')

/-- Deterministic equivalence between `kuwSearchAlg` and `kuwRunStates`. -/
theorem eval_kuwSearchAlg {n : ℕ} (sys : IndepSys n) :
    ∀ (S : ℕ) (πs : Fin S → Equiv.Perm (Fin n)) (I U : Finset (Fin n)),
      (kuwSearchAlg n S πs I U).eval sys = (kuwRunStates sys S πs I U).1 := by
  intro S
  induction S with
  | zero =>
      intro πs I U
      rfl
  | succ S ih =>
      intro πs I U
      unfold kuwSearchAlg kuwRunStates
      rw [eval_kuwTwoRoundStep]
      exact ih (fun i => πs i.succ) _ _

/-- Canonical `2 * (18 * Nat.sqrt n + 1) = O(√n)`-round, `n`-processor randomized parallel
basis-search algorithm `kuwRandSearch n`. -/
noncomputable def kuwRandSearch (n : ℕ) : RandParAlg n n (2 * (18 * Nat.sqrt n + 1)) :=
  let S := 18 * Nat.sqrt n + 1
  let α := Fin S → Equiv.Perm (Fin n)
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  { coinSpace := Fintype.card α
    coins := unifDist (Fin (Fintype.card α))
    alg := fun c => kuwSearchAlg n S (e.symm c) ∅ Finset.univ }

/-- `kuwRandSearch n` success probability equals the uniform probability over `Fin S → Equiv.Perm (Fin n)`
that `kuwRunStates` outputs a basis. -/
theorem kuwRandSearch_successProb_eq {n : ℕ} (sys : IndepSys n) :
    let S := 18 * Nat.sqrt n + 1
    (kuwRandSearch n).successProb sys =
      probEvent (unifDist (Fin S → Equiv.Perm (Fin n)))
        (fun πs => isBasisBool sys (kuwRunStates sys S πs ∅ Finset.univ).1) := by
  dsimp only
  unfold kuwRandSearch RandParAlg.successProb ParQueryAlg.solvesBasisBool probEvent
  dsimp only
  simp only [unifDist_apply, Fintype.card_fin]
  symm
  refine Fintype.sum_equiv (Fintype.equivFin (Fin (18 * Nat.sqrt n + 1) → Equiv.Perm (Fin n)))
    _ _ fun πs => ?_
  have harg := Equiv.symm_apply_apply (Fintype.equivFin (Fin (18 * Nat.sqrt n + 1) → Equiv.Perm (Fin n))) πs
  simp only [eval_kuwSearchAlg, harg]

/-- Fiber expectation formula over `Fin (S + 1) → Equiv.Perm (Fin n)` splitting the first
permutation `πs 0` from the suffix `fun i => πs i.succ`. -/
theorem expect_fin_succ_perm {n S : ℕ} (f : (Fin (S + 1) → Equiv.Perm (Fin n)) → ℚ) :
    expect (unifDist (Fin (S + 1) → Equiv.Perm (Fin n))) f =
      expect (unifDist (Equiv.Perm (Fin n))) fun π =>
        expect (unifDist (Fin S → Equiv.Perm (Fin n))) fun πs => f (Fin.cons π πs) := by
  let α := Fin (S + 1) → Equiv.Perm (Fin n)
  let β := Equiv.Perm (Fin n) × (Fin S → Equiv.Perm (Fin n))
  let e : β ≃ α :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun πs => (πs 0, fun i => πs i.succ)
      left_inv := fun ⟨π, πs⟩ => Prod.ext rfl (funext fun _ => rfl)
      right_inv := fun πs => funext fun i => Fin.cases rfl (fun _ => rfl) i }
  unfold expect
  simp only [unifDist_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm]
  have hcard : Nat.factorial n ^ (S + 1) = Nat.factorial n * Nat.factorial n ^ S := by
    rw [pow_succ']
  have heq_sum :
      (∑ x : α, ((Nat.factorial n ^ (S + 1) : ℕ) : ℚ)⁻¹ * f x) =
      ∑ p : β, ((Nat.factorial n ^ (S + 1) : ℕ) : ℚ)⁻¹ * f (Fin.cons p.1 p.2) :=
    (Fintype.sum_equiv e (fun p : β => ((Nat.factorial n ^ (S + 1) : ℕ) : ℚ)⁻¹ * f (Fin.cons p.1 p.2))
      (fun x : α => ((Nat.factorial n ^ (S + 1) : ℕ) : ℚ)⁻¹ * f x) (fun _ => rfl)).symm
  rw [heq_sum, Fintype.sum_prod_type]
  have hswap :
      (∑ π : Equiv.Perm (Fin n), ∑ πs : Fin S → Equiv.Perm (Fin n),
        ((Nat.factorial n ^ (S + 1) : ℕ) : ℚ)⁻¹ * f (Fin.cons π πs)) =
      ∑ π : Equiv.Perm (Fin n), ((Nat.factorial n : ℕ) : ℚ)⁻¹ *
        ∑ πs : Fin S → Equiv.Perm (Fin n), ((Nat.factorial n ^ S : ℕ) : ℚ)⁻¹ * f (Fin.cons π πs) := by
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun πs _ => ?_
    rw [hcard, Nat.cast_mul, mul_inv, mul_assoc]
  exact hswap

/-- Set of elements killed by adding `x` to `I ∪ A`, inside `U \ A`. -/
private def killSet {n : ℕ} (sys : IndepSys n) (I U A : Finset (Fin n)) : Finset (Fin n) :=
  (U \ A).filter (fun u => !sys.indep (insert u (I ∪ A)))

/-- For any `k < U.card`, the count of permutations `π` with `permPrefixFinset π U k = A` and
`k`-th element `(permOrderList π U)[k] = x` is independent of `x ∈ U \ A`. -/
private theorem card_perm_prefix_and_kth_eq {n : ℕ} (U A : Finset (Fin n)) {k : ℕ}
    (hk : k < U.card) {x x' : Fin n} (hx : x ∈ U \ A) (hx' : x' ∈ U \ A) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      permPrefixFinset π U k = A ∧
        ∃ hlen : k < (permOrderList π U).length, (permOrderList π U)[k]'hlen = x)).card =
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      permPrefixFinset π U k = A ∧
        ∃ hlen : k < (permOrderList π U).length, (permOrderList π U)[k]'hlen = x')).card := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap x x'
  have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
  have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
  have hx'U : x' ∈ U := (Finset.mem_sdiff.mp hx').1
  have hx'A : x' ∉ A := (Finset.mem_sdiff.mp hx').2
  have hτ_inv : τ.symm = τ := Equiv.symm_swap x x'
  have hτ_fix : ∀ y ∈ A, τ y = y := fun y hy =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hxA (h ▸ hy)) (fun h => hx'A (h ▸ hy))
  have hτ_pref : ∀ π : Equiv.Perm (Fin n),
      permPrefixFinset (τ * π) U k = A ↔ permPrefixFinset π U k = A := by
    intro π
    have htake : (permOrderList (τ * π) U).take k = ((permOrderList π U).take k).map τ := by
      rw [permOrderList_swap_mul π U hxU hx'U, List.map_take]
    have himg : permPrefixFinset (τ * π) U k = (permPrefixFinset π U k).image τ := by
      unfold permPrefixFinset
      rw [htake]
      ext y
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [himg]
    constructor
    · intro h
      have hτ_fix_img : ∀ z ∈ permPrefixFinset π U k, τ z = z := by
        intro z hz
        have hτzA : τ z ∈ A := h ▸ Finset.mem_image_of_mem τ hz
        have hz_eq : z = τ (τ z) := by simp [τ]
        rw [hτ_fix (τ z) hτzA] at hz_eq
        exact hz_eq.symm
      ext y
      rw [← h, Finset.mem_image]
      constructor
      · intro hy
        exact ⟨y, hy, hτ_fix_img y hy⟩
      · rintro ⟨z, hz, hzx⟩
        rw [← hzx, hτ_fix_img z hz]
        exact hz
    · intro h
      rw [h]
      ext y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨z, hz, hzx⟩
        rw [← hzx, hτ_fix z hz]
        exact hz
      · intro hy
        exact ⟨y, hy, hτ_fix y hy⟩
  have hτ_kth : ∀ π : Equiv.Perm (Fin n),
      (∃ hlen : k < (permOrderList (τ * π) U).length, (permOrderList (τ * π) U)[k]'hlen = x') ↔
      (∃ hlen : k < (permOrderList π U).length, (permOrderList π U)[k]'hlen = x) := by
    intro π
    have hlen : k < (permOrderList π U).length := by simpa using hk
    have hlen' : k < (permOrderList (τ * π) U).length := by simpa using hk
    have hget : (permOrderList (τ * π) U)[k]'hlen' = τ ((permOrderList π U)[k]'hlen) := by
      have hlist : permOrderList (τ * π) U = (permOrderList π U).map τ :=
        permOrderList_swap_mul π U hxU hx'U
      have hget_eq : ∀ (l₁ l₂ : List (Fin n)), l₁ = l₂ →
          ∀ (h₁ : k < l₁.length) (h₂ : k < l₂.length), l₁[k]'h₁ = l₂[k]'h₂ := by
        rintro l₁ _ rfl h₁ h₂; rfl
      have hlen_map : k < ((permOrderList π U).map τ).length := by simpa [hlist] using hlen'
      rw [hget_eq _ _ hlist hlen' hlen_map, List.getElem_map]
    constructor
    · rintro ⟨_, heq⟩
      refine ⟨hlen, ?_⟩
      have heq' : τ ((permOrderList π U)[k]'hlen) = x' := by simpa [hget] using heq
      have := congrArg τ heq'
      simpa [τ] using this
    · rintro ⟨_, heq⟩
      refine ⟨hlen', ?_⟩
      rw [hget, heq]
      exact Equiv.swap_apply_left x x'
  refine Finset.card_bij (fun π _ => τ * π) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, (hτ_pref π).mpr hπ.2.1, (hτ_kth π).mpr hπ.2.2⟩
  · intro π₁ _ π₂ _ heq
    exact mul_left_cancel heq
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · have hmul : τ * (τ * σ) = σ := by simp [← mul_assoc, τ]
      exact (hτ_pref (τ * σ)).mp (by simpa [hmul] using hσ.2.1)
    · have hkth : ∃ hlen : k < (permOrderList (τ * σ) U).length,
          (permOrderList (τ * σ) U)[k]'hlen = x := by
        have hlen : k < (permOrderList σ U).length := by simpa using hk
        have hlen' : k < (permOrderList (τ * σ) U).length := by simpa using hk
        rcases hσ.2.2 with ⟨_, hσ_eq⟩
        refine ⟨hlen', ?_⟩
        have hlist : permOrderList (τ * σ) U = (permOrderList σ U).map τ :=
          permOrderList_swap_mul σ U hxU hx'U
        have hget_eq : ∀ (l₁ l₂ : List (Fin n)), l₁ = l₂ →
            ∀ (h₁ : k < l₁.length) (h₂ : k < l₂.length), l₁[k]'h₁ = l₂[k]'h₂ := by
          rintro l₁ _ rfl h₁ h₂; rfl
        have hlen_map : k < ((permOrderList σ U).map τ).length := by simpa [hlist] using hlen'
        calc
          (permOrderList (τ * σ) U)[k]'hlen' = τ ((permOrderList σ U)[k]'hlen) := by
            rw [hget_eq _ _ hlist hlen' hlen_map, List.getElem_map]
          _ = τ x' := by rw [hσ_eq]
          _ = x := Equiv.swap_apply_right x x'
      exact hkth
    · simp [← mul_assoc, τ]

/-- Exact fiber-proportion identity for `permOrderList` first failing element: for any `k < U.card`
and any subset `A ⊆ U` with `A.card = k`, the probability that `permPrefixFinset π U k = A` and
`(permOrderList π U)[k] ∈ K` (`K ⊆ U \ A`) equals `Pr[permPrefixFinset π U k = A] * K.card / (U.card - k)`. -/
private theorem prob_prefix_and_kth_mem {n : ℕ} (U A K : Finset (Fin n)) {k : ℕ}
    (hk : k < U.card) (hAU : A ⊆ U) (hAc : A.card = k) (hKA : K ⊆ U \ A) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      permPrefixFinset π U k = A ∧
        ∃ hlen : k < (permOrderList π U).length, (permOrderList π U)[k]'hlen ∈ K)).card *
      (U.card - k) =
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPrefixFinset π U k = A)).card *
      K.card := by
  have hdiff_card : (U \ A).card = U.card - k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAU, hAc]
  let fiber := fun x : Fin n =>
    Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
      permPrefixFinset π U k = A ∧
        ∃ hlen : k < (permOrderList π U).length, (permOrderList π U)[k]'hlen = x)
  have hdisj : ∀ T : Finset (Fin n),
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        permPrefixFinset π U k = A ∧
          ∃ hlen : k < (permOrderList π U).length, (permOrderList π U)[k]'hlen ∈ T)).card =
      ∑ x ∈ T, (fiber x).card := by
    intro T
    have hbi :
        Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          permPrefixFinset π U k = A ∧
            ∃ hlen : k < (permOrderList π U).length, (permOrderList π U)[k]'hlen ∈ T) =
        T.biUnion fiber := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
      constructor
      · rintro ⟨hp, hlen, hmem⟩
        exact ⟨(permOrderList π U)[k]'hlen, hmem, hp, hlen, rfl⟩
      · rintro ⟨x, hx, hp, hlen, rfl⟩
        exact ⟨hp, hlen, hx⟩
    rw [hbi, Finset.card_biUnion]
    intro x _ y _ hxy
    change Disjoint (fiber x) (fiber y)
    rw [Finset.disjoint_left]
    intro π hx hy
    rw [Finset.mem_filter] at hx hy
    rcases hx.2.2 with ⟨hxlen, rfl⟩
    rcases hy.2.2 with ⟨hylen, hy_eq⟩
    exact hxy hy_eq
  have hfull :
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPrefixFinset π U k = A) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        permPrefixFinset π U k = A ∧
          ∃ hlen : k < (permOrderList π U).length, (permOrderList π U)[k]'hlen ∈ U \ A) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp
      have hlen : k < (permOrderList π U).length := by simpa using hk
      refine ⟨hp, hlen, Finset.mem_sdiff.mpr ⟨(mem_permOrderList π U _).mp (List.getElem_mem hlen), ?_⟩⟩
      rw [← hp]
      exact getElem_notMem_permPrefixFinset π U hk
    · exact fun h => h.1
  have hne : (U \ A).Nonempty := by
    rw [← Finset.card_pos, hdiff_card]
    omega
  rcases hne with ⟨x₀, hx₀⟩
  have hconst : ∀ x ∈ U \ A, (fiber x).card = (fiber x₀).card := fun x hx =>
    card_perm_prefix_and_kth_eq U A hk hx hx₀
  have hK_eq : (∑ x ∈ K, (fiber x).card) = K.card * (fiber x₀).card := by
    calc
      (∑ x ∈ K, (fiber x).card) = ∑ _x ∈ K, (fiber x₀).card :=
          Finset.sum_congr rfl fun x hx => hconst x (hKA hx)
      _ = K.card * (fiber x₀).card := by rw [Finset.sum_const, smul_eq_mul]
  have hUA_eq : (∑ x ∈ U \ A, (fiber x).card) = (U.card - k) * (fiber x₀).card := by
    calc
      (∑ x ∈ U \ A, (fiber x).card) = ∑ _x ∈ U \ A, (fiber x₀).card :=
          Finset.sum_congr rfl hconst
      _ = (U \ A).card * (fiber x₀).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = (U.card - k) * (fiber x₀).card := by rw [hdiff_card]
  rw [hdisj K, hfull, hdisj (U \ A), hK_eq, hUA_eq]
  ring

/-- Quadratic completion: `1 - q + q ^ 2 / 2 ≥ 1 / 2` for every rational `q`. -/
private theorem one_sub_add_sq_half_ge (q : ℚ) : (1 / 2 : ℚ) ≤ 1 - q + q ^ 2 / 2 := by
  have hsq : 0 ≤ (1 - q) ^ 2 := sq_nonneg (1 - q)
  linarith

/-- **One-Round Expected Progress of `kuwRandSearch` (KUW88 Key Lemma):**
Given any valid search state `(I, U)` with `U.card ≥ 1`, a single uniform permutation phase
reduces `U.card` by at least `max 1 (Nat.sqrt U.card / 2 : ℚ)` in expectation. -/
theorem kuw_round_expected_progress {n : ℕ} (sys : IndepSys n) {I U : Finset (Fin n)}
    (hval : IsValidSearchState sys I U) (hU : 1 ≤ U.card) :
    max (1 : ℚ) ((Nat.sqrt U.card : ℚ) / 2) ≤
      expect (unifDist (Equiv.Perm (Fin n)))
        (fun π => ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ)) := by
  let m := U.card
  let progress : Equiv.Perm (Fin n) → ℚ := fun π =>
    ((m - (kuwStepState sys π I U).2.card : ℕ) : ℚ)
  have hprog_ge1 : ∀ π : Equiv.Perm (Fin n), (1 : ℚ) ≤ progress π := by
    intro π
    have hspec : (kuwStepState sys π I U).2.card < m :=
      (kuwStepState_spec sys π hval).2.2.2 (Finset.card_pos.mp hU)
    have hnat : 1 ≤ m - (kuwStepState sys π I U).2.card := by omega
    dsimp only [progress]
    exact_mod_cast hnat
  have hE_ge1 : (1 : ℚ) ≤ expect (unifDist (Equiv.Perm (Fin n))) progress := by
    calc
      (1 : ℚ) = expect (unifDist (Equiv.Perm (Fin n))) (fun _ => (1 : ℚ)) := by
          unfold expect
          rw [← Finset.sum_mul, (unifDist (Equiv.Perm (Fin n))).sum_one, one_mul]
      _ ≤ expect (unifDist (Equiv.Perm (Fin n))) progress := by
          unfold expect
          refine Finset.sum_le_sum fun π _ => ?_
          exact mul_le_mul_of_nonneg_left (hprog_ge1 π) ((unifDist _).nonneg π)
  by_cases hm4 : m < 4
  · have hsq_le1 : Nat.sqrt m ≤ 1 := by
      have : Nat.sqrt m < 2 := Nat.sqrt_lt'.mpr hm4
      omega
    have hmax1 : max (1 : ℚ) ((Nat.sqrt m : ℚ) / 2) = 1 := by
      have h1 : (Nat.sqrt m : ℚ) ≤ 1 := by exact_mod_cast hsq_le1
      exact max_eq_left (by linarith)
    change max (1 : ℚ) ((Nat.sqrt m : ℚ) / 2) ≤ expect (unifDist (Equiv.Perm (Fin n))) progress
    rw [hmax1]
    exact hE_ge1
  · have hm_ge4 : 4 ≤ m := not_lt.mp hm4
    let t := Nat.sqrt m
    have ht_ge2 : 2 ≤ t := Nat.le_sqrt.mpr hm_ge4
    have ht_sq : t ^ 2 ≤ m := by
      have := Nat.sqrt_le m
      simpa [sq] using this
    have ht_le_m : t ≤ m := by
      calc
        t ≤ t * t := Nat.le_mul_self t
        _ = t ^ 2 := (sq t).symm
        _ ≤ m := ht_sq
    let bFun : Equiv.Perm (Fin n) → ℕ → Bool := fun π j =>
      sys.indep (I ∪ permPrefixFinset π U (j + 1))
    let kStarFun : Equiv.Perm (Fin n) → ℕ := fun π => firstFalsePrefixLen m (bFun π)
    let N : ℚ := (Nat.factorial n : ℚ)
    have hN_pos : (0 : ℚ) < N := by positivity
    have hb_anti : ∀ π {j₁ j₂ : ℕ}, j₁ ≤ j₂ → bFun π j₂ = true → bFun π j₁ = true := by
      intro π j₁ j₂ hj12 hb2
      dsimp only [bFun] at hb2 ⊢
      refine sys.down_closed ?_ hb2
      exact Finset.union_subset_union Finset.Subset.rfl
        (permPrefixFinset_mono π U (Nat.add_le_add_right hj12 1))
    have hprog_ge_k : ∀ π : Equiv.Perm (Fin n), (kStarFun π : ℚ) ≤ progress π := by
      intro π
      have hU'_sub : (kuwStepState sys π I U).2 ⊆ U \ permPrefixFinset π U (kStarFun π) :=
        Finset.filter_subset _ _
      have hk_le : kStarFun π ≤ m := firstFalsePrefixLen_le m (bFun π)
      have hcard_diff : (U \ permPrefixFinset π U (kStarFun π)).card = m - kStarFun π := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (permPrefixFinset_subset π U (kStarFun π)),
          permPrefixFinset_card π U hk_le]
      have hU'_le : (kuwStepState sys π I U).2.card ≤ m - kStarFun π :=
        hcard_diff ▸ Finset.card_le_card hU'_sub
      have hnat : kStarFun π ≤ m - (kuwStepState sys π I U).2.card := by omega
      dsimp only [progress]
      exact_mod_cast hnat
    have hprog_ge_kill : ∀ (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < t),
        kStarFun π = k →
        ((killSet sys I U (permPrefixFinset π U k)).card : ℚ) ≤ progress π := by
      intro π k hk hkeq
      have hk_m : k < m := lt_of_lt_of_le hk ht_le_m
      have hdisj_kill : Disjoint (kuwStepState sys π I U).2 (killSet sys I U (permPrefixFinset π U k)) := by
        rw [Finset.disjoint_left]
        intro u huU' hukill
        have hmem1 : sys.indep (insert u (I ∪ permPrefixFinset π U (kStarFun π))) = true :=
          (Finset.mem_filter.mp huU').2
        rw [hkeq] at hmem1
        have hmem2 : (!sys.indep (insert u (I ∪ permPrefixFinset π U k))) = true :=
          (Finset.mem_filter.mp hukill).2
        simp only [Bool.not_eq_true'] at hmem2
        exact Bool.false_ne_true (hmem2.symm.trans hmem1)
      have hsub_union : (kuwStepState sys π I U).2 ∪ killSet sys I U (permPrefixFinset π U k) ⊆ U :=
        Finset.union_subset (kuwStepState_spec sys π hval).2.2.1
          (Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset)
      have hsum_le : (kuwStepState sys π I U).2.card +
          (killSet sys I U (permPrefixFinset π U k)).card ≤ m := by
        rw [← Finset.card_union_of_disjoint hdisj_kill]
        exact Finset.card_le_card hsub_union
      have hnat : (killSet sys I U (permPrefixFinset π U k)).card ≤
          m - (kuwStepState sys π I U).2.card := by omega
      dsimp only [progress]
      exact_mod_cast hnat
    let pairSet : Finset (Σ _k : Fin t, Finset (Fin n)) :=
      Finset.univ.sigma fun k =>
        U.powerset.filter (fun A => A.card = k.val ∧ sys.indep (I ∪ A) = true)
    let cProb : (Σ _k : Fin t, Finset (Fin n)) → ℚ := fun p =>
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        permPrefixFinset π U p.1.val = p.2)).card : ℚ) / N
    let killRate : (Σ _k : Fin t, Finset (Fin n)) → ℚ := fun p =>
      ((killSet sys I U p.2).card : ℚ) / ((m - p.1.val : ℕ) : ℚ)
    let q : ℚ := ∑ p ∈ pairSet, cProb p * killRate p
    have hcProb_nonneg : ∀ p, 0 ≤ cProb p := fun p => by dsimp [cProb]; positivity
    have hcProb_sum_le : ∑ p ∈ pairSet, cProb p ≤ (t : ℚ) := by
      have hpart : ∀ k : Fin t,
          ∑ A ∈ U.powerset.filter (fun A => A.card = k.val ∧ sys.indep (I ∪ A) = true),
            cProb ⟨k, A⟩ ≤ 1 := by
        intro k
        have hle_univ :
            (∑ A ∈ U.powerset.filter (fun A => A.card = k.val ∧ sys.indep (I ∪ A) = true),
              ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPrefixFinset π U k.val = A)).card : ℚ)) ≤
            N := by
          have hk_m : k.val ≤ m := le_of_lt (lt_of_lt_of_le k.isLt ht_le_m)
          have hsub :
              (U.powerset.filter (fun A => A.card = k.val ∧ sys.indep (I ∪ A) = true)).biUnion
                (fun A => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPrefixFinset π U k.val = A)) ⊆
              Finset.univ := Finset.subset_univ _
          have hdisj_A :
              ((U.powerset.filter (fun A => A.card = k.val ∧ sys.indep (I ∪ A) = true)).biUnion
                (fun A => Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPrefixFinset π U k.val = A))).card =
              ∑ A ∈ U.powerset.filter (fun A => A.card = k.val ∧ sys.indep (I ∪ A) = true),
                (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPrefixFinset π U k.val = A)).card := by
            refine Finset.card_biUnion fun A₁ _ A₂ _ hne => ?_
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro π h1 h2
            rw [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
          have hcard_le := Finset.card_le_card hsub
          simp only [hdisj_A, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard_le
          dsimp only [N]
          exact_mod_cast hcard_le
        dsimp [cProb]
        rw [← Finset.sum_div]
        exact (div_le_one hN_pos).mpr hle_univ
      calc
        ∑ p ∈ pairSet, cProb p
          = ∑ k : Fin t, ∑ A ∈ U.powerset.filter (fun A => A.card = k.val ∧ sys.indep (I ∪ A) = true),
              cProb ⟨k, A⟩ := by rw [Finset.sum_sigma']
        _ ≤ ∑ _k : Fin t, (1 : ℚ) := Finset.sum_le_sum fun k _ => hpart k
        _ = (t : ℚ) := by simp
    have hsplit_expect :
        ((t : ℚ) * (1 - q) + ∑ p ∈ pairSet, cProb p * killRate p * ((killSet sys I U p.2).card : ℚ)) ≤
          expect (unifDist (Equiv.Perm (Fin n))) progress := by
      unfold expect
      have hfact : ∀ π : Equiv.Perm (Fin n), (unifDist (Equiv.Perm (Fin n))).p π = N⁻¹ := by
        intro π
        simp [unifDist_apply, Fintype.card_perm, N]
      have hlong :
          (t : ℚ) * (1 - q) =
            N⁻¹ * ((t : ℚ) * ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π)).card : ℚ)) := by
        have hq_eq : q =
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t)).card : ℚ) / N := by
          have hdisj_k :
              (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t)).card =
              ∑ p ∈ pairSet,
                (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  kStarFun π = p.1.val ∧ permPrefixFinset π U p.1.val = p.2)).card := by
            have hbi :
                Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t) =
                pairSet.biUnion fun p =>
                  Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                    kStarFun π = p.1.val ∧ permPrefixFinset π U p.1.val = p.2) := by
              ext π
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                Finset.mem_sigma, pairSet]
              constructor
              · intro hlt
                let k : Fin t := ⟨kStarFun π, hlt⟩
                let A := permPrefixFinset π U k.val
                refine ⟨⟨k, A⟩, ⟨Finset.mem_powerset.mpr (permPrefixFinset_subset π U k.val),
                  permPrefixFinset_card π U (le_of_lt (lt_of_lt_of_le hlt ht_le_m)), ?_⟩, rfl, rfl⟩
                rcases hk0 : k.val with _ | k'
                · have hA0 : A = ∅ := by simp [A, hk0, permPrefixFinset]
                  rw [hA0, Finset.union_empty]
                  exact hval.1
                · have hsucc : k' + 1 = kStarFun π := hk0.symm
                  have htrue := firstFalsePrefixLen_true_lt m (bFun π) (show k' < kStarFun π by omega)
                  dsimp [bFun] at htrue
                  rwa [hsucc] at htrue
              · rintro ⟨⟨k, A⟩, _, hk_eq, _⟩
                rw [hk_eq]
                exact k.isLt
            rw [hbi, Finset.card_biUnion]
            intro p₁ _ p₂ _ hpne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro π h1 h2
            rw [Finset.mem_filter] at h1 h2
            apply hpne
            have hk12 : p₁.1 = p₂.1 := Fin.ext (h1.2.1.symm.trans h2.2.1)
            rcases p₁ with ⟨k₁, A₁⟩
            rcases p₂ with ⟨k₂, A₂⟩
            dsimp at hk12 h1 h2
            subst hk12
            exact congrArg (Sigma.mk k₁) (h1.2.2.symm.trans h2.2.2)
          have hterm_eq : ∀ p ∈ pairSet,
              cProb p * killRate p =
                ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  kStarFun π = p.1.val ∧ permPrefixFinset π U p.1.val = p.2)).card : ℚ) / N := by
            intro p hp
            rcases p with ⟨k, A⟩
            rw [Finset.mem_sigma] at hp
            have hA := hp.2
            rw [Finset.mem_filter, Finset.mem_powerset] at hA
            have hk_m : k.val < m := lt_of_lt_of_le k.isLt ht_le_m
            have hmk_pos : (0 : ℚ) < ((m - k.val : ℕ) : ℚ) := by
              have : 0 < m - k.val := by omega
              exact_mod_cast this
            have hprop := prob_prefix_and_kth_mem U A (killSet sys I U A) hk_m hA.1 hA.2.1
              (Finset.filter_subset _ _)
            have hprop_q :
                ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  permPrefixFinset π U k.val = A ∧
                    ∃ hlen : k.val < (permOrderList π U).length,
                      (permOrderList π U)[k.val]'hlen ∈ killSet sys I U A)).card : ℚ) *
                  ((m - k.val : ℕ) : ℚ) =
                ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPrefixFinset π U k.val = A)).card : ℚ) *
                  ((killSet sys I U A).card : ℚ) := by
              exact_mod_cast hprop
            have hcnt_eq :
                (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  kStarFun π = k.val ∧ permPrefixFinset π U k.val = A)).card =
                (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  permPrefixFinset π U k.val = A ∧
                    ∃ hlen : k.val < (permOrderList π U).length,
                      (permOrderList π U)[k.val]'hlen ∈ killSet sys I U A)).card := by
              congr 1
              ext π
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hk_eq, hp_eq⟩
                refine ⟨hp_eq, ?_⟩
                have hlen : k.val < (permOrderList π U).length := by simpa [m] using hk_m
                refine ⟨hlen, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨(mem_permOrderList π U _).mp (List.getElem_mem hlen), ?_⟩, ?_⟩⟩
                · rw [← hp_eq]; exact getElem_notMem_permPrefixFinset π U hk_m
                · have hf := ((firstFalsePrefixLen_eq_iff m (bFun π) (hb_anti π) hk_m).mp hk_eq).2
                  dsimp [bFun] at hf
                  rw [permPrefixFinset_succ π U hk_m, hp_eq] at hf
                  have hun : I ∪ insert ((permOrderList π U)[k.val]'hlen) A =
                      insert ((permOrderList π U)[k.val]'hlen) (I ∪ A) := by
                    ext z; simp [Finset.mem_union, Finset.mem_insert]
                  rw [hun] at hf
                  simp [hf]
              · rintro ⟨hp_eq, hlen, hk_mem⟩
                rw [killSet, Finset.mem_filter, Finset.mem_sdiff, Bool.not_eq_true'] at hk_mem
                refine ⟨(firstFalsePrefixLen_eq_iff m (bFun π) (hb_anti π) hk_m).mpr ⟨?_, ?_⟩, hp_eq⟩
                · rcases hk0 : k.val with _ | k'
                  · exact Or.inl rfl
                  · right
                    dsimp [bFun]
                    have heq : k' + 1 = k.val := hk0.symm
                    rw [heq, hp_eq]
                    exact hA.2.2
                · dsimp [bFun]
                  rw [permPrefixFinset_succ π U hk_m, hp_eq]
                  have hun : I ∪ insert ((permOrderList π U)[k.val]'hlen) A =
                      insert ((permOrderList π U)[k.val]'hlen) (I ∪ A) := by
                    ext z; simp [Finset.mem_union, Finset.mem_insert]
                  rw [hun]
                  exact hk_mem.2
            dsimp [cProb, killRate]
            rw [hcnt_eq, div_mul_div_comm, ← hprop_q]
            have hne : N * ((m - k.val : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp
          dsimp [q]
          rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div, ← Nat.cast_sum, hdisj_k]
        have hcomp :
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π)).card : ℚ) +
              ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t)).card : ℚ) = N := by
          have hdisj_f : Disjoint
              (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π))
              (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t)) := by
            rw [Finset.disjoint_left]
            intro π h1 h2
            rw [Finset.mem_filter] at h1 h2
            omega
          have huniv_f :
              Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π) ∪
                Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t) =
              Finset.univ := by
            ext π
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact le_or_gt t (kStarFun π)
          have hcard_nat := Finset.card_union_of_disjoint hdisj_f
          simp only [huniv_f, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard_nat
          dsimp only [N]
          exact_mod_cast hcard_nat.symm
        rw [hq_eq]
        have h1q : 1 - ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t)).card : ℚ) / N =
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π)).card : ℚ) / N := by
          have : (N - (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t)).card) =
              (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π)).card := by linarith
          rw [eq_div_iff (ne_of_gt hN_pos), sub_mul, div_mul_cancel₀ _ (ne_of_gt hN_pos), one_mul]
          exact this
        rw [h1q]
        ring
      have hshort_eq :
          ∑ p ∈ pairSet, cProb p * killRate p * ((killSet sys I U p.2).card : ℚ) =
            N⁻¹ * ∑ p ∈ pairSet,
              ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                kStarFun π = p.1.val ∧ permPrefixFinset π U p.1.val = p.2)).card : ℚ) *
                ((killSet sys I U p.2).card : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases p with ⟨k, A⟩
        rw [Finset.mem_sigma] at hp
        have hA := hp.2
        rw [Finset.mem_filter, Finset.mem_powerset] at hA
        have hk_m : k.val < m := lt_of_lt_of_le k.isLt ht_le_m
        have hmk_pos : (0 : ℚ) < ((m - k.val : ℕ) : ℚ) := by
          have : 0 < m - k.val := by omega
          exact_mod_cast this
        have hprop :
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
              kStarFun π = k.val ∧ permPrefixFinset π U k.val = A)).card : ℚ) *
              ((m - k.val : ℕ) : ℚ) =
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permPrefixFinset π U k.val = A)).card : ℚ) *
              ((killSet sys I U A).card : ℚ) := by
          have h1 := prob_prefix_and_kth_mem U A (killSet sys I U A) hk_m hA.1 hA.2.1
            (Finset.filter_subset _ _)
          have hcnt_eq :
              (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                kStarFun π = k.val ∧ permPrefixFinset π U k.val = A)).card =
              (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                permPrefixFinset π U k.val = A ∧
                  ∃ hlen : k.val < (permOrderList π U).length,
                    (permOrderList π U)[k.val]'hlen ∈ killSet sys I U A)).card := by
            congr 1; ext π
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hk_eq, hp_eq⟩
              refine ⟨hp_eq, ?_⟩
              have hlen : k.val < (permOrderList π U).length := by simpa [m] using hk_m
              refine ⟨hlen, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨(mem_permOrderList π U _).mp (List.getElem_mem hlen), ?_⟩, ?_⟩⟩
              · rw [← hp_eq]; exact getElem_notMem_permPrefixFinset π U hk_m
              · have hf := ((firstFalsePrefixLen_eq_iff m (bFun π) (hb_anti π) hk_m).mp hk_eq).2
                dsimp [bFun] at hf
                rw [permPrefixFinset_succ π U hk_m, hp_eq] at hf
                have hun : I ∪ insert ((permOrderList π U)[k.val]'hlen) A =
                    insert ((permOrderList π U)[k.val]'hlen) (I ∪ A) := by
                  ext z; simp [Finset.mem_union, Finset.mem_insert]
                rw [hun] at hf
                simp [hf]
            · rintro ⟨hp_eq, hlen, hk_mem⟩
              rw [killSet, Finset.mem_filter, Finset.mem_sdiff, Bool.not_eq_true'] at hk_mem
              refine ⟨(firstFalsePrefixLen_eq_iff m (bFun π) (hb_anti π) hk_m).mpr ⟨?_, ?_⟩, hp_eq⟩
              · rcases hk0 : k.val with _ | k'
                · exact Or.inl rfl
                · right; dsimp [bFun]
                  have heq : k' + 1 = k.val := hk0.symm
                  rw [heq, hp_eq]; exact hA.2.2
              · dsimp [bFun]
                rw [permPrefixFinset_succ π U hk_m, hp_eq]
                have hun : I ∪ insert ((permOrderList π U)[k.val]'hlen) A =
                    insert ((permOrderList π U)[k.val]'hlen) (I ∪ A) := by
                  ext z; simp [Finset.mem_union, Finset.mem_insert]
                rw [hun]
                exact hk_mem.2
          rw [hcnt_eq]
          exact_mod_cast h1
        dsimp [cProb, killRate]
        have hne1 : N ≠ 0 := ne_of_gt hN_pos
        have hne2 : ((m - k.val : ℕ) : ℚ) ≠ 0 := ne_of_gt hmk_pos
        calc
          ((Finset.univ.filter (fun π => permPrefixFinset π U k.val = A)).card : ℚ) / N *
              (((killSet sys I U A).card : ℚ) / ((m - k.val : ℕ) : ℚ)) *
              ((killSet sys I U A).card : ℚ)
            = N⁻¹ * ((((Finset.univ.filter (fun π => permPrefixFinset π U k.val = A)).card : ℚ) *
                ((killSet sys I U A).card : ℚ)) / ((m - k.val : ℕ) : ℚ) *
                ((killSet sys I U A).card : ℚ)) := by ring
          _ = N⁻¹ * (((Finset.univ.filter (fun π =>
                kStarFun π = k.val ∧ permPrefixFinset π U k.val = A)).card : ℚ) *
                ((killSet sys I U A).card : ℚ)) := by
              rw [← hprop, mul_div_cancel_right₀ _ hne2]
      rw [hlong, hshort_eq, ← mul_add]
      have hrhs_eq :
          (∑ π : Equiv.Perm (Fin n), (unifDist (Equiv.Perm (Fin n))).p π * progress π) =
            N⁻¹ * ∑ π : Equiv.Perm (Fin n), progress π := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [hfact π]
      rw [hrhs_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hlong_sum :
          (t : ℚ) * ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π)).card : ℚ) ≤
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π), progress π := by
        calc
          (t : ℚ) * ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π)).card : ℚ)
            = ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π), (t : ℚ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π), progress π := by
                refine Finset.sum_le_sum fun π hπ => ?_
                have htle : (t : ℚ) ≤ (kStarFun π : ℚ) := by
                  exact_mod_cast (Finset.mem_filter.mp hπ).2
                exact le_trans htle (hprog_ge_k π)
      have hshort_sum :
          (∑ p ∈ pairSet,
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
              kStarFun π = p.1.val ∧ permPrefixFinset π U p.1.val = p.2)).card : ℚ) *
              ((killSet sys I U p.2).card : ℚ)) ≤
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t), progress π := by
        have hpart_short :
            (∑ p ∈ pairSet,
              ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                kStarFun π = p.1.val ∧ permPrefixFinset π U p.1.val = p.2), progress π) ≤
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t), progress π := by
          have hbi :
              Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t) =
              pairSet.biUnion fun p =>
                Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                  kStarFun π = p.1.val ∧ permPrefixFinset π U p.1.val = p.2) := by
            ext π
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_sigma, pairSet]
            constructor
            · intro hlt
              let k : Fin t := ⟨kStarFun π, hlt⟩
              let A := permPrefixFinset π U k.val
              refine ⟨⟨k, A⟩, ⟨Finset.mem_powerset.mpr (permPrefixFinset_subset π U k.val),
                permPrefixFinset_card π U (le_of_lt (lt_of_lt_of_le hlt ht_le_m)), ?_⟩, rfl, rfl⟩
              rcases hk0 : k.val with _ | k'
              · have hA0 : A = ∅ := by simp [A, hk0, permPrefixFinset]
                rw [hA0, Finset.union_empty]; exact hval.1
              · have hsucc : k' + 1 = kStarFun π := hk0.symm
                have htrue := firstFalsePrefixLen_true_lt m (bFun π) (show k' < kStarFun π by omega)
                dsimp [bFun] at htrue
                rwa [hsucc] at htrue
            · rintro ⟨⟨k, A⟩, _, hk_eq, _⟩
              rw [hk_eq]; exact k.isLt
          rw [hbi, Finset.sum_biUnion]
          intro p₁ _ p₂ _ hpne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro π h1 h2
          rw [Finset.mem_filter] at h1 h2
          apply hpne
          have hk12 : p₁.1 = p₂.1 := Fin.ext (h1.2.1.symm.trans h2.2.1)
          rcases p₁ with ⟨k₁, A₁⟩
          rcases p₂ with ⟨k₂, A₂⟩
          dsimp at hk12 h1 h2
          subst hk12
          exact congrArg (Sigma.mk k₁) (h1.2.2.symm.trans h2.2.2)
        refine le_trans (Finset.sum_le_sum fun p hp => ?_) hpart_short
        rcases p with ⟨k, A⟩
        calc
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
            kStarFun π = k.val ∧ permPrefixFinset π U k.val = A)).card : ℚ) *
              ((killSet sys I U A).card : ℚ)
            = ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                kStarFun π = k.val ∧ permPrefixFinset π U k.val = A),
                ((killSet sys I U A).card : ℚ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
                kStarFun π = k.val ∧ permPrefixFinset π U k.val = A), progress π := by
                refine Finset.sum_le_sum fun π hπ => ?_
                rw [Finset.mem_filter] at hπ
                rw [← hπ.2.2]
                exact hprog_ge_kill π k.isLt hπ.2.1
      have hpart_all :
          (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π), progress π) +
            (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t), progress π) =
          ∑ π : Equiv.Perm (Fin n), progress π := by
        have hdisj_f : Disjoint
            (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π))
            (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t)) := by
          rw [Finset.disjoint_left]; intro π h1 h2
          rw [Finset.mem_filter] at h1 h2; omega
        have huniv_f :
            Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ kStarFun π) ∪
              Finset.univ.filter (fun π : Equiv.Perm (Fin n) => kStarFun π < t) = Finset.univ := by
          ext π
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact le_or_gt t (kStarFun π)
        rw [← Finset.sum_union hdisj_f, huniv_f]
      linarith
    have hcs :
        q ^ 2 ≤ (t : ℚ) * ∑ p ∈ pairSet, cProb p * (killRate p) ^ 2 := by
      -- Purely rational weighted Cauchy-Schwarz: multiply `∑ cProb * x^2` by `∑ cProb`:
      -- `0 ≤ ∑ p, ∑ p', cProb p * cProb p' * (killRate p - killRate p')^2`
      have hnn : 0 ≤ ∑ p ∈ pairSet, ∑ p' ∈ pairSet,
          cProb p * cProb p' * (killRate p - killRate p') ^ 2 := by
        refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun p' _ => ?_
        exact mul_nonneg (mul_nonneg (hcProb_nonneg p) (hcProb_nonneg p')) (sq_nonneg _)
      have hexp :
          (∑ p ∈ pairSet, ∑ p' ∈ pairSet,
            cProb p * cProb p' * (killRate p - killRate p') ^ 2) =
          2 * ((∑ p ∈ pairSet, cProb p) * (∑ p ∈ pairSet, cProb p * (killRate p) ^ 2) - q ^ 2) := by
        have h1 : ∀ p ∈ pairSet, ∑ p' ∈ pairSet,
            cProb p * cProb p' * (killRate p - killRate p') ^ 2 =
            cProb p * (killRate p) ^ 2 * (∑ p' ∈ pairSet, cProb p') -
            2 * (cProb p * killRate p) * q +
            cProb p * (∑ p' ∈ pairSet, cProb p' * (killRate p') ^ 2) := by
          intro p _
          have hsub : ∀ p' ∈ pairSet,
              cProb p * cProb p' * (killRate p - killRate p') ^ 2 =
              cProb p * (killRate p) ^ 2 * cProb p' -
              2 * (cProb p * killRate p) * (cProb p' * killRate p') +
              cProb p * (cProb p' * (killRate p') ^ 2) := fun p' _ => by ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp [q]
        ring
      have hcs_w : q ^ 2 ≤ (∑ p ∈ pairSet, cProb p) * (∑ p ∈ pairSet, cProb p * (killRate p) ^ 2) := by
        linarith
      have hsum_sq_nn : 0 ≤ ∑ p ∈ pairSet, cProb p * (killRate p) ^ 2 :=
        Finset.sum_nonneg fun p _ => mul_nonneg (hcProb_nonneg p) (sq_nonneg _)
      exact le_trans hcs_w (mul_le_mul_of_nonneg_right hcProb_sum_le hsum_sq_nn)
    have hkill_sq :
        ((t : ℚ) / 2) * q ^ 2 ≤
          ∑ p ∈ pairSet, cProb p * killRate p * ((killSet sys I U p.2).card : ℚ) := by
      have hmt_ge : (t : ℚ) ^ 2 / 2 ≤ ((m - t : ℕ) : ℚ) := by
        have hnat : t ^ 2 ≤ 2 * (m - t) := by
          have : t * 2 ≤ t * t := Nat.mul_le_mul_left t ht_ge2
          have htsq : t * t = t ^ 2 := (sq t).symm
          omega
        have : ((t ^ 2 : ℕ) : ℚ) ≤ (2 : ℚ) * ((m - t : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      have hterm_ge : ∀ p ∈ pairSet,
          ((t : ℚ) ^ 2 / 2) * (cProb p * (killRate p) ^ 2) ≤
            cProb p * killRate p * ((killSet sys I U p.2).card : ℚ) := by
        intro p hp
        rcases p with ⟨k, A⟩
        have hk_m : k.val < m := lt_of_lt_of_le k.isLt ht_le_m
        have hmk_pos : (0 : ℚ) < ((m - k.val : ℕ) : ℚ) := by
          have : 0 < m - k.val := by omega
          exact_mod_cast this
        have hmk_ge : ((m - t : ℕ) : ℚ) ≤ ((m - k.val : ℕ) : ℚ) := by
          have : m - t ≤ m - k.val := Nat.sub_le_sub_left (le_of_lt k.isLt) m
          exact_mod_cast this
        have hkill_val : ((killSet sys I U A).card : ℚ) =
            ((m - k.val : ℕ) : ℚ) * killRate ⟨k, A⟩ := by
          dsimp [killRate]
          field_simp [ne_of_gt hmk_pos]
        rw [hkill_val]
        have hprod_eq : cProb ⟨k, A⟩ * killRate ⟨k, A⟩ * (((m - k.val : ℕ) : ℚ) * killRate ⟨k, A⟩) =
            ((m - k.val : ℕ) : ℚ) * (cProb ⟨k, A⟩ * (killRate ⟨k, A⟩) ^ 2) := by ring
        rw [hprod_eq]
        exact mul_le_mul_of_nonneg_right (le_trans hmt_ge hmk_ge)
          (mul_nonneg (hcProb_nonneg ⟨k, A⟩) (sq_nonneg _))
      have hsum_step :
          ((t : ℚ) ^ 2 / 2) * ∑ p ∈ pairSet, cProb p * (killRate p) ^ 2 ≤
            ∑ p ∈ pairSet, cProb p * killRate p * ((killSet sys I U p.2).card : ℚ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_ge
      have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
      have h1 : ((t : ℚ) / 2) * q ^ 2 ≤ ((t : ℚ) ^ 2 / 2) * ∑ p ∈ pairSet, cProb p * (killRate p) ^ 2 := by
        have hq' := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℚ) ≤ 1 / 2)
        have h2 : (1 / 2 : ℚ) * q ^ 2 ≤ (1 / 2 : ℚ) * ((t : ℚ) * ∑ p ∈ pairSet, cProb p * (killRate p) ^ 2) := hq'
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt ht_pos)
        linarith
      exact le_trans h1 hsum_step
    have hquad : (t : ℚ) / 2 ≤ (t : ℚ) * (1 - q) + (t : ℚ) / 2 * q ^ 2 := by
      have hq1 := one_sub_add_sq_half_ge q
      have hq2 := mul_le_mul_of_nonneg_left hq1 (by positivity : (0 : ℚ) ≤ (t : ℚ))
      linarith
    have hE_half : (t : ℚ) / 2 ≤ expect (unifDist (Equiv.Perm (Fin n))) progress :=
      le_trans hquad (le_trans (add_le_add_right hkill_sq _) hsplit_expect)
    exact max_le hE_ge1 hE_half

/-- Pure rational harmonic-square-root potential `ψ(m) = ∑_{j < m} 1 / max 1 (Nat.sqrt (j + 1))`. -/
def kuwPotential (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range m, (1 : ℚ) / ((max 1 (Nat.sqrt (j + 1)) : ℕ) : ℚ)

/-- Nonnegativity of `kuwPotential m`. -/
theorem kuwPotential_nonneg (m : ℕ) : 0 ≤ kuwPotential m := by
  unfold kuwPotential
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Pure rational `O(√m)` upper bound `kuwPotential m ≤ 3 * Nat.sqrt m`. -/
theorem kuwPotential_le (m : ℕ) : kuwPotential m ≤ 3 * (Nat.sqrt m : ℚ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [kuwPotential]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let s := Nat.sqrt m
  have hs_pos : 1 ≤ s := Nat.le_sqrt.mpr hm_pos
  have hfib :
      kuwPotential m =
        ∑ k ∈ Finset.Icc 1 s,
          ∑ j ∈ (Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k),
            (1 : ℚ) / ((max 1 (Nat.sqrt (j + 1)) : ℕ) : ℚ) := by
    unfold kuwPotential
    rw [← Finset.sum_biUnion]
    · congr 1
      ext j
      simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro hj
        refine ⟨Nat.sqrt (j + 1), ⟨Nat.le_sqrt.mpr (Nat.succ_pos j), Nat.sqrt_le_sqrt hj⟩,
          hj, rfl⟩
      · rintro ⟨_, _, hj, _⟩
        exact hj
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hfib]
  have hbound : ∀ k ∈ Finset.Icc 1 s,
      (∑ j ∈ (Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k),
        (1 : ℚ) / ((max 1 (Nat.sqrt (j + 1)) : ℕ) : ℚ)) ≤ 3 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub : (Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k) ⊆
        Finset.Ico (k ^ 2 - 1) ((k + 1) ^ 2 - 1) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hsq1 : k ^ 2 ≤ j + 1 := by
        have h := Nat.sqrt_le (j + 1)
        rw [hj.2] at h
        simpa [sq] using h
      have hsq2 : j + 1 < (k + 1) ^ 2 := by
        have h := Nat.lt_succ_sqrt (j + 1)
        rw [hj.2] at h
        simpa [sq] using h
      rw [Finset.mem_Ico]
      omega
    have hcard : ((Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k)).card ≤ 2 * k + 1 := by
      calc
        ((Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k)).card
          ≤ (Finset.Ico (k ^ 2 - 1) ((k + 1) ^ 2 - 1)).card := Finset.card_le_card hsub
        _ = ((k + 1) ^ 2 - 1) - (k ^ 2 - 1) := Nat.card_Ico _ _
        _ = 2 * k + 1 := by
            have hk_sq1 : 1 ≤ k ^ 2 := by nlinarith
            have hk_sq2 : 1 ≤ (k + 1) ^ 2 := by nlinarith
            have hk_le : k ^ 2 - 1 ≤ (k + 1) ^ 2 - 1 := by
              have : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              omega
            zify [hk_le, hk_sq1, hk_sq2]
            ring
    have hsum_eq :
        (∑ j ∈ (Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k),
          (1 : ℚ) / ((max 1 (Nat.sqrt (j + 1)) : ℕ) : ℚ)) =
          (((Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k)).card : ℚ) / (k : ℚ) := by
      calc
        ∑ j ∈ (Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k),
            (1 : ℚ) / ((max 1 (Nat.sqrt (j + 1)) : ℕ) : ℚ)
          = ∑ _j ∈ (Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k), (1 : ℚ) / (k : ℚ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjk := (Finset.mem_filter.mp hj).2
              rw [hjk, max_eq_right hk1]
        _ = (((Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k)).card : ℚ) / (k : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum_eq]
    have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk1
    have hcard_q : (((Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k)).card : ℚ) ≤
        2 * (k : ℚ) + 1 := by exact_mod_cast hcard
    have h3k : 2 * (k : ℚ) + 1 ≤ 3 * (k : ℚ) := by
      have : (1 : ℚ) ≤ k := by exact_mod_cast hk1
      linarith
    exact (div_le_iff₀ hk_pos).mpr (le_trans hcard_q h3k)
  calc
    (∑ k ∈ Finset.Icc 1 s,
        ∑ j ∈ (Finset.range m).filter (fun j => Nat.sqrt (j + 1) = k),
          (1 : ℚ) / ((max 1 (Nat.sqrt (j + 1)) : ℕ) : ℚ))
      ≤ ∑ _k ∈ Finset.Icc 1 s, (3 : ℚ) := Finset.sum_le_sum hbound
    _ = 3 * (s : ℚ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : s + 1 - 1 = s := by omega
        rw [this]
        ring

/-- Potential drop bound: whenever `m' ≤ m`,
`((m - m' : ℕ) : ℚ) / max 1 (Nat.sqrt m) ≤ kuwPotential m - kuwPotential m'`. -/
theorem kuwPotential_diff_ge {m m' : ℕ} (hm : m' ≤ m) :
    ((m - m' : ℕ) : ℚ) / ((max 1 (Nat.sqrt m) : ℕ) : ℚ) ≤ kuwPotential m - kuwPotential m' := by
  unfold kuwPotential
  have hsplit : Finset.range m = Finset.range m' ∪ Finset.Ico m' m := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range m') (Finset.Ico m' m) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Ico] at h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  calc
    ((m - m' : ℕ) : ℚ) / ((max 1 (Nat.sqrt m) : ℕ) : ℚ)
      = ∑ _j ∈ Finset.Ico m' m, (1 : ℚ) / ((max 1 (Nat.sqrt m) : ℕ) : ℚ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ j ∈ Finset.Ico m' m, (1 : ℚ) / ((max 1 (Nat.sqrt (j + 1)) : ℕ) : ℚ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j + 1 ≤ m := (Finset.mem_Ico.mp hj).2
          have hle : max 1 (Nat.sqrt (j + 1)) ≤ max 1 (Nat.sqrt m) :=
            max_le_max_left 1 (Nat.sqrt_le_sqrt hjm)
          have hpos : (0 : ℚ) < ((max 1 (Nat.sqrt (j + 1)) : ℕ) : ℚ) := by positivity
          exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)

/-- Single-step potential drift: when `U.Nonempty`, `E[kuwPotential U'.card] ≤ kuwPotential U.card - 1/2`. -/
private theorem kuw_step_potential_drift {n : ℕ} (sys : IndepSys n) {I U : Finset (Fin n)}
    (hval : IsValidSearchState sys I U) (hU : 1 ≤ U.card) :
    expect (unifDist (Equiv.Perm (Fin n)))
      (fun π => kuwPotential (kuwStepState sys π I U).2.card) ≤
      kuwPotential U.card - (1 / 2 : ℚ) := by
  let D : ℚ := ((max 1 (Nat.sqrt U.card) : ℕ) : ℚ)
  have hD_pos : 0 < D := by positivity
  have hprog := kuw_round_expected_progress sys hval hU
  have hnum : D / 2 ≤ expect (unifDist (Equiv.Perm (Fin n)))
      (fun π => ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ)) := by
    by_cases h1 : Nat.sqrt U.card = 0
    · exfalso; have := Nat.le_sqrt.mpr (by nlinarith : 1 * 1 ≤ U.card); omega
    · have hmax : max 1 (Nat.sqrt U.card) = Nat.sqrt U.card := max_eq_right (Nat.pos_of_ne_zero h1)
      have hD_eq : D / 2 = (Nat.sqrt U.card : ℚ) / 2 := by dsimp [D]; rw [hmax]
      rw [hD_eq]
      exact le_trans (le_max_right _ _) hprog
  have hdiv : (1 / 2 : ℚ) ≤ expect (unifDist (Equiv.Perm (Fin n)))
      (fun π => ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ) / D) := by
    have hE_eq :
        expect (unifDist (Equiv.Perm (Fin n)))
          (fun π => ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ) / D) =
        expect (unifDist (Equiv.Perm (Fin n)))
          (fun π => ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ)) / D := by
      unfold expect
      simp_rw [div_eq_mul_inv]
      have hcomm : ∀ π : Equiv.Perm (Fin n),
          (unifDist (Equiv.Perm (Fin n))).p π *
            (((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ) * D⁻¹) =
          D⁻¹ * ((unifDist (Equiv.Perm (Fin n))).p π *
            ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ)) := fun _ => by ring
      calc
        ∑ π : Equiv.Perm (Fin n),
            (unifDist (Equiv.Perm (Fin n))).p π *
              (((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ) * D⁻¹)
          = ∑ π : Equiv.Perm (Fin n),
              D⁻¹ * ((unifDist (Equiv.Perm (Fin n))).p π *
                ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ)) :=
              Finset.sum_congr rfl fun π _ => hcomm π
        _ = D⁻¹ * ∑ π : Equiv.Perm (Fin n),
              (unifDist (Equiv.Perm (Fin n))).p π *
                ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ) := (Finset.mul_sum _ _ _).symm
        _ = (∑ π : Equiv.Perm (Fin n),
              (unifDist (Equiv.Perm (Fin n))).p π *
                ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ)) * D⁻¹ := mul_comm _ _
    rw [hE_eq]
    exact (le_div_iff₀ hD_pos).mpr (by linarith)
  have hdiff : expect (unifDist (Equiv.Perm (Fin n)))
      (fun π => ((U.card - (kuwStepState sys π I U).2.card : ℕ) : ℚ) / D) ≤
      kuwPotential U.card - expect (unifDist (Equiv.Perm (Fin n)))
        (fun π => kuwPotential (kuwStepState sys π I U).2.card) := by
    have hsub_eq :
        kuwPotential U.card - expect (unifDist (Equiv.Perm (Fin n)))
          (fun π => kuwPotential (kuwStepState sys π I U).2.card) =
        expect (unifDist (Equiv.Perm (Fin n)))
          (fun π => kuwPotential U.card - kuwPotential (kuwStepState sys π I U).2.card) := by
      symm
      unfold expect
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (unifDist _).sum_one, one_mul]
    rw [hsub_eq]
    unfold expect
    refine Finset.sum_le_sum fun π _ => ?_
    have hsub := (kuwStepState_spec sys π hval).2.2.1
    exact mul_le_mul_of_nonneg_left (kuwPotential_diff_ge (Finset.card_le_card hsub))
      ((unifDist _).nonneg π)
  linarith

/-- Telescoping bound across `S` phases: for any valid starting state `(I, U)`,
`(1 / 2) * S * Pr[(kuwRunStates sys S πs I U).2.Nonempty] ≤ kuwPotential U.card`. -/
private theorem kuwRunStates_nonempty_prob_le {n : ℕ} (sys : IndepSys n) :
    ∀ (S : ℕ) (I U : Finset (Fin n)), IsValidSearchState sys I U →
      (S : ℚ) / 2 *
        probEvent (unifDist (Fin S → Equiv.Perm (Fin n)))
          (fun πs => decide (kuwRunStates sys S πs I U).2.Nonempty) +
        expect (unifDist (Fin S → Equiv.Perm (Fin n)))
          (fun πs => kuwPotential (kuwRunStates sys S πs I U).2.card) ≤
        kuwPotential U.card := by
  intro S
  induction S with
  | zero =>
      intro I U _
      simp [kuwRunStates, expect]
  | succ S ih =>
      intro I U hval
      let pFinal := probEvent (unifDist (Fin (S + 1) → Equiv.Perm (Fin n)))
        (fun πs => decide (kuwRunStates sys (S + 1) πs I U).2.Nonempty)
      by_cases hU0 : U.card = 0
      · have hUempty : U = ∅ := Finset.card_eq_zero.mp hU0
        have hstay : ∀ k : ℕ, ∀ πs : Fin k → Equiv.Perm (Fin n),
            ∀ I₀ : Finset (Fin n), IsValidSearchState sys I₀ ∅ →
              (kuwRunStates sys k πs I₀ ∅).2 = ∅ := by
          intro k
          induction k with
          | zero => intro _ _ _; rfl
          | succ k ihk =>
              intro πs I₀ hval0
              have hspec := kuwStepState_spec sys (πs 0) hval0
              have hsub : (kuwStepState sys (πs 0) I₀ ∅).2 = ∅ :=
                Finset.subset_empty.mp hspec.2.2.1
              unfold kuwRunStates
              dsimp only
              rw [hsub]
              exact ihk _ _ (hsub ▸ hspec.1)
        have hzero_p : pFinal = 0 := by
          have hz : ∀ πs : Fin (S + 1) → Equiv.Perm (Fin n),
              decide (kuwRunStates sys (S + 1) πs I U).2.Nonempty = false := by
            intro πs
            rw [hUempty, hstay (S + 1) πs I (hUempty ▸ hval)]
            simp
          simp [pFinal, probEvent, hz]
        have hzero_E : expect (unifDist (Fin (S + 1) → Equiv.Perm (Fin n)))
            (fun πs => kuwPotential (kuwRunStates sys (S + 1) πs I U).2.card) = 0 := by
          have hz : ∀ πs : Fin (S + 1) → Equiv.Perm (Fin n),
              kuwPotential (kuwRunStates sys (S + 1) πs I U).2.card = 0 := by
            intro πs
            rw [hUempty, hstay (S + 1) πs I (hUempty ▸ hval)]
            simp [kuwPotential]
          simp [expect, hz]
        rw [show probEvent (unifDist (Fin (S + 1) → Equiv.Perm (Fin n)))
            (fun πs => decide (kuwRunStates sys (S + 1) πs I U).2.Nonempty) = pFinal from rfl,
          hzero_p, hzero_E]
        simp [hUempty, kuwPotential]
      · have hU1 : 1 ≤ U.card := Nat.pos_of_ne_zero hU0
        have hcons : ∀ (π : Equiv.Perm (Fin n)) (πs : Fin S → Equiv.Perm (Fin n)),
            kuwRunStates sys (S + 1) (Fin.cons π πs) I U =
              kuwRunStates sys S πs (kuwStepState sys π I U).1 (kuwStepState sys π I U).2 := by
          intro π πs
          rw [kuwRunStates_succ]
          rfl
        have hE_split :
            expect (unifDist (Fin (S + 1) → Equiv.Perm (Fin n)))
              (fun πs => kuwPotential (kuwRunStates sys (S + 1) πs I U).2.card) =
            expect (unifDist (Equiv.Perm (Fin n))) fun π =>
              expect (unifDist (Fin S → Equiv.Perm (Fin n))) fun πs =>
                kuwPotential (kuwRunStates sys S πs (kuwStepState sys π I U).1
                  (kuwStepState sys π I U).2).2.card := by
          rw [expect_fin_succ_perm]
          simp_rw [hcons]
        have hp_split :
            pFinal =
              expect (unifDist (Equiv.Perm (Fin n))) fun π =>
                probEvent (unifDist (Fin S → Equiv.Perm (Fin n))) fun πs =>
                  decide (kuwRunStates sys S πs (kuwStepState sys π I U).1
                    (kuwStepState sys π I U).2).2.Nonempty := by
          have hp_as_exp :
              pFinal =
                expect (unifDist (Fin (S + 1) → Equiv.Perm (Fin n)))
                  (fun πs => if decide (kuwRunStates sys (S + 1) πs I U).2.Nonempty = true then 1 else 0) := by
            unfold pFinal probEvent expect
            refine Finset.sum_congr rfl fun πs _ => ?_
            dsimp only
            split_ifs <;> ring
          rw [hp_as_exp, expect_fin_succ_perm]
          refine Finset.sum_congr rfl fun π _ => ?_
          congr 1
          unfold expect probEvent
          refine Finset.sum_congr rfl fun πs _ => ?_
          dsimp only
          rw [hcons π πs]
          split_ifs <;> ring
        have hih_sum :
            ((S : ℚ) / 2) * pFinal +
              expect (unifDist (Fin (S + 1) → Equiv.Perm (Fin n)))
                (fun πs => kuwPotential (kuwRunStates sys (S + 1) πs I U).2.card) ≤
            expect (unifDist (Equiv.Perm (Fin n)))
              (fun π => kuwPotential (kuwStepState sys π I U).2.card) := by
          rw [hp_split, hE_split]
          let pStep : Equiv.Perm (Fin n) → ℚ := fun π =>
            probEvent (unifDist (Fin S → Equiv.Perm (Fin n))) fun πs =>
              decide (kuwRunStates sys S πs (kuwStepState sys π I U).1
                (kuwStepState sys π I U).2).2.Nonempty
          let eStep : Equiv.Perm (Fin n) → ℚ := fun π =>
            expect (unifDist (Fin S → Equiv.Perm (Fin n))) fun πs =>
              kuwPotential (kuwRunStates sys S πs (kuwStepState sys π I U).1
                (kuwStepState sys π I U).2).2.card
          have hlin :
              ((S : ℚ) / 2) * expect (unifDist (Equiv.Perm (Fin n))) pStep +
                expect (unifDist (Equiv.Perm (Fin n))) eStep =
              expect (unifDist (Equiv.Perm (Fin n))) fun π => ((S : ℚ) / 2) * pStep π + eStep π := by
            unfold expect
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun π _ => ?_
            ring
          change ((S : ℚ) / 2) * expect (unifDist (Equiv.Perm (Fin n))) pStep +
            expect (unifDist (Equiv.Perm (Fin n))) eStep ≤ _
          rw [hlin]
          unfold expect
          refine Finset.sum_le_sum fun π _ => ?_
          refine mul_le_mul_of_nonneg_left
            (ih _ _ (kuwStepState_spec sys π hval).1) ((unifDist _).nonneg π)
        have hdrift := kuw_step_potential_drift sys hval hU1
        have hp_le1 : pFinal ≤ 1 := probEvent_le_one _ _
        have hstep_arith : (((S + 1 : ℕ) : ℚ) / 2) * pFinal ≤ ((S : ℚ) / 2) * pFinal + 1 / 2 := by
          push_cast
          linarith
        linarith

/-- **KUW88 Theorem 1 (`O(√n)` Randomized Parallel Basis Search):**
For every `n : ℕ` and every independence system `sys : IndepSys n`, `kuwRandSearch n` uses
`2 * (18 * Nat.sqrt n + 1)` rounds and `n` independence queries per round, and outputs a valid
basis of `sys` with exact `ℚ` probability at least `2 / 3`. -/
theorem kuwRandSearch_rounds_bound (n : ℕ) (sys : IndepSys n) :
    (2 : ℚ) / 3 ≤ (kuwRandSearch n).successProb sys := by
  let S := 18 * Nat.sqrt n + 1
  have hvalid : ∀ k (πs : Fin k → Equiv.Perm (Fin n)) (I U : Finset (Fin n)),
      IsValidSearchState sys I U →
        IsValidSearchState sys (kuwRunStates sys k πs I U).1 (kuwRunStates sys k πs I U).2 := by
    intro k
    induction k with
    | zero => intro _ _ _ hv; exact hv
    | succ k ihk =>
        intro πs I U hv
        exact ihk _ _ _ (kuwStepState_spec sys (πs 0) hv).1
  have hcompl :
      (1 : ℚ) - (kuwRandSearch n).successProb sys ≤
        probEvent (unifDist (Fin S → Equiv.Perm (Fin n)))
          (fun πs => decide (kuwRunStates sys S πs ∅ Finset.univ).2.Nonempty) := by
    rw [kuwRandSearch_successProb_eq sys, ← probEvent_compl]
    refine probEvent_mono _ fun πs hnot => ?_
    rw [decide_eq_true_eq]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hv := hvalid S πs ∅ Finset.univ (isValidSearchState_init sys)
    rw [hemp] at hv
    have hbas := IsValidSearchState.isBasis_of_empty hv
    have htrue : isBasisBool sys (kuwRunStates sys S πs ∅ Finset.univ).1 = true :=
      (isBasisBool_eq_true_iff sys _).mpr hbas
    rw [htrue] at hnot
    simp at hnot
  have htail :
      probEvent (unifDist (Fin S → Equiv.Perm (Fin n)))
        (fun πs => decide (kuwRunStates sys S πs ∅ Finset.univ).2.Nonempty) ≤ 1 / 3 := by
    by_cases hn0 : n = 0
    · subst hn0
      have hzero : ∀ πs : Fin S → Equiv.Perm (Fin 0),
          decide (kuwRunStates sys S πs ∅ Finset.univ).2.Nonempty = false := by
        intro πs
        rw [decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty]
        ext x
        exact x.elim0
      unfold probEvent
      have hsum0 : (∑ x : Fin S → Equiv.Perm (Fin 0),
          if decide (kuwRunStates sys S x ∅ Finset.univ).2.Nonempty = true
          then (unifDist (Fin S → Equiv.Perm (Fin 0))).p x else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hzero x]
        simp
      rw [hsum0]
      norm_num
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hsqrt_ge1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn_pos
      have hbound := kuwRunStates_nonempty_prob_le sys S ∅ Finset.univ (isValidSearchState_init sys)
      have hpot := kuwPotential_le n
      have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
      rw [hcard_univ] at hbound
      have hEnn : 0 ≤ expect (unifDist (Fin S → Equiv.Perm (Fin n)))
          (fun πs => kuwPotential (kuwRunStates sys S πs ∅ Finset.univ).2.card) := by
        unfold expect
        exact Finset.sum_nonneg fun πs _ =>
          mul_nonneg ((unifDist _).nonneg πs) (kuwPotential_nonneg _)
      have hS_ge : 3 * (3 * (Nat.sqrt n : ℚ)) ≤ (S : ℚ) / 2 := by
        have hs1 : (1 : ℚ) ≤ Nat.sqrt n := by exact_mod_cast hsqrt_ge1
        dsimp [S]
        push_cast
        linarith
      have hprob_nn : 0 ≤ probEvent (unifDist (Fin S → Equiv.Perm (Fin n)))
          (fun πs => decide (kuwRunStates sys S πs ∅ Finset.univ).2.Nonempty) :=
        probEvent_nonneg _ _
      have hmul3 : 3 * (3 * (Nat.sqrt n : ℚ)) *
          probEvent (unifDist (Fin S → Equiv.Perm (Fin n)))
            (fun πs => decide (kuwRunStates sys S πs ∅ Finset.univ).2.Nonempty) ≤
          3 * (Nat.sqrt n : ℚ) := by
        calc
          3 * (3 * (Nat.sqrt n : ℚ)) * _
            ≤ ((S : ℚ) / 2) * _ := mul_le_mul_of_nonneg_right hS_ge hprob_nn
          _ ≤ kuwPotential n := by linarith
          _ ≤ 3 * (Nat.sqrt n : ℚ) := hpot
      have hpos3 : (0 : ℚ) < 3 * (Nat.sqrt n : ℚ) := by
        have : (1 : ℚ) ≤ Nat.sqrt n := by exact_mod_cast hsqrt_ge1
        linarith
      nlinarith
  linarith

/-! ## Section 2: One-Round Matroid Rank-Oracle Collapse (`MatroidRankAlg`) -/

/-- A `1`-round parallel `p`-query algorithm with access to a matroid rank oracle
`M.toIndepSys.rk : Finset (Fin n) → ℕ`. -/
structure MatroidRankOneRoundAlg (n p : ℕ) : Type where
  -- The `p` subsets submitted in parallel to the rank oracle.
  queries : Fin p → Finset (Fin n)
  -- Reconstruction of the output basis from the `p` rank answers.
  combine : (Fin p → ℕ) → Finset (Fin n)

/-- Evaluates a `1`-round parallel rank-oracle algorithm against matroid `M`. -/
def MatroidRankOneRoundAlg.eval {n p : ℕ} (alg : MatroidRankOneRoundAlg n p)
    (M : MatroidSys n) : Finset (Fin n) :=
  alg.combine (fun j => M.toIndepSys.rk (alg.queries j))

/-- Canonical `1`-round, `n`-query matroid rank-oracle basis finder reconstructing
`matroidPrefixBasis M` from the `n` prefix ranks `M.rk (finPrefix n (i + 1))`. -/
def kuwMatroidRankOneRoundAlg (n : ℕ) : MatroidRankOneRoundAlg n n where
  queries i := finPrefix n (i.val + 1)
  combine rkAns :=
    Finset.univ.filter (fun i : Fin n =>
      (if h0 : i.val = 0 then 0 else rkAns ⟨i.val - 1, by omega⟩) < rkAns i)

/-- **KUW88 Rank-vs-Independence Oracle Collapse:**
`kuwMatroidRankOneRoundAlg n` evaluates to `matroidPrefixBasis M` on every matroid `M` and
therefore finds a basis of EVERY matroid on `Fin n` in **1 parallel round** using `n` rank
queries (in stark contrast to the `Ω((n / log(2 p n))^{1/3})` independence-oracle lower bound). -/
theorem kuw88_matroid_rank_one_round (n : ℕ) (M : MatroidSys n) :
    (kuwMatroidRankOneRoundAlg n).eval M = matroidPrefixBasis M ∧
    IsBasis M.toIndepSys ((kuwMatroidRankOneRoundAlg n).eval M) := by
  have heq : (kuwMatroidRankOneRoundAlg n).eval M = matroidPrefixBasis M := by
    unfold MatroidRankOneRoundAlg.eval kuwMatroidRankOneRoundAlg matroidPrefixBasis
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi0 : i.val = 0
    · have hpref0 : finPrefix n 0 = ∅ := by ext y; simp
      have hrk0 : M.toIndepSys.rk (finPrefix n 0) = 0 := by
        rw [hpref0]
        exact ((M.toIndepSys.rk_eq_card_iff_indep ∅).mpr M.empty_indep).trans Finset.card_empty
      simp [hi0, hrk0]
    · have hsub1 : i.val - 1 + 1 = i.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)
      simp [hi0, hsub1]
  exact ⟨heq, heq ▸ matroidPrefixBasis_isBasis M⟩

/-! ## Section 3: Bundled KUW88 Separation Package & Small Verified Witnesses -/

/-- Bundled theorem statement unifying all main KUW88 results, counterexamples, and oracle
separations proved across this module stack. -/
structure KUW88ParallelSearchSeparationPackage : Prop where
  -- 1. Counterexample to blind cardinality-threshold rule (`1` round, `n` queries).
  blind_size_counterexample :
    ∀ {n t : ℕ}, t < n → ∀ (sys : IndepSys n),
      (∀ S : Finset (Fin n), S.card ≤ t → sys.indep S = true) →
      (∀ S : Finset (Fin n), t < S.card → sys.indep S = false) →
      (blindThresholdAlg n t).SolvesBasis sys
  -- 2. Counterexample to naive block-or-prefix rule (`1` round, `n^2` pair queries).
  naive_prefix_counterexample :
    ∀ {n m : ℕ}, 0 < n → ∀ (f : Fin n → Fin m) (k : Fin m),
      0 < k.val →
      (∀ j : Fin m, 2 ≤ (Finset.univ.filter (fun x : Fin n => decide (f x = j))).card) →
      (pairDistinguishAlg n).SolvesBasis (naiveUnitOrPrefixSys f k)
  -- 3. Unconditional deterministic `Ω(n / log(2p))` lower bound for LFMIS search.
  det_lfmis_lb :
    ∀ {m p r : ℕ}, r * (Nat.log 2 p + 1) < m →
      ∀ alg : ParQueryAlg (2 * m) p r,
        ∃ σ : Fin m → Bool,
          ¬ IsLexFirstBasis (chainPairIndepSys σ) (alg.eval (chainPairIndepSys σ))
  -- 4. Unconditional randomized `Ω((n / log(2 p n))^{1/3})` partition-matroid lower bound.
  rand_partition_matroid_lb :
    ∀ {n m p r : ℕ}, 2 ≤ m → r + 2 ≤ m →
      2048 * (Nat.log 2 (r * p * m + 2) + 1) * m ^ 3 ≤ n →
      ∀ R : RandParAlg n p r,
        ∃ f : Fin n → Fin m,
          R.successProb (thresholdPartitionMatroid f
            (kuwCapacity (Nat.log 2 (r * p * m + 2) + 1) m)).toIndepSys ≤ (1 / 3 : ℚ)
  -- 5. Unconditional deterministic `Ω((n / log(2 p n))^{1/3})` unordered basis lower bound.
  det_partition_matroid_lb :
    ∀ {n m p r : ℕ}, 2 ≤ m → r + 2 ≤ m →
      2048 * (Nat.log 2 (r * p * m + 2) + 1) * m ^ 3 ≤ n →
      ∀ alg : ParQueryAlg n p r,
        ∃ f : Fin n → Fin m,
          ¬ alg.SolvesBasis (thresholdPartitionMatroid f
            (kuwCapacity (Nat.log 2 (r * p * m + 2) + 1) m)).toIndepSys
  -- 6. Unconditional `O(√n)` randomized basis-search upper bound (`kuwRandSearch`).
  rand_sqrt_ub :
    ∀ (n : ℕ) (sys : IndepSys n), (2 : ℚ) / 3 ≤ (kuwRandSearch n).successProb sys
  -- 7. One-round `n`-query matroid rank-oracle basis collapse.
  matroid_rank_one_round_ub :
    ∀ (n : ℕ) (M : MatroidSys n),
      (kuwMatroidRankOneRoundAlg n).eval M = matroidPrefixBasis M ∧
      IsBasis M.toIndepSys ((kuwMatroidRankOneRoundAlg n).eval M)

/-- **Master KUW88 Parallel Search Separation Theorem:**
combines the `O(√n)` randomized basis-search upper bound, the 1-round matroid rank-oracle
algorithm, the deterministic `Ω(n / log(2p))` LFMIS lower bound, the randomized and
deterministic `Ω((n / log(2 p n))^{1/3})` independence-oracle lower bounds, and the formal
refutations of naive adversary simplifications. -/
theorem kuw88_parallel_search_separation : KUW88ParallelSearchSeparationPackage where
  blind_size_counterexample := @small_threshold_cheat_breaks_blind_size_rule
  naive_prefix_counterexample := @pair_query_breaks_naive_unit_prefix_rule
  det_lfmis_lb := @kuw88_det_lfmis_lower_bound
  rand_partition_matroid_lb := @kuw88_rand_partition_matroid_lower_bound
  det_partition_matroid_lb := @kuw88_det_partition_matroid_lower_bound
  rand_sqrt_ub := kuwRandSearch_rounds_bound
  matroid_rank_one_round_ub := kuw88_matroid_rank_one_round

/-- Concrete `n = 4` kernel-verified witness (zero `native_decide`): uniform rank-`2` matroid
`uniformIndepSys 4 2` is solved in 1 rank round, while any `1`-round, `1`-processor deterministic
LFMIS algorithm fails on some `chainPairIndepSys σ` (`m = 2`, `n = 4`, `p = 1`, `r = 1`). -/
theorem kuw88_small_witness_n4 :
    IsBasis (uniformIndepSys 4 2) (finPrefix 4 2) ∧
    (∀ alg : ParQueryAlg 4 1 1,
      ∃ σ : Fin 2 → Bool, ¬ IsLexFirstBasis (chainPairIndepSys σ) (alg.eval (chainPairIndepSys σ))) := by
  constructor
  · unfold IsBasis uniformIndepSys
    have hcard : (finPrefix 4 2).card = 2 := by
      have heq : finPrefix 4 2 = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext x
        fin_cases x <;> simp [mem_finPrefix]
      rw [heq]
      decide
    refine ⟨by simp [hcard], fun x hx => ?_⟩
    rw [decide_eq_false_iff_not, Finset.card_insert_of_notMem hx, hcard]
    omega
  · intro alg
    exact kuw88_det_lfmis_lower_bound (m := 2) (p := 1) (r := 1) (by simp) alg

/-- Concrete `n = 6` kernel-verified witness (zero `native_decide`):
1. `blindThresholdAlg 6 2` solves the threshold system `S.card ≤ 2` in 1 round;
2. `pairDistinguishAlg 6` breaks `naiveUnitOrPrefixSys` on 3 balanced blocks `{0,1}`, `{2,3}`, `{4,5}`
   with prefix threshold `1` in 1 round;
3. Every 1-round, `p = 2` deterministic LFMIS algorithm fails on `chainPairIndepSys σ` (`m = 3`, `n = 6`). -/
theorem kuw88_small_witness_n6 :
    (blindThresholdAlg 6 2).SolvesBasis (uniformIndepSys 6 2) ∧
    (let f : Fin 6 → Fin 3 := fun x => ⟨x.val / 2, by omega⟩
     (pairDistinguishAlg 6).SolvesBasis (naiveUnitOrPrefixSys f ⟨1, by omega⟩)) ∧
    (∀ alg : ParQueryAlg 6 2 1,
      ∃ σ : Fin 3 → Bool, ¬ IsLexFirstBasis (chainPairIndepSys σ) (alg.eval (chainPairIndepSys σ))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact small_threshold_cheat_breaks_blind_size_rule (by omega) (uniformIndepSys 6 2)
      (fun S hS => by simp [uniformIndepSys, hS])
      (fun S hS => by simp [uniformIndepSys, not_le.mpr hS])
  · intro
    let f : Fin 6 → Fin 3 := fun x => ⟨x.val / 2, by omega⟩
    refine pair_query_breaks_naive_unit_prefix_rule (by omega) f ⟨1, by omega⟩ (by simp) ?_
    intro j
    fin_cases j <;> decide
  · intro alg
    have hlog : 1 * (Nat.log 2 2 + 1) < 3 := by norm_num
    exact kuw88_det_lfmis_lower_bound (m := 3) (p := 2) (r := 1) hlog alg

end PNP.KUW88ParallelSearchTheorem
