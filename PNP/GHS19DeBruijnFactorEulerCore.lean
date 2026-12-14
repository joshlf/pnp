/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Periodic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized de Bruijn Words: Factors, Circuits, and Existence

This module formalizes Section 2 and Section 4 of D. Gabric, Š. Holub, and J. Shallit, *Maximal
state complexity and generalized de Bruijn words*, Information and Computation 284 (2022), article
104689, `doi:10.1016/j.ic.2021.104689` (author version `doi:10.48550/arXiv.1903.05442`).

A word `w` of length `N` over a `k`-letter alphabet is a *generalized de Bruijn word* when its
circular factor complexity is as large as possible at every length: `γ_i(w) = min(k^i, N)` for all
`0 ≤ i ≤ N`. The paper shows that such words exist for every `k ≥ 2` and `N ≥ 1`, by building a
connected Eulerian subgraph with `N` arcs inside a de Bruijn digraph.

## Main Definitions and Theorems

1. **Word counting (`takeCount`, `dropCount`, `conjFinset`, `circFactorCount`,
   `IsGenDeBruijn`):** prefix and suffix counts of a finite uniform-length language, the conjugacy
   class of a word, the circular factor complexity `γ_i`, the universal bound
   `circFactorCount_le_min` (inequality (1) of the paper), and Definition 1.
2. **Proposition 1 (`ghs19_gen_debruijn_iff_two_levels`):** `w` is a generalized de Bruijn word iff
   `γ_r(w) = k^r` and `γ_{r+1}(w) = N` for `r = ⌊log_k N⌋`.
3. **Proposition 8 (`ghs19_gen_debruijn_factor_sum`):** a generalized de Bruijn word has exactly
   `(k^{r+1} - 1)/(k - 1) + N (N - r)` circular factors in total.
4. **Lemma 2 (`ghs19_petersen_two_factor`):** the arcs of a `d`-regular digraph split into `d`
   factors (permutations), proved by `d` applications of Hall's marriage theorem.
5. **Lemma 4 (`ghs19_exists_single_circuit`, `ghs19_connect_eulerian`):** a family of arc-disjoint
   closed walks covering every vertex can be rewired, without changing any in- or out-degree, into
   a single closed trail. Each rewiring step swaps the successors of two visits, which is both the
   classical cycle-joining step at a shared vertex and the crossing-arc exchange of the paper.
6. **Lemma 3 (`ghs19_complete_to_factor`):** every partial factor (in particular every cycle) of
   the de Bruijn digraph extends to a factor.
7. **Theorem 5 (`ghs19_debruijn_connected_eulerian_subgraph`):** for `k ≥ 2`, `n ≥ 1`, and
   `0 < N ≤ k^{n+1}` the de Bruijn digraph of order `n` has a closed trail with `N` distinct arcs
   visiting exactly `min(k^n, N)` vertices.
8. **Corollary 1 (`ghs19_exists_gen_debruijn_word`):** generalized de Bruijn words of every length
   `N ≥ 1` exist over every alphabet with `k ≥ 2` letters.
-/

namespace PNP.GHS19DeBruijnFactorEulerCore

open Finset

/-! ## Section 1: Prefix and Suffix Counts of Uniform-Length Languages -/

section WordCounts

variable {α : Type*} [DecidableEq α]

/-- A finite language is uniform of length `N` when all of its words have length `N`. -/
def IsUniform (L : Finset (List α)) (N : ℕ) : Prop :=
  ∀ w ∈ L, w.length = N

/-- The number `π_i(L)` of distinct length-`i` prefixes of the words of `L`. -/
def takeCount (L : Finset (List α)) (i : ℕ) : ℕ :=
  (L.image (List.take i)).card

/-- The number of distinct words obtained by deleting the first `j` letters of the words of `L`.
For a language that is uniform of length `N` this is the number `σ_{N-j}(L)` of distinct suffixes
of length `N - j`. -/
def dropCount (L : Finset (List α)) (j : ℕ) : ℕ :=
  (L.image (List.drop j)).card

/-- The finite set of all words of length `n` over a finite alphabet. -/
def wordsOfLen (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (Fin n → α)).image List.ofFn

/-- Membership in `wordsOfLen α n` is exactly having length `n`. -/
theorem mem_wordsOfLen [Fintype α] {n : ℕ} {w : List α} :
    w ∈ wordsOfLen α n ↔ w.length = n := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.mp h
    simp
  · rintro rfl
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

/-- There are exactly `k^n` words of length `n` over a `k`-letter alphabet. -/
theorem card_wordsOfLen [Fintype α] (n : ℕ) :
    (wordsOfLen α n).card = Fintype.card α ^ n := by
  rw [wordsOfLen, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ]
  simp

/-- A finite set of words of length `n` has at most `k^n` elements. -/
theorem card_le_pow_of_length_eq [Fintype α] {S : Finset (List α)} {n : ℕ}
    (hS : ∀ w ∈ S, w.length = n) : S.card ≤ Fintype.card α ^ n := by
  rw [← card_wordsOfLen]
  exact Finset.card_le_card fun w hw => mem_wordsOfLen.mpr (hS w hw)

/-- The prefix count never exceeds the number of words. -/
theorem takeCount_le_card (L : Finset (List α)) (i : ℕ) : takeCount L i ≤ L.card :=
  Finset.card_image_le

/-- The suffix count never exceeds the number of words. -/
theorem dropCount_le_card (L : Finset (List α)) (j : ℕ) : dropCount L j ≤ L.card :=
  Finset.card_image_le

/-- Longer prefixes are at least as numerous as shorter ones. -/
theorem takeCount_mono (L : Finset (List α)) {i j : ℕ} (hij : i ≤ j) :
    takeCount L i ≤ takeCount L j := by
  have h : L.image (List.take i) = (L.image (List.take j)).image (List.take i) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun w _ => ?_
    simp [List.take_take, Nat.min_eq_left hij]
  unfold takeCount
  rw [h]
  exact Finset.card_image_le

/-- Deleting more letters can only merge words: the suffix count is antitone in the number of
deleted letters. -/
theorem dropCount_anti (L : Finset (List α)) {i j : ℕ} (hij : i ≤ j) :
    dropCount L j ≤ dropCount L i := by
  have h : L.image (List.drop j) = (L.image (List.drop i)).image (List.drop (j - i)) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun w _ => ?_
    simp only [Function.comp_apply, List.drop_drop]
    congr 1
    omega
  unfold dropCount
  rw [h]
  exact Finset.card_image_le

/-- A uniform language has at most `k^i` prefixes of length `i`. -/
theorem takeCount_le_pow [Fintype α] {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N)
    {i : ℕ} (hi : i ≤ N) : takeCount L i ≤ Fintype.card α ^ i := by
  refine card_le_pow_of_length_eq fun s hs => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
  simp [hL w hw, hi]

/-- A uniform language of length `N` has at most `k^{N-j}` suffixes of length `N - j`. -/
theorem dropCount_le_pow [Fintype α] {L : Finset (List α)} {N : ℕ} (hL : IsUniform L N)
    (j : ℕ) : dropCount L j ≤ Fintype.card α ^ (N - j) := by
  refine card_le_pow_of_length_eq fun s hs => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
  simp [hL w hw]

/-- If every word of length `r` is a prefix of `L`, then every word of each shorter length `i` is
a prefix of `L` as well. -/
theorem takeCount_eq_pow_of_le [Fintype α] [Nonempty α] {L : Finset (List α)} {N : ℕ}
    (hL : IsUniform L N) {r : ℕ} (hr : r ≤ N) (h : takeCount L r = Fintype.card α ^ r)
    {i : ℕ} (hi : i ≤ r) : takeCount L i = Fintype.card α ^ i := by
  have hall : L.image (List.take r) = wordsOfLen α r := by
    refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
      exact mem_wordsOfLen.mpr (by simp [hL w hw, hr])
    · rw [card_wordsOfLen]
      exact h.ge
  refine le_antisymm (takeCount_le_pow hL (hi.trans hr)) ?_
  rw [← card_wordsOfLen]
  refine Finset.card_le_card fun s hs => ?_
  have hslen : s.length = i := mem_wordsOfLen.mp hs
  obtain ⟨a⟩ := ‹Nonempty α›
  have hmem : s ++ List.replicate (r - i) a ∈ L.image (List.take r) := by
    rw [hall]
    exact mem_wordsOfLen.mpr (by simp [hslen]; omega)
  obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hmem
  refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
  have h1 : List.take i (List.take r w) = List.take i w := by
    simp [List.take_take, Nat.min_eq_left hi]
  rw [← h1, hwe, ← hslen]
  simp

/-- If every word of length `r` is a suffix of the uniform language `L`, then every word of each
shorter length `i` is a suffix of `L` as well. -/
theorem dropCount_eq_pow_of_le [Fintype α] [Nonempty α] {L : Finset (List α)} {N : ℕ}
    (hL : IsUniform L N) {r : ℕ} (hr : r ≤ N) (h : dropCount L (N - r) = Fintype.card α ^ r)
    {i : ℕ} (hi : i ≤ r) : dropCount L (N - i) = Fintype.card α ^ i := by
  have hall : L.image (List.drop (N - r)) = wordsOfLen α r := by
    refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hs
      exact mem_wordsOfLen.mpr (by simp [hL w hw]; omega)
    · rw [card_wordsOfLen]
      exact h.ge
  have hle : dropCount L (N - i) ≤ Fintype.card α ^ i := by
    have := dropCount_le_pow hL (N - i)
    rwa [Nat.sub_sub_self (hi.trans hr)] at this
  refine le_antisymm hle ?_
  rw [← card_wordsOfLen]
  refine Finset.card_le_card fun s hs => ?_
  have hslen : s.length = i := mem_wordsOfLen.mp hs
  obtain ⟨a⟩ := ‹Nonempty α›
  have hmem : List.replicate (r - i) a ++ s ∈ L.image (List.drop (N - r)) := by
    rw [hall]
    exact mem_wordsOfLen.mpr (by simp [hslen]; omega)
  obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hmem
  refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
  have h1 : List.drop (r - i) (List.drop (N - r) w) = List.drop (N - i) w := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [← h1, hwe]
  simp

end WordCounts

/-! ## Section 2: Conjugates, Circular Factors, and Generalized de Bruijn Words -/

section GenDeBruijn

variable {α : Type*} [DecidableEq α]

/-- The conjugacy class `C(w)` of a word: the finite set of all its cyclic shifts. -/
def conjFinset (w : List α) : Finset (List α) :=
  w.cyclicPermutations.toFinset

/-- A word belongs to `C(w)` exactly when it is a rotation of `w`. -/
theorem mem_conjFinset {v w : List α} : v ∈ conjFinset w ↔ v ~r w := by
  simp [conjFinset, List.mem_cyclicPermutations_iff]

/-- Every word is one of its own conjugates. -/
theorem self_mem_conjFinset (w : List α) : w ∈ conjFinset w :=
  mem_conjFinset.mpr (List.IsRotated.refl w)

/-- All conjugates of `w` have the length of `w`. -/
theorem conjFinset_uniform (w : List α) : IsUniform (conjFinset w) w.length :=
  fun _ hv => (mem_conjFinset.mp hv).perm.length_eq

/-- A nonempty word of length `N` has at most `N` distinct conjugates. -/
theorem card_conjFinset_le {w : List α} (hw : w ≠ []) : (conjFinset w).card ≤ w.length := by
  have h := List.toFinset_card_le (w.cyclicPermutations)
  rwa [List.length_cyclicPermutations_of_ne_nil w hw] at h

/-- Rotating a word does not change its conjugacy class. -/
theorem conjFinset_rotate (w : List α) (n : ℕ) : conjFinset (w.rotate n) = conjFinset w := by
  ext v
  rw [mem_conjFinset, mem_conjFinset]
  exact ⟨fun h => h.trans (List.IsRotated.symm ⟨n, rfl⟩), fun h => h.trans ⟨n, rfl⟩⟩

/-- The circular factor complexity `γ_i(w)`: the number of distinct length-`i` factors of `w` read
circularly. For `i ≤ |w|` the circular factor starting at position `j` is the length-`i` prefix of
the `j`-th rotation of `w`, so `γ_i(w)` is the number of distinct length-`i` prefixes of the
conjugates of `w`. -/
def circFactorCount (w : List α) (i : ℕ) : ℕ :=
  takeCount (conjFinset w) i

/-- **Definition 1 (generalized de Bruijn word).** A word `w` of length `N` over a `k`-letter
alphabet is a generalized de Bruijn word when `γ_i(w) = min(k^i, N)` for all `0 ≤ i ≤ N`. -/
def IsGenDeBruijn [Fintype α] (w : List α) : Prop :=
  ∀ i ≤ w.length, circFactorCount w i = min (Fintype.card α ^ i) w.length

instance [Fintype α] : DecidablePred (IsGenDeBruijn (α := α)) := fun w =>
  inferInstanceAs
    (Decidable (∀ i ≤ w.length, circFactorCount w i = min (Fintype.card α ^ i) w.length))

/-- Being a generalized de Bruijn word is invariant under cyclic shifts: a rotation has the same
length and the same conjugacy class. -/
theorem isGenDeBruijn_rotate [Fintype α] (w : List α) (n : ℕ) :
    IsGenDeBruijn (w.rotate n) ↔ IsGenDeBruijn w := by
  unfold IsGenDeBruijn circFactorCount
  rw [List.length_rotate, conjFinset_rotate]

/-- **Inequality (1).** Every word satisfies `γ_i(w) ≤ min(k^i, N)` for `0 ≤ i ≤ N`. -/
theorem circFactorCount_le_min [Fintype α] {w : List α} (hw : w ≠ []) {i : ℕ}
    (hi : i ≤ w.length) : circFactorCount w i ≤ min (Fintype.card α ^ i) w.length :=
  le_min (takeCount_le_pow (conjFinset_uniform w) hi)
    ((takeCount_le_card _ _).trans (card_conjFinset_le hw))

/-- **Proposition 1.** A nonempty word `w` of length `N` over an alphabet with `k ≥ 2` letters is
a generalized de Bruijn word iff `γ_r(w) = k^r` and `γ_{r+1}(w) = N`, where `r = ⌊log_k N⌋`. -/
theorem ghs19_gen_debruijn_iff_two_levels [Fintype α] {w : List α} (hw : w ≠ [])
    (hk : 2 ≤ Fintype.card α) :
    IsGenDeBruijn w ↔
      circFactorCount w (Nat.log (Fintype.card α) w.length) =
          Fintype.card α ^ Nat.log (Fintype.card α) w.length ∧
        circFactorCount w (Nat.log (Fintype.card α) w.length + 1) = w.length := by
  have hN : w.length ≠ 0 := fun h => hw (List.length_eq_zero_iff.mp h)
  have hr1 : Fintype.card α ^ Nat.log (Fintype.card α) w.length ≤ w.length :=
    Nat.pow_log_le_self _ hN
  have hr2 : w.length < Fintype.card α ^ (Nat.log (Fintype.card α) w.length + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  have hrN : Nat.log (Fintype.card α) w.length < w.length := Nat.log_lt_self _ hN
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h _ hrN.le, Nat.min_eq_left hr1]
    · rw [h _ hrN, Nat.min_eq_right hr2.le]
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge (Nat.log (Fintype.card α) w.length) i with hlt | hge
    · have hpow : Fintype.card α ^ (Nat.log (Fintype.card α) w.length + 1) ≤
          Fintype.card α ^ i := Nat.pow_le_pow_right (by omega) hlt
      rw [Nat.min_eq_right (hr2.le.trans hpow)]
      refine le_antisymm ((takeCount_le_card _ _).trans (card_conjFinset_le hw)) ?_
      rw [← h2]
      exact takeCount_mono _ hlt
    · have hpow : Fintype.card α ^ i ≤ Fintype.card α ^ Nat.log (Fintype.card α) w.length :=
        Nat.pow_le_pow_right (by omega) hge
      rw [Nat.min_eq_left (hpow.trans hr1)]
      exact takeCount_eq_pow_of_le (conjFinset_uniform w) hrN.le h1 hge

/-- **Proposition 8.** If `w` is a generalized de Bruijn word of length `N` over `k ≥ 2` letters,
then `∑_{0 ≤ i ≤ N} γ_i(w) = (k^{r+1} - 1)/(k - 1) + N (N - r)` with `r = ⌊log_k N⌋`. -/
theorem ghs19_gen_debruijn_factor_sum [Fintype α] {w : List α} (hw : w ≠ [])
    (hk : 2 ≤ Fintype.card α) (h : IsGenDeBruijn w) :
    ∑ i ∈ Finset.range (w.length + 1), circFactorCount w i =
      (Fintype.card α ^ (Nat.log (Fintype.card α) w.length + 1) - 1) / (Fintype.card α - 1) +
        w.length * (w.length - Nat.log (Fintype.card α) w.length) := by
  have hN : w.length ≠ 0 := fun h => hw (List.length_eq_zero_iff.mp h)
  have hr1 : Fintype.card α ^ Nat.log (Fintype.card α) w.length ≤ w.length :=
    Nat.pow_log_le_self _ hN
  have hr2 : w.length < Fintype.card α ^ (Nat.log (Fintype.card α) w.length + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  have hrN : Nat.log (Fintype.card α) w.length < w.length := Nat.log_lt_self _ hN
  have hsplit : w.length + 1 =
      (Nat.log (Fintype.card α) w.length + 1) +
        (w.length - Nat.log (Fintype.card α) w.length) := by omega
  rw [hsplit, Finset.sum_range_add, ← Nat.geomSum_eq hk]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ Nat.log (Fintype.card α) w.length := by
      have := Finset.mem_range.mp hi
      omega
    rw [h i (hi'.trans hrN.le), Nat.min_eq_left]
    exact (Nat.pow_le_pow_right (by omega) hi').trans hr1
  · rw [Finset.sum_congr rfl (g := fun _ => w.length), Finset.sum_const, Finset.card_range,
      smul_eq_mul, Nat.mul_comm]
    intro i hi
    have hi' : i < w.length - Nat.log (Fintype.card α) w.length := Finset.mem_range.mp hi
    rw [h _ (by omega), Nat.min_eq_right]
    exact hr2.le.trans (Nat.pow_le_pow_right (by omega) (by omega))

end GenDeBruijn

/-! ## Section 3: Petersen's 2-Factor Lemma via Hall's Marriage Theorem -/

section Petersen

variable {V : Type*} [DecidableEq V]

/-- A finite digraph (loops allowed) with arc set `E` is `d`-regular when every vertex has exactly
`d` outgoing and exactly `d` incoming arcs. In the paper's terminology, which counts incoming and
outgoing arcs together, such a graph is regular of degree `2d`. -/
def IsRegularDigraph (E : Finset (V × V)) (d : ℕ) : Prop :=
  (∀ x, (E.filter fun e => e.1 = x).card = d) ∧ (∀ y, (E.filter fun e => e.2 = y).card = d)

/-- A factor of the digraph `E` is a permutation `π` of the vertices all of whose arcs `(x, π x)`
belong to `E`: its cycles are vertex-disjoint cycles of the digraph that cover every vertex. -/
def IsFactorOf (E : Finset (V × V)) (π : Equiv.Perm V) : Prop :=
  ∀ x, (x, π x) ∈ E

private theorem card_filter_fst_mem {E : Finset (V × V)} {d : ℕ}
    (h : ∀ x, (E.filter fun e => e.1 = x).card = d) (S : Finset V) :
    (E.filter fun e => e.1 ∈ S).card = S.card * d := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E.filter fun e => e.1 ∈ S) (t := S)
    (fun e he => (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)]
  rw [Finset.sum_congr rfl (g := fun _ => d), Finset.sum_const, smul_eq_mul]
  intro x hx
  rw [← h x, Finset.filter_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨he, _, hex⟩ => ⟨he, hex⟩, fun ⟨he, hex⟩ => ⟨he, hex ▸ hx, hex⟩⟩

private theorem card_filter_snd_mem {E : Finset (V × V)} {d : ℕ}
    (h : ∀ y, (E.filter fun e => e.2 = y).card = d) (T : Finset V) :
    (E.filter fun e => e.2 ∈ T).card = T.card * d := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := E.filter fun e => e.2 ∈ T) (t := T)
    (fun e he => (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)]
  rw [Finset.sum_congr rfl (g := fun _ => d), Finset.sum_const, smul_eq_mul]
  intro y hy
  rw [← h y, Finset.filter_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨he, _, hey⟩ => ⟨he, hey⟩, fun ⟨he, hey⟩ => ⟨he, hey ▸ hy, hey⟩⟩

/-- Every regular digraph of positive degree has a factor. This is Hall's marriage theorem applied
to the out-neighbourhoods: the `(d+1) |S|` arcs leaving a vertex set `S` all enter its
out-neighbourhood `T`, which receives exactly `(d+1) |T|` arcs. -/
theorem exists_factor_of_regular [Fintype V] {E : Finset (V × V)} {d : ℕ} (h : IsRegularDigraph E (d + 1)) :
    ∃ π : Equiv.Perm V, IsFactorOf E π := by
  classical
  let t : V → Finset V := fun x => (E.filter fun e => e.1 = x).image Prod.snd
  have hall : ∀ S : Finset V, S.card ≤ (S.biUnion t).card := by
    intro S
    have h3 : (E.filter fun e => e.1 ∈ S) ⊆ E.filter fun e => e.2 ∈ S.biUnion t := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨he.1, Finset.mem_biUnion.mpr ⟨e.1, he.2,
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he.1, rfl⟩, rfl⟩⟩⟩
    have h4 := Finset.card_le_card h3
    rw [card_filter_fst_mem h.1, card_filter_snd_mem h.2] at h4
    exact Nat.le_of_mul_le_mul_right h4 (Nat.succ_pos d)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun x => ?_⟩
  obtain ⟨e, he, hex⟩ := Finset.mem_image.mp (hft x)
  rw [Finset.mem_filter] at he
  have hexy : e = (x, f x) := Prod.ext he.2 hex
  rw [Equiv.ofBijective_apply, ← hexy]
  exact he.1

/-- **Lemma 2 (Petersen).** The arcs of a `d`-regular digraph can be partitioned into `d` factors:
there are permutations `π_1, …, π_d` whose arcs all lie in `E`, and every arc of `E` belongs to
exactly one of them. -/
theorem ghs19_petersen_two_factor [Fintype V] (E : Finset (V × V)) (d : ℕ) (h : IsRegularDigraph E d) :
    ∃ π : Fin d → Equiv.Perm V,
      (∀ c, IsFactorOf E (π c)) ∧ ∀ e ∈ E, ∃! c, π c e.1 = e.2 := by
  induction d generalizing E with
  | zero =>
    refine ⟨fun c => c.elim0, fun c => c.elim0, fun e he => ?_⟩
    have h0 := h.1 e.1
    rw [Finset.card_eq_zero] at h0
    have hmem : e ∈ E.filter fun e' => e'.1 = e.1 := Finset.mem_filter.mpr ⟨he, rfl⟩
    rw [h0] at hmem
    exact absurd hmem (Finset.notMem_empty e)
  | succ d ih =>
    obtain ⟨π₀, hπ₀⟩ := exists_factor_of_regular h
    have hreg : IsRegularDigraph (E.filter fun e => π₀ e.1 ≠ e.2) d := by
      constructor
      · intro x
        have hEq : ((E.filter fun e => π₀ e.1 ≠ e.2).filter fun e => e.1 = x) =
            (E.filter fun e => e.1 = x).erase (x, π₀ x) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨he, hne⟩, hx⟩
            exact ⟨fun heq => hne (by rw [heq]), he, hx⟩
          · rintro ⟨hne, he, hx⟩
            exact ⟨⟨he, fun heq => hne (Prod.ext hx (by rw [← heq, hx]))⟩, hx⟩
        have hmem : (x, π₀ x) ∈ E.filter fun e => e.1 = x :=
          Finset.mem_filter.mpr ⟨hπ₀ x, rfl⟩
        rw [hEq, Finset.card_erase_of_mem hmem, h.1 x]
        rfl
      · intro y
        have hEq : ((E.filter fun e => π₀ e.1 ≠ e.2).filter fun e => e.2 = y) =
            (E.filter fun e => e.2 = y).erase (π₀.symm y, y) := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨he, hne⟩, hy⟩
            exact ⟨fun heq => hne (by rw [heq]; simp), he, hy⟩
          · rintro ⟨hne, he, hy⟩
            refine ⟨⟨he, fun heq => hne (Prod.ext ?_ hy)⟩, hy⟩
            rw [← hy, ← heq]
            simp
        have hmem : (π₀.symm y, y) ∈ E.filter fun e => e.2 = y := by
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          have := hπ₀ (π₀.symm y)
          rwa [Equiv.apply_symm_apply] at this
        rw [hEq, Finset.card_erase_of_mem hmem, h.2 y]
        rfl
    obtain ⟨π', hπ', huniq⟩ := ih _ hreg
    refine ⟨Fin.cons π₀ π', ?_, ?_⟩
    · intro c
      refine Fin.cases ?_ (fun c' => ?_) c
      · simpa using hπ₀
      · intro x
        simpa using (Finset.mem_filter.mp (hπ' c' x)).1
    · intro e he
      by_cases h0 : π₀ e.1 = e.2
      · refine ⟨0, by simpa using h0, fun c hc => ?_⟩
        rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
        · rfl
        · exfalso
          have hc' : π' c' e.1 = e.2 := by simpa using hc
          have hmem := (Finset.mem_filter.mp (hπ' c' e.1)).2
          exact hmem (by rw [h0, hc'])
      · obtain ⟨c', hc', hc'u⟩ := huniq e (Finset.mem_filter.mpr ⟨he, h0⟩)
        refine ⟨c'.succ, by simpa using hc', fun c hc => ?_⟩
        rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c'', rfl⟩
        · exact absurd (by simpa using hc) h0
        · rw [hc'u c'' (by simpa using hc)]

end Petersen

/-! ## Section 4: Circuit Systems and the Cycle-Merging Lemma -/

section Circuits

variable {V : Type*} {P : Type*}

/-- A *circuit system* on a digraph with adjacency relation `Adj`: a finite type `P` of visits,
the vertex `vtx p` occupied at each visit, and a successor permutation `nxt` such that consecutive
visits are adjacent and distinct visits traverse distinct arcs. The cycles of `nxt` are closed
trails that are pairwise arc-disjoint; the out-degree and in-degree of a vertex `x` in the union of
their arcs both equal the number of visits `p` with `vtx p = x`. -/
structure IsCircuitSystem (Adj : V → V → Prop) (vtx : P → V) (nxt : Equiv.Perm P) : Prop where
  -- Consecutive visits are joined by an arc.
  walk : ∀ p, Adj (vtx p) (vtx (nxt p))
  -- Distinct visits traverse distinct arcs.
  arc_injective : Function.Injective fun p => (vtx p, vtx (nxt p))

variable [Fintype P]

/-- Swapping the successors of two visits lying on different cycles joins the two cycles. -/
theorem sameCycle_mul_swap [DecidableEq P] {σ : Equiv.Perm P} {p q : P} (h : ¬σ.SameCycle p q) :
    (σ * Equiv.swap p q).SameCycle p q := by
  have key : ∀ t : ℕ, (σ * Equiv.swap p q).SameCycle p ((σ ^ (t + 1)) q) := by
    intro t
    induction t with
    | zero => exact ⟨1, by simp⟩
    | succ t ih =>
      have hstep : (σ ^ (t + 1 + 1)) q = σ ((σ ^ (t + 1)) q) := by
        rw [pow_succ' σ (t + 1), Equiv.Perm.mul_apply]
      rw [hstep]
      by_cases hq : (σ ^ (t + 1)) q = q
      · rw [hq]
        exact ⟨1, by simp⟩
      · have hp : (σ ^ (t + 1)) q ≠ p := by
          intro hp
          have hs : σ.SameCycle q ((σ ^ (t + 1)) q) :=
            Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)
          rw [hp] at hs
          exact h hs.symm
        have hσ : σ ((σ ^ (t + 1)) q) = (σ * Equiv.swap p q) ((σ ^ (t + 1)) q) := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp hq]
        rw [hσ]
        exact Equiv.Perm.sameCycle_apply_right.mpr ih
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos σ).ne'
  have hfix : (σ ^ (t + 1)) q = q := by
    rw [← Nat.succ_eq_add_one, ← ht, pow_orderOf_eq_one]
    rfl
  have := key t
  rwa [hfix] at this

/-- Swapping the successors of two visits lying on different cycles keeps every pair of visits
that shared a cycle on a common cycle. -/
theorem sameCycle_mul_swap_of_sameCycle [DecidableEq P] {σ : Equiv.Perm P} {p q : P} (h : ¬σ.SameCycle p q)
    {s t : P} (hst : σ.SameCycle s t) : (σ * Equiv.swap p q).SameCycle s t := by
  have hpq := sameCycle_mul_swap h
  have hstep : ∀ x, (σ * Equiv.swap p q).SameCycle x (σ x) := by
    intro x
    by_cases hxp : x = p
    · have hσ : σ x = (σ * Equiv.swap p q) q := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hxp]
      rw [hσ, hxp]
      exact Equiv.Perm.sameCycle_apply_right.mpr hpq
    · by_cases hxq : x = q
      · have hσ : σ x = (σ * Equiv.swap p q) p := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hxq]
        rw [hσ, hxq]
        exact Equiv.Perm.sameCycle_apply_right.mpr hpq.symm
      · have hσ : σ x = (σ * Equiv.swap p q) x := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxp hxq]
        rw [hσ]
        exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
  have key : ∀ i : ℕ, (σ * Equiv.swap p q).SameCycle s ((σ ^ i) s) := by
    intro i
    induction i with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      rw [pow_succ' σ i, Equiv.Perm.mul_apply]
      exact ih.trans (hstep _)
  obtain ⟨i, -, rfl⟩ := hst.exists_pow_eq'
  exact key i

/-- **Lemma 4 (connecting an Eulerian subgraph), circuit-system form.** Let `Adj` be a digraph
that has an arc leaving every nonempty proper vertex subset and satisfies the exchange property of
line digraphs (`a → c`, `d → b`, `a → b` imply `d → c`). Then every circuit system that visits all
vertices can be rewired, keeping the visits and their vertices (hence all in- and out-degrees)
fixed, into a circuit system with a single cycle.

Each step swaps the successors of two visits on different cycles. If the two visits sit at the
same vertex the arc set is unchanged. Otherwise the cycle through a base visit shares no vertex
with the other cycles; a crossing arc `a → b` out of its vertex set is then not among the current
arcs, and exchanging `a → c`, `d → b` for `a → b`, `d → c` creates two new arcs between the vertex
set and its complement, so that all arcs stay distinct. -/
theorem ghs19_exists_single_circuit [DecidableEq P] [Fintype V] [DecidableEq V]
    {Adj : V → V → Prop}
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ∃ x ∈ U, ∃ y, y ∉ U ∧ Adj x y)
    (hswap : ∀ a b c d, Adj a c → Adj d b → Adj a b → Adj d c)
    (vtx : P → V) (hsurj : Function.Surjective vtx) (nxt : Equiv.Perm P)
    (h : IsCircuitSystem Adj vtx nxt) :
    ∃ nxt' : Equiv.Perm P, IsCircuitSystem Adj vtx nxt' ∧ ∀ p q, nxt'.SameCycle p q := by
  classical
  rcases isEmpty_or_nonempty P with hP | ⟨⟨p₀⟩⟩
  · exact ⟨nxt, h, fun p => isEmptyElim p⟩
  suffices H : ∀ n (nxt : Equiv.Perm P), IsCircuitSystem Adj vtx nxt →
      (Finset.univ.filter fun q => ¬nxt.SameCycle p₀ q).card = n →
      ∃ nxt' : Equiv.Perm P, IsCircuitSystem Adj vtx nxt' ∧ ∀ p q, nxt'.SameCycle p q from
    H _ nxt h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro nxt h hn
    by_cases hall : ∀ q, nxt.SameCycle p₀ q
    · exact ⟨nxt, h, fun p q => (hall p).symm.trans (hall q)⟩
    obtain ⟨q₀, hq₀⟩ := not_forall.mp hall
    obtain ⟨p, q, hp, hq, hA1, hA2, hinj⟩ : ∃ p q, nxt.SameCycle p₀ p ∧ ¬nxt.SameCycle p₀ q ∧
        Adj (vtx p) (vtx (nxt q)) ∧ Adj (vtx q) (vtx (nxt p)) ∧
        Function.Injective fun s => (vtx s, vtx ((nxt * Equiv.swap p q) s)) := by
      by_cases hA : ∃ p q, nxt.SameCycle p₀ p ∧ ¬nxt.SameCycle p₀ q ∧ vtx p = vtx q
      · obtain ⟨p, q, hp, hq, hpq⟩ := hA
        refine ⟨p, q, hp, hq, hpq ▸ h.walk q, hpq ▸ h.walk p, ?_⟩
        have hcomp : (fun s => (vtx s, vtx ((nxt * Equiv.swap p q) s))) =
            (fun s => (vtx s, vtx (nxt s))) ∘ Equiv.swap p q := by
          funext s
          simp only [Function.comp_apply, Equiv.Perm.mul_apply, Prod.mk.injEq, and_true]
          by_cases hsp : s = p
          · rw [hsp, Equiv.swap_apply_left, hpq]
          · by_cases hsq : s = q
            · rw [hsq, Equiv.swap_apply_right, hpq]
            · rw [Equiv.swap_apply_of_ne_of_ne hsp hsq]
        rw [hcomp]
        exact h.arc_injective.comp (Equiv.swap p q).injective
      · have hB : ∀ p q, nxt.SameCycle p₀ p → ¬nxt.SameCycle p₀ q → vtx p ≠ vtx q :=
          fun p q hp hq hpq => hA ⟨p, q, hp, hq, hpq⟩
        let U : Finset V := (Finset.univ.filter fun s => nxt.SameCycle p₀ s).image vtx
        have hU : ∀ s, vtx s ∈ U ↔ nxt.SameCycle p₀ s := by
          intro s
          constructor
          · intro hs
            obtain ⟨p', hp', hp's⟩ := Finset.mem_image.mp hs
            by_contra hns
            exact hB p' s (Finset.mem_filter.mp hp').2 hns hp's
          · intro hs
            exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
        have hUne : U.Nonempty := ⟨vtx p₀, (hU p₀).mpr (Equiv.Perm.SameCycle.refl _ _)⟩
        have hUuniv : U ≠ Finset.univ := fun hu =>
          hq₀ ((hU q₀).mp (hu ▸ Finset.mem_univ _))
        obtain ⟨x, hx, y, hy, hxy⟩ := hcut U hUne hUuniv
        obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hx
        have hp : nxt.SameCycle p₀ p := (Finset.mem_filter.mp hp').2
        obtain ⟨q', rfl⟩ := hsurj y
        have hq' : ¬nxt.SameCycle p₀ q' := fun hc => hy ((hU q').mpr hc)
        have hqq : nxt (nxt.symm q') = q' := Equiv.apply_symm_apply nxt q'
        have hq : ¬nxt.SameCycle p₀ (nxt.symm q') := fun hc =>
          hq' (hqq ▸ Equiv.Perm.sameCycle_apply_right.mpr hc)
        have hA1 : Adj (vtx p) (vtx (nxt (nxt.symm q'))) := by rw [hqq]; exact hxy
        have hA2 : Adj (vtx (nxt.symm q')) (vtx (nxt p)) :=
          hswap _ _ _ _ (h.walk p) (h.walk (nxt.symm q')) hA1
        refine ⟨p, nxt.symm q', hp, hq, hA1, hA2, ?_⟩
        set q := nxt.symm q' with hqdef
        have hUnxt : ∀ s, vtx (nxt s) ∈ U ↔ nxt.SameCycle p₀ s := fun s =>
          (hU (nxt s)).trans Equiv.Perm.sameCycle_apply_right
        have hpq : p ≠ q := fun hpq => hq (hpq ▸ hp)
        have hσp : (nxt * Equiv.swap p q) p = nxt q := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        have hσq : (nxt * Equiv.swap p q) q = nxt p := by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        have hσo : ∀ s, s ≠ p → s ≠ q → (nxt * Equiv.swap p q) s = nxt s := fun s h1 h2 => by
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hyq : vtx (nxt q) ∉ U := fun hc => hq ((hUnxt q).mp hc)
        have hnp : vtx (nxt p) ∈ U := (hUnxt p).mpr hp
        -- a visit whose new arc equals the new arc of `p` is `p` itself
        have keyp : ∀ t, (vtx t, vtx ((nxt * Equiv.swap p q) t)) =
            (vtx p, vtx ((nxt * Equiv.swap p q) p)) → t = p := by
          intro t ht
          by_contra htp
          have h1 : vtx t = vtx p := congrArg Prod.fst ht
          have h2 : vtx ((nxt * Equiv.swap p q) t) = vtx (nxt q) := by
            rw [← hσp]
            exact congrArg Prod.snd ht
          have htc : nxt.SameCycle p₀ t := (hU t).mp (h1 ▸ (hU p).mpr hp)
          have htq : t ≠ q := fun htq => hq (htq ▸ htc)
          rw [hσo t htp htq] at h2
          exact hyq (h2 ▸ (hUnxt t).mpr htc)
        -- a visit whose new arc equals the new arc of `q` is `q` itself
        have keyq : ∀ t, (vtx t, vtx ((nxt * Equiv.swap p q) t)) =
            (vtx q, vtx ((nxt * Equiv.swap p q) q)) → t = q := by
          intro t ht
          by_contra htq
          have h1 : vtx t = vtx q := congrArg Prod.fst ht
          have h2 : vtx ((nxt * Equiv.swap p q) t) = vtx (nxt p) := by
            rw [← hσq]
            exact congrArg Prod.snd ht
          have htc : ¬nxt.SameCycle p₀ t := fun hc => hq ((hU q).mp (h1 ▸ (hU t).mpr hc))
          have htp : t ≠ p := fun htp => htc (htp ▸ hp)
          rw [hσo t htp htq] at h2
          exact htc ((hUnxt t).mp (h2 ▸ hnp))
        intro s t hst
        by_cases hsp : s = p
        · rw [hsp] at hst ⊢
          exact (keyp t hst.symm).symm
        · by_cases hsq : s = q
          · rw [hsq] at hst ⊢
            exact (keyq t hst.symm).symm
          · have htp : t ≠ p := fun htp => hsp (keyp s (htp ▸ hst))
            have htq : t ≠ q := fun htq => hsq (keyq s (htq ▸ hst))
            simp only [hσo s hsp hsq, hσo t htp htq] at hst
            exact h.arc_injective hst
    have hnpq : ¬nxt.SameCycle p q := fun hc => hq (hp.trans hc)
    have hsys : IsCircuitSystem Adj vtx (nxt * Equiv.swap p q) := by
      refine ⟨fun s => ?_, hinj⟩
      by_cases hsp : s = p
      · rw [hsp, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact hA1
      · by_cases hsq : s = q
        · rw [hsq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          exact hA2
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hsp hsq]
          exact h.walk s
    have hlt : (Finset.univ.filter fun s => ¬(nxt * Equiv.swap p q).SameCycle p₀ s).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
      · rw [Finset.mem_filter] at hs ⊢
        exact ⟨hs.1, fun hc => hs.2 (sameCycle_mul_swap_of_sameCycle hnpq hc)⟩
      · have hqmem : q ∈ Finset.univ.filter fun s => ¬nxt.SameCycle p₀ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
        have := (Finset.mem_filter.mp (hsub hqmem)).2
        exact this ((sameCycle_mul_swap_of_sameCycle hnpq hp).trans (sameCycle_mul_swap hnpq))
    exact ih _ hlt _ hsys rfl

/-- A single-cycle circuit system unrolls, from any base visit `p₀`, into a closed trail: the
sequence `u i = vtx (nxt^i p₀)` is periodic with period `|P|`, consecutive terms are adjacent, the
`|P|` arcs of one period are pairwise distinct, and every visit occurs within one period. -/
theorem exists_closed_trail {Adj : V → V → Prop} (vtx : P → V) (nxt : Equiv.Perm P)
    (h : IsCircuitSystem Adj vtx nxt) (hcyc : ∀ p q, nxt.SameCycle p q) (p₀ : P) :
    Function.Periodic (fun i => vtx ((nxt ^ i) p₀)) (Fintype.card P) ∧
      (∀ i, Adj (vtx ((nxt ^ i) p₀)) (vtx ((nxt ^ (i + 1)) p₀))) ∧
      Set.InjOn (fun i => (vtx ((nxt ^ i) p₀), vtx ((nxt ^ (i + 1)) p₀)))
        (Set.Iio (Fintype.card P)) ∧
      ∀ p, ∃ i < Fintype.card P, (nxt ^ i) p₀ = p := by
  have hon : nxt.IsCycleOn (↑(Finset.univ : Finset P) : Set P) := by
    refine ⟨?_, fun x _ y _ => hcyc x y⟩
    rw [Finset.coe_univ]
    exact nxt.bijective.bijOn_univ
  have hsucc : ∀ i, (nxt ^ (i + 1)) p₀ = nxt ((nxt ^ i) p₀) := fun i => by
    rw [pow_succ' nxt i, Equiv.Perm.mul_apply]
  refine ⟨fun i => ?_, fun i => ?_, fun i hi i' hi' hii' => ?_, fun p => ?_⟩
  · show vtx ((nxt ^ (i + Fintype.card P)) p₀) = vtx ((nxt ^ i) p₀)
    rw [pow_add, Equiv.Perm.mul_apply]
    have := hon.pow_card_apply (Finset.mem_univ p₀)
    rw [Finset.card_univ] at this
    rw [this]
  · rw [hsucc]
    exact h.walk _
  · have heq : (nxt ^ i) p₀ = (nxt ^ i') p₀ := by
      apply h.arc_injective
      simpa only [hsucc] using hii'
    have hmod := (hon.pow_apply_eq_pow_apply (Finset.mem_univ p₀)).mp heq
    rw [Finset.card_univ] at hmod
    exact Nat.ModEq.eq_of_lt_of_lt hmod hi hi'
  · have := hon.exists_pow_eq (Finset.mem_univ p₀) (Finset.mem_univ p)
    rwa [Finset.card_univ] at this

/-- The arc set of a closed trail is balanced: every vertex has as many incoming as outgoing arcs.
Together with the trail itself, which joins all of its arcs, this makes the arc set a connected
Eulerian graph in the sense of the paper. -/
theorem closedTrail_balanced [DecidableEq V] {u : ℕ → V} {N : ℕ} (hN : 0 < N)
    (hper : Function.Periodic u N)
    (hinj : Set.InjOn (fun i => (u i, u (i + 1))) (Set.Iio N)) (x : V) :
    (((Finset.range N).image fun i => (u i, u (i + 1))).filter fun e => e.2 = x).card =
      (((Finset.range N).image fun i => (u i, u (i + 1))).filter fun e => e.1 = x).card := by
  have hinj' : Set.InjOn (fun i => (u i, u (i + 1))) (↑(Finset.range N) : Set ℕ) := by
    simpa using hinj
  have h1 : (((Finset.range N).image fun i => (u i, u (i + 1))).filter fun e => e.2 = x) =
      ((Finset.range N).filter fun i => u (i + 1) = x).image fun i => (u i, u (i + 1)) := by
    rw [Finset.filter_image]
  have h2 : (((Finset.range N).image fun i => (u i, u (i + 1))).filter fun e => e.1 = x) =
      ((Finset.range N).filter fun i => u i = x).image fun i => (u i, u (i + 1)) := by
    rw [Finset.filter_image]
  rw [h1, h2,
    Finset.card_image_of_injOn (hinj'.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))),
    Finset.card_image_of_injOn (hinj'.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  refine Finset.card_bij (fun i _ => (i + 1) % N) (fun i hi => ?_) (fun i hi i' hi' h => ?_)
    (fun b hb => ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨Nat.mod_lt _ hN, by rw [hper.map_mod_nat]; exact hi.2⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hi hi'
    have hmod : i ≡ i' [MOD N] := Nat.ModEq.add_right_cancel' 1 h
    exact Nat.ModEq.eq_of_lt_of_lt hmod hi.1 hi'.1
  · rw [Finset.mem_filter, Finset.mem_range] at hb
    have hb' : ((b + (N - 1)) % N + 1) % N = b := by
      rw [Nat.mod_add_mod, show b + (N - 1) + 1 = b + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb.1]
    refine ⟨(b + (N - 1)) % N, ?_, hb'⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hN, ?_⟩
    rw [← hper.map_mod_nat, hb']
    exact hb.2

/-- A balanced digraph, one in which every vertex has as many incoming as outgoing arcs (an
Eulerian graph in the terminology of the paper), decomposes into closed trails: its arcs carry a
successor permutation `σ` such that the head of each arc `e` is the tail of `σ e`. -/
theorem exists_successor_perm [DecidableEq V] (H : Finset (V × V))
    (hbal : ∀ x, (H.filter fun e => e.2 = x).card = (H.filter fun e => e.1 = x).card) :
    ∃ σ : Equiv.Perm H, ∀ e : H, (σ e).1.1 = e.1.2 := by
  classical
  have hsub : ∀ (p : V × V → Prop) [DecidablePred p],
      (Finset.univ.filter fun e : H => p e.1).card = (H.filter p).card := by
    intro p _
    rw [Finset.univ_eq_attach, Finset.filter_attach, Finset.card_map, Finset.card_attach]
  have hcard : ∀ x : V,
      Fintype.card { e : H // e.1.2 = x } = Fintype.card { e : H // e.1.1 = x } := by
    intro x
    rw [Fintype.card_subtype, Fintype.card_subtype, hsub fun e => e.2 = x,
      hsub fun e => e.1 = x, hbal]
  let E : ∀ x : V, { e : H // e.1.2 = x } ≃ { e : H // e.1.1 = x } := fun x =>
    Fintype.equivOfCardEq (hcard x)
  refine ⟨(Equiv.sigmaFiberEquiv fun e : H => e.1.2).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv fun e : H => e.1.1)), fun e => ?_⟩
  exact (E e.1.2 ⟨e, rfl⟩).2

/-- **Lemma 4.** Let `H'` be an Eulerian (balanced) subgraph of a digraph that has an arc leaving
every nonempty proper vertex subset and satisfies the exchange property of line digraphs, such as
a de Bruijn digraph. If every vertex has an outgoing arc in `H'`, then there is a connected
Eulerian subgraph `H` in which every vertex has the same in-degree and the same out-degree as in
`H'`: the sequence `u` is a closed trail traversing every arc of `H` exactly once. In particular
`H` has as many arcs as `H'`. -/
theorem ghs19_connect_eulerian [Fintype V] [DecidableEq V] [Nonempty V] {Adj : V → V → Prop}
    (hcut : ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → ∃ x ∈ U, ∃ y, y ∉ U ∧ Adj x y)
    (hswap : ∀ a b c d, Adj a c → Adj d b → Adj a b → Adj d c)
    (H' : Finset (V × V)) (hsub : ∀ e ∈ H', Adj e.1 e.2)
    (hbal : ∀ x, (H'.filter fun e => e.2 = x).card = (H'.filter fun e => e.1 = x).card)
    (hdeg : ∀ x, ∃ e ∈ H', e.1 = x) :
    ∃ (H : Finset (V × V)) (u : ℕ → V),
      (∀ e ∈ H, Adj e.1 e.2) ∧
      (∀ x, (H.filter fun e => e.1 = x).card = (H'.filter fun e => e.1 = x).card) ∧
      (∀ x, (H.filter fun e => e.2 = x).card = (H'.filter fun e => e.2 = x).card) ∧
      Function.Periodic u H.card ∧
      Set.InjOn (fun i => (u i, u (i + 1))) (Set.Iio H.card) ∧
      H = (Finset.range H.card).image fun i => (u i, u (i + 1)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_successor_perm H' hbal
  let vtx : H' → V := fun e => e.1.1
  have hsys : IsCircuitSystem Adj vtx σ := by
    refine ⟨fun e => ?_, fun e e' h => ?_⟩
    · show Adj e.1.1 (σ e).1.1
      rw [hσ]
      exact hsub e.1 e.2
    · have h' : (e.1.1, (σ e).1.1) = (e'.1.1, (σ e').1.1) := h
      have h1 : e.1.1 = e'.1.1 := (Prod.mk.inj h').1
      have h2 : (σ e).1.1 = (σ e').1.1 := (Prod.mk.inj h').2
      rw [hσ, hσ] at h2
      exact Subtype.ext (Prod.ext h1 h2)
  have hsurj : Function.Surjective vtx := fun x => by
    obtain ⟨e, he, hex⟩ := hdeg x
    exact ⟨⟨e, he⟩, hex⟩
  obtain ⟨nxt', hsys', hcyc⟩ := ghs19_exists_single_circuit hcut hswap vtx hsurj σ hsys
  obtain ⟨x₀⟩ := ‹Nonempty V›
  obtain ⟨p₀, -⟩ := hsurj x₀
  obtain ⟨hperu, -, hinju, hcov⟩ := exists_closed_trail vtx nxt' hsys' hcyc p₀
  have hsucc : ∀ i, (nxt' ^ (i + 1)) p₀ = nxt' ((nxt' ^ i) p₀) := fun i => by
    rw [pow_succ' nxt' i, Equiv.Perm.mul_apply]
  have hHcard : (Finset.univ.image fun p : H' => (vtx p, vtx (nxt' p))).card =
      Fintype.card H' := by
    rw [Finset.card_image_of_injective _ hsys'.arc_injective, Finset.card_univ]
  have hsubtype : ∀ (q : V × V → Prop) [DecidablePred q],
      (Finset.univ.filter fun e : H' => q e.1).card = (H'.filter q).card := by
    intro q _
    rw [Finset.univ_eq_attach, Finset.filter_attach, Finset.card_map, Finset.card_attach]
  have hout : ∀ x, ((Finset.univ.image fun p : H' => (vtx p, vtx (nxt' p))).filter
      fun e => e.1 = x).card = (H'.filter fun e => e.1 = x).card := by
    intro x
    rw [Finset.filter_image, Finset.card_image_of_injective _ hsys'.arc_injective]
    exact hsubtype fun e => e.1 = x
  refine ⟨Finset.univ.image fun p : H' => (vtx p, vtx (nxt' p)),
    fun i => vtx ((nxt' ^ i) p₀), ?_, hout, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp he
    exact hsys'.walk p
  · intro x
    rw [Finset.filter_image, Finset.card_image_of_injective _ hsys'.arc_injective, hbal,
      ← hsubtype fun e => e.1 = x]
    exact Finset.card_bij (fun p _ => nxt' p) (fun p hp => by simpa using hp)
      (fun p _ p' _ h => nxt'.injective h)
      (fun p hp => ⟨nxt'.symm p, by simpa using hp, by simp⟩)
  · rw [hHcard]
    exact hperu
  · rw [hHcard]
    exact hinju
  · rw [hHcard]
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hcov p
      exact ⟨i, hi, by rw [hsucc]⟩
    · rintro ⟨i, -, rfl⟩
      exact ⟨(nxt' ^ i) p₀, by rw [hsucc]⟩

end Circuits

/-! ## Section 5: The de Bruijn Digraph, Lemma 3, and Strong Connectivity -/

section DeBruijn

variable {α : Type*} {d : ℕ}

/-- Adjacency in the de Bruijn digraph of order `d + 1` over the alphabet `α`: there is an arc from
`x` to `y` iff `x = a t` and `y = t b` for letters `a`, `b` and a word `t` of length `d`. -/
def DBAdj (x y : Fin (d + 1) → α) : Prop :=
  Fin.tail x = Fin.init y

instance [DecidableEq α] : DecidableRel (DBAdj (α := α) (d := d)) :=
  fun x y => inferInstanceAs (Decidable (Fin.tail x = Fin.init y))

/-- The exchange property of the de Bruijn digraph: if `a → c`, `e → b`, and `a → b` are arcs, then
so is `e → c`, because all four vertices share the same middle word. -/
theorem dbAdj_exchange (a b c e : Fin (d + 1) → α) (h1 : DBAdj a c) (h2 : DBAdj e b)
    (h3 : DBAdj a b) : DBAdj e c := by
  unfold DBAdj at *
  rw [h2, ← h3, h1]

/-- The vertex reached from `x` after shifting in the first `i` letters of `z`. -/
def shiftVertex (x z : Fin (d + 1) → α) (i : ℕ) : Fin (d + 1) → α :=
  fun t => if h : t.val + i < d + 1 then x ⟨t.val + i, h⟩
    else z ⟨(t.val + i - (d + 1)) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩

/-- Shifting in no letters leaves the vertex unchanged. -/
theorem shiftVertex_zero (x z : Fin (d + 1) → α) : shiftVertex x z 0 = x := by
  funext t
  have h : t.val + 0 < d + 1 := by omega
  simp only [shiftVertex, dite_eq_left h]
  rfl

/-- Shifting in all `d + 1` letters of `z` reaches `z`. -/
theorem shiftVertex_last (x z : Fin (d + 1) → α) : shiftVertex x z (d + 1) = z := by
  funext t
  have h : ¬(t.val + (d + 1) < d + 1) := by omega
  simp only [shiftVertex, dite_eq_right h]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt t.isLt]

/-- Consecutive shifts are joined by an arc of the de Bruijn digraph. -/
theorem dbAdj_shiftVertex (x z : Fin (d + 1) → α) (i : ℕ) :
    DBAdj (shiftVertex x z i) (shiftVertex x z (i + 1)) := by
  funext t
  simp only [Fin.tail, Fin.init, shiftVertex, Fin.val_succ, Fin.val_castSucc]
  by_cases h : t.val + 1 + i < d + 1
  · have h' : t.val + (i + 1) < d + 1 := by omega
    rw [dite_eq_left h, dite_eq_left h']
    congr 1
    ext
    simp only
    omega
  · have h' : ¬(t.val + (i + 1) < d + 1) := by omega
    rw [dite_eq_right h, dite_eq_right h']
    congr 1
    ext
    simp only
    congr 1
    omega

/-- The de Bruijn digraph is strongly connected: every nonempty proper set of vertices has an
outgoing arc. -/
theorem dbAdj_cut [Fintype α] [DecidableEq α] (U : Finset (Fin (d + 1) → α)) (hU : U.Nonempty)
    (hne : U ≠ Finset.univ) : ∃ x ∈ U, ∃ y, y ∉ U ∧ DBAdj x y := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨z, hz⟩ : ∃ z, z ∉ U := by
    by_contra hc
    exact hne (Finset.eq_univ_iff_forall.mpr fun z => not_not.mp fun hz => hc ⟨z, hz⟩)
  by_contra hcon
  have hall : ∀ i, shiftVertex x z i ∈ U := by
    intro i
    induction i with
    | zero => rwa [shiftVertex_zero]
    | succ i ih =>
      by_contra hni
      exact hcon ⟨_, ih, _, hni, dbAdj_shiftVertex x z i⟩
  exact hz (shiftVertex_last x z ▸ hall (d + 1))

/-- The factor of the de Bruijn digraph determined by a family of letter permutations `ρ_t`, one
for each middle word `t`: it sends `a t` to `t ρ_t(a)`. Every factor arises in this way. -/
def letterFactor (ρ : (Fin d → α) → Equiv.Perm α) : Equiv.Perm (Fin (d + 1) → α) where
  toFun x := Fin.snoc (α := fun _ => α) (Fin.tail x) (ρ (Fin.tail x) (x 0))
  invFun y := Fin.cons (α := fun _ => α) ((ρ (Fin.init y)).symm (y (Fin.last d))) (Fin.init y)
  left_inv x := by simp
  right_inv y := by simp

/-- Every arc of `letterFactor ρ` is an arc of the de Bruijn digraph. -/
theorem dbAdj_letterFactor (ρ : (Fin d → α) → Equiv.Perm α) (x : Fin (d + 1) → α) :
    DBAdj x (letterFactor ρ x) := by
  simp [DBAdj, letterFactor]

/-- An injective partial self-map of a finite type extends to a permutation. -/
theorem exists_perm_extend {β : Type*} [Fintype β] [DecidableEq β] (A : Finset β) (g : β → β)
    (hg : Set.InjOn g A) : ∃ ρ : Equiv.Perm β, ∀ a ∈ A, ρ a = g a := by
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (t := (Finset.univ : Finset β))
    (s := A) (f := g) (by simp) (Finset.subset_univ _) hg
  exact ⟨e.trans (Equiv.subtypeUnivEquiv Finset.mem_univ), fun a ha => by simpa using he a ha⟩

/-- **Lemma 3.** Every cycle of the de Bruijn digraph, and more generally every injective partial
map `f` on a vertex set `S` along arcs of the digraph, can be completed to a factor. -/
theorem ghs19_complete_to_factor [Fintype α] [DecidableEq α] (S : Finset (Fin (d + 1) → α))
    (f : (Fin (d + 1) → α) → (Fin (d + 1) → α)) (hinj : Set.InjOn f S)
    (hadj : ∀ x ∈ S, DBAdj x (f x)) :
    ∃ π : Equiv.Perm (Fin (d + 1) → α), (∀ x, DBAdj x (π x)) ∧ ∀ x ∈ S, π x = f x := by
  classical
  have hρ : ∀ t : Fin d → α, ∃ ρ : Equiv.Perm α, ∀ a,
      (Fin.cons a t : Fin (d + 1) → α) ∈ S → ρ a = f (Fin.cons a t) (Fin.last d) := by
    intro t
    obtain ⟨ρ, hρ⟩ := exists_perm_extend
      (Finset.univ.filter fun a => (Fin.cons a t : Fin (d + 1) → α) ∈ S)
      (fun a => f (Fin.cons a t) (Fin.last d)) (by
        intro a ha a' ha' haa'
        have ha1 : (Fin.cons a t : Fin (d + 1) → α) ∈ S := by simpa using ha
        have ha2 : (Fin.cons a' t : Fin (d + 1) → α) ∈ S := by simpa using ha'
        have h1 : t = Fin.init (f (Fin.cons a t)) := by simpa [DBAdj] using hadj _ ha1
        have h2 : t = Fin.init (f (Fin.cons a' t)) := by simpa [DBAdj] using hadj _ ha2
        have hff : f (Fin.cons a t) = f (Fin.cons a' t) := by
          rw [← Fin.snoc_init_self (f (Fin.cons a t)), ← Fin.snoc_init_self (f (Fin.cons a' t)),
            ← h1, ← h2]
          exact congrArg _ haa'
        have hcc := hinj ha1 ha2 hff
        simpa using congrFun hcc 0)
    exact ⟨ρ, fun a ha => hρ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩
  choose ρ hρ using hρ
  refine ⟨letterFactor ρ, dbAdj_letterFactor ρ, fun x hx => ?_⟩
  have hx' : (Fin.cons (x 0) (Fin.tail x) : Fin (d + 1) → α) ∈ S := by rwa [Fin.cons_self_tail]
  have h1 : Fin.tail x = Fin.init (f x) := hadj x hx
  show Fin.snoc (α := fun _ => α) (Fin.tail x) (ρ (Fin.tail x) (x 0)) = f x
  rw [hρ (Fin.tail x) (x 0) hx', Fin.cons_self_tail, h1]
  exact Fin.snoc_init_self _

/-- Removing a factor from the `k`-ary de Bruijn digraph leaves a `(k - 1)`-regular digraph. -/
theorem dbComplement_regular [Fintype α] [DecidableEq α] (π₁ : Equiv.Perm (Fin (d + 1) → α))
    (hπ₁ : ∀ x, DBAdj x (π₁ x)) :
    IsRegularDigraph
      (Finset.univ.filter fun e : (Fin (d + 1) → α) × (Fin (d + 1) → α) =>
        DBAdj e.1 e.2 ∧ π₁ e.1 ≠ e.2) (Fintype.card α - 1) := by
  constructor
  · intro x
    have hEq : ((Finset.univ.filter fun e : (Fin (d + 1) → α) × (Fin (d + 1) → α) =>
        DBAdj e.1 e.2 ∧ π₁ e.1 ≠ e.2).filter fun e => e.1 = x) =
        ((Finset.univ : Finset α).image fun b =>
          (x, (Fin.snoc (α := fun _ => α) (Fin.tail x) b : Fin (d + 1) → α))).erase
          (x, π₁ x) := by
      ext ⟨a, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_image, Prod.mk.injEq, ne_eq, not_and]
      constructor
      · rintro ⟨⟨hadj, hne⟩, rfl⟩
        refine ⟨fun _ h => hne h.symm, y (Fin.last d), rfl, ?_⟩
        have : Fin.tail a = Fin.init y := hadj
        rw [this]
        exact Fin.snoc_init_self y
      · rintro ⟨hne, b, rfl, rfl⟩
        exact ⟨⟨by simp [DBAdj], fun h => hne rfl h.symm⟩, rfl⟩
    have hmem : (x, π₁ x) ∈ (Finset.univ : Finset α).image fun b =>
        (x, (Fin.snoc (α := fun _ => α) (Fin.tail x) b : Fin (d + 1) → α)) := by
      refine Finset.mem_image.mpr ⟨π₁ x (Fin.last d), Finset.mem_univ _, ?_⟩
      have : Fin.tail x = Fin.init (π₁ x) := hπ₁ x
      rw [this, Fin.snoc_init_self]
    rw [hEq, Finset.card_erase_of_mem hmem, Finset.card_image_of_injective, Finset.card_univ]
    intro b b' hbb'
    have := congrFun (Prod.mk.inj hbb').2 (Fin.last d)
    simpa using this
  · intro y
    have hEq : ((Finset.univ.filter fun e : (Fin (d + 1) → α) × (Fin (d + 1) → α) =>
        DBAdj e.1 e.2 ∧ π₁ e.1 ≠ e.2).filter fun e => e.2 = y) =
        ((Finset.univ : Finset α).image fun a =>
          ((Fin.cons (α := fun _ => α) a (Fin.init y) : Fin (d + 1) → α), y)).erase
          (π₁.symm y, y) := by
      ext ⟨x, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_image, Prod.mk.injEq, ne_eq, not_and]
      constructor
      · rintro ⟨⟨hadj, hne⟩, rfl⟩
        refine ⟨fun h _ => hne (by rw [h]; simp), x 0, ?_, rfl⟩
        have : Fin.tail x = Fin.init b := hadj
        rw [← this]
        exact Fin.cons_self_tail x
      · rintro ⟨hne, a, rfl, rfl⟩
        exact ⟨⟨by simp [DBAdj], fun h => hne ((Equiv.eq_symm_apply π₁).mpr h) rfl⟩, rfl⟩
    have hmem : (π₁.symm y, y) ∈ (Finset.univ : Finset α).image fun a =>
        ((Fin.cons (α := fun _ => α) a (Fin.init y) : Fin (d + 1) → α), y) := by
      refine Finset.mem_image.mpr ⟨π₁.symm y 0, Finset.mem_univ _, ?_⟩
      have : Fin.tail (π₁.symm y) = Fin.init (π₁ (π₁.symm y)) := hπ₁ (π₁.symm y)
      rw [Equiv.apply_symm_apply] at this
      rw [← this, Fin.cons_self_tail]
    rw [hEq, Finset.card_erase_of_mem hmem, Finset.card_image_of_injective, Finset.card_univ]
    intro a a' haa'
    have := congrFun (Prod.mk.inj haa').1 0
    simpa using this

end DeBruijn

/-! ## Section 6: Theorem 5 and the Existence of Generalized de Bruijn Words -/

section Existence

variable {α : Type*} {d : ℕ}

/-- The length-`n` factor at position `i` of an infinite sequence `w`. When `w` has period `N`
this is the circular factor of length `n` at position `i` of the circular word `w 0 ⋯ w (N-1)`,
also for `n > N`, where the factor wraps around several times. -/
def seqFactor (w : ℕ → α) (n i : ℕ) : Fin n → α :=
  fun t => w (i + t)

/-- Consecutive length-`(d+1)` factors of a sequence are joined by a de Bruijn arc. -/
theorem dbAdj_seqFactor (w : ℕ → α) (i : ℕ) :
    DBAdj (seqFactor w (d + 1) i) (seqFactor w (d + 1) (i + 1)) := by
  funext t
  simp only [Fin.tail, Fin.init, seqFactor, Fin.val_succ, Fin.val_castSucc]
  congr 1
  omega

/-- The factors of a periodic sequence are periodic in the position. -/
theorem seqFactor_periodic {w : ℕ → α} {N : ℕ} (hw : Function.Periodic w N) (n : ℕ) :
    Function.Periodic (seqFactor w n) N := by
  intro i
  funext t
  simp only [seqFactor]
  rw [show i + N + t = i + t + N by omega]
  exact hw _

/-- Along a walk in the de Bruijn digraph, the `n`-th letter of a vertex is the first letter of
the vertex reached `n` steps later. -/
theorem walk_apply_eq {u : ℕ → Fin (d + 1) → α} (hu : ∀ i, DBAdj (u i) (u (i + 1))) :
    ∀ (n : ℕ) (hn : n < d + 1) (i : ℕ), u i ⟨n, hn⟩ = u (i + n) 0 := by
  intro n
  induction n with
  | zero =>
    intro hn i
    rfl
  | succ n ih =>
    intro hn i
    have h1 : u i ⟨n + 1, hn⟩ = Fin.tail (u i) ⟨n, by omega⟩ := rfl
    have h2 : Fin.init (u (i + 1)) ⟨n, by omega⟩ = u (i + 1) ⟨n, by omega⟩ := rfl
    have h3 : Fin.tail (u i) = Fin.init (u (i + 1)) := hu i
    rw [h1, h3, h2, ih (by omega) (i + 1), show i + (n + 1) = i + 1 + n by omega]

/-- A walk in the de Bruijn digraph is the sequence of length-`(d+1)` factors of the sequence of
its first letters. -/
theorem seqFactor_first_letters {u : ℕ → Fin (d + 1) → α}
    (hu : ∀ i, DBAdj (u i) (u (i + 1))) (i : ℕ) :
    seqFactor (fun j => u j 0) (d + 1) i = u i := by
  funext t
  exact (walk_apply_eq hu t.val t.isLt i).symm

/-- A length-`(d+2)` factor determines the two consecutive length-`(d+1)` factors it contains. -/
theorem seqFactor_succ_inj {w : ℕ → α} {i i' : ℕ}
    (h : seqFactor w (d + 2) i = seqFactor w (d + 2) i') :
    seqFactor w (d + 1) i = seqFactor w (d + 1) i' ∧
      seqFactor w (d + 1) (i + 1) = seqFactor w (d + 1) (i' + 1) := by
  constructor
  · funext t
    exact congrFun h t.castSucc
  · funext t
    have := congrFun h t.succ
    simp only [seqFactor, Fin.val_succ] at this ⊢
    rw [show i + 1 + t.val = i + (t.val + 1) by omega, show i' + 1 + t.val = i' + (t.val + 1) by omega]
    exact this

/-- For `n ≤ N`, the length-`n` prefix of the `i`-th rotation of the word `w 0 ⋯ w (N-1)` is the
factor `seqFactor w n i` of the `N`-periodic sequence `w`. -/
theorem take_rotate_map_range (w : ℕ → α) {N : ℕ} (hw : Function.Periodic w N) {n : ℕ}
    (hn : n ≤ N) (i : ℕ) :
    List.take n (((List.range N).map w).rotate i) = List.ofFn (seqFactor w n i) := by
  apply List.ext_getElem
  · simp [hn]
  · intro t h1 h2
    simp only [List.getElem_take, List.getElem_rotate, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, List.getElem_ofFn, seqFactor]
    rw [hw.map_mod_nat, Nat.add_comm]

/-- The circular factor complexity of the word `w 0 ⋯ w (N-1)` counts the distinct factors
`seqFactor w n i`, `i < N`, of the `N`-periodic sequence `w`. -/
theorem circFactorCount_map_range [DecidableEq α] (w : ℕ → α) {N : ℕ} (hN : 0 < N)
    (hw : Function.Periodic w N) {n : ℕ} (hn : n ≤ N) :
    circFactorCount ((List.range N).map w) n =
      ((Finset.range N).image (seqFactor w n)).card := by
  have hconj : (conjFinset ((List.range N).map w)).image (List.take n) =
      ((Finset.range N).image (seqFactor w n)).image List.ofFn := by
    ext s
    simp only [Finset.mem_image, mem_conjFinset, Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨m, hm⟩ := hv.symm
      refine ⟨_, ⟨m % N, Nat.mod_lt _ hN, rfl⟩, ?_⟩
      rw [← hm, take_rotate_map_range w hw hn, (seqFactor_periodic hw n).map_mod_nat m]
    · rintro ⟨f, ⟨i, _, rfl⟩, rfl⟩
      exact ⟨((List.range N).map w).rotate i, List.IsRotated.symm ⟨i, rfl⟩,
        take_rotate_map_range w hw hn i⟩
  unfold circFactorCount takeCount
  rw [hconj, Finset.card_image_of_injective _ List.ofFn_injective]

variable [Fintype α] [DecidableEq α]

/-- The inductive step of Theorem 5. Given a cycle of length `N'` in the de Bruijn digraph of order
`d + 1` (a periodic sequence whose `N'` length-`(d+1)` factors are distinct) and `1 ≤ j ≤ k - 1`,
there is a closed trail with `j k^{d+1} + N'` distinct arcs through every vertex: complete the
cycle to a factor (Lemma 3), split the complement into `k - 1` factors (Lemma 2), take the cycle
together with `j` of these factors, and merge everything into one circuit (Lemma 4). -/
theorem exists_covering_trail_step {N' j : ℕ} (hN' : 0 < N') (hj : 1 ≤ j)
    (hjk : j ≤ Fintype.card α - 1) (w' : ℕ → α) (hper : Function.Periodic w' N')
    (hinj : Set.InjOn (seqFactor w' (d + 1)) (Set.Iio N')) :
    ∃ w : ℕ → α, Function.Periodic w (j * Fintype.card α ^ (d + 1) + N') ∧
      Set.InjOn (seqFactor w (d + 2)) (Set.Iio (j * Fintype.card α ^ (d + 1) + N')) ∧
      ∀ x : Fin (d + 1) → α, ∃ i < j * Fintype.card α ^ (d + 1) + N',
        seqFactor w (d + 1) i = x := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N' = M + 1 := ⟨N' - 1, by omega⟩
  have hfacper : ∀ i, seqFactor w' (d + 1) (i % (M + 1)) = seqFactor w' (d + 1) i :=
    (seqFactor_periodic hper (d + 1)).map_mod_nat
  -- the successor map along the cycle
  let f : (Fin (d + 1) → α) → (Fin (d + 1) → α) := fun x =>
    if h : ∃ i, i < M + 1 ∧ seqFactor w' (d + 1) i = x then
      seqFactor w' (d + 1) (h.choose + 1) else x
  have hf : ∀ i, f (seqFactor w' (d + 1) i) = seqFactor w' (d + 1) (i + 1) := by
    intro i
    have hex : ∃ i', i' < M + 1 ∧ seqFactor w' (d + 1) i' = seqFactor w' (d + 1) i :=
      ⟨i % (M + 1), Nat.mod_lt _ (Nat.succ_pos M), hfacper i⟩
    have hch : hex.choose = i % (M + 1) :=
      hinj hex.choose_spec.1 (Nat.mod_lt _ (Nat.succ_pos M))
        (hex.choose_spec.2.trans (hfacper i).symm)
    simp only [f, dite_eq_left hex, hch]
    rw [← hfacper (i % (M + 1) + 1), ← hfacper (i + 1), Nat.mod_add_mod]
  let S : Finset (Fin (d + 1) → α) := (Finset.range (M + 1)).image (seqFactor w' (d + 1))
  have hSmem : ∀ i, seqFactor w' (d + 1) i ∈ S := fun i =>
    Finset.mem_image.mpr ⟨i % (M + 1), Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos M)),
      hfacper i⟩
  have hfinj : Set.InjOn f S := by
    intro x hx x' hx' hxx'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hx'
    rw [hf, hf, ← hfacper (i + 1), ← hfacper (i' + 1)] at hxx'
    have hmod : (i + 1) % (M + 1) = (i' + 1) % (M + 1) :=
      hinj (Nat.mod_lt _ (Nat.succ_pos M)) (Nat.mod_lt _ (Nat.succ_pos M)) hxx'
    have hmod' : i ≡ i' [MOD M + 1] := Nat.ModEq.add_right_cancel' 1 hmod
    rw [Nat.ModEq.eq_of_lt_of_lt hmod' (Finset.mem_range.mp hi) (Finset.mem_range.mp hi')]
  have hfadj : ∀ x ∈ S, DBAdj x (f x) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hf]
    exact dbAdj_seqFactor w' i
  obtain ⟨π₁, hπ₁adj, hπ₁ext⟩ := ghs19_complete_to_factor S f hfinj hfadj
  have hπ₁fac : ∀ i, π₁ (seqFactor w' (d + 1) i) = seqFactor w' (d + 1) (i + 1) := fun i => by
    rw [hπ₁ext _ (hSmem i), hf]
  obtain ⟨π', hπ', huniq⟩ := ghs19_petersen_two_factor _ _ (dbComplement_regular π₁ hπ₁adj)
  have hπ'adj : ∀ c x, DBAdj x (π' c x) := fun c x =>
    ((Finset.mem_filter.mp (hπ' c x)).2).1
  have hπ'ne : ∀ c x, π₁ x ≠ π' c x := fun c x =>
    ((Finset.mem_filter.mp (hπ' c x)).2).2
  have hπ'inj : ∀ x c c', π' c x = π' c' x → c = c' := fun x c c' hcc' =>
    (huniq (x, π' c x) (hπ' c x)).unique rfl hcc'.symm
  -- the circuit system: the cycle together with `j` complementary factors
  let vtx : Fin (M + 1) ⊕ (Fin j × (Fin (d + 1) → α)) → (Fin (d + 1) → α) :=
    Sum.elim (fun i => seqFactor w' (d + 1) i.val) (fun cx => cx.2)
  let nxt : Equiv.Perm (Fin (M + 1) ⊕ (Fin j × (Fin (d + 1) → α))) :=
    Equiv.sumCongr (finRotate (M + 1))
      (Equiv.prodShear (Equiv.refl _) fun c => π' (Fin.castLE hjk c))
  have hrot : ∀ i : Fin (M + 1),
      seqFactor w' (d + 1) (finRotate (M + 1) i).val = seqFactor w' (d + 1) (i.val + 1) := by
    intro i
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, hfacper]
  have hsys : IsCircuitSystem DBAdj vtx nxt := by
    constructor
    · rintro (i | ⟨c, x⟩)
      · show DBAdj (seqFactor w' (d + 1) i.val) (seqFactor w' (d + 1) (finRotate (M + 1) i).val)
        rw [hrot]
        exact dbAdj_seqFactor w' i.val
      · exact hπ'adj _ x
    · rintro (i | ⟨c, x⟩) (i' | ⟨c', x'⟩) hpq
      · have h1 : seqFactor w' (d + 1) i.val = seqFactor w' (d + 1) i'.val :=
          congrArg Prod.fst hpq
        rw [Fin.ext (hinj i.isLt i'.isLt h1)]
      · exfalso
        have h1 : seqFactor w' (d + 1) i.val = x' := congrArg Prod.fst hpq
        have h2 : seqFactor w' (d + 1) (finRotate (M + 1) i).val =
            π' (Fin.castLE hjk c') x' := congrArg Prod.snd hpq
        rw [hrot, ← hπ₁fac, h1] at h2
        exact hπ'ne _ _ h2
      · exfalso
        have h1 : x = seqFactor w' (d + 1) i'.val := congrArg Prod.fst hpq
        have h2 : π' (Fin.castLE hjk c) x =
            seqFactor w' (d + 1) (finRotate (M + 1) i').val := congrArg Prod.snd hpq
        rw [hrot, ← hπ₁fac, ← h1] at h2
        exact hπ'ne _ _ h2.symm
      · have h1 : x = x' := congrArg Prod.fst hpq
        have h2 : π' (Fin.castLE hjk c) x = π' (Fin.castLE hjk c') x' := congrArg Prod.snd hpq
        rw [← h1] at h2
        have h3 := hπ'inj _ _ _ h2
        have h4 : c = c' := Fin.castLE_injective hjk h3
        rw [h1, h4]
  have hsurj : Function.Surjective vtx := fun x => ⟨Sum.inr (⟨0, hj⟩, x), rfl⟩
  obtain ⟨nxt', hsys', hcyc⟩ :=
    ghs19_exists_single_circuit dbAdj_cut dbAdj_exchange vtx hsurj nxt hsys
  have hcard : Fintype.card (Fin (M + 1) ⊕ (Fin j × (Fin (d + 1) → α))) =
      j * Fintype.card α ^ (d + 1) + (M + 1) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun]
    omega
  obtain ⟨hperu, hadju, hinju, hcov⟩ :=
    exists_closed_trail vtx nxt' hsys' hcyc (Sum.inl 0)
  rw [hcard] at hperu hinju hcov
  have hfacu : ∀ i, seqFactor (fun j => vtx ((nxt' ^ j) (Sum.inl 0)) 0) (d + 1) i =
      vtx ((nxt' ^ i) (Sum.inl 0)) := seqFactor_first_letters hadju
  refine ⟨fun i => vtx ((nxt' ^ i) (Sum.inl 0)) 0, fun i => ?_, fun i hi i' hi' hii' => ?_,
    fun x => ?_⟩
  · exact congrFun (hperu i) 0
  · obtain ⟨h1, h2⟩ := seqFactor_succ_inj hii'
    rw [hfacu, hfacu] at h1 h2
    exact hinju hi hi' (Prod.ext h1 h2)
  · obtain ⟨p, rfl⟩ := hsurj x
    obtain ⟨i, hi, hip⟩ := hcov p
    exact ⟨i, hi, by rw [hfacu, hip]⟩

/-- Lempel's theorem in word form: for every `0 < N ≤ k^{d+1}` there is a circular word of length
`N` whose `N` circular factors of length `d + 1` are pairwise distinct. Equivalently, the de Bruijn
digraph of order `d + 1` has a cycle of every length `N ≤ k^{d+1}`. -/
def HasDistinctFactorWords (α : Type*) (d : ℕ) [Fintype α] : Prop :=
  ∀ N, 0 < N → N ≤ Fintype.card α ^ (d + 1) →
    ∃ w : ℕ → α, Function.Periodic w N ∧ Set.InjOn (seqFactor w (d + 1)) (Set.Iio N)

/-- Theorem 5 in word form, assuming cycles of all lengths in the de Bruijn digraph of order
`d + 1`: for every `0 < N ≤ k^{d+2}` there is a circular word of length `N` whose length-`(d+2)`
factors are pairwise distinct, whose length-`(d+1)` factors are pairwise distinct if `N ≤ k^{d+1}`,
and in which every word of length `d + 1` occurs if `k^{d+1} ≤ N`. -/
theorem trail_word_of_distinct_factor_words (hk : 2 ≤ Fintype.card α)
    (hQ : HasDistinctFactorWords α d) (N : ℕ) (hN : 0 < N)
    (hNle : N ≤ Fintype.card α ^ (d + 2)) :
    ∃ w : ℕ → α, Function.Periodic w N ∧ Set.InjOn (seqFactor w (d + 2)) (Set.Iio N) ∧
      (N ≤ Fintype.card α ^ (d + 1) → Set.InjOn (seqFactor w (d + 1)) (Set.Iio N)) ∧
      (Fintype.card α ^ (d + 1) ≤ N → ∀ x : Fin (d + 1) → α, ∃ i < N,
        seqFactor w (d + 1) i = x) := by
  classical
  have hKpos : 0 < Fintype.card α ^ (d + 1) := Nat.pow_pos (by omega)
  rcases Nat.lt_or_ge (Fintype.card α ^ (d + 1)) N with hlt | hle
  · -- `N = j k^{d+1} + N'` with `1 ≤ j ≤ k - 1` and `0 < N' ≤ k^{d+1}`
    obtain ⟨j, R, hjR, hR⟩ : ∃ j R, N - 1 = Fintype.card α ^ (d + 1) * j + R ∧
        R < Fintype.card α ^ (d + 1) :=
      ⟨_, _, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ hKpos⟩
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, Nat.mul_zero] at hjR
        omega
      · exact hpos
    have hj2 : j ≤ Fintype.card α - 1 := by
      have hlt' : Fintype.card α ^ (d + 1) * j < Fintype.card α ^ (d + 1) * Fintype.card α := by
        have : Fintype.card α ^ (d + 2) = Fintype.card α ^ (d + 1) * Fintype.card α :=
          pow_succ _ _
        omega
      have := Nat.lt_of_mul_lt_mul_left hlt'
      omega
    obtain ⟨w', hper', hinj'⟩ := hQ (R + 1) (by omega) (by omega)
    obtain ⟨w, hw1, hw2, hw3⟩ :=
      exists_covering_trail_step (by omega) hj1 hj2 w' hper' hinj'
    have hNeq : j * Fintype.card α ^ (d + 1) + (R + 1) = N := by
      rw [Nat.mul_comm]
      omega
    rw [hNeq] at hw1 hw2 hw3
    exact ⟨w, hw1, hw2, fun h => absurd h (by omega), fun _ => hw3⟩
  · obtain ⟨w, hper, hinj⟩ := hQ N hN hle
    refine ⟨w, hper, fun i hi i' hi' hii' => hinj hi hi' (seqFactor_succ_inj hii').1,
      fun _ => hinj, fun hge x => ?_⟩
    have hNK : N = Fintype.card α ^ (d + 1) := le_antisymm hle hge
    have himg : (Finset.range N).image (seqFactor w (d + 1)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn (by simpa using hinj), Finset.card_range, hNK]
      simp
    have hx : x ∈ (Finset.range N).image (seqFactor w (d + 1)) := himg ▸ Finset.mem_univ x
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
    exact ⟨i, Finset.mem_range.mp hi, hix⟩

/-- Lempel's theorem: the de Bruijn digraph of every order `d + 1` over `k ≥ 2` letters has a cycle
of every length `0 < N ≤ k^{d+1}`. For order `1` take `N` distinct letters; for larger orders a
closed trail with `N` distinct arcs in the digraph of order `d + 1` is a cycle of length `N` in the
digraph of order `d + 2`. -/
theorem hasDistinctFactorWords (hk : 2 ≤ Fintype.card α) (d : ℕ) :
    HasDistinctFactorWords α d := by
  induction d with
  | zero =>
    intro N hN hNle
    rw [pow_one] at hNle
    obtain ⟨ι⟩ : Nonempty (Fin N ↪ α) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hNle)
    refine ⟨fun i => ι ⟨i % N, Nat.mod_lt _ hN⟩, fun i => ?_, fun i hi i' hi' hii' => ?_⟩
    · show ι ⟨(i + N) % N, _⟩ = ι ⟨i % N, _⟩
      congr 2
      exact Nat.add_mod_right i N
    · have h0 := congrFun hii' 0
      simp only [seqFactor, Fin.val_zero, Nat.add_zero] at h0
      have h1 := Fin.mk.inj (ι.injective h0)
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h1
  | succ d ih =>
    intro N hN hNle
    obtain ⟨w, hper, hinj, -, -⟩ := trail_word_of_distinct_factor_words hk ih N hN hNle
    exact ⟨w, hper, hinj⟩

/-- **Theorem 5 (word form).** Let `k ≥ 2` and `0 < N ≤ k^{d+2}`. There is a circular word of
length `N` whose length-`(d+2)` circular factors are pairwise distinct, whose length-`(d+1)`
factors are pairwise distinct if `N ≤ k^{d+1}`, and which contains every word of length `d + 1` as
a circular factor if `k^{d+1} ≤ N`. -/
theorem exists_trail_word (hk : 2 ≤ Fintype.card α) (d N : ℕ) (hN : 0 < N)
    (hNle : N ≤ Fintype.card α ^ (d + 2)) :
    ∃ w : ℕ → α, Function.Periodic w N ∧ Set.InjOn (seqFactor w (d + 2)) (Set.Iio N) ∧
      (N ≤ Fintype.card α ^ (d + 1) → Set.InjOn (seqFactor w (d + 1)) (Set.Iio N)) ∧
      (Fintype.card α ^ (d + 1) ≤ N → ∀ x : Fin (d + 1) → α, ∃ i < N,
        seqFactor w (d + 1) i = x) :=
  trail_word_of_distinct_factor_words hk (hasDistinctFactorWords hk d) N hN hNle

/-- **Theorem 5.** Let `k ≥ 2`, `n = d + 1 ≥ 1`, and `0 < N ≤ k^{n+1}`. The de Bruijn digraph of
order `n` contains a closed trail `u 0 → u 1 → ⋯ → u N = u 0` whose `N` arcs are pairwise distinct
and which visits exactly `min(k^n, N)` vertices. Its arc set is a connected Eulerian subgraph with
`N` arcs and `min(k^n, N)` vertices: a cycle if `N ≤ k^n`, and spanning otherwise. -/
theorem ghs19_debruijn_connected_eulerian_subgraph (hk : 2 ≤ Fintype.card α) (d N : ℕ)
    (hN : 0 < N) (hNle : N ≤ Fintype.card α ^ (d + 2)) :
    ∃ u : ℕ → Fin (d + 1) → α, Function.Periodic u N ∧ (∀ i, DBAdj (u i) (u (i + 1))) ∧
      Set.InjOn (fun i => (u i, u (i + 1))) (Set.Iio N) ∧
      ((Finset.range N).image u).card = min (Fintype.card α ^ (d + 1)) N := by
  obtain ⟨w, hper, hinj2, hinj1, hcov⟩ := exists_trail_word hk d N hN hNle
  refine ⟨seqFactor w (d + 1), seqFactor_periodic hper (d + 1), dbAdj_seqFactor w, ?_, ?_⟩
  · intro i hi i' hi' hii'
    apply hinj2 hi hi'
    have h1 : seqFactor w (d + 1) i = seqFactor w (d + 1) i' := congrArg Prod.fst hii'
    have h2 : seqFactor w (d + 1) (i + 1) = seqFactor w (d + 1) (i' + 1) :=
      congrArg Prod.snd hii'
    funext t
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · have := congrFun h2 (Fin.last d)
      simp only [seqFactor, Fin.val_last] at this ⊢
      rw [show i + (d + 1) = i + 1 + d by omega, show i' + (d + 1) = i' + 1 + d by omega]
      exact this
    · exact congrFun h1 t'
  · rcases Nat.le_total N (Fintype.card α ^ (d + 1)) with hle | hge
    · rw [Nat.min_eq_right hle, Finset.card_image_of_injOn (by simpa using hinj1 hle),
        Finset.card_range]
    · have himg : (Finset.range N).image (seqFactor w (d + 1)) = Finset.univ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
        exact hcov hge x
      rw [Nat.min_eq_left hge, himg, Finset.card_univ]
      simp

/-- The word `w 0 ⋯ w (N-1)` read off an `N`-periodic sequence is a generalized de Bruijn word as
soon as the sequence has `k^r` distinct factors of length `r = ⌊log_k N⌋` and `N` distinct factors
of length `r + 1` in one period. -/
theorem isGenDeBruijn_map_range (hk : 2 ≤ Fintype.card α) (w : ℕ → α) {N : ℕ} (hN : 0 < N)
    (hper : Function.Periodic w N) {r : ℕ} (hr : Nat.log (Fintype.card α) N = r)
    (h1 : ((Finset.range N).image (seqFactor w r)).card = Fintype.card α ^ r)
    (h2 : ((Finset.range N).image (seqFactor w (r + 1))).card = N) :
    IsGenDeBruijn ((List.range N).map w) := by
  have hlen : ((List.range N).map w).length = N := by simp
  have hne : (List.range N).map w ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hrN : r < N := hr ▸ Nat.log_lt_self _ (by omega)
  rw [ghs19_gen_debruijn_iff_two_levels hne hk, hlen, hr,
    circFactorCount_map_range w hN hper hrN.le, circFactorCount_map_range w hN hper hrN]
  exact ⟨h1, h2⟩

/-- **Corollary 1.** For all integers `k ≥ 2` and `N ≥ 1` there exists a generalized de Bruijn
word of length `N` over a `k`-letter alphabet. The word is read off a closed trail of Theorem 5 in
the de Bruijn digraph of order `max(1, ⌊log_k N⌋)`; for `N < k` (where `⌊log_k N⌋ = 0`) this is a
cycle through `N` distinct letters in the digraph of order `1`. -/
theorem ghs19_exists_gen_debruijn_word (hk : 2 ≤ Fintype.card α) (N : ℕ) (hN : 1 ≤ N) :
    ∃ w : List α, w.length = N ∧ IsGenDeBruijn w := by
  have hr1 : Fintype.card α ^ Nat.log (Fintype.card α) N ≤ N := Nat.pow_log_le_self _ (by omega)
  have hr2 : N < Fintype.card α ^ (Nat.log (Fintype.card α) N + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  rcases Nat.eq_zero_or_pos (Nat.log (Fintype.card α) N) with h0 | hpos
  · rw [h0] at hr2
    have hle : N ≤ Fintype.card α ^ (0 + 2) :=
      hr2.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨w, hper, -, hinj1, -⟩ := exists_trail_word hk 0 N hN hle
    refine ⟨(List.range N).map w, by simp, isGenDeBruijn_map_range hk w hN hper h0 ?_ ?_⟩
    · rw [pow_zero]
      apply Finset.card_eq_one.mpr
      refine ⟨seqFactor w 0 0, ?_⟩
      ext f
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun _ => funext fun t => t.elim0, fun _ => ⟨0, hN, funext fun t => t.elim0⟩⟩
    · rw [Finset.card_image_of_injOn (by simpa using hinj1 hr2.le), Finset.card_range]
  · obtain ⟨d', hd'⟩ : ∃ d', Nat.log (Fintype.card α) N = d' + 1 :=
      ⟨Nat.log (Fintype.card α) N - 1, by omega⟩
    rw [hd'] at hr1 hr2
    obtain ⟨w, hper, hinj2, -, hcov⟩ := exists_trail_word hk d' N hN hr2.le
    refine ⟨(List.range N).map w, by simp, isGenDeBruijn_map_range hk w hN hper hd' ?_ ?_⟩
    · have himg : (Finset.range N).image (seqFactor w (d' + 1)) = Finset.univ := by
        ext x
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
        exact hcov hr1 x
      rw [himg, Finset.card_univ]
      simp
    · rw [Finset.card_image_of_injOn (by simpa using hinj2), Finset.card_range]

end Existence

end PNP.GHS19DeBruijnFactorEulerCore
